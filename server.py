"""
Return & Exchange — order verification, item, pending-return, cancel,
submit, PDF, and email APIs.

Checks a submitted (order_id, email) pair against the `order_check` table
in Postgres. This is the auth gate the React "Return and Exchange" page
should call before it's allowed to route to /return-details.

Run:
    pip install -r requirements.txt
    cp .env.example .env   # fill in your real DB + SMTP credentials
    python app.py
"""

import os
import re
import logging
import smtplib
import datetime
from io import BytesIO
from email.message import EmailMessage
from html import escape

from flask import Flask, request, jsonify, send_file
from flask_cors import CORS
import psycopg2
import psycopg2.extras
from dotenv import load_dotenv

from reportlab.lib.pagesizes import letter
from reportlab.lib.units import inch
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT, TA_RIGHT
from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
from reportlab.platypus import SimpleDocTemplate, Table, TableStyle, Paragraph, Spacer
from reportlab.graphics.barcode import code128
from reportlab.graphics.shapes import Drawing

load_dotenv()

app = Flask(__name__)

# Restrict CORS to your actual frontend origin(s) in production.
FRONTEND_ORIGIN = os.environ.get("FRONTEND_ORIGIN", "http://localhost:3000")
CORS(app, resources={r"/api/*": {"origins": FRONTEND_ORIGIN}})

logging.basicConfig(level=logging.INFO)

DATABASE_URL = os.environ.get("DATABASE_URL")

# ---- SMTP config (fill in via .env) ----
SMTP_HOST = os.environ.get("SMTP_HOST")
SMTP_PORT = int(os.environ.get("SMTP_PORT", "587"))
SMTP_USER = os.environ.get("SMTP_USER")
SMTP_PASSWORD = os.environ.get("SMTP_PASSWORD")
FROM_EMAIL = os.environ.get("FROM_EMAIL", SMTP_USER)
FROM_NAME = os.environ.get("FROM_NAME", "Coach")

# Where the "FIND A NEARBY STORE" / drop-off / shipping CTA button should
# point — swap for your real store locator / carrier page.
STORE_LOCATOR_URL = os.environ.get("STORE_LOCATOR_URL", "https://www.coach.com/stores")

EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")

METHOD_LABELS = {"dropoff": "Drop Off at FedEx", "ship": "Ship It Back", "store": "Visit a Store"}


def get_connection():
    return psycopg2.connect(DATABASE_URL)


# --------------------------------------------------------------------------
# Helpers: email masking, formatting
# --------------------------------------------------------------------------

def mask_email(email):
    """a***e@forter.com style masking, matches the confirmation screen."""
    try:
        local, domain = email.split("@", 1)
    except ValueError:
        return email
    if len(local) <= 2:
        masked_local = local[0] + "*" * max(len(local) - 1, 1)
    else:
        masked_local = local[0] + "***" + local[-1]
    return f"{masked_local}@{domain}"


def format_order_date(value):
    """DB gives back a date/datetime object; render it like 'Jul 10, 2026'."""
    if isinstance(value, (datetime.date, datetime.datetime)):
        return value.strftime("%b %d, %Y")
    try:
        parsed = datetime.datetime.strptime(str(value)[:10], "%Y-%m-%d")
        return parsed.strftime("%b %d, %Y")
    except Exception:
        return str(value)


# --------------------------------------------------------------------------
# PDF summary (attached to the confirmation email + downloadable on demand)
# --------------------------------------------------------------------------

# Per-method copy for the packing-slip PDF header badge + numbered
# instructions box. Matched against return_exch.method_type by keyword,
# same convention as _METHOD_COPY below for the confirmation email.
_PACKING_SLIP_COPY = {
    "store": {
        "badge_subtitle": "Bring this to our stores",
        "instructions": [
            "Print this return slip (if you don't have access to a printer, "
            "please bring this email to the store with you).",
            "Bring your item(s) and this return slip to a store near you. "
            "Our store associates will be happy to help you with a return "
            "or exchange. Please review our Return Policy before visiting "
            "the store.",
        ],
    },
    "dropoff": {
        "badge_subtitle": "Drop off at FedEx",
        "instructions": [
            "Print this packing slip and place it inside your package. No "
            "separate label is needed \u2014 show your Return Code at the "
            "counter.",
            "Bring your sealed package to the FedEx location you selected. "
            "An associate will print your shipping label for you using the "
            "Return Code included on this slip.",
        ],
    },
    "ship": {
        "badge_subtitle": "Include with your shipment",
        "instructions": [
            "Print this packing slip and place it inside your package along "
            "with the item(s) being returned.",
            "Attach the prepaid shipping label to the outside of the "
            "package and drop it off at any carrier location within 30 "
            "days.",
        ],
    },
}
_DEFAULT_PACKING_SLIP_COPY = _PACKING_SLIP_COPY["store"]


def _packing_slip_copy(method_label):
    label = (method_label or "").lower()
    if "store" in label:
        return _PACKING_SLIP_COPY["store"]
    if "drop" in label:
        return _PACKING_SLIP_COPY["dropoff"]
    if "ship" in label:
        return _PACKING_SLIP_COPY["ship"]
    return _DEFAULT_PACKING_SLIP_COPY


def _format_address_lines(order):
    """Splits the stored address into printable lines (street, then
    city/state/zip). Falls back gracefully whether the DB value already
    has newlines or is one comma-separated string."""
    lines = []
    if order.get("cust_name"):
        lines.append(order["cust_name"])
    raw = (order.get("address") or "").strip()
    if not raw:
        return lines
    if "\n" in raw:
        lines.extend([part.strip() for part in raw.split("\n") if part.strip()])
    else:
        parts = [part.strip() for part in raw.split(",") if part.strip()]
        if len(parts) >= 2:
            lines.append(parts[0])
            lines.append(", ".join(parts[1:]))
        else:
            lines.append(raw)
    return lines


def _draw_top_bar(canvas_obj, doc_obj):
    """Full-bleed black bar across the very top of the page, matching the
    printed in-store packing slip."""
    canvas_obj.saveState()
    page_width, page_height = letter
    canvas_obj.setFillColor(colors.black)
    canvas_obj.rect(0, page_height - 6, page_width, 6, fill=1, stroke=0)
    canvas_obj.restoreState()


def _flow_group(flowables, col_width):
    """Stacks several flowables (e.g. a label + a few Paragraphs) inside a
    single borderless single-column table so they can sit together in one
    outer table cell."""
    t = Table([[f] for f in flowables], colWidths=[col_width])
    t.setStyle(TableStyle([
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
        ("TOPPADDING", (0, 0), (-1, -1), 0),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 2),
    ]))
    return t


def build_return_summary_pdf(order, rows):
    """
    Coach-style packing-slip PDF: wordmark + "PACKING SLIP" badge, a gray
    instructions box, ship-to details with barcode, a refund/request-type
    + order # line, and an itemized table (Qty / SKU / Description / Color
    / Size / Return Reason / Comments). An estimated-refund summary is
    appended below the item table for the customer's own reference.
    """
    buffer = BytesIO()

    doc = SimpleDocTemplate(
        buffer,
        pagesize=letter,
        topMargin=0.6 * inch,
        bottomMargin=0.5 * inch,
        leftMargin=0.55 * inch,
        rightMargin=0.55 * inch,
    )

    content_width = letter[0] - doc.leftMargin - doc.rightMargin

    styles = getSampleStyleSheet()

    wordmark_style = ParagraphStyle(
        "Wordmark", parent=styles["Title"], fontName="Times-Bold",
        fontSize=28, leading=32, alignment=TA_LEFT, textColor=colors.black,
        spaceAfter=0,
    )
    badge_title_style = ParagraphStyle(
        "BadgeTitle", parent=styles["Normal"], fontName="Helvetica-Bold",
        fontSize=13, leading=16, alignment=TA_RIGHT, textColor=colors.black,
    )
    badge_subtitle_style = ParagraphStyle(
        "BadgeSubtitle", parent=styles["Normal"], fontName="Helvetica",
        fontSize=9.5, leading=13, alignment=TA_RIGHT,
        textColor=colors.HexColor("#777777"),
    )
    instructions_heading_style = ParagraphStyle(
        "InstructionsHeading", parent=styles["Normal"],
        fontName="Helvetica-Bold", fontSize=11, leading=14,
        textColor=colors.black, spaceAfter=6,
    )
    instructions_body_style = ParagraphStyle(
        "InstructionsBody", parent=styles["Normal"], fontName="Helvetica",
        fontSize=10, leading=15, textColor=colors.HexColor("#222222"),
        spaceAfter=6,
    )
    label_style = ParagraphStyle(
        "Label", parent=styles["Normal"], fontName="Helvetica-Bold",
        fontSize=10.5, leading=14, textColor=colors.black,
    )
    body_style = ParagraphStyle(
        "Body", parent=styles["Normal"], fontName="Helvetica",
        fontSize=10, leading=14, textColor=colors.HexColor("#222222"),
    )
    right_label_style = ParagraphStyle("RightLabel", parent=label_style, alignment=TA_RIGHT)
    right_body_style = ParagraphStyle(
        "RightBody", parent=body_style, alignment=TA_RIGHT,
        textColor=colors.HexColor("#555555"), fontSize=9.5,
    )
    cell_style = ParagraphStyle(
        "Cell", parent=styles["Normal"], fontName="Helvetica",
        fontSize=9, leading=12, textColor=colors.HexColor("#222222"),
    )
    cell_bold_style = ParagraphStyle("CellBold", parent=cell_style, fontName="Helvetica-Bold")

    method_label = rows[0]["method_type"] if rows else None
    slip_copy = _packing_slip_copy(method_label)

    is_exchange = any(r["request_type"] == "exchange" for r in rows)
    is_return = any(r["request_type"] == "return" for r in rows)
    if is_exchange and is_return:
        type_label, type_value = "Request Type", "RETURN & EXCHANGE"
    elif is_exchange:
        type_label, type_value = "Request Type", "EXCHANGE"
    else:
        type_label, type_value = "Refund Type", "ORIGINAL PAYMENT"

    story = []

    # ---- Header: COACH wordmark + PACKING SLIP badge ----
    badge = Table(
        [[Paragraph("PACKING SLIP", badge_title_style)],
         [Paragraph(escape(slip_copy["badge_subtitle"]), badge_subtitle_style)]],
        colWidths=[2.4 * inch],
    )
    badge.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#f2f2f2")),
        ("TOPPADDING", (0, 0), (-1, 0), 10),
        ("BOTTOMPADDING", (0, -1), (-1, -1), 10),
        ("BOTTOMPADDING", (0, 0), (-1, 0), 2),
        ("TOPPADDING", (0, -1), (-1, -1), 0),
        ("LEFTPADDING", (0, 0), (-1, -1), 14),
        ("RIGHTPADDING", (0, 0), (-1, -1), 14),
    ]))

    header = Table(
        [[Paragraph("COACH", wordmark_style), badge]],
        colWidths=[content_width - 2.4 * inch, 2.4 * inch],
    )
    header.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("ALIGN", (1, 0), (1, 0), "RIGHT"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
        ("TOPPADDING", (0, 0), (-1, -1), 0),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 0),
    ]))
    story.append(header)
    story.append(Spacer(1, 22))

    # ---- Instructions box ----
    instructions_flowables = [Paragraph("INSTRUCTIONS:", instructions_heading_style)]
    for i, line in enumerate(slip_copy["instructions"], start=1):
        instructions_flowables.append(Paragraph(f"{i}. {escape(line)}", instructions_body_style))

    instructions = Table(
        [[_flow_group(instructions_flowables, content_width - 36)]],
        colWidths=[content_width],
    )
    instructions.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#f5f5f5")),
        ("TOPPADDING", (0, 0), (-1, -1), 16),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 16),
        ("LEFTPADDING", (0, 0), (-1, -1), 18),
        ("RIGHTPADDING", (0, 0), (-1, -1), 18),
    ]))
    story.append(instructions)
    story.append(Spacer(1, 24))

    # ---- Sold to + barcode ----
    address_lines = _format_address_lines(order)
    sold_to_flowables = [Paragraph("Sold to:", label_style), Spacer(1, 4)]
    for line in address_lines:
        sold_to_flowables.append(Paragraph(escape(line), body_style))
    if not address_lines:
        sold_to_flowables.append(Paragraph(escape(order.get("email", "")), body_style))

    barcode = code128.Code128(str(order["order_id"]), barHeight=0.45 * inch, barWidth=1.1)

    sold_to_row = Table(
        [[_flow_group(sold_to_flowables, content_width - 2.6 * inch), barcode]],
        colWidths=[content_width - 2.6 * inch, 2.6 * inch],
    )
    sold_to_row.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("ALIGN", (1, 0), (1, 0), "RIGHT"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
        ("TOPPADDING", (0, 0), (-1, -1), 0),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 0),
    ]))
    story.append(sold_to_row)
    story.append(Spacer(1, 20))

    # ---- Refund/Request type + order # / date ----
    order_date = format_order_date(order.get("order_date"))
    meta_right = _flow_group([
        Paragraph(f"<b>Order #:</b> {escape(str(order['order_id']))}", right_label_style),
        Paragraph(f"Order date: {escape(order_date)}", right_body_style),
    ], 2.6 * inch)
    meta_row = Table(
        [[Paragraph(f"<b>{type_label}:</b> {escape(type_value)}", label_style), meta_right]],
        colWidths=[content_width - 2.6 * inch, 2.6 * inch],
    )
    meta_row.setStyle(TableStyle([
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("LEFTPADDING", (0, 0), (-1, -1), 0),
        ("RIGHTPADDING", (0, 0), (-1, -1), 0),
        ("TOPPADDING", (0, 0), (-1, -1), 0),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 12),
        ("LINEBELOW", (0, 0), (-1, -1), 0.6, colors.HexColor("#dddddd")),
    ]))
    story.append(meta_row)
    story.append(Spacer(1, 14))

    # ---- Item table ----
    table_header = ["Qty", "SKU #", "Item Description", "Color", "Size", "Return Reason", "Comments"]
    table_data = [[Paragraph(h, cell_bold_style) for h in table_header]]

    subtotal = 0.0
    for r in rows:
        line_total = float(r["unit_price"]) * r["quantity"]
        subtotal += line_total
        reason_text = r["sub_reason"] or r["reason"] or "\u2014"
        table_data.append([
            Paragraph(str(r["quantity"]), cell_style),
            Paragraph(escape(str(r.get("product_id", "") or "")), cell_style),
            Paragraph(escape((r["product_name"] or "").upper()), cell_style),
            Paragraph(escape((r["color"] or "").upper()), cell_style),
            Paragraph(escape(r.get("size") or ""), cell_style),
            Paragraph(escape(reason_text), cell_style),
            Paragraph(escape(r["comments"] or ""), cell_style),
        ])

    fixed = 0.45 + 0.85 + 1.85 + 0.75 + 0.55 + 1.45
    col_widths = [
        0.45 * inch, 0.85 * inch, 1.85 * inch, 0.75 * inch,
        0.55 * inch, 1.45 * inch, content_width - fixed * inch,
    ]
    items_table = Table(table_data, colWidths=col_widths, repeatRows=1)
    items_table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#f0f0f0")),
        ("LINEBELOW", (0, 0), (-1, 0), 0.8, colors.HexColor("#bbbbbb")),
        ("LINEBELOW", (0, 1), (-1, -1), 0.4, colors.HexColor("#eeeeee")),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("TOPPADDING", (0, 0), (-1, -1), 8),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
        ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
    ]))
    story.append(items_table)
    story.append(Spacer(1, 20))

    # ---- Estimated refund summary (kept for the customer's own reference
    # even though the in-store slip above is the part that gets scanned) ----
    fee = float(rows[0]["fee_paid"] or 0) if rows else 0.0
    refund = subtotal - fee
    totals = Table(
        [
            ["Subtotal", f"${subtotal:.2f}"],
            ["Return Method Fee", "FREE" if fee == 0 else f"-${fee:.2f}"],
            ["Estimated Refund*", f"${refund:.2f}"],
        ],
        colWidths=[content_width - 1.4 * inch, 1.4 * inch],
        hAlign="RIGHT",
    )
    totals.setStyle(TableStyle([
        ("FONTNAME", (0, 0), (-1, 1), "Helvetica"),
        ("FONTSIZE", (0, 0), (-1, -1), 9.5),
        ("TEXTCOLOR", (0, 0), (-1, 1), colors.HexColor("#555555")),
        ("FONTNAME", (0, 2), (-1, 2), "Helvetica-Bold"),
        ("TEXTCOLOR", (0, 2), (-1, 2), colors.black),
        ("LINEABOVE", (0, 2), (-1, 2), 0.8, colors.black),
        ("TOPPADDING", (0, 2), (-1, 2), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
        ("ALIGN", (0, 0), (-1, -1), "RIGHT"),
    ]))
    story.append(totals)
    story.append(Spacer(1, 10))
    story.append(Paragraph(
        "<font size=8 color='#999999'>*Estimated refund may vary depending on "
        "discounts, taxes, shipping charges and final inspection.</font>",
        styles["Normal"],
    ))

    doc.build(story, onFirstPage=_draw_top_bar, onLaterPages=_draw_top_bar)
    buffer.seek(0)
    return buffer


def _fetch_return_summary(order_id):
    """Order (incl. cust_name/address) + the most recent in_progress
    return_exch rows for it."""
    conn = get_connection()
    cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
    cur.execute(
        "SELECT order_id, email, order_date, cust_name, address FROM order_check WHERE order_id = %s",
        (order_id,),
    )
    order = cur.fetchone()
    if not order:
        cur.close()
        conn.close()
        return None, None

    cur.execute(
        """
        SELECT re.return_id, re.order_item_id, re.request_type, re.reason, re.sub_reason,
               re.comments, re.fee_paid, re.method_type, re.requested_at,
               oi.product_id, oi.product_name, oi.color, oi.unit_price, oi.quantity
        FROM return_exch re
        JOIN order_items oi ON oi.order_id = re.order_id AND oi.item_id = re.order_item_id
        WHERE re.order_id = %s AND re.status = %s
        ORDER BY re.requested_at DESC
        """,
        (order_id, "in_progress"),
    )
    rows = cur.fetchall()
    cur.close()
    conn.close()
    return order, rows


# --------------------------------------------------------------------------
# HTML confirmation email — mirrors the Coach/Narvar "We Received Your
# Return Request" template: wordmark, heading, intro copy, order #/date,
# a method-specific CTA button, fine print, then an itemized "Return
# Details" section.
# --------------------------------------------------------------------------

# Per-method copy for the email. Matched against the stored method label
# (return_exch.method_type) by keyword, since that column holds the
# human-readable label ("Visit a Store", "Drop Off at Fedex", "Ship It
# Back") rather than the method id.
_METHOD_COPY = {
    "store": {
        "heading": "We Received Your Return Request",
        "intro": (
            "Thanks for letting us know it didn't work out. You can bring in your return "
            "and your order number to any Coach store, and one of our associates will help you."
        ),
        "cta_label": "FIND A NEARBY STORE",
        "fine_print": (
            "ELIGIBLE ITEMS CAN BE RETURNED AT YOUR NEAREST STORE WITHIN 30 DAYS OF RECEIVING "
            "YOUR ORDER. PLEASE HAVE YOUR ORIGINAL FORM OF PAYMENT WITH YOU WHEN YOU MAKE YOUR RETURN."
        ),
    },
    "dropoff": {
        "heading": "We Received Your Return Request",
        "intro": (
            "Thanks for letting us know it didn't work out. Bring your item(s) to the drop-off "
            "location you selected — your FedEx Mobile Return Code is included in the attached PDF."
        ),
        "cta_label": "FIND A DROP-OFF LOCATION",
        "fine_print": (
            "PLEASE DROP OFF YOUR PACKAGE WITHIN 30 DAYS OF RECEIVING YOUR ORDER. NO PRINTER "
            "NEEDED — SHOW THE RETURN CODE AT THE COUNTER AND THEY'LL PRINT THE LABEL FOR YOU."
        ),
    },
    "ship": {
        "heading": "We Received Your Return Request",
        "intro": (
            "Thanks for letting us know it didn't work out. Package your item(s) securely and "
            "attach the prepaid shipping label from the attached PDF before mailing your return."
        ),
        "cta_label": "VIEW RETURN INSTRUCTIONS",
        "fine_print": (
            "PLEASE SHIP YOUR PACKAGE WITHIN 30 DAYS OF RECEIVING YOUR ORDER. KEEP YOUR "
            "TRACKING NUMBER UNTIL YOUR REFUND IS CONFIRMED."
        ),
    },
}
_DEFAULT_METHOD_COPY = {
    "heading": "We Received Your Return Request",
    "intro": "Thanks for letting us know it didn't work out. We've put together a summary below.",
    "cta_label": "VIEW RETURN DETAILS",
    "fine_print": "PLEASE COMPLETE YOUR RETURN WITHIN 30 DAYS OF RECEIVING YOUR ORDER.",
}


def _method_copy(method_label):
    label = (method_label or "").lower()
    if "store" in label:
        return _METHOD_COPY["store"]
    if "drop" in label:
        return _METHOD_COPY["dropoff"]
    if "ship" in label:
        return _METHOD_COPY["ship"]
    return _DEFAULT_METHOD_COPY


def build_return_email_html(order, rows):
    method_label = rows[0]["method_type"] if rows else None
    copy = _method_copy(method_label)

    is_exchange = any(r["request_type"] == "exchange" for r in rows)
    is_return = any(r["request_type"] == "return" for r in rows)
    if is_exchange and not is_return:
        heading = "We Received Your Exchange Request"
    elif is_exchange and is_return:
        heading = "We Received Your Return & Exchange Request"
    else:
        heading = copy["heading"]

    order_date = format_order_date(order.get("order_date"))

    items_rows_html = []
    subtotal = 0.0
    for row in rows:
        line_total = float(row["unit_price"]) * row["quantity"]
        subtotal += line_total
        reason_text = row["sub_reason"] or row["reason"] or "—"
        reason_label = "Exchange Reason" if row["request_type"] == "exchange" else "Return Reason"
        items_rows_html.append(f"""
          <tr>
            <td style="padding:16px 48px; border-bottom:1px solid #f0f0f0; font-family: Arial, Helvetica, sans-serif;">
              <p style="margin:0 0 6px 0; font-size:14px; font-weight:bold; letter-spacing:0.3px; color:#111111; text-transform:uppercase;">
                {escape(row["product_name"])}
              </p>
              <p style="margin:0 0 2px 0; font-size:12px; color:#666666;">Color: {escape(str(row["color"] or ""))}</p>
              <p style="margin:0 0 2px 0; font-size:12px; color:#666666;">Quantity: {row["quantity"]}</p>
              <p style="margin:0; font-size:12px; color:#666666;">{reason_label}: {escape(reason_text)}</p>
            </td>
          </tr>
        """)

    fee = float(rows[0]["fee_paid"] or 0) if rows else 0.0
    estimated_refund = subtotal - fee
    fee_display = f"-${fee:.2f}" if fee else "FREE"

    return f"""\
<!DOCTYPE html>
<html>
  <body style="margin:0; padding:0; background-color:#f5f5f5;">
    <table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="background-color:#f5f5f5; padding:32px 0;">
      <tr>
        <td align="center">
          <table role="presentation" width="600" cellpadding="0" cellspacing="0" style="background-color:#ffffff; border-top:2px solid #000000; max-width:600px;">
            <tr>
              <td style="padding:40px 48px 0 48px; text-align:center;">
                <div style="font-family: Georgia, 'Times New Roman', serif; font-size:26px; letter-spacing:2px; font-weight:bold; color:#111111;">COACH</div>
              </td>
            </tr>
            <tr>
              <td style="padding:32px 48px 0 48px; text-align:center;">
                <h1 style="margin:0 0 20px 0; font-family: Georgia, 'Times New Roman', serif; font-size:26px; font-weight:bold; color:#111111;">
                  {escape(heading)}
                </h1>
                <p style="margin:0 0 24px 0; font-family: Arial, Helvetica, sans-serif; font-size:14px; line-height:22px; color:#444444;">
                  {escape(copy["intro"])}
                </p>
                <p style="margin:0 0 28px 0; font-family: Arial, Helvetica, sans-serif; font-size:13px; color:#666666;">
                  Order #: {escape(str(order["order_id"]))} &nbsp;|&nbsp; Order date: {order_date}
                </p>
              </td>
            </tr>
            <tr>
              <td style="padding:0 48px 8px 48px; text-align:center;">
                <a href="{escape(STORE_LOCATOR_URL)}" style="display:inline-block; background-color:#000000; color:#ffffff; text-decoration:none; font-family: Arial, Helvetica, sans-serif; font-size:13px; font-weight:bold; letter-spacing:1px; padding:14px 32px;">
                  {escape(copy["cta_label"])}
                </a>
              </td>
            </tr>
            <tr>
              <td style="padding:20px 48px 32px 48px; text-align:center;">
                <p style="margin:0; font-family: Arial, Helvetica, sans-serif; font-size:11px; letter-spacing:0.3px; line-height:18px; color:#888888;">
                  {escape(copy["fine_print"])}
                </p>
              </td>
            </tr>
            <tr>
              <td style="padding:0 48px;"><hr style="border:none; border-top:1px solid #e0e0e0; margin:0;" /></td>
            </tr>
            <tr>
              <td style="padding:24px 48px 0 48px; font-family: Arial, Helvetica, sans-serif;">
                <p style="margin:0; font-size:13px; font-weight:bold; color:#111111;">Return Details</p>
              </td>
            </tr>
            {''.join(items_rows_html)}
            <tr>
              <td style="padding:20px 48px 8px 48px; font-family: Arial, Helvetica, sans-serif;">
                <table role="presentation" width="100%" cellpadding="0" cellspacing="0">
                  <tr>
                    <td style="font-size:12px; color:#666666; padding:3px 0;">Subtotal</td>
                    <td style="font-size:12px; color:#666666; padding:3px 0; text-align:right;">${subtotal:.2f}</td>
                  </tr>
                  <tr>
                    <td style="font-size:12px; color:#666666; padding:3px 0;">Return Method Fee</td>
                    <td style="font-size:12px; color:#666666; padding:3px 0; text-align:right;">{fee_display}</td>
                  </tr>
                  <tr>
                    <td style="font-size:13px; font-weight:bold; color:#111111; padding:8px 0 0 0; border-top:1px solid #e0e0e0;">Estimated Refund*</td>
                    <td style="font-size:13px; font-weight:bold; color:#111111; padding:8px 0 0 0; border-top:1px solid #e0e0e0; text-align:right;">${estimated_refund:.2f}</td>
                  </tr>
                </table>
              </td>
            </tr>
            <tr>
              <td style="padding:8px 48px 32px 48px; font-family: Arial, Helvetica, sans-serif;">
                <p style="margin:0; font-size:11px; color:#999999; line-height:16px;">
                  A detailed PDF of this summary is attached to this email. * Estimated refund is
                  subject to applied discounts, tax, shipping costs, and item condition.
                </p>
              </td>
            </tr>
            <tr>
              <td style="padding:24px 48px 40px 48px; text-align:center; font-family: Arial, Helvetica, sans-serif;">
                <p style="margin:0; font-size:11px; color:#aaaaaa;">— Coach</p>
              </td>
            </tr>
          </table>
        </td>
      </tr>
    </table>
  </body>
</html>
"""


def build_return_email_text(order, rows):
    """Plain-text fallback for clients that don't render HTML."""
    method_label = rows[0]["method_type"] if rows else None
    copy = _method_copy(method_label)
    order_date = format_order_date(order.get("order_date"))

    lines = [
        "COACH",
        "",
        copy["heading"],
        "",
        copy["intro"],
        "",
        f"Order #: {order['order_id']} | Order date: {order_date}",
        "",
        "Return Details:",
    ]
    subtotal = 0.0
    for row in rows:
        line_total = float(row["unit_price"]) * row["quantity"]
        subtotal += line_total
        reason_text = row["sub_reason"] or row["reason"] or "—"
        reason_label = "Exchange Reason" if row["request_type"] == "exchange" else "Return Reason"
        lines += [
            f"- {row['product_name']}",
            f"  Color: {row['color']}",
            f"  Quantity: {row['quantity']}",
            f"  {reason_label}: {reason_text}",
        ]

    fee = float(rows[0]["fee_paid"] or 0) if rows else 0.0
    lines += [
        "",
        f"Subtotal: ${subtotal:.2f}",
        f"Return Method Fee: {'-$%.2f' % fee if fee else 'FREE'}",
        f"Estimated Refund*: ${subtotal - fee:.2f}",
        "",
        "* Estimate only. Actual refund is subject to applied discounts, tax, shipping costs, "
        "and item condition.",
        "",
        "A detailed PDF of this summary is attached to this email.",
        "",
        "— Coach",
    ]
    return "\n".join(lines)


def _send_email(to_email, subject, text_body, html_body=None, pdf_buffer=None, pdf_filename=None):
    if not (SMTP_HOST and SMTP_USER and SMTP_PASSWORD):
        raise RuntimeError("SMTP is not configured (SMTP_HOST/SMTP_USER/SMTP_PASSWORD).")

    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"] = f"{FROM_NAME} <{FROM_EMAIL}>"
    msg["To"] = to_email

    # set_content() gives the text/plain part; add_alternative() adds the
    # text/html part alongside it (proper multipart/alternative). Calling
    # add_attachment() after that automatically promotes the whole message
    # to multipart/mixed, with the alternative part nested inside.
    msg.set_content(text_body)
    if html_body:
        msg.add_alternative(html_body, subtype="html")

    if pdf_buffer is not None:
        pdf_buffer.seek(0)
        msg.add_attachment(
            pdf_buffer.read(),
            maintype="application",
            subtype="pdf",
            filename=pdf_filename or "return-summary.pdf",
        )

    with smtplib.SMTP(SMTP_HOST, SMTP_PORT) as server:
        server.starttls()
        server.login(SMTP_USER, SMTP_PASSWORD)
        server.send_message(msg)


def _send_return_confirmation(order, rows, to_email, order_id):
    """Builds and sends the full confirmation email (HTML + text + PDF
    attachment) for a given order/rows/recipient. Shared by submit_return's
    auto-send and the send-return-email endpoint."""
    pdf_buffer = build_return_summary_pdf(order, rows)
    html_body = build_return_email_html(order, rows)
    text_body = build_return_email_text(order, rows)
    _send_email(
        to_email=to_email,
        subject=f"Next steps for your Coach return (order #: {order_id})",
        text_body=text_body,
        html_body=html_body,
        pdf_buffer=pdf_buffer,
        pdf_filename=f"return-summary-{order_id}.pdf",
    )


# --------------------------------------------------------------------------
# Routes
# --------------------------------------------------------------------------

@app.route("/api/verify-order", methods=["POST"])
def verify_order():
    data = request.get_json(silent=True) or {}
    raw_order_id = str(data.get("orderNumber", "")).strip()
    email = str(data.get("email", "")).strip().lower()

    # ---- basic input validation ----
    if not raw_order_id or not email:
        return jsonify({"success": False, "message": "Order number and email are required."}), 400

    if not EMAIL_RE.match(email):
        return jsonify({"success": False, "message": "Please enter a valid email address."}), 400

    if not raw_order_id.isdigit():
        return jsonify({"success": False, "message": "Order number should contain digits only."}), 400

    order_id = raw_order_id  # order_id is stored as varchar, so keep it as text

    # ---- lookup ----
    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
        cur.execute(
            """
            SELECT order_id, email, order_date, total_bill, order_status
            FROM order_check
            WHERE order_id = %s AND LOWER(email) = %s
            """,
            (order_id, email),
        )
        order = cur.fetchone()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error while verifying order")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    if order is None:
        # Same generic message whether the order_id or the email was wrong —
        # don't reveal which field was incorrect.
        return jsonify({
            "success": False,
            "message": "We couldn't find an order matching that order number and email."
        }), 404

    order["order_date"] = str(order["order_date"])
    order["total_bill"] = float(order["total_bill"])

    return jsonify({"success": True, "order": order}), 200


@app.route("/api/order-summary/<order_id>", methods=["GET"])
def get_order_summary(order_id):
    """Light-weight lookup used for the "Hi <name>" greeting on the item
    selection page — separate from /api/verify-order so pages further into
    the flow (which only have order_id, not the original verify payload)
    can still fetch it without re-authenticating."""
    order_id = str(order_id).strip()
    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400

    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
        cur.execute(
            "SELECT order_id, cust_name, email, order_status FROM order_check WHERE order_id = %s",
            (order_id,),
        )
        row = cur.fetchone()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error fetching order summary")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    if not row:
        return jsonify({"success": False, "message": "Order not found."}), 404

    return jsonify({
        "success": True,
        "custName": row["cust_name"],
        "orderStatus": row["order_status"],
    }), 200


# Statuses from the schema's CHECK constraint on return_exch.status:
#   'in_progress' | 'successful' | 'unsuccessful'
# Only 'in_progress' counts as a still-pending request.
PENDING_STATUS = "in_progress"


@app.route("/api/order-items/<order_id>", methods=["GET"])
def get_order_items(order_id):
    """Items belonging to an order, with their per-item eligibility."""
    order_id = str(order_id).strip()
    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400

    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
        cur.execute(
            """
            SELECT item_id, product_id, product_name, color, unit_price, quantity, eligibility
            FROM order_items
            WHERE order_id = %s
            ORDER BY item_id
            """,
            (order_id,),
        )
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error fetching order items")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    items = [
        {
            "id": f"item-{row['item_id']}",
            "itemId": row["item_id"],
            "productId": row["product_id"],
            "name": row["product_name"],
            "color": row["color"],
            "unitPrice": float(row["unit_price"]),
            "quantity": row["quantity"],
            "eligibility": row["eligibility"],
        }
        for row in rows
    ]

    return jsonify({"success": True, "items": items}), 200


@app.route("/api/pending-returns/<order_id>", methods=["GET"])
def get_pending_returns(order_id):
    """Any not-yet-final return/exchange requests already on file for this order."""
    order_id = str(order_id).strip()
    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400

    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
        cur.execute(
            """
            SELECT re.return_id, re.order_item_id, re.request_type, re.status,
                   re.fee_paid, re.requested_at,
                   oi.product_name, oi.color, oi.unit_price, oi.quantity
            FROM return_exch re
            JOIN order_items oi
              ON oi.order_id = re.order_id AND oi.item_id = re.order_item_id
            WHERE re.order_id = %s AND re.status = %s
            ORDER BY re.requested_at DESC
            """,
            (order_id, PENDING_STATUS),
        )
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error fetching pending returns")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    # Group rows by return_id so the frontend gets {id, status, items: [...]}
    groups = {}
    for row in rows:
        gid = f"return-{row['return_id']}"
        group = groups.setdefault(gid, {
            "id": gid,
            "status": row["status"],
            "requestType": row["request_type"],
            "items": [],
        })
        group["items"].append({
            "id": f"pending-item-{row['order_item_id']}",
            "name": row["product_name"],
            "color": row["color"],
            "unitPrice": float(row["unit_price"]),
            "quantity": row["quantity"],
        })

    return jsonify({"success": True, "pendingReturns": list(groups.values())}), 200


@app.route("/api/cancel-return", methods=["POST"])
def cancel_return():
    """
    Cancels an in-progress return: deletes the matching row(s) from
    return_exch outright (per the requirement — cancelling removes the
    entry rather than marking it), then recomputes order_check.order_status
    from whatever return_exch rows are left for that order.

    Expected body:
    { "orderId": "1005", "returnIds": [7] }

    returnIds is a list because a "pending group" the frontend cancels
    could in principle cover more than one return_exch row — today the
    UI only ever sends one, since there's no batch_id tying multiple rows
    from the same submission together (see earlier note about adding one).
    """
    data = request.get_json(silent=True) or {}
    order_id = str(data.get("orderId", "")).strip()
    raw_return_ids = data.get("returnIds") or []

    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400
    if not raw_return_ids:
        return jsonify({"success": False, "message": "No return specified to cancel."}), 400

    try:
        return_ids = [int(rid) for rid in raw_return_ids]
    except (TypeError, ValueError):
        return jsonify({"success": False, "message": "Invalid return reference."}), 400

    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)

        # Only ever delete rows that are still in_progress and belong to
        # this order — a customer can't cancel someone else's return, or
        # one that's already been resolved.
        cur.execute(
            """
            DELETE FROM return_exch
            WHERE order_id = %s AND return_id = ANY(%s) AND status = 'in_progress'
            RETURNING return_id
            """,
            (order_id, return_ids),
        )
        deleted = cur.fetchall()

        if not deleted:
            conn.rollback()
            cur.close()
            conn.close()
            return jsonify({
                "success": False,
                "message": "Could not find a matching in-progress return to cancel."
            }), 404

        # Recompute the order-level status from whatever's left, rather
        # than assuming it should just go back to 'bought' — there may
        # still be other in-progress items on this order.
        cur.execute(
            "SELECT request_type FROM return_exch WHERE order_id = %s AND status = 'in_progress'",
            (order_id,),
        )
        remaining = cur.fetchall()

        if not remaining:
            new_status = "bought"
        elif any(row["request_type"] == "exchange" for row in remaining):
            new_status = "exchange_in_progress"
        else:
            new_status = "return_in_progress"

        cur.execute(
            "UPDATE order_check SET order_status = %s WHERE order_id = %s",
            (new_status, order_id),
        )

        conn.commit()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error cancelling return")
        return jsonify({
            "success": False,
            "message": "Something went wrong cancelling your return. Please try again."
        }), 500

    return jsonify({
        "success": True,
        "cancelledReturnIds": [row["return_id"] for row in deleted],
        "orderStatus": new_status,
    }), 200


VALID_METHOD_IDS = ("dropoff", "ship", "store")


@app.route("/api/submit-return", methods=["POST"])
def submit_return():
    """
    Writes the customer's return/exchange request to return_exch — one row
    per selected item, with status='in_progress' (matches the schema's
    CHECK constraint: 'in_progress' | 'successful' | 'unsuccessful').
    Also updates order_check.order_status to keep it in sync. This is the
    ONLY endpoint that writes to return_exch or order_check; everything
    before this stage is cached client-side only.

    On success, also best-effort emails the HTML confirmation (with PDF
    attached) to the registered order email. A failure to send that email
    does NOT fail the submission, since the return itself is already
    committed to the DB by that point.

    Expected body:
    {
      "orderId": "1005",
      "method": { "id": "dropoff", "label": "Drop Off at Fedex", "fee": 10,
                  "location": { "name": ..., "address": ..., "hours": ... } },
      "selections": {
        "item-1": { "mode": "return", "primaryReasonLabel": "...",
                    "subReasonLabel": "...", "comments": "..." },
        ...
      }
    }
    """
    data = request.get_json(silent=True) or {}
    order_id = str(data.get("orderId", "")).strip()
    selections = data.get("selections") or {}
    method = data.get("method") or {}

    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400
    if not selections:
        return jsonify({"success": False, "message": "No items selected for return or exchange."}), 400

    method_id = method.get("id")
    method_label = method.get("label")
    fee = method.get("fee")
    dropoff_location = method.get("location")  # only meaningful when method_id == 'dropoff'

    if method_id not in VALID_METHOD_IDS:
        return jsonify({"success": False, "message": "Invalid return method."}), 400
    if fee is None:
        return jsonify({"success": False, "message": "Missing return method fee."}), 400

    # Item keys arrive as "item-<n>" (matching /api/order-items) — pull the
    # numeric order_items.item_id back out of each one.
    try:
        item_ids = [int(key.split("-")[-1]) for key in selections.keys()]
    except ValueError:
        return jsonify({"success": False, "message": "Invalid item reference."}), 400

    try:
        conn = get_connection()
        cur = conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)

        # Look up authoritative item data ourselves instead of trusting
        # whatever the client had cached, so the price/name snapshot we
        # store is correct even if the client's copy went stale.
        cur.execute(
            """
            SELECT item_id, product_id, product_name, color, unit_price, quantity
            FROM order_items
            WHERE order_id = %s AND item_id = ANY(%s)
            """,
            (order_id, item_ids),
        )
        db_items = {row["item_id"]: row for row in cur.fetchall()}

        if len(db_items) != len(set(item_ids)):
            cur.close()
            conn.close()
            return jsonify({"success": False, "message": "One or more items could not be found on this order."}), 404

        inserted_ids = []
        request_types = set()
        for item_key, selection in selections.items():
            item_id = int(item_key.split("-")[-1])
            item = db_items[item_id]

            product_details = {
                "productId": item["product_id"],
                "name": item["product_name"],
                "color": item["color"],
                "unitPrice": float(item["unit_price"]),
                "quantity": item["quantity"],
            }

            request_type = selection.get("mode", "return")
            request_types.add(request_type)

            cur.execute(
                """
                INSERT INTO return_exch
                    (order_id, order_item_id, product_details, request_type, status,
                     fee_paid, reason, sub_reason, comments, method_type, doff_location)
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                RETURNING return_id
                """,
                (
                    order_id,
                    item_id,
                    psycopg2.extras.Json(product_details),
                    request_type,
                    "in_progress",
                    fee,
                    selection.get("primaryReasonLabel"),
                    selection.get("subReasonLabel"),
                    (selection.get("comments") or None),
                    method_label,
                    psycopg2.extras.Json(dropoff_location) if dropoff_location else None,
                ),
            )
            inserted_ids.append(cur.fetchone()["return_id"])

        # Keep order_check's quick-glance status in sync. If the submission
        # mixes returns and exchanges, exchange takes priority as the
        # order-level label (matches the enum's single-field design).
        new_order_status = "exchange_in_progress" if "exchange" in request_types else "return_in_progress"
        cur.execute(
            "UPDATE order_check SET order_status = %s WHERE order_id = %s",
            (new_order_status, order_id),
        )

        conn.commit()
        cur.close()
        conn.close()
    except Exception:
        app.logger.exception("DB error submitting return")
        return jsonify({
            "success": False,
            "message": "Something went wrong submitting your return. Please try again."
        }), 500

    # ---- best-effort confirmation email (HTML + PDF attached) ----
    # A failure here shouldn't fail the submission itself, since the return
    # is already written to the DB at this point.
    email_sent = False
    sent_to_masked = None
    try:
        summary_order, summary_rows = _fetch_return_summary(order_id)
        if summary_order and summary_rows:
            _send_return_confirmation(summary_order, summary_rows, summary_order["email"], order_id)
            email_sent = True
            sent_to_masked = mask_email(summary_order["email"])
    except Exception:
        app.logger.exception("Could not send confirmation email for order %s", order_id)

    return jsonify({
        "success": True,
        "returnIds": inserted_ids,
        "emailSent": email_sent,
        "sentTo": sent_to_masked,
    }), 200


@app.route("/api/return-pdf/<order_id>", methods=["GET"])
def get_return_pdf(order_id):
    """Regenerates the return-summary PDF on demand from the DB (not from
    whatever the client had cached), for the 'Download Return Slip' button
    on the confirmation screen."""
    order_id = str(order_id).strip()
    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400

    try:
        order, rows = _fetch_return_summary(order_id)
    except Exception:
        app.logger.exception("DB error building return PDF")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    if not order or not rows:
        return jsonify({"success": False, "message": "No pending return found for this order."}), 404

    pdf_buffer = build_return_summary_pdf(order, rows)
    return send_file(
        pdf_buffer,
        mimetype="application/pdf",
        as_attachment=True,
        download_name=f"return-summary-{order_id}.pdf",
    )


@app.route("/api/send-return-email", methods=["POST"])
def send_return_email():
    """Sends (or re-sends) the HTML confirmation email + PDF. If no email
    is given in the body, falls back to the order's registered email.

    Expected body:
    { "orderId": "1005", "email": "someone@example.com" }   # email optional
    """
    data = request.get_json(silent=True) or {}
    order_id = str(data.get("orderId", "")).strip()
    override_email = str(data.get("email", "")).strip().lower()

    if not order_id.isdigit():
        return jsonify({"success": False, "message": "Invalid order id."}), 400
    if override_email and not EMAIL_RE.match(override_email):
        return jsonify({"success": False, "message": "Please enter a valid email address."}), 400

    try:
        order, rows = _fetch_return_summary(order_id)
    except Exception:
        app.logger.exception("DB error building return summary")
        return jsonify({"success": False, "message": "Something went wrong. Please try again."}), 500

    if not order or not rows:
        return jsonify({"success": False, "message": "No pending return found for this order."}), 404

    recipient = override_email or order["email"]

    try:
        _send_return_confirmation(order, rows, recipient, order_id)
    except Exception:
        app.logger.exception("Error sending return email")
        return jsonify({"success": False, "message": "Could not send the email. Please try again."}), 500

    return jsonify({"success": True, "sentTo": mask_email(recipient)}), 200


@app.route("/api/health", methods=["GET"])
def health():
    return jsonify({"status": "ok"}), 200


if __name__ == "__main__":
    app.run(debug=True, port=5000)
"""Make the two vector diagrams included in proof.tex. Requires ReportLab."""
from math import cos, sin, tau

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def paths():
    c = Canvas("orders.pdf", pagesize=(454, 84), invariant=True)
    c.setTitle("Example paths in the two extremal families")
    ink, teal, ochre, white = map(HexColor, ("#162E43", "#006D72", "#A74C16", "#FFFFFF"))
    c.setLineCap(1)
    for y, title, labels in [
        (61, "One extra edge", ("x", "1", "p", "q", "2", "y", "3", "z")),
        (22, "Private leaves", ("l", "v", "1", "x", "2", "y", "3", "z")),
    ]:
        c.setFillColor(ink)
        c.setFont("Helvetica-Bold", 10)
        c.drawString(2, y - 3.5, title)
        for i in range(7):
            special = (labels[i], labels[i + 1]) in (("l", "v"), ("p", "q"))
            c.setStrokeColor(ochre if special else ink)
            c.setLineWidth(2.5 if special else 1)
            c.line(114 + i * 46, y, 160 + i * 46, y)
        for i, label in enumerate(labels):
            x = 114 + 46 * i
            anchor = label.isdigit()
            special = label in ("p", "q", "l", "v")
            color = teal if anchor else ochre if special else ink
            c.setStrokeColor(color)
            c.setLineWidth(1.2)
            c.setFillColor(color if special or anchor else white)
            c.circle(x, y, 10.1, fill=1, stroke=1)
            c.setFillColor(white if special or anchor else ink)
            c.setFont("Helvetica-Bold" if anchor else "Times-Italic", 10.5 if anchor else 13)
            c.drawCentredString(x, y - 3.6, label)
    c.showPage()
    c.save()


def arms():
    c = Canvas("arms.pdf", pagesize=(454, 115), invariant=True)
    c.setTitle("Possible two-edge contacts on a six-cycle")
    ink, teal, ochre, white = map(HexColor, ("#162E43", "#006D72", "#A74C16", "#FFFFFF"))
    c.setLineCap(1)
    for dx, name, contacts in [
        (72, "One contact", {0}),
        (227, "Distance two", {0, 2}),
        (382, "Antipodes", {0, 3}),
    ]:
        pos = [(dx + 34*sin(i*tau/6), 55 + 34*cos(i*tau/6)) for i in range(6)]
        c.setStrokeColor(ink)
        c.setLineWidth(1)
        for i in range(6):
            c.line(*pos[i-1], *pos[i])
        if len(contacts) == 1:
            star = [(dx+22, 104), (dx+46, 104)]
            links = [(0, 6), (6, 7)]
        elif 2 in contacts:
            star = [(dx+49, 87), (dx+68, 100)]
            links = [(0, 6), (2, 6), (6, 7)]
        else:
            star = [(dx+41, 103), (dx+60, 103), (dx-42, 13), (dx-60, 13)]
            links = [(0, 6), (6, 7), (3, 8), (8, 9)]
        pos.extend(star)
        c.setStrokeColor(ochre)
        c.setLineWidth(1.6)
        for a,b in links:
            c.line(*pos[a], *pos[b])
        for i,(x,y) in enumerate(pos):
            if i >= 6:
                c.setFillColor(ochre)
                c.circle(x, y, 3, stroke=0, fill=1)
                continue
            c.setStrokeColor(teal if i in contacts else ink)
            c.setFillColor(teal if i in contacts else white)
            c.setLineWidth(1)
            c.circle(x, y, 7, fill=1)
            c.setFillColor(white if i in contacts else ink)
            c.setFont("Helvetica-Bold", 9)
            c.drawCentredString(x, y-3.1, str(i))
        c.setFont("Helvetica-Bold", 9)
        c.setFillColor(ink)
        c.drawCentredString(dx, 1.5, name)
    c.showPage()
    c.save()


if __name__ == "__main__":
    paths()
    arms()

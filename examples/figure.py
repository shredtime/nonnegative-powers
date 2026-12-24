"""Optional regeneration of the sign table, with ReportLab and Python 3."""
from pathlib import Path
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from check import mul

fonts = Path(reportlab.__file__).parent / "fonts"
pdfmetrics.registerFont(TTFont("Vera", str(fonts / "Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraBd", str(fonts / "VeraBd.ttf")))

pdf = Canvas(str(Path(__file__).resolve().parents[1] / "signs.pdf"),
             pagesize=(438, 108), invariant=1, initialFontName="Vera")
pdf.setTitle("Signs of the first five powers of the quartic")
pdf.setAuthor("Tyler Mills")
navy = "#153345"
def write(x, y, s, size=8.8, color=navy, bold=False):
    pdf.setFillColor(HexColor(color))
    pdf.setFont("VeraBd" if bold else "Vera", size)
    pdf.drawCentredString(x, y, s)

write(22, 96, "Power", 8, bold=True)
for k in range(21):
    write(49+15.4*k, 96, str(k), 8)
write(400, 96, "Minimum", 8, bold=True)
p = [1, 2, -1, 2, 1]
v = [1]
for r in range(1, 6):
    v = mul(v, p)
    y = 83 - (r-1)*18
    write(22, y-3, str(r), 10, bold=True)
    for i,a in enumerate(v):
        x = 49+15.4*i
        fill, ink = (("#105f60", "#ffffff") if a > 0 else
                     ("#ae3d1c", "#ffffff") if a < 0 else ("#e1e8eb", navy))
        pdf.setFillColor(HexColor(fill))
        pdf.rect(x-7.1, y-6.9, 14.2, 13.8, stroke=0, fill=1)
        if not a:
            write(x, y-3.3, "0", 9, ink, True)
        else:
            pdf.setStrokeColor(HexColor(ink))
            pdf.setLineWidth(1.25)
            pdf.line(x-3.4, y, x+3.4, y)
            if a > 0:
                pdf.line(x, y-3.4, x, y+3.4)
    write(400,y-3.3,str(min(v)),10,navy,True)
pdf.showPage()
pdf.save()

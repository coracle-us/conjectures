"""Run with Python, ReportLab, pypdf and Tectonic. See README.md for offline mode."""
from pathlib import Path
from io import BytesIO
import os, re, shutil, subprocess, tempfile
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

HERE=Path(__file__).resolve().parent
FONTS=Path(reportlab.__file__).resolve().parent/'fonts'
for family,filename in [('Vera','Vera.ttf'),('BoldV','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(family,str(FONTS/filename)))
NAVY='#19314B'
GREEN='#006759'
GRAY='#445D70'
LINE='#B8C9D2'
RUST='#9B391C'
TITLE="Permutation averages of balanced real stable forms"

def text(c,x,y,t,size=8,color=GRAY,align="left",bold=False):
    c.setFont("BoldV" if bold else "Vera",size)
    c.setFillColor(HexColor(color))
    {"left":c.drawString,"right":c.drawRightString,"center":c.drawCentredString}[align](x,y,t)

def line(c,x,y,a,b,color=LINE,width=.5):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x,y,a,b)

def graph(path):
    c=canvas.Canvas(str(path),pagesize=(458,170),invariant=1,initialFontName="Vera")
    c.setTitle("Attainable squarefree coefficient at fixed distance")
    xx=lambda s: 31+276*s
    yy=lambda v: 22+145*(v-.15)
    low=lambda s: max(s,(2+3*s-4*s**1.5)/9)
    high=lambda s: (2+3*s+4*s**1.5)/9
    for y in (.25,.5,.75,1):
        line(c,xx(0),yy(y),xx(1),yy(y),'#CDDADE',.45)
        text(c,25,yy(y)-2.6,str(y),7.4,align="right")
    for s,label in [(0,'0'),(.25,'1/4'),(.5,'1/2'),(.75,'3/4'),(1,'1')]:
        text(c,xx(s),11,label,7.4,align="center")
    line(c,xx(0),yy(.15),xx(1),yy(.15))
    line(c,xx(0),yy(.15),xx(0),yy(1.03))
    c.setDash(2,2)
    line(c,xx(.25),yy(.15),xx(.25),yy(1.02),'#A6B9C6',.6)
    c.setDash()
    path=c.beginPath()
    path.moveTo(xx(0),yy(low(0)))
    for j in range(401):
        s=j/400
        path.lineTo(xx(s),yy(high(s)))
    for j in range(400,-1,-1):
        s=j/400
        path.lineTo(xx(s),yy(low(s)))
    path.close()
    c.setFillColor(HexColor('#D9EDE8'))
    c.drawPath(path,fill=1,stroke=0)
    for f,l,h,col in [(high,0,400,NAVY),(low,0,100,GREEN),(low,100,400,RUST)]:
        p=c.beginPath()
        p.moveTo(xx(l/400),yy(f(l/400)))
        for j in range(l+1,h+1):
            s=j/400
            p.lineTo(xx(s),yy(f(s)))
        c.setStrokeColor(HexColor(col));c.setLineWidth(1.6)
        c.drawPath(p,stroke=1,fill=0)
    for s,label in [(81/200,'A'),(18/25,'B')]:
        c.setFillColor(HexColor(RUST))
        c.circle(xx(s),yy(s),2.7,fill=1,stroke=0)
        text(c,xx(s)+3,yy(s)-11,label,8.2,RUST,bold=True)
    text(c,31,158,'Squarefree coefficient D',8,NAVY,bold=True)
    text(c,169,0.9,'s = half the squared distance',7.4,align="center")
    for y,col,name in [(143,NAVY,"Upper boundary"),(124,GREEN,"Cubic minimum"),(105,RUST,"Singular minimum")]:
        line(c,323,y,340,y,col,1.8)
        text(c,347,y-2.6,name,8,NAVY)
    text(c,323,75,'NONCOMMUTING MINIMA',7.3,GRAY,bold=True)
    text(c,323,57,'A',8.3,RUST,bold=True)
    text(c,337,57,'R = 0.9     D = 81 / 200',8.2,NAVY)
    text(c,323,42,'B',8.3,RUST,bold=True)
    text(c,337,42,'R = 1.2     D = 18 / 25',8.2,NAVY)
    c.showPage()
    c.save()

def furniture(i,n,w,h):
    buf=BytesIO()
    c=canvas.Canvas(buf,pagesize=(w,h),invariant=1,initialFontName="Vera")
    if i>1:
        text(c,75,h-39,TITLE.upper(),7.8,NAVY,bold=True)
        text(c,w-75,h-39,"12 DECEMBER 2026",7.6,align="right")
        line(c,75,h-47,w-75,h-47)
    line(c,75,48,w-75,48)
    text(c,75,33,"Jon McBee   /   Unrefereed preprint   /   v1.0",7.9)
    text(c,w-75,33,f'{i}   /   {n}',8,NAVY,align="right",bold=True)
    c.showPage();c.save()
    buf.seek(0)
    return PdfReader(buf).pages[0]

def build():
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        folder=Path(t)
        graph(folder/'range.pdf')
        shutil.copyfile(HERE/'main.tex',folder/'main.tex')
        env=dict(os.environ,SOURCE_DATE_EPOCH="1797076800",TZ="UTC")
        run=subprocess.run(['tectonic', *(['-C'] if os.environ.get('TECTONIC_CACHED_ONLY')=='1' else []), '--untrusted','--keep-logs','main.tex'],
                           cwd=folder,env=env,text=True,capture_output=True)
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
        log=(folder/'main.log').read_text()
        for warning in re.findall(r'^.*(?:Overfull|Underfull|Warning:|Missing character).+$',log,re.M):
            print(warning)
        p=PdfWriter()
        p.clone_document_from_reader(PdfReader(folder/'main.pdf'))
        for i,page in enumerate(p.pages,1):
            page.merge_page(furniture(i,len(p.pages),float(page.mediabox.width),float(page.mediabox.height)))
        p.add_metadata({'/Title':TITLE,'/Author':'Jon McBee','/Subject':'Real stability and mixed discriminants of order three','/CreationDate':'D:20261212120000Z','/ModDate':'D:20261212120000Z','/Producer':'Tectonic, ReportLab and pypdf'})
        p.compress_identical_objects(remove_duplicates=True,remove_unreferenced=True)
        with (HERE.parent/'manuscript.pdf').open('wb') as out:
            p.write(out)
        print(len(p.pages),"pages")
if __name__=='__main__':
    build()

"""Vector drawing of two examples. Check the highlighted data against the exact edge sets."""
from pathlib import Path
from itertools import combinations
from math import cos,sin,pi
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from sharp_controls import dist1,overlap
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib import colors

ink='#203449'
line='#607689'
accent='#AC421C'
teal='#00685D'
grey='#768594'
c=Canvas(str(here/'examples.pdf'),pagesize=(450,135),invariant=1)
c.setTitle('Witnesses for the first two clique sizes')
c.setAuthor('')
def draw(raw,points,e,W):
    V,E=raw
    assert V==set(points) and e in E and W<=V
    assert all((min(i,j),max(i,j)) in E for i,j in combinations(W,2))
    assert set(e).isdisjoint(W) and not any((min(i,j),max(i,j)) in E for i in e for j in W)
    for key,value in [(0,line),(1,teal),(2,accent)]:
        c.setStrokeColor(HexColor(value));c.setLineCap(1)
        c.setLineWidth([.92,1.7,2.55][key])
        for edge in sorted(E):
            if (2 if edge==e else 1 if set(edge)<=W else 0)==key:
                c.line(*points[edge[0]],*points[edge[1]])
    for v,(x,y) in points.items():
        fill=teal if v in W else accent if v in e else ink
        c.setFillColor(HexColor(fill));c.setStrokeColor(colors.white);c.setLineWidth(.85)
        c.circle(x,y,4.4,fill=1,stroke=1)
    print('draw',len(V),len(E),e,sorted(W))
# First drawing. Single and double groups alternate around a hexagon.
c.saveState(); c.translate(0,11)
P={};groups=[[0],[1,2],[3],[4,5],[6],[7,8]]
for i,block in enumerate(groups):
    a=pi/2-i*pi/3
    for j,t in enumerate(block):
        r=44 if len(block)==1 else 34+j*20
        P[t]=(98+r*cos(a),65+r*sin(a))
draw(dist1(),P,(0,2),{4,5,6})
# Two K5s joined through two intermediate vertices. The endpoints face each other.
Q={0:(273,89),1:(273,41),2:(233,26),3:(207,65),4:(233,104),
   5:(349,89),6:(349,41),7:(389,26),8:(415,65),9:(389,104),
   10:(311,101),11:(311,29)}
draw(overlap(4),Q,(0,10),{6,7,8,9})
c.setStrokeColor(HexColor('#CED8DD')); c.setLineWidth(.45); c.line(175,14,175,109)
c.restoreState()
c.setFont('Helvetica-Bold',8.6); c.setFillColor(HexColor(ink))
c.drawCentredString(98,2,'(a)    k = 3,   n = 9')
c.drawCentredString(311,2,'(b)    k = 4,   n = 12')
c.showPage();c.save()

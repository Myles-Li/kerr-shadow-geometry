"""Regenerate the vector paths in Fig. 1 using only the Python standard library.
Coordinates are the original asymptotic screen in units of M. Text is set by TeX.
"""
from math import cos, pi, sin, sqrt
from pathlib import Path

ops = []
def op(x):
    ops.append(x)
def pt(x, y):
    return f'{x:.5f} {y:.5f}'

def line(x,y,X,Y):
    op(f'{pt(x,y)} m {pt(X,Y)} l S')

def ring(x,y,r,fill=False):
    # Four circular arcs, each subdivided into four cubic Bezier segments.
    n = 16
    alpha = 4/3*sin(pi/n)/(1+cos(pi/n))
    op(f'{pt(x+r,y)} m')
    for j in range(n):
        a,b=2*pi*j/n,2*pi*(j+1)/n
        c,s,C,S = cos(a),sin(a),cos(b),sin(b)
        op(f'{pt(x+r*(c-alpha*s),y+r*(s+alpha*c))} '
           f'{pt(x+r*(C+alpha*S),y+r*(S-alpha*C))} {pt(x+r*C,y+r*S)} c')
    op('h '+('f' if fill else 'S'))

def edge(fill):
    # r = 4 - 3v^2 removes the endpoint square root.
    for j in range(-400,401):
        v=j/400
        r=4-3*v*v
        op(pt((r-1)**2-2, v*sqrt(3*r**3))+(' m' if j==-400 else ' l'))
    op('h '+('f' if fill else 'S'))

for panel in range(2):
    op('q')
    op(f'15 0 0 15 {73+210*panel} 87 cm')
    op('-4.25 -5.72 12.5 11.44 re W n')
    op('0.93 0.955 0.964 rg')
    edge(True)
    op('0.63 0.68 0.70 RG 0.025 w')
    line(-3.9,0,7.9,0)
    line(0,-5.45,0,5.45)
    for x in [-2,2,7]:
        line(x,-.105,x,.105)
    if not panel:
        op('0.17 0.41 0.6 RG 0.053 w [0.20 0.11] 0 d')
        for h in (-1/3,0,2):
            ring(2+h,0,sqrt((h+3)**3/(h+1)))
        op('0.71 0.26 0.095 RG 0.053 w [0.09 0.10] 0 d')
        line(-2,-5.72,-2,5.72)
    else:
        op('0.17 0.41 0.6 RG 0.065 w [0.23 0.11] 0 d')
        ring(2,0,sqrt(27))
        op('0.69 0.27 0.10 RG 0.068 w [0.08 0.10] 0 d')
        ring(2.5,0,4.5)
        op('[] 0 d 0.69 0.27 0.10 RG 0.041 w')
        line(-2,0,7,0)
        op('0.17 0.41 0.6 RG')
        line(2,-sqrt(27),2,sqrt(27))
        for color,x in [('0.17 0.41 0.6',2),('0.69 0.27 0.10',2.5)]:
            op(color+' rg')
            ring(x,0,.112,True)
    op('0.065 0.115 0.155 RG [] 0 d 0.084 w 1 j')
    edge(False)
    if not panel:
        op('0.71 0.26 0.095 RG 0.125 w')
        line(-2,-sqrt(3),-2,sqrt(3))
    else:
        for x,y in [(-2,0),(7,0),(2,sqrt(27)),(2,-sqrt(27))]:
            op('0.065 0.115 0.155 rg')
            ring(x,y,.118,True)
    op('Q')
stream = ('\n'.join(ops)+'\n').encode('ascii')
objects=[b'<< /Type /Catalog /Pages 2 0 R >>',
         b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
         b'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 416 174] /Resources << >> /Contents 4 0 R >>',
         b'<< /Length %d >>\nstream\n'%len(stream)+stream+b'endstream']
doc = bytearray(b'%PDF-1.4\n')
offsets=[]
for k, obj in enumerate(objects,1):
    offsets.append(len(doc))
    doc.extend(b'%d 0 obj\n'%k+obj+b'\nendobj\n')
xref=len(doc)
doc.extend(b'xref\n0 5\n0000000000 65535 f \n')
for off in offsets:
    doc.extend(b'%010d 00000 n \n'%off)
doc.extend(b'trailer\n<< /Size 5 /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n'%xref)
Path(__file__).with_name('disks.pdf').write_bytes(doc)

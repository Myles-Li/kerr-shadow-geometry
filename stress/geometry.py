"""Check the disk geometry, signed-spin counterexample and scale ambiguity."""
import sympy as S


def check(label, lhs, rhs):
    if S.cancel(lhs-rhs) != 0:
        raise ArithmeticError(label)
    print("PASS", label)


print("SymPy", S.__version__)
r, s, J, x, y, z, k, w = S.symbols("r s J x y z k w")
q, d2, t = J-s**2, 1-J, r-1
X = (r**3-3*r**2+J*(r+1))/(s*t)
Y2 = 4*r**2*(t**2-d2)/t**2 - (X+s)**2
G = X**2+Y2
b = s*(r+1)/t
B = 4*r*(r**2-q)/t**2
check("horizontal parametrization", X.diff(r), 2*(t**3+d2)/(s*t**2))
check("lifted graph slope", G.diff(r), 2*b*X.diff(r))
check("second derivative in x", (2*b).diff(r)/X.diff(r), -2*s**2/(t**3+d2))
check("tangent slack = disk slack", G+2*b*(x-X)-x**2-y**2, B-(x-b)**2-y**2)
h = 2/z-1
D = (h+3)**3/(h+1) - q*(h+3)*(h+1) - (x-2*s-s*h)**2 - y**2
check("same family as in manuscript", D, (B-(x-b)**2-y**2).subs(r,1+z))
check("extremal endpoint", S.cancel(Y2.subs(J,1)).subs(r,1), 8-s**2-4/s**2)
check("missing side at extremality", S.cancel((z*D).subs(J,1)).subs(z,0), 8+4*s*x)
rho = S.symbols("rho")
Q = 2+s*x+k**2+z+(k**2+d2)/z-rho*k
check("radial tangent (w^2=k^2+d^2)", z*(Q-(2+s*x+k**2+2*w-rho*k))-(w-z)**2, k**2+d2-w**2)
kstar = rho*z/(2*(z+1))
check("square in k", Q-Q.subs(k,kstar), (1+1/z)*(k-kstar)**2)
check("radial dual value", S.cancel(Q.subs(k,kstar)).subs(rho**2,(x+s)**2+y**2), D/(2*(h+3)))
# Opposite signs. Also use a point strictly inside the faster shadow.
for U in (S.Integer(5), S.Rational(499,100)):
    a = -S.sqrt(2)/2
    Fsmall = 4+a**2 + a*(U+2*a) - (U+3*a)*S.sqrt(a**2)
    check("slower signed spin at r=2, u="+str(U), Fsmall, 7-S.sqrt(2)*U)
    if not (Fsmall < 0):
        raise ArithmeticError("outside test failed")
    Ffast = r**2+1+U+2 - (U+3)*(r-1)
    check("extremal spin, u="+str(U), Ffast, (r-(U+3)/2)**2+(U+3)*(5-U)/4)
# Sharp upper bound using only the old parametric contour.
check("shifted squared gap on exterior branch",
      27-3*q-((X-2*s)**2+Y2), (r-3)**2*(2+d2/t**2))
# Noncircular double solution with unknown inclination and scale. t_* solves t^3+9t^2=16.
v = S.symbols("v")
u = S.CRootOf(v**3+9*v**2-16, 2)
vb = S.sqrt(2*(u+2)**3/(u*(u+1)))
kappa = (3+S.sqrt(3))/vb
ja = (4*kappa**2-1)*S.sqrt(1-kappa**2)
for label, value in (("V_B",vb),("ratio",kappa),("equatorial j_A",ja),("relative angular scale",vb/S.sqrt(27))):
    print(label, value.evalf(18))

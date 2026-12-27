"""Exact polynomial checks for the Kerr capture disk comparison. CPU only."""
from platform import python_version

import sympy as sp

print(f"Python {python_version()}, SymPy {sp.__version__}")
A, s, u, y, b, k, t, w, h, X, rho = sp.symbols("A s u y b k t w h X rho")
# A is the square of the dimensionless spin.
q = A - s**2
x = u + 2*s
D2 = u**2 + y**2
k2 = (x + s)**2 + y**2


def check(label, expr):
    residue = sp.cancel(expr)
    if residue != 0:
        raise ValueError(f"{label} failed with residue {sp.factor(residue)}")
    print("OK", label)


def G(r):
    return 4*r**3 - ((r-1)*u + (r-3)*s)**2 - (r-1)**2*y**2 - 4*r*q


F = (1+w)**2 + A + s*x - b*k
identity = G(1+t) + (2*(1+t)*b-t*k)**2 - 4*(1+t)*(t*F + (t-w)**2)
check("radial equivalence", sp.expand(identity).subs({k**2:k2, w**2:b**2+1-A}))
check("zero k", G(1+t).subs({u:-3*s, y:0})
      - 4*(1+t)*(t*(2 + t - s**2) + 1-A))


def B(v):
    return (v+3)**3/(v+1) - q*(v+3)*(v+1)


gap = B(h) - (u-h*s)**2 - y**2
check("disk reparametrization", G((h+3)/(h+1)) - 4*gap/(1+h)**2)
check("disk pair", B(-h)-B(h)-8*h*(q+2*h**2/(1-h**2)))
check("gap expansion", gap - ((1-A)*h**2 + (8-4*q+2*s*u)*h
      + 19-3*q + 8/(1+h) - D2))
check("outer radius", gap.subs(h,0) - (27-3*q-D2))

a0 = X*(3-X**2)/2
R = X*(9-X**2)/2
check("inner certificate", ((4*h+3)*(B(h)-(R+h*s)**2)
      - ((4*h+3)*s-h*R)**2 - (h+3)/(h+1) * ((h+3)-X**2*(h+1))**2
      * ((4-X**2)*h+3-X**2)).subs(A,a0**2))
check("equatorial contact",
      gap.subs({h:(3-X**2)/(X**2-1), A:a0**2, s:a0, u:-R, y:0}))
check("horizon radius", 4*(1-a0**2)-(X**2-1)**2*(4-X**2))
check("inner deficit", X**2*(27-R**2)-a0**2*(12-X**2))
check("equatorial top", gap.subs({A:s**2,u:0,y:sp.sqrt(27)}) -
      h**2*(1-s**2+8/(h+1)))
check("extremal left face", gap.subs({A:1,u:-2*(1+s**2)/s}) -
      (8-s**2-4/s**2-y**2+8/(h+1)))
check("extremal right edge", gap.subs({A:1,s:1,u:5,y:0}) -
      2*(3*h+1)**2/(h+1))
check("one-sided counterexample", gap.subs({A:1,s:1,u:sp.sqrt(27),y:0})
      - (8*h**2/(1+h)+2*h*sp.sqrt(27)))

# Independent substitution of the double-root formulas in the radial screen map.
delta = rho**2 - 2*rho + A
sx = 2*rho*delta/(rho-1)-rho**2-A
boundary_D2 = 4*rho**2*delta/(rho-1)**2 - 6*(sx+s**2) + 9*s**2
check("external critical orbit", boundary_D2 -
      (27-3*q-(2+(1-A)/(rho-1)**2)*(rho-3)**2))
check("direct upper certificate", sp.expand(
      27-3*q-3*(w-2)**2+(k-3*b)**2-D2-6*F
      ).subs({k**2:k2,w**2:b**2+1-A}))
print("All identities passed. Signs, domains and physical interpretation require the accompanying argument.")

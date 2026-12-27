"""Exact algebra checks for Capture.md. Python 3, SymPy 1.14.0, CPU only.

Run from this directory with python -B check_capture.py.
Checks identities and selected failure cases, not completeness of the proof.
"""

import sys

import sympy as sp


def check(label, lhs, rhs=0):
    difference = sp.cancel(lhs - rhs)
    if difference != 0:
        difference = sp.simplify(difference)
    if difference != 0:
        raise ArithmeticError(f"{label}: nonzero residual {difference}")
    print("OK", label)


def main():
    print(f"Python {sys.version.split()[0]}, SymPy {sp.__version__}")
    r, a, s, b, d, x, y, E, L, K, pt, pr = sp.symbols("r a s b d x y E L K ptheta pr")
    A = r**2 + a**2
    delta = A - 2*r
    sigma = A - a**2 * s**2  # s = sin(theta)
    H = A*E - a*L
    R = H**2 - delta*K

    # Direct inversion of the t,phi block of the line element.
    block = sp.Matrix([
        [-delta + a**2*s**2, a*s**2*(delta-A)],
        [a*s**2*(delta-A), A**2*s**2-a**2*delta*s**4]
    ])/sigma
    momentum = sp.Matrix([-E, L])
    original = sigma * momentum.dot(block.inv() * momentum) + delta*pr**2 + pt**2
    angular = pt**2 + (L/s-a*E*s)**2
    separated = delta*pr**2 - H**2/delta + angular
    check("Hamiltonian separation", original, separated)
    check("Mino time derivative of t", -sp.diff(separated, E)/2,
          A*H/delta + a*(L-a*E*s**2))
    check("Mino time derivative of phi", sp.diff(separated, L)/2,
          a*H/delta + L/s**2-a*E)
    acceleration = sp.diff(delta, r)*delta*pr**2 - delta*sp.diff(separated, r)/2
    check("radial acceleration on the null level",
          sp.expand(acceleration).subs(pr**2, R/delta**2), sp.diff(R, r)/2)
    check("regular retarded-coordinate factor", H**2 - R, delta*K)

    xi = -x*s
    eta = y**2 + (x**2-a**2)*(1-s**2)
    rho2 = (x+b)**2 + y**2
    check("screen map to radial constant", eta+(xi-a)**2, rho2.subs(b, a*s))
    H_screen = A + b*x
    D2 = (x-2*b)**2 + y**2
    check("completed radial square (mixed terms cancel)",
          6*H_screen, rho2+9*delta+27-3*(a**2-b**2)-D2-3*(3-r)**2)
    check("strict convexity factor", sp.diff(sp.sqrt(delta), r, 2),
          -(1-a**2)/delta**sp.Rational(3, 2))

    J = r**3 - 3*r**2 + a**2*(r+1)
    xp = J/(b*(r-1))
    radial_rho = 2*r*sp.sqrt(delta)/(r-1)
    q = (xp+b)/radial_rho
    critical = {x: xp, K: radial_rho**2}
    potential = H_screen**2-delta*K
    check("exterior critical R", potential.subs(critical))
    check("exterior critical R prime", sp.diff(potential, r).subs(critical))
    r0 = sp.symbols("r0")
    critical_at_r0 = {v: expr.subs(r, r0) for v, expr in critical.items()}
    check("global exterior factorization", potential.subs(critical_at_r0),
          (r-r0)**2*((r+r0)**2 - 4*r0*delta.subs(r, r0)/(r0-1)**2))
    check("critical eta", radial_rho**2 - (-b*xp/a-a)**2,
          r**3*(4*a**2-r*(r-3)**2)/(a**2*(r-1)**2))
    check("rho derivative", sp.diff(radial_rho, r),
          2*sp.sqrt(delta)/(r-1)+2*r*(1-a**2)/(sp.sqrt(delta)*(r-1)**2))
    check("x derivative", b*sp.diff(xp, r), sp.sqrt(delta)*sp.diff(radial_rho, r))
    check("visible cosine derivative", sp.diff(q, r),
          sp.diff(radial_rho, r)*(r**2+a**2-b**2)/(b*radial_rho**2))
    check("axis radius derivative", sp.diff(A/sp.sqrt(delta), r),
          J/delta**sp.Rational(3, 2))
    check("axial h test", J.subs({r: 1+d, a: sp.sqrt(1-d**2)}), -2*d*(1+d))
    check("axial h derivative", sp.diff(J, r).subs({r: 1+d, a: sp.sqrt(1-d**2)}),
          -2*(1-d**2))

    critical_h = potential.subs({a: 1, x: -2/b})
    check("extremal horizon root", critical_h, (r-1)**2*((r+1)**2-K))
    check("NHEKline endpoints", 4-(-2/b+b)**2, 8-b**2-4/b**2)
    check("threshold angle", (8-b**2-4/b**2).subs(b, sp.sqrt(3)-1))
    check("spurious horizon root at (-2,2)", critical_h.subs(K, 5),
          (r-1)**2*(r+1-sp.sqrt(5))*(r+1+sp.sqrt(5)))
    check("triple endpoint at (-2,sqrt(3))", critical_h.subs(K, 4), (r-1)**3*(r+3))
    check("invisible eta=0 point at i=pi/4", sp.Rational(1, 2)-(-7)**2, -sp.Rational(97, 2))

    T2 = 4-d**2
    ell2 = sp.Rational(3, 2)*(1+d)
    t = 3-r
    check("radial tangent square", (T2-2*t)**2-T2*((r-1)**2-d**2), d**2*t**2)
    check("delta factor", T2-ell2, (1-d)*(d+sp.Rational(5, 2)))
    check("worst radius coefficient", (sp.Rational(7, 2)-d)-(1+d)*(2-d)**2/T2,
          (5+d/2)/(2+d))
    check("final positive polynomial", 3*(10+d)**2-50*(1+d)*(4-d**2),
          (10-7*d)**2+4*d**2+50*d**3)
    u = sp.symbols("u", real=True)
    radial = 2 + 2*sp.cos(u)
    area = sp.integrate(16*(radial-1)*radial*sp.sin(u)**2, (u, 0, 2*sp.pi/3))
    check("extremal equatorial area", area, 15*sp.sqrt(3)+16*sp.pi)
    print("A/(27*pi) =", (area/(27*sp.pi)).evalf(18))
    print("All symbolic checks passed.")


if __name__ == "__main__":
    main()

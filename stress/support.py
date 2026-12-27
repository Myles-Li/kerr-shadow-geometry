"""Adversarial comparison of Kerr widths, support and fixed-scale inversion.

Run python -B support.py. Read only rational case inputs from enclose.py.
mpmath numbers are stress tests and do not certify error bounds.
"""
from mpmath import mp
from enclose import CASES


def real(q):
    return mp.mpf(q.numerator)/q.denominator


def bisect(test, left, right, bits=345):
    """test is false to the left of a unique crossing, true to the right."""
    for _ in range(bits):
        m = (left+right)/2
        if test(m):
            right = m
        else:
            left = m
    return (left+right)/2


def orbit(p, s, bits=345):
    """Visible spherical orbits in t = r-1. Include the horizon end at t = 0."""
    D, q = 1-p, p-s*s
    if not s:
        t = bisect(lambda z: z*(z*z-3+p) >= 2*D, mp.one, mp.mpf(3), bits)
        radius = 2*(1+t)*mp.sqrt(1-D/t**2)
        return (lambda c: radius), 1+t, 1+t

    def x(t):
        return (t*t-2-D-(2*D/t if D else 0))/s

    def y2(t):
        eta = (1+t)**3 * (3-t-(4*D/t**2 if D else 0))/p
        return eta+q-(q/p)*x(t)**2

    t0 = bisect(lambda z: x(z) >= 0, mp.sqrt(D), mp.mpf(4), bits)
    assert y2(t0) > 0
    tl = (mp.zero if not D and y2(mp.zero) >= 0 else
          bisect(lambda z: y2(z) >= 0, mp.sqrt(D), t0, bits))
    tr = bisect(lambda z: y2(z) <= 0, t0, mp.mpf(4), bits)

    def support(c):
        if abs(c) == 1:
            return c * (x(tr if c > 0 else tl)-2*s)
        d = mp.sqrt(1-c*c)

        def passed(t):
            # derivative in x of c*x + d*y(x), multiplied by 2*y
            dy2 = 4*s*(1+1/t)-2*(x(t)+s)
            return 2*c*mp.sqrt(max(mp.zero, y2(t))) + d*dy2 <= 0

        t = bisect(passed, tl, tr, bits)
        assert y2(t) > 0
        return c*(x(t)-2*s) + d*mp.sqrt(y2(t))
    return support, 1+tl, 1+tr


def disk(q, k, bits=345):
    """Support from an active circle. k = s * cos(normal)."""
    if k < 0 and abs(k*k+q-1) < mp.mpf('1e-84') and -k >= mp.sqrt(3)-1:
        return -2/k-2*k
    c = 4*k*k

    def passed(t):
        z = t*(t*t-3+q)-2*(1-q)
        if k == 0:
            return z >= 0
        if k > 0 and z < 0:
            return False
        if k < 0 and z >= 0:
            return True
        b = c*(1+t)*((1+t)**2-q)
        return z*z >= b if k > 0 else z*z <= b

    t = bisect(passed, mp.zero, mp.mpf(4), bits)
    return ((2-t)*k + 2*mp.sqrt((1+t)*((1+t)**2-q)))/t


def invert(H, W):
    """Input H and W only. Resolve p=a^2 and s=a sin(i) up to reflection."""
    r = bisect(lambda z: 32*z**3 >= H**2*(z*z-1), 1+mp.sqrt(2), mp.mpf(3))
    q = r*r*(3-r)/(r+1)
    if q < mp.mpf('1e-84'):
        q = mp.zero
    if 1-q < mp.mpf('1e-84'):
        q = mp.one
    s0 = mp.sqrt(1-q)

    def width(s):
        return disk(q, s, 210)+disk(q, -s, 210)

    tol = mp.mpf('1e-54')
    low, high = width(s0), width(mp.zero)
    if W > high+tol or W < low-tol:
        raise ValueError('No physical solution')
    if abs(W-high) < tol:
        s = mp.zero
    elif abs(W-low) < tol:
        s = s0
    else:
        s = bisect(lambda z: width(z) <= W, mp.zero, s0, 148)
    return q+s*s, s


def fixed_derivative(p, s, rl, rr):
    """Central finite difference of orbit widths at fixed spin."""
    if not 0 < s < mp.sqrt(p):
        return None
    q = p-s*s
    predicted = 2*q*(1/(rr*rr-q)-1/(rl*rl-q))

    def W(v):
        f = orbit(p, v)[0]
        return f(1)+f(-1)
    step = mp.mpf('1e-34')
    measured = (W(s+step)-W(s-step))/(2*step)
    assert predicted < 0 and measured < 0
    return abs(measured/predicted-1)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable all comparisons.')
    mp.dps = 134
    cs = tuple(map(mp.mpf, ('0', '0.6', '0.9', '0.9999999999999999', '1')))
    print('case,H,W,H_minus_W,support_abs_error,spin2_abs_error,s_abs_error,'
          'derivative_rel_error,rounded_equal')
    for name, a2, sin2 in CASES:
        p, s, q = real(a2), mp.sqrt(real(a2*sin2)), real(a2*(1-sin2))
        f, rl, rr = orbit(p, s)
        discrepancy = mp.zero
        widths = []
        for c in cs:
            pos, neg = f(c), f(-c)
            discrepancy = max(discrepancy, abs(pos-disk(q, s*c)), abs(neg-disk(q, -s*c)))
            widths.append(pos+neg)
        H, W = widths[0], widths[-1]
        assert discrepancy < mp.mpf('1e-69'), (name, discrepancy)
        assert all(x > y if s else x == y for x, y in zip(widths, widths[1:]))
        p1, s1 = invert(H, W)
        ep, es = abs(p1-p), abs(s1-s)
        assert max(ep, es) < mp.mpf('1e-42'), (name, ep, es)
        err = fixed_derivative(p, s, rl, rr)
        assert err is None or err < mp.mpf('1e-36'), (name, err)
        print(name, *(mp.nstr(x, 34) for x in (H, W, H-W)),
              *(mp.nstr(x, 5) for x in (discrepancy, ep, es)),
              mp.nstr(err, 5) if err is not None else '', int(float(H) == float(W)),
              sep=',', flush=True)


if __name__ == '__main__':
    main()


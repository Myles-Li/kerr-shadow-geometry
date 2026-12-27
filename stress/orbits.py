"""Independent cross-check by quadrature along the visible spherical orbits.

Only the case list and decimal polygon bounds are read from the enclosure path.
mpmath estimates are diagnostic, without an interval guarantee.
"""
import csv
from pathlib import Path
from mpmath import mp
from enclose import CASES


def real(q):
    return mp.mpf(q.numerator)/q.denominator


def bisect(f, left, right):
    assert f(left) <= 0 <= f(right)
    for _ in range(mp.prec+3):
        m = (left+right)/2
        if m == left or m == right:
            break
        if f(m) < 0:
            left = m
        else:
            right = m
    return (left+right)/2


def curve(spin2, sin2):
    p, s = real(spin2), real(sin2)
    q = p*s
    D = real(1-spin2)
    B = mp.sqrt(q)
    if not p:
        return mp.mpf(1), -mp.sqrt(27), mp.sqrt(27), mp.mpf(0)
    # t = r-1. Equations for x,y^2 from xi,eta; no h minimization.
    def numerator(t):
        return t*t - 2 - D - (2*D/t if D else 0)

    def eta(t):
        return (1+t)**3*(3-t-(4*D/t**2 if D else 0))/p

    t0 = bisect(numerator, mp.sqrt(D), mp.mpf(4))
    if not B:
        radius2 = p+eta(t0)
        return radius2/27, -mp.sqrt(radius2), mp.sqrt(radius2), mp.mpf(0)

    def x(t):
        return numerator(t)/B

    def y2(t):
        return eta(t) + p-q - (1-s)*x(t)**2

    if not D and y2(mp.mpf(0)) >= 0:
        L = mp.mpf(0)
        seg = mp.sqrt(y2(L))
    else:
        L = bisect(y2, mp.sqrt(D), t0)
        seg = mp.mpf(0)
    R = bisect(lambda t: -y2(t), t0, mp.mpf(4))
    assert L < R and y2(t0) > 0
    # sin^2 endpoint substitution. Resolve near-horizon layers in log t.
    logstep = mp.log(R/L) if L and L < R/8 else None
    scale = mp.pi/2
    def integrand(u):
        z = mp.sin(scale*u)**2
        dz = scale*mp.sin(mp.pi*u)
        if logstep is None:
            t = L + (R-L)*z
            dt = (R-L)*dz
        else:
            t = L*mp.exp(logstep*z)
            dt = t*logstep*dz
        yy = y2(t)
        assert yy > -mp.mpf('1e-26'), (t, yy)
        dx = (2*t+(2*D/t**2 if D else 0))/B
        return 2*mp.sqrt(max(0, yy))*dx*dt

    area = mp.quadts(integrand, [0, mp.mpf('.5'), 1], maxdegree=8)
    return area/(27*mp.pi), x(L), x(R), seg


def main():
    with Path(__file__).with_name('polygon.csv').open(encoding='utf-8-sig') as f:
        rows = list(csv.DictReader(f))
    mp.dps = 99
    print('case,ratio,ratio_minus_entropy,one_minus_ratio,xmin,xmax,line_half_height,abs_change_61_93')
    for (name, p, s), row in zip(CASES, rows, strict=True):
        assert (name, str(p), str(s)) == (row['case'], row['spin2'], row['sin2'])
        with mp.workdps(61):
            approx = curve(p,s)[0]
        with mp.workdps(93):
            ratio, xmin, xmax, line = curve(p,s)
        err = abs(ratio-approx)
        assert err < mp.mpf('1e-31'), (name, err)
        assert mp.mpf(row['lo1024']) < ratio < mp.mpf(row['hi1024'])
        if name == 'extreme-equator':
            assert abs(ratio-(15*mp.sqrt(3)+16*mp.pi)/(27*mp.pi)) < mp.mpf('1e-55')
            assert abs(xmin+2) < mp.eps and abs(xmax-7) < mp.mpf('1e-80')
        if name == 'extreme-pole':
            assert abs(ratio-4*(1+mp.sqrt(2))**2/27) < mp.mpf('1e-55')
        if name in ('extreme-above','extreme-equator'):
            assert line > 0
        else:
            assert line == 0
        gap = ratio-(1+mp.sqrt(real(1-p)))/2
        assert (p == 0 and ratio == 1) or (gap > 0 and ratio < 1)
        print(name, mp.nstr(ratio, 40), mp.nstr(gap, 14), mp.nstr(1-ratio, 14),
              mp.nstr(xmin,28), mp.nstr(xmax,28), mp.nstr(line,12),
              mp.nstr(err,4), sep=',', flush=True)


if __name__ == '__main__':
    main()

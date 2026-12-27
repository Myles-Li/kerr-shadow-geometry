"""Counterexamples to shortcuts and numerical regressions. Python standard library."""
from fractions import Fraction as Q
from enclose import CRIT_HI, CRIT_LO, Radial, T


def line_y2(q):
    return 8-q-4/q


def support_test():
    """Check the stronger inner disk directly, without angular optimization."""
    angles = [Q(0), Q(1,10**12), Q(1,2), Q(3,4), Q(1)]
    cosines = [Q(-1), Q(-15,17), Q(-3,5), Q(0), Q(3,5), Q(15,17), Q(1)]
    count = 0
    for w in [Q(0), Q(1,10**12), Q(1,3), Q(1,2), Q(99,100), 1-Q(1,10**12), Q(1)]:
        a, d = 2*w/(1+w*w), (1-w*w)/(1+w*w)
        assert a*a + d*d == 1
        for s in angles:
            for b in {a*s, -a*s}:
                radius2 = 9*(2+d-b*b/4)
                assert radius2 - 27*(1+d)/2 >= 9*(1-d)**2/4
                vals = [Q(0), Q(1,100), Q(1,2), Q(2,3), Q(4,5), Q(99,100), 1-Q(1,10**12)]
                for z in vals:
                    h, t = 2*d*z/(1-z*z), d*(1+z*z)/(1-z*z)
                    if not d:
                        h = t = z/(1-z)
                    assert t*t == d*d+h*h
                    for c in cosines:
                        cap = h*h + 2*t + 2-b*b - 3*b*(h*c-b)
                        u2 = h*h-2*h*b*c+b*b
                        assert cap >= 0 and cap*cap >= radius2*u2
                        count += 1
    return count


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    a, b = CRIT_LO, CRIT_HI
    assert line_y2(a) < 0 < line_y2(b)
    print('Extreme Kerr, sin(theta)^2 just below and above the line threshold')
    for q in (a, b):
        print('  sin2 =', q, 'exact sign =', ('+' if line_y2(q)>0 else '-'),
              'reference =', float(line_y2(q)), 'binary64 =', line_y2(float(q)))
    assert float(a) == float(b)

    d = Q('1e-12')
    p = 1-d*d
    r = 1+2*d
    exact = r**3*(4*p-r*(r-3)**2)/(p*(r-1)**2)
    z, P = float(r), float(p)
    naive = z**3*(4*P-z*(z-3)**2)/(P*(z-1)**2)
    assert exact == r**3*(3-2*d-4*d*d/(2*d)**2)/p
    print('Near-extreme equator, 1-a^2 = 1e-24, r = 1+2e-12')
    print('  eta exact =', exact, 'reference =', float(exact), 'binary64 =', naive)
    assert P == 1.0 and exact > 2

    # Extreme equator. (7,0) is the exterior right endpoint. (-2,0) is on the line.
    right, left, center = 7, -2, 2
    assert (right-center)**2 <= 27 < (right+center)**2
    assert (left+center)**2 < Q(27,2) < (left-center)**2
    print('Wrong-center control at x=7: squared distance', (right+center)**2,
          '> 27. Correct center gives', (right-center)**2)
    # x = -2 - epsilon, r = sqrt(1+epsilon) gives P = 0 and R < 0.
    # Choose rational r and epsilon, contrast x = -2 exactly.
    r = 1 + d
    eps = r*r-1
    def potential(x):
        return (r*r + 1+x)**2-(r-1)**2*(x+1)**2
    assert potential(-2-eps) < 0 < potential(-2) < potential(-2+eps)
    print('Line control: sign of radial potential at r = 1+1e-12 for x=-2-e, -2, -2+e is -,+,+')
    # At r=4 for a=1, eta=0, xi=-7. Below the equator the orbit can be invisible.
    y2 = Q(1,2)-49
    assert y2 < 0
    print('Wrong visibility control at theta=pi/4, r=4: eta=0 but y^2 =', y2)
    # Tamper with an inner vertex in shifted coordinates X=x+B.
    ext = Radial(Q(1), Q(1))
    assert ext.certify(-T, T, 0, 0)
    assert not ext.certify(-T, T+1, 0, 0)
    assert ext.certify(T, 8*T, 3*T, 3*T)
    assert not ext.certify(T, 8*T+1, 3*T, 3*T)
    print('Tampered endpoint certificates rejected (one outward dyadic step on each side).')
    print('Stronger inner disk, exact rational supporting directions tested:', support_test())
    # Tilt corrections cannot simply be deleted in either estimate.
    assert 9*2 > (left-center)**2
    assert 3*8 < 27  # x=2, y^2=27 at a=1, theta=pi/2, r=3
    print('Deleting the inclination terms breaks both stronger disk bounds in the extreme equatorial case.')


if __name__ == '__main__':
    main()

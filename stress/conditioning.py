"""Compare singular limits of Kerr widths with independently computed contacts.

Requires mpmath, support.py and enclose.py. Numerical diagnostics only.
"""
from mpmath import mp
from support import disk, orbit


def width(p, s, bits=475):
    f = orbit(p, s, bits)[0]
    return f(-1)+f(1)


def report(name, eps, shift, predicted, limit):
    assert shift > 0 and predicted > 0
    err = abs(shift/predicted-1)
    print(name, *(mp.nstr(x, 18) for x in (eps, shift, predicted, err)),
          int(float(limit+shift) == float(limit)), sep=',', flush=True)
    assert err < mp.mpf('0.03'), (name, eps, err)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable all comparisons.')
    mp.dps = 146
    print('limit,perturbation,observed_gap,leading_term,rel_error,rounded_equal')
    critical = mp.sqrt(3)-1
    for expo in (-6,-12,-24,-36):
        eps = mp.mpf(10)**expo
        for name, s0 in (('below',mp.mpf('0.6')), ('critical',critical),
                         ('above',mp.mpf('0.9')), ('equator',mp.one)):
            q = 1-s0*s0
            s = mp.sqrt(s0*s0-eps)
            base = width(mp.one,s0)
            gap = width(1-eps,s)-base
            if s0 < critical:
                rL = 1-s0+mp.sqrt(2-2*s0)
                rR = 1+s0+mp.sqrt(2+2*s0)
                pred = eps*(1/(rL-1)-1/(rR-1))/s0
            elif s0 == critical:
                pred = 12*mp.cbrt(eps/16)**2/s0
            else:
                Y = mp.sqrt(4-(s0-2/s0)**2)
                pred = Y*mp.sqrt(eps)/s0
            assert abs(gap+base-disk(q,s)-disk(q,-s)) < mp.mpf('1e-78')
            report('extreme-'+name,eps,gap,pred,base)

        q = mp.mpf('0.64')
        peak = orbit(q,mp.zero,475)
        H, t = 2*peak[0](0), peak[1]-1
        W = width(q+eps*eps,eps)
        pred = eps**2 * (H/2)/(1-q+t**3)
        report('pole-at-fixed-q',eps,H-W,pred,W)

        if expo < -24:
            # Deliberate under-resolution. Endpoint errors grow like 2**(-bits)/s.
            coarse_gap = H-width(q+eps*eps,eps,345)
            assert abs(coarse_gap/pred-1) > 1000
            continue
        a = mp.mpf('0.8')
        _, rL, rR = orbit(a*a,a,475)
        base = width(a*a,a)
        # epsilon is now cos(i). Use disks to retain the 4th-order term.
        s, q = a*mp.sqrt(1-eps**2), a*a*eps**2
        gap = disk(q,s,530)+disk(q,-s,530)-base
        pred = a**3*(rL**(-2)-rR**(-2))*eps**4/2
        report('equator-at-fixed-spin',eps,gap,pred,base)

    # A false continuation to r<1 underestimates the physical extremal width.
    assert abs(width(mp.one,mp.one)-9) < mp.mpf('1e-95')
    assert 4+2*mp.sqrt(2+2)+2*mp.sqrt(2-2) == 8


if __name__ == '__main__':
    main()


"""Exact rational enclosures for selected Kerr areas. Standard library only."""
from fractions import Fraction as Q
from math import isqrt, lcm

T = 1 << 92
ONE = Q(1)
SMALL = Q('1e-24')
CRIT_LO = Q('0.53589838486224541294')
CRIT_HI = Q('0.53589838486224541295')
assert (4-CRIT_LO)**2 > 12 > (4-CRIT_HI)**2

# Each input is (label, (a/M)^2, sin(theta)^2), all rational.
CASES = [
    ('zero', Q(0), ONE),
    ('slow', SMALL, ONE),
    ('ordinary', Q(16,25), Q(3,4)),
    ('pole', Q(16,25), Q(0)),
    ('near-pole', Q(16,25), SMALL),
    ('equator-19/20', Q(19,20)**2, ONE),
    ('equator-29/30', Q(29,30)**2, ONE),
    ('near-extreme', 1-SMALL, ONE),
    ('near-both', 1-SMALL, CRIT_HI),
    ('extreme-pole', ONE, Q(0)),
    ('extreme-45', ONE, Q(1,2)),
    ('extreme-below', ONE, CRIT_LO),
    ('extreme-above', ONE, CRIT_HI),
    ('extreme-equator', ONE, ONE),
]


def atan_bounds(n):
    # 1/n is positive and < 1. Stop after an even number of terms.
    lo = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(32))
    return lo, lo + Q(1, 65*n**65)


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
PI_LO, PI_HI = 16*a0-4*b1, 16*a1-4*b0   # Machin's identity


def ceil_div(x, y):
    assert y > 0
    return -(-x // y)


def sqrt_bounds(x, y):
    """floor and ceiling of sqrt(x/y), integers."""
    z = isqrt(x//y)
    return z, z + int(z*z*y != x)


class Radial:
    """Dyadic radial bounds, directions (C,Z,W) encode (C/W,Z/W)."""
    def __init__(self, spin2, sin2):
        assert 0 <= spin2 <= 1 and 0 <= sin2 <= 1
        b2 = spin2 * sin2
        L = self.L = lcm(spin2.denominator, b2.denominator)
        self.D = int(L*(1-spin2)) * T*T
        self.A = int(L*(2-b2)) * T*T
        self.B2 = int(L*b2) * T*T

    def point(self, C, Z, W):
        """Return numerators of inner radius, upper v, support h and upper g."""
        assert C*C + Z*Z == W*W and W > 0
        L, D, A = self.L, self.D, self.A
        v, vp = sqrt_bounds(self.B2*C*C, L*W*W)
        if C < 0:
            v, vp = -vp, -v
        H = self.choose_h(v)
        _, U = sqrt_bounds(H*H*L+D, L)
        if not H and not D and A + 2*v*L*T <= 0:
            inner = A // (-v*L)
        else:
            inner = 2*H + (2*H*T // U if U else 2*T)
        # Independently verify each proposed endpoint with a quadratic minorant.
        # This certificate does not depend on correctness of the optimizer.
        assert self.certify(v, inner, H, U)
        G = A + H*H*L + 2*U*T*L
        assert U >= 0 and U*U*L >= H*H*L+D
        return (inner, vp, H, G)

    def certify(self, v, R, H, U):
        """Certify g(h) >= (h-v/T)R/T for all h >= 0 using exact integers."""
        L, D, A = self.L, self.D, self.A
        if not U:
            H, U = 1, 1
        assert 0 <= H <= U and U > 0 and R >= 0
        z = 4*U*U*(A+L*v*R) - L*max(R*U-2*T*H, 0)**2
        return z >= 0 or z*z <= 64*T*T*L*U*U*D*(U*U-H*H)

    def choose_h(self, v):
        L, D, A = self.L, self.D, self.A
        if D == 0 and A + 2*v*L*T <= 0:
            return 0
        lo, hi = 0, 8*T
        while lo+1 < hi:
            H = (lo+hi)//2
            # Sign of g - (h-v/T) g' at h=H/T.
            # It is nonnegative iff p*sqrt((H*H*L+D)/L) + q >= 0.
            p = A - H*(H-2*v)*L
            q = 2*T*(D+H*v*L)
            if p >= 0:
                valid = q >= 0 or p*p*(H*H*L+D) >= q*q*L
            else:
                valid = q >= 0 and p*p*(H*H*L+D) <= q*q*L
            if valid:
                lo = H
            else:
                hi = H
        return lo

    def enclose(self, n):
        assert n >= 8
        half = [(n*n-i*i, 2*i*n, n*n+i*i) for i in range(n+1)]
        dirs = half + [(-c,z,w) for c,z,w in reversed(half[:-1])]
        vals = [self.point(*u) for u in dirs]
        lower, upper = 0, 0
        for i in range(2*n):
            c,z,w = dirs[i]
            c1,z1,w1 = dirs[i+1]
            dot, det, den = c*c1+z*z1, c*z1-z*c1, w*w1
            assert 0 < dot < den and 0 < det < den
            ri, vi, _, _ = vals[i]
            rj, vj, _, _ = vals[i+1]
            # Reflect the triangle across the horizontal axis.
            lower += det*ri*rj // den
            caps = []
            for vi0, vj0, (_, _, H, G) in (
                    (vi, vj, vals[i]), (vj, vi, vals[i+1])):
                if H > vi0 and H*dot > vj0*den:
                    r0 = ceil_div(G, self.L*(H-vi0))
                    r1 = ceil_div(G*den, self.L*(H*dot-vj0*den))
                    assert min(r0, r1) > 0
                    caps.append(ceil_div(det*r0*r1, den))
            assert caps, (dirs[i], dirs[i+1])
            upper += min(caps)
        assert 0 < lower <= upper
        return Q(lower, T*T*27)/PI_HI, Q(upper, T*T*27)/PI_LO


def fixed(x, up=False, places=12):
    m = 10**places
    n = ceil_div(x.numerator*m, x.denominator) if up else x.numerator*m // x.denominator
    return f'{n//m}.{n%m:0{places}d}'


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable all certificate checks.')
    print('case,spin2,sin2,lo128,hi128,lo1024,hi1024,strict_by_polygon')
    for name, spin2, sin2 in CASES:
        model = Radial(spin2, sin2)
        a,b = model.enclose(128)
        lo,hi = model.enclose(1024)
        assert a <= lo < hi <= b
        yes = 2*lo > 1 and (2*lo-1)**2 > 1-spin2 and hi < 1
        assert yes == (name not in ('zero','slow'))
        print(name, spin2, sin2, fixed(a), fixed(b,True), fixed(lo),
              fixed(hi,True), yes, sep=',', flush=True)


if __name__ == '__main__':
    main()

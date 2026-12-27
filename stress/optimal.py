"""Enclose the two free-center radii and their contacts. Standard library only.

The root tests use the radial equations. Disk slack is evaluated independently.
All inputs are rational spin and sine squares, including the endpoint cases.
"""
from fractions import Fraction as Q
from math import isqrt
from enclose import CASES


class Interval:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        v = interval(other)
        return Interval(self.lo+v.lo, self.hi+v.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        v = interval(other)
        a, b, c, d = self.lo*v.lo, self.lo*v.hi, self.hi*v.lo, self.hi*v.hi
        return Interval(min(a,b,c,d), max(a,b,c,d))

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = interval(other)
        assert v.lo > 0
        return self * Interval(1/v.hi, 1/v.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def square(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(self.lo**2,self.hi**2)
        return Interval(lo, max(self.lo**2,self.hi**2))

    def sqrt(self, scale):
        assert self.lo >= 0
        a = isqrt((self.lo*scale**2).__floor__())
        b = isqrt((self.hi*scale**2).__floor__())
        if b*b < self.hi*scale**2:
            b += 1
        answer = Interval(Q(a,scale),Q(b,scale))
        assert 0 <= answer.lo and answer.lo**2 <= self.lo <= self.hi <= answer.hi**2
        return answer

    def zero_possible(self):
        assert self.lo <= 0 <= self.hi

    def decimal(self, places):
        factor = 10**places
        a = (self.lo*factor + Q(1,2)).__floor__()
        b = (self.hi*factor + Q(1,2)).__floor__()
        assert a == b
        return ('-' if a < 0 else '') + f'{abs(a)//factor}.{abs(a)%factor:0{places}d}'


def interval(v):
    return v if isinstance(v, Interval) else Interval(v)


def root(sign_test, bits):
    left, right = Q(0), Q(4)
    assert sign_test(left) <= 0 < sign_test(right)
    for _ in range(bits+2):
        mid = (left+right)/2
        result = sign_test(mid)
        if result < 0:
            left = mid
        elif result > 0:
            right = mid
        else:
            return Interval(mid)
    return Interval(left, right)


def endpoint_sign(t, D, b2, side):
    # Sign of z - 2 side b (1+t) sqrt(t^2-D), with b >= 0.
    if t*t <= D:
        return -1
    z = t*(t*t-2-D+b2)-2*D
    rhs2 = 4*b2*(1+t)**2*(t*t-D)
    if side > 0:
        return -1 if z < 0 else z*z-rhs2
    return 1 if z > 0 else rhs2-z*z


def geometry(p, sin2, bits):
    assert 0 <= p <= 1 and 0 <= sin2 <= 1
    scale = 1 << bits
    D, b2 = 1-p, p*sin2
    q = p-b2
    b = interval(b2).sqrt(scale)
    face = D == 0 and (2-b2)**2 <= 4*b2

    def check_contact(x, y2, t, horizon=False):
        # Test F=0 and the exterior critical-point equation in radial variables.
        k2 = (x+b).square()+y2
        k = k2.sqrt(scale)
        delta_root = (t.square()-D).sqrt(scale)
        ((1+t).square()+p+b*x-delta_root*k).zero_possible()
        if horizon:
            assert t.lo == t.hi == 0 and k2.hi <= 4
            return
        assert delta_root.lo > 0
        (2*(1+t)*delta_root-t*k).zero_possible()
        # Cross-check contact in the independent disk parametrization.
        h = 2/t-1
        u = x-2*b
        j = D*h.square()+(8-4*q+2*b*u)*h+19-3*q+8/(1+h)-u.square()-y2
        j.zero_possible()
        (2*D*h+8-4*q+2*b*u-8/(1+h).square()).zero_possible()

    def endpoint(side):
        if side == -1 and face:
            t, x = Interval(0), -2/b
            check_contact(x, Interval(0), t, horizon=True)
        else:
            t = root(lambda t: endpoint_sign(t,D,b2,side), bits)
            k = 2*(1+t)*(1-D/t.square()).sqrt(scale)
            x = -b + side*k
            check_contact(x, Interval(0), t)
        return t, x

    tl, xl = endpoint(-1)
    tr, xr = endpoint(1)
    ui = (xl+xr)/2-2*b
    ri = (xr-xl)/2
    # The maximum-height orbit solves this cubic independently of the endpoints.
    top = root(lambda t: t*(t*t-3+q)-2*(1-q), bits)
    assert top.lo > 1
    height = 2*(1+top)*(1-(1-q)/top.square()).sqrt(scale)
    h0 = 2/top-1
    uo = b*h0
    xtop = uo+2*b
    check_contact(xtop, height.square(), top)
    (2*(1-q)*h0+8-4*q-8/(1+h0).square()).zero_possible()
    # A necessary condition for containment of the proposed inner disk.
    if b2 == 0:
        assert max(ri.lo,height.lo) <= min(ri.hi,height.hi)
    else:
        assert (uo-ui).square().hi < (height-ri).square().lo and height.lo > ri.hi
    kind = 'disk' if b2 == 0 else ('horizon' if face else 'orbit')
    return kind, dict(t_left=tl, t_right=tr, x_left=xl, x_right=xr, inner_u=ui,
                      inner_radius=ri, t_top=top, x_top=xtop, outer_u=uo,
                      outer_radius=height, h_min=h0)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable interval checks.')
    for index, (name,p,sin2) in enumerate(CASES):
        kind, row = geometry(p, sin2, 256)
        other_kind, fine = geometry(p, sin2, 352)
        assert kind == other_kind
        for key, a in row.items():
            b = fine[key]
            assert a.lo <= b.lo <= b.hi <= a.hi
            assert a.hi-a.lo < Q('1e-55')
            assert a.decimal(45) == b.decimal(45)
        if index == 0:
            print('case','left_kind',*row,sep=',')
        print(name,kind,*(v.decimal(45) for v in fine.values()),sep=',')


if __name__ == '__main__':
    main()

# Support, inversion, and singular limits

I use $M=1$, $0\le a\le1$, $s=a\sin i\ge0$, $q=a^2-s^2$, $D=1-a^2$, $u=x-2s$. The physical input is the closed capture set in the disk representation. This audit compares that representation against the exterior spherical-orbit formulas with the limiting horizon face. It does not resolve the separate physical derivation of the disk representation. The fixed-scale data are the full directional widths $H$ and $W$, in units of mass.

## Support and uniqueness

Write $G(h)=\sqrt{B_q(h)}$ and $F_q(k)=\inf_{h>-1}(G(h)+kh)$. For a unit normal $(c,d)$, $k=sc$. An active finite minimizer $h_0$ gives the point $P=(sh_0,0)+G(h_0)(c,d)$. The slack $J(h)=G(h)^2-|P-(sh,0)|^2$ satisfies $J(h_0)=J'(h_0)=0$ and $J''(h)=2D+16/(1+h)^3>0$. This proves membership without interchanging a supremum and an infimum. Two minimizing disks would supply two zeros of the same nonnegative slack, since equality in the supporting half-space of a disk forces the unique point with that normal. A different normal with a different $k$ cannot have the same finite minimizer by stationarity. Thus $F_q$ is strictly concave on the interior of the physical $k$ interval. The shifted support equals $F_q(k)$ and the actual support in $x$ coordinates equals $F_q(k)+2k$. The directional width is $F_q(k)+F_q(-k)$ in either system.

At $k=-\sqrt{1-q}=-s_0<0$ the optimizer may escape. The support still agrees by continuity. Indeed $F_q(k+\epsilon)\ge F_q(k)-\epsilon$ follows from $h>-1$, while testing any fixed finite $h$ and then taking the infimum gives the reverse upper limit. The left endpoint gives a horizon contact exactly when $s_0\ge\sqrt3-1$. At the threshold the vertical segment has zero length. The case $q=1$ has $s=0$, and the support is constant in direction. Strict decrease of width as $|k|$ increases follows from evenness, strict concavity in the interior, and continuity at the ends. For $s=0$ every direction ties.

For an independent computational check let $z=r-1$, so $h=2/z-1$. For a finite contact, $G'(h)+k=0$ becomes

$$
z(z^2-3+q)-2(1-q)=2k\sqrt{(1+z)((1+z)^2-q)}.
$$

One compares signs before squaring. At every such stationary point,
$G''(h)=(1-q-k^2+z^3)/G(h)>0$. Consequently each zero is a genuine simple minimum. Interior test values force a crossing. At the negative endpoint one separately tests the horizon condition. The competing orbit computation uses

$$
x(z)=\frac{z^2-2-D-2D/z}{s},\qquad
y^2(z)=\frac{(1+z)^3(3-z-4D/z^2)}{a^2}+q-\frac{q}{a^2}x(z)^2
$$

for $s>0$, interpreting $D/z$ and $D/z^2$ as zero when $D=0$. The upper branch is strictly concave in $x$ because $d(y^2)/dx=4s(1+1/z)-2(x+s)$ strictly decreases. For $|c|<1$ the maximum is the unique zero of $2cy+\sqrt{1-c^2}\,d(y^2)/dx$. The left endpoint derivative diverges positively also when a nonzero limiting segment is present. For $|c|=1$ one uses the extreme abscissas, including $x=-2/s$ when the segment is active. For $s=0$ there is a single radius from the polar cubic.

## Inversion at fixed scale

The two data must satisfy

$$
4(1+\sqrt2)\le H\le6\sqrt3,\qquad
F_q(s_0)+F_q(-s_0)\le W\le H,\qquad s_0=\sqrt{1-q}.
$$

They suffice as well. Recover $r_*$ from $H^2=32 r_*^3/(r_*^2-1)$ on $[1+\sqrt2,3]$, where the right side is strictly increasing because $r_*^2>3$. Then $q=r_*^2(3-r_*)/(r_*+1)$. For fixed $q$, bisect the strictly decreasing width $F_q(s)+F_q(-s)$ over $[0,s_0]$. If $s_0=0$, take $s=0$. Finally $|a|=\sqrt{q+s^2}$ and $\sin i=s/|a|$ when $a\ne0$. At $a=0$ no inclination can be inferred. The data carry no sign of $a$ or side of the equatorial plane. For unknown scale, every axial case has $W/H=1$. Even complete knowledge of this ratio loses all axial spin information.

The inverse is unique for exact realizable data apart from these discrete or degenerate ambiguities. A feasible pair must satisfy the full interval above. Clipping measured data outside it requires a separate noise model. The numerical script is a diagnostic, with explicit tolerances only for the listed test data. In particular its treatment of endpoints within a tolerance is not an exact realizability test.

## Two different derivatives

At fixed $q$, the width derivative at finite contacts equals $h_R-h_L<0$ for $s>0$. At fixed $a$, one has $dq/ds=-2s$. The signed right support $U(v)=F_{a^2-v^2}(v)$ satisfies

$$
U'(v)=h+\frac{v(h+1)(h+3)}{\sqrt B}
=\frac{2q}{r(v)^2-q}.
$$

Here the stationarity equation eliminates $v$ in the middle expression. For the extremal horizon branch $v\le1-\sqrt3$, $U(v)=-2/v-2v$ yields the same formula with $r=1$. The first derivative agrees across the transition. Thus the reported fixed-spin derivative is

$$
W_a'(s)=2q\left[\frac1{r_R^2-q}-\frac1{r_L^2-q}\right]<0
\qquad(0<s<a).
$$

It tends to zero at both ends for fixed positive spin. In particular at the extreme equator the fixed-$q$ derivative diverges and the fixed-spin derivative vanishes. Swapping the two formulas gives the wrong inference.

## Conditioning

At fixed $q<1$ let $z_*=r_*-1$. The smooth minimum at $k=0$ gives $F_q''(0)=-1/G''(h_*)$. Hence

$$
H-W=\frac{H/2}{1-q+z_*^3}s^2+O(s^4).
$$

The inverse for $s$ involves a square root of a small difference. When $a$ is tiny the subsequent division by $|a|$ further compromises inference of inclination. For fixed positive spin close to the equator, integrating the fixed-spin derivative gives

$$
W_a(a\sin i)-W_a(a)=
\frac{a^3}2\left[\frac1{r_L(a)^2}-\frac1{r_R(a)^2}\right]\cos^4 i+o(\cos^4 i).
$$

At fixed $q<1$ near extremality write $s_0=\sqrt{1-q}>0$, $D=s_0^2-s^2\downarrow0$, $W_* = F_q(s_0)+F_q(-s_0)$, and $Y^2=4-(s_0-2/s_0)^2$. The sign of $Y^2$ records the limiting face. Expanding the square root at large $h$ gives

$$
G(h)=s_0h+C+\frac{A}h+\frac{B}{{h}^2}+O(h^{-3}),\quad
C=2(s_0+1/s_0),\qquad A=Y^2/(2s_0),\qquad B=(8-2CA)/(2s_0).
$$

For $Y^2>0$ the left minimizer diverges like $Y/\sqrt D$, where $Y$ is positive. At $Y^2=0$ it diverges like $(16/D)^{1/3}$. These follow by differentiating the convergent expansion in $1/h$ and using $s_0-s\sim D/(2s_0)$. The right support changes by $O(D)$. With both contacts finite one can differentiate at $s_0$ directly. Thus the distinct regimes are

$$
W-W_* \sim
\begin{cases}
(h_L-h_R)D/(2s_0), & s_0<\sqrt3-1,\\
12(D/16)^{2/3}/s_0, & s_0=\sqrt3-1,\\
Y\sqrt D/s_0, & s_0>\sqrt3-1.
\end{cases}
$$

The first line uses the limiting contact parameters. These are fixed-$q$ statements, not a joint expansion across the threshold. At and above the transition, forward width is sensitive to the spin gap. Conversely the map from width to $D$ flattens there, but a tiny *relative* error in $D$ requires resolving $W-W_*$ and knowing the correct $q$. In particular, near the face one should not infer uniform linear conditioning of the inverse.

## Tests and retained failures

Run `python -B support.py` and `python -B conditioning.py` with mpmath and enclose.py in the same directory. The first script needs only the case list from enclose.py. The second uses both imports. These checks are high-precision comparisons, not interval bounds.

* [support.csv](support.csv) has 14 physical input pairs. For nine normal abscissas per pair the two supports differ by less than $6\times10^{-92}$ in the run. Recovering $(a^2,s)$ from $(H,W)$ differs by less than $2\times10^{-45}$ per coordinate. Six fixed-spin central differences are negative with relative discrepancy below $2\times10^{-46}$. Normal values include $|c|=1-10^{-16}$. The fixed difference step is $10^{-34}$.
* In the slow and near-pole cases $H-W$ is between $5$ and $7$ times $10^{-25}$, although both widths become identical in binary64. Taking $W/H=1$ at that precision would misclassify either case as circular.
* [conditioning.csv](conditioning.csv) gives 23 perturbed comparisons across the regimes above. Its perturbation column means $D$ for the first four rows in each group, $s$ for the polar case and $\cos i$ for the equatorial case. The final flag records a collision after rounding the two widths to binary64. At $D=10^{-36}$ the near-extreme width changes at $s_0=0.6$, $s_0=\sqrt3-1$ and $s_0=0.9$ are about $4.96\times10^{-36}$, $2.58\times10^{-24}$ and $1.67\times10^{-18}$.
* A deliberate under-resolution test is retained. At $s=10^{-36}, q=0.64$, only 345 radial bisections give $H-W\approx6.75\times10^{-68}$, over four orders of magnitude too large. With 475 bisections the gap is $9.9247656221\times10^{-73}$. Near the axis the map $z\mapsto x$ magnifies root errors by order $1/s$, before the width subtraction. A second negative control continues the wrong exterior formula past the horizon transition and gives width 8 instead of 9 at the extreme equator.


## Independent audit of the dimensionless ratio

The following is a check of Section V C of the [paper](../manuscript/paper.pdf). In this section $k=W/H$ denotes the ratio, and $v$ denotes the signed support argument. The strict monotonicity proof is valid, including the prescribed order of taking the extremal limit.

An alternative verification differentiates the radial contact equation before forming the ratio. In the subextreme domain let $r=r_q(v)>1$, $h_q(v)=2/(r-1)-1$ and
$$
\Phi=r^2(r-3)+q(r+1)-2v\sqrt{r(r^2-q)},\qquad
\mathcal D=1-q-v^2+(r-1)^3.
$$
At a root, $\Phi_r=2\mathcal D/(r-1)>0$ and $\Phi_q=[r^2(3r-1)-q(r+1)]/[2(r^2-q)]$. Thus
$$
\partial_q h_q(v)=\frac{\Phi_q}{(r-1)\mathcal D}
=\frac{h_q(v)+4+2q/(r^2-q)}{2\mathcal D}.
$$
For $v>0$ we have $r_q(-v)<r_q(v)$, so the derivative at $-v$ is strictly larger than at $v$. Integrating $h_q(-v)-h_q(v)$ from 0 to $s$ gives $H-W$. Consequently this gap increases strictly with $q$ at fixed positive $s$. The denominator $H$ decreases, so $k=1-(H-W)/H$ decreases. At fixed $q$ the positive integrand gives strict decrease with $s$. For two spins at a fixed nonpolar inclination, first increase $q$ at the earlier $s$, then increase $s$ at the later $q$. Only the second comparison needs the endpoint, and one-sided continuity suffices. At the equator the first comparison is an equality. On the axis $k=1$ for every spin, which refutes any extension of strictness to polar observers.

A useful two-sided consequence is
$$
s\le A(k):=(4k^2-1)\sqrt{1-k^2}\le a.
$$
Indeed $k(q,s)\le k(0,s)=\cos(\arcsin(s)/3)$ by the fixed-$s$ comparison and $k(q,s)\ge k(0,a)$ by the fixed-spin comparison. To justify the first comparison directly at $s=\sqrt{1-q}>0$, apply it at $s'<s$ for the two fixed values of $q$ and then take $s'\uparrow s$. Both inequalities are strict for $a>0$ and $0<\sin i<1$ by comparison to a strictly intermediate parameter. Known nonpolar inclination allows exactly one spin only for $k$ in $[k(\cos^2 i,\sin i),1]$, where the lower endpoint denotes the ratio at maximal spin for that inclination. The inequality gives $A(k)\le a\le\min(1,A(k)/\sin i)$. Without inclination information the lower bound is sharp but a unique spin does not follow.

The following reproducible negative tests use the exterior-orbit abscissas and the independent axial radius in support.py. Run the block with Python in this directory. The grid has 56 points, including $\sin i=10^{-16}$ and the critical sine perturbed by $10^{-18}$ in each direction. The smallest positive step in the nonpolar spin comparison is about $1.12\times10^{-68}$. All six steps at $\sin i=10^{-16}$ vanish after binary64 rounding. At $q=0.4,s=0.5$ the orbit-based derivative estimate is $-0.027092992274961843166196$. At $q=0.8,s=10^{-16}$ it is $-1.8577270\times10^{-33}$. The sign proof is analytic. These are diagnostic checks without interval error control.

~~~python
from mpmath import mp
from support import orbit
mp.dps=150
def k(p,s):
    f = orbit(p,s,440)[0]
    g = orbit(p-s*s,mp.zero,440)[0]
    return (f(1)+f(-1))/(2*g(0))
u=mp.sqrt(3)-1
spins=[mp.zero,mp.mpf('1e-12'),mp.mpf('0.3'),mp.mpf('0.95'),1-mp.mpf('1e-24'),1-mp.mpf('1e-36'),mp.one]
incs=[mp.zero,mp.mpf('1e-16'),mp.mpf('0.5'),u-mp.mpf('1e-18'),u,u+mp.mpf('1e-18'),mp.mpf('0.8'),mp.one]
ks=[]
for c in incs:
    kk=[k(a*a,a*c) for a in spins]
    ks.append(kk)
    if c==0:
        assert all(abs(v-1)<mp.mpf('1e-110') for v in kk)
        continue
    steps=[x-y for x,y in zip(kk,kk[1:])]
    assert min(steps)>0
    for a,v in zip(spins[1:],kk[1:]):
        A=(4*v*v-1)*mp.sqrt(1-v*v)
        if c==1:
            assert abs(A-a)<mp.mpf('1e-90')
        else:
            assert a*c<A<a
    print(mp.nstr(c,22),mp.nstr(min(steps),8),sum(float(x)==float(y) for x,y in zip(kk,kk[1:])),flush=True)
for idx in range(1,len(spins)):
    levels=[row[idx] for row in ks]
    assert all(x>y for x,y in zip(levels,levels[1:]))
for qm,sm in [('0.4','0.5'),('0.8','1e-16'),('0.1','0.7')]:
    q,s=map(mp.mpf,(qm,sm))
    step=mp.mpf('1e-33')
    d=(k(q+s*s+step,s)-k(q+s*s-step,s))/(2*step)
    assert d<0
    print(qm,sm,mp.nstr(d,23),flush=True)
~~~


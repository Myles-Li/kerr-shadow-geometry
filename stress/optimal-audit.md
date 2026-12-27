# Free-center disks and inclination checks

Normalize by M. Let $a\in[0,1]$ be spin magnitude, $s=a\sin i\in[0,a]$, $q=a^2-s^2$, $d^2=1-a^2$ and $u=x-2s$. Reflection supplies the other spin sign. This note takes the closed radial capture region in disk form as its starting point,

$$
C_s=\bigcap_{h>-1}\{(u,y):(u-hs)^2+y^2\le B_q(h)\},\qquad
B_q(h)=\frac{(h+3)^3}{h+1}-q(h+1)(h+3).
$$

All radii are positive. The region has positive width, for instance by the fixed-center inner disk. The discussion is for the closed shadow and closed balls. For the open interior take open balls. A closed disk touching the boundary is not a subset of the open interior.

## Optimal disks

Write [l,r] for the axial interval on y = 0. It is also the horizontal projection. For any center c on the axis, the maximum of the distances to the two endpoints equals $|c-(l+r)/2|+(r-l)/2$. Applying this to every defining disk proves that the disk with the endpoints as a diameter lies inside C. No inscribed disk can have greater horizontal width. For uniqueness, observe that $sh+\sqrt{B_q(h)}$ diverges at both ends of its domain, including s = 0, so the right endpoint has a finite contacting disk. The rightmost vertical section is therefore the single point (r,0). Any disk with the full width must have this rightmost point, fixing both center coordinates. The leftmost section may be a segment at extremality.

The radius function diverges at both ends and $B_q''(h)=2(1-q)+16/(1+h)^3>2s^2$. Hence $h_0=\arg\min B_q$ is unique and

$$
B_q(h)\ge B_q(h_0)+s^2(h-h_0)^2
$$

with strict inequality away from the minimizer. The points $(s h_0,\pm\sqrt{B_q(h_0)})$ lie in C. They are antipodal points of the minimizing disk, which is itself an enclosing disk. The sum of squared distances of any other center to these points strictly exceeds $2B_q(h_0)$, proving uniqueness. At s = 0, both extremal disks agree with C.

**Failure tests.** At a = s = 1, the two optimal centers in the u coordinate are 1/2 and 0. The respective radii are $9/2$ and $\sqrt{27}$. Requiring a common center loses at least one optimum.

* For a general intersection of coaxial disks, full horizontal width alone need not imply uniqueness. Take disks centered at $(\pm n,0)$ of radius $\sqrt{(n+1)^2+4}$ for n = 1,2,… . The limiting horizontal width is 2, and every unit disk centered at $(0,y)$ with |y| ≤ 1 fits because $\sqrt{n^2+y^2}+1\le\sqrt{(n+1)^2+4}$. Kerr has a finite contact at the right endpoint.
* Arbitrary coaxial disk intersections need not inherit their smallest generating disk as the optimal enclosure. Two unit disks centered at $(\pm 1/2,0)$ have intersection inside a disk of radius $\sqrt3/2$ centered at zero. For Kerr the curvature inequality on $B_q$ supplies the missing condition.

## Fixed spin, varying inclination

The optimal inradius strictly decreases from pole to equator when a > 0. The optimal circumradius strictly increases. Here is a proof with the horizon branch included.

For signed $v\in[-a,a]$ define the right intercept in translated coordinates by

$$
U(v)=\inf_{h>-1}\{vh+\sqrt{B_{a^2-v^2}(h)}\}.
$$

Write $R_i=(U(s)+U(-s))/2$ for the inradius. For subextreme spin the infimum is attained since $\sqrt{1-q}=\sqrt{d^2+v^2}>|v|$ is the leading slope of $\sqrt{B_q}$ at infinity. A finite optimizer at an intercept u is unique because $J(h)=B_q(h)-(u-vh)^2$ is strictly convex, nonnegative and vanishes at this h. The second derivative of the minimized expression there is $(B_q''-2v^2)/(2\sqrt{B_q})>0$. Thus the optimizer is smooth locally, using the implicit function theorem and uniform tail divergence in a neighborhood. The first-order equation and derivative of the value can be evaluated using $r=(h+3)/(h+1)$,

$$
U(v)=\frac{(3-r)v+2\sqrt{r(r^2-q)}}{r-1},\qquad
2v\sqrt{r(r^2-q)}=r^2(r-3)+q(r+1).
$$

Differentiating the first expression at its stationary r and then substituting the second gives

$$
U'(v)=\frac{3-r+2v\sqrt{r/(r^2-q)}}{r-1}=\frac{2q}{r(v)^2-q}.
$$

For a = 1 the direct radial minimization in the next section gives

$$
U(v)=
\begin{cases}
-2/v-2v,&-1\le v\le 1-\sqrt3,\\
2-v+2\sqrt{2+2v},&1-\sqrt3\le v\le1 .
\end{cases}
$$

The branches agree in value and first derivative. The derivative formula remains valid on the first branch with $r(v)=1$ and on the second with $r(v)=1+v+\sqrt{2+2v}$. In particular the transition is continuous even though the contact parameter h diverges.

For $s>0$, the minimizers of $sh+\sqrt{B_q(h)}$ and $-sh+\sqrt{B_q(h)}$ have $h_+<h_-$ whenever both are finite. Adding the two minimization inequalities gives $h_+\le h_-$ and equality contradicts the two derivative equations. Since r decreases with h, $r(s)>r(-s)$. This also holds when $r(-s)=1$. Consequently for $0<s<a$,

$$
\frac{dR_i}{ds}=q\left(\frac1{r(s)^2-q}-\frac1{r(-s)^2-q}\right)<0 .
$$

The circumradius squared is the minimum of $B_q$. Every value at fixed h strictly increases with s, so applying this inequality at the higher-s minimizer gives strict increase of the minimum.

At s = a, set $\alpha=(\arcsin a)/3$. The positive square roots $X_\pm=\sqrt{r(\pm a)}=2\cos(\pi/6\mp\alpha)$ solve $X_\pm(X_\pm^2-3)=\pm2a$. Here $X_\pm\ge1$. The intercepts simplify to $U(\pm a)=3X_\pm\mp a$, including the limiting value $U(-1)=4$. The resulting bound is

$$
\frac{A}{27\pi M^2}\ \ge\ \frac{R_i(s)^2}{27}\ \ge\
\cos^2\big((\arcsin a)/3\big)\ \ge\ \frac34 .
$$

The trigonometric lower bound also dominates $(1+d)/2=\cos^2((\arcsin a)/2)$, strictly for a > 0. This argument does not determine the sign of the inclination derivative of the area.

## Independent computation of contacts

Run `python -B optimal.py` alongside [enclose.py](enclose.py), which supplies the case list. Compare with [optimal.csv](optimal.csv). The standard library suffices. Only the input pairs are reused from the polygon calculation. The output lists x coordinates on the original unit-mass screen and center coordinates in u. The two horizontal contacts are $(x_{\rm left},0),(x_{\rm right},0)$ and the vertical contacts are $(x_{\rm top},\pm R_o)$. Each t is the corresponding radius r minus one. The field h_min denotes the minimizer of the squared disk radius.

To find an endpoint independently of the generating disks, write $x=-s+\sigma k$ at y = 0, $k\ge0$ and $\sigma=\pm1$. Set $b=\sqrt\Delta$, $t=\sqrt{b^2+d^2}$ and $g=b^2+2t+2-s^2$. The radial condition is $(b-\sigma s)k\le g$ for every b ≥ 0. The largest allowed k is the infimum of the ratio over $b>\sigma s$. At positive b the derivative has numerator $(b-\sigma s)g'-g$, strictly increasing there because $g''>0$. It is negative at the lower endpoint except when $d=0,\ \sigma=-1,\ 2-s^2\le 2s$. In this exceptional case b = 0 gives $x=-2/s$. Otherwise the unique root determines $k=2(1+t)b/t$. After multiplication by t the root condition becomes

$$
t(t^2-2-d^2+s^2)-2d^2 =2\sigma s(1+t)\sqrt{t^2-d^2}.
$$

For the upper contact, along the exterior orbit $x(t)$ one has $k=2(1+t)b/t$ and $d(k^2)/dx=4s(1+t)/t$ by differentiating the radial equality with respect to the screen coordinate. The maximum of $k^2-(x+s)^2$ therefore occurs at $x=s(1+2/t)$, equivalently $t^3-(3-q)t-2(1-q)=0$. The cubic has one root in $(1,2]$, and the corresponding height is $2(1+t)\sqrt{1-(1-q)/t^2}$. This is positive and the derivative changes sign there because x increases in t for s > 0. For s = 0 direct radial minimization gives the same cubic. The t = 0 limiting segment, when present, lies below the interior maximum.

All signs in the bisections are rational, with explicit sign checks before squaring. The endpoint equation is tested from zero to 4, using the negative sign up through t = d in the search for a positive exterior contact. The cubic uses the same bracket and only its positive interior root. Outward dyadic square-root bounds and interval arithmetic evaluate the contact formulas. All displayed quantities at 256 and 352 bits gave nested intervals narrower than $10^{-55}$ and agreed when rounded to 45 decimal places. The code also checks compatibility with the radial equations, the generating-disk contact and the outer stationarity equation. Residual intervals containing zero are consistency checks. The displayed bounds on the contact data rely on the derivations above. Separate comparison against [orbits.csv](orbits.csv) gave endpoint differences below $6\times10^{-28}$ across all 14 cases. The near-threshold example below the critical angle has $t_{\rm left}\approx8.25\times10^{-21}$, while the one immediately above has exactly zero.

## Literature controls

[Wei et al., equations (3.6)–(3.9), Table 1 and Figure 7](https://arxiv.org/pdf/1904.07710) give the vertical cubic and discuss the opposite inclination trends of the two diameters in numerical examples. [Feng and Lü, sections 3.2–3.3](https://arxiv.org/pdf/1911.12368) give the equatorial orbit parameters and general-inclination expansions. [Tsupko, equations (23)–(26)](https://arxiv.org/pdf/1702.04005) finds no horizontal inclination dependence at second order in the offset from the equatorial plane in a near-extremal calculation. This is consistent with the vanishing first derivative with respect to s at s = a. These references establish precedents for the observable trends and special cases. The numerical code is separate from the Lean proofs.

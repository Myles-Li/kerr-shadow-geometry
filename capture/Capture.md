# Kerr capture on the distant screen

Independent technical check, 2026-12-27. This note identifies the screen set to which the area comparison applies. The last section of the proof gives a separate algebraic certificate for both disk inclusions. The set is the geometrical shadow in vacuum with illumination from all of past null infinity, independent of emission models. It lies in the asymptotic Euclidean impact plane of [Feng and Lü, equations (2.20)–(2.23)](https://arxiv.org/pdf/1911.12368#page=9). A finite-distance angular area, a bright photon ring or the inner dark region of a particular emitting disk calls for a different observable.

## 1. Physical screen and the angular motion

Divide all lengths including the spin parameter, impact parameters and Boyer–Lindquist radius by \(M>0\). Use \(M=1\) below. The isometry reversing \(\phi\) and \(a\) reverses the screen coordinate \(x\), so assume \(0\le a\le1\). Reflection in the equatorial plane maps inclination \(i\) to \(\pi-i\) and reverses \(y\). Define
\[
 b=a\sin i,\qquad d=\sqrt{1-a^2},\qquad h=1+d,\qquad
 \Delta=(r-1)^2-d^2,\quad A=r^2+a^2,\quad
 \Sigma=r^2+a^2\cos^2\theta .
\]
Let \(Z\) be the infinitesimal rotation about the spin axis on the unit sphere. For an angular covector \(p\), put \(L=p(Z)\). The energy \(E=-p_t\) is positive along future-directed nonzero rays reaching a distant observer because \(\partial_t\) is future timelike there. Rescale the affine parameter to set \(E=1\) after differentiating the Hamiltonian.

In Boyer–Lindquist coordinates, the metric is
\[
 g=-\frac{\Delta}{\Sigma}(dt-a\sin^2\theta\,d\phi)^2
  +\frac{\Sigma}{\Delta}dr^2+\Sigma\,d\theta^2
  +\frac{\sin^2\theta}{\Sigma}(A\,d\phi-a\,dt)^2 .
\]
The null Hamiltonian \(\mathcal H=\tfrac12 g^{-1}(P,P)\) therefore satisfies
\[
 2\Sigma\mathcal H=\Delta p_r^2-\frac{H^2}{\Delta}+K,\qquad
 H=AE-aL,\quad
 K=\lvert p\rvert_{S^2}^2-2aEL+a^2E^2\sin^2\theta
   =\lvert p-aE Z^\flat\rvert_{S^2}^2 .
\]
The norm is for the round unit sphere and \(\flat\) lowers the index. Both \(K\) and \(L\) are smooth at the poles. On the zero level, the Hamiltonian \(\Sigma\mathcal H\) gives Mino time \(\lambda\) with \(d\tau_{\rm aff}=\Sigma\,d\lambda\). Time and azimuthal symmetry conserve \(E,L\). Rotation invariance gives \(\{K,L\}=0\), hence \(K\) is also conserved. Writing a dot for \(d/d\lambda\), one obtains at \(E=1\)
\[
 \dot r=\Delta p_r,\quad \dot r^2=R=H^2-\Delta K,\quad \ddot r=R'(r)/2,
 \qquad \dot t=AH/\Delta+a(L-a\sin^2\theta).
\]
The acceleration identity follows from Hamilton's equations even at a radial turning point. For example,
\(\ddot r=\Delta'\Delta p_r^2/2+\Delta(H^2/\Delta)'/2\).
The angular phase flow is \(X_{K/2}+(aH/\Delta)X_L\) on \(T^*S^2\), with \(X_L\) the lifted rotation field. On any compact exterior radial interval it has bounded coefficients and remains in \(\lvert p\rvert\le\sqrt K+a\), a compact disk bundle. Thus angular turning points, constant latitude orbits and pole crossings cause no loss of geodesics. The separated first integrals can also be checked against [Gralla and Lupsasca, (3)–(9)](https://arxiv.org/pdf/1910.12881#page=1), whose classification there assumes \(0<a<1\).

Use the future-outgoing branch at the observer and trace it back in time. To prescribe data directly at infinity put \(v=1/r\). Then \(\dot v=-\sqrt{v^4R(1/v)}\) extends smoothly with value \(-1\) at \(v=0\). Also \(H/\Delta\to1\). The angular base velocity is \(p^\sharp+a(H/\Delta-1)Z\), so its limit is \(p_\infty^\sharp\). The time coordinate can be replaced by \(u=t-\int A/\Delta\,dr\) with
\[
 \dot u=a(L-a\sin^2\theta)+A\,\frac{K}{H+\sqrt R}.
\]
This is smooth at \(v=0\) since the quotient with the prefactor \(A\) has a finite analytic extension there. The radial, time and angular equations give a smooth local system with arbitrary angular position and angular covector at \(v=0\). For \(v>0\), \(p_r=\sqrt R/\Delta\) reconstructs the exterior geodesic. Since \(\dot r/r^2\to1\), the screen definitions (2.20)–(2.21) give \(p_\infty(e_\theta)=y,\ p_\infty(e_\phi)=-x\) in the orthonormal angular frame. At a pole choose any orthonormal frame. This defines actual rays for every finite point of the impact plane.

With \(\xi=L/E\), \(\eta=Q/E^2=K-(\xi-a)^2\) at \(E=1\), this gives
\[
 \xi=-x\sin i,\qquad \eta=y^2+(x^2-a^2)\cos^2 i,\quad
 K=(x+b)^2+y^2=\rho^2,\quad H=r^2+a^2+bx .
\]
At either pole \(Z=0\), so \(\xi=0,\ K=x^2+y^2\) directly. No division by \(\sin i\) or condition \(\eta\ge0\) is needed to construct the incoming data.

## 2. Exact trichotomy

Set
\[
 F(r)=H-\rho\sqrt\Delta,\qquad
 m(x,y)=\min_{r\ge h}F(r),\qquad C=\{(x,y):m(x,y)\ge0\}.
\]
The function is continuous on \([h,\infty)\), coercive, and strictly convex there, with \(F''=2+\rho d^2/\Delta^{3/2}\ge2\) in the open exterior. For \(\rho=0\), \(F=r^2+a^2-b^2>0\). For \(\rho>0\), the first factor in \(R=(H+\rho\sqrt\Delta)F\) is positive wherever \(F\ge0\) outside the horizon. Thus \(C\) also equals the set satisfying \(R\ge0\) at every exterior radius. Indeed \(H>0\) near infinity and cannot vanish in the exterior if \(R\ge0,\ \rho>0\). Continuity handles the endpoint.

* If \(m>0\), then \(R>0\) down to and including \(h\), with \(H(h)>0\). The integral of \(dr/\sqrt R\) to the horizon from a fixed exterior radius is finite. The retarded time above and the rotated azimuth \(\psi=\phi-\int a/\Delta\,dr\) are regular at the past horizon. In the rotated angular phase flow the rotation coefficient becomes \(a(H-\sqrt R)/\Delta=aK/(H+\sqrt R)\), also regular. Substituting \(dt=du+A\,dr/\Delta,\ d\phi=d\psi+a\,dr/\Delta\) in the metric cancels the singular \(dr^2\) pieces, leaving the cross term \(-2(du-a\sin^2\theta\,d\psi)dr\) and smooth remaining terms. The metric determinant away from the polar coordinate singularity remains \(-\Sigma^2\sin^2\theta\). The light ray crosses transversely at finite affine time from any finite exterior starting radius. This is the captured side of the screen when tracing backward. The isometry \((t,\phi)\mapsto(-t,-\phi)\) together with reversal of the affine direction gives future-incident capture with the same radial potential.
* If \(m<0\), strict convexity gives a largest root \(r_*>h\) of \(F\) with \(F'(r_*)>0\). Then \(R'(r_*)>0\), the square-root integral to that simple root is finite and \(\ddot r>0\) there. The ray turns and returns to infinity. No inner allowed component can be accessed from the observer. Continuation to past null infinity uses the incoming sign and advanced time \(t+\int A/\Delta\,dr\) by the same cancellation as above.
* If \(m=0\) at \(r_*>h\), then \(F=F'=0,\ F''>0\), hence \(R=R'=0,\ R''>0\). The ray approaches that radius in infinite Mino and affine time by the double root. A constant-radius null geodesic with those constants exists by the Hamilton equations, and is radially unstable. Conversely an exterior double root with real screen data has \(\rho>0\) and \(H>0\), since \(4rH=2(r-1)\rho^2\) there. Thus it is the unique minimum of \(F\) at zero.
* A minimum of zero at \(h\) is impossible for \(d>0\), since \(F'(h+)=-\infty\) for \(\rho>0\). For \(d=0\), \(F'(1+)=2-\rho\), so this case is exactly \(H(1)=0,\ \rho\le2\). Then
\[
 R=(r-1)^2\big((r+1)^2-\rho^2\big).
\]
The horizon root is double for \(\rho<2\) and triple for \(\rho=2\). The ray takes infinite Mino and affine time to approach it. These limiting rays form part of the critical set.

The algebraic locus of a root alone can include inaccessible points. For an independent check that every exterior double root is accessible from infinity, let \(r_0>h\) be such a root, and \(\Delta_0=\Delta(r_0)\). Then \(H(r_0)=2r_0\Delta_0/(r_0-1)\) and \(\rho^2=4r_0^2\Delta_0/(r_0-1)^2\). Direct substitution gives
\[
 R(r)=(r-r_0)^2\left[(r+r_0)^2-\frac{4r_0\Delta_0}{(r_0-1)^2}\right].
\]
For \(r\ge h\), the bracket is at least \((1+r_0)^2-4r_0=(r_0-1)^2>0\). There is no intervening radial barrier. At the horizon itself one needs the separate analysis above. In particular, \(R>0\) on the open exterior alone does not distinguish the extremal horizon-asymptotic rays from horizon-crossing rays.

## 3. From the critical set to the filled region

With \(r=h+s,\ s\ge0\), the expression for \(F\) is jointly continuous in parameters and screen data. On compact sets of those variables \(F\) tends to \(+\infty\) uniformly as \(s\to\infty\). The minimum can locally be restricted to a common compact interval, proving continuity of \(m\) even across extremality. Each fixed-radius function is concave in \((x,y)\), and taking the infimum preserves concavity. At \(P=(-b,0)\), \(m>0\). At \(r=3\) the inequality \(F\ge0\) implies
\[
 \big(\sqrt{3+a^2}-b\big)\rho\le 9+a^2-b^2.
\]
Thus \(C\) is a compact convex body uniformly bounded over the parameters. For any \(Q\in C\), every point \((1-s)P+sQ\) with \(0\le s<1\) has \(m>0\). Conversely, if \(m(Q)=0\), applying concavity on the ray beyond \(Q\) forces \(m<0\) farther out. Therefore \(\{m>0\}=\operatorname{int}C\) and \(\partial C=\{m=0\}\). The interior is dense in \(C\), and its area is at least \(s^2|C|\) for every \(0<s<1\) by contraction about \(P\). Hence the boundary has zero planar measure. Capture area, closed-shadow area and enclosed area coincide. Joint continuity and the common bound above also give continuity of these areas under changes of spin and inclination by dominated convergence away from the limiting boundary. This supplies a separate check on interchanging limits with area.

## 4. Visible parameter interval and closure

For \(b>0\), the exterior critical branch is obtained by solving \(F=F'=0\). Write
\[
 \rho(r)=\frac{2r\sqrt\Delta}{r-1},\qquad
 x(r)=\frac{r^3-3r^2+a^2(r+1)}{b(r-1)},\qquad
 q(r)=\frac{x(r)+b}{\rho(r)},\quad
 y_\pm=\pm\rho(r)\sqrt{1-q(r)^2}.
\]
Here \(q\) denotes a direction cosine, unrelated to conventions for the square root of the Carter constant. This parametrization agrees with [Feng and Lü, (3.5)–(3.6)](https://arxiv.org/pdf/1911.12368#page=13), since substitution gives
\[
 \eta=\frac{r^3[4a^2-r(r-3)^2]}{a^2(r-1)^2}.
\]
The real condition is \(-1\le q\le1\). For \(r>h\) one has
\[
 \rho'=\frac{2\sqrt\Delta}{r-1}+\frac{2rd^2}{\sqrt\Delta(r-1)^2}>0,\qquad
 bx'=\sqrt\Delta\,\rho',\qquad
 q'=\frac{\rho'(r^2+a^2-b^2)}{b\rho^2}>0 .
\]
These follow from differentiating \(F=0\) along the critical branch and using \(F_r=0\) there. In particular \(x\) increases, and \(q\to+\infty\) at infinity.

* When \(d>0\), \(q\to-\infty\) at \(h\) since \(\rho\to0\) and \(b(x+b)\to-h^2-a^2+b^2<0\). Both endpoints are unique, at \(q=-1,+1\). The two signs of \(y\) meet at each endpoint.
* When \(d=0\), \(x=((r-1)^2-2)/b\), \(\rho=2r\) for \(r>1\), and the left limiting cosine is \(q_0=(b^2-2)/(2b)\). For \(b<\sqrt3-1\), \(q_0<-1\), and the two roots of \(q=\pm1\) are again exterior. For \(b\ge\sqrt3-1\), the left end of the exterior interval is \(1\), excluded but used as a limit. The endpoint condition in Section 2 supplies exactly
\[
 x=-2/b,\qquad |y|\le\sqrt{8-b^2-4/b^2}.
\]
It is a point at the threshold and a nontrivial vertical segment above it. Its two ends are precisely the limits of the exterior branches. This verifies the NHEKline directly at extremality and agrees with [Gralla, Lupsasca and Strominger, (A.5)–(A.12)](https://arxiv.org/pdf/1710.11112#page=25) and [Gralla and Lupsasca, (62)–(66)](https://arxiv.org/pdf/2007.10336#page=11).
* When \(b=0\), \(C\) is the disk of radius \(\min_{r>h}(r^2+a^2)/\sqrt\Delta\). The derivative has the sign of \(J=r^3-3r^2+a^2(r+1)\). Since \(J(h)=-(h-1)(h^2+a^2)\le0,\ J'(h)=-2a^2,\ J''=6(r-1)>0\) in the exterior, there is exactly one exterior root. At \(a=0\) it is \(3\) with radius \(3\sqrt3\). At \(a=1\) it is \(1+\sqrt2\) with radius \(2(1+\sqrt2)\).

For \(b>0\) the intervals above, strict monotonicity of \(x\), convexity and the two signs of \(y\) give the full area
\[
 |C|=2\int_{r_{\rm left}}^{r_{\rm right}} y_+(r)x'(r)\,dr .
\]
The line at the left endpoint occupies a single abscissa. Its absence from this integral follows from vertical slicing. It must still be included to close the curve when using general contour formulas. [Feng and Lü, Appendix A](https://arxiv.org/pdf/1911.12368#page=27) (A.3) would need the factor two if \(y\) means the upper branch alone. The normalization of the equatorial value in (A.4) consistent with its decimal is \((15\sqrt3+16\pi)/(27\pi)\). Indeed for \(a=b=1\), \(y_+^2=r^3(4-r),\ x'=2(r-1)\) on \([1,4]\), and substitution \(r=2+2\cos u\) gives the area \(15\sqrt3+16\pi\).

## 5. Two explicit failure checks

1. With \(a=b=1,\ (x,y)=(-2,2)\), \(H(1)=0\) and \(R(1)=R'(1)=0\), but \(\rho^2=5\). The simple root \(r=\sqrt5-1>1\) reflects the ray. In contrast the point \((-2,\sqrt3)\) is triple-root critical and \((-2,0)\) is double-root critical. Treating all horizon double roots as visible would extend the vertical segment indefinitely.
2. With \(a=1,\ i=\pi/4,\ r=4\), \(\xi=-7,\ \eta=0\), but \(y^2=-97/2\). Thus \(\eta=0\) is not an endpoint rule at arbitrary inclination, despite a literal reading of [Feng and Lü, (2.27)](https://arxiv.org/pdf/1911.12368#page=10). For \(\cos i\ne0\), real screen data with \(\eta\le0\) satisfy \(x^2+y^2\le a^2\), so \(H\ge r^2,\ \rho\le2\) and \(F\ge(r-1)^2+1\). Such points are strictly captured. The equatorial case allows \(\eta=0\) on the boundary.

## 6. Independent disk comparison by a scalar identity

Put \(D^2=(x-2b)^2+y^2,\ k=a^2-b^2,\ t=3-r\). Completing squares gives the identity
\[
 6F=(\rho-3\sqrt\Delta)^2+27-3k-D^2-3t^2 . \tag{1}
\]
For any point in \(C\), select \(r=1+\sqrt{d^2+\rho^2/9}\), so \(D^2\le 27-3k\). If \(a>0\), equality with \(D^2=27\) requires \(k=0,\ r=3,\ \rho=3\sqrt{3+a^2}\), leaving at most two possible contact points of distinct circles. The compact set \(C\) leaves a positive-area part of the outer disk uncovered. At \(a=0\) the two disks coincide.

For the lower disk let \(\ell=\sqrt{3(1+d)/2},\ T=\sqrt{4-d^2},\ \delta=T-\ell\ge0\). It suffices to check points with \(D=3\ell\): at fixed \(x\) decreasing \(|y|\) increases \(F\). On that circle \(z=\rho/3\) satisfies \(|z-\ell|\le b\) by the reverse triangle inequality. Set \(w=|\sqrt\Delta-z|\). Then
\[
 2F=3w^2+b^2+(7/2-d)(1-d)-t^2. \tag{2}
\]
For \(r\ge3\), \(\sqrt\Delta\ge T+r-3\) by squaring, so \(-t\le w+b\). It follows that
\[
 2F\ge 2(w-b/2)^2+(7/2-d)(1-d)-b^2/2
 \ \ge (3-3d/2)(1-d).
\]
For \(h\le r\le3\), \(0\le t\le2-d\), and
\[
 2t/T\le T-\sqrt\Delta\le\delta+w+b
\]
because \(T^2-2t\ge0\) and \((T^2-2t)^2-T^2\Delta=d^2t^2\). Writing \(U=2t/T\), we have
\[
 3w^2+b^2\ge\tfrac34(w+b)^2
 \ge\tfrac34\big(U^2-2\delta U\big)
\]
by \((w+b-U)^2\ge0\) and \(w+b\ge U-\delta\). Thus
\[
 2F\ge (7/2-d)(1-d)-a^2t^2/T^2-3\delta t/T
 \ge \frac{1-d}{2+d}\left[5+\frac d2-
 \frac{3(d+5/2)}{1+\ell/T}\right].
\]
For the last step use \(t\le2-d\), \(T^2=(2-d)(2+d)\), and \(T^2-\ell^2=(1-d)(d+5/2)\). The bracket is positive since \((10+d)\ell/T>5(1+d)\), which after squaring follows from
\[
 3(10+d)^2-50(1+d)(4-d^2)=(10-7d)^2+4d^2+50d^3>0 .
\]
Consequently the closed disk \(D^2\le27h/2\) lies in \(C\) and for \(a>0\) lies in its interior. The normalized Kerr entropy obeys \(S=\pi(h^2+a^2)=2\pi h\). Scaling areas back by \(M^2\) proves the desired comparison for the asymptotic screen, strict on both sides for nonzero spin.

## Scope of the checks

The algebra in this note can be rerun using [check_capture.py](check_capture.py). The script tests exact symbolic identities and examples. It does not establish any analytic continuation, measure statement or branch selection by itself. Those are argued above. The accompanying Lean work is separate.

Negative control from the first run. In the angular velocity formula before energy normalization, replacing \(-aE\) by \(-a\) gave the nonzero residual \(a(1-E)\). The corrected check differentiates at general \(E\). The physical expressions in the proof specialize to \(E=1\) afterwards.

Searches on 2026-12-27 covered Kerr critical-curve convexity, capture cross-sections, NHEKline, translated circles and radial-potential minima. The screen map, spherical-orbit formulas, extremal segment and its threshold are standard. In particular, [Gralla and Lupsasca, (54)–(59)](https://arxiv.org/pdf/2007.10336#page=10) give a small-spin expansion with the same horizontal translation. [Paganini, Ruba and Oancea, Theorem 14 and Corollary 19](https://arxiv.org/pdf/1611.06927#page=17) treat topology of trapping for subextremal observers. The computations above are a direct verification for this task. They carry no assertion of priority.

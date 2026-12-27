# Numerical checks of the Kerr shadow

The observer is at infinity. Lengths are divided by M. Write a for the nonnegative dimensionless spin, b = a sin θ, d² = 1 − a². The CSV area ratio is A/(27πM²). Both calculations use the Kerr separation constants and the same sign convention for the horizontal screen coordinate. They test different ways to recover the area from those inputs. Neither tests the derivation of geodesic separation from the metric.

## Reproduction

Run in this directory with assertions enabled. The saved outputs used CPython 3.13.17 on Windows x64 and mpmath 1.3.0 on one CPU thread. Of the three commands below, only `orbits.py` needs mpmath. The complete suite in the repository root requires both mpmath and SymPy. No random sampling, GPU, or external data are used.

~~~sh
python -B enclose.py
python -B checks.py
python -B orbits.py
~~~

Compare stdout to [polygon.csv](polygon.csv), [checks.txt](checks.txt), and [orbits.csv](orbits.csv), respectively. The orbit script reads the saved polygon intervals as a final check. To test regenerated intervals, redirect the first command to polygon.csv in a fresh copy. All inputs are in [enclose.py](enclose.py). The exact decimal choices for the line threshold straddle sin² θ = 4 − 2√3. The equatorial spins 19/20 and 29/30 cover both values given in [Feng and Lü, Appendix A and Figure 2](https://arxiv.org/pdf/1911.12368).

## Rational area enclosures

The closed capture region obeys P ≥ √Δ √K for every exterior radius, where P = r²+a²+bx, Δ = (r−1)²−d² and K = (x+b)²+y². Continuity includes the horizon inequality. Set h = √Δ, Z = (x+b,y), e = (1,0) and

$$
g(h)=h^2+2\sqrt{h^2+d^2}+2-b^2.
$$

The condition is $h|Z|-bZ_1\le g(h)$ for every $h\ge0$. This is a convex region containing the origin in Z coordinates. A ray Z = ρ n, with unit direction n, must satisfy ρ(h−v) ≤ g(h) for v = b n₁.

[enclose.py](enclose.py) takes rational directions on the upper semicircle. In the first quadrant they are ((1−z²)/(1+z²), 2z/(1+z²)) for z = j/N, j = 0,…,N. Reflection supplies the second quadrant. Every value of v is bracketed by dyadic rationals by integer square roots. The scale is T = 2⁹². The optimizer only proposes points.

* **Inner triangle.** At each endpoint use a lower bound v₋ ≤ v. A proposed radius ρ is accepted if, for some rational 0 ≤ k ≤ 1,

$$
2-b^2+\rho v_-+2d\sqrt{1-k^2}\ \ge\ \max(0,\rho/2-k)^2.
$$

This suffices by Cauchy–Schwarz, since $\sqrt{h^2+d^2}\ge kh+d\sqrt{1-k^2}$. Minimize the resulting quadratic on $h\ge0$. The function `certify` checks this inequality by integers, testing the sign before squaring. Its k is H/U, or 1 if U = 0. Convexity places the triangle joining the two accepted points to the origin inside the region.

* **Outer triangle.** For any chosen H = hT ≥ 0, the linear inequality $(hn_i-be)\cdot Z\le g(h)$ holds throughout the region. On rays nᵢ and nⱼ its coefficients are h−vᵢ and h(nᵢ·nⱼ)−vⱼ. Use upper bounds for v and g. When both lower bounds for these coefficients are positive, the intercepts give an enclosing triangle in that angular wedge. The program takes the smaller valid upper area from the two choices of endpoint normal.

The area of each triangle together with its reflection is the product of its radii and the positive determinant of its directions. Integer division is outward throughout. The final division by π uses Machin's identity and the alternating arctangent series. Both N = 128 and 1024 were run. The finer intervals lie inside the coarse ones in all 14 cases. They distinguish both strict inequalities for 12 cases. The two unresolved by these intervals are Schwarzschild and a = 10⁻¹². The enclosures depend on the stated capture criterion and correct execution of this code. They have no separate formal verifier.

## Orbit calculation

[orbits.py](orbits.py) uses $t=r-1$. At b > 0 the exterior spherical orbit satisfies

$$
x=\frac{t^2-2-d^2-2d^2/t}{b},\qquad
\eta=\frac{(1+t)^3}{a^2}(3-t-4d^2/t^2),\qquad
y^2=\eta+a^2-b^2-x^2\cos^2\theta .
$$

At d = 0 delete the terms with numerator d² before evaluating at t = 0. The function x is increasing in the open exterior. Its zero supplies an interior point at which to bracket both ends of the visible interval. At extremality use t = 0 as the left endpoint if $y^2(0)\ge0$. The line joining the two limits has $x=-2/b$, $|y|\le\sqrt{8-b^2-4/b^2}$. See [Gralla, Lupsasca and Strominger, Appendix A](https://arxiv.org/pdf/1710.11112). Its contribution to the integral of y dx vanishes. The total area is twice the integral along the upper branch. The axial case uses the zero of the numerator of x and squared radius η+a². The zero-spin case uses the known disk. The [exact axial and extreme equatorial expressions in Section 4.1 of Universe 5, 220](https://www.mdpi.com/2218-1997/5/12/220) give independent benchmarks. At extreme equatorial spin A/M² = 15√3+16π, so normalization divides this entire value by 27π.

The orbit integral uses a sine-squared endpoint substitution, in log t near a positive but small left endpoint. It runs at 61 and 93 decimal digits. The reported changes measure precision sensitivity only. The values lie within the rational enclosures for all 14 cases. At a = 10⁻¹² and θ = π/2 the observed shortfall from one is about 5.56 × 10⁻²⁶. The displayed quadrature digits are diagnostic.

## Negative controls

[checks.py](checks.py) records how binary64 can merge the two sides of the critical inclination and lose an order-one value of η when d = 10⁻¹² and t = 2d. It tests the reversed translation sign, the error of imposing η = 0 off the equator, and rejection of endpoints moved outward by one dyadic step. On the extremal equatorial line at x = −2, y = 0 the radial polynomial is $(r-1)^2((r+1)^2-1)$, strictly positive for r > 1. A test restricted to double roots in the open exterior misses this boundary point.

For a further algebra check, set W = Z−3be, p = hn, u = |p−be| and t = √(h²+d²). The supporting inequalities become

$$
2(p-be)\cdot W \le 3u^2 +8+d^2+b^2-(t-2)^2 .
$$

For $k^2=2+d-b^2/4$, $hk+d\le2t$ by Cauchy–Schwarz. Thus $(t-2)^2\le(h-k)^2+d^2-2d+4-k^2$, while $(h-k)^2\le3(u-k)^2+3b^2/2$ by the reverse triangle inequality and completing a square. The right side of the support bound is at least 6ku. This gives the inner radius 3k. For the outer bound choose $p=be+\sqrt{(8+d^2+b^2)/3}\,m$ with m an arbitrary unit vector. This gives the outer radius $\sqrt{3(8+d^2+b^2)}$. The script checks 2,891 rational inner-support evaluations including repeats and both signs of spin. At extreme equatorial spin deleting the b² terms would break both disk bounds. The script and these checks are separate from any Lean verification.

## Geometry and counterexamples

Run `python -B geometry.py` with SymPy 1.14.0 and compare with [geometry.txt](geometry.txt). The script checks the squared-distance gap, tangent disks, the extremal limit, the radial minimization and two examples that test the hypotheses. It uses the signed dimensionless spin $j$ of the paper.

On the equator set $u=x-2j$ and $y=0$. For $j=1$ the radial test reads

$$
F(r)=\left(r-\frac{u+3}{2}\right)^2+\frac{(u+3)(5-u)}4
$$

at $u=5$ or $4.99$. For $j=-1/\sqrt{2}$ both points give $F(2)=7-\sqrt{2}u<0$. Translation alone fails to align opposite spin signs even for a strictly captured point. Reflection fixes the orientation and preserves area.

For the scale ambiguity let B have $j_B=1$ and $i_B=\pi/6$. Its half-width is $I_B=3+\sqrt3$. Let $t$ be the unique positive solution of $t^3+9t^2=16$. The vertical half-width satisfies $V_B^2=2(t+2)^3/[t(t+1)]$. With $k=I_B/V_B$, choose an equatorial view A with $j_A=(4k^2-1)\sqrt{1-k^2}$. The equatorial formula in Section V gives the same ratio exactly. As $V_A=\sqrt{27}$, choosing angular scales in the ratio $(M/D)_A/(M/D)_B=V_B/\sqrt{27}$ makes both extreme angular widths equal between A and B. This example leaves the known-scale and known-inclination results intact.


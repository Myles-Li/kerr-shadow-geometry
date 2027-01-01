# Disk geometry and area bounds for Kerr black hole shadows

[简体中文](README.zh.md)

[Read the preprint](manuscript/paper.pdf) · [Area theorem](lean/Kerr/Main.lean#L139) · [Lean scope](lean/VERIFICATION.md) · [Reproduction](#reproduction) · [Rebuild the paper](manuscript/BUILD.md)

How much of a parallel beam of light can a rotating black hole capture? In vacuum geometrical optics, the rays from one asymptotically flat Kerr exterior define a shadow on a flat impact plane. At extremal spin the outline can have a straight edge. Its horizontal and vertical spans alone would leave the area uncertain for a general convex shape. For Kerr, a family of disks describes the filled region exactly.

For mass $M>0$, $|a|\le M$, and every viewing angle, the analysis proves the Kerr case of the [area comparison in Feng and Lü, Eq. (7.1)](https://arxiv.org/abs/1911.12368),

$$
\frac{S}{4\pi}\ \le\ \frac{A_{\rm sh}}{27\pi}\ \le\ M^2 .
$$

Here $S$ is one quarter of the horizon area. The proof covers both the closed shadow and strict capture, including views down the spin axis and the extremal limit. Equality on either side requires zero spin. The optical calculation assumes illumination only from the chosen exterior's past null infinity. It does not model the brightness of a telescope image.

## What the geometry adds

* The two intersections of the horizontal axis with the boundary span the unique largest inscribed disk. The top and bottom span the unique smallest enclosing disk and realize the largest pairwise distance. Centers are unrestricted in these two optimizations.
* In the extremal equatorial example, with $M=1$ and positive spin, the horizontal endpoints are at −2 and 7. The largest inner circle has radius 4.5 about 2.5. The smallest outer circle has radius $\sqrt{27}$ about 2. Keeping the latter center fixed permits an inner radius of only 4.
* At fixed mass and viewing angle, first reflect negative-spin images horizontally to align the spin directions. Translate each image by subtracting the aligned displacement $2|a|\sin i$ from the horizontal coordinate. Each shadow at higher spin magnitude is a proper subset of every shadow at lower spin magnitude. Their areas strictly decrease, regardless of sign. Equatorial shadows share their top and bottom points.
* Given the angular scale $M/D_{\rm obs}$, the shortest and longest angular widths determine the dimensionless spin magnitude $|a|/M$ and, for nonzero spin, the inclination up to equatorial reflection. Given a nonpolar inclination, the ratio alone suffices for $|a|/M$. A dimensional value for $|a|$ also requires the mass. Exact uniqueness does not guarantee precision in the presence of noise.

### Two checks on the assumptions

* **Spin sign matters for containment.** Without reflection, use the signed translation $u=x-2j$ with $j=a/M$ on the equator. The point $(u,y)=(4.99,0)$ in units of $M$ is inside the shadow for $a/M=1$ and outside for $a/M=-1/\sqrt{2}$.
* **Two angular widths can coincide.** Without an independent scale or inclination, an extremal hole at 30 degrees and an equatorial view with $|a|/M$ about 0.76819 give identical extreme angular widths if the second angular scale is about 0.95094 times the first. Both shadows are noncircular. The [calculation](stress/geometry.py) and [derivation](stress/README.md#geometry-and-counterexamples) give the exact construction.

## Relation to existing results

[Takahashi](https://arxiv.org/abs/astro-ph/0505316) gives the coordinate spans. [Goodchild](https://doi.org/10.5281/zenodo.23136851) gives area quadratures and special cases. The normal formula of [Gralla and Lupsasca](https://arxiv.org/pdf/2007.10336#page=8) leads to a short proof of the two optimal circles, explained in Section III. [Wong and Mummery](https://arxiv.org/abs/2611.14625) treat radial root selection including the extremal obstruction.

[Macedo et al.](https://arxiv.org/pdf/1308.0018#page=5) and [Zhou et al.](https://arxiv.org/pdf/2611.40812#page=17) illustrate how area varies with spin. [Johnson et al.](https://arxiv.org/pdf/1907.04329#page=8) stated uniqueness from size and asymmetry, and [Keeble et al.](https://arxiv.org/abs/2502.20312) implemented a numerical inversion. [Tsupko](https://arxiv.org/pdf/1702.04005#page=5) discussed the equatorial spin limit and a near-extremal approximation.

The paper proves the area inequalities and equality cases across the entire Kerr parameter range. Its disk description of the filled region also gives exact containment, sharp bounds uniform in inclination at a prescribed center, and strict ordering of sets and projected widths. We make no priority claim. The proof uses a vacuum impact plane at infinity. It supplies no inference about emission from plasma or a finite-distance image.

## Reproduction

To check an unmodified checkout on Linux, run `sha256sum -c SHA256SUMS` at the repository root before rebuilding. The manifest covers the tracked files other than itself. Rebuilt PDFs can differ in timestamp.

1. **Lean 4.** Use the pinned [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json). Follow the [setup and verification commands](lean/VERIFICATION.md#reproduction) inside `lean`. The main statements are [Kerr.shadow_area](lean/Kerr/Main.lean#L139), [Kerr.capture_area](lean/Kerr/Main.lean#L144), [Kerr.equality_iff](lean/Kerr/Conclusions.lean#L31), [Kerr.physical_boundary](lean/Kerr/Conclusions.lean#L41), [Kerr.optimal_area](lean/Kerr/OptimalArea.lean#L68), [Kerr.shadow_area_strict_spin](lean/Kerr/Spin.lean#L123) and [Kerr.inverse_known_scale](lean/Kerr/Inverse.lean#L72).
2. **Symbolic and numerical tests.** Run `python -B verify.py` from this directory with SymPy 1.14.0 and mpmath 1.3.0. The script stages nine programs in an empty temporary directory. The reference run used CPython 3.13.17 on x64. The numerical controls use assertions and compare output with stored snapshots. Floating-point diagnostics can depend on platform and library versions. The [numerical notes](stress/README.md), [enclosures](stress/polygon.csv), [quadratures](stress/orbits.csv), [optimal circles](stress/optimal.csv), [support checks](stress/support.csv) and [conditioning examples](stress/conditioning.csv) include axial and extremal tests.
3. **Interpretation.** Sections II and V of the paper supply the physical continuation and the written optimization arguments. [Capture notes](capture/Capture.md) give a second route to the area estimate. [Support checks](stress/support-audit.md) document precision loss. The [index](lean/VERIFICATION.md) separates the proven Lean implications from the analytical steps and observational assumptions.

The formal proof starts with the physical radial quartic. The [verification index](lean/VERIFICATION.md#limits-of-the-verification) identifies the steps in constructing and continuing geodesics that rely on written arguments. The fixed-spin optimization over inclination and the scale-free ratio proof in Sections V B and V C are also written arguments. The [build log](evidence/lean.log) includes sequential module checks and a fresh kernel replay with imports.

## License and attribution

The [license notice](LICENSE.md) covers the original software and Lean sources under MIT and the original text, figures and explanatory material under CC BY 4.0. Third-party sources and dependencies retain their own terms. Please cite *Disk geometry and area bounds for Kerr black hole shadows*, version v1.0.0 or the exact commit, and the [versioned repository](https://github.com/Myles-Physics-Research/kerr-shadow-geometry/tree/v1.0.0).

The archive contains original research files and local verification evidence. It excludes third-party paper PDFs, toolchains and dependency caches. The sources, code and text were developed with AI assistance. No journal acceptance or external peer review is implied. See [rights and attribution](LICENSE.md).

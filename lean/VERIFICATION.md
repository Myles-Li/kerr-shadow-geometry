# Verification index

All names below are in the namespace `Kerr`. The mathematical object is a set of physical impact points `z : ℂ`. Its area is real-valued two-dimensional Lebesgue measure. The definitions and theorems can be inspected directly in the linked modules. The manuscript equation numbers refer to [paper.pdf](../manuscript/paper.pdf).

## Exact starting point

For real mass `M`, spin parameter `a`, inclination `i` in radians and real radius `r`, [Main](Kerr/Main.lean) defines

~~~text
gap M a       = sqrt (M^2 - a^2)
horizon M a   = M + gap M a
entropy M a   = π ((horizon M a)^2 + a^2)
quartic M a i z r =
    (r^2 + a^2 + a sin(i) Re(z))^2
  - (r^2 - 2 M r + a^2) ((Re(z) + a sin(i))^2 + Im(z)^2)
~~~

`shadow M a i` requires this quartic to be nonnegative at every radius from the horizon through the exterior. `captured M a i` requires strict positivity on the same closed ray. The endpoint matters. A strictly positive open exterior can still have an asymptotic horizon ray.

The main result `shadow_area` takes only `0 < M`, `|a| ≤ M`, and an arbitrary real `i`. It proves

~~~text
entropy M a / (4π) ≤ area (shadow M a i) / (27π)
area (shadow M a i) / (27π) ≤ M^2
~~~

No hypothesis about an inscribed disk, an enclosing disk, visibility, convexity, area, or a restricted angular interval appears in this result. `capture_area` uses the open convention. `area_bounds` permits any intermediate set. [Conclusions](Kerr/Conclusions.lean) gives `equality_iff` for each endpoint, `shadow_area_strict` for nonzero spin and `schwarzschild_area`. Use `captured_area_eq_shadow` to transfer equality cases to strict capture.

## Map from the paper to the code

| Paper | Lean declarations and domain | What follows |
|---|---|---|
| II A, (6)–(8) | [Metric](Kerr/Metric.lean), `BL.lower_form`, `BL.lower_raise`, `BL.raise_lower`, `BL.separation`, `BL.mino_acceleration` | Inverse metric, separated Hamiltonian and radial acceleration in a valid angular chart. The Boyer–Lindquist inverse requires nonzero Δ, Σ and sine of the polar angle θ measured from the rotation axis. The acceleration uses the null constraint and the two local Hamilton equations. |
| II A, angular motion | [Angular](Kerr/Angular.lean), `Angular.hamiltonian`, `Angular.conserved`, `Angular.trajectory_bound`, `Angular.pole` | For the stated differentiable angular flow on an open connected interval, the initial sphere and tangency constraints persist, L and K are conserved and the angular momentum stays bounded. The rotational coefficient is allowed to vary. |
| II A, (9)–(10) | [Screen](Kerr/Screen.lean), `Screen.round_frame`, `Screen.initial_constants`, `Screen.pole_screen`, `Screen.observed_constants`, [Potential](Kerr/Potential.lean), `screen_map` | Initial angular covectors at arbitrary screen positions, orthonormal frames at both poles, limiting projection and Kerr constants. The limit result assumes convergence of angular data and frames and eventual tangency and constant integrals. It also identifies the projected limits when specified. |
| II B, horizon | [Metric](Kerr/Metric.lean), `BL.regular_chart`, `BL.regular_separation`, `BL.horizon_velocity`, `BL.regular_radial_momentum` | Algebra of the regular coordinates and the two signs of radial motion. Regular inverse identities allow zero Δ. Angular coordinate singularities require the separate sphere description. |
| II B, radial travel | [Flight](Kerr/Flight.lean), `flight_iff`, `flight_area` | Inverse radial Mino time exists from reciprocal radius 0 to the reciprocal horizon, with finite strictly positive derivative satisfying the squared clock equation, exactly for strict capture. The proof integrates a continuous positive inverse square root, extending via clamping for endpoint derivatives. |
| II B–D, (11)–(16) | [Orbit](Kerr/Orbit.lean), `orbit_double_factor`, `orbit_no_barrier`, `orbit_horizon_iff`, `orbit_extremal_line`, `orbit_extremal_threshold`, `orbit_visible_interval`, [Conclusions](Kerr/Conclusions.lean), `physical_boundary` | Exact topological frontier on the physical screen iff the exterior spherical equations have a solution or the extremal horizon condition holds. Includes a zero-length face at the threshold and `orbit_spurious_example` excluding an inaccessible double zero. |
| II C | [Body](Kerr/Body.lean), `shadow_compact`, `shadow_convex`, `interior_shadow_eq_captured`, `closure_captured_eq_shadow`, `shadow_frontier_null`, `shadow_area_convention` | The closure, interior and area statements, including any intermediate boundary convention. |
| III A, (2), (19) | [Radial](Kerr/Radial.lean), `radial_identity`, `nonEscape_iff_disks`, [Main](Kerr/Main.lean), `parameters`, `shadow_iff`, `captured_iff` | The normalized arguments `a,d,s,u,y` mean signed j, d, s, x−2s, y. Normalization follows from the physical quartic. The disk test multiplies the written slack by the positive factor h+1. It is an equivalence for the closed region. |
| III B, (3), (20)–(22) | [Inball](Kerr/Inball.lean), `inball_all`, [Circum](Kerr/Circum.lean), `optimum_unique`, `circum_all`, [Geometry](Kerr/Geometry.lean), `minimum_width`, `diameter_all`, [OptimalArea](Kerr/OptimalArea.lean), `height_range`, `optimal_area` | Existence and global uniqueness of both optimal disks with arbitrary centers. The upper bound charges the full squared displacement of any alternative center. Vertical contacts attain the diameter. Physical area lies between the two optimal disk areas. |
| IV, (23)–(28) | [Disks](Kerr/Disks.lean), `disk_lower`, `inner_closed`, `inner_open`, [Sharp](Kerr/Sharp.lean), `sharp_inner_closed`, `sharp_outer_closed`, `strict_nesting_at_inclination` | Sharp uniform bounds at the prescribed center over the inclination interval. The normalized sine is in [0,1]. The signed spin may be negative. Strict nesting compares a spin with a nonnegative multiple of the same spin after translation. To compare opposite signs first reflect one screen horizontally. The area ordering needs no orientation convention. |
| I, IV, (5), (26) | [Area](Kerr/Area.lean), `area_sq_bounds`, [Main](Kerr/Main.lean), `stronger_bounds`, `shadow_area`, `capture_area`, [Strict](Kerr/Strict.lean), `missing_point`, [Spin](Kerr/Spin.lean), `shadow_area_strict_spin` | Finite-area comparison using actual balls, the nonzero-spin gap and strict decrease in absolute spin for every fixed inclination and mass. |
| V A, (29)–(30) | [Support](Kerr/Support.lean), `support_finite`, `support_stationary_exists`, [Widths](Kerr/Widths.lean), `directionalWidth_exists`, `directionalWidth_strict`, `directionalWidth_extrema` | Finite stationary circles certify the unique contact. Existence uses a strict open-side condition on the slope. Width ordering and the equality directions include horizontal extremal faces through attained endpoints, without requiring a finite minimizing index on that face. |
| V A, inversion | [Inverse](Kerr/Inverse.lean), `vertical_width`, `widths_exist`, `widths_determine_spin`, `inverse_known_scale` | Equality of the two normalized widths at a common mass implies equality of spin magnitudes and, for nonzero spin, equality of absolute sines. For angular measurements the two extreme widths must be converted using the known angular scale. |
| V B, (34) | [Spans](Kerr/Spans.lean), `horizontal_span_all`, `universal_inball` | An independent interpolation estimate, 9 ≤ W ≤ 2√27 and both equality criteria. The trigonometric sharp bound at each fixed spin is proved separately in the text. |

## Limits of the verification

The restriction to extreme widths matters. Two arbitrary orthogonal directions need not suffice. At 45 degrees to the axes the two widths coincide by reflection symmetry. For an equatorial view at sufficiently small positive spin their common value is below the Schwarzschild diameter and above the extremal polar diameter. By continuity an axial disk has the same two widths. This example is an analytical observation outside the Lean declarations.

The code accepts the displayed Kerr metric as the model and the usual horizon and entropy definitions. The finite-dimensional computations do not construct a global spacetime solution. The proof that a past-traced light ray in the specified exterior has precisely the stated classification is in Section II. It uses ordinary existence, uniqueness and continuation of smooth ODEs, the relation between the Hamiltonian and null geodesics, and the behavior of simple and multiple roots in the time integrals. The regular angular and radial calculations are separate formal components. They are not assembled into a formal construction of the full geodesic flow at infinity, through poles and through the horizon.

The continuous dependence of areas and projected extrema, the quadrature in (17), the full support formula at a limiting slope, the differentiations at fixed spin in (31)–(34), and the scale-free argument in (35)–(39) are analytic proofs in the text. The numerical scripts have no role as Lean premises. No brightness inference or generalization beyond Kerr is verified.

## Reproduction

On Linux with Bash, Git, elan, and access to the Lean and Mathlib distributions, start in this directory. The tracked Lake manifest locks the dependency revisions. The cache command requests the imported Mathlib modules and their transitive dependencies.

~~~bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1
elan toolchain install "$(cat lean-toolchain)"
lean --version
mapfile -t deps < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' Kerr.lean Kerr/*.lean | LC_ALL=C sort -u)
(( ${#deps[@]} > 0 ))
lake exe cache get "${deps[@]}"
lake env bash check.sh
~~~

Alternatively use an existing matching Lean executable, `leanchecker` and a `LEAN_PATH` containing the prebuilt dependencies, then run `bash check.sh`. This is the local verification path. Lean is 4.36.0. Mathlib is locked to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The script excludes prebuilt Kerr objects, builds into an empty temporary directory with warnings treated as errors, screens for common placeholders, extra axioms and native decision procedures, restricts the root file to imports and axiom reports, and prints axiom checks and source hashes. The source filter is a text check. For this release, [audit.py](audit.py) separately compares the complete build log with the source digests, public theorem names and reported axiom sets. Run `python -B audit.py ../evidence/lean.log` from this directory or substitute a complete fresh log. If Git metadata are absent, the script prints the expected Mathlib revision but cannot verify its checkout. All modules containing definitions or proofs are replayed in separate LeanChecker processes against their imports. The root file is restricted to imports and dependency reports. The active proof checks rely only on Lean's standard `propext`, `Classical.choice`, and `Quot.sound` or subsets thereof. The compiler and LeanChecker share the Lean kernel. This is a second replay, not a second implementation of dependent type theory.

For a single chain use `lake env bash check.sh Kerr.Conclusions`. An optional, more expensive `KERR_FRESH=1 lake env bash check.sh` requests replay of the whole imported environment from an empty kernel after the project checks. The default command reuses prebuilt dependency modules. Source checks, project replay, and a replay of all library dependencies are different operations.

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The screen is the Euclidean plane ℂ with its standard Lebesgue measure.
The comparison is valid even for outer measure. For a Borel shadow it is
ordinary area. Finiteness is proved before applying monotonicity of toReal.
-/

open MeasureTheory

namespace Kerr
noncomputable section

/-- Real-valued planar Lebesgue area, used only on sets of finite volume. -/
def area (S : Set ℂ) : ℝ := (volume S).toReal

/-- Squared physical distance expressed in mass-normalized coordinates. -/
theorem screen_dist_sq {M : ℝ} (hM : 0 < M) (b : ℝ) (z : ℂ) :
    dist z ((M * (2 * b) : ℝ) : ℂ) ^ 2 =
      M ^ 2 * ((z.re / M - 2 * b) ^ 2 + (z.im / M) ^ 2) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- Convert a normalized upper bound into physical disk containment. -/
theorem subset_closedBall {M b U : ℝ} {S : Set ℂ}
    (hM : 0 < M) (hU : 0 ≤ U)
    (hout : ∀ z ∈ S, (z.re / M - 2 * b)^2 + (z.im / M)^2 ≤ U) :
    S ⊆ Metric.closedBall ((M * (2 * b) : ℝ) : ℂ) (M * Real.sqrt U) := by
  intro z hz
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ M * Real.sqrt U),
    screen_dist_sq hM, mul_pow, Real.sq_sqrt hU]
  exact mul_le_mul_of_nonneg_left (hout z hz) (sq_nonneg _)

/-- The inner disk can be open, including when rays on its edge are excluded. -/
theorem ball_subset {M b L : ℝ} {S : Set ℂ}
    (hM : 0 < M) (hL : 0 ≤ L)
    (hin : ∀ z : ℂ, (z.re / M - 2 * b)^2 + (z.im / M)^2 < L → z ∈ S) :
    Metric.ball ((M * (2 * b) : ℝ) : ℂ) (M * Real.sqrt L) ⊆ S := by
  intro z hz
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ M * Real.sqrt L),
    screen_dist_sq hM, mul_pow, Real.sq_sqrt hL] at hz
  exact hin z ((mul_lt_mul_iff_right₀ (by positivity : 0 < M ^ 2)).mp hz)

theorem area_ball {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (c : ℂ) :
    area (Metric.ball c (M * Real.sqrt R)) = M ^ 2 * R * Real.pi := by
  rw [area, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi,
    mul_pow, Real.sq_sqrt hR]

theorem area_closedBall {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (c : ℂ) :
    area (Metric.closedBall c (M * Real.sqrt R)) = M ^ 2 * R * Real.pi := by
  rw [area, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi,
    mul_pow, Real.sq_sqrt hR]

/-- Area comparison from pointwise tests. L and U are squares of normalized
radii and b is a signed, dimensionless displacement parameter. -/
theorem area_sq_bounds {M b L U : ℝ} {S : Set ℂ}
    (hM : 0 < M) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hin : ∀ z : ℂ, (z.re / M - 2 * b)^2 + (z.im / M)^2 < L → z ∈ S)
    (hout : ∀ z ∈ S, (z.re / M - 2 * b)^2 + (z.im / M)^2 ≤ U) :
    M ^ 2 * L * Real.pi ≤ area S ∧ area S ≤ M ^ 2 * U * Real.pi := by
  have hi := ball_subset hM hL hin
  have ho := subset_closedBall hM hU hout
  have hfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono ho) measure_closedBall_lt_top
  let c : ℂ := ((M * (2 * b) : ℝ) : ℂ)
  constructor
  · rw [← area_ball hM hL c]
    exact ENNReal.toReal_mono hfin.ne (measure_mono hi)
  · rw [← area_closedBall hM hU c]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono ho)

/-- Entropy and mass bounds, with d the nonnegative normalized horizon gap. -/
theorem area_of_disks {M d b : ℝ} {S : Set ℂ}
    (hM : 0 < M) (hd : 0 ≤ d)
    (hin : ∀ z : ℂ, (z.re / M - 2 * b)^2 + (z.im / M)^2 < 27 * (1 + d) / 2 → z ∈ S)
    (hout : ∀ z ∈ S, (z.re / M - 2 * b)^2 + (z.im / M)^2 ≤ 27) :
    (2 * Real.pi * M ^ 2 * (1 + d)) / (4 * Real.pi) ≤ area S / (27 * Real.pi) ∧
      area S / (27 * Real.pi) ≤ M ^ 2 := by
  obtain ⟨lo, hi⟩ := area_sq_bounds hM (by positivity) (by positivity) hin hout
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 27 * Real.pi)).mpr
    convert lo using 1
    field_simp
    ring
  · apply (div_le_iff₀ (by positivity : 0 < 27 * Real.pi)).mpr
    linarith only [hi]

/-- The topological boundary of a convex screen region is Lebesgue null. -/
theorem convex_frontier_null {D : Set ℂ} (hD : Convex ℝ D) : volume (frontier D) = 0 :=
  hD.addHaar_frontier volume

/-- Every convention for including the edge of a convex region yields the
same Lebesgue area. The intermediate set need not itself be convex. -/
theorem area_between_interior_closure {S D : Set ℂ} (hD : Convex ℝ D)
    (hin : interior D ⊆ S) (hout : S ⊆ closure D) :
    NullMeasurableSet S volume ∧ area S = area D := by
  have hf := convex_frontier_null hD
  have hz : volume (S \ interior D) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left hout) hf
  have heq : S =ᵐ[volume] interior D :=
    (ae_subset.mpr hz).antisymm hin.eventuallySubset
  refine ⟨⟨interior D, isOpen_interior.measurableSet, heq⟩, ?_⟩
  unfold area
  rw [measure_congr heq, measure_interior_of_null_frontier hf]

/-- Missing a point of the outer disk gives strictness provided it is
missing even from the closure. Merely deleting one point would not suffice. -/
theorem area_lt_closedBall_of_gap {S : Set ℂ} {c z : ℂ} {r : ℝ}
    (hr : 0 < r) (hout : S ⊆ Metric.closedBall c r)
    (hz : z ∈ Metric.closedBall c r) (hgap : z ∉ closure S) :
    area S < area (Metric.closedBall c r) := by
  have hs := closure_minimal hout Metric.isClosed_closedBall
  have hfin : volume (closure S) < ⊤ :=
    lt_of_le_of_lt (measure_mono hs) measure_closedBall_lt_top
  apply lt_of_le_of_lt (ENNReal.toReal_mono hfin.ne (measure_mono subset_closure))
  apply (ENNReal.toReal_lt_toReal hfin.ne measure_closedBall_lt_top.ne).mpr
  by_contra! hle
  have hz0 : volume (Metric.closedBall c r \ closure S) = 0 := by
    rw [measure_sdiff hs isClosed_closure.measurableSet.nullMeasurableSet hfin.ne]
    exact tsub_eq_zero_iff_le.mpr hle
  have hz1 : volume (Metric.ball c r \ closure S) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall) hz0
  have hb : Metric.ball c r ⊆ closure S :=
    Set.sdiff_eq_empty.mp ((Metric.isOpen_ball.sdiff isClosed_closure).eq_empty_of_measure_zero hz1)
  have hc := closure_minimal hb isClosed_closure
  rw [closure_ball c hr.ne'] at hc
  exact hgap (hc hz)


/-- The translated normalized form of the strict upper comparison. -/
theorem area_lt_outer_of_gap {M b U : ℝ} {S : Set ℂ} {z : ℂ}
    (hM : 0 < M) (hU : 0 < U)
    (hout : ∀ w ∈ S, (w.re / M - 2 * b)^2 + (w.im / M)^2 ≤ U)
    (hz : (z.re / M - 2 * b)^2 + (z.im / M)^2 ≤ U) (hgap : z ∉ closure S) :
    area S < M ^ 2 * U * Real.pi := by
  have hzo := subset_closedBall (M := M) (b := b) (S := {z}) hM hU.le
    (by simpa using hz)
  rw [← area_closedBall hM hU.le ((M * (2 * b) : ℝ) : ℂ)]
  exact area_lt_closedBall_of_gap (by positivity) (subset_closedBall hM hU.le hout)
    (hzo (Set.mem_singleton z)) hgap

/-- For a closed shadow, omitting even a single point of the outer circle
forces strictness of the mass bound. -/
theorem area_lt_mass_of_missing {M b : ℝ} {S : Set ℂ} {z : ℂ}
    (hM : 0 < M) (hS : IsClosed S)
    (hout : ∀ w ∈ S, (w.re / M - 2 * b)^2 + (w.im / M)^2 ≤ 27)
    (hz : (z.re / M - 2 * b)^2 + (z.im / M)^2 = 27) (hmiss : z ∉ S) :
    area S / (27 * Real.pi) < M ^ 2 := by
  have hgap : z ∉ closure S := by rwa [hS.closure_eq]
  have hlt := area_lt_outer_of_gap hM (by norm_num) hout hz.le hgap
  apply (div_lt_iff₀ (by positivity : 0 < 27 * Real.pi)).mpr
  linarith

end
end Kerr

#print axioms Kerr.area_sq_bounds
#print axioms Kerr.area_of_disks
#print axioms Kerr.convex_frontier_null
#print axioms Kerr.area_between_interior_closure
#print axioms Kerr.area_lt_outer_of_gap
#print axioms Kerr.area_lt_mass_of_missing

import Kerr.Body
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite transverse radial flight. T(v) is elapsed backward Mino time.
A differentiable clock with finite positive slope on the entire reciprocal
interval excludes both exterior turns and asymptotic horizon roots. -/
open Set MeasureTheory
namespace Kerr
noncomputable section

def transverseFlight (M a i : ℝ) (z : ℂ) : Prop :=
  ∃ T : ℝ → ℝ, T 0 = 0 ∧ 0 < T (horizon M a)⁻¹ ∧
    StrictMonoOn T (Icc 0 (horizon M a)⁻¹) ∧
    ∀ x ∈ Icc 0 (horizon M a)⁻¹, ∃ v : ℝ, 0 < v ∧ HasDerivAt T v x ∧
      v^2 * compactQ M a i z x = 1

theorem flight_iff {M : ℝ} (hM : 0 < M) (a i : ℝ) (z : ℂ) :
    transverseFlight M a i z ↔ z ∈ captured M a i := by
  rw [compact_capture hM]
  constructor
  · rintro ⟨_, _, _, _, h⟩ x hx
    obtain ⟨v,hv,_,he⟩ := h x hx
    exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one : 0 < v^2 * compactQ M a i z x)
      (sq_nonneg _)
  intro h
  let b := (horizon M a)⁻¹
  have hb : 0 < b := inv_pos.mpr (add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _))
  let g : ℝ → ℝ := fun x => compactQ M a i z (max 0 (min x b))
  have hg : Continuous g := by unfold g compactQ; fun_prop
  have hp (x : ℝ) : 0 < g x :=
    h _ ⟨le_max_left _ _, max_le hb.le (min_le_right _ _)⟩
  let f : ℝ → ℝ := fun x => (Real.sqrt (g x))⁻¹
  have hf : Continuous f := hg.sqrt.inv₀ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  have hfpos (x : ℝ) : 0 < f x := inv_pos.mpr (Real.sqrt_pos.mpr (hp x))
  let T : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t
  have hd (x : ℝ) : HasDerivAt T (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hm : StrictMono T := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact hfpos x
  have h0 : T 0 = 0 := by simp [T]
  refine ⟨T,h0,h0 ▸ hm hb,hm.strictMonoOn _,?_⟩
  intro x hx
  refine ⟨f x, hfpos x, hd x, ?_⟩
  have he : g x = compactQ M a i z x := by
    unfold g
    rw [min_eq_left hx.2, max_eq_right hx.1]
  unfold f
  rw [← he, inv_pow, Real.sq_sqrt (hp x).le, inv_mul_cancel₀ (hp x).ne']

theorem flight_area {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    entropy M a / (4*Real.pi) ≤ area {z | transverseFlight M a i z} / (27*Real.pi) ∧
    area {z | transverseFlight M a i z} / (27*Real.pi) ≤ M^2 := by
  rw [show {z | transverseFlight M a i z} = captured M a i from Set.ext (flight_iff hM a i)]
  exact capture_area hM ha i
end
end Kerr
#print axioms Kerr.flight_iff
#print axioms Kerr.flight_area

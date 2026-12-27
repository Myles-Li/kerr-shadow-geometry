import Kerr.Body
import Kerr.Sharp

/-!
Strict decrease in shadow area at fixed mass and inclination. Translation
is essential for the nesting argument. A point in strict capture outside
the other *closed* shadow yields a nonempty open difference.
-/

open Set MeasureTheory
namespace Kerr
noncomputable section

private def shift (a i : ℝ) (z : ℂ) : ℂ := z + ((2*(a*Real.sin i) : ℝ) : ℂ)

private theorem shift_cont (a i : ℝ) : Continuous (shift a i) :=
  continuous_id.add continuous_const

private theorem shift_volume (a i : ℝ) (S : Set ℂ) :
    volume ((shift a i) ⁻¹' S) = volume S :=
  measure_preimage_add_right volume _ _

private theorem shift_shadow_iff {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    shift a i z ∈ shadow M a i ↔
      NonEscape (a/M) (gap M a/M) (a/M*Real.sin i) (z.re/M) (z.im/M) := by
  rw [shadow_iff hM ha, shift, Complex.add_re, Complex.ofReal_re,
    Complex.add_im, Complex.ofReal_im, add_zero]
  rw [show (z.re + 2*(a*Real.sin i))/M - 2*(a/M*Real.sin i) = z.re/M by ring]

private theorem shift_captured_iff {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    shift a i z ∈ captured M a i ↔
      Capture (a/M) (gap M a/M) (a/M*Real.sin i) (z.re/M) (z.im/M) := by
  rw [captured_iff hM ha, shift, Complex.add_re, Complex.ofReal_re,
    Complex.add_im, Complex.ofReal_im, add_zero]
  rw [show (z.re + 2*(a*Real.sin i))/M - 2*(a/M*Real.sin i) = z.re/M by ring]

private theorem gap_area_lt {S T V : Set ℂ} (hS : IsClosed S) (hV : IsOpen V)
    (hT : volume T < ⊤) (hST : S ⊆ T) (hVT : V ⊆ T) (hw : (V \ S).Nonempty) :
    area S < area T := by
  have hpos := (hV.sdiff hS).measure_pos volume hw
  have hfin := lt_of_le_of_lt (measure_mono hST) hT
  have hD := lt_of_lt_of_le hpos (measure_mono (sdiff_subset_sdiff_left hVT))
  rw [measure_sdiff hST hS.measurableSet.nullMeasurableSet hfin.ne] at hD
  apply (ENNReal.toReal_lt_toReal hfin.ne hT.ne).mpr
  exact tsub_pos_iff_lt.mp hD

theorem shadow_area_strict_of_sin_nonneg {M a b i : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ M)
    (hi : 0 ≤ Real.sin i) :
    area (shadow M b i) < area (shadow M a i) := by
  have hb0 := lt_of_le_of_lt ha hab
  have haM : |a| ≤ M := (abs_of_nonneg ha).le.trans (hab.le.trans hb)
  have hbM : |b| ≤ M := (abs_of_nonneg hb0.le).le.trans hb
  obtain ⟨hd, had, _⟩ := parameters hM hbM i
  obtain ⟨he, hae, _⟩ := parameters hM haM i
  let c := a/b
  have hc : 0 ≤ c := div_nonneg ha hb0.le
  have hc1 : c < 1 := (div_lt_one hb0).mpr hab
  have hca : c*(b/M) = a/M := by
    unfold c
    rw [← mul_div_assoc, div_mul_cancel₀ _ hb0.ne']
  have hce : (c*(b/M))^2+(gap M a/M)^2 = 1 := by rw [hca, hae]
  have hST : shift b i ⁻¹' shadow M b i ⊆ shift a i ⁻¹' shadow M a i := by
    intro z hz
    have hz' := (shift_shadow_iff hM hbM i z).mp hz
    have h := nonEscape_nested_at_inclination hd had hi (Real.sin_le_one i)
      hc hc1.le he hce hz'
    rw [hca] at h
    exact (shift_shadow_iff hM haM i z).mpr h
  have hVT : shift a i ⁻¹' captured M a i ⊆ shift a i ⁻¹' shadow M a i :=
    preimage_mono (captured_subset M a i)
  have hw : ((shift a i ⁻¹' captured M a i) \ (shift b i ⁻¹' shadow M b i)).Nonempty := by
    obtain ⟨u,hu,hu'⟩ := strict_nesting_at_inclination hd had hi (Real.sin_le_one i)
      (div_ne_zero hb0.ne' hM.ne') hc hc1 he hce
    rw [hca] at hu
    refine ⟨((M*u : ℝ) : ℂ), ?_, ?_⟩
    · apply (shift_captured_iff hM haM i _).mpr
      rwa [Complex.ofReal_re, Complex.ofReal_im, mul_div_cancel_left₀ _ hM.ne', zero_div]
    · intro h
      apply hu'
      have hz := (shift_shadow_iff hM hbM i ((M*u : ℝ) : ℂ)).mp h
      rwa [Complex.ofReal_re, Complex.ofReal_im, mul_div_cancel_left₀ _ hM.ne', zero_div] at hz
  have hT : volume (shift a i ⁻¹' shadow M a i) < ⊤ := by
    rw [shift_volume]
    exact (shadow_compact hM haM i).measure_lt_top
  have h := gap_area_lt ((shadow_closed hM hbM i).preimage (shift_cont b i))
    ((captured_open hM a i).preimage (shift_cont a i)) hT hST hVT hw
  unfold area at *
  rwa [shift_volume, shift_volume] at h

/-- Reversing the projected spin reflects the screen through the origin,
which preserves area. -/
theorem shadow_area_congr (M : ℝ) {a b i j : ℝ} (hab : a^2 = b^2)
    (hproj : (a * Real.sin i)^2 = (b * Real.sin j)^2) :
    area (shadow M a i) = area (shadow M b j) := by
  have hH : horizon M a = horizon M b := by unfold horizon gap; rw [hab]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hproj with hs | hs
  · have hq (z : ℂ) (r : ℝ) : quartic M a i z r = quartic M b j z r := by
      unfold quartic
      rw [hab, hs]
    have hs' : shadow M a i = shadow M b j := by
      ext z
      simp only [shadow, mem_ofPred_eq, hH, hq]
    rw [hs']
  · have hq (z : ℂ) (r : ℝ) : quartic M a i z r = quartic M b j (-z) r := by
      unfold quartic
      rw [hab, hs, Complex.neg_re, Complex.neg_im]
      ring
    have hs' : shadow M a i = Neg.neg ⁻¹' shadow M b j := by
      ext z
      simp only [shadow, mem_ofPred_eq, hH, hq, mem_preimage]
    rw [area, area, hs', Measure.measure_preimage_neg]

private theorem shadow_area_abs (M a i : ℝ) :
    area (shadow M a i) = area (shadow M |a| (Real.arcsin |Real.sin i|)) := by
  apply shadow_area_congr M (sq_abs a).symm
  rw [Real.sin_arcsin (by linarith [abs_nonneg (Real.sin i)]) (Real.abs_sin_le_one i),
    ← abs_mul, sq_abs]

/-- At fixed mass and inclination the shadow area strictly decreases with
absolute spin. Both signs of spin and all real angle representatives are
allowed. The endpoint cases include zero and extremal spin. -/
theorem shadow_area_strict_spin {M a b : ℝ} (hM : 0 < M) (hab : |a| < |b|)
    (hb : |b| ≤ M) (i : ℝ) :
    area (shadow M b i) < area (shadow M a i) := by
  rw [shadow_area_abs M b i, shadow_area_abs M a i]
  apply shadow_area_strict_of_sin_nonneg hM (abs_nonneg a) hab hb
  rw [Real.sin_arcsin (by linarith [abs_nonneg (Real.sin i)]) (Real.abs_sin_le_one i)]
  exact abs_nonneg _

theorem captured_area_strict_spin {M a b : ℝ} (hM : 0 < M) (hab : |a| < |b|)
    (hb : |b| ≤ M) (i : ℝ) :
    area (captured M b i) < area (captured M a i) := by
  rw [captured_area_eq_shadow hM hb, captured_area_eq_shadow hM (hab.le.trans hb)]
  exact shadow_area_strict_spin hM hab hb i

/-- At fixed mass and inclination the area determines exactly the
absolute spin. -/
theorem shadow_area_eq_iff_abs_spin {M a b : ℝ} (hM : 0 < M) (ha : |a| ≤ M)
    (hb : |b| ≤ M) (i : ℝ) :
    area (shadow M a i) = area (shadow M b i) ↔ |a| = |b| := by
  constructor
  · intro h
    rcases lt_trichotomy |a| |b| with h₁|h₂|h₃
    · exact False.elim ((shadow_area_strict_spin hM h₁ hb i).ne h.symm)
    · exact h₂
    · exact False.elim ((shadow_area_strict_spin hM h₃ ha i).ne h)
  · intro h
    rw [shadow_area_abs M a i, shadow_area_abs M b i, h]

theorem shadow_area_strictAntiOn {M : ℝ} (hM : 0 < M) (i : ℝ) :
    StrictAntiOn (fun a : ℝ => area (shadow M a i)) (Icc 0 M) := by
  intro a ha b hb hab
  apply shadow_area_strict_spin hM
  · rwa [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  · exact (abs_of_nonneg hb.1).le.trans hb.2

end
end Kerr
#print axioms Kerr.shadow_area_strict_of_sin_nonneg
#print axioms Kerr.shadow_area_congr
#print axioms Kerr.shadow_area_strict_spin
#print axioms Kerr.captured_area_strict_spin
#print axioms Kerr.shadow_area_eq_iff_abs_spin
#print axioms Kerr.shadow_area_strictAntiOn

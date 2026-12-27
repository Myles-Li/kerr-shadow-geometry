import Kerr.Conclusions
import Kerr.Spans

/-! Sharp vertical size, inverse recovery of the polar spin component, and
physical area between the two optimal disks, which may have different centers. -/
open MeasureTheory
namespace Kerr
noncomputable section

theorem height_remainder {c t : ℝ} (ht : optimum c t) (v : ℝ) :
    c*v^3+(4+2*c)*v^2+12*v+8 - v*heightSq c t =
      (v-t)^2*(c*v+4+2*c*(1+t)) := by
  unfold heightSq
  linear_combination -2 * ht.2.2

theorem height_minimum {c t v : ℝ} (hc : 0 ≤ c) (ht : optimum c t) (hv : 0 < v) :
    v*heightSq c t ≤ c*v^3+(4+2*c)*v^2+12*v+8 := by
  have ht0 : 0 < t := by linarith [ht.1]
  rw [← sub_nonneg, height_remainder ht]
  positivity

theorem height_strict {c e t v : ℝ} (hc : 0 ≤ c) (hce : c < e)
    (ht : optimum c t) (hv : optimum e v) :
    heightSq c t < heightSq e v := by
  have hv0 : 0 < v := by linarith [hv.1]
  have he := height_remainder hv v
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
  apply lt_of_mul_lt_mul_left _ hv0.le
  linarith only [he, height_minimum hc ht hv0,
    mul_pos (sub_pos.mpr hce) (show 0 < v^3+2*v^2 by positivity)]

theorem height_identifies {c e t v : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (ht : optimum c t) (hv : optimum e v) :
    heightSq c t = heightSq e v ↔ c = e := by
  constructor
  · intro h
    rcases lt_trichotomy c e with h₁|h₂|h₃
    · exact ((height_strict hc h₁ ht hv).ne h).elim
    · exact h₂
    · exact ((height_strict he h₃ hv ht).ne h.symm).elim
  · rintro rfl
    rw [optimum_unique hc ht hv]

theorem height_range {c t : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : optimum c t) :
    12+8*Real.sqrt 2 ≤ heightSq c t ∧ heightSq c t ≤ 24+3*c ∧
    heightSq c t ≤ 27 ∧ (heightSq c t = 12+8*Real.sqrt 2 ↔ c = 0) ∧
    (heightSq c t = 27 ↔ c = 1) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h0 : optimum 0 (Real.sqrt 2) := by
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [Real.sqrt_nonneg (2:ℝ)]
    · nlinarith
    · linarith
  have h1 : optimum 1 1 := by norm_num [optimum]
  have e0 : heightSq 0 (Real.sqrt 2) = 12+8*Real.sqrt 2 := by unfold heightSq; ring
  have e1 : heightSq 1 1 = 27 := by norm_num [heightSq]
  have hlow := height_identifies hc (le_refl _) ht h0
  have hhigh := height_identifies hc zero_le_one ht h1
  rw [e0] at hlow
  rw [e1] at hhigh
  have hu : heightSq c t ≤ 24+3*c := by linarith [height_minimum hc ht zero_lt_one]
  refine ⟨?_, hu, by linarith, hlow, hhigh⟩
  · rcases hc.eq_or_lt with h|h
    · exact (hlow.mpr h.symm).ge
    · exact e0.symm.le.trans (height_strict le_rfl h h0 ht).le


theorem optimal_area {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    let j := a/M
    let d := gap M a / M
    let s := j*Real.sin i
    ∃ L U t, horizontalEnds j d s L U ∧ optimum (d^2+s^2) t ∧
      ((U-L)/2)^2 ≤ area (shadow M a i)/(Real.pi*M^2) ∧
      area (shadow M a i)/(Real.pi*M^2) ≤ heightSq (d^2+s^2) t ∧
      heightSq (d^2+s^2) t ≤ 27-3*(j^2-s^2) := by
  dsimp only
  let j := a/M
  let s := j*Real.sin i
  let d := gap M a / M
  let c := d^2+s^2
  obtain ⟨hd,had,hs⟩ := parameters hM ha i
  obtain ⟨L,U,_,he,hi,_⟩ := inball_all hd had hs
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : c ≤ 1 := by unfold c s j d; linarith
  obtain ⟨t,ht⟩ := optimum_exists hc hc1
  have hR := height_range hc hc1 ht
  have hV : 0 ≤ heightSq c t := le_trans (by positivity) hR.1
  have hI : 0 ≤ ((U-L)/2)^2 := sq_nonneg _
  let m := s+(L+U)/4
  let w := s+(t-1)*s/2
  have hi' : ∀ z : ℂ, (z.re/M-2*m)^2+(z.im/M)^2 < ((U-L)/2)^2 →
      z ∈ shadow M a i := by
    intro z hz
    apply (shadow_iff hM ha i z).mpr
    apply hi.2
    unfold m s j at hz
    linarith
  have ho' : ∀ z ∈ shadow M a i, (z.re/M-2*w)^2+(z.im/M)^2 ≤ heightSq c t := by
    intro z hz
    have ht' : optimum ((gap M a/M)^2+(a/M*Real.sin i)^2) t := ht
    have h := circum_bound hd had ht' ((shadow_iff hM ha i z).mp hz)
    unfold w c d s j
    linarith
  refine ⟨L,U,t,he,ht,?_,?_,?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < Real.pi*M^2)).mpr
    rw [show ((U-L)/2)^2*(Real.pi*M^2) = M^2*((U-L)/2)^2*Real.pi by ring,
      ← area_ball hM hI ((M*(2*m) : ℝ) : ℂ)]
    exact ENNReal.toReal_mono (shadow_compact hM ha i).measure_lt_top.ne
      (measure_mono (ball_subset hM hI hi'))
  · apply (div_le_iff₀ (by positivity : 0 < Real.pi*M^2)).mpr
    change area (shadow M a i) ≤ heightSq c t * (Real.pi*M^2)
    rw [show heightSq c t * (Real.pi*M^2) = M^2*heightSq c t*Real.pi by ring,
      ← area_closedBall hM hV ((M*(2*w) : ℝ) : ℂ)]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (measure_mono (subset_closedBall hM hV ho'))
  · have h := hR.2.1
    unfold c d s j at h
    linarith

end
end Kerr

#print axioms Kerr.height_remainder
#print axioms Kerr.height_minimum
#print axioms Kerr.height_strict
#print axioms Kerr.height_identifies
#print axioms Kerr.height_range
#print axioms Kerr.optimal_area

import Kerr.OptimalArea
import Kerr.Widths

/-! Exact inversion in units of the known mass. Width comparisons refer
to the closed shadow, including any straight part of the extremal edge. -/
namespace Kerr
noncomputable section

theorem vertical_width {a d s t : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) :
    directionalWidth a d s 0 1 (2*Real.sqrt (heightSq (d^2+s^2) t)) := by
  let V := Real.sqrt (heightSq (d^2+s^2) t)
  have ht0 : 0 < t := by linarith [ht.1]
  have hv0 : 0 ≤ V := Real.sqrt_nonneg _
  have hv : V^2 = heightSq (d^2+s^2) t :=
    Real.sq_sqrt (by unfold heightSq; positivity)
  have hu (x y : ℝ) (h : NonEscape a d s x y) : y^2 ≤ V^2 := by
    linarith [circum_bound hd had ht h, sq_nonneg (x-(t-1)*s)]
  refine ⟨V,V,⟨⟨_,_,vertical_contact hd had ht hv,by ring⟩,?_⟩,
    ⟨⟨_,_,vertical_contact hd had ht ((neg_sq V).trans hv),by ring⟩,?_⟩, by unfold V; ring⟩
  · intro x y h
    nlinarith [hu x y h]
  · intro x y h
    nlinarith [hu x y h]

def widths (a d s W H : ℝ) : Prop :=
  directionalWidth a d s 1 0 W ∧ directionalWidth a d s 0 1 H

theorem widths_exist {a d s : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) : ∃ W H, widths a d s W H := by
  obtain ⟨W,hW,_⟩ := directionalWidth_exists hd had hs (by norm_num : (1:ℝ)^2+0^2=1)
  obtain ⟨H,hH,_⟩ := directionalWidth_exists hd had hs (by norm_num : (0:ℝ)^2+1^2=1)
  exact ⟨W,H,hW,hH⟩

theorem widths_determine_spin {a d s b e t W H : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (ht : t^2 ≤ b^2)
    (h : widths a d s W H) (k : widths b e t W H) :
    |a| = |b| ∧ |s| = |t| := by
  have hc : 0 ≤ d^2+s^2 := by positivity
  have hf : 0 ≤ e^2+t^2 := by positivity
  obtain ⟨u,hu⟩ := optimum_exists hc (by linarith)
  obtain ⟨v,hv⟩ := optimum_exists hf (by linarith)
  have h₁ := directionalWidth_unique h.2 (vertical_width hd had hu)
  have h₂ := directionalWidth_unique k.2 (vertical_width he hbe hv)
  have heq : Real.sqrt (heightSq (d^2+s^2) u) = Real.sqrt (heightSq (e^2+t^2) v) := by
    linarith
  have h₃ := congrArg (fun x : ℝ => x^2) heq
  have hu0 : 0 < u := by linarith [hu.1]
  have hv0 : 0 < v := by linarith [hv.1]

  rw [Real.sq_sqrt (by unfold heightSq; positivity),
    Real.sq_sqrt (by unfold heightSq; positivity)] at h₃
  have hcq := (height_identifies hc hf hu hv).mp h₃
  have hq : a^2-s^2 = b^2-t^2 := by linarith
  have hn : (1:ℝ)^2+0^2=1 := by norm_num
  have hst : |s| = |t| := by
    rcases lt_trichotomy |s| |t| with lt|eq|gt
    · have hr := directionalWidth_strict hd had hn he hbe hn hq
        (by simpa only [mul_one] using lt) h.1 k.1
      exact (lt_irrefl _ hr).elim
    · exact eq
    · have hr := directionalWidth_strict he hbe hn hd had hn hq.symm
        (by simpa only [mul_one] using gt) k.1 h.1
      exact (lt_irrefl _ hr).elim
  refine ⟨?_,hst⟩
  have hh : s^2 = t^2 := by rw [← sq_abs s, ← sq_abs t, hst]
  apply (sq_eq_sq₀ (abs_nonneg a) (abs_nonneg b)).mp
  rw [sq_abs, sq_abs]
  linarith

theorem inverse_known_scale {M a b i k W H : ℝ} (hM : 0 < M)
    (ha : |a| ≤ M) (hb : |b| ≤ M)
    (h : widths (a/M) (gap M a/M) (a/M*Real.sin i) W H)
    (h' : widths (b/M) (gap M b/M) (b/M*Real.sin k) W H) :
    |a| = |b| ∧ (a ≠ 0 → |Real.sin i| = |Real.sin k|) := by
  obtain ⟨hd,had,hs⟩ := parameters hM ha i
  obtain ⟨he,hbe,ht⟩ := parameters hM hb k
  obtain ⟨hab,hst⟩ := widths_determine_spin hd had hs he hbe ht h h'
  rw [abs_mul, abs_mul, ← hab] at hst
  constructor
  · rw [abs_div, abs_div] at hab
    exact (div_left_inj₀ (abs_pos.mpr hM.ne').ne').mp hab
  · intro hne
    exact mul_left_cancel₀ (abs_ne_zero.mpr (div_ne_zero hne hM.ne')) hst

end
end Kerr
#print axioms Kerr.vertical_width
#print axioms Kerr.widths_exist
#print axioms Kerr.widths_determine_spin
#print axioms Kerr.inverse_known_scale

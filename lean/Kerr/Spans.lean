import Kerr.Inball
import Kerr.Sharp

/-!
The translated coordinates are u = x - 2*a*z and y, with z = sin(theta).
A disk of radius 9/2 fits at every inclination for every signed spin.
The lower horizontal span is attained exactly in extreme equatorial views.
-/

namespace Kerr
noncomputable section

def spanMid (z : ℝ) := z-z^2/2

def spanCenter (a z : ℝ) := if a < 0 then -spanMid z else spanMid z

theorem extreme_axis_radial {r : ℝ} (hr : 1 ≤ r) (z u : ℝ) :
    radial 1 z u 0 r =
      (r-1)^2 + (2-|u+3*z|)*(r-1) + 2 + z*(u+2*z) := by
  unfold radial rho
  rw [show r^2-2*r+1^2 = (r-1)^2 by ring, Real.sqrt_sq (by linarith),
    show (u+3*z)^2+(0:ℝ)^2 = (u+3*z)^2 by ring, Real.sqrt_sq_eq_abs]
  ring

/-- The coefficient K dominates the troublesome linear term even
when that linear term changes sign. -/
theorem span_left_certificate {z r : ℝ} (_hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 1 ≤ r) :
    4 * radial 1 z (spanMid z - 9/2) 0 r =
      (2*(r-1) - (5-z)*(1-z)/2)^2 + 4*z*(r-1) +
      (1-z)^2*(7+2*z-z^2)/4 := by
  rw [extreme_axis_radial hr, abs_of_nonpos (show spanMid z - 9/2 + 3*z ≤ 0 by
    unfold spanMid; nlinarith)]
  unfold spanMid
  ring

/-- An optional nonnegative extension e gives a strict span for z < 1. -/
theorem span_right_certificate {z r e : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : 1 ≤ r) (he : 0 ≤ e) :
    4 * radial 1 z (spanMid z + 9/2 + e) 0 r =
      (2*(r-1) - (spanMid z + 5/2 + e + 3*z))^2 +
      (7-z)*(1-z)^2*(z+1)/4 - (4*z-z^2+5+e)*e := by
  rw [extreme_axis_radial hr, abs_of_nonneg (show 0 ≤ spanMid z + 9/2 + e + 3*z by
    unfold spanMid; nlinarith)]
  unfold spanMid
  ring

theorem extreme_span_left {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    NonEscape 1 0 z (spanMid z - 9/2) 0 := by
  intro r hr
  have ht : 0 ≤ r-1 := by linarith
  have hq : 0 ≤ 7+2*z-z^2 := by nlinarith
  have hc := span_left_certificate hz hz1 (show 1 ≤ r by linarith)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 4)
  rw [hc]
  positivity

theorem extreme_span_right {z e : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (he : 0 ≤ e) (he1 : e ≤ (1-z)^2/16) :
    NonEscape 1 0 z (spanMid z + 9/2 + e) 0 := by
  intro r hr
  have hu : 4*z-z^2+5+e ≤ 10 := by nlinarith
  have hv : 6 ≤ (7-z)*(z+1) := by nlinarith
  have hc := span_right_certificate hz hz1 (show 1 ≤ r by linarith) he
  linarith only [hc, mul_le_mul_of_nonneg_right hu he, he, he1,
    mul_le_mul_of_nonneg_right hv (sq_nonneg (1-z)),
    sq_nonneg (2*(r-1) - (spanMid z + 5/2 + e + 3*z))]

theorem extreme_to_positive {a d z u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hu : NonEscape 1 0 z u y) : NonEscape a d (a*z) u y := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg d]
  have hn := nonEscape_nested (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (1:ℝ)^2+0^2 = 1)
    (show z^2 ≤ 1^2 by nlinarith) ha ha1 hd (by simpa using had) hu
  simpa using hn

theorem positive_span_endpoints {a d z : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    NonEscape a d (a*z) (spanMid z - 9/2) 0 ∧
    NonEscape a d (a*z) (spanMid z + 9/2) 0 := by
  refine ⟨extreme_to_positive hd had ha hz hz1 (extreme_span_left hz hz1), ?_⟩
  apply extreme_to_positive hd had ha hz hz1
  simpa using extreme_span_right hz hz1 (le_refl (0:ℝ)) (by positivity)

theorem nonEscape_reverse_spin {a d z u y : ℝ}
    (hu : NonEscape a d (a*z) u y) : NonEscape (-a) d ((-a)*z) (-u) y := by
  have hn := nonEscape_reflect_horizontal hu
  intro r hr
  have h := hn r hr
  rw [neg_mul, radial, neg_sq a]
  exact h

theorem span_endpoints {a d z : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    NonEscape a d (a*z) (spanCenter a z - 9/2) 0 ∧
    NonEscape a d (a*z) (spanCenter a z + 9/2) 0 := by
  by_cases ha : a < 0
  · obtain ⟨hl, hu⟩ := positive_span_endpoints (a := -a) hd (by simpa using had)
      (by linarith) hz hz1
    have hleft := nonEscape_reverse_spin hu
    have hright := nonEscape_reverse_spin hl
    rw [neg_neg, show -(spanMid z+9/2) = -spanMid z-9/2 by ring] at hleft
    rw [neg_neg, show -(spanMid z-9/2) = -spanMid z+9/2 by ring] at hright
    rw [spanCenter, ite_eq_left ha]
    exact ⟨hleft, hright⟩
  · rw [spanCenter, ite_eq_right ha]
    exact positive_span_endpoints hd had (le_of_not_gt ha) hz hz1

/-- Explicit radius-9/2 disk at all spins and inclinations. -/
theorem universal_inball {a d z : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    inscribedDisk a d (a*z) (spanCenter a z) 0 (9/2) := by
  obtain ⟨hL, hU⟩ := span_endpoints hd had hz hz1
  have h := diameter_disk_inscribed hd had (by linarith) hL hU
  convert h using 1 <;> ring

theorem universal_inball_capture {a d z u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hu : (u-spanCenter a z)^2+y^2 < (9/2:ℝ)^2) : Capture a d (a*z) u y := by
  obtain ⟨hL, hU⟩ := span_endpoints hd had hz hz1
  exact diameter_disk_capture hd had (by linarith) hL hU (by linarith)

theorem horizontal_span_lower {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) : 9 ≤ U-L := by
  obtain ⟨hL, hU⟩ := span_endpoints hd had hz hz1
  linarith [(hends.2.2 _ hL).1, (hends.2.2 _ hU).2]

theorem horizontal_ends_reverse {a d z L U : ℝ}
    (hends : horizontalEnds a d (a*z) L U) :
    horizontalEnds (-a) d ((-a)*z) (-U) (-L) := by
  refine ⟨nonEscape_reverse_spin hends.2.1, nonEscape_reverse_spin hends.1, ?_⟩
  intro u hu
  have h := nonEscape_reverse_spin hu
  rw [neg_neg] at h
  obtain ⟨hl, hr⟩ := hends.2.2 _ h
  constructor <;> linarith

/-- Interpolate two extremal witnesses with the Schwarzschild diameter. -/
theorem positive_span_interpolation {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) :
    2*(1-a)*Real.sqrt 27 + a*(9+(1-z)^2/16) ≤ U-L := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg d]
  have hs : z^2 ≤ (1:ℝ)^2 := by nlinarith
  have hy := Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num)
  have hl := nonEscape_mix_zero (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num : (1:ℝ)^2+0^2=1) hs ha ha1 hd (by simpa using had)
    (extreme_span_left hz hz1)
    (show (-Real.sqrt 27)^2 + (0:ℝ)^2 ≤ 27 by linarith)
  have hr := nonEscape_mix_zero (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num : (1:ℝ)^2+0^2=1) hs ha ha1 hd (by simpa using had)
    (extreme_span_right hz hz1 (by positivity) le_rfl)
    (show (Real.sqrt 27)^2 + (0:ℝ)^2 ≤ 27 by linarith)
  rw [mul_one, show a*0+(1-a)*0 = 0 by ring] at hl hr
  linarith [(hends.2.2 _ hl).1, (hends.2.2 _ hr).2]

theorem span_interpolation {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) :
    2*(1-|a|)*Real.sqrt 27 + |a| * (9+(1-z)^2/16) ≤ U-L := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact positive_span_interpolation hd had ha hz hz1 hends
  · rw [abs_of_nonpos ha]
    have hn := positive_span_interpolation (a := -a) hd (by simpa using had)
      (neg_nonneg.mpr ha) hz hz1 (horizontal_ends_reverse hends)
    linarith only [hn]

theorem extreme_equatorial_axis_bounds {u : ℝ} (hu : NonEscape 1 0 1 u 0) :
    -4 ≤ u ∧ u ≤ 5 := by
  have hl := hu 1 (by norm_num)
  have hr := hu 4 (by norm_num)
  rw [extreme_axis_radial le_rfl] at hl
  rw [extreme_axis_radial (by norm_num : (1:ℝ) ≤ 4)] at hr
  exact ⟨by linarith, by linarith [le_abs_self (u+3*1)]⟩

theorem extreme_equatorial_ends : horizontalEnds 1 0 1 (-4) 5 := by
  obtain ⟨hl,hr⟩ := positive_span_endpoints (a:=1) (d:=0) (z:=1)
    (by norm_num) (by norm_num) zero_le_one zero_le_one le_rfl
  norm_num [spanMid] at hl hr
  exact ⟨hl, hr, fun _ hu => extreme_equatorial_axis_bounds hu⟩

/-- The width lower bound is attained precisely at absolute spin one
and equatorial inclination. -/
theorem horizontal_span_eq_iff {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) :
    U-L = 9 ↔ |a| = 1 ∧ z = 1 := by
  constructor
  · intro heq
    have hi := span_interpolation hd had hz hz1 hends
    have ha : |a| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg d]
    have hrt : 9 < 2*Real.sqrt 27 := by
      nlinarith [Real.sqrt_nonneg (27:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)]
    have hab : |a| = 1 := by
      by_contra h
      have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha h)) (sub_pos.mpr hrt)
      linarith only [hi, heq, hpos, mul_nonneg (abs_nonneg a) (sq_nonneg (1-z))]
    refine ⟨hab, ?_⟩
    rw [hab] at hi
    nlinarith
  · rintro ⟨ha, hze⟩
    subst z
    have hlo := horizontal_span_lower hd had hz hz1 hends
    have hsq : a^2 = 1 := by rw [← sq_abs, ha]; norm_num
    have hd0 : d = 0 := by nlinarith
    subst d
    have hh : ∀ {v w : ℝ}, horizontalEnds 1 0 1 v w → w-v ≤ 9 := by
      intro v w he
      linarith [(extreme_equatorial_axis_bounds he.1).1,
        (extreme_equatorial_axis_bounds he.2.1).2]
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h] at ha
      subst a
      rw [mul_one] at hends
      exact le_antisymm (hh hends) hlo
    · have hn := horizontal_ends_reverse hends
      rw [abs_of_nonpos h] at ha
      rw [ha, mul_one] at hn
      linarith [hh hn]

theorem horizontal_span_upper_strict {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) (ha : a ≠ 0)
    (hends : horizontalEnds a d (a*z) L U) : U-L < 2*Real.sqrt 27 := by
  have hs := projected_sq a hz hz1
  have hlt : ∀ u, NonEscape a d (a*z) u 0 → u^2 < 27 := by
    intro u hu
    have hle : u^2 ≤ 27 := by linarith [outer_disk hd had hu]
    by_contra! hge
    have hzero := (outer_contact_vertical hd had hs ha hu (by linarith)).2
    nlinarith
  have h0 := Real.sqrt_nonneg (27:ℝ)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num)
  have h1 : U < Real.sqrt 27 := by nlinarith [hlt _ hends.2.1]
  have h3 : -Real.sqrt 27 < L := by nlinarith [hlt _ hends.1]
  linarith

theorem horizontal_span_upper {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) : U-L ≤ 2*Real.sqrt 27 := by
  have hs := projected_sq a hz hz1
  have h0 := Real.sqrt_nonneg (27:ℝ)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num)
  have h1 : U ≤ Real.sqrt 27 := by nlinarith [outer_disk hd had hends.2.1]
  have h3 : -Real.sqrt 27 ≤ L := by nlinarith [outer_disk hd had hends.1]
  linarith

theorem horizontal_span_upper_eq_iff {a d z L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hends : horizontalEnds a d (a*z) L U) : U-L = 2*Real.sqrt 27 ↔ a = 0 := by
  constructor
  · intro heq
    by_contra hne
    exact (horizontal_span_upper_strict hd had hz hz1 hne hends).ne heq
  · intro ha
    have hl := span_interpolation hd had hz hz1 hends
    rw [ha, abs_zero] at hl
    exact le_antisymm (horizontal_span_upper hd had hz hz1 hends) (by linarith)

/-- Unconditional existence, the quantitative interpolation bound,
and the sharp endpoint characterizations. -/
theorem horizontal_span_all {a d z : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ L U : ℝ, horizontalEnds a d (a*z) L U ∧
      9 ≤ U-L ∧ U-L ≤ 2*Real.sqrt 27 ∧
      2*(1-|a|)*Real.sqrt 27 + |a| * (9+(1-z)^2/16) ≤ U-L ∧
      (U-L = 9 ↔ |a| = 1 ∧ z = 1) ∧
      (U-L = 2*Real.sqrt 27 ↔ a = 0) := by
  obtain ⟨L, U, _, hends⟩ := horizontal_ends_exist hd had (projected_sq a hz hz1)
  exact ⟨L, U, hends, horizontal_span_lower hd had hz hz1 hends,
    horizontal_span_upper hd had hz hz1 hends, span_interpolation hd had hz hz1 hends,
    horizontal_span_eq_iff hd had hz hz1 hends, horizontal_span_upper_eq_iff hd had hz hz1 hends⟩

end
end Kerr

#print axioms Kerr.spanMid
#print axioms Kerr.spanCenter
#print axioms Kerr.extreme_axis_radial
#print axioms Kerr.span_left_certificate
#print axioms Kerr.span_right_certificate
#print axioms Kerr.extreme_span_left
#print axioms Kerr.extreme_span_right
#print axioms Kerr.extreme_to_positive
#print axioms Kerr.positive_span_endpoints
#print axioms Kerr.nonEscape_reverse_spin
#print axioms Kerr.span_endpoints
#print axioms Kerr.universal_inball
#print axioms Kerr.universal_inball_capture
#print axioms Kerr.horizontal_span_lower
#print axioms Kerr.horizontal_ends_reverse
#print axioms Kerr.positive_span_interpolation
#print axioms Kerr.span_interpolation
#print axioms Kerr.extreme_equatorial_axis_bounds
#print axioms Kerr.extreme_equatorial_ends
#print axioms Kerr.horizontal_span_eq_iff
#print axioms Kerr.horizontal_span_upper_strict
#print axioms Kerr.horizontal_span_upper
#print axioms Kerr.horizontal_span_upper_eq_iff
#print axioms Kerr.horizontal_span_all

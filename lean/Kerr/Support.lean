import Kerr.Radial

/-!
Directional supports at finite stationary circles.
The parameter h satisfies h > -1. Every finite stationary circle gives
the unique supporting point in the prescribed unit direction. A limiting
face at h → infinity may lack a finite stationary circle.
-/

namespace Kerr
noncomputable section

def supportSquare (a s h : ℝ) :=
  (h+3)^3/(h+1) - (a^2-s^2)*(h+3)*(h+1)

def supportRadius (a s h : ℝ) := Real.sqrt (supportSquare a s h)

/-- The explicit first-order coefficient of the squared radius at h. -/
def supportRate (a s h : ℝ) :=
  2*(1-(a^2-s^2))*h + 8 - 4*(a^2-s^2) - 8/(h+1)^2

/-- In direction (nx,ny) a single circle bounds the support by this value. -/
def supportValue (a s nx h : ℝ) := s*nx*h + supportRadius a s h

def supportStationary (a s nx h : ℝ) : Prop :=
  2 * supportRadius a s h * (s*nx) + supportRate a s h = 0

theorem supportSquare_pos {a d h : ℝ} (had : a^2+d^2 = 1)
    (hh : -1 < h) (s : ℝ) : 0 < supportSquare a s h := by
  have h1 : 0 < h+1 := by linarith
  have h3 : 0 < h+3 := by linarith
  have hq : a^2-s^2 ≤ 1 := by nlinarith [sq_nonneg d, sq_nonneg s]
  have ht : 0 < (h+3)^2-(a^2-s^2)*(h+1)^2 := by
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (h+1))]
  have he : supportSquare a s h =
      (h+3)*((h+3)^2-(a^2-s^2)*(h+1)^2)/(h+1) := by
    unfold supportSquare
    field_simp
  rw [he]
  positivity

theorem supportRadius_pos {a d h : ℝ} (had : a^2+d^2 = 1)
    (hh : -1 < h) (s : ℝ) : 0 < supportRadius a s h :=
  Real.sqrt_pos.mpr (supportSquare_pos had hh s)

theorem supportRadius_sq {a d h : ℝ} (had : a^2+d^2 = 1)
    (hh : -1 < h) (s : ℝ) : (h+1)*(supportRadius a s h)^2 =
      (h+3)^3-(a^2-s^2)*(h+3)*(h+1)^2 := by
  rw [supportRadius, Real.sq_sqrt (supportSquare_pos had hh s).le]
  unfold supportSquare
  rw [mul_sub, mul_div_cancel₀ _ (by linarith : h+1 ≠ 0)]
  ring

theorem support_stationary_scaled {a s h nx : ℝ}
    (hh : -1 < h) (hst : supportStationary a s nx h) :
    (h+1)^2 * (2 * supportRadius a s h * (s*nx) +
      2*(1-(a^2-s^2))*h + 8 - 4*(a^2-s^2)) = 8 := by
  unfold supportStationary supportRate at hst
  have hne : (h+1)^2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [show 2*supportRadius a s h*(s*nx)+2*(1-(a^2-s^2))*h+8-4*(a^2-s^2) =
      8/(h+1)^2 by linarith only [hst], mul_div_cancel₀ _ hne]

/-- Exact contact certificate with denominators cleared. -/
theorem support_contact_identity {a d s h nx ny : ℝ}
    (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hst : supportStationary a s nx h) (k : ℝ) :
    (h+1)^2 * disk a s (s*h + supportRadius a s h * nx) (supportRadius a s h * ny) k =
      (k-h)^2 * ((h+1)^2*d^2*(k+1)+8) := by
  have hb := supportRadius_sq had hh s
  have ht := support_stationary_scaled hh hst
  unfold disk
  linear_combination -(h+1)^2*(k+1)*(supportRadius a s h)^2 * hn -
    (k+1)*(h+1) * hb + (k+1)*(k-h) * ht - (k+1)*(k-h)^2*(h+1)^2 * had

theorem support_contact_nonEscape {a d s h nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hst : supportStationary a s nx h) :
    NonEscape a d s (s*h + supportRadius a s h * nx) (supportRadius a s h * ny) := by
  apply (nonEscape_iff_disks hd had).mpr
  intro k hk
  have hk1 : 0 < k+1 := by linarith
  have hh1 : 0 < h+1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < (h+1)^2 by positivity)
  rw [support_contact_identity had hh hn hst]
  positivity

theorem support_contact_only {a d s h nx ny : ℝ} (had : a^2+d^2 = 1)
    (hh : -1 < h) (hn : nx^2+ny^2 = 1) (hst : supportStationary a s nx h)
    {k : ℝ} (hk : -1 < k) :
    disk a s (s*h + supportRadius a s h * nx) (supportRadius a s h * ny) k = 0 ↔ k = h := by
  have he := support_contact_identity had hh hn hst k
  have hk1 : 0 < k+1 := by linarith
  have hh1 : 0 < h+1 := by linarith
  constructor
  · intro hg
    by_contra hne
    have hp : 0 < (k-h)^2 * ((h+1)^2*d^2*(k+1)+8) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
    rw [hg, mul_zero] at he
    exact hp.ne he
  · intro heq
    rw [heq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    rw [heq]
    exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- The support gap pays both the disk slack and the squared distance
to the single maximizer of that disk. -/
theorem support_gap_identity {a d s h nx ny : ℝ} (had : a^2+d^2 = 1)
    (hh : -1 < h) (hn : nx^2+ny^2 = 1) (u y : ℝ) :
    disk a s u y h + (h+1) * ((u-(s*h + supportRadius a s h * nx))^2 +
      (y-supportRadius a s h * ny)^2) =
    2*(h+1)*supportRadius a s h*(supportValue a s nx h - (nx*u+ny*y)) := by
  have hb := supportRadius_sq had hh s
  unfold disk supportValue
  linear_combination (h+1)*(supportRadius a s h)^2 * hn - hb

/-- Bound in every unit direction, without stationarity. -/
theorem support_bound {a d s h nx ny u y : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hc : NonEscape a d s u y) : nx*u+ny*y ≤ supportValue a s nx h := by
  have hh1 : 0 < h+1 := by linarith
  have hb := supportRadius_pos had hh s
  have hg := disks_of_nonEscape hd had hc h hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(h+1)*supportRadius a s h by positivity)
  rw [← support_gap_identity had hh hn]
  positivity

theorem support_contact_value {a s h nx ny : ℝ} (hn : nx^2+ny^2 = 1) :
    nx*(s*h+supportRadius a s h*nx) + ny*(supportRadius a s h*ny) =
      supportValue a s nx h := by
  unfold supportValue
  linear_combination supportRadius a s h * hn

/-- Equality in a disk support bound forces both the point and contact. -/
theorem support_eq_contact {a d s h nx ny u y : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hc : NonEscape a d s u y) (heq : nx*u+ny*y = supportValue a s nx h) :
    disk a s u y h = 0 ∧
      u = s*h+supportRadius a s h*nx ∧ y = supportRadius a s h*ny := by
  have he := support_gap_identity (s:=s) had hh hn u y
  rw [heq, sub_self, mul_zero] at he
  have hg := disks_of_nonEscape hd had hc h hh
  have hh1 : 0 < h+1 := by linarith
  have hx := sq_nonneg (u-(s*h + supportRadius a s h * nx))
  have hy := sq_nonneg (y-supportRadius a s h * ny)
  have hz : (u-(s*h + supportRadius a s h * nx))^2 +
      (y-supportRadius a s h * ny)^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hh1
    linarith only [he, hg]
  have hx' : u = s*h+supportRadius a s h*nx := by nlinarith only [hz, hy]
  have hy' : y = supportRadius a s h*ny := by nlinarith only [hz, hx]
  refine ⟨?_, hx', hy'⟩
  rw [hx', hy'] at he ⊢
  simpa using he

/-- A finite stationary circle has strictly smaller directional support
than every other circle, including any other stationary candidate. -/
theorem support_strict_minimum {a d s h nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hst : supportStationary a s nx h) {k : ℝ} (hk : -1 < k) (hne : k ≠ h) :
    supportValue a s nx h < supportValue a s nx k := by
  have hc := support_contact_nonEscape hd had hh hn hst
  have hle := support_bound hd had hk hn hc
  have he := support_contact_value (a:=a) (s:=s) (h:=h) hn
  rw [he] at hle
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hg := (support_eq_contact hd had hk hn hc (he.trans heq)).1
  exact hne ((support_contact_only had hh hn hst hk).mp hg)

theorem support_stationary_unique {a d s h k nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hk : -1 < k)
    (hn : nx^2+ny^2 = 1)
    (hst : supportStationary a s nx h) (hst' : supportStationary a s nx k) : h = k := by
  by_contra hne
  exact (support_strict_minimum hd had hh hn hst hk (Ne.symm hne)).asymm
    (support_strict_minimum hd had hk hn hst' hh hne)

/-- Exact directional support with unique point and unique minimizing
finite circle. The hypotheses require only the displayed stationary equation. -/
theorem support_finite {a d s h nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hh : -1 < h) (hn : nx^2+ny^2 = 1)
    (hst : supportStationary a s nx h) :
    let X := s*h+supportRadius a s h*nx
    let Y := supportRadius a s h*ny
    NonEscape a d s X Y ∧
    nx*X+ny*Y = supportValue a s nx h ∧
    (∀ u y, NonEscape a d s u y → nx*u+ny*y ≤ supportValue a s nx h) ∧
    (∀ u y, NonEscape a d s u y → nx*u+ny*y = supportValue a s nx h → u = X ∧ y = Y) ∧
    (∀ k : ℝ, -1 < k → k ≠ h → supportValue a s nx h < supportValue a s nx k) :=
  ⟨support_contact_nonEscape hd had hh hn hst, support_contact_value hn,
    fun _ _ hc => support_bound hd had hh hn hc,
    fun _ _ hc heq => (support_eq_contact hd had hh hn hc heq).2,
    fun _ hk hne => support_strict_minimum hd had hh hn hst hk hne⟩

/-- Set h+1=x/(1-x). This expression extends the half-stationarity
equation multiplied by x²(1-x) continuously to the compact interval. -/
def supportCompact (D C v x : ℝ) :=
  D*x^3 + C*x^2*(1-x) - 4*(1-x)^3 +
    v * Real.sqrt (D*x^6 + 2*C*x^5*(1-x) + 12*x^4*(1-x)^2 + 8*x^3*(1-x)^3)

theorem supportCompact_continuous (D C v : ℝ) : Continuous (supportCompact D C v) := by
  have hg : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have hf : Continuous (fun x : ℝ =>
      D*x^6 + 2*C*x^5*(1-x) + 12*x^4*(1-x)^2 + 8*x^3*(1-x)^3) :=
    (((continuous_const.mul (continuous_id.pow 6)).add
      ((continuous_const.mul (continuous_id.pow 5)).mul hg)).add
      ((continuous_const.mul (continuous_id.pow 4)).mul (hg.pow 2))).add
      ((continuous_const.mul (continuous_id.pow 3)).mul (hg.pow 3))
  exact (((continuous_const.mul (continuous_id.pow 3)).add
    ((continuous_const.mul (continuous_id.pow 2)).mul hg)).sub
    (continuous_const.mul (hg.pow 3))).add (continuous_const.mul (Real.continuous_sqrt.comp hf))

theorem supportCompact_root {D C v : ℝ} (hD : 0 < D) (hv : -Real.sqrt D < v) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ supportCompact D C v x = 0 := by
  have h0 : supportCompact D C v 0 < 0 := by norm_num [supportCompact]
  have h1 : 0 < supportCompact D C v 1 := by
    have ht := Real.sqrt_pos.mpr hD
    have hp := mul_pos ht (show 0 < Real.sqrt D + v by linarith)
    simp only [supportCompact, one_pow, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero]
    nlinarith only [Real.sq_sqrt hD.le, hp]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (supportCompact_continuous D C v).continuousOn
    (show (0:ℝ) ∈ Set.Icc (supportCompact D C v 0) (supportCompact D C v 1)
      from ⟨h0.le, h1.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, he⟩
  · intro hz
    exact h0.ne (hz.symm ▸ he)
  · intro hz
    exact h1.ne' (hz ▸ he)

theorem supportSquare_expand {a s h : ℝ} (hh : -1 < h) :
    supportSquare a s h = (1-(a^2-s^2))*(h+1)^2 +
      2*(3-(a^2-s^2))*(h+1) + 12 + 8/(h+1) := by
  have hh1 : 0 < h+1 := by linarith
  unfold supportSquare
  field_simp
  ring

theorem supportCompact_stationary {a d s nx x : ℝ} (had : a^2+d^2 = 1)
    (hx : 0 < x) (hx1 : x < 1)
    (he : supportCompact (1-(a^2-s^2)) (3-(a^2-s^2)) (s*nx) x = 0) :
    -1 < x/(1-x)-1 ∧ supportStationary a s nx (x/(1-x)-1) := by
  have hx' : 0 < 1-x := by linarith
  let h := x/(1-x)-1
  have hh : -1 < h := by
    unfold h
    linarith only [show 0 < x/(1-x) by positivity]
  have hh1 : h+1 = x/(1-x) := sub_add_cancel _ _
  have hr := supportRadius_pos had hh s
  have hb : (x^2*(1-x)*supportRadius a s h)^2 =
      (1-(a^2-s^2))*x^6 + 2*(3-(a^2-s^2))*x^5*(1-x) +
      12*x^4*(1-x)^2 + 8*x^3*(1-x)^3 := by
    rw [mul_pow, supportRadius, Real.sq_sqrt (supportSquare_pos had hh s).le,
      supportSquare_expand hh, hh1]
    field_simp
  unfold supportCompact at he
  rw [← hb, Real.sqrt_sq (by positivity)] at he
  refine ⟨hh, ?_⟩
  change supportStationary a s nx h
  unfold supportStationary
  apply (mul_eq_zero.mp (show x^2*(1-x) *
      (2 * supportRadius a s h * (s*nx) + supportRate a s h) = 0 from ?_)).resolve_left
    (by positivity)
  have hd : supportRate a s h =
      2*((1-(a^2-s^2))*(h+1) + (3-(a^2-s^2)) - 4/(h+1)^2) := by
    unfold supportRate
    ring
  rw [hd, hh1]
  linear_combination (norm := (field_simp; ring)) 2 * he

/-- No stationarity hypothesis is needed on the open side of the
limiting slope. This includes every subextremal direction. -/
theorem support_stationary_exists {a d s nx : ℝ} (had : a^2+d^2 = 1)
    (hD : 0 < d^2+s^2) (hv : -Real.sqrt (d^2+s^2) < s*nx) :
    ∃ h : ℝ, -1 < h ∧ supportStationary a s nx h := by
  obtain ⟨x,hx,hx1,he⟩ := supportCompact_root (C:=3-(a^2-s^2)) hD hv
  rw [show d^2+s^2 = 1-(a^2-s^2) by linarith] at he
  exact ⟨_, supportCompact_stationary had hx hx1 he⟩

theorem support_stationary_subextremal {a d s nx ny : ℝ} (hd : 0 < d)
    (had : a^2+d^2 = 1) (hn : nx^2+ny^2 = 1) :
    ∃! h : ℝ, -1 < h ∧ supportStationary a s nx h := by
  have hD : 0 < d^2+s^2 := by positivity
  have hv : -Real.sqrt (d^2+s^2) < s*nx := by
    have hp : (s*nx)^2 < d^2+s^2 := by
      nlinarith only [congrArg (fun z => s^2*z) hn, sq_nonneg (s*ny),
        show 0 < d^2 by positivity]
    have hs := Real.sqrt_pos.mpr hD
    nlinarith only [hs, hp, Real.sq_sqrt hD.le]
  obtain ⟨h, hh, he⟩ := support_stationary_exists had hD hv
  exact ⟨h, ⟨hh, he⟩, fun _ hk => support_stationary_unique hd.le had hk.1 hh hn hk.2 he⟩

end
end Kerr

#print axioms Kerr.supportSquare
#print axioms Kerr.supportRadius
#print axioms Kerr.supportRate
#print axioms Kerr.supportValue
#print axioms Kerr.supportStationary
#print axioms Kerr.supportSquare_pos
#print axioms Kerr.supportRadius_pos
#print axioms Kerr.supportRadius_sq
#print axioms Kerr.support_stationary_scaled
#print axioms Kerr.support_contact_identity
#print axioms Kerr.support_contact_nonEscape
#print axioms Kerr.support_contact_only
#print axioms Kerr.support_gap_identity
#print axioms Kerr.support_bound
#print axioms Kerr.support_contact_value
#print axioms Kerr.support_eq_contact
#print axioms Kerr.support_strict_minimum
#print axioms Kerr.support_stationary_unique
#print axioms Kerr.support_finite
#print axioms Kerr.supportCompact
#print axioms Kerr.supportCompact_continuous
#print axioms Kerr.supportCompact_root
#print axioms Kerr.supportSquare_expand
#print axioms Kerr.supportCompact_stationary
#print axioms Kerr.support_stationary_exists
#print axioms Kerr.support_stationary_subextremal

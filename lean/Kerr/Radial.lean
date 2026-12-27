import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Dimensionless screen. a is the signed spin, s is its projection,
d the horizon offset and u the horizontal coordinate minus 2s. -/
namespace Kerr
noncomputable section

def rho (s u y : ℝ) := Real.sqrt ((u + 3*s)^2 + y^2)

def radial (a s u y r : ℝ) :=
  r^2 + a^2 + 2*s^2 + s*u - Real.sqrt (r^2 - 2*r + a^2) * rho s u y

def NonEscape (a d s u y : ℝ) : Prop :=
  ∀ r : ℝ, 1+d ≤ r → 0 ≤ radial a s u y r

def Capture (a d s u y : ℝ) : Prop :=
  ∀ r : ℝ, 1+d ≤ r → 0 < radial a s u y r

def disk (a s u y h : ℝ) :=
  (h+3)^3 - (a^2-s^2)*(h+3)*(h+1)^2 - (h+1)*((u-h*s)^2+y^2)

theorem rho_sq (s u y : ℝ) : rho s u y ^ 2 = (u+3*s)^2 + y^2 :=
  Real.sq_sqrt (by positivity)

theorem radial_identity {a s u y r b : ℝ} (h : ℝ)
    (hb : b = Real.sqrt (r^2 - 2*r + a^2)) (hb2 : b^2 = r^2 - 2*r + a^2) :
    disk a s u y h + (h+1)*((h+3)*b-rho s u y)^2 =
      (h+3)*(2*(h+1)*radial a s u y r + (2-(h+1)*(r-1))^2) := by
  unfold disk radial
  rw [← hb]
  linear_combination (h+1)*(h+3)^2 * hb2 + (h+1) * rho_sq s u y

theorem disks_of_nonEscape {a d s u y : ℝ} (_hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hc : NonEscape a d s u y) (h : ℝ) (hh : -1 < h) : 0 ≤ disk a s u y h := by
  have hh3 : 0 < h+3 := by linarith
  let b := rho s u y / (h+3)
  let w := Real.sqrt (b^2+d^2)
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hh3.le
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = b^2+d^2 := Real.sq_sqrt (by positivity)
  have hr : 1+d ≤ 1+w := by nlinarith [sq_nonneg b]
  have hb2 : b^2 = (1+w)^2 - 2*(1+w) + a^2 := by linarith
  have hb' : b = Real.sqrt ((1+w)^2 - 2*(1+w) + a^2) := by
    rw [← hb2, Real.sqrt_sq hb]
  have hz : (h+3)*b-rho s u y = 0 := by
    unfold b
    rw [mul_div_cancel₀ _ hh3.ne', sub_self]
  have key := radial_identity (s := s) (u := u) (y := y) h hb' hb2
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at key
  rw [key]
  exact mul_nonneg hh3.le (add_nonneg
    (mul_nonneg (by linarith) (hc _ hr)) (sq_nonneg _))

private theorem back_at_positive {a s u y r : ℝ} (hr : 1 < r)
    (hb : 0 ≤ r^2 - 2*r + a^2) :
    let h := 2/(r-1)-1;
    -1 < h ∧ disk a s u y h ≤
      (h+3)*(2*(h+1)*radial a s u y r) := by
  let h := 2/(r-1)-1
  have ht : 0 < r-1 := by linarith
  have hh : 0 < h+1 := by unfold h; rw [sub_add_cancel]; positivity
  refine ⟨by change -1 < h; linarith, ?_⟩
  have he : 2-(h+1)*(r-1) = 0 := by
    unfold h
    rw [sub_add_cancel, div_mul_cancel₀ _ ht.ne', sub_self]
  have key := radial_identity (s := s) (u := u) (y := y) h rfl (Real.sq_sqrt hb)
  rw [he, zero_pow (by decide : 2 ≠ 0), add_zero] at key
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg _))) key.le

theorem radial_pos_of_disks {a s u y r : ℝ} (hr : 1 < r)
    (hb : 0 ≤ r^2 - 2*r + a^2)
    (hG : ∀ h : ℝ, -1 < h → 0 < disk a s u y h) : 0 < radial a s u y r := by
  obtain ⟨hh, hle⟩ := back_at_positive (s:=s) (u:=u) (y:=y) hr hb
  have hp := lt_of_lt_of_le (hG _ hh) hle
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (by linarith)) (by linarith)

/-- Includes the limiting horizon at extremality. -/
theorem nonEscape_iff_disks {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1) :
    NonEscape a d s u y ↔ ∀ h : ℝ, -1 < h → 0 ≤ disk a s u y h := by
  refine ⟨disks_of_nonEscape hd had, ?_⟩
  intro hg r hr
  have hb : 0 ≤ r^2 - 2*r + a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]
  rcases (show 1 ≤ r by linarith).eq_or_lt with he|hlt
  · subst r
    by_contra! hneg
    let h := 4 / (-radial a s u y 1) - 1
    have hp : 0 < -radial a s u y 1 := by linarith
    have hh : 0 < h+1 := by unfold h; rw [sub_add_cancel]; positivity
    have heq : (h+1)*radial a s u y 1 = -4 := by
      unfold h
      rw [sub_add_cancel, div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    have key := radial_identity (s := s) (u := u) (y := y) h rfl (Real.sq_sqrt hb)
    have hnn := (add_nonneg (hg h (by linarith)) (mul_nonneg hh.le (sq_nonneg _))).trans key.le
    rw [mul_assoc 2, heq] at hnn
    linarith
  · obtain ⟨hh, hle⟩ := back_at_positive (s:=s) (u:=u) (y:=y) hlt hb
    have hp := (hg _ hh).trans hle
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hp (by linarith))
      (by linarith)

theorem outer_disk {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hc : NonEscape a d s u y) : u^2+y^2 ≤ 27-3*(a^2-s^2) := by
  have hg := disks_of_nonEscape hd had hc 0 (by norm_num)
  unfold disk at hg
  linarith

end
end Kerr

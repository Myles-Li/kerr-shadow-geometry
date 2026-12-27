import Kerr.Radial

/-! The prograde equatorial radius determines the best uniform inner disk.
All spin and projection parameters may have either sign. -/
namespace Kerr
noncomputable section

def prograde (a p : ℝ) : Prop :=
  1 ≤ p ∧ p ≤ 3 ∧ p*(3-p)^2 = 4*a^2

def innerSq (p : ℝ) := p*(9-p)^2 / 4

theorem prograde_exists {a : ℝ} (ha : a^2 ≤ 1) : ∃ p, prograde a p := by
  have hf : Continuous (fun t : ℝ => t*(3-t)^2) :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow 2)
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 3)
    hf.continuousOn (show 4*a^2 ∈ Set.Icc ((3:ℝ)*(3-3)^2) (1*(3-1)^2) from
      ⟨by nlinarith [sq_nonneg a], by linarith⟩)
  exact ⟨p, hp.1, hp.2, he⟩

theorem innerSq_lower {a d p : ℝ} (had : a^2+d^2 = 1)
    (hd : 0 ≤ d) (hp : prograde a p) : 16+11*d ≤ innerSq p := by
  obtain ⟨h1,h3,he⟩ := hp
  have h4 : 4*d^2 = (p-1)^2*(4-p) := by linarith
  have hd1 : d ≤ 1 := by nlinarith [sq_nonneg a]
  have hdp : 1+d ≤ p := by
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) (sq_nonneg (p-1))]
  have hid : p*(27 - innerSq p) = a^2*(12-p) := by
    unfold innerSq
    linear_combination ((12-p)/4) * he
  have hbound : a^2*(12-p) ≤ (1-d)*p*11 := by
    calc
      _ ≤ a^2*11 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hdp (sub_nonneg.mpr hd1)]
  apply le_of_mul_le_mul_left _ (show 0 < p by linarith)
  linarith

def margin (a z R h : ℝ) :=
  (h+3)^3 - (a^2-z^2)*(h+3)*(h+1)^2 - (h+1)*(R+h*z)^2

theorem margin_identity {a p R : ℝ} (hp : prograde a p) (hR : R^2 = innerSq p)
    (z h : ℝ) :
    (4*h+3)*margin a z R h =
      (h+1)*((4*h+3)*z-h*R)^2 +
      (h+3)*(h+3-p*(h+1))^2*((4-p)*h+3-p) := by
  unfold margin
  unfold innerSq at hR
  linear_combination ((4*h+3)*(h+3)*(h+1)^2/4) * hp.2.2 -
    (h+1)^2*(h+3) * hR

private theorem disk_lower_pos {a p R : ℝ} (hp : prograde a p)
    (hR : R^2 = innerSq p) {s u y h : ℝ} (hh : 0 ≤ h) (hu : |u| ≤ R) :
    (h+1)*(innerSq p-u^2-y^2) ≤ disk a s u y h := by
  have hfac : 0 ≤ (4-p)*h+3-p := by
    linarith [hp.2.1, mul_nonneg (show 0 ≤ 4-p by linarith [hp.2.1]) hh]
  have hm : 0 ≤ margin a |s| R h := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*h+3 by linarith)
    rw [margin_identity hp hR]
    positivity
  have hsu : 0 ≤ s*u + |s| * R := by
    have ht := mul_le_mul_of_nonneg_left hu (abs_nonneg s)
    rw [← abs_mul] at ht
    linarith [neg_le_abs (s*u)]
  have key : disk a s u y h =
      margin a |s| R h + (h+1)*(R^2-u^2-y^2) + 2*h*(h+1)*(s*u+|s| * R) := by
    unfold disk margin
    have he : |s|^2 = s^2 := sq_abs _
    linear_combination -(h+1)^2*(h+3) * he + (h+1)*h^2 * he
  rw [key, hR]
  linarith [mul_nonneg (show 0 ≤ 2*h*(h+1) by positivity) hsu]

theorem disk_lower {a p R : ℝ} (hp : prograde a p) (hR : R^2 = innerSq p)
    {s u y : ℝ} (hs : s^2 ≤ a^2) (hu : |u| ≤ R) {h : ℝ} (hh : -1 < h) :
    (h+1)*(innerSq p-u^2-y^2) ≤ disk a s u y h := by
  rcases le_or_gt 0 h with h0|h0
  · exact disk_lower_pos hp hR h0 hu
  have hflip : (1-h)*disk a s u y h = (1+h)*disk a s (-u) y (-h) +
      8*(-h)*((a^2-s^2)*(1-h^2)+2*h^2) := by unfold disk; ring
  have hprev := disk_lower_pos (s:=s) (y:=y) (u:=-u) hp hR (neg_nonneg.mpr h0.le)
    (by simpa using hu)
  have hq : 0 ≤ a^2-s^2 := sub_nonneg.mpr hs
  have ht : 0 ≤ 1-h^2 := by nlinarith
  have hv : 0 ≤ -h := by linarith
  have hgood : 0 ≤ 8*(-h)*((a^2-s^2)*(1-h^2)+2*h^2) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 1-h by linarith)
  rw [hflip]
  linarith [mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1+h by linarith)]

theorem inner_closed {a d p s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hp : prograde a p) (hdisk : u^2+y^2 ≤ innerSq p) :
    NonEscape a d s u y := by
  have hab : |u| ≤ Real.sqrt (innerSq p) := by
    rw [Real.le_sqrt (abs_nonneg _) (by nlinarith [sq_nonneg u, sq_nonneg y]), sq_abs]
    linarith [sq_nonneg y]
  apply (nonEscape_iff_disks hd had).mpr
  intro h hh
  exact le_trans (mul_nonneg (by linarith) (by linarith : 0 ≤ innerSq p-u^2-y^2))
    (disk_lower hp (Real.sq_sqrt (by nlinarith [sq_nonneg u, sq_nonneg y])) hs hab hh)

theorem inner_open {a d p s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hp : prograde a p) (hdisk : u^2+y^2 < innerSq p) :
    Capture a d s u y := by
  intro r hr
  have hb : 0 ≤ r^2 - 2*r + a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]
  rcases (show 1 ≤ r by linarith).eq_or_lt with he|hlt
  · subst r
    have ha : a^2 = 1 := by nlinarith
    have hp1 : p = 1 := by
      have h0 : (p-1)^2*(4-p) = 0 := by linarith [hp.2.2]
      have hx := (mul_eq_zero.mp h0).resolve_right (show 4-p ≠ 0 by linarith [hp.2.1])
      nlinarith
    rw [hp1, innerSq] at hdisk
    unfold radial
    rw [ha]
    norm_num
    nlinarith [sq_nonneg (4*s+u), sq_nonneg y]
  · apply radial_pos_of_disks hlt hb
    intro h hh
    have hnn : 0 ≤ innerSq p := by nlinarith [sq_nonneg u, sq_nonneg y]
    have hab : |u| ≤ Real.sqrt (innerSq p) := by
      rw [Real.le_sqrt (abs_nonneg _) hnn, sq_abs]
      linarith [sq_nonneg y]
    exact lt_of_lt_of_le (mul_pos (by linarith) (by linarith : 0 < innerSq p-u^2-y^2))
      (disk_lower hp (Real.sq_sqrt hnn) hs hab hh)

end
end Kerr

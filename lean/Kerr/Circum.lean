import Kerr.Disks

/-! The unconstrained smallest enclosing Euclidean disk. Its diameter
is vertical and is the maximum distance between any two points. -/
namespace Kerr
noncomputable section

def optimum (c t : ℝ) : Prop :=
  1 ≤ t ∧ t ≤ 2 ∧ c*t^3+(2+c)*t^2 = 4

def heightSq (c t : ℝ) := 3*c*t^2+(8+4*c)*t+12

theorem optimum_exists {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∃ t, optimum c t := by
  have hf : Continuous (fun t : ℝ => c*t^3+(2+c)*t^2) :=
    (continuous_const.mul (continuous_id.pow 3)).add
      (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    hf.continuousOn (show 4 ∈ Set.Icc (c*1^3+(2+c)*1^2) (c*2^3+(2+c)*2^2)
      from ⟨by linarith, by linarith⟩)
  exact ⟨t, ht.1, ht.2, he⟩

theorem optimum_unique {c t v : ℝ} (hc : 0 ≤ c)
    (ht : optimum c t) (hv : optimum c v) : t = v := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hv0 : 0 < v := by linarith [hv.1]
  have hp : 0 < c*(t^2+t*v+v^2)+(2+c)*(t+v) := by positivity
  have hz : (t-v)*(c*(t^2+t*v+v^2)+(2+c)*(t+v)) = 0 := by
    linarith [ht.2.2, hv.2.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

theorem circum_identity {a d s t : ℝ} (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) (u y : ℝ) :
    disk a s u y (t-1) =
      t*(heightSq (d^2+s^2) t - ((u-(t-1)*s)^2+y^2)) := by
  unfold disk heightSq
  linear_combination -(t+2)*t^2*had - 2*ht.2.2

theorem circum_bound {a d s u y t : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) (hm : NonEscape a d s u y) :
    (u-(t-1)*s)^2+y^2 ≤ heightSq (d^2+s^2) t := by
  have hh := disks_of_nonEscape hd had hm (t-1) (by linarith [ht.1])
  rw [circum_identity had ht] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith [ht.1]))

theorem vertical_identity {a d s t y : ℝ} (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) (hy : y^2 = heightSq (d^2+s^2) t)
    (h : ℝ) :
    disk a s ((t-1)*s) y h =
      (h+1-t)^2*(d^2*(h+1)+4+2*(d^2+s^2)*(1+t)) := by
  unfold disk
  unfold heightSq at hy
  linear_combination -(h+3)*(h+1)^2*had - 2*ht.2.2 - (h+1)*hy

theorem vertical_contact {a d s t y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (ht : optimum (d^2+s^2) t) (hy : y^2 = heightSq (d^2+s^2) t) :
    NonEscape a d s ((t-1)*s) y := by
  apply (nonEscape_iff_disks hd had).mpr
  intro h hh
  rw [vertical_identity had ht hy]
  have hh1 : 0 < h+1 := by linarith
  have ht1 : 0 < 1+t := by linarith [ht.1]
  positivity

/-- The squared radius of any enclosing disk pays the full squared displacement
from the vertical midpoint, so equality forces both coordinates of its center. -/
theorem minimal_circumdisk {a d s t U V B : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (ht : optimum (d^2+s^2) t)
    (hcover : ∀ u y, NonEscape a d s u y → (u-U)^2+(y-V)^2 ≤ B) :
    heightSq (d^2+s^2) t + (U-(t-1)*s)^2 + V^2 ≤ B := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hR : 0 ≤ heightSq (d^2+s^2) t := by unfold heightSq; positivity
  have hy := Real.sq_sqrt hR
  have h1 := hcover _ _ (vertical_contact hd had ht hy)
  have h2 := hcover _ _ (vertical_contact hd had ht ((neg_sq _).trans hy))
  linarith

theorem circum_all {a d s : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) :
    ∃ t, optimum (d^2+s^2) t ∧
      (∀ u y, NonEscape a d s u y → (u-(t-1)*s)^2+y^2 ≤ heightSq (d^2+s^2) t) ∧
      (∀ U V B, (∀ u y, NonEscape a d s u y → (u-U)^2+(y-V)^2 ≤ B) →
        heightSq (d^2+s^2) t + (U-(t-1)*s)^2 + V^2 ≤ B) := by
  obtain ⟨t, ht⟩ := optimum_exists (show 0 ≤ d^2+s^2 by positivity) (by linarith)
  exact ⟨t, ht, fun _ _ h => circum_bound hd had ht h,
    fun _ _ _ h => minimal_circumdisk hd had ht h⟩

end
end Kerr

#print axioms Kerr.optimum_unique
#print axioms Kerr.vertical_contact
#print axioms Kerr.circum_all

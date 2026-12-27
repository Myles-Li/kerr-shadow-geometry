import Kerr.Radial

/-!
Free-center inballs of the closed translated Kerr shadow.
The diameter disk of every admissible horizontal chord is included.
At a maximum-width chord the center and radius are both forced.
In the extremal case one support line may meet an entire vertical segment.
Only the support opposite that possible face is used to fix the center.
-/

namespace Kerr
noncomputable section

/-- The two proposed endpoints belong to the horizontal axis section
and every point of that section lies between them. -/
def horizontalEnds (a d s L U : ℝ) : Prop :=
  NonEscape a d s L 0 ∧ NonEscape a d s U 0 ∧
  ∀ u : ℝ, NonEscape a d s u 0 → L ≤ u ∧ u ≤ U

/-- A closed Euclidean disk of radius R with arbitrary translated center
(v,w) is contained in the nonescaping region. -/
def inscribedDisk (a d s v w R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ u y : ℝ, (u-v)^2+(y-w)^2 ≤ R^2 → NonEscape a d s u y

theorem diameter_disk_test {L U u y : ℝ} (hLU : L ≤ U)
    (hxy : (u-(L+U)/2)^2+y^2 ≤ ((U-L)/2)^2) (b : ℝ) :
    (u-b)^2+y^2 ≤ (L-b)^2 ∨ (u-b)^2+y^2 ≤ (U-b)^2 := by
  have hband : (u-L)*(u-U) ≤ 0 := by linarith [sq_nonneg y]
  have hL : L ≤ u := by
    by_contra! h
    exact (not_lt_of_ge hband) (mul_pos_of_neg_of_neg
      (sub_neg.mpr h) (sub_neg.mpr (h.trans_le hLU)))
  have hU : u ≤ U := by
    by_contra! h
    exact (not_lt_of_ge hband) (mul_pos
      (sub_pos.mpr (hLU.trans_lt h)) (sub_pos.mpr h))
  rcases le_total (L+U) (2*b) with h|h
  · left
    linarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h)]
  · right
    linarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr h)]

theorem diameter_disk_inscribed {a d s L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hLU : L ≤ U)
    (hL : NonEscape a d s L 0) (hU : NonEscape a d s U 0) :
    inscribedDisk a d s ((L+U)/2) 0 ((U-L)/2) := by
  refine ⟨by linarith, ?_⟩
  intro u y hxy
  rw [sub_zero] at hxy
  apply (nonEscape_iff_disks hd had).mpr
  intro h hh
  have h1 : 0 ≤ h+1 := by linarith
  rcases diameter_disk_test hLU hxy (h*s) with hle|hle
  · have ht := disks_of_nonEscape hd had hL h hh
    unfold disk at ht ⊢
    linarith only [ht, mul_le_mul_of_nonneg_left hle h1]
  · have ht := disks_of_nonEscape hd had hU h hh
    unfold disk at ht ⊢
    linarith only [ht, mul_le_mul_of_nonneg_left hle h1]

theorem nonEscape_axis_projection {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hu : NonEscape a d s u y) : NonEscape a d s u 0 := by
  apply (nonEscape_iff_disks hd had).mpr
  intro h hh
  have ht := disks_of_nonEscape hd had hu h hh
  unfold disk at ht ⊢
  linarith only [ht, mul_nonneg (show 0 ≤ h+1 by linarith) (sq_nonneg y)]

theorem nonEscape_reflect_horizontal {a d s u y : ℝ}
    (hu : NonEscape a d s u y) : NonEscape a d (-s) (-u) y := by
  intro r hr
  rw [show radial a (-s) (-u) y r = radial a s u y r by
    unfold radial rho
    rw [show -u+3*(-s) = -(u+3*s) by ring, neg_sq, neg_sq, neg_mul_neg]]
  exact hu r hr

/-- On the right, centers h*s are bounded below when s is nonnegative.
Consequently any nonzero vertical height allows a strict extension on the axis. -/
theorem nonEscape_extend_right {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : 0 ≤ s)
    (hu : NonEscape a d s u y) (hy : y ≠ 0) :
    ∃ x : ℝ, u < x ∧ NonEscape a d s x 0 := by
  let A := 1+2*|u+s|+y^2
  let e := y^2/A
  have ha : 0 < A := by unfold A; positivity
  have he : 0 < e := div_pos (sq_pos_of_ne_zero hy) ha
  have heA : e*A = y^2 := div_mul_cancel₀ _ ha.ne'
  have he1 : e ≤ 1 := by
    apply (div_le_iff₀ ha).mpr
    unfold A
    linarith [abs_nonneg (u+s)]
  refine ⟨u+e, by linarith, (nonEscape_iff_disks hd had).mpr ?_⟩
  intro h hh
  have h1 : 0 ≤ h+1 := by linarith
  have hbound : e+2*(u-h*s) ≤ A := by
    unfold A
    linarith [le_abs_self (u+s), mul_nonneg h1 hs, sq_nonneg y]
  have hsq : (u+e-h*s)^2 ≤ (u-h*s)^2+y^2 := by
    linarith only [mul_le_mul_of_nonneg_left hbound he.le, heA]
  have ht := disks_of_nonEscape hd had hu h hh
  unfold disk at ht ⊢
  linarith only [ht, mul_le_mul_of_nonneg_left hsq h1]

/-- A diameter as wide as the whole projection cannot be elevated.
The proof permits a vertical boundary face at one of the two ends. -/
theorem horizontal_ends_rigidity {a d s L U y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hends : horizontalEnds a d s L U)
    (hL : NonEscape a d s L y) (hU : NonEscape a d s U y) : y = 0 := by
  by_contra hy
  rcases le_total 0 s with hs|hs
  · obtain ⟨x, hx, hc⟩ := nonEscape_extend_right hd had hs hU hy
    exact (not_lt_of_ge (hends.2.2 x hc).2) hx
  · obtain ⟨x, hx, hc⟩ := nonEscape_extend_right hd had (neg_nonneg.mpr hs)
      (nonEscape_reflect_horizontal hL) hy
    have hback := nonEscape_reflect_horizontal hc
    rw [neg_neg] at hback
    linarith [(hends.2.2 (-x) hback).1]

theorem inscribed_disk_optimal {a d s L U v w R : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hends : horizontalEnds a d s L U)
    (hball : inscribedDisk a d s v w R) :
    R ≤ (U-L)/2 ∧ (R = (U-L)/2 → v = (L+U)/2 ∧ w = 0) := by
  have hleft := hball.2 (v-R) w (by ring_nf; exact le_rfl)
  have hright := hball.2 (v+R) w (by ring_nf; exact le_rfl)
  have hL := (hends.2.2 _ (nonEscape_axis_projection hd had hleft)).1
  have hU := (hends.2.2 _ (nonEscape_axis_projection hd had hright)).2
  refine ⟨by linarith, ?_⟩
  intro heq
  rw [show v-R = L by linarith] at hleft
  rw [show v+R = U by linarith] at hright
  exact ⟨by linarith, horizontal_ends_rigidity hd had hends hleft hright⟩

/-- The complete free-center assertion given the endpoints of the axis section. -/
theorem unique_maximal_inball {a d s L U : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hends : horizontalEnds a d s L U) :
    inscribedDisk a d s ((L+U)/2) 0 ((U-L)/2) ∧
    ∀ v w R : ℝ, inscribedDisk a d s v w R →
      R ≤ (U-L)/2 ∧ (R = (U-L)/2 → v = (L+U)/2 ∧ w = 0) :=
  ⟨diameter_disk_inscribed hd had (hends.2.2 L hends.1).2 hends.1 hends.2.1,
   fun _ _ _ hball => inscribed_disk_optimal hd had hends hball⟩

/-- Every point strictly inside an admissible diameter disk satisfies
the strict radial criterion. At extreme spin the horizon test is separate. -/
theorem diameter_disk_capture {a d s L U u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hLU : L ≤ U)
    (hL : NonEscape a d s L 0) (hU : NonEscape a d s U 0)
    (hxy : (u-(L+U)/2)^2+y^2 < ((U-L)/2)^2) : Capture a d s u y := by
  intro r hr
  have hb : 0 ≤ r^2 - 2*r + a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]
  rcases (show 1 ≤ r by linarith).eq_or_lt with he|hlt
  · subst r
    have ha : a^2 = 1 := by nlinarith
    have hband : (u-L)*(u-U) < 0 := by linarith [sq_nonneg y]
    have h1 : L < u := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hLU)))) hband
    have h2 : u < U := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg
        (sub_nonneg.mpr (hLU.trans h)) (sub_nonneg.mpr h))) hband
    have hl := hL 1 hr
    have hu := hU 1 hr
    rw [radial, ha] at hl hu ⊢
    norm_num at hl hu ⊢
    rcases lt_trichotomy s 0 with hs|hs|hs
    · linarith [mul_pos_of_neg_of_neg hs (sub_neg.mpr h2)]
    · subst s
      norm_num
    · linarith [mul_pos hs (sub_pos.mpr h1)]
  · apply radial_pos_of_disks hlt hb
    intro h hh
    let T := ((U-L)/2)^2 - (u-(L+U)/2)^2
    have ht : y^2 < T := by unfold T; linarith
    have hv := Real.sq_sqrt (show 0 ≤ T by linarith [sq_nonneg y])
    have hm := (diameter_disk_inscribed hd had hLU hL hU).2 u (Real.sqrt T)
      (by rw [sub_zero, hv]; unfold T; linarith)
    have hg := disks_of_nonEscape hd had hm h hh
    unfold disk at hg ⊢
    linarith only [hg, mul_lt_mul_of_pos_left (ht.trans_eq hv.symm)
      (show 0 < h+1 by linarith)]

/-- Two nonescaping axis points a unit distance from the principal ray.
These give a bounded nonempty search interval without any orbit formulas. -/
theorem principal_axis_witness {a d s t : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) (ht : t^2 = 1) :
    NonEscape a d s (t-3*s) 0 := by
  intro r hr
  have h1 : 1 ≤ r := by linarith
  have hs1 : s^2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hst : -1 ≤ s*t := by nlinarith [sq_nonneg (s+t)]
  have hk : rho s (t-3*s) 0 = 1 := by
    rw [rho, sub_add_cancel, ht]
    norm_num
  have hb : Real.sqrt (r^2 - 2*r + a^2) ≤ r-1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg d]
  rw [radial, hk]
  nlinarith

theorem horizontal_ends_exist {a d s : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) :
    ∃ L U : ℝ, L < U ∧ horizontalEnds a d s L U := by
  let S := {u : ℝ | NonEscape a d s u 0}
  have hc : IsClosed S := by
    have hrep : S = ⋂ h : ℝ, ⋂ (_ : -1 < h), {u : ℝ | 0 ≤ disk a s u 0 h} := by
      ext u
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, nonEscape_iff_disks hd had]
    rw [hrep]
    apply isClosed_iInter
    intro h
    apply isClosed_iInter
    intro _
    apply isClosed_le continuous_const
    unfold disk
    exact continuous_const.sub
      (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))
  have hm : -1-3*s ∈ S := principal_axis_witness hd had hs (by norm_num)
  have hp : 1-3*s ∈ S := principal_axis_witness hd had hs (by norm_num)
  have hne : S.Nonempty := ⟨_, hm⟩
  have hb : BddBelow S := by
    refine ⟨-6, ?_⟩
    intro u hu
    change NonEscape a d s u 0 at hu
    nlinarith [outer_disk hd had hu]
  have ha : BddAbove S := by
    refine ⟨6, ?_⟩
    intro u hu
    change NonEscape a d s u 0 at hu
    nlinarith [outer_disk hd had hu]
  refine ⟨sInf S, sSup S, ?_, hc.csInf_mem hne hb, hc.csSup_mem hne ha,
    fun _ h => ⟨csInf_le hb h, le_csSup ha h⟩⟩
  linarith [csInf_le hb hm, le_csSup ha hp]

/-- A positive-radius optimum exists and no other center attains its radius. -/
theorem inball_all {a d s : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) :
    ∃ L U : ℝ, L < U ∧ horizontalEnds a d s L U ∧
      inscribedDisk a d s ((L+U)/2) 0 ((U-L)/2) ∧
      ∀ v w R : ℝ, inscribedDisk a d s v w R →
        R ≤ (U-L)/2 ∧ (R = (U-L)/2 → v = (L+U)/2 ∧ w = 0) := by
  obtain ⟨L, U, hlt, hends⟩ := horizontal_ends_exist hd had hs
  exact ⟨L, U, hlt, hends, unique_maximal_inball hd had hends⟩

end
end Kerr

#print axioms Kerr.horizontalEnds
#print axioms Kerr.inscribedDisk
#print axioms Kerr.diameter_disk_test
#print axioms Kerr.diameter_disk_inscribed
#print axioms Kerr.nonEscape_axis_projection
#print axioms Kerr.nonEscape_reflect_horizontal
#print axioms Kerr.nonEscape_extend_right
#print axioms Kerr.horizontal_ends_rigidity
#print axioms Kerr.inscribed_disk_optimal
#print axioms Kerr.unique_maximal_inball
#print axioms Kerr.diameter_disk_capture
#print axioms Kerr.principal_axis_witness
#print axioms Kerr.horizontal_ends_exist
#print axioms Kerr.inball_all

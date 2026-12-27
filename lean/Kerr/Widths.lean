import Kerr.Inball
import Kerr.Support

/-!
Directional widths of the translated nonescaping region.
At equal a²-s² the width is strictly smaller at a larger |s nx|.
Only the positive direction needs a finite circle at the larger slope.
Thus the proof includes an extreme support segment.
-/

namespace Kerr
noncomputable section

/-- The attained maximum of the directional projection. -/
def directionalSupport (a d s nx ny R : ℝ) : Prop :=
  (∃ u y : ℝ, NonEscape a d s u y ∧ nx*u+ny*y = R) ∧
  ∀ u y : ℝ, NonEscape a d s u y → nx*u+ny*y ≤ R

/-- The total distance between the two supporting lines for a unit normal. -/
def directionalWidth (a d s nx ny W : ℝ) : Prop :=
  ∃ R L : ℝ, directionalSupport a d s nx ny R ∧
    directionalSupport a d s (-nx) (-ny) L ∧ W = R+L

theorem directionalSupport_unique {a d s nx ny R V : ℝ}
    (hr : directionalSupport a d s nx ny R) (hv : directionalSupport a d s nx ny V) :
    R = V := by
  obtain ⟨u,y,h,hR⟩ := hr.1
  obtain ⟨v,z,k,hV⟩ := hv.1
  exact le_antisymm (hR ▸ hv.2 u y h) (hV ▸ hr.2 v z k)

theorem directionalWidth_unique {a d s nx ny W V : ℝ}
    (hw : directionalWidth a d s nx ny W) (hv : directionalWidth a d s nx ny V) :
    W = V := by
  obtain ⟨_,_,hR,hL,rfl⟩ := hw
  obtain ⟨_,_,hR',hL',rfl⟩ := hv
  rw [directionalSupport_unique hR hR', directionalSupport_unique hL hL']

theorem directionalWidth_flip {a d s nx ny W : ℝ}
    (hw : directionalWidth a d s nx ny W) :
    directionalWidth a d s (-nx) (-ny) W := by
  obtain ⟨R,L,hR,hL,rfl⟩ := hw
  exact ⟨L,R,hL,by simpa using hR, add_comm _ _⟩

theorem directionalWidth_orient {a d s nx ny W : ℝ}
    (hn : nx^2+ny^2=1) (hw : directionalWidth a d s nx ny W) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ directionalWidth a d s x y W ∧ s*x = |s*nx| := by
  rcases le_total 0 (s*nx) with h | h
  · exact ⟨nx,ny,hn,hw,(abs_of_nonneg h).symm⟩
  · exact ⟨-nx,-ny,by simpa using hn,directionalWidth_flip hw,
      by rw [mul_neg, abs_of_nonpos h]⟩

theorem directionalSupport_finite {a d s nx ny h : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (hh : -1 < h) (hst : supportStationary a s nx h) :
    directionalSupport a d s nx ny (supportValue a s nx h) :=
  ⟨⟨_, _, support_contact_nonEscape hd had hh hn hst, support_contact_value hn⟩,
    fun _ _ hc => support_bound hd had hh hn hc⟩

theorem directionalSupport_bound {a d s nx ny R h : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (hr : directionalSupport a d s nx ny R) (hh : -1 < h) :
    R ≤ supportValue a s nx h := by
  obtain ⟨u,y,hc,he⟩ := hr.1
  exact he ▸ support_bound hd had hh hn hc

theorem directionalWidth_horizontal {a d s L U : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (he : horizontalEnds a d s L U) :
    directionalWidth a d s 1 0 (U-L) := by
  refine ⟨U,-L,⟨⟨U,0,he.2.1,by ring⟩,?_⟩,⟨⟨L,0,he.1,by ring⟩,?_⟩,by ring⟩
  · intro u y hc
    simpa using (he.2.2 _ (nonEscape_axis_projection hd had hc)).2
  · intro u y hc
    simpa using (he.2.2 _ (nonEscape_axis_projection hd had hc)).1

/-- All nonhorizontal directions have finite contacts.
At the extreme pole every normal uses h = √2 - 1. -/
theorem support_stationary_nonhorizontal {a d s nx ny : ℝ}
    (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1) (hy : ny ≠ 0) :
    ∃ h : ℝ, -1 < h ∧ supportStationary a s nx h := by
  rcases (show 0 ≤ d^2+s^2 by positivity).eq_or_lt with hz | hD
  · have hs0 : s=0 := by nlinarith only [hz,sq_nonneg d]
    have ha : a^2=1 := by linarith only [had,hz,congrArg (fun x : ℝ => x^2) hs0]
    have hh : -1 < Real.sqrt 2 - 1 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]
    refine ⟨_, hh, ?_⟩
    unfold supportStationary supportRate
    rw [sub_add_cancel, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hs0, ha]
    ring
  · have hp : (s*nx)^2 < d^2+s^2 := by
      by_cases h : s = 0
      · simpa [h] using hD
      nlinarith only [congrArg (fun z => s^2*z) hn, sq_nonneg d,
        sq_pos_of_ne_zero (mul_ne_zero h hy)]
    have hv : -Real.sqrt (d^2+s^2) < s*nx := by
      nlinarith only [Real.sqrt_pos.mpr hD,hp,Real.sq_sqrt hD.le]
    exact support_stationary_exists had hD hv

/-- Existence at an arbitrary unit normal, including an extreme horizontal face. -/
theorem directionalSupport_exists {a d s nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) (hn : nx^2+ny^2=1) :
    ∃ R : ℝ, directionalSupport a d s nx ny R := by
  by_cases hy : ny = 0
  · obtain ⟨L,U,_,he⟩ := horizontal_ends_exist hd had hs
    obtain ⟨R,B,hR,hB,_⟩ := directionalWidth_horizontal hd had he
    have hx : nx = 1 ∨ nx = -1 := by
      rw [hy] at hn
      rcases mul_eq_zero.mp (show (nx-1)*(nx+1)=0 by linarith only [hn]) with h | h
      · left; linarith
      · right; linarith
    rcases hx with h | h
    · exact ⟨R, by rw [h, hy]; exact hR⟩
    · exact ⟨B, by rw [h, hy]; simpa using hB⟩
  obtain ⟨h,hh,hst⟩ := support_stationary_nonhorizontal (s:=s) had hn hy
  exact ⟨_, directionalSupport_finite hd had hn hh hst⟩

theorem directionalWidth_exists {a d s nx ny : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) (hn : nx^2+ny^2=1) :
    ∃! W : ℝ, directionalWidth a d s nx ny W := by
  obtain ⟨R,hR⟩ := directionalSupport_exists hd had hs hn
  obtain ⟨L,hL⟩ := directionalSupport_exists (nx:=-nx) (ny:=-ny) hd had hs (by simpa using hn)
  exact ⟨R+L, ⟨R,L,hR,hL,rfl⟩, fun _ h => directionalWidth_unique h ⟨R,L,hR,hL,rfl⟩⟩

theorem supportRadius_eq_of_projection {a s b t : ℝ} (hq : a^2-s^2 = b^2-t^2) (h : ℝ) :
    supportRadius a s h = supportRadius b t h := by
  unfold supportRadius supportSquare
  rw [hq]

/-- For two horizontal normals with the same projected slope, reflection
or identity transports the maximizing point even on the limiting face. -/
theorem directionalSupport_horizontal_le {a d s nx ny R b e t mx my P : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1) (hy : ny=0)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1) (hz : my=0)
    (hq : a^2-s^2 = b^2-t^2) (hv : s*nx = t*mx)
    (hr : directionalSupport a d s nx ny R) (hp : directionalSupport b e t mx my P) :
    R ≤ P := by
  obtain ⟨u,y,hc,hR⟩ := hr.1
  have hnx : nx^2 = 1 := by simpa [hy] using hn
  have hmx : mx^2 = 1 := by simpa [hz] using hm
  have hmul : mx*(mx*(nx*u)) = nx*u := by linear_combination nx*u * hmx
  have hc' : NonEscape b e t (mx*(nx*u)) y := by
    apply (nonEscape_iff_disks he hbe).mpr
    intro h hh
    have hxy : (mx*(nx*u)-h*t)^2 = (u-h*s)^2 := by
      calc
        _ = (mx*(mx*(nx*u)-h*t))^2 := by rw [mul_pow, hmx, one_mul]
        _ = (nx*(u-h*s))^2 := by
          rw [mul_sub, hmul, show mx*(h*t) = nx*(h*s) by linear_combination -h * hv]
          ring
        _ = _ := by rw [mul_pow, hnx, one_mul]
    unfold disk
    rw [hxy, ← hq]
    exact disks_of_nonEscape hd had hc h hh
  have hP := hp.2 _ _ hc'
  rw [hmul,hz] at hP
  rw [hy] at hR
  linarith only [hP,hR]

/-- Equal q and signed slope suffice for equality of supports. -/
theorem directionalSupport_eq_slope {a d s nx ny R b e t mx my P : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1)
    (hq : a^2-s^2 = b^2-t^2) (hv : s*nx = t*mx)
    (hr : directionalSupport a d s nx ny R) (hp : directionalSupport b e t mx my P) :
    R = P := by
  have hs : ∀ h : ℝ, supportStationary a s nx h ↔ supportStationary b t mx h := by
    intro h
    unfold supportStationary supportRate
    rw [supportRadius_eq_of_projection hq h,hq,hv]
  by_cases hfin : ∃ h : ℝ, -1 < h ∧ supportStationary a s nx h
  · obtain ⟨h,hh,hst⟩ := hfin
    rw [directionalSupport_unique hr (directionalSupport_finite hd had hn hh hst),
      directionalSupport_unique hp (directionalSupport_finite he hbe hm hh ((hs h).mp hst))]
    unfold supportValue
    rw [hv,supportRadius_eq_of_projection hq h]
  have hy : ny = 0 := by
    by_contra h
    exact hfin (support_stationary_nonhorizontal had hn h)
  have hz : my = 0 := by
    by_contra h
    obtain ⟨k,hk,hst⟩ := support_stationary_nonhorizontal (s:=t) hbe hm h
    exact hfin ⟨k,hk,(hs k).mpr hst⟩
  exact le_antisymm (directionalSupport_horizontal_le hd had hn hy he hbe hm hz hq hv hr hp)
    (directionalSupport_horizontal_le he hbe hm hz hd had hn hy hq.symm hv.symm hp hr)

theorem directionalWidth_eq_slope {a d s nx ny W b e t mx my V : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1)
    (hq : a^2-s^2 = b^2-t^2) (hv : |s*nx| = |t*mx|)
    (hw : directionalWidth a d s nx ny W) (hw' : directionalWidth b e t mx my V) :
    W = V := by
  obtain ⟨x,y,hn',⟨_,_,hR,hL,rfl⟩,hx⟩ := directionalWidth_orient hn hw
  obtain ⟨u,v,hm',⟨_,_,hP,hQ,rfl⟩,hu⟩ := directionalWidth_orient hm hw'
  have hpos : s*x=t*u := hx.trans (hv.trans hu.symm)
  rw [directionalSupport_eq_slope hd had hn' he hbe hm' hq hpos hR hP,
    directionalSupport_eq_slope hd had (show (-x)^2+(-y)^2=1 by simpa using hn')
      he hbe (show (-u)^2+(-v)^2=1 by simpa using hm') hq
      (by rw [mul_neg,mul_neg,hpos]) hL hQ]

/-- The positive and negative support circles have ordered parameters. -/
theorem support_stationary_order {a d s nx ny h k : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1) (hv : 0 ≤ s*nx)
    (hh : -1 < h) (hk : -1 < k) (hR : supportStationary a s nx h)
    (hL : supportStationary a s (-nx) k) : h ≤ k := by
  by_contra! hlt
  have hR' := support_strict_minimum hd had hh hn hR hk hlt.ne
  have hL' := support_strict_minimum hd had hk
    (show (-nx)^2+(-ny)^2=1 by simpa using hn) hL hh hlt.ne'
  unfold supportValue at hR' hL'
  linarith only [hR',hL',mul_nonneg hv (sub_nonneg.mpr hlt.le)]

/-- At the same q distinct slopes cannot share a stationary circle,
even when one of the slopes is zero. -/
theorem support_stationary_disjoint {a d s nx h b t mx k : ℝ}
    (had : a^2+d^2 = 1) (hq : a^2-s^2 = b^2-t^2)
    (hh : -1 < h) (hv : s*nx < t*mx) (hR : supportStationary a s nx h)
    (hR' : supportStationary b t mx k) : h ≠ k := by
  intro e
  subst k
  have hp := supportRadius_pos had hh s
  unfold supportStationary supportRate at hR hR'
  rw [← supportRadius_eq_of_projection hq h, ← hq] at hR'
  linarith only [hR,hR',mul_lt_mul_of_pos_left hv hp]

theorem support_slope_le {d s nx ny : ℝ} (hn : nx^2+ny^2=1) :
    s*nx ≤ Real.sqrt (d^2+s^2) := by
  have hm : (s*nx)^2 ≤ d^2+s^2 := by
    nlinarith only [congrArg (fun z => s^2*z) hn, sq_nonneg d, sq_nonneg (s*ny)]
  exact (le_abs_self (s*nx)).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hm)

/-- Compare two widths after orienting both normals to have
nonnegative slopes. Only one finite circle is used at the larger slope. -/
theorem directionalWidth_strict_oriented {a d s nx ny W b e t mx my V : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1)
    (hq : a^2-s^2 = b^2-t^2) (hv : 0 ≤ s*nx) (hlt : s*nx < t*mx)
    (hw : directionalWidth a d s nx ny W) (hw' : directionalWidth b e t mx my V) :
    V < W := by
  have hD : d^2+s^2 = e^2+t^2 := by linarith only [had,hbe,hq]
  have hT : s*nx < Real.sqrt (d^2+s^2) := by
    rw [hD]
    exact hlt.trans_le (support_slope_le hm)
  have hD0 := Real.sqrt_pos.mp (hv.trans_lt hT)
  have hE0 : 0 < e^2+t^2 := hD ▸ hD0
  have htr := Real.sqrt_pos.mpr hE0
  obtain ⟨h,hh,hR⟩ := support_stationary_exists (nx:=nx) had hD0 (by linarith only [hT,hv])
  obtain ⟨k,hk,hL⟩ := support_stationary_exists (nx:=-nx) had hD0 (by linarith only [hT])
  obtain ⟨j,hj,hP⟩ := support_stationary_exists (nx:=mx) hbe hE0
    (by linarith only [htr,hv,hlt])
  have hn' : (-nx)^2+(-ny)^2=1 := by simpa using hn
  have hm' : (-mx)^2+(-my)^2=1 := by simpa using hm
  have hle := support_stationary_order hd had hn hv hh hk hR hL
  have hne := support_stationary_disjoint had hq hh hlt hR hP
  obtain ⟨R,L,hR₀,hL₀,rfl⟩ := hw
  obtain ⟨P,Q,hP₀,hQ₀,rfl⟩ := hw'
  rw [directionalSupport_unique hR₀ (directionalSupport_finite hd had hn hh hR),
    directionalSupport_unique hL₀ (directionalSupport_finite hd had hn' hk hL),
    directionalSupport_unique hP₀ (directionalSupport_finite he hbe hm hj hP)]
  have hp := support_strict_minimum he hbe hj hm hP hh hne
  have hq' := directionalSupport_bound he hbe hm' hQ₀ hk
  unfold supportValue at hp hq' ⊢
  rw [supportRadius_eq_of_projection hq h, supportRadius_eq_of_projection hq k]
  linarith only [hp,hq',mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hle)]

/-- At fixed q=a²-s² a larger |s nx| always implies a smaller width.
Here nx and mx are signed components of unit normals on two screens.
Both spins and projections may be signed. -/
theorem directionalWidth_strict {a d s nx ny W b e t mx my V : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1)
    (hq : a^2-s^2 = b^2-t^2) (hlt : |s*nx| < |t*mx|)
    (hw : directionalWidth a d s nx ny W) (hw' : directionalWidth b e t mx my V) :
    V < W := by
  obtain ⟨x,y,hn',hw₀,hx⟩ := directionalWidth_orient hn hw
  obtain ⟨u,v,hm',hw₁,hu⟩ := directionalWidth_orient hm hw'
  exact directionalWidth_strict_oriented hd had hn' he hbe hm' hq
    (by rw [hx]; exact abs_nonneg _) (by rw [hx, hu]; exact hlt) hw₀ hw₁

/-- Horizontal inversion at fixed q, including extreme views. -/
theorem horizontalWidth_strict {a d s L U b e t P Q : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1)
    (hq : a^2-s^2 = b^2-t^2) (hlt : |s| < |t|)
    (hw : horizontalEnds a d s L U) (hw' : horizontalEnds b e t P Q) :
    Q-P < U-L :=
  directionalWidth_strict hd had (by norm_num : (1:ℝ)^2+0^2=1)
    he hbe (by norm_num : (1:ℝ)^2+0^2=1) hq (by simpa using hlt)
    (directionalWidth_horizontal hd had hw) (directionalWidth_horizontal he hbe hw')

theorem directionalWidth_eq_iff {a d s nx ny W b e t mx my V : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1) (hm : mx^2+my^2=1)
    (hq : a^2-s^2 = b^2-t^2)
    (hw : directionalWidth a d s nx ny W) (hw' : directionalWidth b e t mx my V) :
    W = V ↔ |s*nx| = |t*mx| := by
  refine ⟨fun h => ?_,fun h => directionalWidth_eq_slope hd had hn he hbe hm hq h hw hw'⟩
  rcases lt_trichotomy |s*nx| |t*mx| with hlt|h₀|hgt
  · exact False.elim ((directionalWidth_strict hd had hn he hbe hm hq hlt hw hw').ne' h)
  · exact h₀
  · exact False.elim ((directionalWidth_strict he hbe hm hd had hn hq.symm hgt hw' hw).ne h)

theorem horizontalWidth_eq_iff {a d s L U b e t P Q : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (he : 0 ≤ e) (hbe : b^2+e^2 = 1)
    (hq : a^2-s^2 = b^2-t^2)
    (hw : horizontalEnds a d s L U) (hw' : horizontalEnds b e t P Q) :
    U-L = Q-P ↔ |s| = |t| := by
  simpa using directionalWidth_eq_iff hd had (by norm_num : (1:ℝ)^2+0^2=1)
    he hbe (by norm_num : (1:ℝ)^2+0^2=1) hq
    (directionalWidth_horizontal hd had hw) (directionalWidth_horizontal he hbe hw')

/-- For a nonzero projection, only horizontal normals minimize the
width and only vertical normals maximize it, up to orientation. -/
theorem directionalWidth_extrema {a d s nx ny W L U H : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hn : nx^2+ny^2=1)
    (hw : directionalWidth a d s nx ny W) (he : horizontalEnds a d s L U)
    (hh : directionalWidth a d s 0 1 H) :
    U-L ≤ W ∧ W ≤ H ∧ (U-L = W ↔ s=0 ∨ ny=0) ∧ (W = H ↔ s=0 ∨ nx=0) := by
  have hu := directionalWidth_horizontal hd had he
  have hx : (1:ℝ)^2+0^2=1 := by norm_num
  have hy : (0:ℝ)^2+1^2=1 := by norm_num
  have hw0 : |s*0| ≤ |s*nx| := by simpa using abs_nonneg (s*nx)
  have hm : (s*nx)^2+(s*ny)^2=s^2 := by linear_combination s^2 * hn
  have hw1 : |s*nx| ≤ |s*1| := by
    rw [mul_one, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [hm,sq_nonneg (s*ny)])
  refine ⟨?_,?_,?_,?_⟩
  · rcases hw1.eq_or_lt with h|h
    · exact (directionalWidth_eq_slope hd had hn hd had hx rfl h hw hu).ge
    · exact (directionalWidth_strict hd had hn hd had hx rfl h hw hu).le
  · rcases hw0.eq_or_lt with h|h
    · exact (directionalWidth_eq_slope hd had hy hd had hn rfl h hh hw).ge
    · exact (directionalWidth_strict hd had hy hd had hn rfl h hh hw).le
  · rw [directionalWidth_eq_iff hd had hx hd had hn rfl hu hw, mul_one,
      ← mul_eq_zero (a:=s) (b:=ny)]
    constructor
    · intro h
      have hsq := congrArg (fun z : ℝ => z^2) h
      simp only [sq_abs] at hsq
      nlinarith only [hm,hsq]
    · intro h
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      rw [h] at hm
      linarith only [hm]
  · rw [directionalWidth_eq_iff hd had hn hd had hy rfl hw hh]
    simp

end
end Kerr

#print axioms Kerr.directionalSupport
#print axioms Kerr.directionalWidth
#print axioms Kerr.directionalSupport_unique
#print axioms Kerr.directionalWidth_unique
#print axioms Kerr.directionalWidth_flip
#print axioms Kerr.directionalWidth_orient
#print axioms Kerr.directionalSupport_finite
#print axioms Kerr.directionalSupport_bound
#print axioms Kerr.directionalWidth_horizontal
#print axioms Kerr.support_stationary_nonhorizontal
#print axioms Kerr.directionalSupport_exists
#print axioms Kerr.directionalWidth_exists
#print axioms Kerr.supportRadius_eq_of_projection
#print axioms Kerr.directionalSupport_horizontal_le
#print axioms Kerr.directionalSupport_eq_slope
#print axioms Kerr.directionalWidth_eq_slope
#print axioms Kerr.support_stationary_order
#print axioms Kerr.support_stationary_disjoint
#print axioms Kerr.support_slope_le
#print axioms Kerr.directionalWidth_strict_oriented
#print axioms Kerr.directionalWidth_strict
#print axioms Kerr.horizontalWidth_strict
#print axioms Kerr.directionalWidth_eq_iff
#print axioms Kerr.horizontalWidth_eq_iff
#print axioms Kerr.directionalWidth_extrema

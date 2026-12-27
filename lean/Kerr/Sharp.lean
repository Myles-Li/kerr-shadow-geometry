import Kerr.Disks

/-!
Uniform optimal radii and spin nesting on the translated Kerr screen.
The coordinate u is x - 2s, with signed spin a and projection s = a*z.
The witness at the inner radius uses the horizon itself at extremality.
-/

namespace Kerr
noncomputable section

theorem prograde_horizon {a d p : ℝ} (had : a^2 + d^2 = 1)
    (hp : prograde a p) : 1+d ≤ p := by
  have he : 4*d^2 = (p-1)^2*(4-p) := by linarith [hp.2.2]
  nlinarith [hp.1, mul_nonneg (show 0 ≤ p by linarith [hp.1]) (sq_nonneg (p-1))]

/-- Choose the sign of the square root consistently on both spin branches. -/
theorem prograde_signed_root {a p : ℝ} (hp : prograde a p) :
    ∃ z : ℝ, z^2 = p ∧ 2*a = z*(3-p) := by
  have hz := Real.sq_sqrt (show 0 ≤ p by linarith [hp.1])
  have he : (Real.sqrt p * (3-p))^2 = (2*a)^2 := by
    rw [mul_pow, hz, hp.2.2]
    ring
  have hs : (2*a - Real.sqrt p * (3-p)) * (2*a + Real.sqrt p * (3-p)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hs with hh|hh
  · exact ⟨Real.sqrt p, hz, by linarith⟩
  · exact ⟨-Real.sqrt p, by simpa using hz, by linarith⟩

/-- Evaluate the prograde equatorial radial test on and beyond the contact point.
No division by p - 1 occurs. -/
theorem prograde_ray {a p z L : ℝ} (hp : prograde a p) (hz : z^2 = p)
    (ha : 2*a = z*(3-p)) (hL : (9-p)/2 ≤ L) :
    radial a a (-(z*L)) 0 p = p*((9-p)/2-L) := by
  have h0 : 0 ≤ p := by linarith [hp.1]
  have h1 : 0 ≤ p-1 := by linarith [hp.1]
  have h2 : 0 ≤ L-3*(3-p)/2 := by linarith
  have hd : Real.sqrt (p^2 - 2*p + a^2) = Real.sqrt p * ((p-1)/2) := by
    have he : p^2 - 2*p + a^2 = (Real.sqrt p * ((p-1)/2))^2 := by
      rw [mul_pow, Real.sq_sqrt h0]
      linarith [hp.2.2]
    rw [he, Real.sqrt_sq (by positivity)]
  have hk : rho a (-(z*L)) 0 = Real.sqrt p * (L-3*(3-p)/2) := by
    have he : (-(z*L)+3*a)^2 + (0:ℝ)^2 = (Real.sqrt p * (L-3*(3-p)/2))^2 := by
      rw [show -(z*L)+3*a = -z*(L-3*(3-p)/2) by linarith,
        mul_pow, neg_sq, hz, mul_pow, Real.sq_sqrt h0]
      ring
    rw [rho, he, Real.sqrt_sq (by positivity)]
  rw [radial, hd, hk]
  have haz : a*z = p*(3-p)/2 := by
    linear_combination z/2 * ha + (3-p)/2 * hz
  linear_combination -3/4 * hp.2.2 - L * haz + ((p-1)/2)*(L-3*(3-p)/2) *
    (Real.sq_sqrt h0).symm

theorem equatorial_inner_contact {a d p : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hp : prograde a p) :
    ∃ u : ℝ, u^2 = innerSq p ∧ NonEscape a d a u 0 ∧ ¬ Capture a d a u 0 := by
  obtain ⟨z, hz, ha⟩ := prograde_signed_root hp
  let L := (9-p)/2
  have hu : (-(z*L))^2 = innerSq p := by
    rw [neg_sq, mul_pow, hz]
    unfold L innerSq
    ring
  refine ⟨-(z*L), hu, inner_closed hd had le_rfl hp (by linarith), ?_⟩
  intro hcap
  have h := hcap p (prograde_horizon had hp)
  rw [prograde_ray hp hz ha (show (9-p)/2 ≤ L by exact le_rfl)] at h
  unfold L at h
  linarith

/-- Every larger proposed squared radius has an equatorial counterexample. -/
theorem equatorial_beyond_inner {a d p B : ℝ}
    (had : a^2+d^2 = 1) (hp : prograde a p) (hB : innerSq p < B) :
    ∃ u : ℝ, u^2 = B ∧ ¬ NonEscape a d a u 0 := by
  obtain ⟨z, hz, ha⟩ := prograde_signed_root hp
  have hpos : 0 < p := by linarith [hp.1]
  have hb : 0 < B := lt_of_le_of_lt (by unfold innerSq; positivity) hB
  let L := Real.sqrt (B/p)
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  have hl2 : p*L^2 = B := by
    unfold L
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hpos.ne']
  have hlt : (9-p)/2 < L := by
    have hh : ((9-p)/2)^2 < L^2 := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      unfold innerSq at hB
      linarith
    nlinarith
  refine ⟨-(z*L), by rw [neg_sq, mul_pow, hz, hl2], ?_⟩
  intro hc
  have h := hc p (prograde_horizon had hp)
  rw [prograde_ray hp hz ha hlt.le] at h
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt))

theorem equatorial_outer_contact {a d y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hy : y^2 = 27) :
    NonEscape a d a 0 y ∧ ¬ Capture a d a 0 y := by
  constructor
  · apply (nonEscape_iff_disks hd had).mpr
    intro h hh
    have hid : disk a a 0 y h = h^2*((h+1)*d^2+8) := by
      unfold disk
      rw [hy]
      linear_combination -h^2*(h+1) * had
    rw [hid]
    have ht : 0 < h+1 := by linarith
    positivity
  · intro hc
    have h := hc 3 (by nlinarith [sq_nonneg a])
    have hk : rho a 0 y = 3 * Real.sqrt (3+a^2) := by
      unfold rho
      rw [hy, show (0 + 3*a)^2 + 27 = (3 * Real.sqrt (3+a^2))^2 by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)]
    rw [radial, hk, show (3:ℝ)^2-2*3+a^2 = 3+a^2 by ring] at h
    linarith [Real.sq_sqrt (show 0 ≤ 3+a^2 by positivity)]

theorem projected_sq {z : ℝ} (a : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (a*z)^2 ≤ a^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)

/-- Sharpness for closed nonescaping disks, uniformly in z = sin(theta). -/
theorem sharp_inner_closed {a d p B : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hp : prograde a p) :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ u y : ℝ, u^2+y^2 ≤ B →
      NonEscape a d (a*z) u y) ↔ B ≤ innerSq p := by
  constructor
  · intro h
    by_contra! hB
    obtain ⟨u, hu, he⟩ := equatorial_beyond_inner had hp hB
    exact he (by simpa using h 1 zero_le_one le_rfl u 0 (by linarith))
  · intro h z hz hz1 u y hu
    exact inner_closed hd had (projected_sq a hz hz1) hp (hu.trans h)

/-- Sharpness for open disks of rays strictly crossing the horizon. -/
theorem sharp_inner_open {a d p B : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hp : prograde a p) :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ u y : ℝ, u^2+y^2 < B →
      Capture a d (a*z) u y) ↔ B ≤ innerSq p := by
  constructor
  · intro h
    by_contra! hB
    obtain ⟨u, hu, _, he⟩ := equatorial_inner_contact hd had hp
    exact he (by simpa using h 1 zero_le_one le_rfl u 0 (by linarith))
  · intro h z hz hz1 u y hu
    exact inner_open hd had (projected_sq a hz hz1) hp (hu.trans_le h)

theorem sharp_outer_closed {a d B : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ u y : ℝ, NonEscape a d (a*z) u y →
      u^2+y^2 ≤ B) ↔ 27 ≤ B := by
  constructor
  · intro h
    have hy := Real.sq_sqrt (show (0:ℝ) ≤ 27 by norm_num)
    have hc := (equatorial_outer_contact hd had hy).1
    have hx := h 1 zero_le_one le_rfl 0 (Real.sqrt 27) (by simpa using hc)
    linarith
  · intro h z hz hz1 u y hc
    linarith [outer_disk hd had hc, projected_sq a hz hz1]

theorem equatorial_vertical_capture {a d y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hy : y^2 < 27) : Capture a d a 0 y := by
  intro r hr
  have hb : 0 ≤ r^2-2*r+a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]
  rcases (show 1 ≤ r by linarith).eq_or_lt with he|hlt
  · subst r
    have ha : a^2 = 1 := by nlinarith
    rw [radial, ha]
    norm_num
  · apply radial_pos_of_disks hlt hb
    intro h hh
    have hid : disk a a 0 y h =
        h^2*((h+1)*d^2+8) + (h+1)*(27-y^2) := by
      unfold disk
      linear_combination -h^2*(h+1) * had
    rw [hid]
    have ht : 0 < h+1 := by linarith
    have hy' : 0 < 27-y^2 := by linarith
    positivity

theorem sharp_outer_capture {a d B : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ u y : ℝ, Capture a d (a*z) u y →
      u^2+y^2 ≤ B) ↔ 27 ≤ B := by
  constructor
  · intro h
    by_contra! hB
    let t := (max B 0 + 27)/2
    have ht : 0 ≤ t := by unfold t; positivity
    have hm : max B 0 < 27 := max_lt hB (by norm_num)
    have ht' : B < t := by unfold t; linarith [le_max_left B (0:ℝ)]
    have ht'' : t < 27 := by unfold t; linarith
    have hy := Real.sq_sqrt ht
    have hc := equatorial_vertical_capture hd had (hy.trans_lt ht'')
    have hx := h 1 zero_le_one le_rfl 0 (Real.sqrt t) (by simpa using hc)
    linarith
  · intro h z hz hz1 u y hc
    exact (sharp_outer_closed hd had).mpr h z hz hz1 u y (fun r hr => (hc r hr).le)

/-- Joint convexity with a point of the zero-spin disk. -/
theorem disk_mix_zero (a s u y v w c h : ℝ) :
    disk (c*a) (c*s) (c*u+(1-c)*v) (c*y+(1-c)*w) h =
      c*disk a s u y h + (1-c)*disk 0 0 v w h +
      c*(1-c)*((a^2-s^2)*(h+3)*(h+1)^2 +
        (h+1)*((u-v-h*s)^2+(y-w)^2)) := by
  unfold disk
  ring

theorem nonEscape_mix_zero {a d s u y v w c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1)
    (hu : NonEscape a d s u y) (hv : v^2+w^2 ≤ 27) :
    NonEscape (c*a) e (c*s) (c*u+(1-c)*v) (c*y+(1-c)*w) := by
  apply (nonEscape_iff_disks he hce).mpr
  intro h hh
  have hg := disks_of_nonEscape hd had hu h hh
  have hv' : 0 ≤ disk 0 0 v w h := by
    have h0 : NonEscape 0 1 0 v w :=
      inner_closed zero_le_one (by norm_num) le_rfl
        (show prograde 0 3 by norm_num [prograde]) (by unfold innerSq; linarith)
    exact disks_of_nonEscape zero_le_one (by norm_num) h0 h hh
  rw [disk_mix_zero]
  have hc' : 0 ≤ 1-c := by linarith
  have hh1 : 0 < h+1 := by linarith
  have hh3 : 0 < h+3 := by linarith
  have hq : 0 ≤ a^2-s^2 := by linarith
  positivity

/-- The same translated point remains in the shadow at a smaller spin
magnitude at fixed inclination. Spin can have either sign. -/
theorem nonEscape_nested {a d s u y c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1)
    (hu : NonEscape a d s u y) :
    NonEscape (c*a) e (c*s) u y := by
  have hv : u^2+y^2 ≤ 27 := by linarith [outer_disk hd had hu]
  have hm := nonEscape_mix_zero hd had hs hc hc1 he hce hu hv
  rwa [show c*u+(1-c)*u = u by ring, show c*y+(1-c)*y = y by ring] at hm

theorem nonEscape_nested_at_inclination {a d z u y c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1)
    (hu : NonEscape a d (a*z) u y) :
    NonEscape (c*a) e ((c*a)*z) u y := by
  rw [mul_assoc]
  exact nonEscape_nested hd had (projected_sq a hz hz1) hc hc1 he hce hu

/-- Mixing with a point strictly inside the Schwarzschild shadow gives
strict radial capture, even if the original spin was extreme. -/
theorem capture_mix_zero {a d s u y v w c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (hc : 0 ≤ c) (hc1 : c < 1) (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1)
    (hu : NonEscape a d s u y) (hv : v^2+w^2 < 27) :
    Capture (c*a) e (c*s) (c*u+(1-c)*v) (c*y+(1-c)*w) := by
  have hc' : 0 < 1-c := by linarith
  have he' : 0 < e := by
    have hlt : (c*a)^2 < 1 := by
      rw [mul_pow]
      have h1 : a^2 ≤ 1 := by nlinarith [sq_nonneg d]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg c) h1) (by nlinarith)
    nlinarith
  intro r hr
  have hb : 0 ≤ r^2-2*r+(c*a)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1-e by linarith) (show 0 ≤ r-1+e by linarith)]
  apply radial_pos_of_disks (by linarith) hb
  intro h hh
  have hg := disks_of_nonEscape hd had hu h hh
  have hh1 : 0 < h+1 := by linarith
  have hh3 : 0 < h+3 := by linarith
  have hq : 0 ≤ a^2-s^2 := by linarith
  have hv' : 0 < disk 0 0 v w h := by
    have hid : disk 0 0 v w h = (h+1)*(27-v^2-w^2) + h^2*(h+9) := by
      unfold disk
      ring
    rw [hid]
    have h1 : 0 < 27-v^2-w^2 := by linarith
    have h2 : 0 < h+9 := by linarith
    positivity
  rw [disk_mix_zero]
  positivity

theorem capture_outer_strict {a d s u y : ℝ} (_hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hu : Capture a d s u y) :
    u^2+y^2 < 27-3*(a^2-s^2) := by
  let b := rho s u y / 3
  let w := Real.sqrt (b^2+d^2)
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = b^2+d^2 := Real.sq_sqrt (by positivity)
  have hr : 1+d ≤ 1+w := by nlinarith [sq_nonneg b]
  have hb2 : b^2 = (1+w)^2-2*(1+w)+a^2 := by linarith
  have hb' : b = Real.sqrt ((1+w)^2-2*(1+w)+a^2) := by
    rw [← hb2, Real.sqrt_sq hb]
  have key := radial_identity (s := s) (u := u) (y := y) 0 hb' hb2
  rw [show (0+3)*b-rho s u y = 0 by unfold b; ring] at key
  unfold disk at key
  linarith only [key, hu _ hr, sq_nonneg (2-(0+1)*(1+w-1))]

theorem capture_nested_at_inclination {a d z u y c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1)
    (hu : Capture a d (a*z) u y) :
    Capture (c*a) e ((c*a)*z) u y := by
  rcases hc1.eq_or_lt with h1|h1
  · subst c
    rw [one_mul] at hce ⊢
    have heq : d = e := by nlinarith
    rwa [← heq]
  have hs := projected_sq a hz hz1
  have hv : u^2+y^2 < 27 := by linarith [capture_outer_strict hd had hu]
  have h0 : NonEscape a d (a*z) u y := fun r hr => (hu r hr).le
  have hm := capture_mix_zero hd had hs hc h1 he hce h0 hv
  rw [mul_assoc]
  rwa [show c*u+(1-c)*u = u by ring, show c*y+(1-c)*y = y by ring] at hm

/-- At nonzero spin the two equatorial vertical points are the only
possible contacts with the uniform outer disk. -/
theorem outer_contact_vertical {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) (ha : a ≠ 0)
    (hu : NonEscape a d s u y) (hr : u^2+y^2 = 27) :
    s^2 = a^2 ∧ u = 0 := by
  have hq : s^2 = a^2 := by linarith [outer_disk hd had hu]
  refine ⟨hq, ?_⟩
  have hs1 : s^2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hsu : (s*u)^2 ≤ 27 := by
    rw [mul_pow]
    exact le_trans (mul_le_of_le_one_left (sq_nonneg u) hs1)
      (by linarith [sq_nonneg y])
  let h := -(s*u)/16
  have hh : -1/2 < h := by unfold h; nlinarith
  have hG := disks_of_nonEscape hd had hu h (by linarith)
  have h0 : s*u = -16*h := by unfold h; ring
  have hid : disk a s u y h = h^2*((h+1)*(d^2-32)+8) := by
    unfold disk
    linear_combination (h+3)*(h+1)^2 * hq - (h+1)*h^2 * (hq.trans
      (show a^2 = 1-d^2 by linarith)) - (h+1) * hr + 2*h*(h+1) * h0
  rw [hid] at hG
  have hneg : (h+1)*(d^2-32)+8 < 0 := by
    have hd1 : d^2 ≤ 1 := by nlinarith [sq_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ h+1 by linarith)]
  have hh0 : h = 0 := by
    by_contra hne
    exact (not_lt_of_ge hG) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) hneg)
  have hn : s ≠ 0 := by
    intro heq
    exact ha (by nlinarith)
  exact (mul_eq_zero.mp (show s*u = 0 by linarith)).resolve_left hn

theorem nonEscape_horizontal_closed {a d s : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) :
    IsClosed {u : ℝ | NonEscape a d s u 0} := by
  have hs : {u : ℝ | NonEscape a d s u 0} =
      ⋂ h : ℝ, ⋂ (_ : -1 < h), {u : ℝ | 0 ≤ disk a s u 0 h} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, nonEscape_iff_disks hd had]
  rw [hs]
  apply isClosed_iInter
  intro h
  apply isClosed_iInter
  intro _
  apply isClosed_le continuous_const
  unfold disk
  exact continuous_const.sub
    (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))

/-- A horizontal witness belongs to the smaller spin capture region and
escapes at the larger spin. This proves proper nesting for both conventions. -/
theorem strict_nesting_at_inclination {a d z c e : ℝ}
    (hd : 0 ≤ d) (had : a^2+d^2 = 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (ha : a ≠ 0) (hc : 0 ≤ c) (hc1 : c < 1)
    (he : 0 ≤ e) (hce : (c*a)^2+e^2 = 1) :
    ∃ u : ℝ, Capture (c*a) e ((c*a)*z) u 0 ∧ ¬ NonEscape a d (a*z) u 0 := by
  let S := {u : ℝ | NonEscape a d (a*z) u 0}
  have hs := projected_sq a hz hz1
  obtain ⟨p, hp⟩ := prograde_exists (show a^2 ≤ 1 by nlinarith [sq_nonneg d])
  have h0 : (0:ℝ) ∈ S := inner_closed hd had hs hp (by linarith [innerSq_lower had hd hp])
  have hb : BddAbove S := by
    refine ⟨6, ?_⟩
    intro v hv
    change NonEscape a d (a*z) v 0 at hv
    nlinarith [outer_disk hd had hv]
  let t := sSup S
  have ht : NonEscape a d (a*z) t 0 :=
    (nonEscape_horizontal_closed hd had).csSup_mem ⟨0,h0⟩ hb
  have ht0 : 0 ≤ t := le_csSup hb h0
  have ht2 : t^2 < 27 := by
    have hle : t^2 ≤ 27 := by linarith [outer_disk hd had ht]
    by_contra! hge
    have hzero := (outer_contact_vertical hd had hs ha ht (by linarith)).2
    nlinarith
  let v := (t + Real.sqrt 27)/2
  have hrt : t < Real.sqrt 27 := by
    nlinarith [Real.sqrt_nonneg (27:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)]
  have hv : v^2+(0:ℝ)^2 < 27 := by
    have hvt : t < v := by unfold v; linarith
    have hvr : v < Real.sqrt 27 := by unfold v; linarith
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)]
  have hm := capture_mix_zero hd had hs hc hc1 he hce ht hv
  rw [show c*0+(1-c)*0 = 0 by ring, ← mul_assoc] at hm
  refine ⟨_, hm, ?_⟩
  intro hbad
  have hle : c*t+(1-c)*v ≤ t := le_csSup hb hbad
  have hvt : 0 < v-t := by unfold v; linarith
  linarith [mul_pos (show 0 < 1-c by linarith) hvt]

end
end Kerr

#print axioms Kerr.prograde_horizon
#print axioms Kerr.prograde_signed_root
#print axioms Kerr.prograde_ray
#print axioms Kerr.equatorial_inner_contact
#print axioms Kerr.equatorial_beyond_inner
#print axioms Kerr.equatorial_outer_contact
#print axioms Kerr.projected_sq
#print axioms Kerr.sharp_inner_closed
#print axioms Kerr.sharp_inner_open
#print axioms Kerr.sharp_outer_closed
#print axioms Kerr.equatorial_vertical_capture
#print axioms Kerr.sharp_outer_capture
#print axioms Kerr.disk_mix_zero
#print axioms Kerr.nonEscape_mix_zero
#print axioms Kerr.nonEscape_nested
#print axioms Kerr.nonEscape_nested_at_inclination
#print axioms Kerr.capture_mix_zero
#print axioms Kerr.capture_outer_strict
#print axioms Kerr.capture_nested_at_inclination
#print axioms Kerr.outer_contact_vertical
#print axioms Kerr.nonEscape_horizontal_closed
#print axioms Kerr.strict_nesting_at_inclination

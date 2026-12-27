import Kerr.Main

namespace Kerr
noncomputable section

/-- A nonzero spin allows at most two contacts with the radius √27 circle. -/
theorem outer_contact {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hc : NonEscape a d s u y) (ht : u^2+y^2 = 27) :
    s^2 = a^2 ∧ s*u = 0 := by
  have hq : s^2 = a^2 := by linarith [outer_disk hd had hc]
  let b := rho s u y / 3
  let w := Real.sqrt (b^2+d^2)
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = b^2+d^2 := Real.sq_sqrt (by positivity)
  have hr : 1+d ≤ 1+w := by nlinarith [sq_nonneg b]
  have hb2 : b^2 = (1+w)^2 - 2*(1+w) + a^2 := by linarith
  have hb' : b = Real.sqrt ((1+w)^2 - 2*(1+w) + a^2) := by
    rw [← hb2, Real.sqrt_sq hb]
  have hz : (0+3)*b-rho s u y = 0 := by unfold b; ring
  have key := radial_identity (s := s) (u := u) (y := y) 0 hb' hb2
  rw [hz] at key
  unfold disk at key
  have hw' : w = 2 := by nlinarith [hc _ hr, sq_nonneg (w-2)]
  rw [hw'] at hw2
  unfold b at hw2
  exact ⟨hq, by linarith [rho_sq s u y]⟩

theorem missing_point {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (hne : a ≠ 0)
    (i : ℝ) :
    ∃ z : ℂ, (z.re/M-2*(a/M*Real.sin i))^2 + (z.im/M)^2 = 27 ∧ z ∉ shadow M a i := by
  let u := Real.sqrt 27
  let s := a/M*Real.sin i
  let z : ℂ := ((M*(u+2*s) : ℝ) : ℂ)
  have h1 : z.re/M-2*s = u := by
    unfold z
    rw [Complex.ofReal_re, mul_div_cancel_left₀ _ hM.ne', add_sub_cancel_right]
  have h2 : z.im/M = 0 := by simp [z]
  have hu : u^2 = 27 := Real.sq_sqrt (by norm_num)
  have ht : (z.re/M-2*s)^2 + (z.im/M)^2 = 27 := by rw [h1,h2]; linarith
  refine ⟨z, ht, ?_⟩
  intro hz
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  obtain ⟨hq, hsu⟩ := outer_contact hd had hs ((shadow_iff hM ha i z).mp hz) ht
  change s * (z.re/M-2*s) = 0 at hsu
  rw [h1] at hsu
  have hz' := (mul_eq_zero.mp hsu).resolve_right (show u ≠ 0 by unfold u; positivity)
  change s^2 = (a/M)^2 at hq
  rw [hz'] at hq
  linarith [sq_pos_of_ne_zero (div_ne_zero hne hM.ne')]

theorem strict_lower {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (hne : a ≠ 0)
    (i : ℝ) :
    entropy M a/(4*Real.pi) < area (shadow M a i)/(27*Real.pi) := by
  obtain ⟨hd, had, _⟩ := parameters hM ha i
  have hd1 : gap M a/M < 1 := by nlinarith [sq_pos_of_ne_zero (div_ne_zero hne hM.ne')]
  have h := (stronger_bounds hM ha i (captured_subset M a i) (Set.Subset.refl _)).1
  rw [entropy_eq hM ha]
  apply (lt_div_iff₀ (by positivity : 0 < 27*Real.pi)).mpr
  apply lt_of_lt_of_le _ h
  have hp := (div_lt_one hM).mp hd1
  field_simp
  linarith

end
end Kerr

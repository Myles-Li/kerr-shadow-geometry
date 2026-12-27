import Kerr.Main

/-!
From the physical quartic to a convex body. Compactification by reciprocal
radius gives openness of strict capture. In the reverse direction extend
an interior point slightly away from zero and apply concavity. The argument
includes extremality.
-/

open Set Filter Topology MeasureTheory
namespace Kerr
noncomputable section

theorem shadow_closed {M a : ℝ} (_hM : 0 < M) (_ha : |a| ≤ M) (i : ℝ) :
    IsClosed (shadow M a i) := by
  have he : shadow M a i =
      ⋂ r : ℝ, ⋂ (_ : horizon M a ≤ r), {z : ℂ | 0 ≤ quartic M a i z r} := by
    ext z
    simp only [shadow, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by unfold quartic; fun_prop)

/-- Signed radial residual as an affine function minus a norm. -/
private def residual (M a s r : ℝ) (z : ℂ) :=
    r^2 + a^2 + s*(z.re/M) - Real.sqrt (delta a r) * ‖M⁻¹ • z + (s : ℂ)‖

private theorem radial_residual (M a s r : ℝ) (z : ℂ) :
    radial a s (z.re/M - 2*s) (z.im/M) r = residual M a s r z := by
  have he : rho s (z.re/M - 2*s) (z.im/M) = ‖M⁻¹ • z + (s : ℂ)‖ := by
    apply (sq_eq_sq₀ (show 0 ≤ rho _ _ _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [rho_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [radial_eq, he]
  rfl

private theorem residual_concave (M a s r : ℝ) (z w : ℂ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : c+d = 1) :
    c*residual M a s r z + d*residual M a s r w ≤
      residual M a s r (c • z + d • w) := by
  have hoff : M⁻¹ • (c • z + d • w) + (s : ℂ) =
      c • (M⁻¹ • z + (s : ℂ)) + d • (M⁻¹ • w + (s : ℂ)) := by
    rw [smul_add, smul_add, smul_add, add_add_add_comm (c • M⁻¹ • z),
      ← add_smul, hsum, one_smul, smul_comm c M⁻¹, smul_comm d M⁻¹]
  have hnorm := norm_add_le (c • (M⁻¹ • z + (s : ℂ))) (d • (M⁻¹ • w + (s : ℂ)))
  rw [← hoff, norm_smul, norm_smul d, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd] at hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (delta a r))
  unfold residual
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, div_eq_mul_inv]
  linarith only [hmul, congrArg (fun t : ℝ => t*(r^2+a^2)) hsum]

theorem shadow_convex {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    Convex ℝ (shadow M a i) := by
  intro z hz w hw c d hc hd hsum
  rw [shadow_iff hM ha] at hz hw ⊢
  intro r hr
  have hz' := hz r hr
  have hw' := hw r hr
  rw [radial_residual] at hz' hw' ⊢
  exact (add_nonneg (mul_nonneg hc hz') (mul_nonneg hd hw')).trans
    (residual_concave _ _ _ r z w hc hd hsum)

theorem origin_captured {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    0 ∈ captured M a i := by
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  obtain ⟨p, hp⟩ := prograde_exists (show (a/M)^2 ≤ 1 by
    linarith [sq_nonneg (gap M a/M)])
  rw [captured_iff hM ha]
  apply inner_open hd had hs hp
  rw [Complex.zero_re, Complex.zero_im, zero_div]
  linarith [innerSq_lower had hd hp, sq_nonneg (gap M a/M)]

theorem interior_shadow_subset_captured {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    interior (shadow M a i) ⊆ captured M a i := by
  intro z hz
  have hc : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
  have hh : shadow M a i ∈ 𝓝 ((1 : ℝ) • z) := by
    rw [one_smul]
    exact mem_interior_iff_mem_nhds.mp hz
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, t • z ∈ shadow M a i :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hh
  obtain ⟨t, ht, hx⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have hc' : 0 ≤ t⁻¹ := by positivity
  have hd' : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)
  have hzero := (captured_iff hM ha i 0).mp (origin_captured hM ha i)
  rw [shadow_iff hM ha] at hx
  rw [captured_iff hM ha]
  intro r hr
  have h0 := hzero r hr
  have h1 := hx r hr
  rw [radial_residual] at h0 h1 ⊢
  have hi := residual_concave M (a/M) (a/M*Real.sin i) r (t • z) 0 hc' hd'.le
    (by ring)
  rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, smul_zero, add_zero] at hi
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg hc' h1) (mul_pos hd' h0)) hi

theorem shadow_frontier_null {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    volume (frontier (shadow M a i)) = 0 :=
  convex_frontier_null (shadow_convex hM ha i)

theorem captured_area_eq_shadow {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    area (captured M a i) = area (shadow M a i) :=
  (area_between_interior_closure (shadow_convex hM ha i)
    (interior_shadow_subset_captured hM ha i)
    ((captured_subset M a i).trans subset_closure)).2

/-- Reciprocal-radius form of the quartic, including the endpoint x = 0. -/
def compactQ (M a i : ℝ) (z : ℂ) (x : ℝ) :=
  (1 + x^2*(a^2 + a*Real.sin i*z.re))^2 -
    x^2 * (1-2*M*x+a^2*x^2) * ((z.re+a*Real.sin i)^2+z.im^2)

theorem compactQ_inv (M a i : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    compactQ M a i z r⁻¹ = quartic M a i z r / r^4 := by
  unfold compactQ quartic
  field_simp
  ring

theorem compact_capture {M : ℝ} (hM : 0 < M) (a i : ℝ) (z : ℂ) :
    z ∈ captured M a i ↔
    ∀ x ∈ Icc 0 (horizon M a)⁻¹, 0 < compactQ M a i z x := by
  have hH : 0 < horizon M a := add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  constructor
  · intro hz x hx
    rcases hx.1.eq_or_lt with he|hpos
    · subst x
      norm_num [compactQ]
    have hr : horizon M a ≤ x⁻¹ := by
      apply (inv_le_inv₀ (inv_pos.mpr hpos) hH).mp
      rw [inv_inv]
      exact hx.2
    have h := div_pos (hz _ hr) (show 0 < (x⁻¹)^4 by positivity)
    rwa [← compactQ_inv _ _ _ _ (inv_pos.mpr hpos), inv_inv] at h
  · intro hx r hr
    have hr0 := lt_of_lt_of_le hH hr
    have h := hx r⁻¹ ⟨(inv_pos.mpr hr0).le, (inv_le_inv₀ hr0 hH).mpr hr⟩
    rw [compactQ_inv _ _ _ _ hr0] at h
    simpa using (lt_div_iff₀ (by positivity : 0 < r^4)).mp h

private theorem open_pos_over_compact {K : Set ℝ} (hK : IsCompact K) (f : ℂ × ℝ → ℝ)
    (hf : Continuous f) : IsOpen {z : ℂ | ∀ x ∈ K, 0 < f (z,x)} := by
  have hU : IsOpen {p | 0 < f p} := isOpen_lt continuous_const hf
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro z hz
  have hs : {z} ×ˢ K ⊆ {p | 0 < f p} := by
    rintro ⟨w,x⟩ ⟨hw, hx⟩
    change w = z at hw
    subst w
    exact hz x hx
  obtain ⟨V,W,hV,_,hzV,hKW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hs
  refine ⟨V, ?_, hV, singleton_subset_iff.mp hzV⟩
  intro w hw x hx
  exact hVW (show (w,x) ∈ V ×ˢ W from ⟨hw, hKW hx⟩)

theorem captured_open {M : ℝ} (hM : 0 < M) (a i : ℝ) : IsOpen (captured M a i) := by
  let f : ℂ × ℝ → ℝ := fun p => compactQ M a i p.1 p.2
  have hc : Continuous f := by
    have hx : Continuous (fun p : ℂ × ℝ => p.1.re) := Complex.continuous_re.comp continuous_fst
    have hy : Continuous (fun p : ℂ × ℝ => p.1.im) := Complex.continuous_im.comp continuous_fst
    have ht : Continuous (fun p : ℂ × ℝ => p.2) := continuous_snd
    exact ((continuous_const.add ((ht.pow 2).mul (continuous_const.add
        (continuous_const.mul hx)))).pow 2).sub
      (((ht.pow 2).mul ((continuous_const.sub (continuous_const.mul ht)).add
        (continuous_const.mul (ht.pow 2)))).mul
        (((hx.add continuous_const).pow 2).add (hy.pow 2)))
  have he : captured M a i = {z : ℂ | ∀ x ∈ Icc 0 (horizon M a)⁻¹, 0 < f (z,x)} :=
    Set.ext (compact_capture hM a i)
  rw [he]
  exact open_pos_over_compact isCompact_Icc f hc

theorem interior_shadow_eq_captured {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    interior (shadow M a i) = captured M a i := by
  exact Set.Subset.antisymm (interior_shadow_subset_captured hM ha i)
    (interior_maximal (captured_subset M a i) (captured_open hM a i))

theorem closure_captured_eq_shadow {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    closure (captured M a i) = shadow M a i := by
  have hne : (interior (shadow M a i)).Nonempty :=
    ⟨0, (interior_shadow_eq_captured hM ha i).symm ▸ origin_captured hM ha i⟩
  rw [← interior_shadow_eq_captured hM ha i,
    (shadow_convex hM ha i).closure_interior_eq_closure_of_nonempty_interior hne,
    (shadow_closed hM ha i).closure_eq]

theorem shadow_compact {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    IsCompact (shadow M a i) := by
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  have ho : ∀ z ∈ shadow M a i, (z.re/M - 2*(a/M*Real.sin i))^2 + (z.im/M)^2 ≤ 27 := by
    intro z hz
    linarith [outer_disk hd had ((shadow_iff hM ha i z).mp hz)]
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (shadow_closed hM ha i) (subset_closedBall hM (by norm_num) ho)

theorem shadow_area_convention {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ)
    {S : Set ℂ} (hi : captured M a i ⊆ S) (ho : S ⊆ shadow M a i) :
    NullMeasurableSet S volume ∧ area S = area (shadow M a i) :=
  area_between_interior_closure (shadow_convex hM ha i)
    ((interior_shadow_subset_captured hM ha i).trans hi)
    (ho.trans subset_closure)

/-- A boundary point has an exterior or horizon zero of the radial quartic.
The nonnegativity condition on all radii remains part of the criterion. -/
theorem frontier_iff_radial_zero {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    z ∈ frontier (shadow M a i) ↔ z ∈ shadow M a i ∧
      ∃ r : ℝ, horizon M a ≤ r ∧ quartic M a i z r = 0 := by
  rw [frontier, (shadow_closed hM ha i).closure_eq, interior_shadow_eq_captured hM ha i]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra! h
    exact hn (fun r hr => lt_of_le_of_ne (hz r hr) (h r hr).symm)
  · rintro ⟨hz, r, hr, he⟩
    exact ⟨hz, fun h => (h r hr).ne he.symm⟩

end
end Kerr
#print axioms Kerr.shadow_closed
#print axioms Kerr.shadow_convex
#print axioms Kerr.origin_captured
#print axioms Kerr.interior_shadow_subset_captured
#print axioms Kerr.shadow_frontier_null
#print axioms Kerr.captured_area_eq_shadow
#print axioms Kerr.captured_open
#print axioms Kerr.interior_shadow_eq_captured
#print axioms Kerr.closure_captured_eq_shadow
#print axioms Kerr.shadow_compact
#print axioms Kerr.shadow_area_convention
#print axioms Kerr.frontier_iff_radial_zero
#print axioms Kerr.compactQ
#print axioms Kerr.compactQ_inv
#print axioms Kerr.compact_capture

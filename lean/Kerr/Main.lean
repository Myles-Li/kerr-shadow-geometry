import Kerr.Area
import Kerr.Disks
import Kerr.Potential

/-!
The physical impact plane is ℂ, without translation or mass normalization.
The shadow uses the Kerr quartic from the horizon to infinity. The companion
capture set uses strict positivity, including the horizon. The geodesic
interpretation is given separately in the paper.
-/
namespace Kerr
noncomputable section

def gap (M a : ℝ) := Real.sqrt (M^2-a^2)
def horizon (M a : ℝ) := M + gap M a
def entropy (M a : ℝ) := Real.pi * (horizon M a ^ 2 + a^2)

def quartic (M a i : ℝ) (z : ℂ) (r : ℝ) :=
  (r^2+a^2+a*Real.sin i*z.re)^2 -
    (r^2-2*M*r+a^2) * ((z.re+a*Real.sin i)^2+z.im^2)

def shadow (M a i : ℝ) : Set ℂ :=
  {z | ∀ r : ℝ, horizon M a ≤ r → 0 ≤ quartic M a i z r}

def captured (M a i : ℝ) : Set ℂ :=
  {z | ∀ r : ℝ, horizon M a ≤ r → 0 < quartic M a i z r}

theorem gap_sq {M a : ℝ} (ha : |a| ≤ M) : gap M a ^ 2 = M^2-a^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (ha.trans (le_abs_self _))))

theorem entropy_eq {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) :
    entropy M a = 2*Real.pi*M^2*(1 + gap M a/M) := by
  unfold entropy horizon
  have he : (M+gap M a)^2 + a^2 = 2*M*(M+gap M a) := by linarith [gap_sq ha]
  rw [he]
  field_simp

theorem parameters {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    0 ≤ gap M a / M ∧ (a/M)^2+(gap M a/M)^2 = 1 ∧
      (a/M*Real.sin i)^2 ≤ (a/M)^2 := by
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hM.le, ?_, ?_⟩
  · rw [div_pow, div_pow, gap_sq ha]
    field_simp
    ring
  · rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      linarith [Real.sin_sq_add_cos_sq i, sq_nonneg (Real.cos i)])

theorem scaled_quartic {M : ℝ} (hM : 0 < M) (a i : ℝ) (z : ℂ) (r : ℝ) :
    quartic M a i z (M*r) = M^4 *
      potential (a/M) (a/M*Real.sin i) (z.re/M) (z.im/M) r := by
  unfold quartic potential P delta
  field_simp

theorem scaled_domain {M : ℝ} (hM : 0 < M) (a r : ℝ) :
    horizon M a ≤ M*r ↔ 1 + gap M a/M ≤ r := by
  unfold horizon
  conv_rhs => rw [← mul_le_mul_iff_right₀ hM, mul_add, mul_one, mul_div_cancel₀ _ hM.ne']

theorem shadow_iff {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    z ∈ shadow M a i ↔ NonEscape (a/M) (gap M a/M) (a/M*Real.sin i)
      (z.re/M-2*(a/M*Real.sin i)) (z.im/M) := by
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  rw [nonEscape_iff_potential hd had hs]
  constructor
  · intro hz r hr
    have hv := hz (M*r) ((scaled_domain hM a r).mpr hr)
    rw [scaled_quartic hM] at hv
    exact nonneg_of_mul_nonneg_right hv (by positivity)
  · intro hz r hr
    have he := mul_div_cancel₀ r hM.ne'
    have h := hz (r/M) ((scaled_domain hM a _).mp (by rwa [he]))
    have hv := mul_nonneg (show 0 ≤ M^4 by positivity) h
    rwa [← scaled_quartic hM, he] at hv

theorem captured_iff {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    z ∈ captured M a i ↔ Capture (a/M) (gap M a/M) (a/M*Real.sin i)
      (z.re/M-2*(a/M*Real.sin i)) (z.im/M) := by
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  rw [capture_iff_potential hd had hs]
  constructor
  · intro hz r hr
    have hv := hz (M*r) ((scaled_domain hM a r).mpr hr)
    rw [scaled_quartic hM] at hv
    exact pos_of_mul_pos_right hv (by positivity)
  · intro hz r hr
    have he := mul_div_cancel₀ r hM.ne'
    have h := hz (r/M) ((scaled_domain hM a _).mp (by rwa [he]))
    have hv := mul_pos (show 0 < M^4 by positivity) h
    rwa [← scaled_quartic hM, he] at hv

theorem captured_subset (M a i : ℝ) : captured M a i ⊆ shadow M a i :=
  fun _ hz r hr => (hz r hr).le

theorem projected_bounds {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ)
    {p : ℝ} (hp : prograde (a/M) p)
    {A : Set ℂ} (hi : captured M a i ⊆ A) (ho : A ⊆ shadow M a i) :
    M^2 * innerSq p * Real.pi ≤ area A ∧
      area A ≤ M^2 * (27-3*((a/M)^2-(a/M*Real.sin i)^2)) * Real.pi := by
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  apply area_sq_bounds (b:=a/M*Real.sin i) hM
  · linarith [innerSq_lower had hd hp]
  · nlinarith [sq_nonneg (a/M*Real.sin i), sq_nonneg (gap M a/M)]
  · intro z hz
    exact hi ((captured_iff hM ha i z).mpr (inner_open hd had hs hp hz))
  · intro z hz
    exact outer_disk hd had ((shadow_iff hM ha i z).mp (ho hz))

theorem stronger_bounds {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ)
    {A : Set ℂ} (hi : captured M a i ⊆ A) (ho : A ⊆ shadow M a i) :
    M^2*(16+11*(gap M a/M))*Real.pi ≤ area A ∧
      area A ≤ M^2*(27-3*((a/M)^2-(a/M*Real.sin i)^2))*Real.pi := by
  obtain ⟨hd, had, _⟩ := parameters hM ha i
  obtain ⟨p, hp⟩ := prograde_exists (show (a/M)^2 ≤ 1 by
    linarith [sq_nonneg (gap M a/M)])
  obtain ⟨h1, h2⟩ := projected_bounds hM ha i hp hi ho
  refine ⟨le_trans ?_ h1, h2⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (innerSq_lower had hd hp) (sq_nonneg _)) Real.pi_pos.le

theorem area_bounds {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ)
    {A : Set ℂ} (hi : captured M a i ⊆ A) (ho : A ⊆ shadow M a i) :
    entropy M a/(4*Real.pi) ≤ area A/(27*Real.pi) ∧ area A/(27*Real.pi) ≤ M^2 := by
  rw [entropy_eq hM ha]
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  have hd1 : gap M a/M ≤ 1 := by nlinarith [sq_nonneg (a/M)]
  obtain ⟨p, hp⟩ := prograde_exists (show (a/M)^2 ≤ 1 by
    linarith [sq_nonneg (gap M a/M)])
  apply area_of_disks (b:=a/M*Real.sin i) hM hd
  · intro z hz
    apply hi
    rw [captured_iff hM ha]
    apply inner_open hd had hs hp
    linarith [innerSq_lower had hd hp]
  · intro z hz
    linarith [outer_disk hd had ((shadow_iff hM ha i z).mp (ho hz))]

/-- Physical mass and spin, arbitrary inclination, Euclidean impact area. -/
theorem shadow_area {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    entropy M a/(4*Real.pi) ≤ area (shadow M a i)/(27*Real.pi) ∧
      area (shadow M a i)/(27*Real.pi) ≤ M^2 :=
  area_bounds hM ha i (captured_subset M a i) (Set.Subset.refl _)

theorem capture_area {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    entropy M a/(4*Real.pi) ≤ area (captured M a i)/(27*Real.pi) ∧
      area (captured M a i)/(27*Real.pi) ≤ M^2 :=
  area_bounds hM ha i (Set.Subset.refl _) (captured_subset M a i)

end
end Kerr

#print axioms Kerr.screen_map
#print axioms Kerr.nonEscape_iff_disks
#print axioms Kerr.inner_closed
#print axioms Kerr.projected_bounds
#print axioms Kerr.stronger_bounds
#print axioms Kerr.area_bounds
#print axioms Kerr.shadow_area
#print axioms Kerr.capture_area

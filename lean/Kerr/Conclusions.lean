import Kerr.Body
import Kerr.Strict
import Kerr.Orbit
import Kerr.Geometry

/-! Endpoints of the formalization on the physical screen. -/
namespace Kerr
noncomputable section

theorem shadow_area_strict {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (hne : a ≠ 0)
    (i : ℝ) :
    entropy M a/(4*Real.pi) < area (shadow M a i)/(27*Real.pi) ∧
    area (shadow M a i)/(27*Real.pi) < M^2 := by
  refine ⟨strict_lower hM ha hne i, ?_⟩
  obtain ⟨z, hz, hmiss⟩ := missing_point hM ha hne i
  apply area_lt_mass_of_missing hM (shadow_closed hM ha i) _ hz hmiss
  intro w hw
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  linarith [outer_disk hd had ((shadow_iff hM ha i w).mp hw)]

theorem schwarzschild_area {M : ℝ} (hM : 0 < M) (i : ℝ) :
    entropy M 0/(4*Real.pi) = M^2 ∧ area (shadow M 0 i)/(27*Real.pi) = M^2 := by
  have ha : |(0 : ℝ)| ≤ M := by rw [abs_zero]; exact hM.le
  have he : entropy M 0/(4*Real.pi) = M^2 := by
    rw [entropy_eq hM ha, gap, sq (0 : ℝ), zero_mul, sub_zero, Real.sqrt_sq hM.le]
    field_simp
    ring
  obtain ⟨lo,hi⟩ := shadow_area hM ha i
  exact ⟨he, by linarith⟩

theorem equality_iff {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) :
    (entropy M a/(4*Real.pi) = area (shadow M a i)/(27*Real.pi) ↔ a = 0) ∧
    (area (shadow M a i)/(27*Real.pi) = M^2 ↔ a = 0) := by
  by_cases h : a = 0
  · subst a
    obtain ⟨hl,hu⟩ := schwarzschild_area hM i
    simp [hl,hu]
  · obtain ⟨hl,hu⟩ := shadow_area_strict hM ha h i
    simp [h,hl.ne,hu.ne]

theorem physical_boundary {M a : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (i : ℝ) (z : ℂ) :
    let j := a/M
    let d := gap M a/M
    let s := j*Real.sin i
    let x := z.re/M
    let y := z.im/M
    z ∈ frontier (shadow M a i) ↔
      (∃ r : ℝ, 1+d < r ∧ (r-1)*s*x = r^2*(r-3)+j^2*(r+1) ∧
        (r-1)^2*((x+s)^2+y^2) = 4*r^2*(r^2-2*r+j^2)) ∨
      (d = 0 ∧ s*x = -2 ∧ (x+s)^2+y^2 ≤ 4) := by
  dsimp only
  obtain ⟨hd, had, hs⟩ := parameters hM ha i
  rw [frontier, (shadow_closed hM ha i).closure_eq, interior_shadow_eq_captured hM ha i,
    Set.mem_sdiff, shadow_iff hM ha, captured_iff hM ha, orbit_critical_screen_iff hd had hs]
  rw [sub_add_cancel, show z.re/M-2*(a/M*Real.sin i)+3*(a/M*Real.sin i) =
    z.re/M+a/M*Real.sin i by ring]

end
end Kerr

#print axioms Kerr.shadow_area_strict
#print axioms Kerr.schwarzschild_area
#print axioms Kerr.equality_iff
#print axioms Kerr.physical_boundary

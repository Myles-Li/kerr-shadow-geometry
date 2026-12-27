import Kerr.Potential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Impact coordinates at infinity

Take M = E = 1. Identify angular covectors with tangent vectors using the round
metric. Here the product type is only a coordinate space. We give its Euclidean
pairing explicitly. In particular we never use a product norm for the metric.
The kinematic input is the outgoing separated radial and angular velocity law.
-/

open Real Filter Topology

namespace Kerr.Screen
noncomputable section

abbrev Vec := ℝ × ℝ × ℝ

def dot (v w : Vec) : ℝ := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2

def n (i j : ℝ) : Vec := (sin i * cos j, sin i * sin j, cos i)
def south (i j : ℝ) : Vec := (cos i * cos j, cos i * sin j, -sin i)
def east (j : ℝ) : Vec := (-sin j, cos j, 0)
def rot (m : Vec) : Vec := (-m.2.1, m.1, 0)

theorem inclination_deriv (i j : ℝ) :
    HasDerivAt (fun t => n t j) (south i j) i := by
  exact ((hasDerivAt_sin i).mul_const (cos j)).prodMk
    (((hasDerivAt_sin i).mul_const (sin j)).prodMk (hasDerivAt_cos i))

theorem azimuth_deriv (i j : ℝ) :
    HasDerivAt (fun t => n i t) (rot (n i j)) j := by
  simpa [n, rot] using ((hasDerivAt_cos j).const_mul (sin i)).prodMk
    (((hasDerivAt_sin j).const_mul (sin i)).prodMk (hasDerivAt_const j (cos i)))

theorem rot_n (i j : ℝ) : rot (n i j) = sin i • east j := by
  ext <;> simp [rot, n, east]

private theorem dot_comm (v w : Vec) : dot v w = dot w v := by
  unfold dot
  ring

private theorem dot_sub (u v w : Vec) : dot (u-v) w = dot u w - dot v w := by
  simp [dot]
  ring

private theorem dot_smul (t : ℝ) (v w : Vec) : dot (t • v) w = t * dot v w := by
  simp [dot]
  ring

private theorem dot_sub_right (u v w : Vec) : dot u (v-w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub, dot_comm v, dot_comm w]

private theorem dot_smul_right (t : ℝ) (v w : Vec) : dot v (t • w) = t * dot v w := by
  rw [dot_comm, dot_smul, dot_comm w]

private theorem east_east (j : ℝ) : dot (east j) (east j) = 1 := by
  simp [dot, east]
  linear_combination sin_sq_add_cos_sq j

private theorem south_south (i j : ℝ) : dot (south i j) (south i j) = 1 := by
  simp [dot, south]
  linear_combination cos i ^ 2 * sin_sq_add_cos_sq j + sin_sq_add_cos_sq i

private theorem east_south (i j : ℝ) : dot (east j) (south i j) = 0 := by
  simp [dot, east, south]
  ring

private theorem south_east (i j : ℝ) : dot (south i j) (east j) = 0 := by
  rw [dot_comm, east_south]

private theorem east_n (i j : ℝ) : dot (east j) (n i j) = 0 := by
  simp [dot, east, n]
  ring

private theorem south_n (i j : ℝ) : dot (south i j) (n i j) = 0 := by
  simp [dot, south, n]
  linear_combination cos i * sin i * sin_sq_add_cos_sq j

theorem round_frame (i j : ℝ) :
    dot (n i j) (n i j) = 1 ∧ dot (south i j) (south i j) = 1 ∧
    dot (east j) (east j) = 1 ∧ dot (east j) (south i j) = 0 ∧
    dot (south i j) (n i j) = 0 ∧ dot (east j) (n i j) = 0 := by
  refine ⟨?_, south_south i j, east_east j, east_south i j, south_n i j, east_n i j⟩
  simp [dot, n]
  linear_combination sin i ^ 2 * sin_sq_add_cos_sq j + sin_sq_add_cos_sq i

theorem frame_complete (i j : ℝ) (p : Vec) :
    dot p (n i j) • n i j + dot p (south i j) • south i j +
      dot p (east j) • east j = p := by
  rcases p with ⟨X, Y, Z⟩
  ext <;> simp [dot, n, south, east]
  · linear_combination (X*cos j + Y*sin j)*cos j * sin_sq_add_cos_sq i +
      X * sin_sq_add_cos_sq j
  · linear_combination (X*cos j + Y*sin j)*sin j * sin_sq_add_cos_sq i +
      Y * sin_sq_add_cos_sq j
  · linear_combination Z * sin_sq_add_cos_sq i

def initial (i j x y : ℝ) : Vec := y • south i j - x • east j
def readX (j : ℝ) (p : Vec) : ℝ := -dot p (east j)
def readY (i j : ℝ) (p : Vec) : ℝ := dot p (south i j)

theorem read_initial (i j x y : ℝ) :
    dot (initial i j x y) (n i j) = 0 ∧
    readX j (initial i j x y) = x ∧ readY i j (initial i j x y) = y := by
  simp [readX, readY, initial, dot_sub, dot_smul, south_n, east_n, south_south,
    east_south, south_east, east_east]

theorem reconstruct (i j : ℝ) (p : Vec) (ht : dot p (n i j) = 0) :
    initial i j (readX j p) (readY i j p) = p := by
  simpa [initial, readX, readY, ht] using frame_complete i j p

theorem angular_initial (i j x y : ℝ) :
    ∃! p : Vec, dot p (n i j) = 0 ∧ readX j p = x ∧ readY i j p = y := by
  refine ⟨initial i j x y, read_initial i j x y, ?_⟩
  rintro p ⟨hp, rfl, rfl⟩
  exact (reconstruct i j p hp).symm


/-- Angular momentum and separation constants for unit energy. -/
def xi (m p : Vec) : ℝ := dot p (rot m)
def carter (a : ℝ) (m p : Vec) : ℝ := dot (p - a • rot m) (p - a • rot m)
def eta (a : ℝ) (m p : Vec) : ℝ := carter a m p - (xi m p - a)^2

theorem initial_constants (a i j x y : ℝ) :
    xi (n i j) (initial i j x y) = -x * sin i ∧
    carter a (n i j) (initial i j x y) = (x + a*sin i)^2 + y^2 ∧
    eta a (n i j) (initial i j x y) = y^2 + (x^2-a^2)*cos i^2 := by
  have hξ : xi (n i j) (initial i j x y) = -x * sin i := by
    rw [xi, rot_n, dot_smul_right, initial, dot_sub, dot_smul, dot_smul, south_east, east_east]
    ring
  have hK : carter a (n i j) (initial i j x y) = (x + a*sin i)^2 + y^2 := by
    simp only [carter, initial, rot_n, dot_sub, dot_smul, dot_sub_right, dot_smul_right,
      south_south, east_south, south_east, east_east]
    ring
  refine ⟨hξ, hK, ?_⟩
  rw [eta, hK, hξ]
  linear_combination -(x^2-a^2) * sin_sq_add_cos_sq i

theorem pole (a i j : ℝ) (hi : sin i = 0) (p : Vec) :
    xi (n i j) p = 0 ∧ carter a (n i j) p = dot p p ∧
    eta a (n i j) p = dot p p - a^2 := by
  simp [xi, eta, carter, rot_n, hi, dot]

theorem pole_screen (a i j x y : ℝ) (hi : sin i = 0) :
    xi (n i j) (initial i j x y) = 0 ∧
    carter a (n i j) (initial i j x y) = x^2 + y^2 ∧
    eta a (n i j) (initial i j x y) = x^2 + y^2 - a^2 := by
  obtain ⟨hξ,hK,_⟩ := initial_constants a i j x y
  simp [eta, hξ, hK, hi]

/-- Radial polynomial in terms of angular data. -/
def radial (a L K r : ℝ) : ℝ := (r^2+a^2-a*L)^2 - delta a r * K

theorem radial_screen (a i j r : ℝ) (p : Vec) (hp : dot p (n i j) = 0) :
    radial a (xi (n i j) p) (carter a (n i j) p) r =
      potential a (a*sin i) (readX j p) (readY i j p) r := by
  obtain ⟨hξ, _, hη⟩ := initial_constants a i j (readX j p) (readY i j p)
  rw [reconstruct i j p hp] at hξ hη
  have hK : carter a (n i j) p = eta a (n i j) p + (xi (n i j) p - a)^2 :=
    (sub_add_cancel _ _).symm
  rw [radial, hK, hη, hξ]
  exact Kerr.screen_map a (readX j p) (readY i j p) i r

theorem initial_radial (a i j x y r : ℝ) :
    radial a (xi (n i j) (initial i j x y)) (carter a (n i j) (initial i j x y)) r =
      potential a (a*sin i) x y r := by
  obtain ⟨ht, hx, hy⟩ := read_initial i j x y
  rw [radial_screen a i j r _ ht, hx, hy]


/-! ## Reciprocal radius and the outgoing branch -/

def hbar (a L v : ℝ) : ℝ := 1 + (a^2-a*L)*v^2
def dbar (a v : ℝ) : ℝ := 1 - 2*v + a^2*v^2
def rbar (a L K v : ℝ) : ℝ := (hbar a L v)^2 - dbar a v * v^2 * K

theorem normalize (a L K r : ℝ) (hr : r ≠ 0) :
    hbar a L r⁻¹ = (r^2+a^2-a*L) / r^2 ∧
    dbar a r⁻¹ = delta a r / r^2 ∧
    rbar a L K r⁻¹ = ((r⁻¹)^2)^2 * radial a L K r := by
  unfold rbar hbar dbar radial delta
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem outgoing_rate (a L K r : ℝ) (hr : r ≠ 0) :
    √(rbar a L K r⁻¹) = √(radial a L K r) / r^2 := by
  rw [(normalize a L K r hr).2.2, sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _)]
  rw [div_eq_mul_inv, inv_pow, mul_comm]

theorem reciprocal_deriv (a L K t : ℝ) (r : ℝ → ℝ)
    (hr : r t ≠ 0) (hd : HasDerivAt r (√(radial a L K (r t))) t) :
    HasDerivAt (fun u => (r u)⁻¹) (-√(rbar a L K (r t)⁻¹)) t := by
  rw [outgoing_rate a L K _ hr, ← neg_div]
  exact hd.inv hr

variable {α : Type*} {l : Filter α} {v : α → ℝ}

theorem radial_limit (a L K : ℝ) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun t => rbar a L K (v t)) l (𝓝 1) := by
  have h : Continuous (rbar a L K) := by unfold rbar hbar dbar; fun_prop
  simpa [Function.comp_def, rbar, hbar, dbar] using (h.tendsto 0).comp hv

theorem ratio_limit (a L : ℝ) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun t => hbar a L (v t) / dbar a (v t)) l (𝓝 1) := by
  have h : Continuous (hbar a L) := by unfold hbar; fun_prop
  have d : Continuous (dbar a) := by unfold dbar; fun_prop
  simpa [Pi.div_def, Function.comp_def, hbar, dbar] using
    ((h.tendsto 0).comp hv).div ((d.tendsto 0).comp hv) (by simp [dbar])

theorem distant_rates (a L K : ℝ) :
    Tendsto (fun r => √(radial a L K r) / r^2) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => (r^2+a^2-a*L) / delta a r) atTop (𝓝 1) := by
  have hv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  constructor
  · have ht := (radial_limit a L K hv).sqrt
    rw [sqrt_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact outgoing_rate a L K r hr.ne'
  · apply (ratio_limit a L hv).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    obtain ⟨h,d,_⟩ := normalize a L K r hr.ne'
    rw [h, d, div_div_div_cancel_right₀ (pow_ne_zero 2 hr.ne')]

/-- At all sufficiently large radii a real outgoing null radial datum exists,
for arbitrary finite constants. -/
theorem outgoing_data (a L K : ℝ) :
    ∀ᶠ r : ℝ in atTop, 0 < delta a r ∧ 0 < radial a L K r ∧
      ∃ pr : ℝ, 0 < pr ∧ delta a r * pr = √(radial a L K r) ∧
        delta a r * pr^2 - (r^2+a^2-a*L)^2 / delta a r + K = 0 := by
  have hg := (distant_rates a L K).1.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (2 : ℝ), hg] with r hr hR
  have hd : 0 < delta a r := by unfold delta; nlinarith [sq_nonneg a]
  have hpos : 0 < √(radial a L K r) := by
    have hr2 : 0 < r^2 := by positivity
    exact (div_pos_iff_of_pos_right hr2).mp hR
  have hrad := sqrt_pos.mp hpos
  refine ⟨hd, hrad, √(radial a L K r) / delta a r, div_pos hpos hd, ?_, ?_⟩
  · exact mul_div_cancel₀ _ hd.ne'
  · rw [div_pow, sq_sqrt hrad.le]
    unfold radial
    field_simp
    ring


/-! ## Projecting the angular velocity onto the observer frame

Here v is reciprocal radius. For finite r, the scalar projection is
r² times the frame component of the angular velocity divided by the
outgoing radial velocity. Convergence is allowed in any moving frame with
the specified limit. At a pole the limiting frame must be chosen separately.
-/

def project (a L K v : ℝ) (m p e : Vec) : ℝ :=
  dot (p + (a * (hbar a L v / dbar a v - 1)) • rot m) e / √(rbar a L K v)

theorem project_finite (a L K r : ℝ) (hr : r ≠ 0) (m p e : Vec) :
    project a L K r⁻¹ m p e =
      r^2 * dot (p + (a * ((r^2+a^2-a*L) / delta a r - 1)) • rot m) e /
        √(radial a L K r) := by
  obtain ⟨h,d,_⟩ := normalize a L K r hr
  rw [project, h, d, div_div_div_cancel_right₀ (pow_ne_zero 2 hr),
    outgoing_rate a L K r hr, div_div_eq_mul_div, mul_comm]

theorem project_limit (a L K : ℝ) {m p e : α → Vec} {m₀ p₀ e₀ : Vec}
    (hv : Tendsto v l (𝓝 0)) (hm : Tendsto m l (𝓝 m₀))
    (hp : Tendsto p l (𝓝 p₀)) (he : Tendsto e l (𝓝 e₀)) :
    Tendsto (fun t => project a L K (v t) (m t) (p t) (e t)) l (𝓝 (dot p₀ e₀)) := by
  have hz : Tendsto (fun t => rot (m t)) l (𝓝 (rot m₀)) :=
    (show Continuous rot by unfold rot; fun_prop).continuousAt.tendsto.comp hm
  have hc : Tendsto (fun t => a * (hbar a L (v t) / dbar a (v t) - 1)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul ((ratio_limit a L hv).sub
      (tendsto_const_nhds (x := (1 : ℝ))))
  have hw : Tendsto (fun t => p t + (a * (hbar a L (v t) / dbar a (v t) - 1)) •
      rot (m t)) l (𝓝 p₀) := by simpa using hp.add (hc.smul hz)
  have hd := ((hw.fst_nhds.mul he.fst_nhds).add (hw.snd_nhds.fst_nhds.mul he.snd_nhds.fst_nhds)).add
    (hw.snd_nhds.snd_nhds.mul he.snd_nhds.snd_nhds)
  simpa [Pi.div_def, project, dot] using hd.div ((radial_limit a L K hv).sqrt)
    (by simp)

theorem screen_limit (a L K i j : ℝ) {m p eφ eθ : α → Vec} {p₀ : Vec}
    (hv : Tendsto v l (𝓝 0)) (hm : Tendsto m l (𝓝 (n i j)))
    (hp : Tendsto p l (𝓝 p₀)) (he : Tendsto eφ l (𝓝 (east j)))
    (hs : Tendsto eθ l (𝓝 (south i j))) :
    Tendsto (fun t => -project a L K (v t) (m t) (p t) (eφ t)) l (𝓝 (readX j p₀)) ∧
    Tendsto (fun t => project a L K (v t) (m t) (p t) (eθ t)) l (𝓝 (readY i j p₀)) :=
  ⟨(project_limit a L K hv hm hp he).neg, project_limit a L K hv hm hp hs⟩


/-- Apply conservation at finite points and uniqueness of limits. This does
not impose the impact-parameter identities on the input data. -/
theorem observed_constants [l.NeBot] (a L K i j x y : ℝ) {m p eφ eθ : α → Vec} {p₀ : Vec}
    (hv : Tendsto v l (𝓝 0)) (hm : Tendsto m l (𝓝 (n i j)))
    (hp : Tendsto p l (𝓝 p₀)) (he : Tendsto eφ l (𝓝 (east j)))
    (hs : Tendsto eθ l (𝓝 (south i j)))
    (ht : ∀ᶠ t in l, dot (p t) (m t) = 0)
    (hL : ∀ᶠ t in l, xi (m t) (p t) = L)
    (hK : ∀ᶠ t in l, carter a (m t) (p t) = K)
    (hx : Tendsto (fun t => -project a L K (v t) (m t) (p t) (eφ t)) l (𝓝 x))
    (hy : Tendsto (fun t => project a L K (v t) (m t) (p t) (eθ t)) l (𝓝 y)) :
    p₀ = initial i j x y ∧ L = -x * sin i ∧ K = (x+a*sin i)^2+y^2 ∧
    K - (L-a)^2 = y^2 + (x^2-a^2)*cos i^2 ∧
    ∀ r, radial a L K r = potential a (a*sin i) x y r := by
  have pass (f : Vec → Vec → ℝ) (hf : Continuous (fun z : Vec × Vec => f z.1 z.2))
      (c : ℝ) (hc : ∀ᶠ t in l, f (m t) (p t) = c) : f (n i j) p₀ = c := by
    have h : Tendsto (fun t => f (m t) (p t)) l (𝓝 (f (n i j) p₀)) :=
      (hf.tendsto _).comp (hm.prodMk_nhds hp)
    exact tendsto_nhds_unique (h.congr' (f₂ := fun _ => c) hc) tendsto_const_nhds
  have ht₀ := pass (fun q u => dot u q) (by unfold dot; fun_prop) 0 ht
  have hL₀ := pass xi (by unfold xi dot rot; fun_prop) L hL
  have hK₀ := pass (carter a) (by unfold carter dot rot; fun_prop) K hK
  obtain ⟨h₁,h₂⟩ := screen_limit a L K i j hv hm hp he hs
  have h₀ : initial i j x y = p₀ := by
    rw [tendsto_nhds_unique hx h₁, tendsto_nhds_unique hy h₂]
    exact reconstruct i j p₀ ht₀
  rw [← hL₀, ← hK₀, ← h₀]
  obtain ⟨hξ,hk,hη⟩ := initial_constants a i j x y
  exact ⟨rfl, hξ, hk, hη, initial_radial a i j x y⟩

end
end Kerr.Screen

#print axioms Kerr.Screen.inclination_deriv
#print axioms Kerr.Screen.azimuth_deriv
#print axioms Kerr.Screen.round_frame
#print axioms Kerr.Screen.angular_initial
#print axioms Kerr.Screen.initial_constants
#print axioms Kerr.Screen.pole
#print axioms Kerr.Screen.pole_screen
#print axioms Kerr.Screen.radial_screen
#print axioms Kerr.Screen.reciprocal_deriv
#print axioms Kerr.Screen.distant_rates
#print axioms Kerr.Screen.outgoing_data
#print axioms Kerr.Screen.project_finite
#print axioms Kerr.Screen.screen_limit
#print axioms Kerr.Screen.observed_constants

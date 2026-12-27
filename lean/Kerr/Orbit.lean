import Kerr.Radial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
The dimensionless Kerr quartic on the real impact plane, including the axis.
Here x = u + 2s and s = a sin(i) may have either sign. The classification
below uses the actual derivative of the radial polynomial at fixed screen
data. It starts after separation of the null geodesic equations.
-/
namespace Kerr
noncomputable section

def orbitDelta (a r : ℝ) : ℝ := r^2 - 2*r + a^2

def orbitH (a s u r : ℝ) : ℝ := r^2 + a^2 + 2*s^2 + s*u

def orbitR (a s u y r : ℝ) : ℝ :=
  orbitH a s u r ^ 2 - orbitDelta a r * rho s u y ^ 2

def orbitDoubleRoot (a s u y q : ℝ) : Prop :=
  orbitR a s u y q = 0 ∧ deriv (orbitR a s u y) q = 0

/-- The Carter quartic with xi = -x sin(i), eta = y² + (x² - a²) cos²(i).
The sine is an input, so no division by it is required at a pole. -/
theorem orbitR_screen (a v x y r : ℝ) :
    orbitR a (a*v) (x-2*(a*v)) y r =
    (r^2+a^2-a*(-x*v))^2 -
      (r^2-2*r+a^2)*(y^2+(x^2-a^2)*(1-v^2)+(-x*v-a)^2) := by
  unfold orbitR orbitH orbitDelta
  rw [rho_sq]
  ring

theorem orbitR_deriv (a s u y q : ℝ) :
    deriv (orbitR a s u y) q =
      4*q*orbitH a s u q - 2*(q-1)*rho s u y ^ 2 := by
  have hid : HasDerivAt (fun r : ℝ => r) 1 q := hasDerivAt_id q
  have hH : HasDerivAt (orbitH a s u) (2*q) q := by
    convert! ((((hid.fun_pow 2).add_const (a^2)).add_const
      (2*s^2)).add_const (s*u)) using 1
    norm_num
  have hD : HasDerivAt (orbitDelta a) (2*q-2) q := by
    convert! (((hid.fun_pow 2).sub (hid.const_mul 2)).add_const (a^2)) using 1
    norm_num
  have h := ((hH.fun_pow 2).sub (hD.mul_const (rho s u y ^ 2))).deriv
  exact h.trans (by norm_num; ring)

private theorem delta_exterior {a d r : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hr : 1+d ≤ r) : 0 ≤ orbitDelta a r := by
  unfold orbitDelta
  nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]

private theorem delta_strict {a d r : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hr : 1+d < r) : 0 < orbitDelta a r := by
  unfold orbitDelta
  nlinarith [mul_pos (show 0 < r-1-d by linarith) (show 0 < r-1+d by linarith)]

private theorem H_pos_of_rho_zero {a s u y r : ℝ} (hs : s^2 ≤ a^2)
    (hr : 1 ≤ r) (hz : rho s u y = 0) : 0 < orbitH a s u r := by
  have h := rho_sq s u y
  rw [hz] at h
  have hzero : u+3*s = 0 := by nlinarith [sq_nonneg y]
  unfold orbitH
  nlinarith [congrArg (fun z : ℝ => s*z) hzero]

theorem orbitR_factor {a s u y r : ℝ} (hD : 0 ≤ orbitDelta a r) :
    orbitR a s u y r = radial a s u y r *
      (orbitH a s u r + Real.sqrt (orbitDelta a r)*rho s u y) := by
  change orbitH a s u r ^ 2 - orbitDelta a r * rho s u y ^ 2 =
    (orbitH a s u r - Real.sqrt (orbitDelta a r)*rho s u y) * _
  linear_combination (rho s u y ^ 2) * Real.sq_sqrt hD

/-- Positivity of H on the whole exterior cannot be inferred from one
squared inequality at one radius. A negative value would force H to
vanish at a larger radius, where the quartic would be strictly negative. -/
private theorem H_nonneg_of_quartic {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (h : ∀ r, 1+d ≤ r → 0 ≤ orbitR a s u y r) (r : ℝ) (hr : 1+d ≤ r) :
    0 ≤ orbitH a s u r := by
  by_contra! hn
  let t := Real.sqrt (r^2 - orbitH a s u r)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = r^2 - orbitH a s u r :=
    Real.sq_sqrt (by linarith [sq_nonneg r])
  have hrt : r < t := by nlinarith
  have hD := delta_strict hd had (hr.trans_lt hrt)
  have hH : orbitH a s u t = 0 := by unfold orbitH at *; linarith
  have hp : rho s u y ≠ 0 := by
    intro hz
    exact (H_pos_of_rho_zero hs (by linarith : 1 ≤ r) hz).not_ge hn.le
  have hR := h t (hr.trans hrt.le)
  unfold orbitR at hR
  rw [hH] at hR
  linarith [mul_pos hD (sq_pos_of_ne_zero hp)]

theorem nonEscape_iff_orbitR {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) :
    NonEscape a d s u y ↔ ∀ r, 1+d ≤ r → 0 ≤ orbitR a s u y r := by
  have key (r : ℝ) (hr : 1+d ≤ r) :
      orbitR a s u y r = orbitH a s u r ^ 2 -
      (Real.sqrt (orbitDelta a r)*rho s u y)^2 := by
    rw [orbitR, mul_pow, Real.sq_sqrt (delta_exterior hd had hr)]
  have hb (r : ℝ) : 0 ≤ Real.sqrt (orbitDelta a r)*rho s u y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · intro h r hr
    rw [key r hr, sub_nonneg]
    exact pow_le_pow_left₀ (hb _) (sub_nonneg.mp (h r hr)) 2
  · intro h r hr
    have hR := h r hr
    rw [key r hr, sub_nonneg] at hR
    exact sub_nonneg.mpr ((sq_le_sq₀ (hb _) (H_nonneg_of_quartic hd had hs h r hr)).mp hR)

theorem capture_iff_orbitR {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) :
    Capture a d s u y ↔ ∀ r, 1+d ≤ r → 0 < orbitR a s u y r := by
  constructor
  · intro h r hr
    rw [orbitR_factor (delta_exterior hd had hr)]
    have hf := h r hr
    apply mul_pos hf
    change 0 < orbitH a s u r - Real.sqrt (orbitDelta a r)*rho s u y at hf
    linarith [mul_nonneg (Real.sqrt_nonneg (orbitDelta a r))
      (show 0 ≤ rho s u y from Real.sqrt_nonneg _)]
  · intro h r hr
    have hc : NonEscape a d s u y :=
      (nonEscape_iff_orbitR hd had hs).mpr fun t ht => (h t ht).le
    apply lt_of_le_of_ne (hc r hr)
    intro hz
    have hp := h r hr
    rw [orbitR_factor (delta_exterior hd had hr), ← hz, zero_mul] at hp
    exact lt_irrefl _ hp

/-- Vieta factorization valid at every double root of the real quartic. -/
theorem orbit_double_factor {a s u y q : ℝ} (hq : orbitDoubleRoot a s u y q) (r : ℝ) :
    orbitR a s u y r = (r-q)^2 *
      ((r+q)^2 + 2*orbitH a s u q - rho s u y ^ 2) := by
  obtain ⟨h0,h1⟩ := hq
  rw [orbitR_deriv] at h1
  unfold orbitR orbitDelta orbitH at *
  linear_combination h0 + (r-q) * h1

private theorem orbit_root_equations {a s u y q : ℝ} (hs : s^2 ≤ a^2)
    (h1q : 1 < q) (hq : orbitDoubleRoot a s u y q) :
    (q-1)*orbitH a s u q = 2*q*orbitDelta a q ∧
    (q-1)^2 * rho s u y ^ 2 = 4*q^2*orbitDelta a q := by
  obtain ⟨h0,h1⟩ := hq
  rw [orbitR_deriv] at h1
  unfold orbitR at h0
  have hh : orbitH a s u q ≠ 0 := by
    intro hz
    have hρ : rho s u y = 0 := by
      by_contra hn
      rw [hz] at h1
      linarith [mul_pos (show 0 < q-1 by linarith) (sq_pos_of_ne_zero hn)]
    exact (H_pos_of_rho_zero hs h1q.le hρ).ne' hz
  have he : (q-1)*orbitH a s u q = 2*q*orbitDelta a q := by
    apply mul_left_cancel₀ hh
    linear_combination (q-1) * h0 - (orbitDelta a q/2) * h1
  refine ⟨he, ?_⟩
  linear_combination 2*q * he - ((q-1)/2) * h1

/-- The exterior double-root equations in real screen coordinates.
Clearing denominators retains Schwarzschild and polar data. The second
equation both fixes the visible heights and rules out imaginary heights. -/
theorem orbit_double_iff_screen {a s u y q : ℝ} (hs : s^2 ≤ a^2) (h1q : 1 < q) :
    orbitDoubleRoot a s u y q ↔
      (q-1)*s*(u+2*s) = q^2*(q-3)+a^2*(q+1) ∧
      (q-1)^2*((u+3*s)^2+y^2) = 4*q^2*(q^2-2*q+a^2) := by
  rw [← rho_sq]
  constructor
  · intro hq
    obtain ⟨he,hk⟩ := orbit_root_equations hs h1q hq
    refine ⟨?_,hk⟩
    unfold orbitH orbitDelta at he
    linarith
  · rintro ⟨hx,hk⟩
    have he : (q-1)*orbitH a s u q = 2*q*orbitDelta a q := by
      unfold orbitH orbitDelta
      linarith
    have ht : q-1 ≠ 0 := by linarith
    change (q-1)^2*rho s u y ^ 2 = 4*q^2*orbitDelta a q at hk
    constructor
    · unfold orbitR
      apply mul_left_cancel₀ (pow_ne_zero 2 ht)
      linear_combination ((q-1)*orbitH a s u q+2*q*orbitDelta a q) * he -
        orbitDelta a q * hk
    · rw [orbitR_deriv]
      apply mul_left_cancel₀ ht
      linear_combination 4*q * he - 2 * hk

/-- A double root outside the outer horizon is never hidden behind an
additional turning point. The cofactor stays positive on the whole exterior. -/
theorem orbit_no_barrier {a d s u y q : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hq : 1+d < q) (hroot : orbitDoubleRoot a s u y q)
    (r : ℝ) (hr : 1+d ≤ r) :
    (r-q)^2 * (q-1)^2 ≤ orbitR a s u y r := by
  obtain ⟨he,hk⟩ := orbit_root_equations hs (by linarith) hroot
  have hcoef : rho s u y ^ 2 - 2*orbitH a s u q ≤ 4*q := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < q-1 by linarith))
    have hD : orbitDelta a q ≤ (q-1)^2 := by
      unfold orbitDelta
      nlinarith [sq_nonneg d]
    calc
      _ = 4*q*orbitDelta a q := by linear_combination hk - 2*(q-1) * he
      _ ≤ 4*q*(q-1)^2 := mul_le_mul_of_nonneg_left hD (by linarith)
      _ = _ := by ring
  rw [orbit_double_factor hroot]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r+1+2*q by linarith)]

theorem orbit_exterior_critical {a d s u y q : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2)
    (hq : 1+d < q) (hroot : orbitDoubleRoot a s u y q) :
    (NonEscape a d s u y ∧ ¬ Capture a d s u y) ∧
    ∀ r, 1+d ≤ r → r ≠ q → 0 < orbitR a s u y r := by
  have hn (r : ℝ) (hr : 1+d ≤ r) :=
    orbit_no_barrier hd had hs hq hroot r hr
  refine ⟨⟨(nonEscape_iff_orbitR hd had hs).mpr fun r hr =>
    le_trans (by positivity) (hn r hr), ?_⟩, ?_⟩
  · intro hc
    exact ((capture_iff_orbitR hd had hs).mp hc q hq.le).ne' hroot.1
  · intro r hr hne
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (sq_pos_of_pos (by linarith))) (hn r hr)

private theorem orbit_right_nonneg {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ g 0 := by
  have hcl : closure (Set.Ioi (0 : ℝ)) ⊆ {t | 0 ≤ g t} :=
    closure_minimal (fun t ht => h t ht) (isClosed_le continuous_const hc)
  exact @hcl 0 (by rw [closure_Ioi]; exact (le_rfl : (0 : ℝ) ≤ 0))

private theorem orbit_shift {a d s u y : ℝ} (had : a^2+d^2 = 1)
    (hH : orbitH a s u (1+d) = 0) (t : ℝ) :
    orbitR a s u y (1+d+t) =
    t*(t*(2*(1+d)+t)^2 - (2*d+t)*rho s u y ^ 2) := by
  have hH' : orbitH a s u (1+d+t) = t*(2*(1+d)+t) := by
    unfold orbitH at *
    linarith
  have hD : orbitDelta a (1+d+t) = t*(2*d+t) := by unfold orbitDelta; linarith
  rw [orbitR, hH', hD]
  ring

/-- The full extremal horizon polynomial. The order at r = 1 is exactly
two for rho² < 4 and exactly three at the endpoints rho² = 4. -/
theorem orbit_extremal_factor {a s u : ℝ} (ha : a^2 = 1)
    (hx : s*(u+2*s) = -2) (y r : ℝ) :
    orbitR a s u y r = (r-1)^2 * ((r+1)^2 - ((u+3*s)^2+y^2)) := by
  have hH : orbitH a s u r = r^2-1 := by unfold orbitH; linarith
  rw [orbitR, hH, orbitDelta, ha, rho_sq]
  ring

/-- Exact characterization of the horizon contribution, including both
ends of the segment. There is no such point for subextremal spin. -/
theorem orbit_horizon_iff {a d s u y : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) :
    (NonEscape a d s u y ∧ orbitR a s u y (1+d) = 0) ↔
      d = 0 ∧ s*(u+2*s) = -2 ∧ (u+3*s)^2 + y^2 ≤ 4 := by
  constructor
  · rintro ⟨hc,h0⟩
    have hD : orbitDelta a (1+d) = 0 := by unfold orbitDelta; linarith
    have hH : orbitH a s u (1+d) = 0 := by
      rw [orbitR,hD,zero_mul,sub_zero] at h0
      exact sq_eq_zero_iff.mp h0
    have hρ : 0 < rho s u y ^ 2 := by
      apply sq_pos_of_ne_zero
      exact fun hz => (H_pos_of_rho_zero hs (by linarith : 1 ≤ 1+d) hz).ne' hH
    have hpoly := (nonEscape_iff_orbitR hd had hs).mp hc
    have hp (t : ℝ) (ht : 0 < t) :
        0 ≤ t*(2*(1+d)+t)^2 - (2*d+t)*rho s u y ^ 2 := by
      have h := hpoly (1+d+t) (by linarith)
      rw [orbit_shift had hH] at h
      exact nonneg_of_mul_nonneg_right h ht
    have hlim := orbit_right_nonneg
      (g:=fun t => t*(2*(1+d)+t)^2 - (2*d+t)*rho s u y ^ 2)
      ((continuous_id.mul ((continuous_const.add continuous_id).pow 2)).sub
        ((continuous_const.add continuous_id).mul continuous_const)) hp
    have he : d = 0 := by
      by_contra hne
      linarith [mul_pos (hd.lt_of_ne (Ne.symm hne)) hρ]
    subst d
    refine ⟨rfl, ?_, ?_⟩
    · unfold orbitH at hH
      linarith
    · have hgp (t : ℝ) (ht : 0 < t) : 0 ≤ (2+t)^2 - rho s u y ^ 2 := by
        apply nonneg_of_mul_nonneg_right _ ht
        linarith [hp t ht]
      have hk := orbit_right_nonneg
        (g:=fun t => (2+t)^2 - rho s u y ^ 2)
        (((continuous_const.add continuous_id).pow 2).sub continuous_const) hgp
      rw [← rho_sq]
      linarith
  · rintro ⟨rfl,hx,hk⟩
    have ha : a^2 = 1 := by linarith
    constructor
    · apply (nonEscape_iff_orbitR hd had hs).mpr
      intro r hr
      rw [orbit_extremal_factor ha hx]
      exact mul_nonneg (sq_nonneg _) (by nlinarith)
    · rw [orbit_extremal_factor ha hx]
      ring

/-- In unshifted coordinates x = u + 2s the extremal screen segment
is x = -2/s, y² ≤ 8-s²-4/s². The explicit s ≠ 0 excludes the poles. -/
theorem orbit_extremal_line {a s x y : ℝ} (ha : a^2 = 1) (hs : s^2 ≤ 1) :
    (NonEscape a 0 s (x-2*s) y ∧ orbitR a s (x-2*s) y 1 = 0) ↔
      s ≠ 0 ∧ x = -2/s ∧ y^2 ≤ 8-s^2-4/s^2 := by
  have hh := orbit_horizon_iff (a:=a) (d:=0) (s:=s) (u:=x-2*s) (y:=y)
    le_rfl (by linarith) (by linarith)
  rw [add_zero, sub_add_cancel, and_iff_right rfl] at hh
  rw [hh]
  have hw (hn : s ≠ 0) : (-2/s-2*s+3*s)^2 = 4/s^2-4+s^2 := by
    field_simp
    ring
  constructor
  · rintro ⟨hx,hk⟩
    have hn : s ≠ 0 := by intro hz; rw [hz] at hx; linarith
    have he : x = -2/s := (eq_div_iff hn).mpr (by linarith)
    refine ⟨hn,he,?_⟩
    rw [he, hw hn] at hk
    linarith
  · rintro ⟨hn,rfl,hk⟩
    constructor
    · field_simp
    · rw [hw hn]
      linarith

private theorem horizon_width_nonneg_iff {s : ℝ} (hs : s^2 ≤ 1) :
    (s ≠ 0 ∧ 0 ≤ 8-s^2-4/s^2) ↔ Real.sqrt 3 - 1 ≤ |s| := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hz : s = 0
  · rw [hz, abs_zero]
    constructor
    · intro h
      exact (h.1 rfl).elim
    · intro h
      nlinarith [Real.sqrt_nonneg 3]
  rw [and_iff_right hz]
  have h1 : Real.sqrt 3 - 1 ≤ |s| ↔ 2-s^2 ≤ 2*|s| := by
    rw [sub_le_iff_le_add, ← sq_le_sq₀ (Real.sqrt_nonneg 3) (by positivity : 0 ≤ |s|+1)]
    constructor <;> intro h <;> linarith [sq_abs s]
  rw [h1, ← sq_le_sq₀ (by linarith : 0 ≤ 2-s^2) (by positivity : 0 ≤ 2*|s|),
    mul_pow, sq_abs]
  rw [sub_nonneg, div_le_iff₀ (sq_pos_of_ne_zero hz)]
  constructor <;> intro h <;> linarith

/-- A visible horizon point exists exactly at and above the NHEKline
threshold. The absolute value also covers signed spins. -/
theorem orbit_extremal_visible_iff {a s : ℝ} (ha : a^2 = 1) (hs : s^2 ≤ 1) :
    (∃ x y, NonEscape a 0 s (x-2*s) y ∧ orbitR a s (x-2*s) y 1 = 0) ↔
      Real.sqrt 3 - 1 ≤ |s| := by
  rw [← horizon_width_nonneg_iff hs]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hn,_,hk⟩ := (orbit_extremal_line ha hs).mp h
    exact ⟨hn,(sq_nonneg _).trans hk⟩
  · rintro ⟨hn,hk⟩
    exact ⟨-2/s,0,(orbit_extremal_line ha hs).mpr ⟨hn,rfl,by linarith⟩⟩

/-- Exhaustion of the critical set, with no postulate about visible
branches. Every nonescaping real ray that fails strict capture either
has a double root in the exterior or is on the extremal horizon segment. -/
theorem orbit_critical_iff {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) :
    (NonEscape a d s u y ∧ ¬ Capture a d s u y) ↔
      (∃ q, 1+d < q ∧ orbitDoubleRoot a s u y q) ∨
      (d = 0 ∧ s*(u+2*s) = -2 ∧ (u+3*s)^2 + y^2 ≤ 4) := by
  constructor
  · rintro ⟨hc,hn⟩
    have hR := (nonEscape_iff_orbitR hd had hs).mp hc
    rw [capture_iff_orbitR hd had hs] at hn
    push Not at hn
    obtain ⟨q,hq,hl⟩ := hn
    have hz : orbitR a s u y q = 0 := le_antisymm hl (hR q hq)
    rcases hq.eq_or_lt with he|he
    · subst q
      exact Or.inr ((orbit_horizon_iff hd had hs).mp ⟨hc,hz⟩)
    · have hm : IsLocalMin (orbitR a s u y) q := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds he) ?_
        intro r hr
        exact hz.le.trans (hR r (le_of_lt hr))
      exact Or.inl ⟨q,he,hz,hm.deriv_eq_zero⟩
  · rintro (⟨q,hq,hroot⟩ | hh)
    · exact (orbit_exterior_critical hd had hs hq hroot).1
    · obtain ⟨hc,h0⟩ := (orbit_horizon_iff hd had hs).mpr hh
      exact ⟨hc,fun h => ((capture_iff_orbitR hd had hs).mp h _ le_rfl).ne' h0⟩

/-- A direct screen test valid even on the axis and at zero spin. -/
theorem orbit_critical_screen_iff {a d s u y : ℝ} (hd : 0 ≤ d)
    (had : a^2+d^2 = 1) (hs : s^2 ≤ a^2) :
    (NonEscape a d s u y ∧ ¬ Capture a d s u y) ↔
      (∃ q, 1+d < q ∧ (q-1)*s*(u+2*s) = q^2*(q-3)+a^2*(q+1) ∧
        (q-1)^2*((u+3*s)^2+y^2) = 4*q^2*(q^2-2*q+a^2)) ∨
      (d = 0 ∧ s*(u+2*s) = -2 ∧ (u+3*s)^2 + y^2 ≤ 4) := by
  rw [orbit_critical_iff hd had hs]
  refine or_congr ?_ Iff.rfl
  exact exists_congr fun q => and_congr_right fun hq =>
    orbit_double_iff_screen hs (by linarith)

/-- Real-screen visibility of any exterior photon radius, including s = 0.
The inequality is the usual y² test with denominators cleared. -/
theorem orbit_visible_iff {a d s q : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hq : 1+d < q) :
    (∃ u y, orbitDoubleRoot a s u y q) ↔
      (q^2*(q-3)+a^2*(q+1)+(q-1)*s^2)^2 ≤
        4*q^2*(q^2-2*q+a^2)*s^2 := by
  have hq1 : 1 < q := by linarith
  have hqn : q-1 ≠ 0 := by linarith
  let J := q^2*(q-3)+a^2*(q+1)
  let V := 4*q^2*(q^2-2*q+a^2)
  change _ ↔ (J+(q-1)*s^2)^2 ≤ V*s^2
  constructor
  · rintro ⟨u,y,h⟩
    obtain ⟨hx,hy⟩ := (orbit_double_iff_screen hs hq1).mp h
    have he : J+(q-1)*s^2 = (q-1)*s*(u+3*s) := by unfold J; linarith
    change (q-1)^2*((u+3*s)^2+y^2) = V at hy
    rw [he, ← hy]
    nlinarith only [sq_nonneg ((q-1)*s*y)]
  · intro hv
    by_cases hz : s = 0
    · have hJ : J = 0 := by rw [hz] at hv; nlinarith
      have hV : 0 ≤ V :=
        mul_nonneg (by positivity) (delta_strict hd had hq).le
      refine ⟨0, Real.sqrt V / (q-1), (orbit_double_iff_screen hs hq1).mpr ?_⟩
      change (q-1)*s*(0+2*s) = J ∧ (q-1)^2*((0+3*s)^2+(Real.sqrt V/(q-1))^2) = V
      rw [hz, hJ, div_pow, Real.sq_sqrt hV]
      constructor
      · ring
      · field_simp
        ring
    · let u := J/((q-1)*s)-2*s
      have hx : (q-1)*s*(u+2*s) = J := by
        unfold u
        rw [sub_add_cancel, mul_div_cancel₀ _ (mul_ne_zero hqn hz)]
      have he : J+(q-1)*s^2 = (q-1)*s*(u+3*s) := by linarith
      have hnn : 0 ≤ V/(q-1)^2 - (u+3*s)^2 := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (sq_pos_of_ne_zero hqn)).mpr
        apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
        rw [he] at hv
        linarith
      refine ⟨u,Real.sqrt (V/(q-1)^2 - (u+3*s)^2),
        (orbit_double_iff_screen hs hq1).mpr ⟨hx,?_⟩⟩
      rw [Real.sq_sqrt hnn, add_sub_cancel, mul_div_cancel₀ _ (pow_ne_zero 2 hqn)]

/-- The critical inclination gives a single horizon point. -/
theorem orbit_extremal_threshold {a s x y : ℝ} (ha : a^2 = 1) (hs : s^2 ≤ 1)
    (he : |s| = Real.sqrt 3 - 1) :
    (NonEscape a 0 s (x-2*s) y ∧ orbitR a s (x-2*s) y 1 = 0) ↔
      x = -2/s ∧ y = 0 := by
  have hn := ((horizon_width_nonneg_iff hs).mpr he.ge).1
  have h : 2-s^2 = 2*|s| := by
    have h3 : (|s|+1)^2 = 3 := by
      rw [he, sub_add_cancel, Real.sq_sqrt (by norm_num)]
    linarith [sq_abs s]
  have hw : 8-s^2-4/s^2 = 0 := by
    have h2 := congrArg (fun t : ℝ => t^2) h
    rw [mul_pow, sq_abs] at h2
    rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hn)]
    linarith
  rw [orbit_extremal_line ha hs, hw, and_iff_right hn]
  exact and_congr_right fun _ => ⟨fun hk => sq_eq_zero_iff.mp
    (le_antisymm hk (sq_nonneg _)),fun hy => by rw [hy]; norm_num⟩

/-- Removing the exterior check gives a false positive at x = -2, y = 2. -/
theorem orbit_spurious_example :
    orbitDoubleRoot 1 1 (-4) 2 1 ∧ ¬ NonEscape 1 0 1 (-4) 2 := by
  constructor
  · rw [orbitDoubleRoot, orbitR_deriv, orbitR, rho_sq]
    norm_num [orbitH, orbitDelta]
  · intro h
    have hR := (nonEscape_iff_orbitR (by norm_num : (0:ℝ) ≤ 0)
      (by norm_num) (by norm_num)).mp h (6/5) (by norm_num)
    rw [orbitR, rho_sq] at hR
    norm_num [orbitH, orbitDelta] at hR

/-- Twice the direction cosine about (-s,0), multiplied by s. The formula
extends to s = 0 where the polar radius is characterized by its zero. -/
def orbitAngle (a s q : ℝ) : ℝ :=
  2*Real.sqrt (orbitDelta a q) -
    ((q-1)/Real.sqrt (orbitDelta a q))*(q+(a^2-s^2)/q)

/-- A direct finite-difference proof of the sweep of the exterior arc. -/
theorem orbit_angle_strict {a d s : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) : StrictMonoOn (orbitAngle a s) (Set.Ioi (1+d)) := by
  intro p hp q hq hpq
  change 1+d < p at hp
  change 1+d < q at hq
  let w := Real.sqrt (orbitDelta a p)
  let z := Real.sqrt (orbitDelta a q)
  let k := a^2-s^2
  have hw : 0 < w := Real.sqrt_pos.mpr (delta_strict hd had hp)
  have hz : 0 < z := Real.sqrt_pos.mpr (delta_strict hd had hq)
  have hw2 : w^2 = (p-1)^2 - d^2 := by
    rw [show w^2 = orbitDelta a p from Real.sq_sqrt (delta_strict hd had hp).le]
    unfold orbitDelta
    linarith
  have hz2 : z^2 = (q-1)^2 - d^2 := by
    rw [show z^2 = orbitDelta a q from Real.sq_sqrt (delta_strict hd had hq).le]
    unfold orbitDelta
    linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hratio : (q-1)/z ≤ (p-1)/w := by
    rw [div_le_div_iff₀ hz hw, ← sq_le_sq₀ (by positivity : 0 ≤ (q-1)*w)
      (by positivity : 0 ≤ (p-1)*z), mul_pow, mul_pow, hw2, hz2]
    have ht : (p-1)^2 ≤ (q-1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg d)]
  have hstep : (q-1)/z*(q-p) < 2*(z-w) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hz]
    linarith [sq_nonneg (z-w), mul_pos (sub_pos.mpr hpq) hp1]
  have hk : 0 ≤ k := sub_nonneg.mpr hs
  have hp0 : 0 < p := by linarith
  have hδ := div_le_div_of_nonneg_left hk hp0 hpq.le
  have ht := mul_le_mul_of_nonneg_left hδ (div_pos hq1 hz).le
  have hb := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ p+k/p)
  change 2*w-(p-1)/w*(p+k/p) < 2*z-(q-1)/z*(q+k/q)
  linarith only [hstep, ht, hb]

theorem orbit_visible_angle_iff {a d s q : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hq : 1+d < q) :
    (∃ u y, orbitDoubleRoot a s u y q) ↔ |orbitAngle a s q| ≤ 2*|s| := by
  let w := Real.sqrt (orbitDelta a q)
  have hw : 0 < w := Real.sqrt_pos.mpr (delta_strict hd had hq)
  have hw2 : w^2 = q^2-2*q+a^2 := Real.sq_sqrt (delta_strict hd had hq).le
  have hq0 : 0 < q := by linarith
  have he : orbitAngle a s q * (q*w) = q^2*(q-3)+a^2*(q+1)+(q-1)*s^2 := by
    change (2*w-(q-1)/w*(q+(a^2-s^2)/q))*(q*w) = _
    field_simp
    linear_combination 2*q * hw2
  have hr : 4*q^2*(q^2-2*q+a^2)*s^2 = (2*|s|)^2*(q*w)^2 := by
    rw [mul_pow, sq_abs, mul_pow, hw2]
    ring
  rw [orbit_visible_iff hd had hs hq, ← he, hr, mul_pow,
    mul_le_mul_iff_left₀ (sq_pos_of_pos (mul_pos hq0 hw)),
    ← sq_le_sq₀ (abs_nonneg (orbitAngle a s q)) (by positivity : 0 ≤ 2*|s|),
    sq_abs]

/-- Real screen data exist at every intermediate radius between two
visible exterior radii. In particular there is no gap to bridge by hand. -/
theorem orbit_visible_interval {a d s p q r : ℝ} (hd : 0 ≤ d) (had : a^2+d^2 = 1)
    (hs : s^2 ≤ a^2) (hp : 1+d < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h1 : ∃ u y, orbitDoubleRoot a s u y p)
    (h2 : ∃ u y, orbitDoubleRoot a s u y r) :
    ∃ u y, orbitDoubleRoot a s u y q := by
  have hq := hp.trans_le hpq
  have hr := hq.trans_le hqr
  have hm := (orbit_angle_strict hd had hs).monotoneOn
  have hl := (abs_le.mp ((orbit_visible_angle_iff hd had hs hp).mp h1)).1
  have hu := (abs_le.mp ((orbit_visible_angle_iff hd had hs hr).mp h2)).2
  exact (orbit_visible_angle_iff hd had hs hq).mpr (abs_le.mpr
    ⟨hl.trans (hm hp hq hpq), (hm hq hr hqr).trans hu⟩)

end
end Kerr

#print axioms Kerr.orbitR_screen
#print axioms Kerr.orbitR_deriv
#print axioms Kerr.orbitR_factor
#print axioms Kerr.nonEscape_iff_orbitR
#print axioms Kerr.capture_iff_orbitR
#print axioms Kerr.orbit_double_factor
#print axioms Kerr.orbit_double_iff_screen
#print axioms Kerr.orbit_no_barrier
#print axioms Kerr.orbit_exterior_critical
#print axioms Kerr.orbit_extremal_factor
#print axioms Kerr.orbit_horizon_iff
#print axioms Kerr.orbit_extremal_line
#print axioms Kerr.orbit_extremal_visible_iff
#print axioms Kerr.orbit_critical_iff
#print axioms Kerr.orbit_critical_screen_iff
#print axioms Kerr.orbit_visible_iff
#print axioms Kerr.orbit_extremal_threshold
#print axioms Kerr.orbit_spurious_example
#print axioms Kerr.orbit_angle_strict
#print axioms Kerr.orbit_visible_angle_iff
#print axioms Kerr.orbit_visible_interval

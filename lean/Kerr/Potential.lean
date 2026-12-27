import Kerr.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! This file starts from the usual separated radial polynomial on the
untranslated screen. No impact-parameter positivity assumption is needed. -/
namespace Kerr
noncomputable section

def delta (a r : ℝ) := r^2 - 2*r + a^2

def P (a s x r : ℝ) := r^2 + a^2 + s*x

def potential (a s x y r : ℝ) :=
  P a s x r ^ 2 - delta a r * ((x+s)^2 + y^2)

theorem screen_map (a x y i : ℝ) :
    let ξ := -x * Real.sin i
    let η := y^2 + (x^2-a^2) * Real.cos i ^ 2
    ∀ r : ℝ, (r^2+a^2-a*ξ)^2 - delta a r * (η + (ξ-a)^2) =
      potential a (a * Real.sin i) x y r := by
  dsimp only
  intro r
  unfold potential P
  linear_combination -(delta a r)*(x^2-a^2) * Real.sin_sq_add_cos_sq i

theorem delta_nonneg {a d r : ℝ} (hd : 0 ≤ d) (had : a^2 + d^2 = 1)
    (hr : 1+d ≤ r) : 0 ≤ delta a r := by
  unfold delta
  nlinarith [mul_nonneg (show 0 ≤ r-1-d by linarith) (show 0 ≤ r-1+d by linarith)]

private theorem branch {a d s x y : ℝ} (hd : 0 ≤ d) (had : a^2 + d^2 = 1)
    (hs : s^2 ≤ a^2) (h : ∀ r : ℝ, 1+d ≤ r → 0 ≤ potential a s x y r)
    (r : ℝ) (hr : 1+d ≤ r) : 0 ≤ P a s x r := by
  by_contra! hn
  unfold P at hn
  have hr0 : 0 < r := by linarith
  let R := Real.sqrt (-(a^2+s*x))
  have hR : R^2 = -(a^2+s*x) := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRr : r < R := by nlinarith
  have hD : 0 < delta a R := by
    unfold delta
    nlinarith [mul_pos (show 0 < R-1-d by linarith) (show 0 < R-1+d by linarith)]
  have hx : x+s ≠ 0 := by
    intro he
    nlinarith [congrArg (fun t : ℝ => s*t) he, sq_nonneg r]
  have hp := h R (by linarith)
  have hz : P a s x R = 0 := by unfold P; linarith
  rw [potential, hz] at hp
  linarith [mul_pos hD (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))]

private theorem norm_sq {a s x y r : ℝ} (hb : 0 ≤ delta a r) :
    (Real.sqrt (delta a r) * rho s (x-2*s) y)^2 =
      delta a r * ((x+s)^2 + y^2) := by
  rw [mul_pow, Real.sq_sqrt hb, rho_sq]
  ring

theorem radial_eq (a s x y r : ℝ) :
    radial a s (x-2*s) y r =
      P a s x r - Real.sqrt (delta a r) * rho s (x-2*s) y := by
  unfold radial P delta
  ring

theorem nonEscape_iff_potential {a d s x y : ℝ} (hd : 0 ≤ d) (had : a^2 + d^2 = 1)
    (hs : s^2 ≤ a^2) :
    NonEscape a d s (x-2*s) y ↔ ∀ r : ℝ, 1+d ≤ r → 0 ≤ potential a s x y r := by
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [radial_eq] at hr'
    rw [potential, ← norm_sq (delta_nonneg hd had hr)]
    have hn := mul_nonneg (Real.sqrt_nonneg (delta a r))
      (show 0 ≤ rho s (x-2*s) y from Real.sqrt_nonneg _)
    exact sub_nonneg.mpr (pow_le_pow_left₀ hn (sub_nonneg.mp hr') _)
  · intro h r hr
    have hp := branch hd had hs h r hr
    have hr' := h r hr
    rw [potential, ← norm_sq (delta_nonneg hd had hr)] at hr'
    rw [radial_eq]
    exact sub_nonneg.mpr (le_of_sq_le_sq (sub_nonneg.mp hr') hp)

theorem capture_iff_potential {a d s x y : ℝ} (hd : 0 ≤ d) (had : a^2 + d^2 = 1)
    (hs : s^2 ≤ a^2) :
    Capture a d s (x-2*s) y ↔ ∀ r : ℝ, 1+d ≤ r → 0 < potential a s x y r := by
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [radial_eq] at hr'
    rw [potential, ← norm_sq (delta_nonneg hd had hr)]
    have hn := mul_nonneg (Real.sqrt_nonneg (delta a r))
      (show 0 ≤ rho s (x-2*s) y from Real.sqrt_nonneg _)
    exact sub_pos.mpr (sq_lt_sq₀ hn (by linarith) |>.mpr (sub_pos.mp hr'))
  · intro h r hr
    have hp := branch (x := x) (y := y) hd had hs (fun t ht => (h t ht).le) r hr
    have hr' := h r hr
    rw [potential, ← norm_sq (delta_nonneg hd had hr)] at hr'
    rw [radial_eq]
    have hn := mul_nonneg (Real.sqrt_nonneg (delta a r))
      (show 0 ≤ rho s (x-2*s) y from Real.sqrt_nonneg _)
    exact sub_pos.mpr ((sq_lt_sq₀ hn hp).mp (sub_pos.mp hr'))

end
end Kerr

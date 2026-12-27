import Kerr.Potential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Dimensionless Kerr, signature (-,+,+,+), canonical covector (-E,pr,pθ,L).
The Boyer--Lindquist formulas require Δ ≠ 0, Σ ≠ 0, sin θ ≠ 0.
The signed horizon charts remove the first requirement.
-/
namespace Kerr.BL
noncomputable section
open Real

def A (a r : ℝ) := r^2+a^2
def sigma (a r θ : ℝ) := A a r - a^2 * sin θ ^ 2
def H (a E L r : ℝ) := A a r * E - a * L
def K (a E L θ pθ : ℝ) := pθ^2 + (L/sin θ - a*E*sin θ)^2
def R (a E L k r : ℝ) := H a E L r ^ 2 - delta a r * k

theorem sigma_eq (a r θ : ℝ) : sigma a r θ = r^2 + a^2 * cos θ ^ 2 := by
  unfold sigma A
  linear_combination -(a^2) * Real.sin_sq_add_cos_sq θ

theorem sigma_pos {r : ℝ} (hr : 0 < r) (a θ : ℝ) : 0 < sigma a r θ := by
  rw [sigma_eq]
  positivity

/-- Ordered components in either the coordinate frame or its dual. -/
@[ext] structure Four where
  t : ℝ
  r : ℝ
  θ : ℝ
  φ : ℝ

def pair (p v : Four) := p.t*v.t + p.r*v.r + p.θ*v.θ + p.φ*v.φ

def lower (a r θ : ℝ) (v : Four) : Four :=
  let D := delta a r
  let s := sin θ
  let U := v.t - a*s^2*v.φ
  let V := A a r*v.φ - a*v.t
  ⟨(-D*U-a*s^2*V)/sigma a r θ, sigma a r θ*v.r/D, sigma a r θ*v.θ,
    (a*s^2*D*U + A a r*s^2*V)/sigma a r θ⟩

def raise (a r θ : ℝ) (p : Four) : Four :=
  let D := delta a r
  let s := sin θ
  let B := A a r*p.t + a*p.φ
  ⟨(-A a r*B/D + a*(p.φ+a*s^2*p.t))/sigma a r θ,
    D*p.r/sigma a r θ, p.θ/sigma a r θ,
    (-a*B/D + p.φ/s^2 + a*p.t)/sigma a r θ⟩

/-- The covariant metric is the Kerr line element in square form. -/
theorem lower_form (a r θ : ℝ) (v : Four) :
    pair (lower a r θ v) v =
      (-delta a r * (v.t-a*sin θ ^ 2*v.φ)^2 +
        sin θ ^ 2 * (A a r*v.φ-a*v.t)^2) / sigma a r θ +
      sigma a r θ * v.r^2 / delta a r + sigma a r θ * v.θ^2 := by
  simp only [pair, lower]
  ring

theorem lower_raise {a r θ : ℝ} (hσ : sigma a r θ ≠ 0) (hD : delta a r ≠ 0)
    (hs : sin θ ≠ 0) (p : Four) : lower a r θ (raise a r θ p) = p := by
  ext <;> simp only [lower,raise] <;> field_simp <;> unfold sigma <;> ring

theorem raise_lower {a r θ : ℝ} (hσ : sigma a r θ ≠ 0) (hD : delta a r ≠ 0)
    (hs : sin θ ≠ 0) (v : Four) : raise a r θ (lower a r θ v) = v := by
  ext <;> simp only [lower,raise] <;> field_simp <;> unfold sigma <;> ring

def mino (a E L r θ pr pθ : ℝ) :=
  (delta a r*pr^2 - H a E L r ^ 2 / delta a r + K a E L θ pθ)/2

def ham (a r θ : ℝ) (p : Four) := pair p (raise a r θ p) / 2

/-- Affine Hamiltonian from the inverse metric, at arbitrary energy. -/
theorem separation {a r θ : ℝ} (hσ : sigma a r θ ≠ 0)
    (hD : delta a r ≠ 0) (hs : sin θ ≠ 0) (E L pr pθ : ℝ) :
    sigma a r θ * ham a r θ ⟨-E,pr,pθ,L⟩ = mino a E L r θ pr pθ := by
  simp only [ham, mino, K, H, pair, raise]
  field_simp
  ring

/-- Nullity implies the radial equation for the rescaled inverse-metric
velocity. No sign choice is made at a turning point. -/
theorem radial_velocity_sq {a r θ E L pr pθ : ℝ} (hσ : sigma a r θ ≠ 0)
    (hD : delta a r ≠ 0) (hs : sin θ ≠ 0)
    (hn : ham a r θ ⟨-E,pr,pθ,L⟩ = 0) :
    (sigma a r θ * (raise a r θ ⟨-E,pr,pθ,L⟩).r)^2 =
      R a E L (K a E L θ pθ) r := by
  have h := separation hσ hD hs E L pr pθ
  rw [hn, mul_zero, mino] at h
  field_simp at h
  simp only [raise, R, mul_div_cancel₀ _ hσ]
  linarith

/-- Exact screen normalization away from the coordinate poles. -/
theorem radial_velocity_screen {a r i x y pr : ℝ} (hσ : sigma a r i ≠ 0)
    (hD : delta a r ≠ 0) (hi : sin i ≠ 0)
    (hn : ham a r i ⟨-1,pr,y,-x*sin i⟩ = 0) :
    (sigma a r i * (raise a r i ⟨-1,pr,y,-x*sin i⟩).r)^2 =
      potential a (a*sin i) x y r := by
  rw [radial_velocity_sq (E:=1) hσ hD hi hn]
  have hk : K a 1 (-x*sin i) i y =
      y^2 + (x^2-a^2) * cos i ^ 2 + (-x*sin i-a)^2 := by
    rw [K, mul_div_cancel_right₀ _ hi]
    linear_combination -(x^2-a^2) * Real.sin_sq_add_cos_sq i
  rw [R, hk, H, A, mul_one]
  exact screen_map a x y i r

/-- Signed regular coordinates with ε=+1 retarded and ε=-1 advanced.
The radial momentum is conjugate to r in these shifted coordinates. -/
def regularLower (ε a r θ : ℝ) (v : Four) : Four :=
  let U := v.t - a*sin θ ^ 2*v.φ
  let V := A a r*v.φ - a*v.t
  ⟨(-delta a r*U-a*sin θ ^ 2*V)/sigma a r θ - ε*v.r, -ε*U,
    sigma a r θ*v.θ, (a*sin θ ^ 2*delta a r*U + A a r*sin θ ^ 2*V)/sigma a r θ
      + ε*a*sin θ ^ 2*v.r⟩

def regularRaise (ε a r θ : ℝ) (p : Four) : Four :=
  ⟨(-ε*A a r*p.r+a*(p.φ+a*sin θ ^ 2*p.t))/sigma a r θ,
    (delta a r*p.r-ε*(A a r*p.t+a*p.φ))/sigma a r θ,
    p.θ/sigma a r θ, (-ε*a*p.r+p.φ/sin θ ^ 2+a*p.t)/sigma a r θ⟩

theorem regular_lower_raise {ε a r θ : ℝ} (he : ε^2 = 1)
    (hσ : sigma a r θ ≠ 0) (hs : sin θ ≠ 0) (p : Four) :
    regularLower ε a r θ (regularRaise ε a r θ p) = p := by
  ext <;> simp only [regularLower, regularRaise] <;> field_simp <;>
    unfold sigma <;> ring_nf <;> rw [he] <;> ring

theorem regular_raise_lower {ε a r θ : ℝ} (he : ε^2 = 1)
    (hσ : sigma a r θ ≠ 0) (hs : sin θ ≠ 0) (v : Four) :
    regularRaise ε a r θ (regularLower ε a r θ v) = v := by
  ext <;> simp only [regularLower, regularRaise] <;> field_simp <;>
    unfold sigma <;> ring_nf <;> rw [he] <;> ring

/-- Map a regular-chart tangent vector into Boyer--Lindquist components. -/
def toBL (ε a r : ℝ) (v : Four) : Four :=
  ⟨v.t+ε*A a r*v.r/delta a r, v.r, v.θ, v.φ+ε*a*v.r/delta a r⟩

theorem regular_chart {ε a r θ : ℝ} (he : ε^2 = 1)
    (hσ : sigma a r θ ≠ 0) (hD : delta a r ≠ 0) (v : Four) :
    pair (lower a r θ (toBL ε a r v)) (toBL ε a r v) =
      pair (regularLower ε a r θ v) v := by
  rw [lower_form]
  simp only [regularLower, pair, toBL]
  field_simp
  unfold sigma
  ring_nf
  rw [he]
  ring

def regularMino (ε a E L r θ pr pθ : ℝ) :=
  (delta a r*pr^2+2*ε*H a E L r*pr + K a E L θ pθ)/2

theorem regular_separation {a r θ : ℝ} (hσ : sigma a r θ ≠ 0)
    (hs : sin θ ≠ 0) (ε E L pr pθ : ℝ) :
    sigma a r θ * (pair ⟨-E,pr,pθ,L⟩ (regularRaise ε a r θ ⟨-E,pr,pθ,L⟩) / 2) =
      regularMino ε a E L r θ pr pθ := by
  simp only [regularMino, K, H, pair, regularRaise]
  field_simp
  ring

/-- The same radial law holds on either regular horizon chart. -/
theorem regular_radial_velocity_sq {ε a E L r θ pr pθ : ℝ} (he : ε^2 = 1)
    (hσ : sigma a r θ ≠ 0) (hs : sin θ ≠ 0)
    (hn : pair ⟨-E,pr,pθ,L⟩ (regularRaise ε a r θ ⟨-E,pr,pθ,L⟩) = 0) :
    (sigma a r θ * (regularRaise ε a r θ ⟨-E,pr,pθ,L⟩).r)^2 =
      R a E L (K a E L θ pθ) r := by
  have h := regular_separation hσ hs ε E L pr pθ
  rw [hn, zero_div, mul_zero, regularMino] at h
  simp only [regularRaise, mul_div_cancel₀ _ hσ, R]
  unfold H at *
  linear_combination -2*(delta a r)*h + (A a r*E-a*L)^2 * he

/-- The ingoing or outgoing branch crosses transversely whenever H > 0.
The velocity sign is fixed by the choice of regular chart. -/
theorem horizon_velocity {a r θ : ℝ} (hσ : sigma a r θ ≠ 0)
    (hD : delta a r = 0) (ε E L pr pθ : ℝ) :
    sigma a r θ * (regularRaise ε a r θ ⟨-E,pr,pθ,L⟩).r = ε * H a E L r := by
  simp only [regularRaise, mul_div_cancel₀ _ hσ, hD, H]
  ring

private theorem dDelta (a r : ℝ) : HasDerivAt (delta a) (2*(r-1)) r := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert! (((hi.fun_pow 2).sub (hi.const_mul 2)).add_const (a^2)) using 1
  norm_num
  ring

private theorem dH (a E L r : ℝ) : HasDerivAt (H a E L) (2*r*E) r := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  convert! ((((hi.fun_pow 2).add_const (a^2)).mul_const E).sub_const (a*L)) using 1
  norm_num

theorem R_deriv (a E L k r : ℝ) :
    deriv (R a E L k) r = 4*r*E*H a E L r - 2*(r-1)*k := by
  have h := (((dH a E L r).fun_pow 2).sub ((dDelta a r).mul_const k)).deriv
  exact h.trans (by norm_num; ring)

theorem mino_pr_deriv (a E L r θ pr pθ : ℝ) :
    deriv (fun p => mino a E L r θ p pθ) pr = delta a r * pr := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 pr := hasDerivAt_id pr
  have h := (((((hi.fun_pow 2).const_mul (delta a r)).sub_const
    (H a E L r ^ 2 / delta a r)).add_const (K a E L θ pθ)).div_const 2).deriv
  exact h.trans (by norm_num; ring)

theorem mino_r_deriv {a r : ℝ} (hD : delta a r ≠ 0) (E L θ pr pθ : ℝ) :
    deriv (fun q => mino a E L q θ pr pθ) r =
      (r-1)*pr^2 - 2*r*E*H a E L r / delta a r +
        (r-1)*H a E L r ^ 2 / delta a r ^ 2 := by
  have hd := dDelta a r
  have hh := (dH a E L r).fun_pow 2
  have h := ((((hd.mul_const (pr^2)).sub (hh.div hd hD)).add_const
    (K a E L θ pθ)).div_const 2).deriv
  exact h.trans (by norm_num; field_simp; ring)

/-- Radial acceleration at one instant along a null solution of the two
radial Hamilton equations in Mino time. This differentiates Δ p_r and
does not divide by the radial velocity, even when that velocity vanishes. -/
theorem mino_acceleration {a E L θ pθ t : ℝ} {r p : ℝ → ℝ}
    (hD : delta a (r t) ≠ 0)
    (hn : mino a E L (r t) θ (p t) pθ = 0)
    (hr : HasDerivAt r (deriv (fun P => mino a E L (r t) θ P pθ) (p t)) t)
    (hp : HasDerivAt p (-deriv (fun q => mino a E L q θ (p t) pθ) (r t)) t) :
    HasDerivAt (fun τ => delta a (r τ)*p τ)
      (deriv (R a E L (K a E L θ pθ)) (r t) / 2) t := by
  rw [mino_pr_deriv] at hr
  rw [mino_r_deriv hD] at hp
  rw [R_deriv]
  have h := ((dDelta a (r t)).comp t hr).mul hp
  convert! h using 1
  simp only [Function.comp_apply]
  unfold mino at hn
  field_simp at hn ⊢
  linear_combination -2*(r t-1) * hn

/-- Algebraic cancellation of the potentially singular radial momentum.
The chart with ε times the radial velocity nonnegative has positive
denominator whenever H is positive. -/
theorem regular_radial_momentum {a E L θ r pr pθ ε : ℝ} (he : ε^2 = 1)
    (hD : delta a r ≠ 0) (hn : mino a E L r θ pr pθ = 0)
    (hden : H a E L r + ε*(delta a r * pr) ≠ 0) :
    pr - ε*H a E L r/delta a r =
      -ε*K a E L θ pθ / (H a E L r + ε*(delta a r * pr)) := by
  rw [eq_div_iff hden]
  unfold mino at hn
  field_simp at hn ⊢
  linear_combination ε * hn - delta a r*pr*H a E L r * he

end
end Kerr.BL

#print axioms Kerr.BL.sigma_eq
#print axioms Kerr.BL.sigma_pos
#print axioms Kerr.BL.lower_form
#print axioms Kerr.BL.lower_raise
#print axioms Kerr.BL.raise_lower
#print axioms Kerr.BL.separation
#print axioms Kerr.BL.radial_velocity_sq
#print axioms Kerr.BL.radial_velocity_screen
#print axioms Kerr.BL.regular_lower_raise
#print axioms Kerr.BL.regular_raise_lower
#print axioms Kerr.BL.regular_chart
#print axioms Kerr.BL.regular_separation
#print axioms Kerr.BL.regular_radial_velocity_sq
#print axioms Kerr.BL.horizon_velocity
#print axioms Kerr.BL.R_deriv
#print axioms Kerr.BL.mino_pr_deriv
#print axioms Kerr.BL.mino_r_deriv
#print axioms Kerr.BL.mino_acceleration
#print axioms Kerr.BL.regular_radial_momentum

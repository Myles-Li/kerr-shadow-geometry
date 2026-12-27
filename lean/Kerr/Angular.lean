import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular Kerr equations at and away from the poles

Use the round metric to identify an angular covector with a tangent vector p
at q in the embedded unit sphere. In Mino time at E=1, the angular Hamiltonian
field is that of K/2 plus a rotation of rate ω. In exterior Boyer–Lindquist
coordinates ω = a H / Δ. In a regular azimuth the rotation rate changes.
The net rate multiplying the axial generator is b = ω - a.

We use a polynomial extension to ambient pairs (q,p) such that both constraints
are first integrals throughout the ambient space. This makes it possible to
assume the unit-sphere and tangency conditions at just one initial time.
The theorems about trajectories apply on their given open connected interval.
Local existence and continuation of ODE solutions are separate analytic steps.
-/

namespace Kerr.Angular
noncomputable section

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (q p : V) : ℝ := q.x * p.x + q.y * p.y + q.z * p.z
def sq (q : V) : ℝ := dot q q
def Z (q : V) : V := ⟨-q.y, q.x, 0⟩
def lat (q : V) : ℝ := sq (Z q)
def L (q p : V) : ℝ := dot (Z q) p
def K (a : ℝ) (q p : V) : ℝ := sq p - 2*a*L q p + a^2*lat q

def Phase (q p : V) : Prop := sq q = 1 ∧ dot q p = 0

theorem K_squares (a : ℝ) (q p : V) :
    K a q p = (p.x + a*q.y)^2 + (p.y - a*q.x)^2 + p.z^2 := by
  simp only [K, L, lat, sq, Z, dot]
  ring

theorem K_nonneg (a : ℝ) (q p : V) : 0 ≤ K a q p := by
  rw [K_squares]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Off the constraint surface the two velocity fields are chosen to keep
both constraint functions fixed. On it, Q = p + b Z(q). -/
def Q (b : ℝ) (q p : V) : V :=
  ⟨sq q*p.x - dot q p*q.x - b*q.y,
   sq q*p.y - dot q p*q.y + b*q.x,
   sq q*p.z - dot q p*q.z⟩

def P (a b : ℝ) (q p : V) : V :=
  let c := a^2*lat q - sq p
  ⟨dot q p*p.x + c*q.x - a^2*sq q*q.x - b*p.y,
   dot q p*p.y + c*q.y - a^2*sq q*q.y + b*p.x,
   dot q p*p.z + c*q.z⟩

theorem tangent (a b : ℝ) (q p : V) :
    dot q (Q b q p) = 0 ∧
    dot (Q b q p) p + dot q (P a b q p) = 0 := by
  constructor <;> simp only [Q, P, lat, Z, sq, dot] <;> ring

theorem angular_momentum_rate (a b : ℝ) (q p : V) :
    dot (Z (Q b q p)) p + dot (Z q) (P a b q p) = 0 := by
  simp only [Q, P, lat, Z, sq, dot]
  ring

theorem energy_rate (a b : ℝ) (q p : V) :
    dot p (P a b q p) + a^2 * dot (Z q) (Z (Q b q p)) = 0 := by
  simp only [Q, P, lat, Z, sq, dot]
  ring

/-- The constrained Hamilton equation tested on variations (u,v).
The right side is the first variation of K/2 + ω L with ω frozen. The
normal reaction drops out even when only q · u = 0 is imposed. -/
theorem hamiltonian (a ω : ℝ) (q p u v : V)
    (hp : Phase q p) (hu : dot q u = 0) :
    dot (Q (ω-a) q p) v - dot (P a (ω-a) q p) u =
      dot p v + (ω-a)*(dot (Z u) p + dot (Z q) v) + a^2*dot (Z q) (Z u) := by
  simp only [Q, P, hp.1, hp.2]
  apply sub_eq_zero.mp
  calc
    _ = -(a^2*lat q - sq p) * dot q u := by simp only [dot, Z]; ring
    _ = 0 := by rw [hu, mul_zero]

structure HasVelocity (q : ℝ → V) (u : V) (t : ℝ) : Prop where
  x : HasDerivAt (fun s => (q s).x) u.x t
  y : HasDerivAt (fun s => (q s).y) u.y t
  z : HasDerivAt (fun s => (q s).z) u.z t

variable {q p : ℝ → V} {u v : V} {t : ℝ}

theorem HasVelocity.rotate (hq : HasVelocity q u t) :
    HasVelocity (fun s => Z (q s)) (Z u) t :=
  ⟨hq.y.neg, hq.x, hasDerivAt_const t 0⟩

theorem HasVelocity.pair (hq : HasVelocity q u t) (hp : HasVelocity p v t) :
    HasDerivAt (fun s => dot (q s) (p s)) (dot u (p t) + dot (q t) v) t := by
  convert! ((hq.x.mul hp.x).add (hq.y.mul hp.y)).add (hq.z.mul hp.z) using 1
  simp only [dot]
  ring

theorem HasVelocity.normSq (hq : HasVelocity q u t) :
    HasDerivAt (fun s => sq (q s)) (2 * dot (q t) u) t := by
  convert! hq.pair hq using 1
  simp only [dot]
  ring

/-- Differentiate the angular Hamiltonian along a variation of the phase
point. This verifies the symplectic pairing of our field with that variation,
including variations based at a pole. -/
theorem hamiltonian_variation (a ω : ℝ) (hq : HasVelocity q u t)
    (hp : HasVelocity p v t) (hphase : Phase (q t) (p t)) (hu : dot (q t) u = 0) :
    HasDerivAt (fun s => (1/2)*K a (q s) (p s) + ω*L (q s) (p s))
      (dot (Q (ω-a) (q t) (p t)) v - dot (P a (ω-a) (q t) (p t)) u) t := by
  rw [hamiltonian a ω (q t) (p t) u v hphase hu]
  have hL := hq.rotate.pair hp
  have hK := (hp.normSq.sub (hL.const_mul (2*a))).add
    (hq.rotate.normSq.const_mul (a^2))
  convert! (hK.const_mul (1/2 : ℝ)).add (hL.const_mul ω) using 1
  ring

/-- A pointwise angular equation. The prescribed net rotation may vary along
the ray, since conservation never differentiates the rotation rate. -/
def FlowAt (a b : ℝ) (q p : ℝ → V) (t : ℝ) : Prop :=
  HasVelocity q (Q b (q t) (p t)) t ∧ HasVelocity p (P a b (q t) (p t)) t

theorem first_integrals_at {a b : ℝ} (hf : FlowAt a b q p t) :
    HasDerivAt (fun s => sq (q s)) 0 t ∧
    HasDerivAt (fun s => dot (q s) (p s)) 0 t ∧
    HasDerivAt (fun s => L (q s) (p s)) 0 t ∧
    HasDerivAt (fun s => K a (q s) (p s)) 0 t := by
  obtain ⟨hq,hp⟩ := hf
  have hL : HasDerivAt (fun s => L (q s) (p s)) 0 t := by
    simpa only [L, angular_momentum_rate] using hq.rotate.pair hp
  refine ⟨?_, ?_, hL, ?_⟩
  · simpa only [(tangent a b (q t) (p t)).1, mul_zero] using hq.normSq
  · simpa only [(tangent a b (q t) (p t)).2] using hq.pair hp
  · convert! (hp.normSq.sub (hL.const_mul (2*a))).add
      (hq.rotate.normSq.const_mul (a^2)) using 1
    linarith only [energy_rate a b (q t) (p t)]

private theorem constant_on {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    {f : ℝ → ℝ} (hd : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t :=
  ho.is_const_of_deriv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs ht

/-- For any trajectory on an open connected time interval it suffices to
impose the two phase constraints once. No separated polar square root occurs. -/
theorem conserved {I : Set ℝ} {a : ℝ} {b : ℝ → ℝ} {s : ℝ}
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hf : ∀ u ∈ I, FlowAt a (b u) q p u)
    (hs : s ∈ I) (ht : t ∈ I) (hi : Phase (q s) (p s)) :
    Phase (q t) (p t) ∧ L (q t) (p t) = L (q s) (p s) ∧
    K a (q t) (p t) = K a (q s) (p s) := by
  have h := fun u hu => first_integrals_at (hf u hu)
  exact ⟨⟨(constant_on ho hc (fun u hu => (h u hu).1) ht hs).trans hi.1,
          (constant_on ho hc (fun u hu => (h u hu).2.1) ht hs).trans hi.2⟩,
         constant_on ho hc (fun u hu => (h u hu).2.2.1) ht hs,
         constant_on ho hc (fun u hu => (h u hu).2.2.2) ht hs⟩

theorem phase_velocity (b : ℝ) {q p : V} (hp : Phase q p) :
    Q b q p = ⟨p.x - b*q.y, p.y + b*q.x, p.z⟩ := by
  simp [Q, hp.1, hp.2]

theorem latitude_range {q p : V} (hp : Phase q p) :
    0 ≤ lat q ∧ lat q ≤ 1 := by
  have heq : lat q + q.z^2 = 1 := by
    rw [← hp.1]
    simp only [lat, sq, dot, Z]
    ring
  refine ⟨?_, by linarith only [heq, sq_nonneg q.z]⟩
  simp only [lat, sq, dot, Z]
  nlinarith only [sq_nonneg q.x, sq_nonneg q.y]

/-- The separated polar identity in regular coordinates,
sin² θ K = (dz/dλ)² + (L - a sin² θ)², z = cos θ. -/
theorem polar (a b : ℝ) {q p : V} (hp : Phase q p) :
    lat q * K a q p = (Q b q p).z^2 + (L q p - a*lat q)^2 := by
  rw [phase_velocity b hp]
  apply sub_eq_zero.mp
  calc
    _ = dot q p * (dot q p - 2*q.z*p.z) + (sq q - 1)*p.z^2 := by
      simp only [K, lat, L, sq, dot, Z]
      ring
    _ = 0 := by simp [hp.1, hp.2]

/-- Both poles give the same regular formulas. The horizontal tangent
momentum is unrestricted. At K > 0 the base velocity is nonzero there. -/
theorem pole (a b : ℝ) {q p : V} (hp : Phase q p) (hz : lat q = 0) :
    q.x = 0 ∧ q.y = 0 ∧ p.z = 0 ∧ L q p = 0 ∧ K a q p = sq p ∧
    Q b q p = p ∧ P a b q p = ⟨-b*p.y, b*p.x, -sq p*q.z⟩ := by
  have hxy : q.x^2 + q.y^2 = 0 := by
    simpa only [lat, sq, dot, Z, neg_mul_neg, zero_mul, add_zero,
      pow_two, add_comm] using hz
  have hx : q.x = 0 := by nlinarith only [hxy, sq_nonneg q.y]
  have hy : q.y = 0 := by nlinarith only [hxy, sq_nonneg q.x]
  have hl : L q p = 0 := by simp [L, Z, dot, hx, hy]
  have hv := polar a b hp
  rw [phase_velocity b hp, hz, hl] at hv
  have hpz : p.z = 0 := by
    have : p.z^2 = 0 := by simpa using hv.symm
    exact sq_eq_zero_iff.mp this
  refine ⟨hx, hy, hpz, hl, by simp [K, hl, hz], ?_, ?_⟩
  · rw [phase_velocity b hp]
    simp [hx, hy]
  · simp [P, hp.1, hp.2, hz, hx, hy]

theorem momentum_bound (a : ℝ) {q p : V} (hp : Phase q p) :
    Real.sqrt (sq p) ≤ Real.sqrt (K a q p) + |a| := by
  have hlat := (latitude_range hp).2
  have hK := K_nonneg a q p
  have hsq : (L q p - a*lat q)^2 ≤ K a q p := by
    apply le_trans _ (mul_le_of_le_one_left hK hlat)
    rw [polar a 0 hp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have habs : |L q p - a*lat q| ≤ Real.sqrt (K a q p) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hmul : a * (L q p - a*lat q) ≤ |a| * Real.sqrt (K a q p) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg a)
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt hK, sq_abs]
  have hid : sq p = K a q p + 2 * (a * (L q p - a*lat q)) + a^2 * lat q := by
    unfold K
    ring
  linarith only [hid, hmul, mul_le_of_le_one_right (sq_nonneg a) hlat]

/-- Uniform control in terms of initial data for either sign of spin.
This uses conservation along the actual differentiable trajectory. -/
theorem trajectory_bound {I : Set ℝ} {a : ℝ} {b : ℝ → ℝ} {s : ℝ}
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hf : ∀ u ∈ I, FlowAt a (b u) q p u)
    (hs : s ∈ I) (ht : t ∈ I) (hi : Phase (q s) (p s)) :
    Real.sqrt (sq (p t)) ≤ Real.sqrt (K a (q s) (p s)) + |a| := by
  obtain ⟨hp, _, hK⟩ := conserved ho hc hf hs ht hi
  rw [← hK]
  exact momentum_bound a hp

#print axioms tangent
#print axioms hamiltonian
#print axioms hamiltonian_variation
#print axioms first_integrals_at
#print axioms conserved
#print axioms polar
#print axioms pole
#print axioms momentum_bound
#print axioms trajectory_bound

end
end Kerr.Angular

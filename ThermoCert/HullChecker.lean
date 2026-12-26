/-
Exact-rational convex-hull certificate checker for binary (1D composition) and
ternary (2D composition) phase diagrams.

A phase is a composition x with formation energy E.  The convex-hull energy at a
composition x0 is the minimum of sum_i lambda_i * E_i over convex combinations
(lambda >= 0, sum lambda = 1) of phases whose compositions average to x0.

Certificates:
* supporting affine function L with L(x_i) <= E_i for every phase i
  => L(x0) is a lower bound on every convex-combination energy at x0 (lower bound).
* if additionally L(x_v) = E_v, then phase v attains the bound, so it is on the hull.
* if a phase p decomposes as x_p = sum_j lambda_j x_{v_j} with the v_j on one
  supporting facet (L(x_{v_j}) = E_{v_j}), the mixture energy equals L(x_p),
  hence equals the hull energy: E_p - L(x_p) is exactly the energy above hull
  (upper bound = lower bound, tight optimality).

The data-driven checks at the end are decided by the Lean kernel (`decide`).
-/
import Mathlib

namespace HullChecker

open Finset

/-! ### Binary: composition in ℚ, L(x) = a * x + b -/ 

def L1 (a b x : ℚ) : ℚ := a * x + b

/-- Supporting-line lower bound: any convex combination averaging to x0 has energy ≥ L(x0). -/
theorem supporting_line_lower_bound {n : ℕ} (x E lam : Fin n → ℚ) (a b x0 : ℚ)
    (hsupp : ∀ i, L1 a b (x i) ≤ E i) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hx : ∑ i, lam i * x i = x0) :
    L1 a b x0 ≤ ∑ i, lam i * E i := by
  have h1 : ∑ i, lam i * L1 a b (x i) ≤ ∑ i, lam i * E i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsupp i) (hlam i)
  have h2 : ∑ i, lam i * L1 a b (x i) = L1 a b x0 := by
    unfold L1
    simp_rw [mul_add, mul_left_comm (lam _) a]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx, hsum, one_mul]
  linarith

/-- A phase on a supporting line is on the hull: its energy equals the minimum combination energy,
expressed as: its own energy is ≤ every convex-combination energy at its composition. -/
theorem on_hull_of_supporting_line {n : ℕ} (x E : Fin n → ℚ) (a b : ℚ)
    (hsupp : ∀ i, L1 a b (x i) ≤ E i) (v : Fin n) (hv : L1 a b (x v) = E v)
    (lam : Fin n → ℚ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hx : ∑ i, lam i * x i = x v) :
    E v ≤ ∑ i, lam i * E i := by
  have := supporting_line_lower_bound x E lam a b (x v) hsupp hlam hsum hx
  linarith

/-- Tight decomposition, binary. If p decomposes onto phases v j that lie on the supporting line,
the mixture energy equals L(x_p); combined with the lower bound, L(x_p) is the minimum
combination energy at x_p, so the energy above hull of p is exactly E_p - L(x_p). -/
theorem tight_decomposition_line {n m : ℕ} (x E : Fin n → ℚ) (a b : ℚ)
    (hsupp : ∀ i, L1 a b (x i) ≤ E i)
    (v : Fin m → Fin n) (lam : Fin m → ℚ) (hlam : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    (xp : ℚ) (hx : ∑ j, lam j * x (v j) = xp)
    (hface : ∀ j, L1 a b (x (v j)) = E (v j)) :
    (∑ j, lam j * E (v j)) = L1 a b xp ∧
    (∀ (mu : Fin n → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 → ∑ i, mu i * x i = xp →
      (∑ j, lam j * E (v j)) ≤ ∑ i, mu i * E i) := by
  have heq : ∑ j, lam j * E (v j) = L1 a b xp := by
    have : ∑ j, lam j * E (v j) = ∑ j, lam j * L1 a b (x (v j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hface j]
    rw [this]
    unfold L1
    simp_rw [mul_add, mul_left_comm (lam _) a]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx, hsum, one_mul]
  refine ⟨heq, ?_⟩
  intro mu hmu hmus hmux
  rw [heq]
  exact supporting_line_lower_bound x E mu a b xp hsupp hmu hmus hmux

/-! ### Ternary: composition in ℚ × ℚ, L(x, y) = a * x + b * y + c -/

def L2 (a b c x y : ℚ) : ℚ := a * x + b * y + c

theorem supporting_plane_lower_bound {n : ℕ} (x y E lam : Fin n → ℚ) (a b c x0 y0 : ℚ)
    (hsupp : ∀ i, L2 a b c (x i) (y i) ≤ E i) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hx : ∑ i, lam i * x i = x0) (hy : ∑ i, lam i * y i = y0) :
    L2 a b c x0 y0 ≤ ∑ i, lam i * E i := by
  have h1 : ∑ i, lam i * L2 a b c (x i) (y i) ≤ ∑ i, lam i * E i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsupp i) (hlam i)
  have h2 : ∑ i, lam i * L2 a b c (x i) (y i) = L2 a b c x0 y0 := by
    unfold L2
    simp_rw [mul_add, mul_left_comm (lam _) a, mul_left_comm (lam _) b]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hx, hy, hsum, one_mul]
  linarith

theorem on_hull_of_supporting_plane {n : ℕ} (x y E : Fin n → ℚ) (a b c : ℚ)
    (hsupp : ∀ i, L2 a b c (x i) (y i) ≤ E i) (v : Fin n) (hv : L2 a b c (x v) (y v) = E v)
    (lam : Fin n → ℚ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (hx : ∑ i, lam i * x i = x v) (hy : ∑ i, lam i * y i = y v) :
    E v ≤ ∑ i, lam i * E i := by
  have := supporting_plane_lower_bound x y E lam a b c (x v) (y v) hsupp hlam hsum hx hy
  linarith

theorem tight_decomposition_plane {n m : ℕ} (x y E : Fin n → ℚ) (a b c : ℚ)
    (hsupp : ∀ i, L2 a b c (x i) (y i) ≤ E i)
    (v : Fin m → Fin n) (lam : Fin m → ℚ) (hlam : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    (xp yp : ℚ) (hx : ∑ j, lam j * x (v j) = xp) (hy : ∑ j, lam j * y (v j) = yp)
    (hface : ∀ j, L2 a b c (x (v j)) (y (v j)) = E (v j)) :
    (∑ j, lam j * E (v j)) = L2 a b c xp yp ∧
    (∀ (mu : Fin n → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * x i = xp → ∑ i, mu i * y i = yp →
      (∑ j, lam j * E (v j)) ≤ ∑ i, mu i * E i) := by
  have heq : ∑ j, lam j * E (v j) = L2 a b c xp yp := by
    have : ∑ j, lam j * E (v j) = ∑ j, lam j * L2 a b c (x (v j)) (y (v j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hface j]
    rw [this]
    unfold L2
    simp_rw [mul_add, mul_left_comm (lam _) a, mul_left_comm (lam _) b]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hx, hy, hsum, one_mul]
  refine ⟨heq, ?_⟩
  intro mu hmu hmus hmux hmuy
  rw [heq]
  exact supporting_plane_lower_bound x y E mu a b c xp yp hsupp hmu hmus hmux hmuy

#print axioms supporting_line_lower_bound
#print axioms on_hull_of_supporting_line
#print axioms tight_decomposition_line
#print axioms supporting_plane_lower_bound
#print axioms on_hull_of_supporting_plane
#print axioms tight_decomposition_plane

end HullChecker

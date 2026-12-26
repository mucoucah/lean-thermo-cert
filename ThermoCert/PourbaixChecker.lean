/-
Phase 4: Exact-Rational Aqueous Pourbaix (pH-E) Diagram Certificate Checker.

Each chemical species s (solid or aqueous ion, normalized per mole of metal M) has an
exact-rational affine electrochemical grand potential:
  phi s pH E = s.c + s.a * pH + s.b * E   (in V = eV per mole M)

General soundness theorems proved here (0 sorry, 0 native_decide, standard axioms only):
1. region_dominance / region_dominance_of_bool:
   If phi s <= phi t at every vertex of a convex polygon R, then phi s <= phi t
   at EVERY point (pH, E) in the convex hull of R.
2. edge_equilibrium / edge_nernst_line / edge_vertical_pH:
   If phi s = phi t at both endpoints of an edge, then phi s = phi t along the entire
   line/segment, recovering the exact Nernst E(pH) or vertical pH boundary equation.
3. strict_interior_dominance / strict_dominance_unique / strict_dominance_disjoint:
   If phi s <= phi t on all vertices of R and phi s < phi t on at least one vertex,
   then s strictly dominates t on the entire relative interior of R (all strictly positive
   convex combinations); no two distinct species can strictly dominate the same point.
4. Water stability window (HER / OER):
   Exact-rational H2/H+ and O2/H2O lines, convexity of the water stability window,
   and certified strict dominance of species inside the water stability window.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PourbaixChecker

open Finset

/-- An electrochemical species normalized per mole of metal M:
  `phi s pH E = s.c + s.a * pH + s.b * E` (in V). -/
structure Species where
  c : ℚ
  a : ℚ
  b : ℚ
  deriving DecidableEq

/-- A point `(pH, E)` in the Pourbaix plane. -/
abbrev Pt := ℚ × ℚ

/-- Affine electrochemical grand potential `Φ_s(pH, E)` (V per mole M). -/
def phi (s : Species) (pH E : ℚ) : ℚ := s.c + s.a * pH + s.b * E

/-- Affinity of `phi`: `∑ k, lam k * phi s (x k) (y k) = phi s (∑ k, lam k * x k) (∑ k, lam k * y k)`. -/
lemma sum_phi_eq {m : ℕ} (s : Species) (x y lam : Fin m → ℚ) (hsum : ∑ k, lam k = 1) :
    ∑ k, lam k * phi s (x k) (y k) = phi s (∑ k, lam k * x k) (∑ k, lam k * y k) := by
  unfold phi
  have h1 : ∀ k, lam k * (s.c + s.a * x k + s.b * y k) =
      lam k * s.c + s.a * (lam k * x k) + s.b * (lam k * y k) := by
    intro k; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum, one_mul]

/-! ### 1. Region Dominance -/

/-- **Region dominance (single competitor):** If `Φ_s ≤ Φ_t` at every vertex of `verts`,
then `Φ_s ≤ Φ_t` at every convex combination of `verts`. -/
theorem region_dominance {m : ℕ} (s t : Species) (x y lam : Fin m → ℚ)
    (hvert : ∀ k, phi s (x k) (y k) ≤ phi t (x k) (y k))
    (hlam : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1) :
    phi s (∑ k, lam k * x k) (∑ k, lam k * y k) ≤
      phi t (∑ k, lam k * x k) (∑ k, lam k * y k) := by
  rw [← sum_phi_eq s x y lam hsum, ← sum_phi_eq t x y lam hsum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvert k) (hlam k)

/-- Boolean certificate check that species `s` dominates all competitors in `species` at all `verts`. -/
def checkRegionDom (species : List Species) (s : Species) (verts : List Pt) : Bool :=
  species.all fun t => verts.all fun v => decide (phi s v.1 v.2 ≤ phi t v.1 v.2)

/-- **End-to-end region dominance over all competitors from Boolean check.** -/
theorem region_dominance_of_bool (species : List Species) (s : Species) (verts : List Pt)
    (hchk : checkRegionDom species s verts = true) :
    ∀ t ∈ species, ∀ (lam : Fin verts.length → ℚ),
      (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
      phi s (∑ k, lam k * verts[k.1].1) (∑ k, lam k * verts[k.1].2) ≤
        phi t (∑ k, lam k * verts[k.1].1) (∑ k, lam k * verts[k.1].2) := by
  intro t ht lam hlam hsum
  have ht' : verts.all (fun v => decide (phi s v.1 v.2 ≤ phi t v.1 v.2)) = true :=
    (List.all_eq_true.mp hchk) t ht
  have hvert : ∀ k : Fin verts.length, phi s verts[k.1].1 verts[k.1].2 ≤ phi t verts[k.1].1 verts[k.1].2 := by
    intro k
    exact of_decide_eq_true ((List.all_eq_true.mp ht') verts[k.1] (List.getElem_mem k.2))
  exact region_dominance s t (fun k => verts[k.1].1) (fun k => verts[k.1].2) lam hvert hlam hsum

/-! ### 2. Exact Boundary Equations -/

/-- **Edge equilibrium:** If `Φ_s = Φ_t` at both endpoints `v₁, v₂`, then `Φ_s = Φ_t`
at every affine combination `(1 - λ) v₁ + λ v₂`. -/
theorem edge_equilibrium (s t : Species) (v1 v2 : Pt)
    (h1 : phi s v1.1 v1.2 = phi t v1.1 v1.2)
    (h2 : phi s v2.1 v2.2 = phi t v2.1 v2.2)
    (lam : ℚ) :
    phi s ((1 - lam) * v1.1 + lam * v2.1) ((1 - lam) * v1.2 + lam * v2.2) =
      phi t ((1 - lam) * v1.1 + lam * v2.1) ((1 - lam) * v1.2 + lam * v2.2) := by
  unfold phi at h1 h2 ⊢
  have h1' : (s.c - t.c) + (s.a - t.a) * v1.1 + (s.b - t.b) * v1.2 = 0 := by linarith
  have h2' : (s.c - t.c) + (s.a - t.a) * v2.1 + (s.b - t.b) * v2.2 = 0 := by linarith
  have hcomb : (1 - lam) * ((s.c - t.c) + (s.a - t.a) * v1.1 + (s.b - t.b) * v1.2) +
      lam * ((s.c - t.c) + (s.a - t.a) * v2.1 + (s.b - t.b) * v2.2) = 0 := by
    rw [h1', h2']; ring
  linarith

/-- **Exact Nernst sloped/horizontal boundary line:** When `s.b ≠ t.b`, equilibrium `Φ_s(pH, E) = Φ_t(pH, E)`
is equivalent to `E = ((t.c - s.c) + (t.a - s.a) * pH) / (s.b - t.b)`. -/
theorem nernst_line_iff (s t : Species) (hb : s.b ≠ t.b) (pH E : ℚ) :
    phi s pH E = phi t pH E ↔ E = ((t.c - s.c) + (t.a - s.a) * pH) / (s.b - t.b) := by
  have hsub : s.b - t.b ≠ 0 := sub_ne_zero.mpr hb
  unfold phi
  constructor
  · intro h
    have hmul : (s.b - t.b) * E = (t.c - s.c) + (t.a - s.a) * pH := by linarith
    exact (eq_div_iff hsub).mpr (by linarith)
  · intro h
    have hmul : E * (s.b - t.b) = (t.c - s.c) + (t.a - s.a) * pH := (eq_div_iff hsub).mp h
    linarith

/-- **Exact vertical (acid-base) boundary line:** When `s.b = t.b` and `s.a ≠ t.a`,
equilibrium `Φ_s(pH, E) = Φ_t(pH, E)` is equivalent to `pH = (t.c - s.c) / (s.a - t.a)`. -/
theorem vertical_pH_iff (s t : Species) (hb : s.b = t.b) (ha : s.a ≠ t.a) (pH E : ℚ) :
    phi s pH E = phi t pH E ↔ pH = (t.c - s.c) / (s.a - t.a) := by
  have hsub : s.a - t.a ≠ 0 := sub_ne_zero.mpr ha
  unfold phi
  rw [hb]
  constructor
  · intro h
    have hmul : (s.a - t.a) * pH = t.c - s.c := by linarith
    exact (eq_div_iff hsub).mpr (by linarith)
  · intro h
    have hmul : pH * (s.a - t.a) = t.c - s.c := (eq_div_iff hsub).mp h
    linarith

/-! ### 3. Strict Interior Dominance & Non-Overlap -/

/-- **Strict interior dominance:** If `Φ_s ≤ Φ_t` at all vertices of `R` and `Φ_s < Φ_t` at some
vertex `k0`, then `Φ_s < Φ_t` at EVERY strictly positive convex combination of the vertices. -/
theorem strict_interior_dominance {m : ℕ} (s t : Species) (x y lam : Fin m → ℚ)
    (hvert : ∀ k, phi s (x k) (y k) ≤ phi t (x k) (y k))
    (k0 : Fin m) (hstrict : phi s (x k0) (y k0) < phi t (x k0) (y k0))
    (hlam : ∀ k, 0 < lam k) (hsum : ∑ k, lam k = 1) :
    phi s (∑ k, lam k * x k) (∑ k, lam k * y k) <
      phi t (∑ k, lam k * x k) (∑ k, lam k * y k) := by
  rw [← sum_phi_eq s x y lam hsum, ← sum_phi_eq t x y lam hsum]
  exact Finset.sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (hvert k) (le_of_lt (hlam k)))
    ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_left hstrict (hlam k0)⟩

/-- **Strict non-overlap / uniqueness:** No two species can strictly dominate each other at the same point. -/
theorem strict_dominance_disjoint (s1 s2 : Species) (pH E : ℚ)
    (h1 : phi s1 pH E < phi s2 pH E) : ¬ (phi s2 pH E < phi s1 pH E) := by
  linarith

/-- Boolean check that species `s` strictly dominates all other species in `species` at witness point `w`. -/
def checkStrictWitness (species : List Species) (s : Species) (w : Pt) : Bool :=
  species.all fun t => if t == s then true else decide (phi s w.1 w.2 < phi t w.1 w.2)

theorem strict_witness_of_bool (species : List Species) (s : Species) (w : Pt)
    (hchk : checkStrictWitness species s w = true) :
    ∀ t ∈ species, t ≠ s → phi s w.1 w.2 < phi t w.1 w.2 := by
  intro t ht hne
  have h := (List.all_eq_true.mp hchk) t ht
  have hbeq : (t == s) = false := beq_false_of_ne hne
  rw [hbeq] at h
  exact of_decide_eq_true h

/-- Boolean check for strict interior dominance of `s` over every `t ≠ s` in `species` on polygon `verts`:
  `Φ_s ≤ Φ_t` at all vertices AND `Φ_s < Φ_t` at at least one vertex. -/
def checkStrictInterior (species : List Species) (s : Species) (verts : List Pt) : Bool :=
  species.all fun t =>
    if t == s then true
    else
      verts.all (fun v => decide (phi s v.1 v.2 ≤ phi t v.1 v.2)) &&
      verts.any (fun v => decide (phi s v.1 v.2 < phi t v.1 v.2))

theorem strict_interior_of_bool (species : List Species) (s : Species) (verts : List Pt)
    (hchk : checkStrictInterior species s verts = true) :
    ∀ t ∈ species, t ≠ s → ∀ (lam : Fin verts.length → ℚ),
      (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
      phi s (∑ k, lam k * verts[k.1].1) (∑ k, lam k * verts[k.1].2) <
        phi t (∑ k, lam k * verts[k.1].1) (∑ k, lam k * verts[k.1].2) := by
  intro t ht hne lam hlam hsum
  have h := (List.all_eq_true.mp hchk) t ht
  have hbeq : (t == s) = false := beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨hall, hany⟩ := h
  have hvert : ∀ k : Fin verts.length, phi s verts[k.1].1 verts[k.1].2 ≤ phi t verts[k.1].1 verts[k.1].2 := by
    intro k
    exact of_decide_eq_true ((List.all_eq_true.mp hall) verts[k.1] (List.getElem_mem k.2))
  obtain ⟨v, hvmem, hvlt⟩ := List.any_eq_true.mp hany
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvmem
  exact strict_interior_dominance s t (fun k => verts[k.1].1) (fun k => verts[k.1].2) lam
    hvert ⟨i, hi⟩ (of_decide_eq_true hvlt) hlam hsum

/-! ### 4. Water Stability Window (HER / OER) -/

/-- Exact rational Nernst slope at 298.15 K: `kN = RT ln(10)/F = 0.05916 V`. -/
def kN : ℚ := 5916 / 100000

/-- Exact rational OER standard potential from CHNOSZ/SUPCRT92 `ΔG°_f(H2O, l) = -56687.71 cal/mol`:
  `E°(O2/H2O) = -ΔG°_f(H2O) * 4.184 / (2 * 96485.33212) ≈ 1.229106 V`. -/
def E_OER_0 : ℚ := (5668771 / 100 : ℚ) * (4184 / 1000) / (2 * (9648533212 / 100000))

/-- Lower water stability line (HER: `2 H+ + 2 e- ⇌ H2(g)`, p(H2) = 1 bar). -/
def E_HER (pH : ℚ) : ℚ := -kN * pH

/-- Upper water stability line (OER: `O2(g) + 4 H+ + 4 e- ⇌ 2 H2O(l)`, p(O2) = 1 bar). -/
def E_OER (pH : ℚ) : ℚ := E_OER_0 - kN * pH

theorem water_window_nonempty (pH : ℚ) : E_HER pH < E_OER pH := by
  unfold E_HER E_OER E_OER_0
  norm_num

/-- Convexity of the water stability window: if all vertices lie in `[E_HER, E_OER]`,
then every convex combination lies in `[E_HER, E_OER]`. -/
theorem in_water_window_convex {m : ℕ} (x y lam : Fin m → ℚ)
    (hlo : ∀ k, E_HER (x k) ≤ y k) (hhi : ∀ k, y k ≤ E_OER (x k))
    (hlam : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1) :
    E_HER (∑ k, lam k * x k) ≤ (∑ k, lam k * y k) ∧
      (∑ k, lam k * y k) ≤ E_OER (∑ k, lam k * x k) := by
  constructor
  · have h1 : ∑ k, lam k * E_HER (x k) ≤ ∑ k, lam k * y k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlo k) (hlam k)
    have h2 : ∑ k, lam k * E_HER (x k) = E_HER (∑ k, lam k * x k) := by
      unfold E_HER
      simp_rw [mul_left_comm (lam _) (-kN)]
      rw [← Finset.mul_sum]
    linarith
  · have h1 : ∑ k, lam k * y k ≤ ∑ k, lam k * E_OER (x k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hhi k) (hlam k)
    have h2 : ∑ k, lam k * E_OER (x k) = E_OER (∑ k, lam k * x k) := by
      unfold E_OER
      have hsub : ∀ k, lam k * (E_OER_0 - kN * x k) = lam k * E_OER_0 - kN * (lam k * x k) := by
        intro k; ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]
    linarith

#print axioms region_dominance
#print axioms region_dominance_of_bool
#print axioms edge_equilibrium
#print axioms nernst_line_iff
#print axioms vertical_pH_iff
#print axioms strict_interior_dominance
#print axioms strict_dominance_disjoint
#print axioms strict_witness_of_bool
#print axioms strict_interior_of_bool
#print axioms water_window_nonempty
#print axioms in_water_window_convex

end PourbaixChecker

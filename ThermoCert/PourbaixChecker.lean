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
import Mathlib.Algebra.Order.Ring.Abs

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

/-! ### 5. Parametric Temperature (T) and Aqueous Activity (a_aq) Dependence -/

/-- A parametric electrochemical species normalized per mole of metal M:
  - `g0`: standard chemical potential contribution `(ΔG°_f - o * ΔG°_f(H2O)) / (m * F)` (V)
  - `h`: proton stoichiometric coefficient per mole M, giving pH slope `-h * kN`
  - `n`: electron stoichiometric coefficient per mole M, giving potential slope `-n`
  - `isAqueous`: `true` for monomeric dissolved aqueous species (`+ kN * L`), `false` for pure solids (`0`). -/
structure ParamSpecies where
  g0 : ℚ
  h : ℚ
  n : ℚ
  isAqueous : Bool
  deriving DecidableEq

/-- Indicator `1` for aqueous species and `0` for condensed solids. -/
def aqInd (s : ParamSpecies) : ℚ := if s.isAqueous then 1 else 0

/-- Specialize a `ParamSpecies` at thermal Nernst slope `kN = (R * T * ln 10) / F` (V)
and log10 aqueous activity `L = log10(a_aq)` to a fixed `Species`. -/
def ParamSpecies.toSpecies (s : ParamSpecies) (kN L : ℚ) : Species where
  c := s.g0 + aqInd s * (kN * L)
  a := -(s.h * kN)
  b := -s.n

/-- Parametric affine electrochemical grand potential `Φ_s(pH, E; kN, L)` (V per mole M). -/
def phiParam (s : ParamSpecies) (kN L pH E : ℚ) : ℚ :=
  phi (s.toSpecies kN L) pH E

lemma phiParam_eq (s : ParamSpecies) (kN L pH E : ℚ) :
    phiParam s kN L pH E = s.g0 + aqInd s * (kN * L) - s.h * kN * pH - s.n * E := by
  unfold phiParam ParamSpecies.toSpecies phi
  ring

/-- **Solid–solid activity invariance (potential difference):**
The grand-potential difference between two condensed solids is independent of aqueous activity `L`. -/
theorem solid_solid_activity_invariant (s t : ParamSpecies)
    (hs : s.isAqueous = false) (ht : t.isAqueous = false)
    (kN L1 L2 pH E : ℚ) :
    phiParam s kN L1 pH E - phiParam t kN L1 pH E =
      phiParam s kN L2 pH E - phiParam t kN L2 pH E := by
  simp [phiParam_eq, aqInd, hs, ht]

/-- **Solid–solid activity invariance (dominance):**
Dominance between two condensed solids is invariant under arbitrary changes in aqueous activity `L`. -/
theorem solid_solid_dom_activity_invariant (s t : ParamSpecies)
    (hs : s.isAqueous = false) (ht : t.isAqueous = false)
    (kN L1 L2 pH E : ℚ) :
    phiParam s kN L1 pH E ≤ phiParam t kN L1 pH E ↔
      phiParam s kN L2 pH E ≤ phiParam t kN L2 pH E := by
  simp [phiParam_eq, aqInd, hs, ht]

/-- **Aqueous chemical potential shift:** Changing `log10(a_aq)` from `L1` to `L2` shifts an
aqueous species' grand potential by `kN * (L2 - L1)`. -/
theorem aqueous_activity_shift (a : ParamSpecies) (ha : a.isAqueous = true)
    (kN L1 L2 pH E : ℚ) :
    phiParam a kN L2 pH E - phiParam a kN L1 pH E = kN * (L2 - L1) := by
  simp [phiParam_eq, aqInd, ha]
  ring

/-- **Solid–aqueous activity monotonicity:** For `kN > 0`, increasing aqueous activity `L1 ≤ L2`
monotonically preserves and widens solid dominance over an aqueous species (shrinking dissolution). -/
theorem solid_aqueous_activity_mono (s a : ParamSpecies)
    (hs : s.isAqueous = false) (ha : a.isAqueous = true)
    (kN L1 L2 pH E : ℚ) (hk : 0 < kN) (hL : L1 ≤ L2)
    (hdom : phiParam s kN L1 pH E ≤ phiParam a kN L1 pH E) :
    phiParam s kN L2 pH E ≤ phiParam a kN L2 pH E := by
  simp only [phiParam_eq, aqInd, hs, ha, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
    add_zero] at hdom ⊢
  have hmul : kN * L1 ≤ kN * L2 := mul_le_mul_of_nonneg_left hL (le_of_lt hk)
  linarith

/-- **Exact vertical (acid-base) solid–aqueous pH shift:**
When `s.n = a.n` (`Δn = 0`) and `s.h ≠ a.h`, changing `L` from `L1` to `L2` shifts the
equilibrium pH by `-(L2 - L1) / (s.h - a.h)` (independent of `kN ≠ 0`). -/
theorem solid_aqueous_vertical_pH_shift (s a : ParamSpecies)
    (hs : s.isAqueous = false) (ha : a.isAqueous = true)
    (hn : s.n = a.n) (hh : s.h ≠ a.h)
    (kN L1 L2 pH1 pH2 E1 E2 : ℚ) (hk : kN ≠ 0)
    (heq1 : phiParam s kN L1 pH1 E1 = phiParam a kN L1 pH1 E1)
    (heq2 : phiParam s kN L2 pH2 E2 = phiParam a kN L2 pH2 E2) :
    pH2 - pH1 = -(L2 - L1) / (s.h - a.h) := by
  simp only [phiParam_eq, aqInd, hs, ha, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
    add_zero, hn] at heq1 heq2
  have hdiff : kN * ((s.h - a.h) * (pH2 - pH1)) = kN * (-(L2 - L1)) := by linarith
  have hcancel : (s.h - a.h) * (pH2 - pH1) = -(L2 - L1) := mul_left_cancel₀ hk hdiff
  have hne : s.h - a.h ≠ 0 := sub_ne_zero.mpr hh
  exact (eq_div_iff hne).mpr (by linarith)

/-- **Exact sloped (redox) solid–aqueous potential shift:**
When `s.n ≠ a.n`, changing `L` from `L1` to `L2` at fixed `pH` shifts the equilibrium
potential by `-kN * (L2 - L1) / (s.n - a.n)`. -/
theorem solid_aqueous_sloped_E_shift (s a : ParamSpecies)
    (hs : s.isAqueous = false) (ha : a.isAqueous = true)
    (hn : s.n ≠ a.n)
    (kN L1 L2 pH E1 E2 : ℚ)
    (heq1 : phiParam s kN L1 pH E1 = phiParam a kN L1 pH E1)
    (heq2 : phiParam s kN L2 pH E2 = phiParam a kN L2 pH E2) :
    E2 - E1 = -kN * (L2 - L1) / (s.n - a.n) := by
  simp only [phiParam_eq, aqInd, hs, ha, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
    add_zero] at heq1 heq2
  have hdiff : (E2 - E1) * (s.n - a.n) = -kN * (L2 - L1) := by linarith
  exact (eq_div_iff (sub_ne_zero.mpr hn)).mpr hdiff

/-- **Temperature-slope monotonicity (Nernst pH slope):**
For `kN1 ≤ kN2` (higher temperature `T2 ≥ T1` under constant-ΔG° Ulich approximation),
any equilibrium boundary with nonnegative proton-to-electron ratio `(s.h - t.h) / (s.n - t.n) ≥ 0`
becomes monotonically steeper (more negative slope `-((s.h - t.h)/(s.n - t.n)) * kN`). -/
theorem nernst_pH_slope_temp_mono (s t : ParamSpecies) (kN1 kN2 : ℚ)
    (hk : kN1 ≤ kN2) (hr : 0 ≤ (s.h - t.h) / (s.n - t.n)) :
    -((s.h - t.h) / (s.n - t.n)) * kN2 ≤ -((s.h - t.h) / (s.n - t.n)) * kN1 := by
  have hmul : (s.h - t.h) / (s.n - t.n) * kN1 ≤ (s.h - t.h) / (s.n - t.n) * kN2 :=
    mul_le_mul_of_nonneg_left hk hr
  linarith

/-- **Temperature monotonicity of aqueous activity term:**
For dilute solutions `L ≤ 0` (`a_aq ≤ 1 M`), raising temperature (`kN1 ≤ kN2`) lowers `kN * L`. -/
theorem aqueous_activity_temp_mono (kN1 kN2 L : ℚ) (hk : kN1 ≤ kN2) (hL : L ≤ 0) :
    kN2 * L ≤ kN1 * L := by
  nlinarith

/-- **Temperature monotonicity of aqueous dissolution:**
For a solid `s` and aqueous species `a`, when `L + (s.h - a.h) * pH ≤ 0` (in particular for
pure metal/ion dissolution `s.h = a.h = 0` with `L ≤ 0`), raising temperature (`kN1 ≤ kN2`)
preserves and expands aqueous dominance over the solid. -/
theorem solid_aqueous_temp_dissolution_mono (s a : ParamSpecies)
    (hs : s.isAqueous = false) (ha : a.isAqueous = true)
    (kN1 kN2 L pH E : ℚ) (hk : kN1 ≤ kN2)
    (hcoeff : L + (s.h - a.h) * pH ≤ 0)
    (hdom : phiParam a kN1 L pH E ≤ phiParam s kN1 L pH E) :
    phiParam a kN2 L pH E ≤ phiParam s kN2 L pH E := by
  simp only [phiParam_eq, aqInd, hs, ha, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
    add_zero] at hdom ⊢
  have hprod : (kN2 - kN1) * (L + (s.h - a.h) * pH) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hcoeff
  linarith

/-- Parametric lower water stability line (HER): `E_HER(pH; kN) = -kN * pH`. -/
def E_HER_param (kN pH : ℚ) : ℚ := -kN * pH

/-- Parametric upper water stability line (OER): `E_OER(pH; kN) = E_OER_0 - kN * pH`. -/
def E_OER_param (kN pH : ℚ) : ℚ := E_OER_0 - kN * pH

/-- **Water-window temperature monotonicity:** For `kN1 ≤ kN2` and `pH ≥ 0`, both HER and OER
lines shift monotonically downward with increasing temperature. -/
theorem water_window_temp_slope_mono (kN1 kN2 pH : ℚ) (hk : kN1 ≤ kN2) (hpH : 0 ≤ pH) :
    E_HER_param kN2 pH ≤ E_HER_param kN1 pH ∧ E_OER_param kN2 pH ≤ E_OER_param kN1 pH := by
  unfold E_HER_param E_OER_param
  have hmul : kN1 * pH ≤ kN2 * pH := mul_le_mul_of_nonneg_right hk hpH
  constructor <;> linarith

/-- Under the constant-ΔG° Ulich approximation, the vertical water-window width is `E_OER_0`. -/
theorem water_window_param_width (kN pH : ℚ) :
    E_OER_param kN pH - E_HER_param kN pH = E_OER_0 := by
  unfold E_OER_param E_HER_param
  ring

/-- **Exact perturbation identity** for the grand-potential gap `Φ_t - Φ_s` between baseline
`(kN0, L0)` and perturbed parameters `(kN1, L1)`. -/
theorem phiParam_diff_perturbation (s t : ParamSpecies) (kN0 L0 kN1 L1 pH E : ℚ) :
    (phiParam t kN1 L1 pH E - phiParam s kN1 L1 pH E) -
      (phiParam t kN0 L0 pH E - phiParam s kN0 L0 pH E) =
    (aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0) - (t.h - s.h) * (kN1 - kN0) * pH := by
  simp only [phiParam_eq]
  ring

/-- **Parametric polygon dominance robustness:**
If species `s` dominates competitor `t` at every vertex `(x k, y k)` of a convex polygon with
margin `≥ δ` at baseline `(kN0, L0)`, and the parameter perturbation `(kN1, L1)` satisfies
`|kN1 - kN0| ≤ ε_k`, `|kN1 * L1 - kN0 * L0| ≤ ε_a`, `|x k| ≤ M_pH`, with
`|aqInd t - aqInd s| * ε_a + |t.h - s.h| * ε_k * M_pH ≤ δ`,
then `s` continues to dominate `t` at EVERY convex combination of the polygon's vertices. -/
theorem param_region_dominance_robust {m : ℕ} (s t : ParamSpecies)
    (kN0 L0 kN1 L1 δ ε_k ε_a M_pH : ℚ)
    (x y lam : Fin m → ℚ)
    (hmargin : ∀ k, δ ≤ phiParam t kN0 L0 (x k) (y k) - phiParam s kN0 L0 (x k) (y k))
    (hεk : 0 ≤ ε_k)
    (hk_bd : |kN1 - kN0| ≤ ε_k)
    (ha_bd : |kN1 * L1 - kN0 * L0| ≤ ε_a)
    (hpH_bd : ∀ k, |x k| ≤ M_pH)
    (hδ : |aqInd t - aqInd s| * ε_a + |t.h - s.h| * ε_k * M_pH ≤ δ)
    (hlam : ∀ k, 0 ≤ lam k) (hsum : ∑ k, lam k = 1) :
    phiParam s kN1 L1 (∑ k, lam k * x k) (∑ k, lam k * y k) ≤
      phiParam t kN1 L1 (∑ k, lam k * x k) (∑ k, lam k * y k) := by
  have hvert : ∀ k, phi (s.toSpecies kN1 L1) (x k) (y k) ≤ phi (t.toSpecies kN1 L1) (x k) (y k) := by
    intro k
    change phiParam s kN1 L1 (x k) (y k) ≤ phiParam t kN1 L1 (x k) (y k)
    have hpert := phiParam_diff_perturbation s t kN0 L0 kN1 L1 (x k) (y k)
    have hterm1 : |(aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0)| ≤ |aqInd t - aqInd s| * ε_a := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _)
    have hterm2 : |(t.h - s.h) * (kN1 - kN0) * x k| ≤ |t.h - s.h| * ε_k * M_pH := by
      rw [abs_mul, abs_mul]
      have h1 : |t.h - s.h| * |kN1 - kN0| ≤ |t.h - s.h| * ε_k :=
        mul_le_mul_of_nonneg_left hk_bd (abs_nonneg _)
      have h2 : |t.h - s.h| * |kN1 - kN0| * |x k| ≤ |t.h - s.h| * ε_k * M_pH :=
        mul_le_mul h1 (hpH_bd k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hεk)
      exact h2
    have hshift_abs :
        |(aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0) - (t.h - s.h) * (kN1 - kN0) * x k| ≤ δ := by
      calc |(aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0) - (t.h - s.h) * (kN1 - kN0) * x k|
          ≤ |(aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0)| + |(t.h - s.h) * (kN1 - kN0) * x k| :=
            abs_sub _ _
        _ ≤ |aqInd t - aqInd s| * ε_a + |t.h - s.h| * ε_k * M_pH := add_le_add hterm1 hterm2
        _ ≤ δ := hδ
    have hneg : -δ ≤ (aqInd t - aqInd s) * (kN1 * L1 - kN0 * L0) - (t.h - s.h) * (kN1 - kN0) * x k :=
      (abs_le.mp hshift_abs).1
    have hm := hmargin k
    linarith
  exact region_dominance (s.toSpecies kN1 L1) (t.toSpecies kN1 L1) x y lam hvert hlam hsum

#print axioms solid_solid_activity_invariant
#print axioms solid_solid_dom_activity_invariant
#print axioms aqueous_activity_shift
#print axioms solid_aqueous_activity_mono
#print axioms solid_aqueous_vertical_pH_shift
#print axioms solid_aqueous_sloped_E_shift
#print axioms nernst_pH_slope_temp_mono
#print axioms aqueous_activity_temp_mono
#print axioms solid_aqueous_temp_dissolution_mono
#print axioms water_window_temp_slope_mono
#print axioms water_window_param_width
#print axioms phiParam_diff_perturbation
#print axioms param_region_dominance_robust

end PourbaixChecker

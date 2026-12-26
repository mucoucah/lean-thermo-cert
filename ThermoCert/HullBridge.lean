/-
Phase 3 bridge: turns the Boolean certificate checks of the Phase 2 `Cert_*` files
into the hypotheses of the general soundness theorems in `HullChecker.lean`, so the
kernel derives the hull statements themselves for the concrete data.

Binary phases are `(x, E)`; ternary phases are `(x, y, E)`.
-/
import ThermoCert.HullChecker

namespace HullBridge

open Finset HullChecker

lemma sum_get {α : Type} (l : List α) (f : α → ℚ) : ∑ i : Fin l.length, f l[i.1] = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    erw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

/-! ### Binary -/

abbrev Ph1 := ℚ × ℚ
abbrev Vc1 := ℚ × ℚ × ℚ          -- (vx, vE, weight)
abbrev Pl1 := ℚ × ℚ
abbrev Dc1 := Ph1 × Pl1 × List Vc1  -- ((x, E), plane, vertices)

def xF1 (pts : List Ph1) : Fin pts.length → ℚ := fun i => pts[i.1].1
def eF1 (pts : List Ph1) : Fin pts.length → ℚ := fun i => pts[i.1].2

def suppB1 (pts : List Ph1) (pl : Pl1) : Bool :=
  pts.all fun p => decide (L1 pl.1 pl.2 p.1 ≤ p.2)

theorem supp1_of_bool (pts : List Ph1) (pl : Pl1) (h : suppB1 pts pl = true) :
    ∀ i, L1 pl.1 pl.2 (xF1 pts i) ≤ eF1 pts i := by
  intro i
  have hall : ∀ p ∈ pts, L1 pl.1 pl.2 p.1 ≤ p.2 := by
    simpa [suppB1] using h
  exact hall _ (List.getElem_mem i.2)

/-- Index of the vertex phase `(vx, vE)` in `pts`; `0` if absent or `pts` empty. -/
def vidx1 (pts : List Ph1) (t : Vc1) : ℕ :=
  if pts.idxOf (t.1, t.2.1) < pts.length then pts.idxOf (t.1, t.2.1) else 0

def vF1 (pts : List Ph1) (hne : 0 < pts.length) (vs : List Vc1) : Fin vs.length → Fin pts.length :=
  fun j =>
    if h : vidx1 pts vs[j.1] < pts.length then ⟨vidx1 pts vs[j.1], h⟩ else ⟨0, hne⟩

lemma vidx1_eq (pts : List Ph1) (t : Vc1) (hm : ((t.1, t.2.1) : Ph1) ∈ pts) :
    vidx1 pts t = pts.idxOf (t.1, t.2.1) ∧ pts.idxOf ((t.1, t.2.1) : Ph1) < pts.length := by
  have hlt := List.idxOf_lt_length_iff.mpr hm
  exact ⟨if_pos hlt, hlt⟩

lemma vF1_get (pts : List Ph1) (hne : 0 < pts.length) (vs : List Vc1) (j : Fin vs.length)
    (hm : ((vs[j.1].1, vs[j.1].2.1) : Ph1) ∈ pts) :
    pts[(vF1 pts hne vs j).1] = (vs[j.1].1, vs[j.1].2.1) := by
  obtain ⟨heq, hlt⟩ := vidx1_eq pts vs[j.1] hm
  have hv : (vF1 pts hne vs j).1 = pts.idxOf ((vs[j.1].1, vs[j.1].2.1) : Ph1) := by
    simp only [vF1, heq, dif_pos hlt]
  have h1 : pts[(vF1 pts hne vs j).1]'(vF1 pts hne vs j).2 = pts[pts.idxOf ((vs[j.1].1, vs[j.1].2.1) : Ph1)]'hlt :=
    getElem_congr_idx hv
  rw [h1]
  exact List.idxOf_get hlt

/-- Boolean check for one binary decomposition record. Includes membership of each vertex
phase `(vx, vE)` in `pts` and membership of the plane in the certified plane list. -/
def checkE2E1 (pts : List Ph1) (planes : List Pl1) (d : Dc1) : Bool :=
  let pl := d.2.1
  let vs := d.2.2
  planes.contains pl &&
  vs.all (fun t => pts.contains (t.1, t.2.1)) &&
  vs.all (fun t => decide (0 ≤ t.2.2)) &&
  decide ((vs.map fun t => t.2.2).sum = 1) &&
  decide ((vs.map fun t => t.2.2 * t.1).sum = d.1.1) &&
  vs.all (fun t => decide (L1 pl.1 pl.2 t.1 = t.2.1))

/-- **End-to-end tight decomposition, binary.** From the Boolean checks, the decomposition's
mixture energy equals `L(x_p)` and is ≤ every convex-combination energy of the dataset at `x_p`;
hence the hull energy at `x_p` is `L(x_p)` and the energy above hull is exactly `E_p - L(x_p)`. -/
theorem e2e_tight1 (pts : List Ph1) (hne : 0 < pts.length) (planes : List Pl1)
    (hplanes : planes.all (suppB1 pts) = true)
    (d : Dc1) (hd : checkE2E1 pts planes d = true) :
    (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 pts (vF1 pts hne d.2.2 j)) = L1 d.2.1.1 d.2.1.2 d.1.1 ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 pts i = d.1.1 →
      (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 pts (vF1 pts hne d.2.2 j)) ≤ ∑ i, mu i * eF1 pts i) ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 pts i = d.1.1 →
      L1 d.2.1.1 d.2.1.2 d.1.1 ≤ ∑ i, mu i * eF1 pts i) := by
  simp only [checkE2E1, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨hpl, hmem⟩, hnn⟩, hsum⟩, hx⟩, hface⟩ := hd
  have hplmem : d.2.1 ∈ planes := by simpa using hpl
  have hsuppB : suppB1 pts d.2.1 = true := by
    have := (List.all_eq_true.mp hplanes) _ hplmem
    exact this
  have hsupp := supp1_of_bool pts d.2.1 hsuppB
  have hmem' : ∀ t ∈ d.2.2, ((t.1, t.2.1) : Ph1) ∈ pts := by simpa using hmem
  have hnn' : ∀ t ∈ d.2.2, 0 ≤ t.2.2 := by simpa using hnn
  have hface' : ∀ t ∈ d.2.2, L1 d.2.1.1 d.2.1.2 t.1 = t.2.1 := by simpa using hface
  let lam : Fin d.2.2.length → ℚ := fun j => d.2.2[j.1].2.2
  have hget : ∀ j : Fin d.2.2.length, pts[(vF1 pts hne d.2.2 j).1] = (d.2.2[j.1].1, d.2.2[j.1].2.1) :=
    fun j => vF1_get pts hne d.2.2 j (hmem' _ (List.getElem_mem j.2))
  have hT := tight_decomposition_line (xF1 pts) (eF1 pts) d.2.1.1 d.2.1.2 hsupp
    (vF1 pts hne d.2.2) lam
    (fun j => hnn' _ (List.getElem_mem j.2))
    (by
      have := sum_get d.2.2 (fun t => t.2.2)
      simp only [lam]
      rw [this, hsum])
    d.1.1
    (by
      have := sum_get d.2.2 (fun t => t.2.2 * t.1)
      rw [← hx, ← this]
      apply Finset.sum_congr rfl
      intro j _
      simp only [xF1]
      rw [hget j])
    (fun j => by
      have hf := hface' _ (List.getElem_mem j.2)
      simp only [xF1, eF1]
      rw [hget j]
      exact hf)
  refine ⟨?_, ?_, ?_⟩
  · convert hT.1 using 2
    simp [lam, List.getElem_map]
  · intro mu h1 h2 h3
    convert hT.2 mu h1 h2 h3 using 2
    simp [lam, List.getElem_map]
  · intro mu h1 h2 h3
    exact supporting_line_lower_bound (xF1 pts) (eF1 pts) mu d.2.1.1 d.2.1.2 d.1.1 hsupp h1 h2 h3

/-- **End-to-end on-hull certification, binary.** If a phase `p` of the dataset lies on a certified
supporting line, its energy is ≤ every convex-combination energy at its composition. -/
theorem e2e_on_hull1 (pts : List Ph1) (planes : List Pl1)
    (hplanes : planes.all (suppB1 pts) = true)
    (pl : Pl1) (hpl : pl ∈ planes) (p : Ph1) (hp : p ∈ pts)
    (hon : L1 pl.1 pl.2 p.1 = p.2) :
    ∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 pts i = p.1 → p.2 ≤ ∑ i, mu i * eF1 pts i := by
  have hsuppB : suppB1 pts pl = true := (List.all_eq_true.mp hplanes) _ hpl
  have hsupp := supp1_of_bool pts pl hsuppB
  intro mu h1 h2 h3
  have := supporting_line_lower_bound (xF1 pts) (eF1 pts) mu pl.1 pl.2 p.1 hsupp h1 h2 h3
  linarith

/-- **End-to-end supporting-line lower bound, binary.** -/
theorem e2e_lower1 (pts : List Ph1) (planes : List Pl1)
    (hplanes : planes.all (suppB1 pts) = true)
    (pl : Pl1) (hpl : pl ∈ planes) :
    ∀ (x0 : ℚ) (mu : Fin pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 pts i = x0 → L1 pl.1 pl.2 x0 ≤ ∑ i, mu i * eF1 pts i := by
  have hsuppB : suppB1 pts pl = true := (List.all_eq_true.mp hplanes) _ hpl
  have hsupp := supp1_of_bool pts pl hsuppB
  intro x0 mu h1 h2 h3
  exact supporting_line_lower_bound (xF1 pts) (eF1 pts) mu pl.1 pl.2 x0 hsupp h1 h2 h3


/-! ### Ternary -/

abbrev Ph2 := ℚ × ℚ × ℚ
abbrev Vc2 := ℚ × ℚ × ℚ × ℚ      -- (vx, vy, vE, weight)
abbrev Pl2 := ℚ × ℚ × ℚ
abbrev Dc2 := Ph2 × Pl2 × List Vc2  -- ((x, y, E), plane, vertices)

def xF2 (pts : List Ph2) : Fin pts.length → ℚ := fun i => pts[i.1].1
def yF2 (pts : List Ph2) : Fin pts.length → ℚ := fun i => pts[i.1].2.1
def eF2 (pts : List Ph2) : Fin pts.length → ℚ := fun i => pts[i.1].2.2

def suppB2 (pts : List Ph2) (pl : Pl2) : Bool :=
  pts.all fun p => decide (L2 pl.1 pl.2.1 pl.2.2 p.1 p.2.1 ≤ p.2.2)

theorem supp2_of_bool (pts : List Ph2) (pl : Pl2) (h : suppB2 pts pl = true) :
    ∀ i, L2 pl.1 pl.2.1 pl.2.2 (xF2 pts i) (yF2 pts i) ≤ eF2 pts i := by
  intro i
  have hall : ∀ p ∈ pts, L2 pl.1 pl.2.1 pl.2.2 p.1 p.2.1 ≤ p.2.2 := by
    simpa [suppB2] using h
  exact hall _ (List.getElem_mem i.2)

def vkey2 (t : Vc2) : Ph2 := (t.1, t.2.1, t.2.2.1)

def vidx2 (pts : List Ph2) (t : Vc2) : ℕ :=
  if pts.idxOf (vkey2 t) < pts.length then pts.idxOf (vkey2 t) else 0

def vF2 (pts : List Ph2) (hne : 0 < pts.length) (vs : List Vc2) : Fin vs.length → Fin pts.length :=
  fun j =>
    if h : vidx2 pts vs[j.1] < pts.length then ⟨vidx2 pts vs[j.1], h⟩ else ⟨0, hne⟩

lemma vidx2_eq (pts : List Ph2) (t : Vc2) (hm : vkey2 t ∈ pts) :
    vidx2 pts t = pts.idxOf (vkey2 t) ∧ pts.idxOf (vkey2 t) < pts.length := by
  have hlt := List.idxOf_lt_length_iff.mpr hm
  exact ⟨if_pos hlt, hlt⟩

lemma vF2_get (pts : List Ph2) (hne : 0 < pts.length) (vs : List Vc2) (j : Fin vs.length)
    (hm : vkey2 vs[j.1] ∈ pts) :
    pts[(vF2 pts hne vs j).1] = vkey2 vs[j.1] := by
  obtain ⟨heq, hlt⟩ := vidx2_eq pts vs[j.1] hm
  have hv : (vF2 pts hne vs j).1 = pts.idxOf (vkey2 vs[j.1]) := by
    simp only [vF2, heq, dif_pos hlt]
  have h1 : pts[(vF2 pts hne vs j).1]'(vF2 pts hne vs j).2 = pts[pts.idxOf (vkey2 vs[j.1])]'hlt :=
    getElem_congr_idx hv
  rw [h1]
  exact List.idxOf_get hlt

/-- Boolean check for one ternary decomposition record, including vertex membership in `pts`
and plane membership in the certified plane list. -/
def checkE2E2 (pts : List Ph2) (planes : List Pl2) (d : Dc2) : Bool :=
  let pl := d.2.1
  let vs := d.2.2
  planes.contains pl &&
  vs.all (fun t => pts.contains (vkey2 t)) &&
  vs.all (fun t => decide (0 ≤ t.2.2.2)) &&
  decide ((vs.map fun t => t.2.2.2).sum = 1) &&
  decide ((vs.map fun t => t.2.2.2 * t.1).sum = d.1.1) &&
  decide ((vs.map fun t => t.2.2.2 * t.2.1).sum = d.1.2.1) &&
  vs.all (fun t => decide (L2 pl.1 pl.2.1 pl.2.2 t.1 t.2.1 = t.2.2.1))

/-- **End-to-end tight decomposition, ternary.** -/
theorem e2e_tight2 (pts : List Ph2) (hne : 0 < pts.length) (planes : List Pl2)
    (hplanes : planes.all (suppB2 pts) = true)
    (d : Dc2) (hd : checkE2E2 pts planes d = true) :
    (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne d.2.2 j)) =
      L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = d.1.1 → ∑ i, mu i * yF2 pts i = d.1.2.1 →
      (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne d.2.2 j)) ≤ ∑ i, mu i * eF2 pts i) ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = d.1.1 → ∑ i, mu i * yF2 pts i = d.1.2.1 →
      L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ≤ ∑ i, mu i * eF2 pts i) := by
  simp only [checkE2E2, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨hpl, hmem⟩, hnn⟩, hsum⟩, hx⟩, hy⟩, hface⟩ := hd
  have hplmem : d.2.1 ∈ planes := by simpa using hpl
  have hsuppB : suppB2 pts d.2.1 = true := (List.all_eq_true.mp hplanes) _ hplmem
  have hsupp := supp2_of_bool pts d.2.1 hsuppB
  have hmem' : ∀ t ∈ d.2.2, vkey2 t ∈ pts := by simpa using hmem
  have hnn' : ∀ t ∈ d.2.2, 0 ≤ t.2.2.2 := by simpa using hnn
  have hface' : ∀ t ∈ d.2.2, L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 t.1 t.2.1 = t.2.2.1 := by simpa using hface
  let lam : Fin d.2.2.length → ℚ := fun j => d.2.2[j.1].2.2.2
  have hget : ∀ j : Fin d.2.2.length, pts[(vF2 pts hne d.2.2 j).1] = vkey2 d.2.2[j.1] :=
    fun j => vF2_get pts hne d.2.2 j (hmem' _ (List.getElem_mem j.2))
  have hT := tight_decomposition_plane (xF2 pts) (yF2 pts) (eF2 pts)
    d.2.1.1 d.2.1.2.1 d.2.1.2.2 hsupp
    (vF2 pts hne d.2.2) lam
    (fun j => hnn' _ (List.getElem_mem j.2))
    (by
      have := sum_get d.2.2 (fun t => t.2.2.2)
      simp only [lam]
      rw [this, hsum])
    d.1.1 d.1.2.1
    (by
      have := sum_get d.2.2 (fun t => t.2.2.2 * t.1)
      rw [← hx, ← this]
      apply Finset.sum_congr rfl
      intro j _
      simp only [xF2]
      rw [hget j]
      rfl)
    (by
      have := sum_get d.2.2 (fun t => t.2.2.2 * t.2.1)
      rw [← hy, ← this]
      apply Finset.sum_congr rfl
      intro j _
      simp only [yF2]
      rw [hget j]
      rfl)
    (fun j => by
      have hf := hface' _ (List.getElem_mem j.2)
      simp only [xF2, yF2, eF2]
      rw [hget j]
      exact hf)
  refine ⟨?_, ?_, ?_⟩
  · convert hT.1 using 2
    simp [lam, List.getElem_map]
  · intro mu h1 h2 h3 h4
    convert hT.2 mu h1 h2 h3 h4 using 2
    simp [lam, List.getElem_map]
  · intro mu h1 h2 h3 h4
    exact supporting_plane_lower_bound (xF2 pts) (yF2 pts) (eF2 pts) mu
      d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 hsupp h1 h2 h3 h4

/-- **End-to-end on-hull certification, ternary.** -/
theorem e2e_on_hull2 (pts : List Ph2) (planes : List Pl2)
    (hplanes : planes.all (suppB2 pts) = true)
    (pl : Pl2) (hpl : pl ∈ planes) (p : Ph2)
    (hon : L2 pl.1 pl.2.1 pl.2.2 p.1 p.2.1 = p.2.2) :
    ∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = p.1 → ∑ i, mu i * yF2 pts i = p.2.1 →
      p.2.2 ≤ ∑ i, mu i * eF2 pts i := by
  have hsuppB : suppB2 pts pl = true := (List.all_eq_true.mp hplanes) _ hpl
  have hsupp := supp2_of_bool pts pl hsuppB
  intro mu h1 h2 h3 h4
  have := supporting_plane_lower_bound (xF2 pts) (yF2 pts) (eF2 pts) mu
    pl.1 pl.2.1 pl.2.2 p.1 p.2.1 hsupp h1 h2 h3 h4
  linarith

/-- **End-to-end supporting-plane lower bound, ternary.** -/
theorem e2e_lower2 (pts : List Ph2) (planes : List Pl2)
    (hplanes : planes.all (suppB2 pts) = true)
    (pl : Pl2) (hpl : pl ∈ planes) :
    ∀ (x0 y0 : ℚ) (mu : Fin pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = x0 → ∑ i, mu i * yF2 pts i = y0 →
      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 pts i := by
  have hsuppB : suppB2 pts pl = true := (List.all_eq_true.mp hplanes) _ hpl
  have hsupp := supp2_of_bool pts pl hsuppB
  intro x0 y0 mu h1 h2 h3 h4
  exact supporting_plane_lower_bound (xF2 pts) (yF2 pts) (eF2 pts) mu
    pl.1 pl.2.1 pl.2.2 x0 y0 hsupp h1 h2 h3 h4

#print axioms e2e_tight1
#print axioms e2e_on_hull1
#print axioms e2e_lower1
#print axioms e2e_tight2
#print axioms e2e_on_hull2
#print axioms e2e_lower2

end HullBridge

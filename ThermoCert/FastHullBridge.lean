/-
Phase 4 Fast End-to-End Hull Bridge.
Eliminates the O(|decs| * |pts|) list-scan bottleneck in Phase 3 `checkE2E2` by:
1. Reusing `Cert_*.decompositions_ok` for the exact-rational decomposition arithmetic,
2. Proving membership of the unique hull vertices in `pts` once via index witnesses (`rfl`),
3. Proving membership of every decomposition's plane in `planes` and every decomposition's
   vertices in `hverts` via index witnesses (`rfl`, zero rational arithmetic).

All proofs use 0 `sorry`, 0 `native_decide`, and standard axioms only.
-/
import ThermoCert.HullBridge

namespace FastHullBridge

open Finset HullChecker HullBridge

abbrev RawDc2 := ℚ × ℚ × ℚ × Pl2 × List Vc2 × ℚ

def toDc2 (d : RawDc2) : Dc2 :=
  ((d.1, d.2.1, d.2.2.1), d.2.2.2.1, d.2.2.2.2.1)

/-- Matches `Cert_*.checkDec` definitionally. -/
def checkDecCore (d : RawDc2) : Bool :=
  let x := d.1; let y := d.2.1; let pl := d.2.2.2.1; let vs := d.2.2.2.2.1
  vs.all (fun t => decide (0 ≤ t.2.2.2)) &&
  decide ((vs.map fun t => t.2.2.2).sum = 1) &&
  decide ((vs.map fun t => t.2.2.2 * t.1).sum = x) &&
  decide ((vs.map fun t => t.2.2.2 * t.2.1).sum = y) &&
  vs.all (fun t => decide (L2 pl.1 pl.2.1 pl.2.2 t.1 t.2.1 = t.2.2.1)) &&
  decide ((vs.map fun t => t.2.2.2 * t.2.2.1).sum = L2 pl.1 pl.2.1 pl.2.2 x y)

/-- If `idx.map (fun i => l[i]?) = targets.map some`, then every element of `targets` is in `l`. -/
lemma mem_of_idx_map {α : Type} (l targets : List α) (idx : List ℕ)
    (h : idx.map (fun i => l[i]?) = targets.map some) :
    ∀ x ∈ targets, x ∈ l := by
  intro x hx
  have hs : some x ∈ targets.map some := List.mem_map_of_mem hx
  rw [← h] at hs
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hs
  exact List.mem_of_getElem? hi

/-- Nested version for a list of lists of targets (decomposition vertices). -/
lemma mem_nested_of_idx_map {α : Type} (l : List α) (targets : List (List α)) (idxs : List (List ℕ))
    (h : idxs.map (fun is => is.map (fun i => l[i]?)) = targets.map (fun ts => ts.map some)) :
    ∀ ts ∈ targets, ∀ x ∈ ts, x ∈ l := by
  intro ts hts x hx
  have hts' : ts.map some ∈ targets.map (fun ts => ts.map some) := List.mem_map_of_mem hts
  rw [← h] at hts'
  obtain ⟨is, _, his⟩ := List.mem_map.mp hts'
  exact mem_of_idx_map l ts is his x hx

/-- Direct end-to-end tight decomposition from:
  - `hplanes`: all planes in `planes` support `pts`,
  - `hpl_mem`: `d.plane ∈ planes`,
  - `hvs_mem`: every vertex of `d` is in `pts`,
  - `hdec`: `checkDecCore d = true` (already proved in `Cert_*.decompositions_ok`). -/
theorem e2e_tight2_fast (pts : List Ph2) (hne : 0 < pts.length) (planes : List Pl2)
    (hplanes : planes.all (suppB2 pts) = true)
    (d : RawDc2)
    (hpl_mem : d.2.2.2.1 ∈ planes)
    (hvs_mem : ∀ t ∈ d.2.2.2.2.1, vkey2 t ∈ pts)
    (hdec : checkDecCore d = true) :
    let dc := toDc2 d
    (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne dc.2.2 j)) =
      L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = dc.1.1 → ∑ i, mu i * yF2 pts i = dc.1.2.1 →
      (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne dc.2.2 j)) ≤ ∑ i, mu i * eF2 pts i) ∧
    (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 pts i = dc.1.1 → ∑ i, mu i * yF2 pts i = dc.1.2.1 →
      L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ≤ ∑ i, mu i * eF2 pts i) := by
  dsimp only [toDc2]
  have hsuppB : suppB2 pts d.2.2.2.1 = true := (List.all_eq_true.mp hplanes) _ hpl_mem
  have hsupp := supp2_of_bool pts d.2.2.2.1 hsuppB
  simp only [checkDecCore, Bool.and_eq_true, decide_eq_true_eq] at hdec
  obtain ⟨⟨⟨⟨⟨hnn, hsum⟩, hx⟩, hy⟩, hface⟩, _⟩ := hdec
  have hnn' : ∀ t ∈ d.2.2.2.2.1, 0 ≤ t.2.2.2 := by simpa using hnn
  have hface' : ∀ t ∈ d.2.2.2.2.1, L2 d.2.2.2.1.1 d.2.2.2.1.2.1 d.2.2.2.1.2.2 t.1 t.2.1 = t.2.2.1 := by
    simpa using hface
  let vs := d.2.2.2.2.1
  let lam : Fin vs.length → ℚ := fun j => vs[j.1].2.2.2
  have hget : ∀ j : Fin vs.length, pts[(vF2 pts hne vs j).1] = vkey2 vs[j.1] :=
    fun j => vF2_get pts hne vs j (hvs_mem _ (List.getElem_mem j.2))
  have hT := tight_decomposition_plane (xF2 pts) (yF2 pts) (eF2 pts)
    d.2.2.2.1.1 d.2.2.2.1.2.1 d.2.2.2.1.2.2 hsupp
    (vF2 pts hne vs) lam
    (fun j => hnn' _ (List.getElem_mem j.2))
    (by
      have := sum_get vs (fun t => t.2.2.2)
      simp only [lam]
      rw [this, hsum])
    d.1 d.2.1
    (by
      have := sum_get vs (fun t => t.2.2.2 * t.1)
      rw [← hx, ← this]
      apply Finset.sum_congr rfl
      intro j _
      simp only [xF2]
      rw [hget j]
      rfl)
    (by
      have := sum_get vs (fun t => t.2.2.2 * t.2.1)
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
    simp [lam, vs, List.getElem_map]
  · intro mu h1 h2 h3 h4
    convert hT.2 mu h1 h2 h3 h4 using 2
    simp [lam, vs, List.getElem_map]
  · intro mu h1 h2 h3 h4
    exact supporting_plane_lower_bound (xF2 pts) (yF2 pts) (eF2 pts) mu
      d.2.2.2.1.1 d.2.2.2.1.2.1 d.2.2.2.1.2.2 d.1 d.2.1 hsupp h1 h2 h3 h4

/-- Batch theorem: given index witnesses for `hverts ⊆ pts`, `decs.planes ⊆ planes`, and
`decs.verts ⊆ hverts`, plus `decs.all checkDecCore = true`, proves tight decomposition
for EVERY phase in `decs.map toDc2`. -/
theorem e2e_tight2_all_fast (pts : List Ph2) (hne : 0 < pts.length) (planes : List Pl2)
    (hplanes : planes.all (suppB2 pts) = true)
    (hverts : List Ph2) (hvIdx : List ℕ)
    (h_hv : hvIdx.map (fun i => pts[i]?) = hverts.map some)
    (decs : List RawDc2)
    (hdecs : decs.all checkDecCore = true)
    (plIdx : List ℕ)
    (h_pl : plIdx.map (fun i => planes[i]?) = decs.map (fun d => some d.2.2.2.1))
    (vsIdx : List (List ℕ))
    (h_vs : vsIdx.map (fun is => is.map (fun i => hverts[i]?)) =
            decs.map (fun d => d.2.2.2.2.1.map (fun t => some (vkey2 t)))) :
    ∀ dc ∈ decs.map toDc2,
      (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne dc.2.2 j)) =
        L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ∧
      (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 pts i = dc.1.1 → ∑ i, mu i * yF2 pts i = dc.1.2.1 →
        (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne dc.2.2 j)) ≤ ∑ i, mu i * eF2 pts i) ∧
      (∀ mu : Fin pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 pts i = dc.1.1 → ∑ i, mu i * yF2 pts i = dc.1.2.1 →
        L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ≤ ∑ i, mu i * eF2 pts i) ∧
      dc.1.2.2 - (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 pts (vF2 pts hne dc.2.2 j)) =
        dc.1.2.2 - L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 := by
  have h_hv_mem : ∀ v ∈ hverts, v ∈ pts := mem_of_idx_map pts hverts hvIdx h_hv
  have h_pl_mem : ∀ pl ∈ decs.map (fun d => d.2.2.2.1), pl ∈ planes := by
    have h_pl' : plIdx.map (fun i => planes[i]?) = (decs.map (fun d => d.2.2.2.1)).map some := by
      simpa [List.map_map, Function.comp_def] using h_pl
    exact mem_of_idx_map planes (decs.map (fun d => d.2.2.2.1)) plIdx h_pl'
  have h_vs_mem : ∀ ts ∈ decs.map (fun d => d.2.2.2.2.1.map vkey2), ∀ v ∈ ts, v ∈ hverts := by
    have h_vs' : vsIdx.map (fun is => is.map (fun i => hverts[i]?)) =
                 (decs.map (fun d => d.2.2.2.2.1.map vkey2)).map (fun ts => ts.map some) := by
      simpa [List.map_map, Function.comp_def] using h_vs
    exact mem_nested_of_idx_map hverts (decs.map (fun d => d.2.2.2.2.1.map vkey2)) vsIdx h_vs'
  intro dc hdc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hdc
  have hpl_d : d.2.2.2.1 ∈ planes := h_pl_mem _ (List.mem_map_of_mem hd)
  have hvs_d : ∀ t ∈ d.2.2.2.2.1, vkey2 t ∈ pts := by
    intro t ht
    have hv_in_hverts : vkey2 t ∈ hverts :=
      h_vs_mem _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem ht)
    exact h_hv_mem _ hv_in_hverts
  have hdec_d : checkDecCore d = true := (List.all_eq_true.mp hdecs) d hd
  obtain ⟨h1, h2, h3⟩ := e2e_tight2_fast pts hne planes hplanes d hpl_d hvs_d hdec_d
  exact ⟨h1, h2, h3, by rw [h1]⟩

#print axioms e2e_tight2_fast
#print axioms e2e_tight2_all_fast

end FastHullBridge

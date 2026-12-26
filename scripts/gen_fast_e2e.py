#!/usr/bin/env python3
import re, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P3 = os.path.join(ROOT, "ThermoCert", "Hull")
P4 = P3
HULLV_DIR = os.path.join(ROOT, "scripts", "inputs")

def split_top_level(s, sep=','):
    res, cur, depth = [], [], 0
    for ch in s:
        if ch in '([':
            depth += 1
            cur.append(ch)
        elif ch in ')]':
            depth -= 1
            cur.append(ch)
        elif ch == sep and depth == 0:
            res.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        t = ''.join(cur).strip()
        if t:
            res.append(t)
    return res

def unwrap_parens(s):
    s = s.strip()
    if s.startswith('(') and s.endswith(')'):
        depth = 0
        for i, ch in enumerate(s):
            if ch in '([': depth += 1
            elif ch in ')]': depth -= 1
            if depth == 0 and i < len(s) - 1:
                return s
        return s[1:-1].strip()
    return s

def gen(name):
    cert_path = os.path.join(P3, f"Cert_{name}.lean")
    v0_path = os.path.join(HULLV_DIR, f"E2E_{name}.v0.lean")
    s = open(cert_path).read()

    m_pts = re.search(r"def pts : List .*? := \[(.*?)\]\n\n", s, re.S)
    m_pl = re.search(r"def planes : List .*? := \[(.*?)\]\n\n", s, re.S)
    m_decs = re.search(r"def decs : List .*? := \[(.*?)\]\n\n", s, re.S)
    assert m_pts and m_pl and m_decs, f"parse failed for {name}"

    pts = split_top_level(m_pts.group(1))
    planes = split_top_level(m_pl.group(1))
    decs = split_top_level(m_decs.group(1))

    pt_to_idx = {p: i for i, p in enumerate(pts)}
    pl_to_idx = {p: i for i, p in enumerate(planes)}

    # Parse hullv from v0
    v0 = open(v0_path).read()
    m_hv = re.search(r"def hullv : List \(Ph2 × Pl2\) := \[(.*?)\]\n", v0, re.S)
    assert m_hv, f"hullv not found in {v0_path}"
    hullv_items = split_top_level(m_hv.group(1))
    hullv_pts = []
    hullv_pl_idxs = []
    hullv_pt_idxs = []
    for item in hullv_items:
        parts = split_top_level(unwrap_parens(item))
        assert len(parts) == 2
        v_str, pl_str = parts[0], parts[1]
        assert v_str in pt_to_idx, f"hullv pt not in pts: {v_str}"
        assert pl_str in pl_to_idx, f"hullv pl not in planes: {pl_str}"
        hullv_pts.append(v_str)
        hullv_pt_idxs.append(pt_to_idx[v_str])
        hullv_pl_idxs.append(pl_to_idx[pl_str])

    # Collect unique vertices used in decs (should be subset of hullv_pts; include any extras just in case)
    hverts = list(hullv_pts)
    hv_to_idx = {v: i for i, v in enumerate(hverts)}

    plIdx = []
    vsIdx = []
    for d in decs:
        # d is (x, y, E, pl, [v1, ...], rep)
        parts = split_top_level(unwrap_parens(d))
        assert len(parts) == 6, f"unexpected dec parts: {len(parts)}"
        pl_str = parts[3]
        vs_str = parts[4].strip()
        assert vs_str.startswith('[') and vs_str.endswith(']')
        assert pl_str in pl_to_idx, f"plane not found: {pl_str}"
        plIdx.append(pl_to_idx[pl_str])
        vs_items = split_top_level(vs_str[1:-1])
        cur_vs = []
        for t in vs_items:
            tparts = split_top_level(unwrap_parens(t))
            assert len(tparts) == 4
            vkey = f"({tparts[0]}, {tparts[1]}, {tparts[2]})"
            if vkey not in hv_to_idx:
                assert vkey in pt_to_idx, f"vkey not in pts: {vkey}"
                hv_to_idx[vkey] = len(hverts)
                hverts.append(vkey)
            cur_vs.append(hv_to_idx[vkey])
        vsIdx.append(cur_vs)

    hvIdx = [pt_to_idx[v] for v in hverts]

    C = f"Cert_{name}"
    out = f"""import ThermoCert.FastHullBridge
import ThermoCert.Hull.{C}

/-! Phase 4 Fast End-to-End hull theorems for {name} (ternary): {len(pts)} phases, {len(planes)} planes, {len(hverts)} hull vertices.
Reuses `{C}.decompositions_ok` + `rfl` index witnesses for O(1)-arithmetic membership, eliminating the Phase 3 O(|decs| * |pts|) scan.
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FastE2E_{name}
open Finset HullChecker HullBridge FastHullBridge

def decsE : List Dc2 := {C}.decs.map toDc2

def hverts : List Ph2 := [
  """ + ",\n  ".join(hverts) + """
]

def hvIdx : List ℕ := """ + repr(hvIdx) + """

def hullv : List (Ph2 × Pl2) := [
  """ + ",\n  ".join(hullv_items) + """
]

def hullvPtIdx : List ℕ := """ + repr(hullv_pt_idxs) + """
def hullvPlIdx : List ℕ := """ + repr(hullv_pl_idxs) + f"""

def plIdx : List ℕ := """ + repr(plIdx) + f"""

def vsIdx : List (List ℕ) := """ + repr(vsIdx) + f"""

theorem pts_nonempty : 0 < {C}.pts.length := by decide

theorem planes_support : {C}.planes.all (suppB2 {C}.pts) = true := {C}.supporting_planes_ok

theorem coverage : {C}.decs.map (fun d => ((d.1, d.2.1, d.2.2.1) : Ph2)) = {C}.pts := rfl

theorem hverts_in_pts : hvIdx.map (fun i => {C}.pts[i]?) = hverts.map some := rfl

theorem decs_planes_in_planes :
    plIdx.map (fun i => {C}.planes[i]?) = {C}.decs.map (fun d => some d.2.2.2.1) := rfl

theorem decs_verts_in_hverts :
    vsIdx.map (fun is => is.map (fun i => hverts[i]?)) =
      {C}.decs.map (fun d => d.2.2.2.2.1.map (fun t => some (vkey2 t))) := rfl

theorem hull_vertex_count : hullv.length = {len(hullv_items)} := by decide

theorem hullv_pts_mem : hullvPtIdx.map (fun i => {C}.pts[i]?) = hullv.map (fun q => some q.1) := rfl

theorem hullv_planes_mem : hullvPlIdx.map (fun i => {C}.planes[i]?) = hullv.map (fun q => some q.2) := rfl

theorem hullv_on_plane :
    hullv.all (fun q => decide (L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2)) = true := by
  norm_num [hullv, HullChecker.L2]

/-- **Supporting-plane lower bound**, for every certified plane, over all phases of the system. -/
theorem supporting_lower_bound_all_planes :
    ∀ pl ∈ {C}.planes, ∀ (x0 y0 : ℚ) (mu : Fin {C}.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 {C}.pts i = x0 → ∑ i, mu i * yF2 {C}.pts i = y0 →
      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 {C}.pts i := by
  intro pl hpl
  exact e2e_lower2 {C}.pts {C}.planes planes_support pl hpl

/-- **On-hull certification** for every hull-vertex phase. -/
theorem on_hull_vertices :
    ∀ q ∈ hullv, ∀ mu : Fin {C}.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 {C}.pts i = q.1.1 → ∑ i, mu i * yF2 {C}.pts i = q.1.2.1 →
      q.1.2.2 ≤ ∑ i, mu i * eF2 {C}.pts i := by
  have hpl_all : ∀ pl ∈ hullv.map Prod.snd, pl ∈ {C}.planes := by
    have h : hullvPlIdx.map (fun i => {C}.planes[i]?) = (hullv.map Prod.snd).map some := by
      simpa [List.map_map, Function.comp_def] using hullv_planes_mem
    exact mem_of_idx_map {C}.planes (hullv.map Prod.snd) hullvPlIdx h
  intro q hq
  have hpl' : q.2 ∈ {C}.planes := hpl_all q.2 (List.mem_map_of_mem hq)
  have hon : L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2 := by
    have h := (List.all_eq_true.mp hullv_on_plane) q hq
    exact of_decide_eq_true h
  exact e2e_on_hull2 {C}.pts {C}.planes planes_support q.2 hpl' q.1 hon

/-- **Exact tight decomposition** for every phase of the system, with E_hull = E - L. -/
theorem tight_decomposition_every_phase :
    ∀ dc ∈ decsE,
      (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 {C}.pts (vF2 {C}.pts pts_nonempty dc.2.2 j)) =
        L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ∧
      (∀ mu : Fin {C}.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 {C}.pts i = dc.1.1 → ∑ i, mu i * yF2 {C}.pts i = dc.1.2.1 →
        (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 {C}.pts (vF2 {C}.pts pts_nonempty dc.2.2 j)) ≤
          ∑ i, mu i * eF2 {C}.pts i) ∧
      (∀ mu : Fin {C}.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 {C}.pts i = dc.1.1 → ∑ i, mu i * yF2 {C}.pts i = dc.1.2.1 →
        L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 ≤ ∑ i, mu i * eF2 {C}.pts i) ∧
      dc.1.2.2 - (∑ j, (dc.2.2.map fun t => t.2.2.2)[j.1] * eF2 {C}.pts (vF2 {C}.pts pts_nonempty dc.2.2 j)) =
        dc.1.2.2 - L2 dc.2.1.1 dc.2.1.2.1 dc.2.1.2.2 dc.1.1 dc.1.2.1 :=
  e2e_tight2_all_fast {C}.pts pts_nonempty {C}.planes planes_support hverts hvIdx hverts_in_pts
    {C}.decs {C}.decompositions_ok plIdx decs_planes_in_planes vsIdx decs_verts_in_hverts

#print axioms pts_nonempty
#print axioms planes_support
#print axioms coverage
#print axioms hverts_in_pts
#print axioms decs_planes_in_planes
#print axioms decs_verts_in_hverts
#print axioms hull_vertex_count
#print axioms hullv_pts_mem
#print axioms hullv_planes_mem
#print axioms hullv_on_plane
#print axioms supporting_lower_bound_all_planes
#print axioms on_hull_vertices
#print axioms tight_decomposition_every_phase

end FastE2E_{name}
"""
    out_path = os.path.join(P4, f"FastE2E_{name}.lean")
    open(out_path, "w").write(out)
    print(f"Generated {out_path}: {len(pts)} pts, {len(planes)} planes, {len(hverts)} hverts, {len(decs)} decs")

if __name__ == "__main__":
    gen("Li_Fe_O")
    gen("Li_Mn_O")

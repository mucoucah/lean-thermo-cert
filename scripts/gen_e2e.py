#!/usr/bin/env python3
"""Phase 3: emit end-to-end Lean files E2E_<system>.lean.
Each file imports HullBridge (which imports HullChecker) and the Phase 2 Cert_<system>,
and proves, for the concrete dataset:
  * supporting line/plane lower bound, for every certified plane, over all phases;
  * on-hull certification for every hull-vertex phase;
  * exact tight decomposition for every phase, with E_hull = E - L stated explicitly;
  * coverage: the decomposition records are exactly the phase list, in order.
All Boolean checks are closed by norm_num (kernel). No sorry, native_decide or axiom.
"""
import json, sys
from fractions import Fraction

def fr(q): return Fraction(q[0], q[1])

def ql(f):
    f = Fraction(f)
    if f.denominator == 1:
        return "(%d : ℚ)" % f.numerator if f.numerator >= 0 else "((%d) : ℚ)" % f.numerator
    n = "(%d : ℚ)" % f.numerator if f.numerator >= 0 else "((%d) : ℚ)" % f.numerator
    return "(%s / %d)" % (n, f.denominator)

def tup(vals):
    return "(" + ", ".join(ql(v) for v in vals) + ")"

def emit(cert_fn, out_fn, name):
    c = json.load(open(cert_fn))
    dim = c["dim"]
    C = "Cert_" + name
    pts = [(tuple(fr(v) for v in p["x"]), fr(p["ef"])) for p in c["points"]]
    planes = [[fr(v) for v in f["plane"]] for f in c["facets"]]
    def L(pl, x):
        return pl[0]*x[0] + pl[1] if dim == 1 else pl[0]*x[0] + pl[1]*x[1] + pl[2]
    verts = set()
    for f in c["facets"]:
        for v in f["verts"]:
            verts.add(tuple(fr(q) for q in v))
    hullv = []
    for i, (x, e) in enumerate(pts):
        if x in verts:
            hit = [k for k, pl in enumerate(planes) if L(pl, x) == e]
            if hit:
                hullv.append((x, e, planes[hit[0]]))
    N = len(pts)
    o = []
    o.append("import ThermoCert.HullBridge")
    o.append("import ThermoCert.Hull.%s" % C)
    o.append("")
    o.append("/-! End-to-end hull theorems for %s (%s), functional %s, %d phases, %d certified planes, %d hull-vertex phases." %
             (name, "binary" if dim == 1 else "ternary", c["functional"], N, len(planes), len(hullv)))
    o.append("Source certificates: phase2/certs/%s_certificates.json (from %s). -/" % (name, c["source"]))
    o.append("set_option maxRecDepth 100000")
    o.append("set_option maxHeartbeats 0")
    o.append("")
    o.append("namespace E2E_%s" % name)
    o.append("open Finset HullChecker HullBridge")
    o.append("")
    if dim == 1:
        o.append("/-- Decomposition records of the certificate, as bridge records ((x, E), plane, vertices). -/")
        o.append("def decsE : List Dc1 := %s.decs.map fun d => ((d.1, d.2.1), d.2.2.1, d.2.2.2.1)" % C)
        o.append("")
        o.append("/-- Hull-vertex phases with a certified supporting line they lie on: ((x, E), line). -/")
        o.append("def hullv : List (Ph1 × Pl1) := [" + ", ".join("(" + tup([x[0], e]) + ", " + tup(pl) + ")" for x, e, pl in hullv) + "]")
        o.append("")
        o.append("def checkHull (q : Ph1 × Pl1) : Bool :=")
        o.append("  %s.pts.contains q.1 && %s.planes.contains q.2 && decide (L1 q.2.1 q.2.2 q.1.1 = q.1.2)" % (C, C))
        o.append("")
        o.append("theorem pts_nonempty : 0 < %s.pts.length := by decide" % C)
        o.append("")
        o.append("/-- The certified supporting lines of the certificate are supporting in the bridge sense. -/")
        o.append("theorem planes_support : %s.planes.all (suppB1 %s.pts) = true := %s.supporting_planes_ok" % (C, C, C))
        o.append("")
        o.append("/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/")
        o.append("theorem coverage : %s.decs.map (fun d => ((d.1, d.2.1) : Ph1)) = %s.pts := by" % (C, C))
        o.append("  norm_num [%s.decs, %s.pts]" % (C, C))
        o.append("")
        o.append("theorem hull_vertex_count : hullv.length = %d := by decide" % len(hullv))
        o.append("")
        o.append("theorem hull_vertices_ok : hullv.all checkHull = true := by")
        o.append("  norm_num [hullv, checkHull, %s.pts, %s.planes, HullChecker.L1]" % (C, C))
        o.append("")
        o.append("theorem decompositions_e2e_ok : decsE.all (checkE2E1 %s.pts %s.planes) = true := by" % (C, C))
        o.append("  norm_num [decsE, checkE2E1, %s.decs, %s.pts, %s.planes, HullChecker.L1]" % (C, C, C))
        o.append("")
        o.append("/-- **Supporting-line lower bound**, for every certified line, over all phases of the system. -/")
        o.append("theorem supporting_lower_bound_all_planes :")
        o.append("    ∀ pl ∈ %s.planes, ∀ (x0 : ℚ) (mu : Fin %s.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % (C, C))
        o.append("      ∑ i, mu i * xF1 %s.pts i = x0 → L1 pl.1 pl.2 x0 ≤ ∑ i, mu i * eF1 %s.pts i := by" % (C, C))
        o.append("  intro pl hpl")
        o.append("  exact e2e_lower1 %s.pts %s.planes planes_support pl hpl" % (C, C))
        o.append("")
        o.append("/-- **On-hull certification** for every hull-vertex phase: its energy is ≤ every convex-combination")
        o.append("energy of the dataset at its composition. -/")
        o.append("theorem on_hull_vertices :")
        o.append("    ∀ q ∈ hullv, ∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("      ∑ i, mu i * xF1 %s.pts i = q.1.1 → q.1.2 ≤ ∑ i, mu i * eF1 %s.pts i := by" % (C, C))
        o.append("  intro q hq")
        o.append("  have h := (List.all_eq_true.mp hull_vertices_ok) q hq")
        o.append("  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h")
        o.append("  obtain ⟨⟨hmem, hpl⟩, hon⟩ := h")
        o.append("  have hp' : q.1 ∈ %s.pts := by simpa using hmem" % C)
        o.append("  have hpl' : q.2 ∈ %s.planes := by simpa using hpl" % C)
        o.append("  exact e2e_on_hull1 %s.pts %s.planes planes_support q.2 hpl' q.1 hp' hon" % (C, C))
        o.append("")
        o.append("/-- **Exact tight decomposition** for every phase of the system: the decomposition mixture energy")
        o.append("equals L(x), is ≤ every convex-combination energy at the phase composition, and the phase's")
        o.append("energy above the hull is exactly E - L(x) (mixture energy). -/")
        o.append("theorem tight_decomposition_every_phase :")
        o.append("    ∀ d ∈ decsE,")
        o.append("      (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 %s.pts (vF1 %s.pts pts_nonempty d.2.2 j)) =" % (C, C))
        o.append("        L1 d.2.1.1 d.2.1.2 d.1.1 ∧")
        o.append("      (∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("        ∑ i, mu i * xF1 %s.pts i = d.1.1 →" % C)
        o.append("        (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 %s.pts (vF1 %s.pts pts_nonempty d.2.2 j)) ≤" % (C, C))
        o.append("          ∑ i, mu i * eF1 %s.pts i) ∧" % C)
        o.append("      (∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("        ∑ i, mu i * xF1 %s.pts i = d.1.1 →" % C)
        o.append("        L1 d.2.1.1 d.2.1.2 d.1.1 ≤ ∑ i, mu i * eF1 %s.pts i) ∧" % C)
        o.append("      d.1.2 - (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 %s.pts (vF1 %s.pts pts_nonempty d.2.2 j)) =" % (C, C))
        o.append("        d.1.2 - L1 d.2.1.1 d.2.1.2 d.1.1 := by")
        o.append("  intro d hd")
        o.append("  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd")
        o.append("  obtain ⟨h1, h2, h3⟩ := e2e_tight1 %s.pts pts_nonempty %s.planes planes_support d hchk" % (C, C))
        o.append("  exact ⟨h1, h2, h3, by rw [h1]⟩")
    else:
        o.append("/-- Decomposition records of the certificate, as bridge records ((x, y, E), plane, vertices). -/")
        o.append("def decsE : List Dc2 := %s.decs.map fun d => ((d.1, d.2.1, d.2.2.1), d.2.2.2.1, d.2.2.2.2.1)" % C)
        o.append("")
        o.append("/-- Hull-vertex phases with a certified supporting plane they lie on: ((x, y, E), plane). -/")
        o.append("def hullv : List (Ph2 × Pl2) := [" + ", ".join("(" + tup([x[0], x[1], e]) + ", " + tup(pl) + ")" for x, e, pl in hullv) + "]")
        o.append("")
        o.append("def checkHull (q : Ph2 × Pl2) : Bool :=")
        o.append("  %s.pts.contains q.1 && %s.planes.contains q.2 &&" % (C, C))
        o.append("    decide (L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2)")
        o.append("")
        o.append("theorem pts_nonempty : 0 < %s.pts.length := by decide" % C)
        o.append("")
        o.append("theorem planes_support : %s.planes.all (suppB2 %s.pts) = true := %s.supporting_planes_ok" % (C, C, C))
        o.append("")
        o.append("/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/")
        o.append("theorem coverage : %s.decs.map (fun d => ((d.1, d.2.1, d.2.2.1) : Ph2)) = %s.pts := by" % (C, C))
        o.append("  norm_num [%s.decs, %s.pts]" % (C, C))
        o.append("")
        o.append("theorem hull_vertex_count : hullv.length = %d := by decide" % len(hullv))
        o.append("")
        o.append("theorem hull_vertices_ok : hullv.all checkHull = true := by")
        o.append("  norm_num [hullv, checkHull, %s.pts, %s.planes, HullChecker.L2]" % (C, C))
        o.append("")
        o.append("theorem decompositions_e2e_ok : decsE.all (checkE2E2 %s.pts %s.planes) = true := by" % (C, C))
        o.append("  norm_num [decsE, checkE2E2, vkey2, %s.decs, %s.pts, %s.planes, HullChecker.L2]" % (C, C, C))
        o.append("")
        o.append("/-- **Supporting-plane lower bound**, for every certified plane, over all phases of the system. -/")
        o.append("theorem supporting_lower_bound_all_planes :")
        o.append("    ∀ pl ∈ %s.planes, ∀ (x0 y0 : ℚ) (mu : Fin %s.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % (C, C))
        o.append("      ∑ i, mu i * xF2 %s.pts i = x0 → ∑ i, mu i * yF2 %s.pts i = y0 →" % (C, C))
        o.append("      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 %s.pts i := by" % C)
        o.append("  intro pl hpl")
        o.append("  exact e2e_lower2 %s.pts %s.planes planes_support pl hpl" % (C, C))
        o.append("")
        o.append("/-- **On-hull certification** for every hull-vertex phase. -/")
        o.append("theorem on_hull_vertices :")
        o.append("    ∀ q ∈ hullv, ∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("      ∑ i, mu i * xF2 %s.pts i = q.1.1 → ∑ i, mu i * yF2 %s.pts i = q.1.2.1 →" % (C, C))
        o.append("      q.1.2.2 ≤ ∑ i, mu i * eF2 %s.pts i := by" % C)
        o.append("  intro q hq")
        o.append("  have h := (List.all_eq_true.mp hull_vertices_ok) q hq")
        o.append("  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h")
        o.append("  obtain ⟨⟨hmem, hpl⟩, hon⟩ := h")
        o.append("  have hp' : q.1 ∈ %s.pts := by simpa using hmem" % C)
        o.append("  have hpl' : q.2 ∈ %s.planes := by simpa using hpl" % C)
        o.append("  exact e2e_on_hull2 %s.pts %s.planes planes_support q.2 hpl' q.1 hon" % (C, C))
        o.append("")
        o.append("/-- **Exact tight decomposition** for every phase of the system, with E_hull = E - L. -/")
        o.append("theorem tight_decomposition_every_phase :")
        o.append("    ∀ d ∈ decsE,")
        o.append("      (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 %s.pts (vF2 %s.pts pts_nonempty d.2.2 j)) =" % (C, C))
        o.append("        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ∧")
        o.append("      (∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("        ∑ i, mu i * xF2 %s.pts i = d.1.1 → ∑ i, mu i * yF2 %s.pts i = d.1.2.1 →" % (C, C))
        o.append("        (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 %s.pts (vF2 %s.pts pts_nonempty d.2.2 j)) ≤" % (C, C))
        o.append("          ∑ i, mu i * eF2 %s.pts i) ∧" % C)
        o.append("      (∀ mu : Fin %s.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →" % C)
        o.append("        ∑ i, mu i * xF2 %s.pts i = d.1.1 → ∑ i, mu i * yF2 %s.pts i = d.1.2.1 →" % (C, C))
        o.append("        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ≤ ∑ i, mu i * eF2 %s.pts i) ∧" % C)
        o.append("      d.1.2.2 - (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 %s.pts (vF2 %s.pts pts_nonempty d.2.2 j)) =" % (C, C))
        o.append("        d.1.2.2 - L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 := by")
        o.append("  intro d hd")
        o.append("  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd")
        o.append("  obtain ⟨h1, h2, h3⟩ := e2e_tight2 %s.pts pts_nonempty %s.planes planes_support d hchk" % (C, C))
        o.append("  exact ⟨h1, h2, h3, by rw [h1]⟩")
    o.append("")
    for t in ["pts_nonempty", "planes_support", "coverage", "hull_vertex_count", "hull_vertices_ok",
              "decompositions_e2e_ok", "supporting_lower_bound_all_planes", "on_hull_vertices",
              "tight_decomposition_every_phase"]:
        o.append("#print axioms " + t)
    o.append("")
    o.append("end E2E_%s" % name)
    open(out_fn, "w").write("\n".join(o) + "\n")
    print(name, "dim", dim, "pts", N, "planes", len(planes), "hullv", len(hullv))

if __name__ == "__main__":
    emit(sys.argv[1], sys.argv[2], sys.argv[3])

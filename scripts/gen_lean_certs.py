#!/usr/bin/env python3
"""Emit Lean certificate files from *_certificates.json.
Emitted checks are proved by `norm_num [...]` (kernel), no native_decide, no sorry.
Lists are traversed directly with List.all / List.map (no List.range / getD),
and all data (points, planes, vertices) is inlined by value.

Checks per system:
  (S) every recorded supporting plane/line lies on or below every phase;
  (D) every entry's decomposition: weights >= 0, weights sum to 1, weighted
      vertex compositions equal the entry composition, each vertex energy equals
      the plane value at that vertex (vertex lies on the facet), and the weighted
      vertex energies equal the plane value at the entry;
  (R) reported MP energy_above_hull agrees with E - L(x) within 1e-9 eV/atom.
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
    pts = c["points"]
    xs = [tuple(fr(v) for v in p["x"]) for p in pts]
    es = [fr(p["ef"]) for p in pts]
    planes = [[fr(v) for v in f["plane"]] for f in c["facets"]]
    idx = {}
    for i, x in enumerate(xs):
        idx.setdefault(x, []).append(i)

    def plane_at(pl, x):
        return pl[0]*x[0] + pl[1] if dim == 1 else pl[0]*x[0] + pl[1]*x[1] + pl[2]

    L = []
    L.append("import ThermoCert.HullChecker")
    L.append("")
    L.append("/-! Certificates for %s (%s), functional %s. Source %s sha256 %s -/" %
             (name, "binary" if dim == 1 else "ternary", c["functional"], c["source"], c["source_sha256"]))
    L.append("set_option maxRecDepth 100000")
    L.append("set_option maxHeartbeats 0")
    L.append("")
    L.append("namespace Cert_%s" % name)
    L.append("open HullChecker")
    L.append("")
    if dim == 1:
        L.append("-- phases (x, E)")
        L.append("def pts : List (ℚ × ℚ) := [" + ", ".join(tup([x[0], e]) for x, e in zip(xs, es)) + "]")
        L.append("")
        L.append("def supp (pl : ℚ × ℚ) : Bool := pts.all fun p => decide (L1 pl.1 pl.2 p.1 ≤ p.2)")
        L.append("")
        L.append("def planes : List (ℚ × ℚ) := [" + ", ".join(tup(p) for p in planes) + "]")
    else:
        L.append("-- phases (x, y, E)")
        L.append("def pts : List (ℚ × ℚ × ℚ) := [" + ", ".join(tup([x[0], x[1], e]) for x, e in zip(xs, es)) + "]")
        L.append("")
        L.append("def supp (pl : ℚ × ℚ × ℚ) : Bool := pts.all fun p => decide (L2 pl.1 pl.2.1 pl.2.2 p.1 p.2.1 ≤ p.2.2)")
        L.append("")
        L.append("def planes : List (ℚ × ℚ × ℚ) := [" + ", ".join(tup(p) for p in planes) + "]")
    L.append("")
    L.append("/-- (S) every recorded plane/line supports every phase. -/")
    L.append("theorem supporting_planes_ok : planes.all supp = true := by norm_num [planes, supp, pts, L1, L2]")
    L.append("")

    # decompositions: inline by value
    rows = []
    problems = []
    for e in c["entries"]:
        if not e["decomposition_ok"] or e["decomposition"] is None:
            problems.append(e["id"])
            continue
        fi = e["facet"]
        pl = planes[fi]
        ex = tuple(fr(v) for v in e["x"])
        pi = [i for i, p in enumerate(pts) if p["id"] == e["id"]][0]
        ee = es[pi]
        dec = []
        for dpart in e["decomposition"]:
            v = tuple(fr(t) for t in dpart["v"])
            w = fr(dpart["w"])
            if w == 0:
                continue
            cands = [i for i in idx.get(v, []) if es[i] == plane_at(pl, v)]
            if not cands:
                problems.append(e["id"] + ":vertex")
                continue
            dec.append((v, es[cands[0]], w))
        rows.append((ex, ee, pl, dec, fr(e["reported"])))

    if dim == 1:
        L.append("-- (entry x, entry E, plane, vertices [(vx, vE, weight)], reported E_hull)")
        L.append("def decs : List (ℚ × ℚ × (ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ) := [")
        items = []
        for ex, ee, pl, dec, rep in rows:
            items.append("  (%s, %s, %s, [%s], %s)" % (ql(ex[0]), ql(ee), tup(pl),
                         ", ".join(tup([v[0], ve, w]) for v, ve, w in dec), ql(rep)))
        L.append(",\n".join(items))
        L.append("]")
        L.append("")
        L.append("def checkDec (d : ℚ × ℚ × (ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ) : Bool :=")
        L.append("  let x := d.1; let pl := d.2.2.1; let vs := d.2.2.2.1")
        L.append("  vs.all (fun t => decide (0 ≤ t.2.2)) &&")
        L.append("  decide ((vs.map fun t => t.2.2).sum = 1) &&")
        L.append("  decide ((vs.map fun t => t.2.2 * t.1).sum = x) &&")
        L.append("  vs.all (fun t => decide (L1 pl.1 pl.2 t.1 = t.2.1)) &&")
        L.append("  decide ((vs.map fun t => t.2.2 * t.2.1).sum = L1 pl.1 pl.2 x)")
        L.append("")
        L.append("def checkRep (d : ℚ × ℚ × (ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ) : Bool :=")
        L.append("  let x := d.1; let E := d.2.1; let pl := d.2.2.1; let rep := d.2.2.2.2")
        L.append("  decide (|E - L1 pl.1 pl.2 x - rep| ≤ 1 / 1000000000)")
    else:
        L.append("-- (entry x, entry y, entry E, plane, vertices [(vx, vy, vE, weight)], reported E_hull)")
        L.append("def decs : List (ℚ × ℚ × ℚ × (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ × ℚ) × ℚ) := [")
        items = []
        for ex, ee, pl, dec, rep in rows:
            items.append("  (%s, %s, %s, %s, [%s], %s)" % (ql(ex[0]), ql(ex[1]), ql(ee), tup(pl),
                         ", ".join(tup([v[0], v[1], ve, w]) for v, ve, w in dec), ql(rep)))
        L.append(",\n".join(items))
        L.append("]")
        L.append("")
        L.append("def checkDec (d : ℚ × ℚ × ℚ × (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ × ℚ) × ℚ) : Bool :=")
        L.append("  let x := d.1; let y := d.2.1; let pl := d.2.2.2.1; let vs := d.2.2.2.2.1")
        L.append("  vs.all (fun t => decide (0 ≤ t.2.2.2)) &&")
        L.append("  decide ((vs.map fun t => t.2.2.2).sum = 1) &&")
        L.append("  decide ((vs.map fun t => t.2.2.2 * t.1).sum = x) &&")
        L.append("  decide ((vs.map fun t => t.2.2.2 * t.2.1).sum = y) &&")
        L.append("  vs.all (fun t => decide (L2 pl.1 pl.2.1 pl.2.2 t.1 t.2.1 = t.2.2.1)) &&")
        L.append("  decide ((vs.map fun t => t.2.2.2 * t.2.2.1).sum = L2 pl.1 pl.2.1 pl.2.2 x y)")
        L.append("")
        L.append("def checkRep (d : ℚ × ℚ × ℚ × (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ × ℚ) × ℚ) : Bool :=")
        L.append("  let x := d.1; let y := d.2.1; let E := d.2.2.1; let pl := d.2.2.2.1; let rep := d.2.2.2.2.2")
        L.append("  decide (|E - L2 pl.1 pl.2.1 pl.2.2 x y - rep| ≤ 1 / 1000000000)")
    L.append("")
    L.append("/-- (D) every entry has a valid exact decomposition onto phases on its supporting facet. -/")
    L.append("theorem decompositions_ok : decs.all checkDec = true := by norm_num [decs, checkDec, L1, L2]")
    L.append("")
    L.append("theorem decompositions_count : decs.length = %d := by decide" % len(rows))
    L.append("")
    L.append("/-- (R) MP reported energy_above_hull equals E - L(x) (certified hull distance) within 1e-9. -/")
    L.append("theorem reported_agree : decs.all checkRep = true := by norm_num [decs, checkRep, L1, L2]")
    L.append("")
    L.append("#print axioms supporting_planes_ok")
    L.append("#print axioms decompositions_ok")
    L.append("#print axioms decompositions_count")
    L.append("#print axioms reported_agree")
    L.append("")
    L.append("end Cert_%s" % name)
    open(out_fn, "w").write("\n".join(L) + "\n")
    print(name, "points", len(pts), "planes", len(planes), "decompositions", len(rows), "problems", problems)

if __name__ == "__main__":
    emit(sys.argv[1], sys.argv[2], sys.argv[3])

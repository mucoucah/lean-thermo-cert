#!/usr/bin/env python3
"""
Exact-Rational Aqueous Pourbaix (pH-E) Diagram Solver & Lean 4 Certificate Generator.
Thermodynamic data (298.15 K, 1 bar):
- jedick/CHNOSZ OBIGT database (inorganic_aq.csv, inorganic_cr.csv, SUPCRT92.csv, R/water.R)
- Official NIST-JANAF Thermochemical Tables (Chase 1998, Cr-001.txt & Cr-014.txt) for Cr(cr) and Cr2O3(cr).
"""
from fractions import Fraction
import json, os, sys

# Exact physical & thermodynamic constants (298.15 K, 1 bar)
CAL_TO_J = Fraction(4184, 1000)                # exact thermochemical calorie
FARADAY  = Fraction(9648533212, 100000)        # CODATA 2018 exact F (C/mol)
KN       = Fraction(5916, 100000)              # RT ln(10) / F at 298.15 K (V)
G_H2O    = Fraction(-5668771, 100)             # cal/mol (JOH92, CHNOSZ R/water.R)
G_H2O_J  = G_H2O * CAL_TO_J                    # exact J/mol
E_OER_0  = (-G_H2O * CAL_TO_J) / (2 * FARADAY) # exact rational ~1.229106 V
LOG10_A  = -6                                  # standard dissolved ion activity 10^-6 M

# Pourbaix box: pH in [0, 14], E in [-2, 2] V (SHE)
PH_MIN, PH_MAX = Fraction(0), Fraction(14)
E_MIN, E_MAX   = Fraction(-2), Fraction(2)
BOX = [(PH_MIN, E_MIN), (PH_MAX, E_MIN), (PH_MAX, E_MAX), (PH_MIN, E_MAX)]

SYSTEMS = {
    "Cu_H2O": {
        "metal": "Cu",
        "phase_label": "Phase 4",
        "data_source": "jedick/CHNOSZ OBIGT (HDNB78, RHF78.2, SH88, JOH92, SSWS97, MGN03, LS20, AZ23).",
        "species": [
            # (lean_id, display, m, o, h, q, is_aq, G_val, ref[, unit])
            ("Cu",     "Cu(cr)",      1, 0, 0,  0, False, Fraction(0),      "HDNB78"),
            ("Cu2O",   "Cu2O(cr)",    2, 1, 0,  0, False, Fraction(-35384), "HDNB78"),
            ("CuO",    "CuO(cr)",     1, 1, 0,  0, False, Fraction(-30568), "HDNB78"),
            ("Cu1p",   "Cu+(aq)",     1, 0, 0,  1, True,  Fraction(11945),  "AZ23"),
            ("Cu2p",   "Cu2+(aq)",    1, 0, 0,  2, True,  Fraction(15675),  "SH88"),
            ("CuOHp",  "CuOH+(aq)",   1, 1, 1,  1, True,  Fraction(-30200), "SSWS97"),
            ("HCuO2m", "HCuO2-(aq)",  1, 2, 1, -1, True,  Fraction(-60100), "SSWS97"),
            ("CuO2m2", "CuO2^2-(aq)", 1, 2, 0, -2, True,  Fraction(-41200), "SSWS97"),
        ],
    },
    "Fe_H2O": {
        "metal": "Fe",
        "phase_label": "Phase 4",
        "data_source": "jedick/CHNOSZ OBIGT (HDNB78, RHF78.2, SH88, JOH92, SSWS97, MGN03, LS20, AZ23).",
        "species": [
            ("Fe",     "Fe(cr)",       1, 0, 0,  0, False, Fraction(0),       "RHF78.2"),
            ("Fe3O4",  "Fe3O4(cr)",    3, 4, 0,  0, False, Fraction(-242574), "HDNB78"),
            ("Fe2O3",  "Fe2O3(cr)",    2, 3, 0,  0, False, Fraction(-178155), "HDNB78"),
            ("FeOOH",  "FeOOH(cr)",    1, 2, 1,  0, False, Fraction(-117065), "MGN03"),
            ("FeOH2",  "Fe(OH)2(cr)",  1, 2, 2,  0, False, Fraction(-117730), "LS20"),
            ("Fe2p",   "Fe2+(aq)",     1, 0, 0,  2, True,  Fraction(-21870),  "SSWS97"),
            ("Fe3p",   "Fe3+(aq)",     1, 0, 0,  3, True,  Fraction(-4120),   "SSWS97"),
            ("FeOHp",  "FeOH+(aq)",    1, 1, 1,  1, True,  Fraction(-65850),  "SSWS97"),
            ("HFeO2m", "HFeO2-(aq)",   1, 2, 1, -1, True,  Fraction(-95400),  "SSWS97"),
            ("FeO2m",  "FeO2-(aq)",    1, 2, 0, -1, True,  Fraction(-88000),  "SSWS97"),
        ],
    },
    "Ni_H2O": {
        "metal": "Ni",
        "phase_label": "Phase 6",
        "data_source": "jedick/CHNOSZ OBIGT (HDNB78, SH88, JOH92, SSWS97).",
        "species": [
            ("Ni",     "Ni(cr)",      1, 0, 0,  0, False, Fraction(0),      "HDNB78", "cal"),
            ("NiO",    "NiO(cr)",     1, 1, 0,  0, False, Fraction(-50573), "HDNB78", "cal"),
            ("Ni2p",   "Ni2+(aq)",    1, 0, 0,  2, True,  Fraction(-10900), "SH88",   "cal"),
            ("NiOHp",  "NiOH+(aq)",   1, 1, 1,  1, True,  Fraction(-52850), "SSWS97", "cal"),
            ("NiOaq",  "NiO(aq)",     1, 1, 0,  0, True,  Fraction(-39340), "SSWS97", "cal"),
            ("HNiO2m", "HNiO2-(aq)",  1, 2, 1, -1, True,  Fraction(-81980), "SSWS97", "cal"),
            ("NiO2m2", "NiO2^2-(aq)", 1, 2, 0, -2, True,  Fraction(-64200), "SSWS97", "cal"),
        ],
    },
    "Cr_H2O": {
        "metal": "Cr",
        "phase_label": "Phase 6",
        "data_source": "jedick/CHNOSZ OBIGT (JOH92, SSWS97) for aqueous ions; NIST-JANAF Thermochemical Tables (Chase 1998, Cr-001 & Cr-014) for Cr(cr) and Cr2O3(cr).",
        "species": [
            ("Cr",      "Cr(cr)",      1, 0, 0,  0, False, Fraction(0),        "NIST-JANAF98", "J"),
            ("Cr2O3",   "Cr2O3(cr)",   2, 3, 0,  0, False, Fraction(-1053066), "NIST-JANAF98", "J"),
            ("Cr2p",    "Cr2+(aq)",    1, 0, 0,  2, True,  Fraction(-39400),   "SSWS97",       "cal"),
            ("Cr3p",    "Cr3+(aq)",    1, 0, 0,  3, True,  Fraction(-49300),   "SSWS97",       "cal"),
            ("CrOH2p",  "CrOH^2+(aq)", 1, 1, 1,  2, True,  Fraction(-100500),  "SSWS97",       "cal"),
            ("CrOp",    "CrO+(aq)",    1, 1, 0,  1, True,  Fraction(-92800),   "SSWS97",       "cal"),
            ("HCrO2",   "HCrO2(aq)",   1, 2, 1,  0, True,  Fraction(-138100),  "SSWS97",       "cal"),
            ("CrO2m",   "CrO2-(aq)",   1, 2, 0, -1, True,  Fraction(-125300),  "SSWS97",       "cal"),
            ("HCrO4m",  "HCrO4-(aq)",  1, 4, 1, -1, True,  Fraction(-183700),  "SSWS97",       "cal"),
            ("CrO4m2",  "CrO4^2-(aq)", 1, 4, 0, -2, True,  Fraction(-174800),  "SSWS97",       "cal"),
        ],
    },
    "Al_H2O": {
        "metal": "Al",
        "phase_label": "Phase 6",
        "data_source": "jedick/CHNOSZ OBIGT (RH95, RHF78.3, HRA91, HDNB78, JOH92, TS01).",
        "species": [
            ("Al",       "Al(cr)",         1, 0, 0,  0, False, Fraction(0),        "RH95",    "J"),
            ("AlOH3cr",  "Al(OH)3(cr)",    1, 3, 3,  0, False, Fraction(-1154889), "RHF78.3", "J"),
            ("AlOOHbhm", "AlOOH_bhm(cr)",  1, 2, 1,  0, False, Fraction(-918400),  "HRA91",   "J"),
            ("Al2O3",    "Al2O3(cr)",      2, 3, 0,  0, False, Fraction(-374824),  "HDNB78",  "cal"),
            ("AlOOHdsp", "AlOOH_dsp(cr)",  1, 2, 1,  0, False, Fraction(-218402),  "HDNB78",  "cal"),
            ("Al3p",     "Al3+(aq)",       1, 0, 0,  3, True,  Fraction(-116510),  "TS01",    "cal"),
            ("AlOH2p",   "AlOH^2+(aq)",    1, 1, 1,  2, True,  Fraction(-166425),  "TS01",    "cal"),
            ("AlOH2p1",  "Al(OH)2+(aq)",   1, 2, 2,  1, True,  Fraction(-214987),  "TS01",    "cal"),
            ("AlOH3aq",  "Al(OH)3(aq)",    1, 3, 3,  0, True,  Fraction(-263321),  "TS01",    "cal"),
            ("AlOH4m",   "Al(OH)4-(aq)",   1, 4, 4, -1, True,  Fraction(-312087),  "TS01",    "cal"),
        ],
    },
}

def species_coeffs(m, o, h, q, is_aq, G_val, unit="cal"):
    # phi(pH, E) = c + a*pH + b*E (in V per mole metal)
    if unit == "cal":
        dG_J = (G_val - o * G_H2O) * CAL_TO_J
    elif unit == "J":
        dG_J = G_val - o * G_H2O_J
    else:
        raise ValueError(f"Unsupported unit: {unit}")
    c = dG_J / (m * FARADAY)
    if is_aq:
        c += (KN * LOG10_A) / m
    a = -Fraction(2 * o - h, m) * KN
    b = -Fraction(2 * o - h + q, m)
    return (c, a, b)

def phi(sp, pH, E):
    return sp[0] + sp[1] * pH + sp[2] * E

def clip_halfspace(poly, A, B, C):
    """Keep points (x, y) with A*x + B*y + C <= 0."""
    if not poly:
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = A * p1[0] + B * p1[1] + C
        v2 = A * p2[0] + B * p2[1] + C
        in1 = (v1 <= 0)
        in2 = (v2 <= 0)
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif (not in1) and in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            out.append(p2)
    # Deduplicate consecutive identical points
    dedup = []
    for p in out:
        if not dedup or dedup[-1] != p:
            dedup.append(p)
    if len(dedup) > 1 and dedup[0] == dedup[-1]:
        dedup.pop()
    return dedup

def area2(poly):
    n = len(poly)
    if n < 3:
        return Fraction(0)
    s = Fraction(0)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s)

def centroid(poly):
    n = len(poly)
    return (sum(p[0] for p in poly) / n, sum(p[1] for p in poly) / n)

def q_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)" if q.numerator >= 0 else f"(({q.numerator}) : ℚ)"
    num = f"({q.numerator} : ℚ)" if q.numerator >= 0 else f"(({q.numerator}) : ℚ)"
    return f"({num} / {q.denominator})"

def pt_lean(p) -> str:
    return f"({q_lean(p[0])}, {q_lean(p[1])})"

def solve_system(sys_name, cfg, out_dir, write_summary=False):
    sp_list = []
    for row in cfg["species"]:
        if len(row) == 9:
            lid, disp, m, o, h, q, is_aq, G_val, ref = row
            unit = "cal"
        else:
            lid, disp, m, o, h, q, is_aq, G_val, ref, unit = row
        c, a, b = species_coeffs(m, o, h, q, is_aq, G_val, unit)
        sp_list.append({
            "id": lid, "display": disp, "m": m, "o": o, "h": h, "q": q,
            "is_aq": is_aq, "G_val": G_val, "unit": unit, "ref": ref,
            "coeffs": (c, a, b),
        })

    stable = []
    unstable = []
    for s in sp_list:
        poly = list(BOX)
        cs, as_, bs = s["coeffs"]
        for t in sp_list:
            if t["id"] == s["id"]:
                continue
            ct, at, bt = t["coeffs"]
            poly = clip_halfspace(poly, as_ - at, bs - bt, cs - ct)
        a2 = area2(poly)
        if a2 > 0:
            w_poly = clip_halfspace(poly, -KN, Fraction(-1), Fraction(0)) # -kN*pH - E <= 0 => E >= -kN*pH
            w_poly = clip_halfspace(w_poly, KN, Fraction(1), -E_OER_0)    # E + kN*pH - E_OER_0 <= 0 => E <= E_OER
            wa2 = area2(w_poly)
            s["poly"] = poly
            s["area2"] = a2
            s["centroid"] = centroid(poly)
            s["water_poly"] = w_poly if wa2 > 0 else []
            s["water_area2"] = wa2
            s["water_centroid"] = centroid(w_poly) if wa2 > 0 else None
            stable.append(s)
        else:
            unstable.append(s)

    total_a2 = sum(s["area2"] for s in stable)
    box_a2 = area2(BOX)
    assert total_a2 == box_a2, f"Area mismatch: {total_a2} != {box_a2}"

    # Find shared boundary edges between pairs of stable species
    edges = []
    for i in range(len(stable)):
        for j in range(i + 1, len(stable)):
            s1, s2 = stable[i], stable[j]
            on_both = []
            for v in s1["poly"]:
                if phi(s1["coeffs"], v[0], v[1]) == phi(s2["coeffs"], v[0], v[1]):
                    if v not in on_both:
                        on_both.append(v)
            if len(on_both) >= 2:
                on_both.sort()
                v1, v2 = on_both[0], on_both[-1]
                c1, a1, b1 = s1["coeffs"]
                c2, a2_, b2 = s2["coeffs"]
                if b1 != b2:
                    kind = "nernst"
                    e0 = (c2 - c1) / (b1 - b2)
                    slope = (a2_ - a1) / (b1 - b2)
                    eq_str = f"E = {float(e0):.4f} + ({float(slope):.5f}) * pH"
                    params = (e0, slope)
                else:
                    kind = "vertical"
                    ph0 = (c2 - c1) / (a1 - a2_)
                    eq_str = f"pH = {float(ph0):.4f}"
                    params = (ph0,)
                edges.append({
                    "s1": s1, "s2": s2, "v1": v1, "v2": v2,
                    "kind": kind, "params": params, "eq_str": eq_str,
                })

    print(f"=== {sys_name} (a_aq = 10^{LOG10_A} M, 298.15 K) ===")
    print(f"  Stable species ({len(stable)}/{len(sp_list)}): {[s['display'] for s in stable]}")
    print(f"  Unstable in box ({len(unstable)}): {[s['display'] for s in unstable]}")
    print(f"  Exact area partition: sum(2*Area) = {total_a2} == box 2*Area = {box_a2}")
    print(f"  Water-window stable ({sum(1 for s in stable if s['water_poly'])}): {[s['display'] for s in stable if s['water_poly']]}")
    for s in stable:
        print(f"    {s['display']:14s} | verts={len(s['poly'])} | area={float(s['area2']/2):6.3f} | water_area={float(s['water_area2']/2):6.3f}")
    print(f"  Shared boundaries ({len(edges)}):")
    for e in edges:
        print(f"    {e['s1']['display']} / {e['s2']['display']}: {e['eq_str']}  from ({float(e['v1'][0]):.2f}, {float(e['v1'][1]):.3f}) to ({float(e['v2'][0]):.2f}, {float(e['v2'][1]):.3f})")

    ns = f"Cert_Pourbaix_{sys_name}"
    phase_lbl = cfg.get("phase_label", "Phase 6")
    data_src = cfg.get("data_source", "jedick/CHNOSZ OBIGT.")
    lines = []
    lines.append(f"import ThermoCert.PourbaixChecker")
    lines.append("")
    lines.append(f"/-! {phase_lbl} End-to-End Kernel-Verified Aqueous Pourbaix Certificate: {sys_name}")
    lines.append(f"Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^({LOG10_A}) M, domain [0, 14] x [-2, 2] V (SHE).")
    lines.append(f"Data source: {data_src}")
    lines.append(f"0 sorry, 0 native_decide, standard axioms only. -/")
    lines.append("set_option maxRecDepth 100000")
    lines.append("set_option maxHeartbeats 0")
    lines.append("")
    lines.append(f"namespace {ns}")
    lines.append("open Finset PourbaixChecker")
    lines.append("")

    for s in sp_list:
        c, a, b = s["coeffs"]
        lines.append(f"/-- {s['display']} (ΔG°_f = {s['G_val']} {s['unit']}/mol, ref: {s['ref']}) -/")
        lines.append(f"def sp_{s['id']} : Species := ⟨{q_lean(c)}, {q_lean(a)}, {q_lean(b)}⟩")
    lines.append("")
    lines.append("def allSpecies : List Species := [" + ", ".join(f"sp_{s['id']}" for s in sp_list) + "]")
    lines.append("")

    axioms = []

    for s in stable:
        sid = s["id"]
        lines.append(f"def poly_{sid} : List Pt := [" + ", ".join(pt_lean(v) for v in s["poly"]) + "]")
        lines.append(f"theorem dom_chk_{sid} : checkRegionDom allSpecies sp_{sid} poly_{sid} = true := by")
        lines.append(f"  norm_num [checkRegionDom, allSpecies, sp_{sid}, " + ", ".join(f"sp_{t['id']}" for t in sp_list if t['id'] != sid) + f", poly_{sid}, phi]")
        lines.append(f"theorem region_dom_{sid} : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_{sid}.length → ℚ),")
        lines.append(f"    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →")
        lines.append(f"    phi sp_{sid} (∑ k, lam k * poly_{sid}[k.1].1) (∑ k, lam k * poly_{sid}[k.1].2) ≤")
        lines.append(f"      phi t (∑ k, lam k * poly_{sid}[k.1].1) (∑ k, lam k * poly_{sid}[k.1].2) :=")
        lines.append(f"  region_dominance_of_bool allSpecies sp_{sid} poly_{sid} dom_chk_{sid}")
        axioms.append(f"region_dom_{sid}")

        lines.append(f"theorem strict_chk_{sid} : checkStrictInterior allSpecies sp_{sid} poly_{sid} = true := by")
        lines.append(f"  norm_num [checkStrictInterior, allSpecies, sp_{sid}, " + ", ".join(f"sp_{t['id']}" for t in sp_list if t['id'] != sid) + f", poly_{sid}, phi]")
        lines.append(f"theorem strict_interior_{sid} : ∀ t ∈ allSpecies, t ≠ sp_{sid} → ∀ (lam : Fin poly_{sid}.length → ℚ),")
        lines.append(f"    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →")
        lines.append(f"    phi sp_{sid} (∑ k, lam k * poly_{sid}[k.1].1) (∑ k, lam k * poly_{sid}[k.1].2) <")
        lines.append(f"      phi t (∑ k, lam k * poly_{sid}[k.1].1) (∑ k, lam k * poly_{sid}[k.1].2) :=")
        lines.append(f"  strict_interior_of_bool allSpecies sp_{sid} poly_{sid} strict_chk_{sid}")
        axioms.append(f"strict_interior_{sid}")

        if s["water_poly"]:
            wpt = s["water_centroid"]
            lines.append(f"def water_witness_{sid} : Pt := {pt_lean(wpt)}")
            lines.append(f"theorem water_window_witness_{sid} :")
            lines.append(f"    E_HER water_witness_{sid}.1 < water_witness_{sid}.2 ∧ water_witness_{sid}.2 < E_OER water_witness_{sid}.1 := by")
            lines.append(f"  norm_num [water_witness_{sid}, E_HER, E_OER, E_OER_0, kN]")
            lines.append(f"theorem water_dom_chk_{sid} : checkStrictWitness allSpecies sp_{sid} water_witness_{sid} = true := by")
            lines.append(f"  norm_num [checkStrictWitness, allSpecies, sp_{sid}, " + ", ".join(f"sp_{t['id']}" for t in sp_list if t['id'] != sid) + f", water_witness_{sid}, phi]")
            lines.append(f"theorem water_stable_{sid} :")
            lines.append(f"    E_HER water_witness_{sid}.1 < water_witness_{sid}.2 ∧ water_witness_{sid}.2 < E_OER water_witness_{sid}.1 ∧")
            lines.append(f"    (∀ t ∈ allSpecies, t ≠ sp_{sid} → phi sp_{sid} water_witness_{sid}.1 water_witness_{sid}.2 < phi t water_witness_{sid}.1 water_witness_{sid}.2) :=")
            lines.append(f"  ⟨water_window_witness_{sid}.1, water_window_witness_{sid}.2, strict_witness_of_bool allSpecies sp_{sid} water_witness_{sid} water_dom_chk_{sid}⟩")
            axioms.append(f"water_stable_{sid}")
        lines.append("")

    for e in edges:
        id1, id2 = e["s1"]["id"], e["s2"]["id"]
        v1, v2 = e["v1"], e["v2"]
        lines.append(f"def edge_{id1}_{id2}_v1 : Pt := {pt_lean(v1)}")
        lines.append(f"def edge_{id1}_{id2}_v2 : Pt := {pt_lean(v2)}")
        lines.append(f"theorem edge_{id1}_{id2}_eq (lam : ℚ) :")
        lines.append(f"    let pH := (1 - lam) * edge_{id1}_{id2}_v1.1 + lam * edge_{id1}_{id2}_v2.1")
        lines.append(f"    let E  := (1 - lam) * edge_{id1}_{id2}_v1.2 + lam * edge_{id1}_{id2}_v2.2")
        lines.append(f"    phi sp_{id1} pH E = phi sp_{id2} pH E :=")
        lines.append(f"  edge_equilibrium sp_{id1} sp_{id2} edge_{id1}_{id2}_v1 edge_{id1}_{id2}_v2")
        lines.append(f"    (by norm_num [sp_{id1}, sp_{id2}, edge_{id1}_{id2}_v1, phi])")
        lines.append(f"    (by norm_num [sp_{id1}, sp_{id2}, edge_{id1}_{id2}_v2, phi]) lam")
        axioms.append(f"edge_{id1}_{id2}_eq")

        if e["kind"] == "nernst":
            e0, sl = e["params"]
            lines.append(f"theorem boundary_line_{id1}_{id2} (pH E : ℚ) :")
            lines.append(f"    phi sp_{id1} pH E = phi sp_{id2} pH E ↔ E = {q_lean(e0)} + {q_lean(sl)} * pH := by")
            lines.append(f"  rw [nernst_line_iff sp_{id1} sp_{id2} (by norm_num [sp_{id1}, sp_{id2}])]")
            lines.append(f"  constructor <;> intro h <;> (dsimp [sp_{id1}, sp_{id2}] at h ⊢; ring_nf at h ⊢; linarith)")
        else:
            ph0, = e["params"]
            lines.append(f"theorem boundary_line_{id1}_{id2} (pH E : ℚ) :")
            lines.append(f"    phi sp_{id1} pH E = phi sp_{id2} pH E ↔ pH = {q_lean(ph0)} := by")
            lines.append(f"  rw [vertical_pH_iff sp_{id1} sp_{id2} (by norm_num [sp_{id1}, sp_{id2}]) (by norm_num [sp_{id1}, sp_{id2}])]")
            lines.append(f"  constructor <;> intro h <;> (dsimp [sp_{id1}, sp_{id2}] at h ⊢; ring_nf at h ⊢; linarith)")
        axioms.append(f"boundary_line_{id1}_{id2}")
        lines.append("")

    lines.append("def shoelace2 : List Pt → ℚ")
    lines.append("  | [] => 0")
    lines.append("  | p0 :: rest =>")
    lines.append("    let rec go (prev : Pt) : List Pt → ℚ")
    lines.append("      | [] => prev.1 * p0.2 - p0.1 * prev.2")
    lines.append("      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs")
    lines.append("    go p0 rest")
    lines.append("")
    area_sum_expr = " + ".join(f"shoelace2 poly_{s['id']}" for s in stable)
    lines.append(f"theorem domain_area_partition : {area_sum_expr} = 112 := by")
    lines.append(f"  norm_num [shoelace2, shoelace2.go, " + ", ".join(f"poly_{s['id']}" for s in stable) + "]")
    axioms.append("domain_area_partition")
    lines.append("")

    for ax in axioms:
        lines.append(f"#print axioms {ax}")
    lines.append("")
    lines.append(f"end {ns}")

    file_stem = {
        "Cu_H2O": "CuH2O",
        "Fe_H2O": "FeH2O",
        "Ni_H2O": "NiH2O",
        "Cr_H2O": "CrH2O",
        "Al_H2O": "AlH2O",
    }.get(sys_name, ns)
    lean_path = os.path.join(out_dir, f"{file_stem}.lean")
    open(lean_path, "w").write("\n".join(lines) + "\n")

    if write_summary:
        summary = {
            "system": sys_name,
            "T_K": 298.15,
            "a_aq": f"1e{LOG10_A}",
            "kN_V": str(KN),
            "E_OER_0_V": float(E_OER_0),
            "E_OER_0_exact": str(E_OER_0),
            "box_area": float(box_a2 / 2),
            "stable_species": [
                {
                    "id": s["id"], "display": s["display"], "G_val": str(s["G_val"]), "unit": s["unit"], "ref": s["ref"],
                    "phi_c": str(s["coeffs"][0]), "phi_a": str(s["coeffs"][1]), "phi_b": str(s["coeffs"][2]),
                    "vertices_exact": [[str(v[0]), str(v[1])] for v in s["poly"]],
                    "vertices_float": [[round(float(v[0]), 4), round(float(v[1]), 4)] for v in s["poly"]],
                    "area": float(s["area2"] / 2),
                    "water_stable": bool(s["water_poly"]),
                    "water_area": float(s["water_area2"] / 2),
                } for s in stable
            ],
            "unstable_species": [
                {"id": s["id"], "display": s["display"], "G_val": str(s["G_val"]), "unit": s["unit"], "ref": s["ref"]}
                for s in unstable
            ],
            "boundaries": [
                {
                    "s1": e["s1"]["display"], "s2": e["s2"]["display"], "kind": e["kind"],
                    "equation": e["eq_str"],
                    "v1_float": [round(float(e["v1"][0]), 4), round(float(e["v1"][1]), 4)],
                    "v2_float": [round(float(e["v2"][0]), 4), round(float(e["v2"][1]), 4)],
                } for e in edges
            ],
        }
        json_path = os.path.join(out_dir, f"pourbaix_{sys_name}_summary.json")
        open(json_path, "w").write(json.dumps(summary, indent=2) + "\n")
        print(f"  Wrote {lean_path} ({len(axioms)} theorems) and {json_path}")
    else:
        print(f"  Wrote {lean_path} ({len(axioms)} theorems)")

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    write_summary = "--write-summary" in sys.argv[1:]
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out_dir = args[0] if args else os.path.join(root, "ThermoCert", "Pourbaix")
    os.makedirs(out_dir, exist_ok=True)
    for name, cfg in SYSTEMS.items():
        solve_system(name, cfg, out_dir, write_summary=write_summary)

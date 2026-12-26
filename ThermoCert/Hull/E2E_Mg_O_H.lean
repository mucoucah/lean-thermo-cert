import ThermoCert.HullBridge
import ThermoCert.Hull.Cert_Mg_O_H

/-! End-to-end hull theorems for Mg_O_H (ternary), functional gga_gga+u, 115 phases, 9 certified planes, 8 hull-vertex phases.
Source certificates: phase2/certs/Mg_O_H_certificates.json (from data/mp_optimade_Mg_O_H.json). -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E2E_Mg_O_H
open Finset HullChecker HullBridge

/-- Decomposition records of the certificate, as bridge records ((x, y, E), plane, vertices). -/
def decsE : List Dc2 := Cert_Mg_O_H.decs.map fun d => ((d.1, d.2.1, d.2.2.1), d.2.2.2.1, d.2.2.2.2.1)

/-- Hull-vertex phases with a certified supporting plane they lie on: ((x, y, E), plane). -/
def hullv : List (Ph2 × Pl2) := [(((1 : ℚ), (0 : ℚ), (0 : ℚ)), (((3942056988750001 : ℚ) / 1000000000000000), ((1776033378750003 : ℚ) / 1000000000000000), (((-3942056988750001) : ℚ) / 1000000000000000))), (((0 : ℚ), (1 : ℚ), (0 : ℚ)), (((77422710274999939 : ℚ) / 20000000000000000), ((6108080598749999 : ℚ) / 1000000000000000), (((-6108080598749999) : ℚ) / 1000000000000000))), (((0 : ℚ), (0 : ℚ), (0 : ℚ)), ((((-3942056988750001) : ℚ) / 2000000000000000), (((-6108080598749999) : ℚ) / 1000000000000000), (0 : ℚ))), ((((1 : ℚ) / 150), ((149 : ℚ) / 150), (((-14912967233333347) : ℚ) / 1000000000000000000)), (((77422710274999939 : ℚ) / 20000000000000000), ((6108080598749999 : ℚ) / 1000000000000000), (((-6108080598749999) : ℚ) / 1000000000000000))), ((((2 : ℚ) / 3), ((1 : ℚ) / 3), (((-3680116541666667) : ℚ) / 12500000000000000)), (((56038175106124989637 : ℚ) / 9900000000000000000), ((7528827555953123729 : ℚ) / 1237500000000000000), (((-30175154593812494983) : ℚ) / 4950000000000000000))), ((((2 : ℚ) / 3), (0 : ℚ), (((-6410270102083331) : ℚ) / 5000000000000000)), ((((-19230810306249993) : ℚ) / 10000000000000000), (((-31019877631250007) : ℚ) / 5000000000000000), (0 : ℚ))), (((0 : ℚ), ((1 : ℚ) / 2), (((-6108080598749999) : ℚ) / 2000000000000000)), ((((-3942056988750001) : ℚ) / 2000000000000000), (((-6108080598749999) : ℚ) / 1000000000000000), (0 : ℚ))), ((((2 : ℚ) / 5), ((1 : ℚ) / 5), (((-804011007) : ℚ) / 400000000)), ((((-3942056988750001) : ℚ) / 2000000000000000), (((-6108080598749999) : ℚ) / 1000000000000000), (0 : ℚ)))]

def checkHull (q : Ph2 × Pl2) : Bool :=
  Cert_Mg_O_H.pts.contains q.1 && Cert_Mg_O_H.planes.contains q.2 &&
    decide (L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2)

theorem pts_nonempty : 0 < Cert_Mg_O_H.pts.length := by decide

theorem planes_support : Cert_Mg_O_H.planes.all (suppB2 Cert_Mg_O_H.pts) = true := Cert_Mg_O_H.supporting_planes_ok

/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/
theorem coverage : Cert_Mg_O_H.decs.map (fun d => ((d.1, d.2.1, d.2.2.1) : Ph2)) = Cert_Mg_O_H.pts := by
  norm_num [Cert_Mg_O_H.decs, Cert_Mg_O_H.pts]

theorem hull_vertex_count : hullv.length = 8 := by decide

theorem hull_vertices_ok : hullv.all checkHull = true := by
  norm_num [hullv, checkHull, Cert_Mg_O_H.pts, Cert_Mg_O_H.planes, HullChecker.L2]

theorem decompositions_e2e_ok : decsE.all (checkE2E2 Cert_Mg_O_H.pts Cert_Mg_O_H.planes) = true := by
  norm_num [decsE, checkE2E2, vkey2, Cert_Mg_O_H.decs, Cert_Mg_O_H.pts, Cert_Mg_O_H.planes, HullChecker.L2]

/-- **Supporting-plane lower bound**, for every certified plane, over all phases of the system. -/
theorem supporting_lower_bound_all_planes :
    ∀ pl ∈ Cert_Mg_O_H.planes, ∀ (x0 y0 : ℚ) (mu : Fin Cert_Mg_O_H.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Mg_O_H.pts i = x0 → ∑ i, mu i * yF2 Cert_Mg_O_H.pts i = y0 →
      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 Cert_Mg_O_H.pts i := by
  intro pl hpl
  exact e2e_lower2 Cert_Mg_O_H.pts Cert_Mg_O_H.planes planes_support pl hpl

/-- **On-hull certification** for every hull-vertex phase. -/
theorem on_hull_vertices :
    ∀ q ∈ hullv, ∀ mu : Fin Cert_Mg_O_H.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Mg_O_H.pts i = q.1.1 → ∑ i, mu i * yF2 Cert_Mg_O_H.pts i = q.1.2.1 →
      q.1.2.2 ≤ ∑ i, mu i * eF2 Cert_Mg_O_H.pts i := by
  intro q hq
  have h := (List.all_eq_true.mp hull_vertices_ok) q hq
  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hmem, hpl⟩, hon⟩ := h
  have hp' : q.1 ∈ Cert_Mg_O_H.pts := by simpa using hmem
  have hpl' : q.2 ∈ Cert_Mg_O_H.planes := by simpa using hpl
  exact e2e_on_hull2 Cert_Mg_O_H.pts Cert_Mg_O_H.planes planes_support q.2 hpl' q.1 hon

/-- **Exact tight decomposition** for every phase of the system, with E_hull = E - L. -/
theorem tight_decomposition_every_phase :
    ∀ d ∈ decsE,
      (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Mg_O_H.pts (vF2 Cert_Mg_O_H.pts pts_nonempty d.2.2 j)) =
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ∧
      (∀ mu : Fin Cert_Mg_O_H.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 Cert_Mg_O_H.pts i = d.1.1 → ∑ i, mu i * yF2 Cert_Mg_O_H.pts i = d.1.2.1 →
        (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Mg_O_H.pts (vF2 Cert_Mg_O_H.pts pts_nonempty d.2.2 j)) ≤
          ∑ i, mu i * eF2 Cert_Mg_O_H.pts i) ∧
      (∀ mu : Fin Cert_Mg_O_H.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 Cert_Mg_O_H.pts i = d.1.1 → ∑ i, mu i * yF2 Cert_Mg_O_H.pts i = d.1.2.1 →
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ≤ ∑ i, mu i * eF2 Cert_Mg_O_H.pts i) ∧
      d.1.2.2 - (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Mg_O_H.pts (vF2 Cert_Mg_O_H.pts pts_nonempty d.2.2 j)) =
        d.1.2.2 - L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 := by
  intro d hd
  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd
  obtain ⟨h1, h2, h3⟩ := e2e_tight2 Cert_Mg_O_H.pts pts_nonempty Cert_Mg_O_H.planes planes_support d hchk
  exact ⟨h1, h2, h3, by rw [h1]⟩

#print axioms pts_nonempty
#print axioms planes_support
#print axioms coverage
#print axioms hull_vertex_count
#print axioms hull_vertices_ok
#print axioms decompositions_e2e_ok
#print axioms supporting_lower_bound_all_planes
#print axioms on_hull_vertices
#print axioms tight_decomposition_every_phase

end E2E_Mg_O_H

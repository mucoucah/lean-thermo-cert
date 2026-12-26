import ThermoCert.HullBridge
import ThermoCert.Hull.Cert_Li_O

/-! End-to-end hull theorems for Li_O (binary), functional gga_gga+u, 51 phases, 4 certified planes, 5 hull-vertex phases.
Source certificates: phase2/certs/Li_O_certificates.json (from data/mp_optimade_Li_O.json). -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E2E_Li_O
open Finset HullChecker HullBridge

/-- Decomposition records of the certificate, as bridge records ((x, E), plane, vertices). -/
def decsE : List Dc1 := Cert_Li_O.decs.map fun d => ((d.1, d.2.1), d.2.2.1, d.2.2.2.1)

/-- Hull-vertex phases with a certified supporting line they lie on: ((x, E), line). -/
def hullv : List (Ph1 × Pl1) := [(((1 : ℚ), (0 : ℚ)), (((1237213207083333 : ℚ) / 200000000000000), (((-1237213207083333) : ℚ) / 200000000000000))), (((0 : ℚ), (0 : ℚ)), ((((-4817250179166663) : ℚ) / 1250000000000000), (0 : ℚ))), ((((1 : ℚ) / 9), (((-535250019907407) : ℚ) / 1250000000000000)), ((((-4817250179166663) : ℚ) / 1250000000000000), (0 : ℚ))), ((((1 : ℚ) / 2), (((-8254031917708331) : ℚ) / 5000000000000000)), ((((-55017286542708327) : ℚ) / 17500000000000000), (((-276093688124999) : ℚ) / 3500000000000000))), ((((2 : ℚ) / 3), (((-412404402361111) : ℚ) / 200000000000000)), ((((-1542058605989583) : ℚ) / 625000000000000), (((-2085797493749999) : ℚ) / 5000000000000000)))]

def checkHull (q : Ph1 × Pl1) : Bool :=
  Cert_Li_O.pts.contains q.1 && Cert_Li_O.planes.contains q.2 && decide (L1 q.2.1 q.2.2 q.1.1 = q.1.2)

theorem pts_nonempty : 0 < Cert_Li_O.pts.length := by decide

/-- The certified supporting lines of the certificate are supporting in the bridge sense. -/
theorem planes_support : Cert_Li_O.planes.all (suppB1 Cert_Li_O.pts) = true := Cert_Li_O.supporting_planes_ok

/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/
theorem coverage : Cert_Li_O.decs.map (fun d => ((d.1, d.2.1) : Ph1)) = Cert_Li_O.pts := by
  norm_num [Cert_Li_O.decs, Cert_Li_O.pts]

theorem hull_vertex_count : hullv.length = 5 := by decide

theorem hull_vertices_ok : hullv.all checkHull = true := by
  norm_num [hullv, checkHull, Cert_Li_O.pts, Cert_Li_O.planes, HullChecker.L1]

theorem decompositions_e2e_ok : decsE.all (checkE2E1 Cert_Li_O.pts Cert_Li_O.planes) = true := by
  norm_num [decsE, checkE2E1, Cert_Li_O.decs, Cert_Li_O.pts, Cert_Li_O.planes, HullChecker.L1]

/-- **Supporting-line lower bound**, for every certified line, over all phases of the system. -/
theorem supporting_lower_bound_all_planes :
    ∀ pl ∈ Cert_Li_O.planes, ∀ (x0 : ℚ) (mu : Fin Cert_Li_O.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 Cert_Li_O.pts i = x0 → L1 pl.1 pl.2 x0 ≤ ∑ i, mu i * eF1 Cert_Li_O.pts i := by
  intro pl hpl
  exact e2e_lower1 Cert_Li_O.pts Cert_Li_O.planes planes_support pl hpl

/-- **On-hull certification** for every hull-vertex phase: its energy is ≤ every convex-combination
energy of the dataset at its composition. -/
theorem on_hull_vertices :
    ∀ q ∈ hullv, ∀ mu : Fin Cert_Li_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF1 Cert_Li_O.pts i = q.1.1 → q.1.2 ≤ ∑ i, mu i * eF1 Cert_Li_O.pts i := by
  intro q hq
  have h := (List.all_eq_true.mp hull_vertices_ok) q hq
  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hmem, hpl⟩, hon⟩ := h
  have hp' : q.1 ∈ Cert_Li_O.pts := by simpa using hmem
  have hpl' : q.2 ∈ Cert_Li_O.planes := by simpa using hpl
  exact e2e_on_hull1 Cert_Li_O.pts Cert_Li_O.planes planes_support q.2 hpl' q.1 hp' hon

/-- **Exact tight decomposition** for every phase of the system: the decomposition mixture energy
equals L(x), is ≤ every convex-combination energy at the phase composition, and the phase's
energy above the hull is exactly E - L(x) (mixture energy). -/
theorem tight_decomposition_every_phase :
    ∀ d ∈ decsE,
      (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 Cert_Li_O.pts (vF1 Cert_Li_O.pts pts_nonempty d.2.2 j)) =
        L1 d.2.1.1 d.2.1.2 d.1.1 ∧
      (∀ mu : Fin Cert_Li_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF1 Cert_Li_O.pts i = d.1.1 →
        (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 Cert_Li_O.pts (vF1 Cert_Li_O.pts pts_nonempty d.2.2 j)) ≤
          ∑ i, mu i * eF1 Cert_Li_O.pts i) ∧
      (∀ mu : Fin Cert_Li_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF1 Cert_Li_O.pts i = d.1.1 →
        L1 d.2.1.1 d.2.1.2 d.1.1 ≤ ∑ i, mu i * eF1 Cert_Li_O.pts i) ∧
      d.1.2 - (∑ j, (d.2.2.map fun t => t.2.2)[j.1] * eF1 Cert_Li_O.pts (vF1 Cert_Li_O.pts pts_nonempty d.2.2 j)) =
        d.1.2 - L1 d.2.1.1 d.2.1.2 d.1.1 := by
  intro d hd
  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd
  obtain ⟨h1, h2, h3⟩ := e2e_tight1 Cert_Li_O.pts pts_nonempty Cert_Li_O.planes planes_support d hchk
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

end E2E_Li_O

import HullBridge
import Cert_Li_Fe_O

/-! End-to-end hull theorems for Li_Fe_O (ternary), functional gga_gga+u, 370 phases, 17 certified planes, 12 hull-vertex phases.
Source certificates: phase2/certs/Li_Fe_O_certificates.json (from data/mp_optimade_Li_Fe_O.json). -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E2E_Li_Fe_O
open Finset HullChecker HullBridge

/-- Decomposition records of the certificate, as bridge records ((x, y, E), plane, vertices). -/
def decsE : List Dc2 := Cert_Li_Fe_O.decs.map fun d => ((d.1, d.2.1, d.2.2.1), d.2.2.2.1, d.2.2.2.2.1)

/-- Hull-vertex phases with a certified supporting plane they lie on: ((x, y, E), plane). -/
def hullv : List (Ph2 × Pl2) := [(((1 : ℚ), (0 : ℚ), (0 : ℚ)), (((1237213207083333 : ℚ) / 200000000000000), ((1237213207083333 : ℚ) / 200000000000000), (((-1237213207083333) : ℚ) / 200000000000000))), (((0 : ℚ), (1 : ℚ), (0 : ℚ)), (((1237213207083333 : ℚ) / 200000000000000), ((1237213207083333 : ℚ) / 200000000000000), (((-1237213207083333) : ℚ) / 200000000000000))), (((0 : ℚ), (0 : ℚ), (0 : ℚ)), ((((-17078547292499997) : ℚ) / 4000000000000000), (((-4817250179166663) : ℚ) / 1250000000000000), (0 : ℚ))), ((((3 : ℚ) / 7), (0 : ℚ), (((-16459270571428573) : ℚ) / 10000000000000000)), (((67733391367187 : ℚ) / 31250000000000), ((874021132291643 : ℚ) / 2500000000000000), (((-25748421387499933) : ℚ) / 10000000000000000))), ((((1 : ℚ) / 2), (0 : ℚ), (((-474289771) : ℚ) / 320000000)), (((11464006593750011 : ℚ) / 5000000000000000), ((2195659389583351 : ℚ) / 5000000000000000), (((-26285561937500011) : ℚ) / 10000000000000000))), ((((2 : ℚ) / 5), (0 : ℚ), (((-17078547292499997) : ℚ) / 10000000000000000)), ((((-17078547292499997) : ℚ) / 4000000000000000), (((-4817250179166663) : ℚ) / 1250000000000000), (0 : ℚ))), (((0 : ℚ), ((1 : ℚ) / 9), (((-535250019907407) : ℚ) / 1250000000000000)), ((((-17078547292499997) : ℚ) / 4000000000000000), (((-4817250179166663) : ℚ) / 1250000000000000), (0 : ℚ))), (((0 : ℚ), ((1 : ℚ) / 2), (((-8254031917708331) : ℚ) / 5000000000000000)), ((((-157870270668750111) : ℚ) / 35000000000000000), (((-55017286542708327) : ℚ) / 17500000000000000), (((-276093688124999) : ℚ) / 3500000000000000))), (((0 : ℚ), ((2 : ℚ) / 3), (((-412404402361111) : ℚ) / 200000000000000)), ((((-489660348281251) : ℚ) / 125000000000000), (((-1542058605989583) : ℚ) / 625000000000000), (((-2085797493749999) : ℚ) / 5000000000000000))), ((((1 : ℚ) / 6), ((1 : ℚ) / 3), (((-18785954196527779) : ℚ) / 10000000000000000)), ((((-157870270668750111) : ℚ) / 35000000000000000), (((-55017286542708327) : ℚ) / 17500000000000000), (((-276093688124999) : ℚ) / 3500000000000000))), ((((1 : ℚ) / 10), ((1 : ℚ) / 2), (((-2042534662166667) : ℚ) / 1000000000000000)), ((((-489660348281251) : ℚ) / 125000000000000), (((-1542058605989583) : ℚ) / 625000000000000), (((-2085797493749999) : ℚ) / 5000000000000000))), ((((1 : ℚ) / 4), ((1 : ℚ) / 4), (((-1945572894583333) : ℚ) / 1000000000000000)), ((((-20944311474107133) : ℚ) / 5000000000000000), (((-16925662978273827) : ℚ) / 5000000000000000), (((-10414834392857) : ℚ) / 200000000000000)))]

def checkHull (q : Ph2 × Pl2) : Bool :=
  Cert_Li_Fe_O.pts.contains q.1 && Cert_Li_Fe_O.planes.contains q.2 &&
    decide (L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2)

theorem pts_nonempty : 0 < Cert_Li_Fe_O.pts.length := by decide

theorem planes_support : Cert_Li_Fe_O.planes.all (suppB2 Cert_Li_Fe_O.pts) = true := Cert_Li_Fe_O.supporting_planes_ok

/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/
theorem coverage : Cert_Li_Fe_O.decs.map (fun d => ((d.1, d.2.1, d.2.2.1) : Ph2)) = Cert_Li_Fe_O.pts := by
  norm_num [Cert_Li_Fe_O.decs, Cert_Li_Fe_O.pts]

theorem hull_vertex_count : hullv.length = 12 := by decide

theorem hull_vertices_ok : hullv.all checkHull = true := by
  norm_num [hullv, checkHull, Cert_Li_Fe_O.pts, Cert_Li_Fe_O.planes, HullChecker.L2]

theorem decompositions_e2e_ok : decsE.all (checkE2E2 Cert_Li_Fe_O.pts Cert_Li_Fe_O.planes) = true := by
  norm_num [decsE, checkE2E2, Cert_Li_Fe_O.decs, Cert_Li_Fe_O.pts, Cert_Li_Fe_O.planes, HullChecker.L2]

/-- **Supporting-plane lower bound**, for every certified plane, over all phases of the system. -/
theorem supporting_lower_bound_all_planes :
    ∀ pl ∈ Cert_Li_Fe_O.planes, ∀ (x0 y0 : ℚ) (mu : Fin Cert_Li_Fe_O.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Li_Fe_O.pts i = x0 → ∑ i, mu i * yF2 Cert_Li_Fe_O.pts i = y0 →
      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 Cert_Li_Fe_O.pts i := by
  intro pl hpl
  exact e2e_lower2 Cert_Li_Fe_O.pts Cert_Li_Fe_O.planes planes_support pl hpl

/-- **On-hull certification** for every hull-vertex phase. -/
theorem on_hull_vertices :
    ∀ q ∈ hullv, ∀ mu : Fin Cert_Li_Fe_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Li_Fe_O.pts i = q.1.1 → ∑ i, mu i * yF2 Cert_Li_Fe_O.pts i = q.1.2.1 →
      q.1.2.2 ≤ ∑ i, mu i * eF2 %s.pts i := by
  intro q hq
  have h := (List.all_eq_true.mp hull_vertices_ok) q hq
  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hpl⟩, hon⟩ := h
  have hpl' : q.2 ∈ Cert_Li_Fe_O.planes := by simpa using hpl
  exact e2e_on_hull2 Cert_Li_Fe_O.pts Cert_Li_Fe_O.planes planes_support q.2 hpl' q.1 hon

/-- **Exact tight decomposition** for every phase of the system, with E_hull = E - L. -/
theorem tight_decomposition_every_phase :
    ∀ d ∈ decsE,
      (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Fe_O.pts (vF2 Cert_Li_Fe_O.pts pts_nonempty d.2.2 j)) =
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ∧
      (∀ mu : Fin Cert_Li_Fe_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 Cert_Li_Fe_O.pts i = d.1.1 → ∑ i, mu i * yF2 Cert_Li_Fe_O.pts i = d.1.2.1 →
        (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Fe_O.pts (vF2 Cert_Li_Fe_O.pts pts_nonempty d.2.2 j)) ≤
          ∑ i, mu i * eF2 %s.pts i) ∧
      (∀ mu : Fin Cert_Li_Fe_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 %s.pts i = d.1.1 → ∑ i, mu i * yF2 %s.pts i = d.1.2.1 →
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ≤ ∑ i, mu i * eF2 Cert_Li_Fe_O.pts i) ∧
      d.1.2.2 - (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Fe_O.pts (vF2 Cert_Li_Fe_O.pts pts_nonempty d.2.2 j)) =
        d.1.2.2 - L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 := by
  intro d hd
  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd
  obtain ⟨h1, h2, h3⟩ := e2e_tight2 Cert_Li_Fe_O.pts pts_nonempty Cert_Li_Fe_O.planes planes_support d hchk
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

end E2E_Li_Fe_O

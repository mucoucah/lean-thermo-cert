import HullBridge
import Cert_Li_Mn_O

/-! End-to-end hull theorems for Li_Mn_O (ternary), functional gga_gga+u, 608 phases, 23 certified planes, 16 hull-vertex phases.
Source certificates: phase2/certs/Li_Mn_O_certificates.json (from data/mp_optimade_Li_Mn_O.json). -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E2E_Li_Mn_O
open Finset HullChecker HullBridge

/-- Decomposition records of the certificate, as bridge records ((x, y, E), plane, vertices). -/
def decsE : List Dc2 := Cert_Li_Mn_O.decs.map fun d => ((d.1, d.2.1, d.2.2.1), d.2.2.2.1, d.2.2.2.2.1)

/-- Hull-vertex phases with a certified supporting plane they lie on: ((x, y, E), plane). -/
def hullv : List (Ph2 × Pl2) := [(((1 : ℚ), (0 : ℚ), (0 : ℚ)), (((1237213207083333 : ℚ) / 200000000000000), ((1237213207083333 : ℚ) / 200000000000000), (((-1237213207083333) : ℚ) / 200000000000000))), (((0 : ℚ), (1 : ℚ), (0 : ℚ)), (((2838852546479883 : ℚ) / 1000000000000000), ((1979855143340517 : ℚ) / 500000000000000), (((-1979855143340517) : ℚ) / 500000000000000))), (((0 : ℚ), (0 : ℚ), (0 : ℚ)), ((((-160473084083333463) : ℚ) / 40000000000000000), (((-27100172039655171) : ℚ) / 5000000000000000), (0 : ℚ))), ((((1 : ℚ) / 9), (0 : ℚ), (((-535250019907407) : ℚ) / 1250000000000000)), ((((-4817250179166663) : ℚ) / 1250000000000000), (((-277322798746551957) : ℚ) / 50000000000000000), (0 : ℚ))), ((((1 : ℚ) / 2), (0 : ℚ), (((-8254031917708331) : ℚ) / 5000000000000000)), ((((-55017286542708327) : ℚ) / 17500000000000000), (((-55330624167834063) : ℚ) / 8750000000000000), (((-276093688124999) : ℚ) / 3500000000000000))), ((((2 : ℚ) / 3), (0 : ℚ), (((-412404402361111) : ℚ) / 200000000000000)), (((1457825602406619 : ℚ) / 500000000000000), ((4005789481681047 : ℚ) / 1000000000000000), (((-4005789481681047) : ℚ) / 1000000000000000))), (((0 : ℚ), ((2 : ℚ) / 5), (((-10073416098987067) : ℚ) / 5000000000000000)), ((((-36492570658854107) : ℚ) / 12500000000000000), (((-312007625730603) : ℚ) / 100000000000000), (((-3833263584375007) : ℚ) / 5000000000000000))), (((0 : ℚ), ((3 : ℚ) / 7), (((-2051136265541873) : ℚ) / 1000000000000000)), ((((-11197890531667) : ℚ) / 8000000000000), (((-637928300528043) : ℚ) / 500000000000000), (((-1504340579374979) : ℚ) / 1000000000000000))), (((0 : ℚ), ((1 : ℚ) / 2), (((-1979855143340517) : ℚ) / 1000000000000000)), (((86041200130213 : ℚ) / 312500000000000), ((124741963852373 : ℚ) / 125000000000000), (((-2478822998750009) : ℚ) / 1000000000000000))), (((0 : ℚ), ((1 : ℚ) / 3), (((-9033390679885057) : ℚ) / 5000000000000000)), ((((-160473084083333463) : ℚ) / 40000000000000000), (((-27100172039655171) : ℚ) / 5000000000000000), (0 : ℚ))), ((((5 : ℚ) / 28), ((1 : ℚ) / 4), (((-2067994219185139) : ℚ) / 1000000000000000)), ((((-36492570658854107) : ℚ) / 12500000000000000), (((-312007625730603) : ℚ) / 100000000000000), (((-3833263584375007) : ℚ) / 5000000000000000))), ((((4 : ℚ) / 21), ((5 : ℚ) / 21), (((-20546419260946913) : ℚ) / 10000000000000000)), ((((-160473084083333463) : ℚ) / 40000000000000000), (((-27100172039655171) : ℚ) / 5000000000000000), (0 : ℚ))), ((((6 : ℚ) / 11), ((1 : ℚ) / 11), (((-1025635799451411) : ℚ) / 500000000000000)), (((2838852546479883 : ℚ) / 1000000000000000), ((1979855143340517 : ℚ) / 500000000000000), (((-1979855143340517) : ℚ) / 500000000000000))), ((((1 : ℚ) / 3), ((1 : ℚ) / 6), (((-43614977536159) : ℚ) / 20000000000000)), ((((-816210560750011) : ℚ) / 600000000000000), (((-927353414385797) : ℚ) / 750000000000000), (((-1521220028749989) : ℚ) / 1000000000000000))), ((((1 : ℚ) / 7), ((2 : ℚ) / 7), (((-10344166838711) : ℚ) / 5000000000000)), ((((-11197890531667) : ℚ) / 8000000000000), (((-637928300528043) : ℚ) / 500000000000000), (((-1504340579374979) : ℚ) / 1000000000000000))), ((((1 : ℚ) / 4), ((1 : ℚ) / 4), (((-10802530554705463) : ℚ) / 5000000000000000)), (((86041200130213 : ℚ) / 312500000000000), ((124741963852373 : ℚ) / 125000000000000), (((-2478822998750009) : ℚ) / 1000000000000000)))]

def checkHull (q : Ph2 × Pl2) : Bool :=
  Cert_Li_Mn_O.pts.contains q.1 && Cert_Li_Mn_O.planes.contains q.2 &&
    decide (L2 q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.2.1 = q.1.2.2)

theorem pts_nonempty : 0 < Cert_Li_Mn_O.pts.length := by decide

theorem planes_support : Cert_Li_Mn_O.planes.all (suppB2 Cert_Li_Mn_O.pts) = true := Cert_Li_Mn_O.supporting_planes_ok

/-- Coverage: the decomposition records list exactly the phases of the system, in order. -/
theorem coverage : Cert_Li_Mn_O.decs.map (fun d => ((d.1, d.2.1, d.2.2.1) : Ph2)) = Cert_Li_Mn_O.pts := by
  norm_num [Cert_Li_Mn_O.decs, Cert_Li_Mn_O.pts]

theorem hull_vertex_count : hullv.length = 16 := by decide

theorem hull_vertices_ok : hullv.all checkHull = true := by
  norm_num [hullv, checkHull, Cert_Li_Mn_O.pts, Cert_Li_Mn_O.planes, HullChecker.L2]

theorem decompositions_e2e_ok : decsE.all (checkE2E2 Cert_Li_Mn_O.pts Cert_Li_Mn_O.planes) = true := by
  norm_num [decsE, checkE2E2, Cert_Li_Mn_O.decs, Cert_Li_Mn_O.pts, Cert_Li_Mn_O.planes, HullChecker.L2]

/-- **Supporting-plane lower bound**, for every certified plane, over all phases of the system. -/
theorem supporting_lower_bound_all_planes :
    ∀ pl ∈ Cert_Li_Mn_O.planes, ∀ (x0 y0 : ℚ) (mu : Fin Cert_Li_Mn_O.pts.length → ℚ), (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Li_Mn_O.pts i = x0 → ∑ i, mu i * yF2 Cert_Li_Mn_O.pts i = y0 →
      L2 pl.1 pl.2.1 pl.2.2 x0 y0 ≤ ∑ i, mu i * eF2 Cert_Li_Mn_O.pts i := by
  intro pl hpl
  exact e2e_lower2 Cert_Li_Mn_O.pts Cert_Li_Mn_O.planes planes_support pl hpl

/-- **On-hull certification** for every hull-vertex phase. -/
theorem on_hull_vertices :
    ∀ q ∈ hullv, ∀ mu : Fin Cert_Li_Mn_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
      ∑ i, mu i * xF2 Cert_Li_Mn_O.pts i = q.1.1 → ∑ i, mu i * yF2 Cert_Li_Mn_O.pts i = q.1.2.1 →
      q.1.2.2 ≤ ∑ i, mu i * eF2 %s.pts i := by
  intro q hq
  have h := (List.all_eq_true.mp hull_vertices_ok) q hq
  simp only [checkHull, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hpl⟩, hon⟩ := h
  have hpl' : q.2 ∈ Cert_Li_Mn_O.planes := by simpa using hpl
  exact e2e_on_hull2 Cert_Li_Mn_O.pts Cert_Li_Mn_O.planes planes_support q.2 hpl' q.1 hon

/-- **Exact tight decomposition** for every phase of the system, with E_hull = E - L. -/
theorem tight_decomposition_every_phase :
    ∀ d ∈ decsE,
      (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Mn_O.pts (vF2 Cert_Li_Mn_O.pts pts_nonempty d.2.2 j)) =
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ∧
      (∀ mu : Fin Cert_Li_Mn_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 Cert_Li_Mn_O.pts i = d.1.1 → ∑ i, mu i * yF2 Cert_Li_Mn_O.pts i = d.1.2.1 →
        (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Mn_O.pts (vF2 Cert_Li_Mn_O.pts pts_nonempty d.2.2 j)) ≤
          ∑ i, mu i * eF2 %s.pts i) ∧
      (∀ mu : Fin Cert_Li_Mn_O.pts.length → ℚ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 →
        ∑ i, mu i * xF2 %s.pts i = d.1.1 → ∑ i, mu i * yF2 %s.pts i = d.1.2.1 →
        L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 ≤ ∑ i, mu i * eF2 Cert_Li_Mn_O.pts i) ∧
      d.1.2.2 - (∑ j, (d.2.2.map fun t => t.2.2.2)[j.1] * eF2 Cert_Li_Mn_O.pts (vF2 Cert_Li_Mn_O.pts pts_nonempty d.2.2 j)) =
        d.1.2.2 - L2 d.2.1.1 d.2.1.2.1 d.2.1.2.2 d.1.1 d.1.2.1 := by
  intro d hd
  have hchk := (List.all_eq_true.mp decompositions_e2e_ok) d hd
  obtain ⟨h1, h2, h3⟩ := e2e_tight2 Cert_Li_Mn_O.pts pts_nonempty Cert_Li_Mn_O.planes planes_support d hchk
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

end E2E_Li_Mn_O

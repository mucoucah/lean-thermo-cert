import ThermoCert.PourbaixChecker

/-! Phase 6 End-to-End Kernel-Verified Aqueous Pourbaix Certificate: Ni_H2O
Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^(-6) M, domain [0, 14] x [-2, 2] V (SHE).
Data source: jedick/CHNOSZ OBIGT (HDNB78, SH88, JOH92, SSWS97).
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert_Pourbaix_Ni_H2O
open Finset PourbaixChecker

/-- Ni(cr) (ΔG°_f = 0 cal/mol, ref: HDNB78) -/
def sp_Ni : Species := ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
/-- NiO(cr) (ΔG°_f = -50573 cal/mol, ref: HDNB78) -/
def sp_NiO : Species := ⟨((639598666 : ℚ) / 2412133303), (((-1479) : ℚ) / 12500), ((-2) : ℚ)⟩
/-- Ni2+(aq) (ΔG°_f = -10900 cal/mol, ref: SH88) -/
def sp_Ni2p : Species := ⟨(((-24954385465411) : ℚ) / 30151666287500), (0 : ℚ), ((-2) : ℚ)⟩
/-- NiOH+(aq) (ΔG°_f = -52850 cal/mol, ref: SSWS97) -/
def sp_NiOHp : Species := ⟨(((-5684829640411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- NiO(aq) (ΔG°_f = -39340 cal/mol, ref: SSWS97) -/
def sp_NiOaq : Species := ⟨((11979495359589 : ℚ) / 30151666287500), (((-1479) : ℚ) / 12500), ((-2) : ℚ)⟩
/-- HNiO2-(aq) (ΔG°_f = -81980 cal/mol, ref: SSWS97) -/
def sp_HNiO2m : Species := ⟨((30346876184589 : ℚ) / 30151666287500), (((-4437) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- NiO2^2-(aq) (ΔG°_f = -64200 cal/mol, ref: SSWS97) -/
def sp_NiO2m2 : Species := ⟨((385569972551 : ℚ) / 216918462500), (((-1479) : ℚ) / 6250), ((-2) : ℚ)⟩

def allSpecies : List Species := [sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2]

def poly_Ni : List Pt := [((14 : ℚ), ((-2) : ℚ)), ((14 : ℚ), (((-333072216973) : ℚ) / 433836925000)), (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000)), (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500)), (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000)), ((0 : ℚ), (((-24954385465411) : ℚ) / 60303332575000)), ((0 : ℚ), ((-2) : ℚ))]
theorem dom_chk_Ni : checkRegionDom allSpecies sp_Ni poly_Ni = true := by
  norm_num [checkRegionDom, allSpecies, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_Ni, phi]
theorem region_dom_Ni : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Ni.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Ni (∑ k, lam k * poly_Ni[k.1].1) (∑ k, lam k * poly_Ni[k.1].2) ≤
      phi t (∑ k, lam k * poly_Ni[k.1].1) (∑ k, lam k * poly_Ni[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Ni poly_Ni dom_chk_Ni
theorem strict_chk_Ni : checkStrictInterior allSpecies sp_Ni poly_Ni = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_Ni, phi]
theorem strict_interior_Ni : ∀ t ∈ allSpecies, t ≠ sp_Ni → ∀ (lam : Fin poly_Ni.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Ni (∑ k, lam k * poly_Ni[k.1].1) (∑ k, lam k * poly_Ni[k.1].2) <
      phi t (∑ k, lam k * poly_Ni[k.1].1) (∑ k, lam k * poly_Ni[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Ni poly_Ni strict_chk_Ni
def water_witness_Ni : Pt := (((124496752159418 : ℚ) / 10702635465411), (((-9260642394649) : ℚ) / 15075833143750))
theorem water_window_witness_Ni :
    E_HER water_witness_Ni.1 < water_witness_Ni.2 ∧ water_witness_Ni.2 < E_OER water_witness_Ni.1 := by
  norm_num [water_witness_Ni, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Ni : checkStrictWitness allSpecies sp_Ni water_witness_Ni = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, water_witness_Ni, phi]
theorem water_stable_Ni :
    E_HER water_witness_Ni.1 < water_witness_Ni.2 ∧ water_witness_Ni.2 < E_OER water_witness_Ni.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Ni → phi sp_Ni water_witness_Ni.1 water_witness_Ni.2 < phi t water_witness_Ni.1 water_witness_Ni.2) :=
  ⟨water_window_witness_Ni.1, water_window_witness_Ni.2, strict_witness_of_bool allSpecies sp_Ni water_witness_Ni water_dom_chk_Ni⟩

def poly_NiO : List Pt := [(((44703785719178 : ℚ) / 3567545155137), (2 : ℚ)), (((477527083919 : ℚ) / 51703552973), (2 : ℚ)), (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000)), (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500))]
theorem dom_chk_NiO : checkRegionDom allSpecies sp_NiO poly_NiO = true := by
  norm_num [checkRegionDom, allSpecies, sp_NiO, sp_Ni, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_NiO, phi]
theorem region_dom_NiO : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_NiO.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_NiO (∑ k, lam k * poly_NiO[k.1].1) (∑ k, lam k * poly_NiO[k.1].2) ≤
      phi t (∑ k, lam k * poly_NiO[k.1].1) (∑ k, lam k * poly_NiO[k.1].2) :=
  region_dominance_of_bool allSpecies sp_NiO poly_NiO dom_chk_NiO
theorem strict_chk_NiO : checkStrictInterior allSpecies sp_NiO poly_NiO = true := by
  norm_num [checkStrictInterior, allSpecies, sp_NiO, sp_Ni, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_NiO, phi]
theorem strict_interior_NiO : ∀ t ∈ allSpecies, t ≠ sp_NiO → ∀ (lam : Fin poly_NiO.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_NiO (∑ k, lam k * poly_NiO[k.1].1) (∑ k, lam k * poly_NiO[k.1].2) <
      phi t (∑ k, lam k * poly_NiO[k.1].1) (∑ k, lam k * poly_NiO[k.1].2) :=
  strict_interior_of_bool allSpecies sp_NiO poly_NiO strict_chk_NiO
def water_witness_NiO : Pt := (((77653154509589 : ℚ) / 7135090310274), ((4461009640411 : ℚ) / 120606665150000))
theorem water_window_witness_NiO :
    E_HER water_witness_NiO.1 < water_witness_NiO.2 ∧ water_witness_NiO.2 < E_OER water_witness_NiO.1 := by
  norm_num [water_witness_NiO, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_NiO : checkStrictWitness allSpecies sp_NiO water_witness_NiO = true := by
  norm_num [checkStrictWitness, allSpecies, sp_NiO, sp_Ni, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, water_witness_NiO, phi]
theorem water_stable_NiO :
    E_HER water_witness_NiO.1 < water_witness_NiO.2 ∧ water_witness_NiO.2 < E_OER water_witness_NiO.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_NiO → phi sp_NiO water_witness_NiO.1 water_witness_NiO.2 < phi t water_witness_NiO.1 water_witness_NiO.2) :=
  ⟨water_window_witness_NiO.1, water_window_witness_NiO.2, strict_witness_of_bool allSpecies sp_NiO water_witness_NiO water_dom_chk_NiO⟩

def poly_Ni2p : List Pt := [(((477527083919 : ℚ) / 51703552973), (2 : ℚ)), ((0 : ℚ), (2 : ℚ)), ((0 : ℚ), (((-24954385465411) : ℚ) / 60303332575000)), (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000))]
theorem dom_chk_Ni2p : checkRegionDom allSpecies sp_Ni2p poly_Ni2p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Ni2p, sp_Ni, sp_NiO, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_Ni2p, phi]
theorem region_dom_Ni2p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Ni2p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Ni2p (∑ k, lam k * poly_Ni2p[k.1].1) (∑ k, lam k * poly_Ni2p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Ni2p[k.1].1) (∑ k, lam k * poly_Ni2p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Ni2p poly_Ni2p dom_chk_Ni2p
theorem strict_chk_Ni2p : checkStrictInterior allSpecies sp_Ni2p poly_Ni2p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Ni2p, sp_Ni, sp_NiO, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, poly_Ni2p, phi]
theorem strict_interior_Ni2p : ∀ t ∈ allSpecies, t ≠ sp_Ni2p → ∀ (lam : Fin poly_Ni2p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Ni2p (∑ k, lam k * poly_Ni2p[k.1].1) (∑ k, lam k * poly_Ni2p[k.1].2) <
      phi t (∑ k, lam k * poly_Ni2p[k.1].1) (∑ k, lam k * poly_Ni2p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Ni2p poly_Ni2p strict_chk_Ni2p
def water_witness_Ni2p : Pt := (((90853123046233 : ℚ) / 17837725775685), ((2842618344729 : ℚ) / 13109420125000))
theorem water_window_witness_Ni2p :
    E_HER water_witness_Ni2p.1 < water_witness_Ni2p.2 ∧ water_witness_Ni2p.2 < E_OER water_witness_Ni2p.1 := by
  norm_num [water_witness_Ni2p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Ni2p : checkStrictWitness allSpecies sp_Ni2p water_witness_Ni2p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Ni2p, sp_Ni, sp_NiO, sp_NiOHp, sp_NiOaq, sp_HNiO2m, sp_NiO2m2, water_witness_Ni2p, phi]
theorem water_stable_Ni2p :
    E_HER water_witness_Ni2p.1 < water_witness_Ni2p.2 ∧ water_witness_Ni2p.2 < E_OER water_witness_Ni2p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Ni2p → phi sp_Ni2p water_witness_Ni2p.1 water_witness_Ni2p.2 < phi t water_witness_Ni2p.1 water_witness_Ni2p.2) :=
  ⟨water_window_witness_Ni2p.1, water_window_witness_Ni2p.2, strict_witness_of_bool allSpecies sp_Ni2p water_witness_Ni2p water_dom_chk_Ni2p⟩

def poly_HNiO2m : List Pt := [(((46494700000000 : ℚ) / 3567545155137), (2 : ℚ)), (((44703785719178 : ℚ) / 3567545155137), (2 : ℚ)), (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500)), (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000))]
theorem dom_chk_HNiO2m : checkRegionDom allSpecies sp_HNiO2m poly_HNiO2m = true := by
  norm_num [checkRegionDom, allSpecies, sp_HNiO2m, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_NiO2m2, poly_HNiO2m, phi]
theorem region_dom_HNiO2m : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_HNiO2m.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_HNiO2m (∑ k, lam k * poly_HNiO2m[k.1].1) (∑ k, lam k * poly_HNiO2m[k.1].2) ≤
      phi t (∑ k, lam k * poly_HNiO2m[k.1].1) (∑ k, lam k * poly_HNiO2m[k.1].2) :=
  region_dominance_of_bool allSpecies sp_HNiO2m poly_HNiO2m dom_chk_HNiO2m
theorem strict_chk_HNiO2m : checkStrictInterior allSpecies sp_HNiO2m poly_HNiO2m = true := by
  norm_num [checkStrictInterior, allSpecies, sp_HNiO2m, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_NiO2m2, poly_HNiO2m, phi]
theorem strict_interior_HNiO2m : ∀ t ∈ allSpecies, t ≠ sp_HNiO2m → ∀ (lam : Fin poly_HNiO2m.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_HNiO2m (∑ k, lam k * poly_HNiO2m[k.1].1) (∑ k, lam k * poly_HNiO2m[k.1].2) <
      phi t (∑ k, lam k * poly_HNiO2m[k.1].1) (∑ k, lam k * poly_HNiO2m[k.1].2) :=
  strict_interior_of_bool allSpecies sp_HNiO2m poly_HNiO2m strict_chk_HNiO2m
def water_witness_HNiO2m : Pt := (((15199747619863 : ℚ) / 1189181718379), (((-19064100278767) : ℚ) / 241213330300000))
theorem water_window_witness_HNiO2m :
    E_HER water_witness_HNiO2m.1 < water_witness_HNiO2m.2 ∧ water_witness_HNiO2m.2 < E_OER water_witness_HNiO2m.1 := by
  norm_num [water_witness_HNiO2m, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_HNiO2m : checkStrictWitness allSpecies sp_HNiO2m water_witness_HNiO2m = true := by
  norm_num [checkStrictWitness, allSpecies, sp_HNiO2m, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_NiO2m2, water_witness_HNiO2m, phi]
theorem water_stable_HNiO2m :
    E_HER water_witness_HNiO2m.1 < water_witness_HNiO2m.2 ∧ water_witness_HNiO2m.2 < E_OER water_witness_HNiO2m.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_HNiO2m → phi sp_HNiO2m water_witness_HNiO2m.1 water_witness_HNiO2m.2 < phi t water_witness_HNiO2m.1 water_witness_HNiO2m.2) :=
  ⟨water_window_witness_HNiO2m.1, water_window_witness_HNiO2m.2, strict_witness_of_bool allSpecies sp_HNiO2m water_witness_HNiO2m water_dom_chk_HNiO2m⟩

def poly_NiO2m2 : List Pt := [((14 : ℚ), (2 : ℚ)), (((46494700000000 : ℚ) / 3567545155137), (2 : ℚ)), (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000)), ((14 : ℚ), (((-333072216973) : ℚ) / 433836925000))]
theorem dom_chk_NiO2m2 : checkRegionDom allSpecies sp_NiO2m2 poly_NiO2m2 = true := by
  norm_num [checkRegionDom, allSpecies, sp_NiO2m2, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, poly_NiO2m2, phi]
theorem region_dom_NiO2m2 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_NiO2m2.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_NiO2m2 (∑ k, lam k * poly_NiO2m2[k.1].1) (∑ k, lam k * poly_NiO2m2[k.1].2) ≤
      phi t (∑ k, lam k * poly_NiO2m2[k.1].1) (∑ k, lam k * poly_NiO2m2[k.1].2) :=
  region_dominance_of_bool allSpecies sp_NiO2m2 poly_NiO2m2 dom_chk_NiO2m2
theorem strict_chk_NiO2m2 : checkStrictInterior allSpecies sp_NiO2m2 poly_NiO2m2 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_NiO2m2, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, poly_NiO2m2, phi]
theorem strict_interior_NiO2m2 : ∀ t ∈ allSpecies, t ≠ sp_NiO2m2 → ∀ (lam : Fin poly_NiO2m2.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_NiO2m2 (∑ k, lam k * poly_NiO2m2[k.1].1) (∑ k, lam k * poly_NiO2m2[k.1].2) <
      phi t (∑ k, lam k * poly_NiO2m2[k.1].1) (∑ k, lam k * poly_NiO2m2[k.1].2) :=
  strict_interior_of_bool allSpecies sp_NiO2m2 poly_NiO2m2 strict_chk_NiO2m2
def water_witness_NiO2m2 : Pt := (((48220166085959 : ℚ) / 3567545155137), (((-1059193203018) : ℚ) / 7537916571875))
theorem water_window_witness_NiO2m2 :
    E_HER water_witness_NiO2m2.1 < water_witness_NiO2m2.2 ∧ water_witness_NiO2m2.2 < E_OER water_witness_NiO2m2.1 := by
  norm_num [water_witness_NiO2m2, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_NiO2m2 : checkStrictWitness allSpecies sp_NiO2m2 water_witness_NiO2m2 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_NiO2m2, sp_Ni, sp_NiO, sp_Ni2p, sp_NiOHp, sp_NiOaq, sp_HNiO2m, water_witness_NiO2m2, phi]
theorem water_stable_NiO2m2 :
    E_HER water_witness_NiO2m2.1 < water_witness_NiO2m2.2 ∧ water_witness_NiO2m2.2 < E_OER water_witness_NiO2m2.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_NiO2m2 → phi sp_NiO2m2 water_witness_NiO2m2.1 water_witness_NiO2m2.2 < phi t water_witness_NiO2m2.1 water_witness_NiO2m2.2) :=
  ⟨water_window_witness_NiO2m2.1, water_window_witness_NiO2m2.2, strict_witness_of_bool allSpecies sp_NiO2m2 water_witness_NiO2m2 water_dom_chk_NiO2m2⟩

def edge_Ni_NiO_v1 : Pt := (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000))
def edge_Ni_NiO_v2 : Pt := (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500))
theorem edge_Ni_NiO_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Ni_NiO_v1.1 + lam * edge_Ni_NiO_v2.1
    let E  := (1 - lam) * edge_Ni_NiO_v1.2 + lam * edge_Ni_NiO_v2.2
    phi sp_Ni pH E = phi sp_NiO pH E :=
  edge_equilibrium sp_Ni sp_NiO edge_Ni_NiO_v1 edge_Ni_NiO_v2
    (by norm_num [sp_Ni, sp_NiO, edge_Ni_NiO_v1, phi])
    (by norm_num [sp_Ni, sp_NiO, edge_Ni_NiO_v2, phi]) lam
theorem boundary_line_Ni_NiO (pH E : ℚ) :
    phi sp_Ni pH E = phi sp_NiO pH E ↔ E = ((319799333 : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Ni sp_NiO (by norm_num [sp_Ni, sp_NiO])]
  constructor <;> intro h <;> (dsimp [sp_Ni, sp_NiO] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Ni_Ni2p_v1 : Pt := ((0 : ℚ), (((-24954385465411) : ℚ) / 60303332575000))
def edge_Ni_Ni2p_v2 : Pt := (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000))
theorem edge_Ni_Ni2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Ni_Ni2p_v1.1 + lam * edge_Ni_Ni2p_v2.1
    let E  := (1 - lam) * edge_Ni_Ni2p_v1.2 + lam * edge_Ni_Ni2p_v2.2
    phi sp_Ni pH E = phi sp_Ni2p pH E :=
  edge_equilibrium sp_Ni sp_Ni2p edge_Ni_Ni2p_v1 edge_Ni_Ni2p_v2
    (by norm_num [sp_Ni, sp_Ni2p, edge_Ni_Ni2p_v1, phi])
    (by norm_num [sp_Ni, sp_Ni2p, edge_Ni_Ni2p_v2, phi]) lam
theorem boundary_line_Ni_Ni2p (pH E : ℚ) :
    phi sp_Ni pH E = phi sp_Ni2p pH E ↔ E = (((-24954385465411) : ℚ) / 60303332575000) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Ni sp_Ni2p (by norm_num [sp_Ni, sp_Ni2p])]
  constructor <;> intro h <;> (dsimp [sp_Ni, sp_Ni2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Ni_HNiO2m_v1 : Pt := (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500))
def edge_Ni_HNiO2m_v2 : Pt := (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000))
theorem edge_Ni_HNiO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Ni_HNiO2m_v1.1 + lam * edge_Ni_HNiO2m_v2.1
    let E  := (1 - lam) * edge_Ni_HNiO2m_v1.2 + lam * edge_Ni_HNiO2m_v2.2
    phi sp_Ni pH E = phi sp_HNiO2m pH E :=
  edge_equilibrium sp_Ni sp_HNiO2m edge_Ni_HNiO2m_v1 edge_Ni_HNiO2m_v2
    (by norm_num [sp_Ni, sp_HNiO2m, edge_Ni_HNiO2m_v1, phi])
    (by norm_num [sp_Ni, sp_HNiO2m, edge_Ni_HNiO2m_v2, phi]) lam
theorem boundary_line_Ni_HNiO2m (pH E : ℚ) :
    phi sp_Ni pH E = phi sp_HNiO2m pH E ↔ E = ((30346876184589 : ℚ) / 60303332575000) + (((-4437) : ℚ) / 50000) * pH := by
  rw [nernst_line_iff sp_Ni sp_HNiO2m (by norm_num [sp_Ni, sp_HNiO2m])]
  constructor <;> intro h <;> (dsimp [sp_Ni, sp_HNiO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Ni_NiO2m2_v1 : Pt := (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000))
def edge_Ni_NiO2m2_v2 : Pt := ((14 : ℚ), (((-333072216973) : ℚ) / 433836925000))
theorem edge_Ni_NiO2m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Ni_NiO2m2_v1.1 + lam * edge_Ni_NiO2m2_v2.1
    let E  := (1 - lam) * edge_Ni_NiO2m2_v1.2 + lam * edge_Ni_NiO2m2_v2.2
    phi sp_Ni pH E = phi sp_NiO2m2 pH E :=
  edge_equilibrium sp_Ni sp_NiO2m2 edge_Ni_NiO2m2_v1 edge_Ni_NiO2m2_v2
    (by norm_num [sp_Ni, sp_NiO2m2, edge_Ni_NiO2m2_v1, phi])
    (by norm_num [sp_Ni, sp_NiO2m2, edge_Ni_NiO2m2_v2, phi]) lam
theorem boundary_line_Ni_NiO2m2 (pH E : ℚ) :
    phi sp_Ni pH E = phi sp_NiO2m2 pH E ↔ E = ((385569972551 : ℚ) / 433836925000) + (((-1479) : ℚ) / 12500) * pH := by
  rw [nernst_line_iff sp_Ni sp_NiO2m2 (by norm_num [sp_Ni, sp_NiO2m2])]
  constructor <;> intro h <;> (dsimp [sp_Ni, sp_NiO2m2] at h ⊢; ring_nf at h ⊢; linarith)

def edge_NiO_Ni2p_v1 : Pt := (((477527083919 : ℚ) / 51703552973), (((-24954385465411) : ℚ) / 60303332575000))
def edge_NiO_Ni2p_v2 : Pt := (((477527083919 : ℚ) / 51703552973), (2 : ℚ))
theorem edge_NiO_Ni2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_NiO_Ni2p_v1.1 + lam * edge_NiO_Ni2p_v2.1
    let E  := (1 - lam) * edge_NiO_Ni2p_v1.2 + lam * edge_NiO_Ni2p_v2.2
    phi sp_NiO pH E = phi sp_Ni2p pH E :=
  edge_equilibrium sp_NiO sp_Ni2p edge_NiO_Ni2p_v1 edge_NiO_Ni2p_v2
    (by norm_num [sp_NiO, sp_Ni2p, edge_NiO_Ni2p_v1, phi])
    (by norm_num [sp_NiO, sp_Ni2p, edge_NiO_Ni2p_v2, phi]) lam
theorem boundary_line_NiO_Ni2p (pH E : ℚ) :
    phi sp_NiO pH E = phi sp_Ni2p pH E ↔ pH = ((477527083919 : ℚ) / 51703552973) := by
  rw [vertical_pH_iff sp_NiO sp_Ni2p (by norm_num [sp_NiO, sp_Ni2p]) (by norm_num [sp_NiO, sp_Ni2p])]
  constructor <;> intro h <;> (dsimp [sp_NiO, sp_Ni2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_NiO_HNiO2m_v1 : Pt := (((44703785719178 : ℚ) / 3567545155137), (((-18354401197089) : ℚ) / 30151666287500))
def edge_NiO_HNiO2m_v2 : Pt := (((44703785719178 : ℚ) / 3567545155137), (2 : ℚ))
theorem edge_NiO_HNiO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_NiO_HNiO2m_v1.1 + lam * edge_NiO_HNiO2m_v2.1
    let E  := (1 - lam) * edge_NiO_HNiO2m_v1.2 + lam * edge_NiO_HNiO2m_v2.2
    phi sp_NiO pH E = phi sp_HNiO2m pH E :=
  edge_equilibrium sp_NiO sp_HNiO2m edge_NiO_HNiO2m_v1 edge_NiO_HNiO2m_v2
    (by norm_num [sp_NiO, sp_HNiO2m, edge_NiO_HNiO2m_v1, phi])
    (by norm_num [sp_NiO, sp_HNiO2m, edge_NiO_HNiO2m_v2, phi]) lam
theorem boundary_line_NiO_HNiO2m (pH E : ℚ) :
    phi sp_NiO pH E = phi sp_HNiO2m pH E ↔ pH = ((44703785719178 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_NiO sp_HNiO2m (by norm_num [sp_NiO, sp_HNiO2m]) (by norm_num [sp_NiO, sp_HNiO2m])]
  constructor <;> intro h <;> (dsimp [sp_NiO, sp_HNiO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_HNiO2m_NiO2m2_v1 : Pt := (((46494700000000 : ℚ) / 3567545155137), (((-39395173815411) : ℚ) / 60303332575000))
def edge_HNiO2m_NiO2m2_v2 : Pt := (((46494700000000 : ℚ) / 3567545155137), (2 : ℚ))
theorem edge_HNiO2m_NiO2m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_HNiO2m_NiO2m2_v1.1 + lam * edge_HNiO2m_NiO2m2_v2.1
    let E  := (1 - lam) * edge_HNiO2m_NiO2m2_v1.2 + lam * edge_HNiO2m_NiO2m2_v2.2
    phi sp_HNiO2m pH E = phi sp_NiO2m2 pH E :=
  edge_equilibrium sp_HNiO2m sp_NiO2m2 edge_HNiO2m_NiO2m2_v1 edge_HNiO2m_NiO2m2_v2
    (by norm_num [sp_HNiO2m, sp_NiO2m2, edge_HNiO2m_NiO2m2_v1, phi])
    (by norm_num [sp_HNiO2m, sp_NiO2m2, edge_HNiO2m_NiO2m2_v2, phi]) lam
theorem boundary_line_HNiO2m_NiO2m2 (pH E : ℚ) :
    phi sp_HNiO2m pH E = phi sp_NiO2m2 pH E ↔ pH = ((46494700000000 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_HNiO2m sp_NiO2m2 (by norm_num [sp_HNiO2m, sp_NiO2m2]) (by norm_num [sp_HNiO2m, sp_NiO2m2])]
  constructor <;> intro h <;> (dsimp [sp_HNiO2m, sp_NiO2m2] at h ⊢; ring_nf at h ⊢; linarith)

def shoelace2 : List Pt → ℚ
  | [] => 0
  | p0 :: rest =>
    let rec go (prev : Pt) : List Pt → ℚ
      | [] => prev.1 * p0.2 - p0.1 * prev.2
      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs
    go p0 rest

theorem domain_area_partition : shoelace2 poly_Ni + shoelace2 poly_NiO + shoelace2 poly_Ni2p + shoelace2 poly_HNiO2m + shoelace2 poly_NiO2m2 = 112 := by
  norm_num [shoelace2, shoelace2.go, poly_Ni, poly_NiO, poly_Ni2p, poly_HNiO2m, poly_NiO2m2]

#print axioms region_dom_Ni
#print axioms strict_interior_Ni
#print axioms water_stable_Ni
#print axioms region_dom_NiO
#print axioms strict_interior_NiO
#print axioms water_stable_NiO
#print axioms region_dom_Ni2p
#print axioms strict_interior_Ni2p
#print axioms water_stable_Ni2p
#print axioms region_dom_HNiO2m
#print axioms strict_interior_HNiO2m
#print axioms water_stable_HNiO2m
#print axioms region_dom_NiO2m2
#print axioms strict_interior_NiO2m2
#print axioms water_stable_NiO2m2
#print axioms edge_Ni_NiO_eq
#print axioms boundary_line_Ni_NiO
#print axioms edge_Ni_Ni2p_eq
#print axioms boundary_line_Ni_Ni2p
#print axioms edge_Ni_HNiO2m_eq
#print axioms boundary_line_Ni_HNiO2m
#print axioms edge_Ni_NiO2m2_eq
#print axioms boundary_line_Ni_NiO2m2
#print axioms edge_NiO_Ni2p_eq
#print axioms boundary_line_NiO_Ni2p
#print axioms edge_NiO_HNiO2m_eq
#print axioms boundary_line_NiO_HNiO2m
#print axioms edge_HNiO2m_NiO2m2_eq
#print axioms boundary_line_HNiO2m_NiO2m2
#print axioms domain_area_partition

end Cert_Pourbaix_Ni_H2O

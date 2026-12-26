import ThermoCert.PourbaixChecker

/-! Phase 6 End-to-End Kernel-Verified Aqueous Pourbaix Certificate: Cr_H2O
Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^(-6) M, domain [0, 14] x [-2, 2] V (SHE).
Data source: jedick/CHNOSZ OBIGT (JOH92, SSWS97) for aqueous ions; NIST-JANAF Thermochemical Tables (Chase 1998, Cr-001 & Cr-014) for Cr(cr) and Cr2O3(cr).
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert_Pourbaix_Cr_H2O
open Finset PourbaixChecker

/-- Cr(cr) (ΔG°_f = 0 J/mol, ref: NIST-JANAF98) -/
def sp_Cr : Species := ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
/-- Cr2O3(cr) (ΔG°_f = -1053066 J/mol, ref: NIST-JANAF98) -/
def sp_Cr2O3 : Species := ⟨(((-4269023301) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Cr2+(aq) (ΔG°_f = -39400 cal/mol, ref: SSWS97) -/
def sp_Cr2p : Species := ⟨(((-62218135465411) : ℚ) / 30151666287500), (0 : ℚ), ((-2) : ℚ)⟩
/-- Cr3+(aq) (ΔG°_f = -49300 cal/mol, ref: SSWS97) -/
def sp_Cr3p : Species := ⟨(((-75162385465411) : ℚ) / 30151666287500), (0 : ℚ), ((-3) : ℚ)⟩
/-- CrOH^2+(aq) (ΔG°_f = -100500 cal/mol, ref: SSWS97) -/
def sp_CrOH2p : Species := ⟨(((-67987204640411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- CrO+(aq) (ΔG°_f = -92800 cal/mol, ref: SSWS97) -/
def sp_CrOp : Species := ⟨(((-57919454640411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 12500), ((-3) : ℚ)⟩
/-- HCrO2(aq) (ΔG°_f = -138100 cal/mol, ref: SSWS97) -/
def sp_HCrO2 : Species := ⟨(((-43030023815411) : ℚ) / 30151666287500), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- CrO2-(aq) (ΔG°_f = -125300 cal/mol, ref: SSWS97) -/
def sp_CrO2m : Species := ⟨(((-1143218426757) : ℚ) / 1310942012500), (((-1479) : ℚ) / 6250), ((-3) : ℚ)⟩
/-- HCrO4-(aq) (ΔG°_f = -183700 cal/mol, ref: SSWS97) -/
def sp_HCrO4m : Species := ⟨((45586337834589 : ℚ) / 30151666287500), (((-10353) : ℚ) / 25000), ((-6) : ℚ)⟩
/-- CrO4^2-(aq) (ΔG°_f = -174800 cal/mol, ref: SSWS97) -/
def sp_CrO4m2 : Species := ⟨((57223087834589 : ℚ) / 30151666287500), (((-1479) : ℚ) / 3125), ((-6) : ℚ)⟩

def allSpecies : List Species := [sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2]

def poly_Cr : List Pt := [((0 : ℚ), (((-62218135465411) : ℚ) / 60303332575000)), ((0 : ℚ), ((-2) : ℚ)), ((14 : ℚ), ((-2) : ℚ)), ((14 : ℚ), (((-42760413173459) : ℚ) / 30151666287500)), (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000))]
theorem dom_chk_Cr : checkRegionDom allSpecies sp_Cr poly_Cr = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr, phi]
theorem region_dom_Cr : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cr.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cr (∑ k, lam k * poly_Cr[k.1].1) (∑ k, lam k * poly_Cr[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cr[k.1].1) (∑ k, lam k * poly_Cr[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cr poly_Cr dom_chk_Cr
theorem strict_chk_Cr : checkStrictInterior allSpecies sp_Cr poly_Cr = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr, phi]
theorem strict_interior_Cr : ∀ t ∈ allSpecies, t ≠ sp_Cr → ∀ (lam : Fin poly_Cr.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cr (∑ k, lam k * poly_Cr[k.1].1) (∑ k, lam k * poly_Cr[k.1].2) <
      phi t (∑ k, lam k * poly_Cr[k.1].1) (∑ k, lam k * poly_Cr[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cr poly_Cr strict_chk_Cr

def poly_Cr2O3 : List Pt := [(((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000)), (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000)), ((14 : ℚ), (((-42760413173459) : ℚ) / 30151666287500)), ((14 : ℚ), (((-7139100666353) : ℚ) / 45227499431250)), (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500)), (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500))]
theorem dom_chk_Cr2O3 : checkRegionDom allSpecies sp_Cr2O3 poly_Cr2O3 = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cr2O3, sp_Cr, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr2O3, phi]
theorem region_dom_Cr2O3 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cr2O3.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cr2O3 (∑ k, lam k * poly_Cr2O3[k.1].1) (∑ k, lam k * poly_Cr2O3[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cr2O3[k.1].1) (∑ k, lam k * poly_Cr2O3[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cr2O3 poly_Cr2O3 dom_chk_Cr2O3
theorem strict_chk_Cr2O3 : checkStrictInterior allSpecies sp_Cr2O3 poly_Cr2O3 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cr2O3, sp_Cr, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr2O3, phi]
theorem strict_interior_Cr2O3 : ∀ t ∈ allSpecies, t ≠ sp_Cr2O3 → ∀ (lam : Fin poly_Cr2O3.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cr2O3 (∑ k, lam k * poly_Cr2O3[k.1].1) (∑ k, lam k * poly_Cr2O3[k.1].2) <
      phi t (∑ k, lam k * poly_Cr2O3[k.1].1) (∑ k, lam k * poly_Cr2O3[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cr2O3 poly_Cr2O3 strict_chk_Cr2O3
def water_witness_Cr2O3 : Pt := (((5255641072402 : ℚ) / 615093992265), ((21938323561813 : ℚ) / 904549988625000))
theorem water_window_witness_Cr2O3 :
    E_HER water_witness_Cr2O3.1 < water_witness_Cr2O3.2 ∧ water_witness_Cr2O3.2 < E_OER water_witness_Cr2O3.1 := by
  norm_num [water_witness_Cr2O3, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Cr2O3 : checkStrictWitness allSpecies sp_Cr2O3 water_witness_Cr2O3 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Cr2O3, sp_Cr, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, water_witness_Cr2O3, phi]
theorem water_stable_Cr2O3 :
    E_HER water_witness_Cr2O3.1 < water_witness_Cr2O3.2 ∧ water_witness_Cr2O3.2 < E_OER water_witness_Cr2O3.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Cr2O3 → phi sp_Cr2O3 water_witness_Cr2O3.1 water_witness_Cr2O3.2 < phi t water_witness_Cr2O3.1 water_witness_Cr2O3.2) :=
  ⟨water_window_witness_Cr2O3.1, water_window_witness_Cr2O3.2, strict_witness_of_bool allSpecies sp_Cr2O3 water_witness_Cr2O3 water_dom_chk_Cr2O3⟩

def poly_Cr2p : List Pt := [((0 : ℚ), (((-62218135465411) : ℚ) / 60303332575000)), (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000)), (((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000)), (((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303)), ((0 : ℚ), (((-1035540000) : ℚ) / 2412133303))]
theorem dom_chk_Cr2p : checkRegionDom allSpecies sp_Cr2p poly_Cr2p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cr2p, sp_Cr, sp_Cr2O3, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr2p, phi]
theorem region_dom_Cr2p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cr2p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cr2p (∑ k, lam k * poly_Cr2p[k.1].1) (∑ k, lam k * poly_Cr2p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cr2p[k.1].1) (∑ k, lam k * poly_Cr2p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cr2p poly_Cr2p dom_chk_Cr2p
theorem strict_chk_Cr2p : checkStrictInterior allSpecies sp_Cr2p poly_Cr2p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cr2p, sp_Cr, sp_Cr2O3, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr2p, phi]
theorem strict_interior_Cr2p : ∀ t ∈ allSpecies, t ≠ sp_Cr2p → ∀ (lam : Fin poly_Cr2p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cr2p (∑ k, lam k * poly_Cr2p[k.1].1) (∑ k, lam k * poly_Cr2p[k.1].2) <
      phi t (∑ k, lam k * poly_Cr2p[k.1].1) (∑ k, lam k * poly_Cr2p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cr2p poly_Cr2p strict_chk_Cr2p

def poly_Cr3p : List Pt := [((0 : ℚ), (((-1035540000) : ℚ) / 2412133303)), (((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303)), (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909)), ((0 : ℚ), ((9659897864 : ℚ) / 7236399909))]
theorem dom_chk_Cr3p : checkRegionDom allSpecies sp_Cr3p poly_Cr3p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cr3p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr3p, phi]
theorem region_dom_Cr3p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cr3p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cr3p (∑ k, lam k * poly_Cr3p[k.1].1) (∑ k, lam k * poly_Cr3p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cr3p[k.1].1) (∑ k, lam k * poly_Cr3p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cr3p poly_Cr3p dom_chk_Cr3p
theorem strict_chk_Cr3p : checkStrictInterior allSpecies sp_Cr3p poly_Cr3p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cr3p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_Cr3p, phi]
theorem strict_interior_Cr3p : ∀ t ∈ allSpecies, t ≠ sp_Cr3p → ∀ (lam : Fin poly_Cr3p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cr3p (∑ k, lam k * poly_Cr3p[k.1].1) (∑ k, lam k * poly_Cr3p[k.1].2) <
      phi t (∑ k, lam k * poly_Cr3p[k.1].1) (∑ k, lam k * poly_Cr3p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cr3p poly_Cr3p strict_chk_Cr3p
def water_witness_Cr3p : Pt := (((6697139866250 : ℚ) / 3567545155137), ((84536637913 : ℚ) / 144727998180))
theorem water_window_witness_Cr3p :
    E_HER water_witness_Cr3p.1 < water_witness_Cr3p.2 ∧ water_witness_Cr3p.2 < E_OER water_witness_Cr3p.1 := by
  norm_num [water_witness_Cr3p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Cr3p : checkStrictWitness allSpecies sp_Cr3p water_witness_Cr3p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Cr3p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, water_witness_Cr3p, phi]
theorem water_stable_Cr3p :
    E_HER water_witness_Cr3p.1 < water_witness_Cr3p.2 ∧ water_witness_Cr3p.2 < E_OER water_witness_Cr3p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Cr3p → phi sp_Cr3p water_witness_Cr3p.1 water_witness_Cr3p.2 < phi t water_witness_Cr3p.1 water_witness_Cr3p.2) :=
  ⟨water_window_witness_Cr3p.1, water_window_witness_Cr3p.2, strict_witness_of_bool allSpecies sp_Cr3p water_witness_Cr3p water_dom_chk_Cr3p⟩

def poly_CrOH2p : List Pt := [(((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303)), (((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000)), (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500)), (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909))]
theorem dom_chk_CrOH2p : checkRegionDom allSpecies sp_CrOH2p poly_CrOH2p = true := by
  norm_num [checkRegionDom, allSpecies, sp_CrOH2p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_CrOH2p, phi]
theorem region_dom_CrOH2p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_CrOH2p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_CrOH2p (∑ k, lam k * poly_CrOH2p[k.1].1) (∑ k, lam k * poly_CrOH2p[k.1].2) ≤
      phi t (∑ k, lam k * poly_CrOH2p[k.1].1) (∑ k, lam k * poly_CrOH2p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_CrOH2p poly_CrOH2p dom_chk_CrOH2p
theorem strict_chk_CrOH2p : checkStrictInterior allSpecies sp_CrOH2p poly_CrOH2p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_CrOH2p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, poly_CrOH2p, phi]
theorem strict_interior_CrOH2p : ∀ t ∈ allSpecies, t ≠ sp_CrOH2p → ∀ (lam : Fin poly_CrOH2p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_CrOH2p (∑ k, lam k * poly_CrOH2p[k.1].1) (∑ k, lam k * poly_CrOH2p[k.1].2) <
      phi t (∑ k, lam k * poly_CrOH2p[k.1].1) (∑ k, lam k * poly_CrOH2p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_CrOH2p poly_CrOH2p strict_chk_CrOH2p
def water_witness_CrOH2p : Pt := (((9658258342637 : ℚ) / 2378363436758), ((193521194648801 : ℚ) / 723639990900000))
theorem water_window_witness_CrOH2p :
    E_HER water_witness_CrOH2p.1 < water_witness_CrOH2p.2 ∧ water_witness_CrOH2p.2 < E_OER water_witness_CrOH2p.1 := by
  norm_num [water_witness_CrOH2p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_CrOH2p : checkStrictWitness allSpecies sp_CrOH2p water_witness_CrOH2p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_CrOH2p, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, sp_CrO4m2, water_witness_CrOH2p, phi]
theorem water_stable_CrOH2p :
    E_HER water_witness_CrOH2p.1 < water_witness_CrOH2p.2 ∧ water_witness_CrOH2p.2 < E_OER water_witness_CrOH2p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_CrOH2p → phi sp_CrOH2p water_witness_CrOH2p.1 water_witness_CrOH2p.2 < phi t water_witness_CrOH2p.1 water_witness_CrOH2p.2) :=
  ⟨water_window_witness_CrOH2p.1, water_window_witness_CrOH2p.2, strict_witness_of_bool allSpecies sp_CrOH2p water_witness_CrOH2p water_dom_chk_CrOH2p⟩

def poly_HCrO4m : List Pt := [(((23273500000000 : ℚ) / 3567545155137), (2 : ℚ)), ((0 : ℚ), (2 : ℚ)), ((0 : ℚ), ((9659897864 : ℚ) / 7236399909)), (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909)), (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500)), (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500))]
theorem dom_chk_HCrO4m : checkRegionDom allSpecies sp_HCrO4m poly_HCrO4m = true := by
  norm_num [checkRegionDom, allSpecies, sp_HCrO4m, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_CrO4m2, poly_HCrO4m, phi]
theorem region_dom_HCrO4m : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_HCrO4m.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_HCrO4m (∑ k, lam k * poly_HCrO4m[k.1].1) (∑ k, lam k * poly_HCrO4m[k.1].2) ≤
      phi t (∑ k, lam k * poly_HCrO4m[k.1].1) (∑ k, lam k * poly_HCrO4m[k.1].2) :=
  region_dominance_of_bool allSpecies sp_HCrO4m poly_HCrO4m dom_chk_HCrO4m
theorem strict_chk_HCrO4m : checkStrictInterior allSpecies sp_HCrO4m poly_HCrO4m = true := by
  norm_num [checkStrictInterior, allSpecies, sp_HCrO4m, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_CrO4m2, poly_HCrO4m, phi]
theorem strict_interior_HCrO4m : ∀ t ∈ allSpecies, t ≠ sp_HCrO4m → ∀ (lam : Fin poly_HCrO4m.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_HCrO4m (∑ k, lam k * poly_HCrO4m[k.1].1) (∑ k, lam k * poly_HCrO4m[k.1].2) <
      phi t (∑ k, lam k * poly_HCrO4m[k.1].1) (∑ k, lam k * poly_HCrO4m[k.1].2) :=
  strict_interior_of_bool allSpecies sp_HCrO4m poly_HCrO4m strict_chk_HCrO4m
def water_witness_HCrO4m : Pt := (((80306751059161 : ℚ) / 17837725775685), ((372894717391481 : ℚ) / 452274994312500))
theorem water_window_witness_HCrO4m :
    E_HER water_witness_HCrO4m.1 < water_witness_HCrO4m.2 ∧ water_witness_HCrO4m.2 < E_OER water_witness_HCrO4m.1 := by
  norm_num [water_witness_HCrO4m, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_HCrO4m : checkStrictWitness allSpecies sp_HCrO4m water_witness_HCrO4m = true := by
  norm_num [checkStrictWitness, allSpecies, sp_HCrO4m, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_CrO4m2, water_witness_HCrO4m, phi]
theorem water_stable_HCrO4m :
    E_HER water_witness_HCrO4m.1 < water_witness_HCrO4m.2 ∧ water_witness_HCrO4m.2 < E_OER water_witness_HCrO4m.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_HCrO4m → phi sp_HCrO4m water_witness_HCrO4m.1 water_witness_HCrO4m.2 < phi t water_witness_HCrO4m.1 water_witness_HCrO4m.2) :=
  ⟨water_window_witness_HCrO4m.1, water_window_witness_HCrO4m.2, strict_witness_of_bool allSpecies sp_HCrO4m water_witness_HCrO4m water_dom_chk_HCrO4m⟩

def poly_CrO4m2 : List Pt := [((14 : ℚ), (2 : ℚ)), (((23273500000000 : ℚ) / 3567545155137), (2 : ℚ)), (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500)), ((14 : ℚ), (((-7139100666353) : ℚ) / 45227499431250))]
theorem dom_chk_CrO4m2 : checkRegionDom allSpecies sp_CrO4m2 poly_CrO4m2 = true := by
  norm_num [checkRegionDom, allSpecies, sp_CrO4m2, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, poly_CrO4m2, phi]
theorem region_dom_CrO4m2 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_CrO4m2.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_CrO4m2 (∑ k, lam k * poly_CrO4m2[k.1].1) (∑ k, lam k * poly_CrO4m2[k.1].2) ≤
      phi t (∑ k, lam k * poly_CrO4m2[k.1].1) (∑ k, lam k * poly_CrO4m2[k.1].2) :=
  region_dominance_of_bool allSpecies sp_CrO4m2 poly_CrO4m2 dom_chk_CrO4m2
theorem strict_chk_CrO4m2 : checkStrictInterior allSpecies sp_CrO4m2 poly_CrO4m2 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_CrO4m2, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, poly_CrO4m2, phi]
theorem strict_interior_CrO4m2 : ∀ t ∈ allSpecies, t ≠ sp_CrO4m2 → ∀ (lam : Fin poly_CrO4m2.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_CrO4m2 (∑ k, lam k * poly_CrO4m2[k.1].1) (∑ k, lam k * poly_CrO4m2[k.1].2) <
      phi t (∑ k, lam k * poly_CrO4m2[k.1].1) (∑ k, lam k * poly_CrO4m2[k.1].2) :=
  strict_interior_of_bool allSpecies sp_CrO4m2 poly_CrO4m2 strict_chk_CrO4m2
def water_witness_CrO4m2 : Pt := (((36609566085959 : ℚ) / 3567545155137), ((25108795330251 : ℚ) / 60303332575000))
theorem water_window_witness_CrO4m2 :
    E_HER water_witness_CrO4m2.1 < water_witness_CrO4m2.2 ∧ water_witness_CrO4m2.2 < E_OER water_witness_CrO4m2.1 := by
  norm_num [water_witness_CrO4m2, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_CrO4m2 : checkStrictWitness allSpecies sp_CrO4m2 water_witness_CrO4m2 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_CrO4m2, sp_Cr, sp_Cr2O3, sp_Cr2p, sp_Cr3p, sp_CrOH2p, sp_CrOp, sp_HCrO2, sp_CrO2m, sp_HCrO4m, water_witness_CrO4m2, phi]
theorem water_stable_CrO4m2 :
    E_HER water_witness_CrO4m2.1 < water_witness_CrO4m2.2 ∧ water_witness_CrO4m2.2 < E_OER water_witness_CrO4m2.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_CrO4m2 → phi sp_CrO4m2 water_witness_CrO4m2.1 water_witness_CrO4m2.2 < phi t water_witness_CrO4m2.1 water_witness_CrO4m2.2) :=
  ⟨water_window_witness_CrO4m2.1, water_window_witness_CrO4m2.2, strict_witness_of_bool allSpecies sp_CrO4m2 water_witness_CrO4m2 water_dom_chk_CrO4m2⟩

def edge_Cr_Cr2O3_v1 : Pt := (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000))
def edge_Cr_Cr2O3_v2 : Pt := ((14 : ℚ), (((-42760413173459) : ℚ) / 30151666287500))
theorem edge_Cr_Cr2O3_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr_Cr2O3_v1.1 + lam * edge_Cr_Cr2O3_v2.1
    let E  := (1 - lam) * edge_Cr_Cr2O3_v1.2 + lam * edge_Cr_Cr2O3_v2.2
    phi sp_Cr pH E = phi sp_Cr2O3 pH E :=
  edge_equilibrium sp_Cr sp_Cr2O3 edge_Cr_Cr2O3_v1 edge_Cr_Cr2O3_v2
    (by norm_num [sp_Cr, sp_Cr2O3, edge_Cr_Cr2O3_v1, phi])
    (by norm_num [sp_Cr, sp_Cr2O3, edge_Cr_Cr2O3_v2, phi]) lam
theorem boundary_line_Cr_Cr2O3 (pH E : ℚ) :
    phi sp_Cr pH E = phi sp_Cr2O3 pH E ↔ E = (((-1423007767) : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cr sp_Cr2O3 (by norm_num [sp_Cr, sp_Cr2O3])]
  constructor <;> intro h <;> (dsimp [sp_Cr, sp_Cr2O3] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr_Cr2p_v1 : Pt := ((0 : ℚ), (((-62218135465411) : ℚ) / 60303332575000))
def edge_Cr_Cr2p_v2 : Pt := (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000))
theorem edge_Cr_Cr2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr_Cr2p_v1.1 + lam * edge_Cr_Cr2p_v2.1
    let E  := (1 - lam) * edge_Cr_Cr2p_v1.2 + lam * edge_Cr_Cr2p_v2.2
    phi sp_Cr pH E = phi sp_Cr2p pH E :=
  edge_equilibrium sp_Cr sp_Cr2p edge_Cr_Cr2p_v1 edge_Cr_Cr2p_v2
    (by norm_num [sp_Cr, sp_Cr2p, edge_Cr_Cr2p_v1, phi])
    (by norm_num [sp_Cr, sp_Cr2p, edge_Cr_Cr2p_v2, phi]) lam
theorem boundary_line_Cr_Cr2p (pH E : ℚ) :
    phi sp_Cr pH E = phi sp_Cr2p pH E ↔ E = (((-62218135465411) : ℚ) / 60303332575000) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Cr sp_Cr2p (by norm_num [sp_Cr, sp_Cr2p])]
  constructor <;> intro h <;> (dsimp [sp_Cr, sp_Cr2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2O3_Cr2p_v1 : Pt := (((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000))
def edge_Cr2O3_Cr2p_v2 : Pt := (((386129583919 : ℚ) / 51703552973), (((-62218135465411) : ℚ) / 60303332575000))
theorem edge_Cr2O3_Cr2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2O3_Cr2p_v1.1 + lam * edge_Cr2O3_Cr2p_v2.1
    let E  := (1 - lam) * edge_Cr2O3_Cr2p_v1.2 + lam * edge_Cr2O3_Cr2p_v2.2
    phi sp_Cr2O3 pH E = phi sp_Cr2p pH E :=
  edge_equilibrium sp_Cr2O3 sp_Cr2p edge_Cr2O3_Cr2p_v1 edge_Cr2O3_Cr2p_v2
    (by norm_num [sp_Cr2O3, sp_Cr2p, edge_Cr2O3_Cr2p_v1, phi])
    (by norm_num [sp_Cr2O3, sp_Cr2p, edge_Cr2O3_Cr2p_v2, phi]) lam
theorem boundary_line_Cr2O3_Cr2p (pH E : ℚ) :
    phi sp_Cr2O3 pH E = phi sp_Cr2p pH E ↔ E = ((8855344202911 : ℚ) / 30151666287500) + (((-4437) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cr2O3 sp_Cr2p (by norm_num [sp_Cr2O3, sp_Cr2p])]
  constructor <;> intro h <;> (dsimp [sp_Cr2O3, sp_Cr2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2O3_CrOH2p_v1 : Pt := (((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000))
def edge_Cr2O3_CrOH2p_v2 : Pt := (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500))
theorem edge_Cr2O3_CrOH2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2O3_CrOH2p_v1.1 + lam * edge_Cr2O3_CrOH2p_v2.1
    let E  := (1 - lam) * edge_Cr2O3_CrOH2p_v1.2 + lam * edge_Cr2O3_CrOH2p_v2.2
    phi sp_Cr2O3 pH E = phi sp_CrOH2p pH E :=
  edge_equilibrium sp_Cr2O3 sp_CrOH2p edge_Cr2O3_CrOH2p_v1 edge_Cr2O3_CrOH2p_v2
    (by norm_num [sp_Cr2O3, sp_CrOH2p, edge_Cr2O3_CrOH2p_v1, phi])
    (by norm_num [sp_Cr2O3, sp_CrOH2p, edge_Cr2O3_CrOH2p_v2, phi]) lam
theorem boundary_line_Cr2O3_CrOH2p (pH E : ℚ) :
    phi sp_Cr2O3 pH E = phi sp_CrOH2p pH E ↔ pH = ((14624413377911 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_Cr2O3 sp_CrOH2p (by norm_num [sp_Cr2O3, sp_CrOH2p]) (by norm_num [sp_Cr2O3, sp_CrOH2p])]
  constructor <;> intro h <;> (dsimp [sp_Cr2O3, sp_CrOH2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2O3_HCrO4m_v1 : Pt := (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500))
def edge_Cr2O3_HCrO4m_v2 : Pt := (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500))
theorem edge_Cr2O3_HCrO4m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2O3_HCrO4m_v1.1 + lam * edge_Cr2O3_HCrO4m_v2.1
    let E  := (1 - lam) * edge_Cr2O3_HCrO4m_v1.2 + lam * edge_Cr2O3_HCrO4m_v2.2
    phi sp_Cr2O3 pH E = phi sp_HCrO4m pH E :=
  edge_equilibrium sp_Cr2O3 sp_HCrO4m edge_Cr2O3_HCrO4m_v1 edge_Cr2O3_HCrO4m_v2
    (by norm_num [sp_Cr2O3, sp_HCrO4m, edge_Cr2O3_HCrO4m_v1, phi])
    (by norm_num [sp_Cr2O3, sp_HCrO4m, edge_Cr2O3_HCrO4m_v2, phi]) lam
theorem boundary_line_Cr2O3_HCrO4m (pH E : ℚ) :
    phi sp_Cr2O3 pH E = phi sp_HCrO4m pH E ↔ E = ((32983043032363 : ℚ) / 30151666287500) + (((-493) : ℚ) / 6250) * pH := by
  rw [nernst_line_iff sp_Cr2O3 sp_HCrO4m (by norm_num [sp_Cr2O3, sp_HCrO4m])]
  constructor <;> intro h <;> (dsimp [sp_Cr2O3, sp_HCrO4m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2O3_CrO4m2_v1 : Pt := (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500))
def edge_Cr2O3_CrO4m2_v2 : Pt := ((14 : ℚ), (((-7139100666353) : ℚ) / 45227499431250))
theorem edge_Cr2O3_CrO4m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2O3_CrO4m2_v1.1 + lam * edge_Cr2O3_CrO4m2_v2.1
    let E  := (1 - lam) * edge_Cr2O3_CrO4m2_v1.2 + lam * edge_Cr2O3_CrO4m2_v2.2
    phi sp_Cr2O3 pH E = phi sp_CrO4m2 pH E :=
  edge_equilibrium sp_Cr2O3 sp_CrO4m2 edge_Cr2O3_CrO4m2_v1 edge_Cr2O3_CrO4m2_v2
    (by norm_num [sp_Cr2O3, sp_CrO4m2, edge_Cr2O3_CrO4m2_v1, phi])
    (by norm_num [sp_Cr2O3, sp_CrO4m2, edge_Cr2O3_CrO4m2_v2, phi]) lam
theorem boundary_line_Cr2O3_CrO4m2 (pH E : ℚ) :
    phi sp_Cr2O3 pH E = phi sp_CrO4m2 pH E ↔ E = ((110585879097089 : ℚ) / 90454998862500) + (((-493) : ℚ) / 5000) * pH := by
  rw [nernst_line_iff sp_Cr2O3 sp_CrO4m2 (by norm_num [sp_Cr2O3, sp_CrO4m2])]
  constructor <;> intro h <;> (dsimp [sp_Cr2O3, sp_CrO4m2] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2p_Cr3p_v1 : Pt := ((0 : ℚ), (((-1035540000) : ℚ) / 2412133303))
def edge_Cr2p_Cr3p_v2 : Pt := (((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303))
theorem edge_Cr2p_Cr3p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2p_Cr3p_v1.1 + lam * edge_Cr2p_Cr3p_v2.1
    let E  := (1 - lam) * edge_Cr2p_Cr3p_v1.2 + lam * edge_Cr2p_Cr3p_v2.2
    phi sp_Cr2p pH E = phi sp_Cr3p pH E :=
  edge_equilibrium sp_Cr2p sp_Cr3p edge_Cr2p_Cr3p_v1 edge_Cr2p_Cr3p_v2
    (by norm_num [sp_Cr2p, sp_Cr3p, edge_Cr2p_Cr3p_v1, phi])
    (by norm_num [sp_Cr2p, sp_Cr3p, edge_Cr2p_Cr3p_v2, phi]) lam
theorem boundary_line_Cr2p_Cr3p (pH E : ℚ) :
    phi sp_Cr2p pH E = phi sp_Cr3p pH E ↔ E = (((-1035540000) : ℚ) / 2412133303) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Cr2p sp_Cr3p (by norm_num [sp_Cr2p, sp_Cr3p])]
  constructor <;> intro h <;> (dsimp [sp_Cr2p, sp_Cr3p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr2p_CrOH2p_v1 : Pt := (((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303))
def edge_Cr2p_CrOH2p_v2 : Pt := (((14624413377911 : ℚ) / 3567545155137), (((-26162551727911) : ℚ) / 60303332575000))
theorem edge_Cr2p_CrOH2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr2p_CrOH2p_v1.1 + lam * edge_Cr2p_CrOH2p_v2.1
    let E  := (1 - lam) * edge_Cr2p_CrOH2p_v1.2 + lam * edge_Cr2p_CrOH2p_v2.2
    phi sp_Cr2p pH E = phi sp_CrOH2p pH E :=
  edge_equilibrium sp_Cr2p sp_CrOH2p edge_Cr2p_CrOH2p_v1 edge_Cr2p_CrOH2p_v2
    (by norm_num [sp_Cr2p, sp_CrOH2p, edge_Cr2p_CrOH2p_v1, phi])
    (by norm_num [sp_Cr2p, sp_CrOH2p, edge_Cr2p_CrOH2p_v2, phi]) lam
theorem boundary_line_Cr2p_CrOH2p (pH E : ℚ) :
    phi sp_Cr2p pH E = phi sp_CrOH2p pH E ↔ E = (((-461525534) : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cr2p sp_CrOH2p (by norm_num [sp_Cr2p, sp_CrOH2p])]
  constructor <;> intro h <;> (dsimp [sp_Cr2p, sp_CrOH2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr3p_CrOH2p_v1 : Pt := (((14350361650000 : ℚ) / 3567545155137), (((-1035540000) : ℚ) / 2412133303))
def edge_Cr3p_CrOH2p_v2 : Pt := (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909))
theorem edge_Cr3p_CrOH2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr3p_CrOH2p_v1.1 + lam * edge_Cr3p_CrOH2p_v2.1
    let E  := (1 - lam) * edge_Cr3p_CrOH2p_v1.2 + lam * edge_Cr3p_CrOH2p_v2.2
    phi sp_Cr3p pH E = phi sp_CrOH2p pH E :=
  edge_equilibrium sp_Cr3p sp_CrOH2p edge_Cr3p_CrOH2p_v1 edge_Cr3p_CrOH2p_v2
    (by norm_num [sp_Cr3p, sp_CrOH2p, edge_Cr3p_CrOH2p_v1, phi])
    (by norm_num [sp_Cr3p, sp_CrOH2p, edge_Cr3p_CrOH2p_v2, phi]) lam
theorem boundary_line_Cr3p_CrOH2p (pH E : ℚ) :
    phi sp_Cr3p pH E = phi sp_CrOH2p pH E ↔ pH = ((14350361650000 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_Cr3p sp_CrOH2p (by norm_num [sp_Cr3p, sp_CrOH2p]) (by norm_num [sp_Cr3p, sp_CrOH2p])]
  constructor <;> intro h <;> (dsimp [sp_Cr3p, sp_CrOH2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cr3p_HCrO4m_v1 : Pt := ((0 : ℚ), ((9659897864 : ℚ) / 7236399909))
def edge_Cr3p_HCrO4m_v2 : Pt := (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909))
theorem edge_Cr3p_HCrO4m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cr3p_HCrO4m_v1.1 + lam * edge_Cr3p_HCrO4m_v2.1
    let E  := (1 - lam) * edge_Cr3p_HCrO4m_v1.2 + lam * edge_Cr3p_HCrO4m_v2.2
    phi sp_Cr3p pH E = phi sp_HCrO4m pH E :=
  edge_equilibrium sp_Cr3p sp_HCrO4m edge_Cr3p_HCrO4m_v1 edge_Cr3p_HCrO4m_v2
    (by norm_num [sp_Cr3p, sp_HCrO4m, edge_Cr3p_HCrO4m_v1, phi])
    (by norm_num [sp_Cr3p, sp_HCrO4m, edge_Cr3p_HCrO4m_v2, phi]) lam
theorem boundary_line_Cr3p_HCrO4m (pH E : ℚ) :
    phi sp_Cr3p pH E = phi sp_HCrO4m pH E ↔ E = ((9659897864 : ℚ) / 7236399909) + (((-3451) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cr3p sp_HCrO4m (by norm_num [sp_Cr3p, sp_HCrO4m])]
  constructor <;> intro h <;> (dsimp [sp_Cr3p, sp_HCrO4m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_CrOH2p_HCrO4m_v1 : Pt := (((14350361650000 : ℚ) / 3567545155137), ((5641796602 : ℚ) / 7236399909))
def edge_CrOH2p_HCrO4m_v2 : Pt := (((14624413377911 : ℚ) / 3567545155137), ((69700302341267 : ℚ) / 90454998862500))
theorem edge_CrOH2p_HCrO4m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_CrOH2p_HCrO4m_v1.1 + lam * edge_CrOH2p_HCrO4m_v2.1
    let E  := (1 - lam) * edge_CrOH2p_HCrO4m_v1.2 + lam * edge_CrOH2p_HCrO4m_v2.2
    phi sp_CrOH2p pH E = phi sp_HCrO4m pH E :=
  edge_equilibrium sp_CrOH2p sp_HCrO4m edge_CrOH2p_HCrO4m_v1 edge_CrOH2p_HCrO4m_v2
    (by norm_num [sp_CrOH2p, sp_HCrO4m, edge_CrOH2p_HCrO4m_v1, phi])
    (by norm_num [sp_CrOH2p, sp_HCrO4m, edge_CrOH2p_HCrO4m_v2, phi]) lam
theorem boundary_line_CrOH2p_HCrO4m (pH E : ℚ) :
    phi sp_CrOH2p pH E = phi sp_HCrO4m pH E ↔ E = ((9085883398 : ℚ) / 7236399909) + (((-1479) : ℚ) / 12500) * pH := by
  rw [nernst_line_iff sp_CrOH2p sp_HCrO4m (by norm_num [sp_CrOH2p, sp_HCrO4m])]
  constructor <;> intro h <;> (dsimp [sp_CrOH2p, sp_HCrO4m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_HCrO4m_CrO4m2_v1 : Pt := (((23273500000000 : ℚ) / 3567545155137), ((52402129097089 : ℚ) / 90454998862500))
def edge_HCrO4m_CrO4m2_v2 : Pt := (((23273500000000 : ℚ) / 3567545155137), (2 : ℚ))
theorem edge_HCrO4m_CrO4m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_HCrO4m_CrO4m2_v1.1 + lam * edge_HCrO4m_CrO4m2_v2.1
    let E  := (1 - lam) * edge_HCrO4m_CrO4m2_v1.2 + lam * edge_HCrO4m_CrO4m2_v2.2
    phi sp_HCrO4m pH E = phi sp_CrO4m2 pH E :=
  edge_equilibrium sp_HCrO4m sp_CrO4m2 edge_HCrO4m_CrO4m2_v1 edge_HCrO4m_CrO4m2_v2
    (by norm_num [sp_HCrO4m, sp_CrO4m2, edge_HCrO4m_CrO4m2_v1, phi])
    (by norm_num [sp_HCrO4m, sp_CrO4m2, edge_HCrO4m_CrO4m2_v2, phi]) lam
theorem boundary_line_HCrO4m_CrO4m2 (pH E : ℚ) :
    phi sp_HCrO4m pH E = phi sp_CrO4m2 pH E ↔ pH = ((23273500000000 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_HCrO4m sp_CrO4m2 (by norm_num [sp_HCrO4m, sp_CrO4m2]) (by norm_num [sp_HCrO4m, sp_CrO4m2])]
  constructor <;> intro h <;> (dsimp [sp_HCrO4m, sp_CrO4m2] at h ⊢; ring_nf at h ⊢; linarith)

def shoelace2 : List Pt → ℚ
  | [] => 0
  | p0 :: rest =>
    let rec go (prev : Pt) : List Pt → ℚ
      | [] => prev.1 * p0.2 - p0.1 * prev.2
      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs
    go p0 rest

theorem domain_area_partition : shoelace2 poly_Cr + shoelace2 poly_Cr2O3 + shoelace2 poly_Cr2p + shoelace2 poly_Cr3p + shoelace2 poly_CrOH2p + shoelace2 poly_HCrO4m + shoelace2 poly_CrO4m2 = 112 := by
  norm_num [shoelace2, shoelace2.go, poly_Cr, poly_Cr2O3, poly_Cr2p, poly_Cr3p, poly_CrOH2p, poly_HCrO4m, poly_CrO4m2]

#print axioms region_dom_Cr
#print axioms strict_interior_Cr
#print axioms region_dom_Cr2O3
#print axioms strict_interior_Cr2O3
#print axioms water_stable_Cr2O3
#print axioms region_dom_Cr2p
#print axioms strict_interior_Cr2p
#print axioms region_dom_Cr3p
#print axioms strict_interior_Cr3p
#print axioms water_stable_Cr3p
#print axioms region_dom_CrOH2p
#print axioms strict_interior_CrOH2p
#print axioms water_stable_CrOH2p
#print axioms region_dom_HCrO4m
#print axioms strict_interior_HCrO4m
#print axioms water_stable_HCrO4m
#print axioms region_dom_CrO4m2
#print axioms strict_interior_CrO4m2
#print axioms water_stable_CrO4m2
#print axioms edge_Cr_Cr2O3_eq
#print axioms boundary_line_Cr_Cr2O3
#print axioms edge_Cr_Cr2p_eq
#print axioms boundary_line_Cr_Cr2p
#print axioms edge_Cr2O3_Cr2p_eq
#print axioms boundary_line_Cr2O3_Cr2p
#print axioms edge_Cr2O3_CrOH2p_eq
#print axioms boundary_line_Cr2O3_CrOH2p
#print axioms edge_Cr2O3_HCrO4m_eq
#print axioms boundary_line_Cr2O3_HCrO4m
#print axioms edge_Cr2O3_CrO4m2_eq
#print axioms boundary_line_Cr2O3_CrO4m2
#print axioms edge_Cr2p_Cr3p_eq
#print axioms boundary_line_Cr2p_Cr3p
#print axioms edge_Cr2p_CrOH2p_eq
#print axioms boundary_line_Cr2p_CrOH2p
#print axioms edge_Cr3p_CrOH2p_eq
#print axioms boundary_line_Cr3p_CrOH2p
#print axioms edge_Cr3p_HCrO4m_eq
#print axioms boundary_line_Cr3p_HCrO4m
#print axioms edge_CrOH2p_HCrO4m_eq
#print axioms boundary_line_CrOH2p_HCrO4m
#print axioms edge_HCrO4m_CrO4m2_eq
#print axioms boundary_line_HCrO4m_CrO4m2
#print axioms domain_area_partition

end Cert_Pourbaix_Cr_H2O

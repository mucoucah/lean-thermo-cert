import ThermoCert.PourbaixChecker

/-! Phase 4 End-to-End Kernel-Verified Aqueous Pourbaix Certificate: Fe_H2O
Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^(-6) M, domain [0, 14] x [-2, 2] V (SHE).
Data source: jedick/CHNOSZ OBIGT (HDNB78, RHF78.2, SH88, JOH92, SSWS97, MGN03, LS20, AZ23).
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert_Pourbaix_Fe_H2O
open Finset PourbaixChecker

/-- Fe(cr) (ΔG°_f = 0 cal/mol, ref: RHF78.2) -/
def sp_Fe : Species := ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
/-- Fe3O4(cr) (ΔG°_f = -242574 cal/mol, ref: HDNB78) -/
def sp_Fe3O4 : Species := ⟨(((-1655102536) : ℚ) / 7236399909), (((-493) : ℚ) / 3125), (((-8) : ℚ) / 3)⟩
/-- Fe2O3(cr) (ΔG°_f = -178155 cal/mol, ref: HDNB78) -/
def sp_Fe2O3 : Species := ⟨(((-423204801) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- FeOOH(cr) (ΔG°_f = -117065 cal/mol, ref: MGN03) -/
def sp_FeOOH : Species := ⟨(((-385930068) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Fe(OH)2(cr) (ΔG°_f = -117730 cal/mol, ref: LS20) -/
def sp_FeOH2 : Species := ⟨(((-455489068) : ℚ) / 2412133303), (((-1479) : ℚ) / 12500), ((-2) : ℚ)⟩
/-- Fe2+(aq) (ΔG°_f = -21870 cal/mol, ref: SSWS97) -/
def sp_Fe2p : Species := ⟨(((-39297660465411) : ℚ) / 30151666287500), (0 : ℚ), ((-2) : ℚ)⟩
/-- Fe3+(aq) (ΔG°_f = -4120 cal/mol, ref: SSWS97) -/
def sp_Fe3p : Species := ⟨(((-16089535465411) : ℚ) / 30151666287500), (0 : ℚ), ((-3) : ℚ)⟩
/-- FeOH+(aq) (ΔG°_f = -65850 cal/mol, ref: SSWS97) -/
def sp_FeOHp : Species := ⟨(((-22682329640411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- HFeO2-(aq) (ΔG°_f = -95400 cal/mol, ref: SSWS97) -/
def sp_HFeO2m : Species := ⟨((556531573243 : ℚ) / 1310942012500), (((-4437) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- FeO2-(aq) (ΔG°_f = -88000 cal/mol, ref: SSWS97) -/
def sp_FeO2m : Species := ⟨((22475726184589 : ℚ) / 30151666287500), (((-1479) : ℚ) / 6250), ((-3) : ℚ)⟩

def allSpecies : List Species := [sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m]

def poly_Fe : List Pt := [(((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500)), (((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500)), (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000)), ((0 : ℚ), (((-39297660465411) : ℚ) / 60303332575000)), ((0 : ℚ), ((-2) : ℚ)), ((14 : ℚ), ((-2) : ℚ)), ((14 : ℚ), (((-337599033007) : ℚ) / 327735503125))]
theorem dom_chk_Fe : checkRegionDom allSpecies sp_Fe poly_Fe = true := by
  norm_num [checkRegionDom, allSpecies, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe, phi]
theorem region_dom_Fe : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Fe.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Fe (∑ k, lam k * poly_Fe[k.1].1) (∑ k, lam k * poly_Fe[k.1].2) ≤
      phi t (∑ k, lam k * poly_Fe[k.1].1) (∑ k, lam k * poly_Fe[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Fe poly_Fe dom_chk_Fe
theorem strict_chk_Fe : checkStrictInterior allSpecies sp_Fe poly_Fe = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe, phi]
theorem strict_interior_Fe : ∀ t ∈ allSpecies, t ≠ sp_Fe → ∀ (lam : Fin poly_Fe.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Fe (∑ k, lam k * poly_Fe[k.1].1) (∑ k, lam k * poly_Fe[k.1].2) <
      phi t (∑ k, lam k * poly_Fe[k.1].1) (∑ k, lam k * poly_Fe[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Fe poly_Fe strict_chk_Fe

def poly_Fe3O4 : List Pt := [(((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000)), (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000)), (((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500)), (((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500)), (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))]
theorem dom_chk_Fe3O4 : checkRegionDom allSpecies sp_Fe3O4 poly_Fe3O4 = true := by
  norm_num [checkRegionDom, allSpecies, sp_Fe3O4, sp_Fe, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe3O4, phi]
theorem region_dom_Fe3O4 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Fe3O4.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Fe3O4 (∑ k, lam k * poly_Fe3O4[k.1].1) (∑ k, lam k * poly_Fe3O4[k.1].2) ≤
      phi t (∑ k, lam k * poly_Fe3O4[k.1].1) (∑ k, lam k * poly_Fe3O4[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Fe3O4 poly_Fe3O4 dom_chk_Fe3O4
theorem strict_chk_Fe3O4 : checkStrictInterior allSpecies sp_Fe3O4 poly_Fe3O4 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Fe3O4, sp_Fe, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe3O4, phi]
theorem strict_interior_Fe3O4 : ∀ t ∈ allSpecies, t ≠ sp_Fe3O4 → ∀ (lam : Fin poly_Fe3O4.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Fe3O4 (∑ k, lam k * poly_Fe3O4[k.1].1) (∑ k, lam k * poly_Fe3O4[k.1].2) <
      phi t (∑ k, lam k * poly_Fe3O4[k.1].1) (∑ k, lam k * poly_Fe3O4[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Fe3O4 poly_Fe3O4 strict_chk_Fe3O4
def water_witness_Fe3O4 : Pt := (((9573987907229 : ℚ) / 930663953514), (((-191290111891267) : ℚ) / 361819995450000))
theorem water_window_witness_Fe3O4 :
    E_HER water_witness_Fe3O4.1 < water_witness_Fe3O4.2 ∧ water_witness_Fe3O4.2 < E_OER water_witness_Fe3O4.1 := by
  norm_num [water_witness_Fe3O4, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Fe3O4 : checkStrictWitness allSpecies sp_Fe3O4 water_witness_Fe3O4 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Fe3O4, sp_Fe, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, water_witness_Fe3O4, phi]
theorem water_stable_Fe3O4 :
    E_HER water_witness_Fe3O4.1 < water_witness_Fe3O4.2 ∧ water_witness_Fe3O4.2 < E_OER water_witness_Fe3O4.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Fe3O4 → phi sp_Fe3O4 water_witness_Fe3O4.1 water_witness_Fe3O4.2 < phi t water_witness_Fe3O4.1 water_witness_Fe3O4.2) :=
  ⟨water_window_witness_Fe3O4.1, water_window_witness_Fe3O4.2, strict_witness_of_bool allSpecies sp_Fe3O4 water_witness_Fe3O4 water_dom_chk_Fe3O4⟩

def poly_Fe2O3 : List Pt := [((14 : ℚ), (((-18090286197089) : ℚ) / 30151666287500)), ((14 : ℚ), (2 : ℚ)), (((21598950905822 : ℚ) / 10702635465411), (2 : ℚ)), (((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303)), (((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000)), (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))]
theorem dom_chk_Fe2O3 : checkRegionDom allSpecies sp_Fe2O3 poly_Fe2O3 = true := by
  norm_num [checkRegionDom, allSpecies, sp_Fe2O3, sp_Fe, sp_Fe3O4, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe2O3, phi]
theorem region_dom_Fe2O3 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Fe2O3.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Fe2O3 (∑ k, lam k * poly_Fe2O3[k.1].1) (∑ k, lam k * poly_Fe2O3[k.1].2) ≤
      phi t (∑ k, lam k * poly_Fe2O3[k.1].1) (∑ k, lam k * poly_Fe2O3[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Fe2O3 poly_Fe2O3 dom_chk_Fe2O3
theorem strict_chk_Fe2O3 : checkStrictInterior allSpecies sp_Fe2O3 poly_Fe2O3 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Fe2O3, sp_Fe, sp_Fe3O4, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe2O3, phi]
theorem strict_interior_Fe2O3 : ∀ t ∈ allSpecies, t ≠ sp_Fe2O3 → ∀ (lam : Fin poly_Fe2O3.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Fe2O3 (∑ k, lam k * poly_Fe2O3[k.1].1) (∑ k, lam k * poly_Fe2O3[k.1].2) <
      phi t (∑ k, lam k * poly_Fe2O3[k.1].1) (∑ k, lam k * poly_Fe2O3[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Fe2O3 poly_Fe2O3 strict_chk_Fe2O3
def water_witness_Fe2O3 : Pt := (((33405412845407 : ℚ) / 3777400752498), ((136789166767123 : ℚ) / 1085459986350000))
theorem water_window_witness_Fe2O3 :
    E_HER water_witness_Fe2O3.1 < water_witness_Fe2O3.2 ∧ water_witness_Fe2O3.2 < E_OER water_witness_Fe2O3.1 := by
  norm_num [water_witness_Fe2O3, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Fe2O3 : checkStrictWitness allSpecies sp_Fe2O3 water_witness_Fe2O3 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Fe2O3, sp_Fe, sp_Fe3O4, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, water_witness_Fe2O3, phi]
theorem water_stable_Fe2O3 :
    E_HER water_witness_Fe2O3.1 < water_witness_Fe2O3.2 ∧ water_witness_Fe2O3.2 < E_OER water_witness_Fe2O3.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Fe2O3 → phi sp_Fe2O3 water_witness_Fe2O3.1 water_witness_Fe2O3.2 < phi t water_witness_Fe2O3.1 water_witness_Fe2O3.2) :=
  ⟨water_window_witness_Fe2O3.1, water_window_witness_Fe2O3.2, strict_witness_of_bool allSpecies sp_Fe2O3 water_witness_Fe2O3 water_dom_chk_Fe2O3⟩

def poly_FeOH2 : List Pt := [(((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500)), (((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500)), (((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500)), (((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500))]
theorem dom_chk_FeOH2 : checkRegionDom allSpecies sp_FeOH2 poly_FeOH2 = true := by
  norm_num [checkRegionDom, allSpecies, sp_FeOH2, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_FeOH2, phi]
theorem region_dom_FeOH2 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_FeOH2.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_FeOH2 (∑ k, lam k * poly_FeOH2[k.1].1) (∑ k, lam k * poly_FeOH2[k.1].2) ≤
      phi t (∑ k, lam k * poly_FeOH2[k.1].1) (∑ k, lam k * poly_FeOH2[k.1].2) :=
  region_dominance_of_bool allSpecies sp_FeOH2 poly_FeOH2 dom_chk_FeOH2
theorem strict_chk_FeOH2 : checkStrictInterior allSpecies sp_FeOH2 poly_FeOH2 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_FeOH2, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_FeOH2, phi]
theorem strict_interior_FeOH2 : ∀ t ∈ allSpecies, t ≠ sp_FeOH2 → ∀ (lam : Fin poly_FeOH2.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_FeOH2 (∑ k, lam k * poly_FeOH2[k.1].1) (∑ k, lam k * poly_FeOH2[k.1].2) <
      phi t (∑ k, lam k * poly_FeOH2[k.1].1) (∑ k, lam k * poly_FeOH2[k.1].2) :=
  strict_interior_of_bool allSpecies sp_FeOH2 poly_FeOH2 strict_chk_FeOH2

def poly_Fe2p : List Pt := [(((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303)), ((0 : ℚ), ((1856650000 : ℚ) / 2412133303)), ((0 : ℚ), (((-39297660465411) : ℚ) / 60303332575000)), (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000)), (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000)), (((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000))]
theorem dom_chk_Fe2p : checkRegionDom allSpecies sp_Fe2p poly_Fe2p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Fe2p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe2p, phi]
theorem region_dom_Fe2p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Fe2p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Fe2p (∑ k, lam k * poly_Fe2p[k.1].1) (∑ k, lam k * poly_Fe2p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Fe2p[k.1].1) (∑ k, lam k * poly_Fe2p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Fe2p poly_Fe2p dom_chk_Fe2p
theorem strict_chk_Fe2p : checkStrictInterior allSpecies sp_Fe2p poly_Fe2p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Fe2p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe2p, phi]
theorem strict_interior_Fe2p : ∀ t ∈ allSpecies, t ≠ sp_Fe2p → ∀ (lam : Fin poly_Fe2p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Fe2p (∑ k, lam k * poly_Fe2p[k.1].1) (∑ k, lam k * poly_Fe2p[k.1].2) <
      phi t (∑ k, lam k * poly_Fe2p[k.1].1) (∑ k, lam k * poly_Fe2p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Fe2p poly_Fe2p strict_chk_Fe2p
def water_witness_Fe2p : Pt := (((68790048991096 : ℚ) / 17837725775685), ((61318956953767 : ℚ) / 452274994312500))
theorem water_window_witness_Fe2p :
    E_HER water_witness_Fe2p.1 < water_witness_Fe2p.2 ∧ water_witness_Fe2p.2 < E_OER water_witness_Fe2p.1 := by
  norm_num [water_witness_Fe2p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Fe2p : checkStrictWitness allSpecies sp_Fe2p water_witness_Fe2p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Fe2p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe3p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, water_witness_Fe2p, phi]
theorem water_stable_Fe2p :
    E_HER water_witness_Fe2p.1 < water_witness_Fe2p.2 ∧ water_witness_Fe2p.2 < E_OER water_witness_Fe2p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Fe2p → phi sp_Fe2p water_witness_Fe2p.1 water_witness_Fe2p.2 < phi t water_witness_Fe2p.1 water_witness_Fe2p.2) :=
  ⟨water_window_witness_Fe2p.1, water_window_witness_Fe2p.2, strict_witness_of_bool allSpecies sp_Fe2p water_witness_Fe2p water_dom_chk_Fe2p⟩

def poly_Fe3p : List Pt := [((0 : ℚ), ((1856650000 : ℚ) / 2412133303)), (((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303)), (((21598950905822 : ℚ) / 10702635465411), (2 : ℚ)), ((0 : ℚ), (2 : ℚ))]
theorem dom_chk_Fe3p : checkRegionDom allSpecies sp_Fe3p poly_Fe3p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Fe3p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe3p, phi]
theorem region_dom_Fe3p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Fe3p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Fe3p (∑ k, lam k * poly_Fe3p[k.1].1) (∑ k, lam k * poly_Fe3p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Fe3p[k.1].1) (∑ k, lam k * poly_Fe3p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Fe3p poly_Fe3p dom_chk_Fe3p
theorem strict_chk_Fe3p : checkStrictInterior allSpecies sp_Fe3p poly_Fe3p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Fe3p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, poly_Fe3p, phi]
theorem strict_interior_Fe3p : ∀ t ∈ allSpecies, t ≠ sp_Fe3p → ∀ (lam : Fin poly_Fe3p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Fe3p (∑ k, lam k * poly_Fe3p[k.1].1) (∑ k, lam k * poly_Fe3p[k.1].2) <
      phi t (∑ k, lam k * poly_Fe3p[k.1].1) (∑ k, lam k * poly_Fe3p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Fe3p poly_Fe3p strict_chk_Fe3p
def water_witness_Fe3p : Pt := (((10799475452911 : ℚ) / 10702635465411), ((350806817022089 : ℚ) / 361819995450000))
theorem water_window_witness_Fe3p :
    E_HER water_witness_Fe3p.1 < water_witness_Fe3p.2 ∧ water_witness_Fe3p.2 < E_OER water_witness_Fe3p.1 := by
  norm_num [water_witness_Fe3p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Fe3p : checkStrictWitness allSpecies sp_Fe3p water_witness_Fe3p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Fe3p, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_FeOHp, sp_HFeO2m, sp_FeO2m, water_witness_Fe3p, phi]
theorem water_stable_Fe3p :
    E_HER water_witness_Fe3p.1 < water_witness_Fe3p.2 ∧ water_witness_Fe3p.2 < E_OER water_witness_Fe3p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Fe3p → phi sp_Fe3p water_witness_Fe3p.1 water_witness_Fe3p.2 < phi t water_witness_Fe3p.1 water_witness_Fe3p.2) :=
  ⟨water_window_witness_Fe3p.1, water_window_witness_Fe3p.2, strict_witness_of_bool allSpecies sp_Fe3p water_witness_Fe3p water_dom_chk_Fe3p⟩

def poly_FeOHp : List Pt := [(((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500)), (((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500)), (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000)), (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000))]
theorem dom_chk_FeOHp : checkRegionDom allSpecies sp_FeOHp poly_FeOHp = true := by
  norm_num [checkRegionDom, allSpecies, sp_FeOHp, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_HFeO2m, sp_FeO2m, poly_FeOHp, phi]
theorem region_dom_FeOHp : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_FeOHp.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_FeOHp (∑ k, lam k * poly_FeOHp[k.1].1) (∑ k, lam k * poly_FeOHp[k.1].2) ≤
      phi t (∑ k, lam k * poly_FeOHp[k.1].1) (∑ k, lam k * poly_FeOHp[k.1].2) :=
  region_dominance_of_bool allSpecies sp_FeOHp poly_FeOHp dom_chk_FeOHp
theorem strict_chk_FeOHp : checkStrictInterior allSpecies sp_FeOHp poly_FeOHp = true := by
  norm_num [checkStrictInterior, allSpecies, sp_FeOHp, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_HFeO2m, sp_FeO2m, poly_FeOHp, phi]
theorem strict_interior_FeOHp : ∀ t ∈ allSpecies, t ≠ sp_FeOHp → ∀ (lam : Fin poly_FeOHp.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_FeOHp (∑ k, lam k * poly_FeOHp[k.1].1) (∑ k, lam k * poly_FeOHp[k.1].2) <
      phi t (∑ k, lam k * poly_FeOHp[k.1].1) (∑ k, lam k * poly_FeOHp[k.1].2) :=
  strict_interior_of_bool allSpecies sp_FeOHp poly_FeOHp strict_chk_FeOHp

def poly_HFeO2m : List Pt := [(((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500)), (((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500)), ((14 : ℚ), (((-337599033007) : ℚ) / 327735503125)), ((14 : ℚ), (((-18090286197089) : ℚ) / 30151666287500)), (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))]
theorem dom_chk_HFeO2m : checkRegionDom allSpecies sp_HFeO2m poly_HFeO2m = true := by
  norm_num [checkRegionDom, allSpecies, sp_HFeO2m, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_FeO2m, poly_HFeO2m, phi]
theorem region_dom_HFeO2m : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_HFeO2m.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_HFeO2m (∑ k, lam k * poly_HFeO2m[k.1].1) (∑ k, lam k * poly_HFeO2m[k.1].2) ≤
      phi t (∑ k, lam k * poly_HFeO2m[k.1].1) (∑ k, lam k * poly_HFeO2m[k.1].2) :=
  region_dominance_of_bool allSpecies sp_HFeO2m poly_HFeO2m dom_chk_HFeO2m
theorem strict_chk_HFeO2m : checkStrictInterior allSpecies sp_HFeO2m poly_HFeO2m = true := by
  norm_num [checkStrictInterior, allSpecies, sp_HFeO2m, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_FeO2m, poly_HFeO2m, phi]
theorem strict_interior_HFeO2m : ∀ t ∈ allSpecies, t ≠ sp_HFeO2m → ∀ (lam : Fin poly_HFeO2m.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_HFeO2m (∑ k, lam k * poly_HFeO2m[k.1].1) (∑ k, lam k * poly_HFeO2m[k.1].2) <
      phi t (∑ k, lam k * poly_HFeO2m[k.1].1) (∑ k, lam k * poly_HFeO2m[k.1].2) :=
  strict_interior_of_bool allSpecies sp_HFeO2m poly_HFeO2m strict_chk_HFeO2m
def water_witness_HFeO2m : Pt := (((138826510174144 : ℚ) / 10702635465411), (((-121274812847089) : ℚ) / 180909997725000))
theorem water_window_witness_HFeO2m :
    E_HER water_witness_HFeO2m.1 < water_witness_HFeO2m.2 ∧ water_witness_HFeO2m.2 < E_OER water_witness_HFeO2m.1 := by
  norm_num [water_witness_HFeO2m, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_HFeO2m : checkStrictWitness allSpecies sp_HFeO2m water_witness_HFeO2m = true := by
  norm_num [checkStrictWitness, allSpecies, sp_HFeO2m, sp_Fe, sp_Fe3O4, sp_Fe2O3, sp_FeOOH, sp_FeOH2, sp_Fe2p, sp_Fe3p, sp_FeOHp, sp_FeO2m, water_witness_HFeO2m, phi]
theorem water_stable_HFeO2m :
    E_HER water_witness_HFeO2m.1 < water_witness_HFeO2m.2 ∧ water_witness_HFeO2m.2 < E_OER water_witness_HFeO2m.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_HFeO2m → phi sp_HFeO2m water_witness_HFeO2m.1 water_witness_HFeO2m.2 < phi t water_witness_HFeO2m.1 water_witness_HFeO2m.2) :=
  ⟨water_window_witness_HFeO2m.1, water_window_witness_HFeO2m.2, strict_witness_of_bool allSpecies sp_HFeO2m water_witness_HFeO2m water_dom_chk_HFeO2m⟩

def edge_Fe_FeOH2_v1 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500))
def edge_Fe_FeOH2_v2 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500))
theorem edge_Fe_FeOH2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe_FeOH2_v1.1 + lam * edge_Fe_FeOH2_v2.1
    let E  := (1 - lam) * edge_Fe_FeOH2_v1.2 + lam * edge_Fe_FeOH2_v2.2
    phi sp_Fe pH E = phi sp_FeOH2 pH E :=
  edge_equilibrium sp_Fe sp_FeOH2 edge_Fe_FeOH2_v1 edge_Fe_FeOH2_v2
    (by norm_num [sp_Fe, sp_FeOH2, edge_Fe_FeOH2_v1, phi])
    (by norm_num [sp_Fe, sp_FeOH2, edge_Fe_FeOH2_v2, phi]) lam
theorem boundary_line_Fe_FeOH2 (pH E : ℚ) :
    phi sp_Fe pH E = phi sp_FeOH2 pH E ↔ E = (((-227744534) : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Fe sp_FeOH2 (by norm_num [sp_Fe, sp_FeOH2])]
  constructor <;> intro h <;> (dsimp [sp_Fe, sp_FeOH2] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe_Fe2p_v1 : Pt := ((0 : ℚ), (((-39297660465411) : ℚ) / 60303332575000))
def edge_Fe_Fe2p_v2 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000))
theorem edge_Fe_Fe2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe_Fe2p_v1.1 + lam * edge_Fe_Fe2p_v2.1
    let E  := (1 - lam) * edge_Fe_Fe2p_v1.2 + lam * edge_Fe_Fe2p_v2.2
    phi sp_Fe pH E = phi sp_Fe2p pH E :=
  edge_equilibrium sp_Fe sp_Fe2p edge_Fe_Fe2p_v1 edge_Fe_Fe2p_v2
    (by norm_num [sp_Fe, sp_Fe2p, edge_Fe_Fe2p_v1, phi])
    (by norm_num [sp_Fe, sp_Fe2p, edge_Fe_Fe2p_v2, phi]) lam
theorem boundary_line_Fe_Fe2p (pH E : ℚ) :
    phi sp_Fe pH E = phi sp_Fe2p pH E ↔ E = (((-39297660465411) : ℚ) / 60303332575000) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Fe sp_Fe2p (by norm_num [sp_Fe, sp_Fe2p])]
  constructor <;> intro h <;> (dsimp [sp_Fe, sp_Fe2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe_FeOHp_v1 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000))
def edge_Fe_FeOHp_v2 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500))
theorem edge_Fe_FeOHp_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe_FeOHp_v1.1 + lam * edge_Fe_FeOHp_v2.1
    let E  := (1 - lam) * edge_Fe_FeOHp_v1.2 + lam * edge_Fe_FeOHp_v2.2
    phi sp_Fe pH E = phi sp_FeOHp pH E :=
  edge_equilibrium sp_Fe sp_FeOHp edge_Fe_FeOHp_v1 edge_Fe_FeOHp_v2
    (by norm_num [sp_Fe, sp_FeOHp, edge_Fe_FeOHp_v1, phi])
    (by norm_num [sp_Fe, sp_FeOHp, edge_Fe_FeOHp_v2, phi]) lam
theorem boundary_line_Fe_FeOHp (pH E : ℚ) :
    phi sp_Fe pH E = phi sp_FeOHp pH E ↔ E = (((-22682329640411) : ℚ) / 60303332575000) + (((-1479) : ℚ) / 50000) * pH := by
  rw [nernst_line_iff sp_Fe sp_FeOHp (by norm_num [sp_Fe, sp_FeOHp])]
  constructor <;> intro h <;> (dsimp [sp_Fe, sp_FeOHp] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe_HFeO2m_v1 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500))
def edge_Fe_HFeO2m_v2 : Pt := ((14 : ℚ), (((-337599033007) : ℚ) / 327735503125))
theorem edge_Fe_HFeO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe_HFeO2m_v1.1 + lam * edge_Fe_HFeO2m_v2.1
    let E  := (1 - lam) * edge_Fe_HFeO2m_v1.2 + lam * edge_Fe_HFeO2m_v2.2
    phi sp_Fe pH E = phi sp_HFeO2m pH E :=
  edge_equilibrium sp_Fe sp_HFeO2m edge_Fe_HFeO2m_v1 edge_Fe_HFeO2m_v2
    (by norm_num [sp_Fe, sp_HFeO2m, edge_Fe_HFeO2m_v1, phi])
    (by norm_num [sp_Fe, sp_HFeO2m, edge_Fe_HFeO2m_v2, phi]) lam
theorem boundary_line_Fe_HFeO2m (pH E : ℚ) :
    phi sp_Fe pH E = phi sp_HFeO2m pH E ↔ E = ((556531573243 : ℚ) / 2621884025000) + (((-4437) : ℚ) / 50000) * pH := by
  rw [nernst_line_iff sp_Fe sp_HFeO2m (by norm_num [sp_Fe, sp_HFeO2m])]
  constructor <;> intro h <;> (dsimp [sp_Fe, sp_HFeO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe3O4_Fe2O3_v1 : Pt := (((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000))
def edge_Fe3O4_Fe2O3_v2 : Pt := (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))
theorem edge_Fe3O4_Fe2O3_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe3O4_Fe2O3_v1.1 + lam * edge_Fe3O4_Fe2O3_v2.1
    let E  := (1 - lam) * edge_Fe3O4_Fe2O3_v1.2 + lam * edge_Fe3O4_Fe2O3_v2.2
    phi sp_Fe3O4 pH E = phi sp_Fe2O3 pH E :=
  edge_equilibrium sp_Fe3O4 sp_Fe2O3 edge_Fe3O4_Fe2O3_v1 edge_Fe3O4_Fe2O3_v2
    (by norm_num [sp_Fe3O4, sp_Fe2O3, edge_Fe3O4_Fe2O3_v1, phi])
    (by norm_num [sp_Fe3O4, sp_Fe2O3, edge_Fe3O4_Fe2O3_v2, phi]) lam
theorem boundary_line_Fe3O4_Fe2O3 (pH E : ℚ) :
    phi sp_Fe3O4 pH E = phi sp_Fe2O3 pH E ↔ E = ((385488133 : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Fe3O4 sp_Fe2O3 (by norm_num [sp_Fe3O4, sp_Fe2O3])]
  constructor <;> intro h <;> (dsimp [sp_Fe3O4, sp_Fe2O3] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe3O4_FeOH2_v1 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500))
def edge_Fe3O4_FeOH2_v2 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500))
theorem edge_Fe3O4_FeOH2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe3O4_FeOH2_v1.1 + lam * edge_Fe3O4_FeOH2_v2.1
    let E  := (1 - lam) * edge_Fe3O4_FeOH2_v1.2 + lam * edge_Fe3O4_FeOH2_v2.2
    phi sp_Fe3O4 pH E = phi sp_FeOH2 pH E :=
  edge_equilibrium sp_Fe3O4 sp_FeOH2 edge_Fe3O4_FeOH2_v1 edge_Fe3O4_FeOH2_v2
    (by norm_num [sp_Fe3O4, sp_FeOH2, edge_Fe3O4_FeOH2_v1, phi])
    (by norm_num [sp_Fe3O4, sp_FeOH2, edge_Fe3O4_FeOH2_v2, phi]) lam
theorem boundary_line_Fe3O4_FeOH2 (pH E : ℚ) :
    phi sp_Fe3O4 pH E = phi sp_FeOH2 pH E ↔ E = (((-144317666) : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Fe3O4 sp_FeOH2 (by norm_num [sp_Fe3O4, sp_FeOH2])]
  constructor <;> intro h <;> (dsimp [sp_Fe3O4, sp_FeOH2] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe3O4_Fe2p_v1 : Pt := (((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000))
def edge_Fe3O4_Fe2p_v2 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000))
theorem edge_Fe3O4_Fe2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe3O4_Fe2p_v1.1 + lam * edge_Fe3O4_Fe2p_v2.1
    let E  := (1 - lam) * edge_Fe3O4_Fe2p_v1.2 + lam * edge_Fe3O4_Fe2p_v2.2
    phi sp_Fe3O4 pH E = phi sp_Fe2p pH E :=
  edge_equilibrium sp_Fe3O4 sp_Fe2p edge_Fe3O4_Fe2p_v1 edge_Fe3O4_Fe2p_v2
    (by norm_num [sp_Fe3O4, sp_Fe2p, edge_Fe3O4_Fe2p_v1, phi])
    (by norm_num [sp_Fe3O4, sp_Fe2p, edge_Fe3O4_Fe2p_v2, phi]) lam
theorem boundary_line_Fe3O4_Fe2p (pH E : ℚ) :
    phi sp_Fe3O4 pH E = phi sp_Fe2p pH E ↔ E = ((97204199696233 : ℚ) / 60303332575000) + (((-1479) : ℚ) / 6250) * pH := by
  rw [nernst_line_iff sp_Fe3O4 sp_Fe2p (by norm_num [sp_Fe3O4, sp_Fe2p])]
  constructor <;> intro h <;> (dsimp [sp_Fe3O4, sp_Fe2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe3O4_FeOHp_v1 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000))
def edge_Fe3O4_FeOHp_v2 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500))
theorem edge_Fe3O4_FeOHp_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe3O4_FeOHp_v1.1 + lam * edge_Fe3O4_FeOHp_v2.1
    let E  := (1 - lam) * edge_Fe3O4_FeOHp_v1.2 + lam * edge_Fe3O4_FeOHp_v2.2
    phi sp_Fe3O4 pH E = phi sp_FeOHp pH E :=
  edge_equilibrium sp_Fe3O4 sp_FeOHp edge_Fe3O4_FeOHp_v1 edge_Fe3O4_FeOHp_v2
    (by norm_num [sp_Fe3O4, sp_FeOHp, edge_Fe3O4_FeOHp_v1, phi])
    (by norm_num [sp_Fe3O4, sp_FeOHp, edge_Fe3O4_FeOHp_v2, phi]) lam
theorem boundary_line_Fe3O4_FeOHp (pH E : ℚ) :
    phi sp_Fe3O4 pH E = phi sp_FeOHp pH E ↔ E = ((47358207221233 : ℚ) / 60303332575000) + (((-1479) : ℚ) / 10000) * pH := by
  rw [nernst_line_iff sp_Fe3O4 sp_FeOHp (by norm_num [sp_Fe3O4, sp_FeOHp])]
  constructor <;> intro h <;> (dsimp [sp_Fe3O4, sp_FeOHp] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe3O4_HFeO2m_v1 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500))
def edge_Fe3O4_HFeO2m_v2 : Pt := (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))
theorem edge_Fe3O4_HFeO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe3O4_HFeO2m_v1.1 + lam * edge_Fe3O4_HFeO2m_v2.1
    let E  := (1 - lam) * edge_Fe3O4_HFeO2m_v1.2 + lam * edge_Fe3O4_HFeO2m_v2.2
    phi sp_Fe3O4 pH E = phi sp_HFeO2m pH E :=
  edge_equilibrium sp_Fe3O4 sp_HFeO2m edge_Fe3O4_HFeO2m_v1 edge_Fe3O4_HFeO2m_v2
    (by norm_num [sp_Fe3O4, sp_HFeO2m, edge_Fe3O4_HFeO2m_v1, phi])
    (by norm_num [sp_Fe3O4, sp_HFeO2m, edge_Fe3O4_HFeO2m_v2, phi]) lam
theorem boundary_line_Fe3O4_HFeO2m (pH E : ℚ) :
    phi sp_Fe3O4 pH E = phi sp_HFeO2m pH E ↔ E = (((-59089460253767) : ℚ) / 60303332575000) + ((1479 : ℚ) / 50000) * pH := by
  rw [nernst_line_iff sp_Fe3O4 sp_HFeO2m (by norm_num [sp_Fe3O4, sp_HFeO2m])]
  constructor <;> intro h <;> (dsimp [sp_Fe3O4, sp_HFeO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe2O3_Fe2p_v1 : Pt := (((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303))
def edge_Fe2O3_Fe2p_v2 : Pt := (((29188998790411 : ℚ) / 3567545155137), (((-19551795465411) : ℚ) / 60303332575000))
theorem edge_Fe2O3_Fe2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe2O3_Fe2p_v1.1 + lam * edge_Fe2O3_Fe2p_v2.1
    let E  := (1 - lam) * edge_Fe2O3_Fe2p_v1.2 + lam * edge_Fe2O3_Fe2p_v2.2
    phi sp_Fe2O3 pH E = phi sp_Fe2p pH E :=
  edge_equilibrium sp_Fe2O3 sp_Fe2p edge_Fe2O3_Fe2p_v1 edge_Fe2O3_Fe2p_v2
    (by norm_num [sp_Fe2O3, sp_Fe2p, edge_Fe2O3_Fe2p_v1, phi])
    (by norm_num [sp_Fe2O3, sp_Fe2p, edge_Fe2O3_Fe2p_v2, phi]) lam
theorem boundary_line_Fe2O3_Fe2p (pH E : ℚ) :
    phi sp_Fe2O3 pH E = phi sp_Fe2p pH E ↔ E = ((34007600452911 : ℚ) / 30151666287500) + (((-4437) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Fe2O3 sp_Fe2p (by norm_num [sp_Fe2O3, sp_Fe2p])]
  constructor <;> intro h <;> (dsimp [sp_Fe2O3, sp_Fe2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe2O3_Fe3p_v1 : Pt := (((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303))
def edge_Fe2O3_Fe3p_v2 : Pt := (((21598950905822 : ℚ) / 10702635465411), (2 : ℚ))
theorem edge_Fe2O3_Fe3p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe2O3_Fe3p_v1.1 + lam * edge_Fe2O3_Fe3p_v2.1
    let E  := (1 - lam) * edge_Fe2O3_Fe3p_v1.2 + lam * edge_Fe2O3_Fe3p_v2.2
    phi sp_Fe2O3 pH E = phi sp_Fe3p pH E :=
  edge_equilibrium sp_Fe2O3 sp_Fe3p edge_Fe2O3_Fe3p_v1 edge_Fe2O3_Fe3p_v2
    (by norm_num [sp_Fe2O3, sp_Fe3p, edge_Fe2O3_Fe3p_v1, phi])
    (by norm_num [sp_Fe2O3, sp_Fe3p, edge_Fe2O3_Fe3p_v2, phi]) lam
theorem boundary_line_Fe2O3_Fe3p (pH E : ℚ) :
    phi sp_Fe2O3 pH E = phi sp_Fe3p pH E ↔ pH = ((21598950905822 : ℚ) / 10702635465411) := by
  rw [vertical_pH_iff sp_Fe2O3 sp_Fe3p (by norm_num [sp_Fe2O3, sp_Fe3p]) (by norm_num [sp_Fe2O3, sp_Fe3p])]
  constructor <;> intro h <;> (dsimp [sp_Fe2O3, sp_Fe3p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe2O3_HFeO2m_v1 : Pt := (((45817775719178 : ℚ) / 3567545155137), (((-18090286197089) : ℚ) / 30151666287500))
def edge_Fe2O3_HFeO2m_v2 : Pt := ((14 : ℚ), (((-18090286197089) : ℚ) / 30151666287500))
theorem edge_Fe2O3_HFeO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe2O3_HFeO2m_v1.1 + lam * edge_Fe2O3_HFeO2m_v2.1
    let E  := (1 - lam) * edge_Fe2O3_HFeO2m_v1.2 + lam * edge_Fe2O3_HFeO2m_v2.2
    phi sp_Fe2O3 pH E = phi sp_HFeO2m pH E :=
  edge_equilibrium sp_Fe2O3 sp_HFeO2m edge_Fe2O3_HFeO2m_v1 edge_Fe2O3_HFeO2m_v2
    (by norm_num [sp_Fe2O3, sp_HFeO2m, edge_Fe2O3_HFeO2m_v1, phi])
    (by norm_num [sp_Fe2O3, sp_HFeO2m, edge_Fe2O3_HFeO2m_v2, phi]) lam
theorem boundary_line_Fe2O3_HFeO2m (pH E : ℚ) :
    phi sp_Fe2O3 pH E = phi sp_HFeO2m pH E ↔ E = (((-18090286197089) : ℚ) / 30151666287500) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Fe2O3 sp_HFeO2m (by norm_num [sp_Fe2O3, sp_HFeO2m])]
  constructor <;> intro h <;> (dsimp [sp_Fe2O3, sp_HFeO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_FeOH2_FeOHp_v1 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-19835522965411) : ℚ) / 30151666287500))
def edge_FeOH2_FeOHp_v2 : Pt := (((11325810860274 : ℚ) / 1189181718379), (((-18792687115411) : ℚ) / 30151666287500))
theorem edge_FeOH2_FeOHp_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_FeOH2_FeOHp_v1.1 + lam * edge_FeOH2_FeOHp_v2.1
    let E  := (1 - lam) * edge_FeOH2_FeOHp_v1.2 + lam * edge_FeOH2_FeOHp_v2.2
    phi sp_FeOH2 pH E = phi sp_FeOHp pH E :=
  edge_equilibrium sp_FeOH2 sp_FeOHp edge_FeOH2_FeOHp_v1 edge_FeOH2_FeOHp_v2
    (by norm_num [sp_FeOH2, sp_FeOHp, edge_FeOH2_FeOHp_v1, phi])
    (by norm_num [sp_FeOH2, sp_FeOHp, edge_FeOH2_FeOHp_v2, phi]) lam
theorem boundary_line_FeOH2_FeOHp (pH E : ℚ) :
    phi sp_FeOH2 pH E = phi sp_FeOHp pH E ↔ pH = ((11325810860274 : ℚ) / 1189181718379) := by
  rw [vertical_pH_iff sp_FeOH2 sp_FeOHp (by norm_num [sp_FeOH2, sp_FeOHp]) (by norm_num [sp_FeOH2, sp_FeOHp])]
  constructor <;> intro h <;> (dsimp [sp_FeOH2, sp_FeOHp] at h ⊢; ring_nf at h ⊢; linarith)

def edge_FeOH2_HFeO2m_v1 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-21340646209589) : ℚ) / 30151666287500))
def edge_FeOH2_HFeO2m_v2 : Pt := (((1275437209282 : ℚ) / 123018798453), (((-20297810359589) : ℚ) / 30151666287500))
theorem edge_FeOH2_HFeO2m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_FeOH2_HFeO2m_v1.1 + lam * edge_FeOH2_HFeO2m_v2.1
    let E  := (1 - lam) * edge_FeOH2_HFeO2m_v1.2 + lam * edge_FeOH2_HFeO2m_v2.2
    phi sp_FeOH2 pH E = phi sp_HFeO2m pH E :=
  edge_equilibrium sp_FeOH2 sp_HFeO2m edge_FeOH2_HFeO2m_v1 edge_FeOH2_HFeO2m_v2
    (by norm_num [sp_FeOH2, sp_HFeO2m, edge_FeOH2_HFeO2m_v1, phi])
    (by norm_num [sp_FeOH2, sp_HFeO2m, edge_FeOH2_HFeO2m_v2, phi]) lam
theorem boundary_line_FeOH2_HFeO2m (pH E : ℚ) :
    phi sp_FeOH2 pH E = phi sp_HFeO2m pH E ↔ pH = ((1275437209282 : ℚ) / 123018798453) := by
  rw [vertical_pH_iff sp_FeOH2 sp_HFeO2m (by norm_num [sp_FeOH2, sp_HFeO2m]) (by norm_num [sp_FeOH2, sp_HFeO2m])]
  constructor <;> intro h <;> (dsimp [sp_FeOH2, sp_HFeO2m] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe2p_Fe3p_v1 : Pt := ((0 : ℚ), ((1856650000 : ℚ) / 2412133303))
def edge_Fe2p_Fe3p_v2 : Pt := (((21598950905822 : ℚ) / 10702635465411), ((1856650000 : ℚ) / 2412133303))
theorem edge_Fe2p_Fe3p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe2p_Fe3p_v1.1 + lam * edge_Fe2p_Fe3p_v2.1
    let E  := (1 - lam) * edge_Fe2p_Fe3p_v1.2 + lam * edge_Fe2p_Fe3p_v2.2
    phi sp_Fe2p pH E = phi sp_Fe3p pH E :=
  edge_equilibrium sp_Fe2p sp_Fe3p edge_Fe2p_Fe3p_v1 edge_Fe2p_Fe3p_v2
    (by norm_num [sp_Fe2p, sp_Fe3p, edge_Fe2p_Fe3p_v1, phi])
    (by norm_num [sp_Fe2p, sp_Fe3p, edge_Fe2p_Fe3p_v2, phi]) lam
theorem boundary_line_Fe2p_Fe3p (pH E : ℚ) :
    phi sp_Fe2p pH E = phi sp_Fe3p pH E ↔ E = ((1856650000 : ℚ) / 2412133303) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Fe2p sp_Fe3p (by norm_num [sp_Fe2p, sp_Fe3p])]
  constructor <;> intro h <;> (dsimp [sp_Fe2p, sp_Fe3p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Fe2p_FeOHp_v1 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-39297660465411) : ℚ) / 60303332575000))
def edge_Fe2p_FeOHp_v2 : Pt := (((33230661650000 : ℚ) / 3567545155137), (((-35718446903767) : ℚ) / 60303332575000))
theorem edge_Fe2p_FeOHp_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Fe2p_FeOHp_v1.1 + lam * edge_Fe2p_FeOHp_v2.1
    let E  := (1 - lam) * edge_Fe2p_FeOHp_v1.2 + lam * edge_Fe2p_FeOHp_v2.2
    phi sp_Fe2p pH E = phi sp_FeOHp pH E :=
  edge_equilibrium sp_Fe2p sp_FeOHp edge_Fe2p_FeOHp_v1 edge_Fe2p_FeOHp_v2
    (by norm_num [sp_Fe2p, sp_FeOHp, edge_Fe2p_FeOHp_v1, phi])
    (by norm_num [sp_Fe2p, sp_FeOHp, edge_Fe2p_FeOHp_v2, phi]) lam
theorem boundary_line_Fe2p_FeOHp (pH E : ℚ) :
    phi sp_Fe2p pH E = phi sp_FeOHp pH E ↔ pH = ((33230661650000 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_Fe2p sp_FeOHp (by norm_num [sp_Fe2p, sp_FeOHp]) (by norm_num [sp_Fe2p, sp_FeOHp])]
  constructor <;> intro h <;> (dsimp [sp_Fe2p, sp_FeOHp] at h ⊢; ring_nf at h ⊢; linarith)

def shoelace2 : List Pt → ℚ
  | [] => 0
  | p0 :: rest =>
    let rec go (prev : Pt) : List Pt → ℚ
      | [] => prev.1 * p0.2 - p0.1 * prev.2
      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs
    go p0 rest

theorem domain_area_partition : shoelace2 poly_Fe + shoelace2 poly_Fe3O4 + shoelace2 poly_Fe2O3 + shoelace2 poly_FeOH2 + shoelace2 poly_Fe2p + shoelace2 poly_Fe3p + shoelace2 poly_FeOHp + shoelace2 poly_HFeO2m = 112 := by
  norm_num [shoelace2, shoelace2.go, poly_Fe, poly_Fe3O4, poly_Fe2O3, poly_FeOH2, poly_Fe2p, poly_Fe3p, poly_FeOHp, poly_HFeO2m]

#print axioms region_dom_Fe
#print axioms strict_interior_Fe
#print axioms region_dom_Fe3O4
#print axioms strict_interior_Fe3O4
#print axioms water_stable_Fe3O4
#print axioms region_dom_Fe2O3
#print axioms strict_interior_Fe2O3
#print axioms water_stable_Fe2O3
#print axioms region_dom_FeOH2
#print axioms strict_interior_FeOH2
#print axioms region_dom_Fe2p
#print axioms strict_interior_Fe2p
#print axioms water_stable_Fe2p
#print axioms region_dom_Fe3p
#print axioms strict_interior_Fe3p
#print axioms water_stable_Fe3p
#print axioms region_dom_FeOHp
#print axioms strict_interior_FeOHp
#print axioms region_dom_HFeO2m
#print axioms strict_interior_HFeO2m
#print axioms water_stable_HFeO2m
#print axioms edge_Fe_FeOH2_eq
#print axioms boundary_line_Fe_FeOH2
#print axioms edge_Fe_Fe2p_eq
#print axioms boundary_line_Fe_Fe2p
#print axioms edge_Fe_FeOHp_eq
#print axioms boundary_line_Fe_FeOHp
#print axioms edge_Fe_HFeO2m_eq
#print axioms boundary_line_Fe_HFeO2m
#print axioms edge_Fe3O4_Fe2O3_eq
#print axioms boundary_line_Fe3O4_Fe2O3
#print axioms edge_Fe3O4_FeOH2_eq
#print axioms boundary_line_Fe3O4_FeOH2
#print axioms edge_Fe3O4_Fe2p_eq
#print axioms boundary_line_Fe3O4_Fe2p
#print axioms edge_Fe3O4_FeOHp_eq
#print axioms boundary_line_Fe3O4_FeOHp
#print axioms edge_Fe3O4_HFeO2m_eq
#print axioms boundary_line_Fe3O4_HFeO2m
#print axioms edge_Fe2O3_Fe2p_eq
#print axioms boundary_line_Fe2O3_Fe2p
#print axioms edge_Fe2O3_Fe3p_eq
#print axioms boundary_line_Fe2O3_Fe3p
#print axioms edge_Fe2O3_HFeO2m_eq
#print axioms boundary_line_Fe2O3_HFeO2m
#print axioms edge_FeOH2_FeOHp_eq
#print axioms boundary_line_FeOH2_FeOHp
#print axioms edge_FeOH2_HFeO2m_eq
#print axioms boundary_line_FeOH2_HFeO2m
#print axioms edge_Fe2p_Fe3p_eq
#print axioms boundary_line_Fe2p_Fe3p
#print axioms edge_Fe2p_FeOHp_eq
#print axioms boundary_line_Fe2p_FeOHp
#print axioms domain_area_partition

end Cert_Pourbaix_Fe_H2O

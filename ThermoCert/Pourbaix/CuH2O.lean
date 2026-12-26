import ThermoCert.PourbaixChecker

/-! Phase 4 End-to-End Kernel-Verified Aqueous Pourbaix Certificate: Cu_H2O
Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^(-6) M, domain [0, 14] x [-2, 2] V (SHE).
Data source: jedick/CHNOSZ OBIGT (HDNB78, RHF78.2, SH88, JOH92, SSWS97, MGN03, LS20, AZ23).
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert_Pourbaix_Cu_H2O
open Finset PourbaixChecker

/-- Cu(cr) (ΔG°_f = 0 cal/mol, ref: HDNB78) -/
def sp_Cu : Species := ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
/-- Cu2O(cr) (ΔG°_f = -35384 cal/mol, ref: HDNB78) -/
def sp_Cu2O : Species := ⟨((1114184033 : ℚ) / 2412133303), (((-1479) : ℚ) / 25000), ((-1) : ℚ)⟩
/-- CuO(cr) (ΔG°_f = -30568 cal/mol, ref: HDNB78) -/
def sp_CuO : Species := ⟨((2732121666 : ℚ) / 2412133303), (((-1479) : ℚ) / 12500), ((-2) : ℚ)⟩
/-- Cu+(aq) (ΔG°_f = 11945 cal/mol, ref: AZ23) -/
def sp_Cu1p : Species := ⟨((4915452034589 : ℚ) / 30151666287500), (0 : ℚ), ((-1) : ℚ)⟩
/-- Cu2+(aq) (ΔG°_f = 15675 cal/mol, ref: SH88) -/
def sp_Cu2p : Species := ⟨((9792427034589 : ℚ) / 30151666287500), (0 : ℚ), ((-2) : ℚ)⟩
/-- CuOH+(aq) (ΔG°_f = -30200 cal/mol, ref: SSWS97) -/
def sp_CuOHp : Species := ⟨((23930045359589 : ℚ) / 30151666287500), (((-1479) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- HCuO2-(aq) (ΔG°_f = -60100 cal/mol, ref: SSWS97) -/
def sp_HCuO2m : Species := ⟨((58954976184589 : ℚ) / 30151666287500), (((-4437) : ℚ) / 25000), ((-2) : ℚ)⟩
/-- CuO2^2-(aq) (ΔG°_f = -41200 cal/mol, ref: SSWS97) -/
def sp_CuO2m2 : Species := ⟨((83666726184589 : ℚ) / 30151666287500), (((-1479) : ℚ) / 6250), ((-2) : ℚ)⟩

def allSpecies : List Species := [sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2]

def poly_Cu : List Pt := [((14 : ℚ), (((-11045515673459) : ℚ) / 30151666287500)), (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000)), ((0 : ℚ), ((9792427034589 : ℚ) / 60303332575000)), ((0 : ℚ), ((-2) : ℚ)), ((14 : ℚ), ((-2) : ℚ))]
theorem dom_chk_Cu : checkRegionDom allSpecies sp_Cu poly_Cu = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu, phi]
theorem region_dom_Cu : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cu.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cu (∑ k, lam k * poly_Cu[k.1].1) (∑ k, lam k * poly_Cu[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cu[k.1].1) (∑ k, lam k * poly_Cu[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cu poly_Cu dom_chk_Cu
theorem strict_chk_Cu : checkStrictInterior allSpecies sp_Cu poly_Cu = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu, phi]
theorem strict_interior_Cu : ∀ t ∈ allSpecies, t ≠ sp_Cu → ∀ (lam : Fin poly_Cu.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cu (∑ k, lam k * poly_Cu[k.1].1) (∑ k, lam k * poly_Cu[k.1].2) <
      phi t (∑ k, lam k * poly_Cu[k.1].1) (∑ k, lam k * poly_Cu[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cu poly_Cu strict_chk_Cu
def water_witness_Cu : Pt := (((117953438134247 : ℚ) / 17837725775685), (((-26225904724829) : ℚ) / 150758331437500))
theorem water_window_witness_Cu :
    E_HER water_witness_Cu.1 < water_witness_Cu.2 ∧ water_witness_Cu.2 < E_OER water_witness_Cu.1 := by
  norm_num [water_witness_Cu, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Cu : checkStrictWitness allSpecies sp_Cu water_witness_Cu = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, water_witness_Cu, phi]
theorem water_stable_Cu :
    E_HER water_witness_Cu.1 < water_witness_Cu.2 ∧ water_witness_Cu.2 < E_OER water_witness_Cu.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Cu → phi sp_Cu water_witness_Cu.1 water_witness_Cu.2 < phi t water_witness_Cu.1 water_witness_Cu.2) :=
  ⟨water_window_witness_Cu.1, water_window_witness_Cu.2, strict_witness_of_bool allSpecies sp_Cu water_witness_Cu water_dom_chk_Cu⟩

def poly_Cu2O : List Pt := [(((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000)), (((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000)), (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000)), ((14 : ℚ), (((-11045515673459) : ℚ) / 30151666287500)), ((14 : ℚ), (((-1294755621447) : ℚ) / 7537916571875))]
theorem dom_chk_Cu2O : checkRegionDom allSpecies sp_Cu2O poly_Cu2O = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cu2O, sp_Cu, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu2O, phi]
theorem region_dom_Cu2O : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cu2O.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cu2O (∑ k, lam k * poly_Cu2O[k.1].1) (∑ k, lam k * poly_Cu2O[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cu2O[k.1].1) (∑ k, lam k * poly_Cu2O[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cu2O poly_Cu2O dom_chk_Cu2O
theorem strict_chk_Cu2O : checkStrictInterior allSpecies sp_Cu2O poly_Cu2O = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cu2O, sp_Cu, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu2O, phi]
theorem strict_interior_Cu2O : ∀ t ∈ allSpecies, t ≠ sp_Cu2O → ∀ (lam : Fin poly_Cu2O.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cu2O (∑ k, lam k * poly_Cu2O[k.1].1) (∑ k, lam k * poly_Cu2O[k.1].2) <
      phi t (∑ k, lam k * poly_Cu2O[k.1].1) (∑ k, lam k * poly_Cu2O[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cu2O poly_Cu2O strict_chk_Cu2O
def water_witness_Cu2O : Pt := (((63942579094749 : ℚ) / 5945908591895), (((-3126813356781) : ℚ) / 60303332575000))
theorem water_window_witness_Cu2O :
    E_HER water_witness_Cu2O.1 < water_witness_Cu2O.2 ∧ water_witness_Cu2O.2 < E_OER water_witness_Cu2O.1 := by
  norm_num [water_witness_Cu2O, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Cu2O : checkStrictWitness allSpecies sp_Cu2O water_witness_Cu2O = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Cu2O, sp_Cu, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, water_witness_Cu2O, phi]
theorem water_stable_Cu2O :
    E_HER water_witness_Cu2O.1 < water_witness_Cu2O.2 ∧ water_witness_Cu2O.2 < E_OER water_witness_Cu2O.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Cu2O → phi sp_Cu2O water_witness_Cu2O.1 water_witness_Cu2O.2 < phi t water_witness_Cu2O.1 water_witness_Cu2O.2) :=
  ⟨water_window_witness_Cu2O.1, water_window_witness_Cu2O.2, strict_witness_of_bool allSpecies sp_Cu2O water_witness_Cu2O water_dom_chk_Cu2O⟩

def poly_CuO : List Pt := [(((49515205359589 : ℚ) / 3567545155137), (2 : ℚ)), (((8119697930137 : ℚ) / 1189181718379), (2 : ℚ)), (((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000)), (((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000))]
theorem dom_chk_CuO : checkRegionDom allSpecies sp_CuO poly_CuO = true := by
  norm_num [checkRegionDom, allSpecies, sp_CuO, sp_Cu, sp_Cu2O, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_CuO, phi]
theorem region_dom_CuO : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_CuO.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_CuO (∑ k, lam k * poly_CuO[k.1].1) (∑ k, lam k * poly_CuO[k.1].2) ≤
      phi t (∑ k, lam k * poly_CuO[k.1].1) (∑ k, lam k * poly_CuO[k.1].2) :=
  region_dominance_of_bool allSpecies sp_CuO poly_CuO dom_chk_CuO
theorem strict_chk_CuO : checkStrictInterior allSpecies sp_CuO poly_CuO = true := by
  norm_num [checkStrictInterior, allSpecies, sp_CuO, sp_Cu, sp_Cu2O, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_CuO, phi]
theorem strict_interior_CuO : ∀ t ∈ allSpecies, t ≠ sp_CuO → ∀ (lam : Fin poly_CuO.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_CuO (∑ k, lam k * poly_CuO[k.1].1) (∑ k, lam k * poly_CuO[k.1].2) <
      phi t (∑ k, lam k * poly_CuO[k.1].1) (∑ k, lam k * poly_CuO[k.1].2) :=
  strict_interior_of_bool allSpecies sp_CuO poly_CuO strict_chk_CuO
def water_witness_CuO : Pt := (((1605963025000 : ℚ) / 155110658919), ((813866450 : ℚ) / 2412133303))
theorem water_window_witness_CuO :
    E_HER water_witness_CuO.1 < water_witness_CuO.2 ∧ water_witness_CuO.2 < E_OER water_witness_CuO.1 := by
  norm_num [water_witness_CuO, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_CuO : checkStrictWitness allSpecies sp_CuO water_witness_CuO = true := by
  norm_num [checkStrictWitness, allSpecies, sp_CuO, sp_Cu, sp_Cu2O, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, water_witness_CuO, phi]
theorem water_stable_CuO :
    E_HER water_witness_CuO.1 < water_witness_CuO.2 ∧ water_witness_CuO.2 < E_OER water_witness_CuO.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_CuO → phi sp_CuO water_witness_CuO.1 water_witness_CuO.2 < phi t water_witness_CuO.1 water_witness_CuO.2) :=
  ⟨water_window_witness_CuO.1, water_window_witness_CuO.2, strict_witness_of_bool allSpecies sp_CuO water_witness_CuO water_dom_chk_CuO⟩

def poly_Cu2p : List Pt := [(((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000)), (((8119697930137 : ℚ) / 1189181718379), (2 : ℚ)), ((0 : ℚ), (2 : ℚ)), ((0 : ℚ), ((9792427034589 : ℚ) / 60303332575000)), (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000))]
theorem dom_chk_Cu2p : checkRegionDom allSpecies sp_Cu2p poly_Cu2p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Cu2p, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu2p, phi]
theorem region_dom_Cu2p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Cu2p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Cu2p (∑ k, lam k * poly_Cu2p[k.1].1) (∑ k, lam k * poly_Cu2p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Cu2p[k.1].1) (∑ k, lam k * poly_Cu2p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Cu2p poly_Cu2p dom_chk_Cu2p
theorem strict_chk_Cu2p : checkStrictInterior allSpecies sp_Cu2p poly_Cu2p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Cu2p, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, poly_Cu2p, phi]
theorem strict_interior_Cu2p : ∀ t ∈ allSpecies, t ≠ sp_Cu2p → ∀ (lam : Fin poly_Cu2p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Cu2p (∑ k, lam k * poly_Cu2p[k.1].1) (∑ k, lam k * poly_Cu2p[k.1].2) <
      phi t (∑ k, lam k * poly_Cu2p[k.1].1) (∑ k, lam k * poly_Cu2p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Cu2p poly_Cu2p strict_chk_Cu2p
def water_witness_Cu2p : Pt := (((3928256551249 : ℚ) / 1049277986805), ((39888367240839 : ℚ) / 75379165718750))
theorem water_window_witness_Cu2p :
    E_HER water_witness_Cu2p.1 < water_witness_Cu2p.2 ∧ water_witness_Cu2p.2 < E_OER water_witness_Cu2p.1 := by
  norm_num [water_witness_Cu2p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Cu2p : checkStrictWitness allSpecies sp_Cu2p water_witness_Cu2p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Cu2p, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_CuOHp, sp_HCuO2m, sp_CuO2m2, water_witness_Cu2p, phi]
theorem water_stable_Cu2p :
    E_HER water_witness_Cu2p.1 < water_witness_Cu2p.2 ∧ water_witness_Cu2p.2 < E_OER water_witness_Cu2p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Cu2p → phi sp_Cu2p water_witness_Cu2p.1 water_witness_Cu2p.2 < phi t water_witness_Cu2p.1 water_witness_Cu2p.2) :=
  ⟨water_window_witness_Cu2p.1, water_window_witness_Cu2p.2, strict_witness_of_bool allSpecies sp_Cu2p water_witness_Cu2p water_dom_chk_Cu2p⟩

def poly_CuO2m2 : List Pt := [((14 : ℚ), (2 : ℚ)), (((49515205359589 : ℚ) / 3567545155137), (2 : ℚ)), (((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000)), ((14 : ℚ), (((-1294755621447) : ℚ) / 7537916571875))]
theorem dom_chk_CuO2m2 : checkRegionDom allSpecies sp_CuO2m2 poly_CuO2m2 = true := by
  norm_num [checkRegionDom, allSpecies, sp_CuO2m2, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, poly_CuO2m2, phi]
theorem region_dom_CuO2m2 : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_CuO2m2.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_CuO2m2 (∑ k, lam k * poly_CuO2m2[k.1].1) (∑ k, lam k * poly_CuO2m2[k.1].2) ≤
      phi t (∑ k, lam k * poly_CuO2m2[k.1].1) (∑ k, lam k * poly_CuO2m2[k.1].2) :=
  region_dominance_of_bool allSpecies sp_CuO2m2 poly_CuO2m2 dom_chk_CuO2m2
theorem strict_chk_CuO2m2 : checkStrictInterior allSpecies sp_CuO2m2 poly_CuO2m2 = true := by
  norm_num [checkStrictInterior, allSpecies, sp_CuO2m2, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, poly_CuO2m2, phi]
theorem strict_interior_CuO2m2 : ∀ t ∈ allSpecies, t ≠ sp_CuO2m2 → ∀ (lam : Fin poly_CuO2m2.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_CuO2m2 (∑ k, lam k * poly_CuO2m2[k.1].1) (∑ k, lam k * poly_CuO2m2[k.1].2) <
      phi t (∑ k, lam k * poly_CuO2m2[k.1].1) (∑ k, lam k * poly_CuO2m2[k.1].2) :=
  strict_interior_of_bool allSpecies sp_CuO2m2 poly_CuO2m2 strict_chk_CuO2m2
def water_witness_CuO2m2 : Pt := (((99460837531507 : ℚ) / 7135090310274), ((3669089326541 : ℚ) / 30151666287500))
theorem water_window_witness_CuO2m2 :
    E_HER water_witness_CuO2m2.1 < water_witness_CuO2m2.2 ∧ water_witness_CuO2m2.2 < E_OER water_witness_CuO2m2.1 := by
  norm_num [water_witness_CuO2m2, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_CuO2m2 : checkStrictWitness allSpecies sp_CuO2m2 water_witness_CuO2m2 = true := by
  norm_num [checkStrictWitness, allSpecies, sp_CuO2m2, sp_Cu, sp_Cu2O, sp_CuO, sp_Cu1p, sp_Cu2p, sp_CuOHp, sp_HCuO2m, water_witness_CuO2m2, phi]
theorem water_stable_CuO2m2 :
    E_HER water_witness_CuO2m2.1 < water_witness_CuO2m2.2 ∧ water_witness_CuO2m2.2 < E_OER water_witness_CuO2m2.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_CuO2m2 → phi sp_CuO2m2 water_witness_CuO2m2.1 water_witness_CuO2m2.2 < phi t water_witness_CuO2m2.1 water_witness_CuO2m2.2) :=
  ⟨water_window_witness_CuO2m2.1, water_window_witness_CuO2m2.2, strict_witness_of_bool allSpecies sp_CuO2m2 water_witness_CuO2m2 water_dom_chk_CuO2m2⟩

def edge_Cu_Cu2O_v1 : Pt := (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000))
def edge_Cu_Cu2O_v2 : Pt := ((14 : ℚ), (((-11045515673459) : ℚ) / 30151666287500))
theorem edge_Cu_Cu2O_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cu_Cu2O_v1.1 + lam * edge_Cu_Cu2O_v2.1
    let E  := (1 - lam) * edge_Cu_Cu2O_v1.2 + lam * edge_Cu_Cu2O_v2.2
    phi sp_Cu pH E = phi sp_Cu2O pH E :=
  edge_equilibrium sp_Cu sp_Cu2O edge_Cu_Cu2O_v1 edge_Cu_Cu2O_v2
    (by norm_num [sp_Cu, sp_Cu2O, edge_Cu_Cu2O_v1, phi])
    (by norm_num [sp_Cu, sp_Cu2O, edge_Cu_Cu2O_v2, phi]) lam
theorem boundary_line_Cu_Cu2O (pH E : ℚ) :
    phi sp_Cu pH E = phi sp_Cu2O pH E ↔ E = ((1114184033 : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cu sp_Cu2O (by norm_num [sp_Cu, sp_Cu2O])]
  constructor <;> intro h <;> (dsimp [sp_Cu, sp_Cu2O] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cu_Cu2p_v1 : Pt := ((0 : ℚ), ((9792427034589 : ℚ) / 60303332575000))
def edge_Cu_Cu2p_v2 : Pt := (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000))
theorem edge_Cu_Cu2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cu_Cu2p_v1.1 + lam * edge_Cu_Cu2p_v2.1
    let E  := (1 - lam) * edge_Cu_Cu2p_v1.2 + lam * edge_Cu_Cu2p_v2.2
    phi sp_Cu pH E = phi sp_Cu2p pH E :=
  edge_equilibrium sp_Cu sp_Cu2p edge_Cu_Cu2p_v1 edge_Cu_Cu2p_v2
    (by norm_num [sp_Cu, sp_Cu2p, edge_Cu_Cu2p_v1, phi])
    (by norm_num [sp_Cu, sp_Cu2p, edge_Cu_Cu2p_v2, phi]) lam
theorem boundary_line_Cu_Cu2p (pH E : ℚ) :
    phi sp_Cu pH E = phi sp_Cu2p pH E ↔ E = ((9792427034589 : ℚ) / 60303332575000) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Cu sp_Cu2p (by norm_num [sp_Cu, sp_Cu2p])]
  constructor <;> intro h <;> (dsimp [sp_Cu, sp_Cu2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cu2O_CuO_v1 : Pt := (((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000))
def edge_Cu2O_CuO_v2 : Pt := (((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000))
theorem edge_Cu2O_CuO_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cu2O_CuO_v1.1 + lam * edge_Cu2O_CuO_v2.1
    let E  := (1 - lam) * edge_Cu2O_CuO_v1.2 + lam * edge_Cu2O_CuO_v2.2
    phi sp_Cu2O pH E = phi sp_CuO pH E :=
  edge_equilibrium sp_Cu2O sp_CuO edge_Cu2O_CuO_v1 edge_Cu2O_CuO_v2
    (by norm_num [sp_Cu2O, sp_CuO, edge_Cu2O_CuO_v1, phi])
    (by norm_num [sp_Cu2O, sp_CuO, edge_Cu2O_CuO_v2, phi]) lam
theorem boundary_line_Cu2O_CuO (pH E : ℚ) :
    phi sp_Cu2O pH E = phi sp_CuO pH E ↔ E = ((1617937633 : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cu2O sp_CuO (by norm_num [sp_Cu2O, sp_CuO])]
  constructor <;> intro h <;> (dsimp [sp_Cu2O, sp_CuO] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cu2O_Cu2p_v1 : Pt := (((18062173790411 : ℚ) / 3567545155137), ((9792427034589 : ℚ) / 60303332575000))
def edge_Cu2O_Cu2p_v2 : Pt := (((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000))
theorem edge_Cu2O_Cu2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cu2O_Cu2p_v1.1 + lam * edge_Cu2O_Cu2p_v2.1
    let E  := (1 - lam) * edge_Cu2O_Cu2p_v1.2 + lam * edge_Cu2O_Cu2p_v2.2
    phi sp_Cu2O pH E = phi sp_Cu2p pH E :=
  edge_equilibrium sp_Cu2O sp_Cu2p edge_Cu2O_Cu2p_v1 edge_Cu2O_Cu2p_v2
    (by norm_num [sp_Cu2O, sp_Cu2p, edge_Cu2O_Cu2p_v1, phi])
    (by norm_num [sp_Cu2O, sp_Cu2p, edge_Cu2O_Cu2p_v2, phi]) lam
theorem boundary_line_Cu2O_Cu2p (pH E : ℚ) :
    phi sp_Cu2O pH E = phi sp_Cu2p pH E ↔ E = (((-4134873377911) : ℚ) / 30151666287500) + ((1479 : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cu2O sp_Cu2p (by norm_num [sp_Cu2O, sp_Cu2p])]
  constructor <;> intro h <;> (dsimp [sp_Cu2O, sp_Cu2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Cu2O_CuO2m2_v1 : Pt := (((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000))
def edge_Cu2O_CuO2m2_v2 : Pt := ((14 : ℚ), (((-1294755621447) : ℚ) / 7537916571875))
theorem edge_Cu2O_CuO2m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Cu2O_CuO2m2_v1.1 + lam * edge_Cu2O_CuO2m2_v2.1
    let E  := (1 - lam) * edge_Cu2O_CuO2m2_v1.2 + lam * edge_Cu2O_CuO2m2_v2.2
    phi sp_Cu2O pH E = phi sp_CuO2m2 pH E :=
  edge_equilibrium sp_Cu2O sp_CuO2m2 edge_Cu2O_CuO2m2_v1 edge_Cu2O_CuO2m2_v2
    (by norm_num [sp_Cu2O, sp_CuO2m2, edge_Cu2O_CuO2m2_v1, phi])
    (by norm_num [sp_Cu2O, sp_CuO2m2, edge_Cu2O_CuO2m2_v2, phi]) lam
theorem boundary_line_Cu2O_CuO2m2 (pH E : ℚ) :
    phi sp_Cu2O pH E = phi sp_CuO2m2 pH E ↔ E = ((69739425772089 : ℚ) / 30151666287500) + (((-4437) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Cu2O sp_CuO2m2 (by norm_num [sp_Cu2O, sp_CuO2m2])]
  constructor <;> intro h <;> (dsimp [sp_Cu2O, sp_CuO2m2] at h ⊢; ring_nf at h ⊢; linarith)

def edge_CuO_Cu2p_v1 : Pt := (((8119697930137 : ℚ) / 1189181718379), ((16089347034589 : ℚ) / 60303332575000))
def edge_CuO_Cu2p_v2 : Pt := (((8119697930137 : ℚ) / 1189181718379), (2 : ℚ))
theorem edge_CuO_Cu2p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_CuO_Cu2p_v1.1 + lam * edge_CuO_Cu2p_v2.1
    let E  := (1 - lam) * edge_CuO_Cu2p_v1.2 + lam * edge_CuO_Cu2p_v2.2
    phi sp_CuO pH E = phi sp_Cu2p pH E :=
  edge_equilibrium sp_CuO sp_Cu2p edge_CuO_Cu2p_v1 edge_CuO_Cu2p_v2
    (by norm_num [sp_CuO, sp_Cu2p, edge_CuO_Cu2p_v1, phi])
    (by norm_num [sp_CuO, sp_Cu2p, edge_CuO_Cu2p_v2, phi]) lam
theorem boundary_line_CuO_Cu2p (pH E : ℚ) :
    phi sp_CuO pH E = phi sp_Cu2p pH E ↔ pH = ((8119697930137 : ℚ) / 1189181718379) := by
  rw [vertical_pH_iff sp_CuO sp_Cu2p (by norm_num [sp_CuO, sp_Cu2p]) (by norm_num [sp_CuO, sp_Cu2p])]
  constructor <;> intro h <;> (dsimp [sp_CuO, sp_Cu2p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_CuO_CuO2m2_v1 : Pt := (((49515205359589 : ℚ) / 3567545155137), (((-9066764534589) : ℚ) / 60303332575000))
def edge_CuO_CuO2m2_v2 : Pt := (((49515205359589 : ℚ) / 3567545155137), (2 : ℚ))
theorem edge_CuO_CuO2m2_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_CuO_CuO2m2_v1.1 + lam * edge_CuO_CuO2m2_v2.1
    let E  := (1 - lam) * edge_CuO_CuO2m2_v1.2 + lam * edge_CuO_CuO2m2_v2.2
    phi sp_CuO pH E = phi sp_CuO2m2 pH E :=
  edge_equilibrium sp_CuO sp_CuO2m2 edge_CuO_CuO2m2_v1 edge_CuO_CuO2m2_v2
    (by norm_num [sp_CuO, sp_CuO2m2, edge_CuO_CuO2m2_v1, phi])
    (by norm_num [sp_CuO, sp_CuO2m2, edge_CuO_CuO2m2_v2, phi]) lam
theorem boundary_line_CuO_CuO2m2 (pH E : ℚ) :
    phi sp_CuO pH E = phi sp_CuO2m2 pH E ↔ pH = ((49515205359589 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_CuO sp_CuO2m2 (by norm_num [sp_CuO, sp_CuO2m2]) (by norm_num [sp_CuO, sp_CuO2m2])]
  constructor <;> intro h <;> (dsimp [sp_CuO, sp_CuO2m2] at h ⊢; ring_nf at h ⊢; linarith)

def shoelace2 : List Pt → ℚ
  | [] => 0
  | p0 :: rest =>
    let rec go (prev : Pt) : List Pt → ℚ
      | [] => prev.1 * p0.2 - p0.1 * prev.2
      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs
    go p0 rest

theorem domain_area_partition : shoelace2 poly_Cu + shoelace2 poly_Cu2O + shoelace2 poly_CuO + shoelace2 poly_Cu2p + shoelace2 poly_CuO2m2 = 112 := by
  norm_num [shoelace2, shoelace2.go, poly_Cu, poly_Cu2O, poly_CuO, poly_Cu2p, poly_CuO2m2]

#print axioms region_dom_Cu
#print axioms strict_interior_Cu
#print axioms water_stable_Cu
#print axioms region_dom_Cu2O
#print axioms strict_interior_Cu2O
#print axioms water_stable_Cu2O
#print axioms region_dom_CuO
#print axioms strict_interior_CuO
#print axioms water_stable_CuO
#print axioms region_dom_Cu2p
#print axioms strict_interior_Cu2p
#print axioms water_stable_Cu2p
#print axioms region_dom_CuO2m2
#print axioms strict_interior_CuO2m2
#print axioms water_stable_CuO2m2
#print axioms edge_Cu_Cu2O_eq
#print axioms boundary_line_Cu_Cu2O
#print axioms edge_Cu_Cu2p_eq
#print axioms boundary_line_Cu_Cu2p
#print axioms edge_Cu2O_CuO_eq
#print axioms boundary_line_Cu2O_CuO
#print axioms edge_Cu2O_Cu2p_eq
#print axioms boundary_line_Cu2O_Cu2p
#print axioms edge_Cu2O_CuO2m2_eq
#print axioms boundary_line_Cu2O_CuO2m2
#print axioms edge_CuO_Cu2p_eq
#print axioms boundary_line_CuO_Cu2p
#print axioms edge_CuO_CuO2m2_eq
#print axioms boundary_line_CuO_CuO2m2
#print axioms domain_area_partition

end Cert_Pourbaix_Cu_H2O

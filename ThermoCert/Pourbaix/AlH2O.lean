import ThermoCert.PourbaixChecker

/-! Phase 6 End-to-End Kernel-Verified Aqueous Pourbaix Certificate: Al_H2O
Conditions: T = 298.15 K, P = 1 bar, a_aq = 10^(-6) M, domain [0, 14] x [-2, 2] V (SHE).
Data source: jedick/CHNOSZ OBIGT (RH95, RHF78.3, HRA91, HDNB78, JOH92, TS01).
0 sorry, 0 native_decide, standard axioms only. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Cert_Pourbaix_Al_H2O
open Finset PourbaixChecker

/-- Al(cr) (ΔG°_f = 0 J/mol, ref: RH95) -/
def sp_Al : Species := ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
/-- Al(OH)3(cr) (ΔG°_f = -1154889 J/mol, ref: RHF78.3) -/
def sp_AlOH3cr : Species := ⟨(((-11083621602) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- AlOOH_bhm(cr) (ΔG°_f = -918400 J/mol, ref: HRA91) -/
def sp_AlOOHbhm : Species := ⟨(((-11100931068) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Al2O3(cr) (ΔG°_f = -374824 cal/mol, ref: HDNB78) -/
def sp_Al2O3 : Species := ⟨(((-10708993501) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- AlOOH_dsp(cr) (ΔG°_f = -218402 cal/mol, ref: HDNB78) -/
def sp_AlOOHdsp : Species := ⟨(((-10985780268) : ℚ) / 2412133303), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Al3+(aq) (ΔG°_f = -116510 cal/mol, ref: TS01) -/
def sp_Al3p : Species := ⟨(((-163039460465411) : ℚ) / 30151666287500), (0 : ℚ), ((-3) : ℚ)⟩
/-- AlOH^2+(aq) (ΔG°_f = -166425 cal/mol, ref: TS01) -/
def sp_AlOH2p : Species := ⟨(((-154184142140411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Al(OH)2+(aq) (ΔG°_f = -214987 cal/mol, ref: TS01) -/
def sp_AlOH2p1 : Species := ⟨(((-143559776315411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 12500), ((-3) : ℚ)⟩
/-- Al(OH)3(aq) (ΔG°_f = -263321 cal/mol, ref: TS01) -/
def sp_AlOH3aq : Species := ⟨(((-5766839151757) : ℚ) / 1310942012500), (((-4437) : ℚ) / 25000), ((-3) : ℚ)⟩
/-- Al(OH)4-(aq) (ΔG°_f = -312087 cal/mol, ref: TS01) -/
def sp_AlOH4m : Species := ⟨(((-122279664665411) : ℚ) / 30151666287500), (((-1479) : ℚ) / 6250), ((-3) : ℚ)⟩

def allSpecies : List Species := [sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m]

def poly_Al : List Pt := [(((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500)), ((0 : ℚ), (((-163039460465411) : ℚ) / 90454998862500)), ((0 : ℚ), ((-2) : ℚ)), (((28098906250000 : ℚ) / 3567545155137), ((-2) : ℚ))]
theorem dom_chk_Al : checkRegionDom allSpecies sp_Al poly_Al = true := by
  norm_num [checkRegionDom, allSpecies, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_Al, phi]
theorem region_dom_Al : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Al.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Al (∑ k, lam k * poly_Al[k.1].1) (∑ k, lam k * poly_Al[k.1].2) ≤
      phi t (∑ k, lam k * poly_Al[k.1].1) (∑ k, lam k * poly_Al[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Al poly_Al dom_chk_Al
theorem strict_chk_Al : checkStrictInterior allSpecies sp_Al poly_Al = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_Al, phi]
theorem strict_interior_Al : ∀ t ∈ allSpecies, t ≠ sp_Al → ∀ (lam : Fin poly_Al.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Al (∑ k, lam k * poly_Al[k.1].1) (∑ k, lam k * poly_Al[k.1].2) <
      phi t (∑ k, lam k * poly_Al[k.1].1) (∑ k, lam k * poly_Al[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Al poly_Al strict_chk_Al

def poly_AlOOHbhm : List Pt := [(((32963947369178 : ℚ) / 3567545155137), (2 : ℚ)), (((48555644230822 : ℚ) / 10702635465411), (2 : ℚ)), (((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500)), (((28098906250000 : ℚ) / 3567545155137), ((-2) : ℚ)), (((32963947369178 : ℚ) / 3567545155137), ((-2) : ℚ))]
theorem dom_chk_AlOOHbhm : checkRegionDom allSpecies sp_AlOOHbhm poly_AlOOHbhm = true := by
  norm_num [checkRegionDom, allSpecies, sp_AlOOHbhm, sp_Al, sp_AlOH3cr, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_AlOOHbhm, phi]
theorem region_dom_AlOOHbhm : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_AlOOHbhm.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_AlOOHbhm (∑ k, lam k * poly_AlOOHbhm[k.1].1) (∑ k, lam k * poly_AlOOHbhm[k.1].2) ≤
      phi t (∑ k, lam k * poly_AlOOHbhm[k.1].1) (∑ k, lam k * poly_AlOOHbhm[k.1].2) :=
  region_dominance_of_bool allSpecies sp_AlOOHbhm poly_AlOOHbhm dom_chk_AlOOHbhm
theorem strict_chk_AlOOHbhm : checkStrictInterior allSpecies sp_AlOOHbhm poly_AlOOHbhm = true := by
  norm_num [checkStrictInterior, allSpecies, sp_AlOOHbhm, sp_Al, sp_AlOH3cr, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_AlOOHbhm, phi]
theorem strict_interior_AlOOHbhm : ∀ t ∈ allSpecies, t ≠ sp_AlOOHbhm → ∀ (lam : Fin poly_AlOOHbhm.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_AlOOHbhm (∑ k, lam k * poly_AlOOHbhm[k.1].1) (∑ k, lam k * poly_AlOOHbhm[k.1].2) <
      phi t (∑ k, lam k * poly_AlOOHbhm[k.1].1) (∑ k, lam k * poly_AlOOHbhm[k.1].2) :=
  strict_interior_of_bool allSpecies sp_AlOOHbhm poly_AlOOHbhm strict_chk_AlOOHbhm
def water_witness_AlOOHbhm : Pt := (((73723743169178 : ℚ) / 10702635465411), ((18727514034161 : ℚ) / 90454998862500))
theorem water_window_witness_AlOOHbhm :
    E_HER water_witness_AlOOHbhm.1 < water_witness_AlOOHbhm.2 ∧ water_witness_AlOOHbhm.2 < E_OER water_witness_AlOOHbhm.1 := by
  norm_num [water_witness_AlOOHbhm, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_AlOOHbhm : checkStrictWitness allSpecies sp_AlOOHbhm water_witness_AlOOHbhm = true := by
  norm_num [checkStrictWitness, allSpecies, sp_AlOOHbhm, sp_Al, sp_AlOH3cr, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, water_witness_AlOOHbhm, phi]
theorem water_stable_AlOOHbhm :
    E_HER water_witness_AlOOHbhm.1 < water_witness_AlOOHbhm.2 ∧ water_witness_AlOOHbhm.2 < E_OER water_witness_AlOOHbhm.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_AlOOHbhm → phi sp_AlOOHbhm water_witness_AlOOHbhm.1 water_witness_AlOOHbhm.2 < phi t water_witness_AlOOHbhm.1 water_witness_AlOOHbhm.2) :=
  ⟨water_window_witness_AlOOHbhm.1, water_window_witness_AlOOHbhm.2, strict_witness_of_bool allSpecies sp_AlOOHbhm water_witness_AlOOHbhm water_dom_chk_AlOOHbhm⟩

def poly_Al3p : List Pt := [((0 : ℚ), (((-163039460465411) : ℚ) / 90454998862500)), (((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500)), (((48555644230822 : ℚ) / 10702635465411), (2 : ℚ)), ((0 : ℚ), (2 : ℚ))]
theorem dom_chk_Al3p : checkRegionDom allSpecies sp_Al3p poly_Al3p = true := by
  norm_num [checkRegionDom, allSpecies, sp_Al3p, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_Al3p, phi]
theorem region_dom_Al3p : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_Al3p.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_Al3p (∑ k, lam k * poly_Al3p[k.1].1) (∑ k, lam k * poly_Al3p[k.1].2) ≤
      phi t (∑ k, lam k * poly_Al3p[k.1].1) (∑ k, lam k * poly_Al3p[k.1].2) :=
  region_dominance_of_bool allSpecies sp_Al3p poly_Al3p dom_chk_Al3p
theorem strict_chk_Al3p : checkStrictInterior allSpecies sp_Al3p poly_Al3p = true := by
  norm_num [checkStrictInterior, allSpecies, sp_Al3p, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, poly_Al3p, phi]
theorem strict_interior_Al3p : ∀ t ∈ allSpecies, t ≠ sp_Al3p → ∀ (lam : Fin poly_Al3p.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_Al3p (∑ k, lam k * poly_Al3p[k.1].1) (∑ k, lam k * poly_Al3p[k.1].2) <
      phi t (∑ k, lam k * poly_Al3p[k.1].1) (∑ k, lam k * poly_Al3p[k.1].2) :=
  strict_interior_of_bool allSpecies sp_Al3p poly_Al3p strict_chk_Al3p
def water_witness_Al3p : Pt := (((24277822115411 : ℚ) / 10702635465411), ((3778302135743 : ℚ) / 7865652075000))
theorem water_window_witness_Al3p :
    E_HER water_witness_Al3p.1 < water_witness_Al3p.2 ∧ water_witness_Al3p.2 < E_OER water_witness_Al3p.1 := by
  norm_num [water_witness_Al3p, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_Al3p : checkStrictWitness allSpecies sp_Al3p water_witness_Al3p = true := by
  norm_num [checkStrictWitness, allSpecies, sp_Al3p, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, sp_AlOH4m, water_witness_Al3p, phi]
theorem water_stable_Al3p :
    E_HER water_witness_Al3p.1 < water_witness_Al3p.2 ∧ water_witness_Al3p.2 < E_OER water_witness_Al3p.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_Al3p → phi sp_Al3p water_witness_Al3p.1 water_witness_Al3p.2 < phi t water_witness_Al3p.1 water_witness_Al3p.2) :=
  ⟨water_window_witness_Al3p.1, water_window_witness_Al3p.2, strict_witness_of_bool allSpecies sp_Al3p water_witness_Al3p water_dom_chk_Al3p⟩

def poly_AlOH4m : List Pt := [((14 : ℚ), (2 : ℚ)), (((32963947369178 : ℚ) / 3567545155137), (2 : ℚ)), (((32963947369178 : ℚ) / 3567545155137), ((-2) : ℚ)), ((14 : ℚ), ((-2) : ℚ))]
theorem dom_chk_AlOH4m : checkRegionDom allSpecies sp_AlOH4m poly_AlOH4m = true := by
  norm_num [checkRegionDom, allSpecies, sp_AlOH4m, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, poly_AlOH4m, phi]
theorem region_dom_AlOH4m : ∀ t ∈ allSpecies, ∀ (lam : Fin poly_AlOH4m.length → ℚ),
    (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
    phi sp_AlOH4m (∑ k, lam k * poly_AlOH4m[k.1].1) (∑ k, lam k * poly_AlOH4m[k.1].2) ≤
      phi t (∑ k, lam k * poly_AlOH4m[k.1].1) (∑ k, lam k * poly_AlOH4m[k.1].2) :=
  region_dominance_of_bool allSpecies sp_AlOH4m poly_AlOH4m dom_chk_AlOH4m
theorem strict_chk_AlOH4m : checkStrictInterior allSpecies sp_AlOH4m poly_AlOH4m = true := by
  norm_num [checkStrictInterior, allSpecies, sp_AlOH4m, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, poly_AlOH4m, phi]
theorem strict_interior_AlOH4m : ∀ t ∈ allSpecies, t ≠ sp_AlOH4m → ∀ (lam : Fin poly_AlOH4m.length → ℚ),
    (∀ k, 0 < lam k) → ∑ k, lam k = 1 →
    phi sp_AlOH4m (∑ k, lam k * poly_AlOH4m[k.1].1) (∑ k, lam k * poly_AlOH4m[k.1].2) <
      phi t (∑ k, lam k * poly_AlOH4m[k.1].1) (∑ k, lam k * poly_AlOH4m[k.1].2) :=
  strict_interior_of_bool allSpecies sp_AlOH4m poly_AlOH4m strict_chk_AlOH4m
def water_witness_AlOH4m : Pt := (((41454789770548 : ℚ) / 3567545155137), (((-549399919756) : ℚ) / 7537916571875))
theorem water_window_witness_AlOH4m :
    E_HER water_witness_AlOH4m.1 < water_witness_AlOH4m.2 ∧ water_witness_AlOH4m.2 < E_OER water_witness_AlOH4m.1 := by
  norm_num [water_witness_AlOH4m, E_HER, E_OER, E_OER_0, kN]
theorem water_dom_chk_AlOH4m : checkStrictWitness allSpecies sp_AlOH4m water_witness_AlOH4m = true := by
  norm_num [checkStrictWitness, allSpecies, sp_AlOH4m, sp_Al, sp_AlOH3cr, sp_AlOOHbhm, sp_Al2O3, sp_AlOOHdsp, sp_Al3p, sp_AlOH2p, sp_AlOH2p1, sp_AlOH3aq, water_witness_AlOH4m, phi]
theorem water_stable_AlOH4m :
    E_HER water_witness_AlOH4m.1 < water_witness_AlOH4m.2 ∧ water_witness_AlOH4m.2 < E_OER water_witness_AlOH4m.1 ∧
    (∀ t ∈ allSpecies, t ≠ sp_AlOH4m → phi sp_AlOH4m water_witness_AlOH4m.1 water_witness_AlOH4m.2 < phi t water_witness_AlOH4m.1 water_witness_AlOH4m.2) :=
  ⟨water_window_witness_AlOH4m.1, water_window_witness_AlOH4m.2, strict_witness_of_bool allSpecies sp_AlOH4m water_witness_AlOH4m water_dom_chk_AlOH4m⟩

def edge_Al_AlOOHbhm_v1 : Pt := (((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500))
def edge_Al_AlOOHbhm_v2 : Pt := (((28098906250000 : ℚ) / 3567545155137), ((-2) : ℚ))
theorem edge_Al_AlOOHbhm_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Al_AlOOHbhm_v1.1 + lam * edge_Al_AlOOHbhm_v2.1
    let E  := (1 - lam) * edge_Al_AlOOHbhm_v1.2 + lam * edge_Al_AlOOHbhm_v2.2
    phi sp_Al pH E = phi sp_AlOOHbhm pH E :=
  edge_equilibrium sp_Al sp_AlOOHbhm edge_Al_AlOOHbhm_v1 edge_Al_AlOOHbhm_v2
    (by norm_num [sp_Al, sp_AlOOHbhm, edge_Al_AlOOHbhm_v1, phi])
    (by norm_num [sp_Al, sp_AlOOHbhm, edge_Al_AlOOHbhm_v2, phi]) lam
theorem boundary_line_Al_AlOOHbhm (pH E : ℚ) :
    phi sp_Al pH E = phi sp_AlOOHbhm pH E ↔ E = (((-3700310356) : ℚ) / 2412133303) + (((-1479) : ℚ) / 25000) * pH := by
  rw [nernst_line_iff sp_Al sp_AlOOHbhm (by norm_num [sp_Al, sp_AlOOHbhm])]
  constructor <;> intro h <;> (dsimp [sp_Al, sp_AlOOHbhm] at h ⊢; ring_nf at h ⊢; linarith)

def edge_Al_Al3p_v1 : Pt := ((0 : ℚ), (((-163039460465411) : ℚ) / 90454998862500))
def edge_Al_Al3p_v2 : Pt := (((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500))
theorem edge_Al_Al3p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_Al_Al3p_v1.1 + lam * edge_Al_Al3p_v2.1
    let E  := (1 - lam) * edge_Al_Al3p_v1.2 + lam * edge_Al_Al3p_v2.2
    phi sp_Al pH E = phi sp_Al3p pH E :=
  edge_equilibrium sp_Al sp_Al3p edge_Al_Al3p_v1 edge_Al_Al3p_v2
    (by norm_num [sp_Al, sp_Al3p, edge_Al_Al3p_v1, phi])
    (by norm_num [sp_Al, sp_Al3p, edge_Al_Al3p_v2, phi]) lam
theorem boundary_line_Al_Al3p (pH E : ℚ) :
    phi sp_Al pH E = phi sp_Al3p pH E ↔ E = (((-163039460465411) : ℚ) / 90454998862500) + (0 : ℚ) * pH := by
  rw [nernst_line_iff sp_Al sp_Al3p (by norm_num [sp_Al, sp_Al3p])]
  constructor <;> intro h <;> (dsimp [sp_Al, sp_Al3p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_AlOOHbhm_Al3p_v1 : Pt := (((48555644230822 : ℚ) / 10702635465411), (((-163039460465411) : ℚ) / 90454998862500))
def edge_AlOOHbhm_Al3p_v2 : Pt := (((48555644230822 : ℚ) / 10702635465411), (2 : ℚ))
theorem edge_AlOOHbhm_Al3p_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_AlOOHbhm_Al3p_v1.1 + lam * edge_AlOOHbhm_Al3p_v2.1
    let E  := (1 - lam) * edge_AlOOHbhm_Al3p_v1.2 + lam * edge_AlOOHbhm_Al3p_v2.2
    phi sp_AlOOHbhm pH E = phi sp_Al3p pH E :=
  edge_equilibrium sp_AlOOHbhm sp_Al3p edge_AlOOHbhm_Al3p_v1 edge_AlOOHbhm_Al3p_v2
    (by norm_num [sp_AlOOHbhm, sp_Al3p, edge_AlOOHbhm_Al3p_v1, phi])
    (by norm_num [sp_AlOOHbhm, sp_Al3p, edge_AlOOHbhm_Al3p_v2, phi]) lam
theorem boundary_line_AlOOHbhm_Al3p (pH E : ℚ) :
    phi sp_AlOOHbhm pH E = phi sp_Al3p pH E ↔ pH = ((48555644230822 : ℚ) / 10702635465411) := by
  rw [vertical_pH_iff sp_AlOOHbhm sp_Al3p (by norm_num [sp_AlOOHbhm, sp_Al3p]) (by norm_num [sp_AlOOHbhm, sp_Al3p])]
  constructor <;> intro h <;> (dsimp [sp_AlOOHbhm, sp_Al3p] at h ⊢; ring_nf at h ⊢; linarith)

def edge_AlOOHbhm_AlOH4m_v1 : Pt := (((32963947369178 : ℚ) / 3567545155137), ((-2) : ℚ))
def edge_AlOOHbhm_AlOH4m_v2 : Pt := (((32963947369178 : ℚ) / 3567545155137), (2 : ℚ))
theorem edge_AlOOHbhm_AlOH4m_eq (lam : ℚ) :
    let pH := (1 - lam) * edge_AlOOHbhm_AlOH4m_v1.1 + lam * edge_AlOOHbhm_AlOH4m_v2.1
    let E  := (1 - lam) * edge_AlOOHbhm_AlOH4m_v1.2 + lam * edge_AlOOHbhm_AlOH4m_v2.2
    phi sp_AlOOHbhm pH E = phi sp_AlOH4m pH E :=
  edge_equilibrium sp_AlOOHbhm sp_AlOH4m edge_AlOOHbhm_AlOH4m_v1 edge_AlOOHbhm_AlOH4m_v2
    (by norm_num [sp_AlOOHbhm, sp_AlOH4m, edge_AlOOHbhm_AlOH4m_v1, phi])
    (by norm_num [sp_AlOOHbhm, sp_AlOH4m, edge_AlOOHbhm_AlOH4m_v2, phi]) lam
theorem boundary_line_AlOOHbhm_AlOH4m (pH E : ℚ) :
    phi sp_AlOOHbhm pH E = phi sp_AlOH4m pH E ↔ pH = ((32963947369178 : ℚ) / 3567545155137) := by
  rw [vertical_pH_iff sp_AlOOHbhm sp_AlOH4m (by norm_num [sp_AlOOHbhm, sp_AlOH4m]) (by norm_num [sp_AlOOHbhm, sp_AlOH4m])]
  constructor <;> intro h <;> (dsimp [sp_AlOOHbhm, sp_AlOH4m] at h ⊢; ring_nf at h ⊢; linarith)

def shoelace2 : List Pt → ℚ
  | [] => 0
  | p0 :: rest =>
    let rec go (prev : Pt) : List Pt → ℚ
      | [] => prev.1 * p0.2 - p0.1 * prev.2
      | q :: qs => (prev.1 * q.2 - q.1 * prev.2) + go q qs
    go p0 rest

theorem domain_area_partition : shoelace2 poly_Al + shoelace2 poly_AlOOHbhm + shoelace2 poly_Al3p + shoelace2 poly_AlOH4m = 112 := by
  norm_num [shoelace2, shoelace2.go, poly_Al, poly_AlOOHbhm, poly_Al3p, poly_AlOH4m]

#print axioms region_dom_Al
#print axioms strict_interior_Al
#print axioms region_dom_AlOOHbhm
#print axioms strict_interior_AlOOHbhm
#print axioms water_stable_AlOOHbhm
#print axioms region_dom_Al3p
#print axioms strict_interior_Al3p
#print axioms water_stable_Al3p
#print axioms region_dom_AlOH4m
#print axioms strict_interior_AlOH4m
#print axioms water_stable_AlOH4m
#print axioms edge_Al_AlOOHbhm_eq
#print axioms boundary_line_Al_AlOOHbhm
#print axioms edge_Al_Al3p_eq
#print axioms boundary_line_Al_Al3p
#print axioms edge_AlOOHbhm_Al3p_eq
#print axioms boundary_line_AlOOHbhm_Al3p
#print axioms edge_AlOOHbhm_AlOH4m_eq
#print axioms boundary_line_AlOOHbhm_AlOH4m
#print axioms domain_area_partition

end Cert_Pourbaix_Al_H2O

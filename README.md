# lean-thermo-cert

[![Lean 4 Kernel Verification](https://github.com/mucoucah/lean-thermo-cert/actions/workflows/ci.yml/badge.svg)](https://github.com/mucoucah/lean-thermo-cert/actions/workflows/ci.yml)

Lean 4 kernel certificates for exact-rational convex-hull stability and for aqueous Pourbaix (pH-E) diagrams.

The library checks certificates produced by the Python generators in `scripts/`. Every checked theorem is proved by the Lean kernel. The sources contain no `sorry`, no `native_decide`, and no custom axioms.

## What is proved

**Convex hull.** `ThermoCert/HullChecker.lean` proves the supporting-line and supporting-plane lower bounds, the on-hull criterion, and tight decomposition, which identifies the energy above the hull as `E - L`. `ThermoCert/HullBridge.lean` and `ThermoCert/FastHullBridge.lean` connect those theorems to the concrete certificate lists. For each Materials Project system below, the end-to-end file proves:

- every certified supporting line or plane is a lower bound over all phases;
- every listed hull vertex lies on its supporting line or plane, hence is on the hull;
- every phase has a tight decomposition, so its energy above the hull equals `E - L`;
- the decomposition records cover the phase list in order.

`Li-O` is binary and is checked by `E2E_Li_O`. `Cu-O-H` and `Mg-O-H` are checked by the ternary end-to-end files `E2E_Cu_O_H` and `E2E_Mg_O_H`. `Li-Fe-O` and `Li-Mn-O` are checked by the faster index-witness files `FastE2E_Li_Fe_O` and `FastE2E_Li_Mn_O`, which prove the same end-to-end statements.

**Pourbaix diagrams.** `ThermoCert/PourbaixChecker.lean` proves:

- fixed-condition region dominance, exact boundary equations (Nernst lines and vertical acid-base lines), strict interior dominance and non-overlap, and convexity of the water-stability window (HER/OER);
- **parametric temperature (`T`) and aqueous activity (`a_aq`) theorems** over `ℚ` for `ParamSpecies` with thermal Nernst slope `kN = (R·T·ln 10)/F > 0` and log-activity `L = log10(a_aq)`:
  - solid–solid activity invariance (`solid_solid_activity_invariant`, `solid_solid_dom_activity_invariant`);
  - aqueous chemical-potential shift, solid–aqueous activity monotonicity, and exact vertical pH-shift and sloped E-shift formulas (`aqueous_activity_shift`, `solid_aqueous_activity_mono`, `solid_aqueous_vertical_pH_shift`, `solid_aqueous_sloped_E_shift`);
  - temperature-slope monotonicity for Nernst boundaries, dilute aqueous activity terms (`L ≤ 0`), aqueous dissolution, and the HER/OER water window (`nernst_pH_slope_temp_mono`, `aqueous_activity_temp_mono`, `solid_aqueous_temp_dissolution_mono`, `water_window_temp_slope_mono`, `water_window_param_width`);
  - parametric polygon dominance robustness under explicit `(ΔkN, Δ(kN·L))` perturbation bounds (`phiParam_diff_perturbation`, `param_region_dominance_robust`).

The five aqueous Pourbaix certificates (`Cu-H2O`, `Fe-H2O`, `Ni-H2O`, `Cr-H2O`, `Al-H2O`) certify the exact polygon partition (`sum(2·Area) = 112`) of the box `[0, 14] x [-2, 2] V (SHE)` at 298.15 K, 1 bar, with dissolved-ion activity `10^-6 M`, all shared boundaries, and water-window stability witnesses.

## Verified systems

Timings below are from the full clean parallel `lake build ThermoCert` across all 20 modules (measured 26 December 2026 from empty `.lake/build`, reusing pinned Mathlib oleans), which completed in **337.28 s** (`8726` jobs, exit `0`).

| System | Certificate module | Size | Clean parallel build (s) | Exit |
|---|---|---|---:|---:|
| Li-O | `ThermoCert.Hull.E2E_Li_O` | 51 phases, 4 lines, 5 hull vertices | 25 | 0 |
| Cu-O-H | `ThermoCert.Hull.E2E_Cu_O_H` | 112 phases, 8 planes, 7 hull vertices | 52 | 0 |
| Mg-O-H | `ThermoCert.Hull.E2E_Mg_O_H` | 115 phases, 9 planes, 8 hull vertices | 53 | 0 |
| Li-Fe-O | `ThermoCert.Hull.FastE2E_Li_Fe_O` | 370 phases, 17 planes, 12 hull vertices | 11 | 0 |
| Li-Mn-O | `ThermoCert.Hull.FastE2E_Li_Mn_O` | 608 phases, 23 planes, 16 hull vertices | 15 | 0 |
| Cu-H2O | `ThermoCert.Pourbaix.CuH2O` | 8 species, 5 stable in box (5 in water window), 7 boundaries | 23 | 0 |
| Fe-H2O | `ThermoCert.Pourbaix.FeH2O` | 10 species, 8 stable in box (5 in water window), 16 boundaries | 27 | 0 |
| Ni-H2O | `ThermoCert.Pourbaix.NiH2O` | 7 species, 5 stable in box (5 in water window), 7 boundaries | 21 | 0 |
| Cr-H2O | `ThermoCert.Pourbaix.CrH2O` | 10 species, 7 stable in box (5 in water window), 12 boundaries | 26 | 0 |
| Al-H2O | `ThermoCert.Pourbaix.AlH2O` | 10 species, 4 stable in box (3 in water window), 4 boundaries | 19 | 0 |

Supporting modules in the same full clean parallel build:

| Module | Clean parallel build (s) | Exit |
|---|---:|---:|
| `ThermoCert.HullChecker` | 64 | 0 |
| `ThermoCert.HullBridge` | 28 | 0 |
| `ThermoCert.FastHullBridge` | 19 | 0 |
| `ThermoCert.PourbaixChecker` | 8.1 | 0 |
| `ThermoCert.Hull.Cert_Li_O` | 26 | 0 |
| `ThermoCert.Hull.Cert_Cu_O_H` | 61 | 0 |
| `ThermoCert.Hull.Cert_Mg_O_H` | 62 | 0 |
| `ThermoCert.Hull.Cert_Li_Fe_O` | 150 | 0 |
| `ThermoCert.Hull.Cert_Li_Mn_O` | 239 | 0 |
| `ThermoCert` | 8.5 | 0 |

## Axioms & Continuous Integration

`#print axioms` is included in every checker and certificate file. In the full clean build, all **289** printed axiom reports depend strictly on:

```
[propext, Classical.choice, Quot.sound]
```

No printed theorem depended on `sorryAx`, `Lean.ofReduceBool`, or any other axiom.

GitHub Actions CI (`.github/workflows/ci.yml`) independently verifies every push to `main` and every pull request on a clean `ubuntu-latest` runner by installing `elan`, fetching the Mathlib olean cache (`lake exe cache get`), running `lake build ThermoCert`, and executing `python3 scripts/verify_axioms.py build.log` to enforce `0 sorry`, `0 native_decide`, `0` custom axioms, and 100% standard axioms across all `#print axioms` reports.

## Data

- **Convex-hull inputs:** Materials Project entries retrieved from the public OPTIMADE API, `https://optimade.materialsproject.org/v1/structures`. Materials Project data are licensed CC BY 4.0. The exact-rational certificate JSON files used by the generators are in `data/mp_certificates/`.
- **Pourbaix inputs (298.15 K, 1 bar):**
  - `Cu-H2O`, `Fe-H2O`, `Ni-H2O`, `Al-H2O`, and all aqueous `Cr-H2O` ions: formation Gibbs energies from the CHNOSZ OBIGT thermodynamic database (`jedick/CHNOSZ`, `inst/extdata/OBIGT/{inorganic_aq,inorganic_cr,SUPCRT92}.csv` and `R/water.R`; references `HDNB78`, `RHF78.2`, `RHF78.3`, `SH88`, `HRA91`, `JOH92`, `RH95`, `SSWS97`, `TS01`, `MGN03`, `LS20`, `AZ23`).
  - `Cr(cr)` and `Cr2O3(cr)` (eskolaite): official NIST-JANAF Thermochemical Tables (M. W. Chase Jr., 1998, *J. Phys. Chem. Ref. Data*, Monograph 9; tables `Cr-001` and `Cr-014`).
  - All exact numeric values are embedded in `scripts/build_pourbaix_exact.py`.

## Build

Requires Lean 4.33.1, pinned by `lean-toolchain`. Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.

```
lake exe cache get
lake build ThermoCert
```

## Regenerating certificates

From the repository root:

```
python3 scripts/gen_lean_certs.py data/mp_certificates/Li_O_certificates.json ThermoCert/Hull/Cert_Li_O.lean Li_O
python3 scripts/gen_e2e.py data/mp_certificates/Li_O_certificates.json ThermoCert/Hull/E2E_Li_O.lean Li_O
python3 scripts/gen_fast_e2e.py
python3 scripts/build_pourbaix_exact.py ThermoCert/Pourbaix
```

`scripts/gen_fast_e2e.py` reads `ThermoCert/Hull/Cert_Li_Fe_O.lean`, `ThermoCert/Hull/Cert_Li_Mn_O.lean`, and the hull-vertex lists in `scripts/inputs/`. Regenerating all Pourbaix certificates reproduces the committed Lean sources byte for byte.

## License

Apache License 2.0. Copyright 2026 Thiago Campos.

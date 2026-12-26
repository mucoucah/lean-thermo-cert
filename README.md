# lean-thermo-cert

Lean 4 kernel certificates for exact-rational convex-hull stability and for aqueous Pourbaix (pH-E) diagrams.

The library checks certificates produced by the Python generators in `scripts/`. Every checked theorem is proved by the Lean kernel. The sources contain no `sorry`, no `native_decide`, and no custom axioms.

## What is proved

**Convex hull.** `ThermoCert/HullChecker.lean` proves the supporting-line and supporting-plane lower bounds, the on-hull criterion, and tight decomposition, which identifies the energy above the hull as `E - L`. `ThermoCert/HullBridge.lean` and `ThermoCert/FastHullBridge.lean` connect those theorems to the concrete certificate lists. For each Materials Project system below, the end-to-end file proves:

- every certified supporting line or plane is a lower bound over all phases;
- every listed hull vertex lies on its supporting line or plane, hence is on the hull;
- every phase has a tight decomposition, so its energy above the hull equals `E - L`;
- the decomposition records cover the phase list in order.

`Li-O` is binary and is checked by `E2E_Li_O`. `Cu-O-H` and `Mg-O-H` are checked by the ternary end-to-end files `E2E_Cu_O_H` and `E2E_Mg_O_H`. `Li-Fe-O` and `Li-Mn-O` are checked by the faster index-witness files `FastE2E_Li_Fe_O` and `FastE2E_Li_Mn_O`, which prove the same end-to-end statements.

**Pourbaix diagrams.** `ThermoCert/PourbaixChecker.lean` proves region dominance, exact boundary equations (Nernst lines and vertical acid-base lines), strict interior dominance and non-overlap, and the water-stability window. `ThermoCert/Pourbaix/CuH2O.lean` and `ThermoCert/Pourbaix/FeH2O.lean` certify the computed polygon partition of the box `[0, 14] x [-2, 2] V` at 298.15 K, 1 bar, with dissolved-ion activity `10^-6 M`.

## Verified systems

Timings are wall-clock seconds for `lake build <module>` in this repository, measured on 26 December 2026 after that module's own build artifacts were deleted and its dependencies were already built. The full library build from empty `ThermoCert` artifacts, reusing the pinned Mathlib oleans, took **311.80 s** and finished with `Build completed successfully`.

| System | Certificate module | Size | Isolated build (s) | Exit |
|---|---|---|---:|---:|
| Li-O | `ThermoCert.Hull.E2E_Li_O` | 51 phases, 4 lines, 5 hull vertices | 18.01 | 0 |
| Cu-O-H | `ThermoCert.Hull.E2E_Cu_O_H` | 112 phases, 8 planes, 7 hull vertices | 37.11 | 0 |
| Mg-O-H | `ThermoCert.Hull.E2E_Mg_O_H` | 115 phases, 9 planes, 8 hull vertices | 38.70 | 0 |
| Li-Fe-O | `ThermoCert.Hull.FastE2E_Li_Fe_O` | 370 phases, 17 planes, 12 hull vertices | 15.80 | 0 |
| Li-Mn-O | `ThermoCert.Hull.FastE2E_Li_Mn_O` | 608 phases, 23 planes, 16 hull vertices | 17.89 | 0 |
| Cu-H2O | `ThermoCert.Pourbaix.CuH2O` | 8 species, 5 stable in the box, 7 boundaries | 7.41 | 0 |
| Fe-H2O | `ThermoCert.Pourbaix.FeH2O` | 10 species, 8 stable in the box, 16 boundaries | 12.46 | 0 |

Supporting modules, same measurement:

| Module | Isolated build (s) | Exit |
|---|---:|---:|
| `ThermoCert.HullChecker` | 12.00 | 0 |
| `ThermoCert.HullBridge` | 17.21 | 0 |
| `ThermoCert.FastHullBridge` | 14.01 | 0 |
| `ThermoCert.PourbaixChecker` | 3.78 | 0 |
| `ThermoCert.Hull.Cert_Li_O` | 16.80 | 0 |
| `ThermoCert.Hull.Cert_Cu_O_H` | 32.79 | 0 |
| `ThermoCert.Hull.Cert_Mg_O_H` | 32.92 | 0 |
| `ThermoCert.Hull.Cert_Li_Fe_O` | 104.15 | 0 |
| `ThermoCert.Hull.Cert_Li_Mn_O` | 208.44 | 0 |
| `ThermoCert` | 10.58 | 0 |

## Axioms

`#print axioms` is included in the certificate files. In the full clean build, all 182 printed axiom reports were exactly:

```
[propext, Classical.choice, Quot.sound]
```

No printed theorem depended on `sorryAx`, `Lean.ofReduceBool`, or any other axiom.

## Data

- Convex-hull inputs are Materials Project entries retrieved from the public OPTIMADE API, `https://optimade.materialsproject.org/v1/structures`. Materials Project data are licensed CC BY 4.0. The exact-rational certificate JSON files used by the generators are in `data/mp_certificates/`.
- Pourbaix inputs are formation Gibbs energies from the CHNOSZ OBIGT thermodynamic database (`jedick/CHNOSZ`, `inst/extdata/OBIGT`), at 298.15 K and 1 bar. The numeric values are embedded in `scripts/build_pourbaix_exact.py`.

## Build

Requires Lean 4.33.1, pinned by `lean-toolchain`. Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.

```
lake exe cache get
lake build
```

`lake build` builds the `ThermoCert` library, which imports every certificate module.

## Regenerating certificates

From the repository root:

```
python3 scripts/gen_lean_certs.py data/mp_certificates/Li_O_certificates.json ThermoCert/Hull/Cert_Li_O.lean Li_O
python3 scripts/gen_e2e.py data/mp_certificates/Li_O_certificates.json ThermoCert/Hull/E2E_Li_O.lean Li_O
python3 scripts/gen_fast_e2e.py
python3 scripts/build_pourbaix_exact.py ThermoCert/Pourbaix
```

`scripts/gen_fast_e2e.py` reads `ThermoCert/Hull/Cert_Li_Fe_O.lean`, `ThermoCert/Hull/Cert_Li_Mn_O.lean`, and the hull-vertex lists in `scripts/inputs/`. Regenerating these files reproduced the committed Lean sources byte for byte.

## License

Apache License 2.0. Copyright 2026 Thiago Campos.

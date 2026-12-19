module

public import ym_mass_gap.continuum_bridge.os_spectral
public import ym_mass_gap.continuum_bridge.os_input
public import ym_mass_gap.continuum_bridge.periodic_bridge
public import ym_mass_gap.continuum_bridge.phase_selection
public import ym_mass_gap.continuum_bridge.nonvacuity

/-!
# Continuum & Periodic Torus Matching Bridges (`ym_mass_gap.continuum_bridge`)

Public entry point closing the two paper-only bridges flagged in
`ym/notes/final.md`:

1. **`os_spectral` & `os_input`** (formalizing `ym/notes/wightman/positive-time.md`
   and upgrading `ym/lean/wightman/wightman_gap.lean` without external imports):
   - Positive-time Laplace uniqueness & Euclidean-to-Minkowski spectral continuation.
   - `OSEuclideanData` and `OSContinuumInput g` capturing published Osterwalder–Schrader
     / Continuum Yang–Mills axioms (OS reflection positivity, `SO(4)` Euclidean
     invariance, OS clustering, asymptotic freedom OPE tables, normalized
     stress-energy tensor `T^E` with Ward identity and trace anomaly).
   - `OSContinuumInput.toTheory : ContinuumTarget.Theory I.toReference` and the
     exact spectral equivalence
     `I.HamiltonianSpecGap Δ ↔ ∃ m ≥ Δ, Final.AtMass I.toTheory m` (`0 < Δ`).
2. **`periodic_bridge` & `phase_selection`** (formalizing
   `quantum/notes/periodic-limit.md` → `Torus.Cubes` / `Torus.Match` /
   `Final.from_cubes` / `Final.from_boxes` / `Final.thermal_floor`):
   - Symmetric-torus `mkSymmetricPlan` & `eventually_symmetric_plan`.
   - Complex sesquilinear Schwinger readings and Fubini positive-cone fourfold
     bounds propagating from individual smeared words to all finite complex
     linear combinations in `Final.tests Q`.
   - `from_word_schwinger_cubes` (`Final.from_cubes`) and
     `from_word_schwinger_boxes` (`Final.from_boxes`).
   - OS clustering variance collapse (`clustering_collapses_phase_variance`,
     `clustering_unique_phase_selection`), Urysohn subsequence independence
     (`subsequence_selects_same_phase`), and automatic single-phase discharge
     of `Final.thermal_floor` and `Final.from_thermal`.
3. **`nonvacuity`**:
   - Concrete massive multi-level OS model `massiveOSModel K m hm` (`m > 0`),
     concrete 4-axis symmetric transfer table `massiveTori` passing the two-box
     test and recovering `log (125 / 98) / h ≤ m`, and concrete `SU(2)`
     Haar-integral `Torus.Cutoff` / `Torus.Cubes` / `Torus.Match` and algebraic
     non-vacuity witnesses.
-/

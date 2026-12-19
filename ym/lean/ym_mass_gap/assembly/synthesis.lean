module

public import ym_mass_gap.final
public import ym_mass_gap.vacuum.assembly.spacing
public import ym_mass_gap.vacuum.assembly.bochner_gauss
public import ym_mass_gap.self_rotor.assembly.equivalences_and_controls
public import ym_mass_gap.continuum_target.assembly.labels_and_stress
public import ym_mass_gap.continuum_target.assembly.unbounded_edge
public import ym_mass_gap.continuum_target.assembly.crossing_obstruction
public import ym_mass_gap.continuum_target.assembly.su2_gauge

/-! # Cross-directory synthesis for NEON 5 (4D Yang–Mills proof search)

This module synthesizes verified cross-directory implications connecting
`ym_mass_gap.vacuum.assembly.*`, `ym_mass_gap.self_rotor.assembly.*`,
`ym_mass_gap.continuum_target.assembly.*`, and `ym_mass_gap.final`:

1. **`fields_has_excited`**: Every Poincaré-covariant Wightman theory `Fields g S`
   admits a nonzero centered vector `∃ v, S.center v ≠ 0`.
2. **`fields_predictionTest_obstructed_of_univ`** and
   **`theory_predictionTest_obstructed_of_univ`**: Combining Lorentz-boost unboundedness
   of detector edges (`Fields.unbounded_edge`) with the quadratic spacing bound
   (`PredictionTest.no_unbounded_probes`), NO `Vacuum.Family` containing all Hilbert-space
   probes can satisfy `PredictionTest` for ANY `δ > 0` under ANY schedule with
   `liminf κₙ hₙ² > 0` (`∃ α > 0, ∀ᶠ n, α ≤ F.κ n * spacing n ^ 2`).
3. **`theory_predictionTest_obstructed_of_divergent`**: In ANY `Theory R` and ANY
   total `Vacuum.Family Q.sector` (without assuming `F.probes = univ`), `PredictionTest`
   fails for EVERY `δ : ℝ` whenever `κₙ → +∞` and `κₙ hₙ² → +∞`.
4. **`theory_gaussTest_obstructed`**: In ANY `Theory R` and ANY total
   `Vacuum.Family Q.sector` with `κₙ → +∞`, any block assignment satisfying an outer
   bound `incident ≤ γ * disjoint` with `0 < γ < 6` (such as `γ = 47/8` from 3-layer
   Gauss on `𝕋_N³`, `N ≥ 5`) fails `F.GaussTest G δ` for EVERY `δ : ℝ`.
5. **`problem_of_vacuum_discharged_nonempty`**: Discharges the `Nonempty Gauge`
   premise of `Final.problem_of_vacuum` using our concrete `SU(2)` presentation
   `su2Gauge`, keeping all genuinely open continuum-construction and dynamical
   hypotheses explicitly on the left.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Vacuum
open YMMassGap.Vacuum.Assembly YMMassGap.ContinuumTarget.Assembly

namespace YMMassGap.Assembly

/-- Every Wightman field theory `F : Fields g S` has at least one nonzero centered state
(extracted directly from its nontrivial curvature-pair axiom `F.excited`). -/
theorem fields_has_excited {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} (F : Fields g S) :
    ∃ v : H, S.center v ≠ 0 := by
  obtain ⟨i, j, k, l, f, hne⟩ := F.excited
  exact ⟨(F.Φ (g.curvaturePair i j k l) f F.vacuum : H), hne⟩

/-- Cross-directory obstruction of `Final.from_flexibility` on full-space probe families:
in ANY Poincaré-covariant Wightman field theory `W : Fields g S`, NO `Vacuum.Family S`
whose probes cover `H` can satisfy `PredictionTest` for ANY `δ > 0` under ANY spacing
schedule with `κₙ → +∞` and `liminf κₙ hₙ² ≥ α > 0`. -/
theorem fields_predictionTest_obstructed_of_univ {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : Gauge} {S : Sector H}
    (W : Fields g S) (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hprobes : ∀ z : H, z ∈ F.probes) :
    ¬ F.PredictionTest p spacing δ := by
  refine PredictionTest.no_unbounded_probes F p hδ hα hk hα_ev fun M => ?_
  obtain ⟨z, hz, hM⟩ := Fields.unbounded_edge W M
  exact ⟨z, hprobes z, hz, hM⟩

/-- Specialization of `fields_predictionTest_obstructed_of_univ` to any `Q : Theory R`. -/
theorem theory_predictionTest_obstructed_of_univ {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hprobes : ∀ z : Q.H, z ∈ F.probes) :
    ¬ F.PredictionTest p spacing δ :=
  fields_predictionTest_obstructed_of_univ Q.fields F p hδ hα hk hα_ev hprobes

/-- Unconditional impossibility of `Final.from_flexibility` in ANY `Theory R` and ANY
total `Vacuum.Family Q.sector` whenever `κₙ → +∞` and `κₙ hₙ² → +∞` (for EVERY `δ : ℝ`). -/
theorem theory_predictionTest_obstructed_of_divergent {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} (δ : ℝ)
    (hk : Tendsto F.κ atTop atTop)
    (hdiv : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop) :
    ¬ F.PredictionTest p spacing δ :=
  PredictionTest.not_of_divergent F p δ hk hdiv
    (exists_probe_center_ne_zero F.total (fields_has_excited Q.fields))

/-- Unconditional impossibility of `Final.from_gauss` in ANY `Theory R` and ANY total
`Vacuum.Family Q.sector` with `κₙ → +∞` whenever the Gauss blocks satisfy a tighter outer
bound `incident ≤ γ * disjoint` with `0 < γ < 6` (for example `γ = 47/8` from 3-layer
Gauss on `𝕋_N³`, `N ≥ 5`, or `γ = 41/7` for `N ≥ 6`). -/
theorem theory_gaussTest_obstructed {g : Gauge} {R : Reference g}
    (Q : Theory R) (F : Vacuum.Family Q.sector) (G : F.Blocks)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto F.κ atTop atTop)
    (htight : ∀ x hx h n t, 0 < t → (G x hx h).incident n t ≤ γ * (G x hx h).disjoint n t)
    (δ : ℝ) :
    ¬ F.GaussTest G δ :=
  Family.gauss_obstructed F G hγ0 hγ6 hk htight (fields_has_excited Q.fields) δ

/-- Exact conditional reduction to `Final.Problem tables` with `Nonempty Gauge` discharged
constructively by our `SU(2)` presentation `su2Gauge`. All open continuum-construction and
dynamical vacuum-survival obligations remain explicitly on the left. -/
theorem problem_of_vacuum_discharged_nonempty (tables : (g : Gauge) → Reference g)
    (build : ∀ a : Gauge, ∃ V : Theory (tables a), ∃ F : Vacuum.Family V.sector,
      ∃ δ > 0, F.Survives δ) :
    Final.Problem tables :=
  Final.problem_of_vacuum tables ContinuumTarget.Assembly.nonempty_gauge build

end YMMassGap.Assembly

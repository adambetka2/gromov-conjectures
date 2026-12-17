module

public import ym_mass_gap.volume_gap.route_analysis
public import ym_mass_gap.final

/-!
# Continuum Mass-Gap Corollaries (Separately Importing `ym_mass_gap.final`)

Connects our unconditional genuine 4D $SU(2)$ Wilson transfer construction (`wilson_tori`,
`wilsonLogRect_matches`) and both finite-volume routes to `YMMassGap.Final.from_thermal` and
`YMMassGap.Final.thermal_floor`.

Every dynamical hypothesis (`Wilson.Control`, clock budget `Φ(β p N) - Φ 0 ≤ log (D N) + B`, or
direct rectangular defect bound) AND the phase-matching obligation (`Periods.Selected` on the
same continuum theory `Q`, dense probe family `P`, and phase `(μ, a)`) remain explicitly on the
left of every implication. No mesh, coupling, or table is chosen after measuring a spectral gap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Real MeasureTheory Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.VolumeGap

/-- **Route 1 Continuum Corollary (`Final.from_thermal` on genuine 4D $SU(2)$ `wilsonRun`)**:
since `wilson_tori` and `wilsonLogRect_matches` unconditionally discharge `Nonempty (Tori _)` and
`Wilson.Matches` for `wilsonRun k β`, a calibrated clock + `Wilson.Control` trajectory together
with `Periods.Selected` phase matching for `Q` yields `∃ m, AtMass Q m ∧ log (125 / 98) / A ≤ m`. -/
theorem continuum_mass_gap_of_wilson_control
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {k A : ℕ} {β : ℕ → ℕ → ℝ} {Φ v : ℝ → ℝ} {B C : ℝ}
    (hk : 0 < k) (hA : 3 ≤ A) (ha : Real.exp (-(A : ℝ)) < ThermalBridge.Wilson.high)
    (hs : B < Real.log A + ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high)
    (hc : 0 ≤ C) (hΦ : ∀ x, HasDerivAt Φ (v x) x)
    (hrun : ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      0 < D N ∧ 0 ≤ β p N ∧ MonotoneOn Φ (Set.Icc 0 (β p N)) ∧
      Φ (β p N) - Φ 0 ≤ Real.log (D N) + B ∧
      ThermalBridge.Wilson.Control (k * (A * D N)) (β p N) C v)
    (link : ∀ h ∈ Final.thermalSteps D (wilsonRun k β), ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / (A : ℝ) ≤ m :=
  Final.from_thermal Q hd
    (wilson_calibrated_of_control hk hA ha hs hc hΦ hrun)
    link

/-- **Route 2 Continuum Corollary (`Final.from_mixture` / `Final.thermal_floor` from direct
rectangular defect bound)**:
if on the independently specified coupling trajectory `β p N`, there exists a single finite
`h > 0` such that eventually in `p` and frequently in `N` there exists `3 ≤ t ≤ h * D N` with
`rectDefect (k * t) (β p N) ≤ 1 / 1000`, and every successful duration `h' ∈ thermalSteps D (wilsonRun k β)`
matches the continuum phase `(Q, μ, a, P)` via `Periods.Selected`, then
`sInf (thermalSteps D (wilsonRun k β)) > 0` and
`∃ m, Final.AtMass Q m ∧ log (125 / 98) / sInf (thermalSteps D (wilsonRun k β)) ≤ m`. -/
theorem continuum_mass_gap_of_rect_defect
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {k : ℕ} (hk : 0 < k) {β : ℕ → ℕ → ℝ}
    {h : ℝ} (hh : 0 < h)
    (hdef : ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 3 ≤ t ∧ (t : ℝ) ≤ h * (D N : ℝ) ∧ rectDefect (k * t) (β p N) ≤ 1 / 1000)
    (link : ∀ h' ∈ Final.thermalSteps D (wilsonRun k β), ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h') :
    0 < sInf (Final.thermalSteps D (wilsonRun k β)) ∧
      ∃ m : ℝ, Final.AtMass Q m ∧
        Real.log (125 / 98) / sInf (Final.thermalSteps D (wilsonRun k β)) ≤ m := by
  have hmem : h ∈ Final.thermalSteps D (wilsonRun k β) := by
    refine ⟨hh, ?_⟩
    filter_upwards [hdef] with p hp
    exact hp.mono fun N ⟨t, ht3, htle, hd_le⟩ =>
      ⟨t, ht3, htle, by simpa only [wilsonRun, defect_wilsonLogRect_eq_rectDefect hk] using hd_le⟩
  exact Final.thermal_floor Q hd ⟨h, hmem⟩ link

end YMMassGap.VolumeGap
end

import ym_mass_gap.thermal

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open Gromov.Quantum.Thermal YMMassGap YMMassGap.ContinuumTarget
open YMMassGap.ThermalBridge YMMassGap.Final

example (D : ℕ → ℕ) (Z : Run) : thermalSteps D Z = thermal D Z := rfl

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 3 ≤ t) :
    3 * defect Z t ≤ 2 * (81 * Z t t t t - Z (3*t) (3*t) (3*t) (3*t)) :=
  pressure_controls H ht

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 3 ≤ t)
    (test : pressure Z t ≤ 3/2000) : pressure Z (3*t) ≤ 1/2000 :=
  reserve H ht test

example (Z : Table) (H : Tori Z) {t : ℕ} (ht : 2000 ≤ t)
    (test : pressure Z t ≤ 3/100) : defect Z (148*t) ≤ 1/1000 :=
  symmetric_standard H ht test

example (L : ℕ) (b : ℝ) :
    HasDerivAt (Wilson.P L)
      (486 * (L:ℝ)^4 * (Wilson.mean L b - Wilson.mean (3*L) b)) b :=
  Wilson.P_deriv L b

example (L : ℕ) (b : ℝ) :
    486 * (L:ℝ)^4 * (∫ x in (0:ℝ)..b, Wilson.mean L x - Wilson.mean (3*L) x) =
      81 * Wilson.free L b - Wilson.free (3*L) b := Wilson.identity L b

example {D : ℕ → ℕ} {Z : Run} {k : ℕ} {β : ℕ → ℕ → ℝ}
    (law : Transfer Z) (hz : ∀ᶠ p in atTop, ∀ᶠ N in atTop, Wilson.Matches (Z p N) k (β p N)) :
    (thermalSteps D Z).Nonempty ↔ (Wilson.measured D k β).Nonempty :=
  Wilson.measured_iff law hz

example {D : ℕ → ℕ} {Z : Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ} (h : Wilson.Calibrated D Z k A β Φ v B C) :
    0 < (A:ℝ) ∧ ∀ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 3 ≤ t ∧ (t:ℝ) ≤ A*D N ∧
      defect (Z p N) t ≤ 1/1000 := Wilson.calibrated h

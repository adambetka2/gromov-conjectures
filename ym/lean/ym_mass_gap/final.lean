module

public import ym_mass_gap.shared.target
public import ym_mass_gap.vacuum
public import ym_mass_gap.thermal
public import ym_mass_gap.final.windows
public import ym_mass_gap.final.boxes

/-!
# Four-dimensional quantum Yang–Mills existence and mass gap

**Open.** We ask why a deformation of the vacuum might carry a minimum
energy. Our main approach is the competition between geometric rigidity
and the signed response of the vacuum in that very same deformation.

* shared/target.lean fixes `Problem tables` and `AtMass Q m`. We need an
  authentic prescription and a continuum theory for each gauge group.
* vacuum/ traces one centered state from its energy law to the prediction
  loss and the signed balance. Write M for the infinitesimal loss rate.
  The question is whether bending + κ M / 2 + vacuum retains a positive
  cost per unit M on a total family, after refinement and then at late times.
  The exact test below is a diagnostic. Proving a dynamical estimate such
  as the test in vacuum/prediction.lean is the open part of this approach.
* thermal/ gives a separate sufficient route through Wilson partition
  functions and positive transfer. It does not derive the vacuum mechanism.
* torus/ proves the finite identities behind the thermal route for every
  compact gauge group, and reduces a gap on the lattice to one passed box, to
  a volume term in the partition function, to a bounded response or to a path
  without zeros. final/boxes.lean carries these to the continuum mass.
* final/windows.lean joins the routes only for matched force measurements.

All implications refer to the same fields, clock, vacuum and sector of Q.
None constructs the continuum family or proves the required uniform bound.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology YMMassGap.ContinuumTarget
namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) {δ : ℝ}

/-! ## Primary approach. Flexibility and rigidity of the vacuum -/

/-- The exact signed remainder is an equivalent test. An identity or a
change in the sign of one term alone does not establish a positive gap. -/
theorem vacuum_iff (F : Vacuum.Family Q.sector) :
    Q.sector.OpenGap δ ↔ 0 < δ ∧ F.Survives δ :=
  Q.sector.gap_iff_open.symm.trans F.gap_iff

/-- A common residual cost across a total family bounds the physical
mass from below. The threshold may lie in continuous spectrum. -/
theorem from_vacuum (F : Vacuum.Family Q.sector) (hδ : 0 < δ) (h : F.Survives δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  lower_bound Q ((vacuum_iff Q F).mpr ⟨hδ,h⟩)

/-- Main attack. On each filtered state measure the optimal prediction
error across a prescribed spacing. Bound the signed sum using this
reading, without assuming the value of the detector edge or any thermal
estimate. The measured inequality and its physical realization are open. -/
theorem from_flexibility (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} (hδ : 0 < δ) (test : F.PredictionTest p spacing δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  from_vacuum Q F hδ (F.of_prediction p test)

/-- Concrete sufficient test with the cubic SU(2) geometric coefficients.
The input must realize those coefficients and control the vacuum term
independently. No extension of these constants to other groups is claimed. -/
theorem from_gauss (F : Vacuum.Family Q.sector) (G : F.Blocks)
    (hδ : 0 < δ) (test : F.GaussTest G δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  lower_bound Q (Q.sector.gap_iff_open.mp (F.gauss_gap G hδ test))

/-- The full quantifiers. Each group needs its own continuum construction
and justified balance. Neither the family nor the threshold is fixed across
groups. All probes within one family must share the same lower bound. -/
theorem problem_of_vacuum (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ a : Gauge, ∃ V : Theory (tables a), ∃ F : Vacuum.Family V.sector,
      ∃ δ > 0, F.Survives δ) : Problem tables := by
  refine ⟨present,fun a => ?_⟩
  obtain ⟨V,F,d,hd,hs⟩ := build a
  exact ⟨V,(unique_mass V).mp (V.massive_iff.mpr ⟨d,F.gap_iff.mpr ⟨hd,hs⟩⟩)⟩

/-! ## Independent thermal approach -/

/-- The two-volume SU(2) Wilson calculation supplies a successful duration.
Connecting those measurements to the chosen continuum phase on a total
family is a separate premise, as is the calibrated response estimate. -/
theorem from_thermal {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ}
    (data : ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C)
    (link : ∀ h ∈ thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / A ≤ m := by
  have ok : (A:ℝ) ∈ thermalSteps D Z := ThermalBridge.Wilson.calibrated data
  exact from_mixture Q hd ok.1 (link A ok)

end YMMassGap.Final

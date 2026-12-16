module

public import ym_mass_gap.axis_continuum.invariant
public import ym_mass_gap.axis.periodic
public import ym_mass_gap.axis.mean
public import ym_mass_gap.axis.ultraviolet
public import ym_mass_gap.continuum_target.target

/-!
One continuum theory throughout the dyadic test. These are implications.
Neither a Wilson continuum model nor suppression along refinement is
asserted. All charges must be those of its total normalized stress tensor.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {g : Gauge} {R : Reference g} {Q : Theory R}

/-- The fixed-scale version tests only the energy bands of the physical
shear. It allows arbitrary constants on fixed compact spectator products. -/
theorem massive_of_band {N : ℕ} {s B M : ℝ} {P : Profiles}
    {U : Descent.Channel (Q.H →L[ℝ] Q.H) N} (m : Match Q.stress P U s)
    (test : U.BandTest B M) (vol : Volume Q.stress P) :
    Q.sector.OpenGap (s/2) ∧ Q.sector.Decay (s/2) ∧ Q.Massive := by
  have h := gap_of_band m test vol
  exact ⟨Q.sector.gap_iff_open.mp h, Q.sector.gap_iff_decay.mp h, Q.massive_iff.mpr ⟨_,h⟩⟩

/-- Each column is a physical scale and each profile runs through the
spatial and temporal cutoffs within that column. -/
structure Family (Q : Theory R) where
  s₀ : ℝ
  U : ℕ → Descent.Channel (Q.H →L[ℝ] Q.H) 44
  K : ℕ → Q.H →L[ℝ] Q.H
  profile : ℕ → Profiles
  contact : ∀ j, Match Q.stress (profile j) (U j) (s₀ / 2^j)
  volume : ∀ j, Volume Q.stress (profile j)
  generate : ∀ j, (U j).Translation
  slabs : ∀ j, Axis.Slabs (U j) K j
  uv : Axis.Ultraviolet (fun j => (slabs j).tail)

namespace Family
variable (D : Family Q)

/-- The selected scale is common to every vector in the sector. -/
theorem of_mean (hm : Axis.SmallMean (fun j => ‖D.K j‖)) :
    ∃ᶠ j in atTop, Q.sector.OpenGap (D.s₀ / 2^j / 2) ∧
      Q.sector.Decay (D.s₀ / 2^j / 2) ∧ Q.Massive :=
  (Axis.select D.slabs D.generate D.uv.vanish hm).mono fun j h =>
    massive_of_band (D.contact j) h (D.volume j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}

/-- The row estimate is made before phase selection. Its norm must
dominate the insertion in the *same* selected vacuum phase. -/
theorem of_periodic (P : ∀ j, Axis.Periodic (V j) (t j))
    (dom : ∀ j, ‖D.K j‖ ≤ ‖V j‖) (hm : Axis.CutoffMean t) :
    ∃ j : ℕ, Q.sector.OpenGap (D.s₀ / 2^j / 2) ∧
      Q.sector.Decay (D.s₀ / 2^j / 2) ∧ Q.Massive :=
  (D.of_mean (Axis.cutoff_mean P dom hm)).exists

theorem obstruction (P : ∀ j, Axis.Periodic (V j) (t j))
    (dom : ∀ j, ‖D.K j‖ ≤ ‖V j‖) (hn : ¬ Q.Massive) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ a : ℕ in atTop,
      (n:ℝ) / 10^25 < ∑ j ∈ Finset.range n, t j (r,a) := by
  have h : ¬ Axis.CutoffMean t := by
    intro hm
    obtain ⟨_,_,_,hc⟩ := D.of_periodic P dom hm
    exact hn hc
  simpa only [Axis.CutoffMean,Filter.Frequently,not_not,not_le] using h

end Family
end YMMassGap.AxisContinuum

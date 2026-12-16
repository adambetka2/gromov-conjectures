module

public import ym_mass_gap.continuum_target.short_distance
public import ym_mass_gap.continuum_target.spectrum
public import ym_mass_gap.continuum_target.category

/-! Target statements for the Wightman route. The perturbative reference is
a parameter to the problem. No instance of `Theory` is claimed here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace YMMassGap.ContinuumTarget
variable {g : Gauge}

/-- One fixed theory, without any infrared gap assumption. -/
structure Theory (R : Reference g) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  sector : Sector H
  fields : Fields g sector
  stress : Stress fields
  trace_law : stress.TraceLaw
  ultraviolet : UVMatch R fields
  expansion : OPE R fields

attribute [instance] Theory.normed Theory.hilbert Theory.complete

variable {R : Reference g}

/-- A finite positive least upper bound of all excluded open energy intervals.
The lower spectral edge need not be an eigenvalue. -/
def Theory.Massive (Q : Theory R) : Prop :=
  (∃ Δ, Q.sector.OpenGap Δ) ∧
  ∃ m : ℝ, 0 < m ∧ IsLUB {a | Q.sector.OpenGap a} m

/-- Single group and prescribed perturbative scheme. -/
def YangMills4D (R : Reference g) : Prop := ∃ Q : Theory R, Q.Massive

/-- The gap may depend on the group. Requiring an actual presentation guards
against a vacuous universal statement if the presentation type is empty.
Any application must first supply and justify the YM reference family. -/
def AllGroups (tables : (g : Gauge) → Reference g) : Prop :=
  Nonempty Gauge ∧ ∀ g : Gauge, YangMills4D (tables g)

namespace Theory

theorem massive_iff (Q : Theory R) : Q.Massive ↔ ∃ Δ, Q.sector.HasGap Δ := by
  refine ⟨fun h => ?_,fun ⟨Δ,h⟩ => ⟨⟨Δ,Q.sector.gap_iff_open.mp h⟩,?_⟩⟩
  · obtain ⟨Δ,hΔ⟩ := h.1
    exact ⟨Δ,Q.sector.gap_iff_open.mpr hΔ⟩
  · simp_rw [← Q.sector.gap_iff_open]
    exact Q.fields.positive_finite_mass h

theorem massive_iff_decay (Q : Theory R) : Q.Massive ↔ ∃ Δ, Q.sector.Decay Δ := by
  simp_rw [Q.massive_iff,Q.sector.gap_iff_decay]

/-- At fixed continuum theory, the infrared task is to bound individual
centered field words, each on its own unbounded set of Euclidean times. -/
theorem massive_iff_words (Q : Theory R) :
    Q.Massive ↔ ∃ Δ : ℝ, 0 < Δ ∧ ∀ n B f,
      Q.sector.Sparse (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)) Δ := by
  simp_rw [Q.massive_iff,Q.fields.gap_iff_words]

/-- An alternative route to the infrared estimate. A continuous probe family
must be total on each open patch. The rate may now depend on the probe. -/
theorem massive_iff_nonmeagre (Q : Theory R) {E : Type*} [TopologicalSpace E]
    [BaireSpace E] [Nonempty E] {A : E → Q.H} (hA : Continuous A) (ht : LocallyTotal A) :
    Q.Massive ↔ ¬ IsMeagre {u | ∃ Δ : ℝ, 0 < Δ ∧
      Q.sector.Sparse (Q.sector.center (A u)) Δ} :=
  Q.massive_iff.trans (Q.sector.gap_iff_nonmeagre hA ht)

theorem of_gap (Q : Theory R) {Δ : ℝ} (h : Q.sector.HasGap Δ) : YangMills4D R :=
  ⟨Q,Q.massive_iff.mpr ⟨Δ,h⟩⟩

end Theory
end YMMassGap.ContinuumTarget

module

public import ym_mass_gap.continuum_target.target

/-!
A consistency check on the supplied perturbative reference. Even the
zeroth correlation is constrained. Quantifying over arbitrary tables in a
claimed existence theorem would include inconsistent choices.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace YMMassGap.ContinuumTarget
variable {g : Gauge} {R : Reference g}

/-- The empty field word is the identity operator and has vacuum mean one. -/
theorem Theory.empty_prediction (Q : Theory R) :
    (R.correlation 0 Fin.elim0 Fin.elim0).Matches g (fun _ => 1) := by
  have h := Q.ultraviolet 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  simpa [dimension, Fields.W, word, Fields.vacuum, inner_self_eq_norm_sq_to_K,
    Q.sector.unit] using h

/-- This series predicts a vanishing leading term at order zero. -/
def zeroPrediction : Series where
  power n := n
  ordered := fun _ _ h => Nat.cast_lt.mpr h
  unbounded := tendsto_natCast_atTop_atTop
  degree _ := 0
  coeff _ _ := 0

/-- Preserve all the output labels, Wilson coefficients and nonempty
correlations. Only the empty-word normalization changes. -/
def Reference.badNormalization (R : Reference g) : Reference g :=
  { R with correlation := fun n B f => if n = 0 then zeroPrediction else R.correlation n B f }

theorem Reference.no_bad_normalization (R : Reference g) :
    IsEmpty (Theory R.badNormalization) := by
  constructor
  intro Q
  have h := Q.empty_prediction 0
  have h' : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simp [Reference.badNormalization, Series.trunc, zeroPrediction] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

theorem Reference.no_universal_existence (R : Reference g) :
    ¬ ∀ A : Reference g, YangMills4D A := by
  intro h
  obtain ⟨Q,_⟩ := h R.badNormalization
  exact R.no_bad_normalization.false Q

end YMMassGap.ContinuumTarget

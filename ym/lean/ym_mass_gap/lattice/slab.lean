module

public import ym_mass_gap.lattice.slab.result
public import ym_mass_gap.lattice.slab.sharp

/-!
# One temporal refinement of four-dimensional SU(2) Wilson theory

The main statement is `YMMassGap.Slab.certificate`. The time blocking
acts directly on gauge fields. The matched observable is a normalized
connected spatial plaquette correlation at a single time separation.

See `Eliminate.sharp` for the size of the local discrepancy,
`Fit.strict_improvement` for the two-coupling fit,
`no_survival` for the obstruction throughout the original interval,
and `physical_limit` for a conditional criterion on a sequence of
different Osterwalder–Schrader systems.
-/

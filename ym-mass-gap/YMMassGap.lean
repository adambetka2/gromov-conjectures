module

public import YMMassGap.Defs
public import YMMassGap.Classical.AllPointsYM
public import YMMassGap.Classical.Blowup
public import YMMassGap.Classical.Instantons
public import YMMassGap.Classical.AsymptoticFreedom
public import YMMassGap.Quantum.OSReconstruction
public import YMMassGap.Quantum.SU2Harmonic
public import YMMassGap.Quantum.YM2D
public import YMMassGap.Lattice.Wilson4D
public import YMMassGap.Lattice.MassGapTransfer

@[expose] public section

/-!
# Yang–Mills geometry and transfer estimates

We study classical gauge constraints, a character model on a two-dimensional
cylinder and four-dimensional Wilson lattice expectations. The strong-coupling
result bounds the transfer form for `0 < β < 1 / 72` in lattice units.
The separate diagonal model calibrates its time step to a given decay rate.

The real-time-parameter OS structures impose positivity and the semigroup law.
Strong continuity at zero and a nonzero excitation require separate proofs.
`UniformRGCrossover4D` leaves the discrete systems free. The companion
`tools/ym-crossover/Crossover.lean` proves that existence of this data for
positive parameters is equivalent to the abstract decay estimate. Construction
of a nontrivial four-dimensional continuum Yang–Mills theory remains open here.
See `ym-mass-gap/README.md` for the precise scope of each module.
-/

end

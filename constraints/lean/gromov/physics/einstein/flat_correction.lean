module

public import gromov.physics.einstein.flat_correction.spaces
public import gromov.physics.einstein.flat_correction.operator
public import gromov.physics.einstein.flat_correction.projection
public import gromov.physics.einstein.flat_correction.statement
public import gromov.physics.einstein.flat_correction.spherical
public import gromov.physics.einstein.flat_correction.bogovskii_smooth
public import gromov.physics.einstein.flat_correction.kernel_fourier
public import gromov.physics.einstein.flat_correction.fourier_bound
public import gromov.physics.einstein.flat_correction.solver

/-!
# Flat Linearized Einstein Constraint Correction on the Euclidean Unit Ball

Entry point `Gromov.Physics.Einstein.FlatCorrection` for the bounded linear flat Einstein
constraint correction solver on the Euclidean unit ball `B ⊂ ℝ³`:

- `flat_correction/spaces.lean`: Euclidean unit ball `unitBall`, `Sym2Tensor`, `L2B`/`L2R3`,
  zero extension `zeroExt`, genuine weak derivatives, `H1Space`/`H2Space` with distinct
  inhomogeneous `‖·‖` and homogeneous `homNorm`, closed zero-boundary subspaces `H01`/`H02`,
  Poincaré inequalities, and density `denseRange_embedL2B`.
- `flat_correction/operator.lean`: exact flat evaluation of `Einstein.linEinstein I 0` and
  `Einstein.adjEinstein I 0`, trace reversal `traceRev` reducing to `doubleDiv` and `2 * symDiv`,
  weak operators `weakLinH`/`weakLinM`/`weakLin0`, global distributional pairing, 4 affine lapses +
  6 Killing shifts (`finrank = 4, 6, 10`), moment functionals, and range obstructions.
- `flat_correction/projection.lean`: explicit 10-mode idempotent projection `proj0 = (projH, projM)`
  built from 10 biorthogonal smooth dual bumps strictly supported inside `B(0, 1/2) ⊂ B`.
- `flat_correction/statement.lean`: exact target statements `IsWeakFlatKID`, `FlatCorrectionSolver`,
  and `FlatCorrectionTarget`.
- `flat_correction/spherical.lean` and `flat_correction/bogovskii_smooth.lean`: smooth compactly
  supported Bogovskii right inverses `bogH`, `bogM`, `smoothSolverH`, `smoothSolverM`, exact weak
  PDEs on `C_c^∞(B)`, and the weak `L²(B)` cokernel characterization `isWeakFlatKID_iff`.
- `flat_correction/kernel_fourier.lean` and `flat_correction/fourier_bound.lean`: 3D Fourier decay of
  singular angular-radial kernels and uniform `L² → Ḣ² × Ḣ¹` and `L² → H² × H¹` Fourier-slice
  bounds on `smoothSolverH` and `smoothSolverM`.
- `flat_correction/solver.lean`: continuous linear extension `S_H`, `S_M`, `S0`,
  `flatCorrectionSolver : FlatCorrectionSolver`, and `flatCorrectionTarget : FlatCorrectionTarget`.
-/

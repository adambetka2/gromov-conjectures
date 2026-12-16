module

public import Gromov.Physics.Einstein.FlatCorrection.Spaces
public import Gromov.Physics.Einstein.FlatCorrection.Operator
public import Gromov.Physics.Einstein.FlatCorrection.Projection
public import Gromov.Physics.Einstein.FlatCorrection.Statement
public import Gromov.Physics.Einstein.FlatCorrection.Spherical
public import Gromov.Physics.Einstein.FlatCorrection.BogovskiiSmooth
public import Gromov.Physics.Einstein.FlatCorrection.KernelFourier
public import Gromov.Physics.Einstein.FlatCorrection.FourierBound
public import Gromov.Physics.Einstein.FlatCorrection.Solver

/-!
# Flat Linearized Einstein Constraint Correction on the Euclidean Unit Ball

Entry point `Gromov.Physics.Einstein.FlatCorrection` for the bounded linear flat Einstein
constraint correction solver on the Euclidean unit ball `B ⊂ ℝ³`:

- `FlatCorrection/Spaces.lean`: Euclidean unit ball `unitBall`, `Sym2Tensor`, `L2B`/`L2R3`,
  zero extension `zeroExt`, genuine weak derivatives, `H1Space`/`H2Space` with distinct
  inhomogeneous `‖·‖` and homogeneous `homNorm`, closed zero-boundary subspaces `H01`/`H02`,
  Poincaré inequalities, and density `denseRange_embedL2B`.
- `FlatCorrection/Operator.lean`: exact flat evaluation of `Einstein.linEinstein I 0` and
  `Einstein.adjEinstein I 0`, trace reversal `traceRev` reducing to `doubleDiv` and `2 * symDiv`,
  weak operators `weakLinH`/`weakLinM`/`weakLin0`, global distributional pairing, 4 affine lapses +
  6 Killing shifts (`finrank = 4, 6, 10`), moment functionals, and range obstructions.
- `FlatCorrection/Projection.lean`: explicit 10-mode idempotent projection `proj0 = (projH, projM)`
  built from 10 biorthogonal smooth dual bumps strictly supported inside `B(0, 1/2) ⊂ B`.
- `FlatCorrection/Statement.lean`: exact target statements `IsWeakFlatKID`, `FlatCorrectionSolver`,
  and `FlatCorrectionTarget`.
- `FlatCorrection/Spherical.lean` and `FlatCorrection/BogovskiiSmooth.lean`: smooth compactly
  supported Bogovskii right inverses `bogH`, `bogM`, `smoothSolverH`, `smoothSolverM`, exact weak
  PDEs on `C_c^∞(B)`, and the weak `L²(B)` cokernel characterization `isWeakFlatKID_iff`.
- `FlatCorrection/KernelFourier.lean` and `FlatCorrection/FourierBound.lean`: 3D Fourier decay of
  singular angular-radial kernels and uniform `L² → Ḣ² × Ḣ¹` and `L² → H² × H¹` Fourier-slice
  bounds on `smoothSolverH` and `smoothSolverM`.
- `FlatCorrection/Solver.lean`: continuous linear extension `S_H`, `S_M`, `S0`,
  `flatCorrectionSolver : FlatCorrectionSolver`, and `flatCorrectionTarget : FlatCorrectionTarget`.
-/

module

public import Gromov.Physics.YangMills.WeakGauss.Defs
public import Gromov.Physics.YangMills.WeakGauss.Statement
public import Gromov.Physics.YangMills.WeakGauss.FlatSolver
public import Gromov.Physics.YangMills.WeakGauss.NearFlat

@[expose] public section

/-!
# Weak `su(2)` Yang–Mills Gauss Law and Near-Flat Restoration Cost

Top-level entry point for `Gromov.Physics.YangMills.WeakGauss`:
- `Defs`: `YM1Form`, `weakNegDiv`, `weakNegDivB`, `projCharge`, `IsWeakFlatGaussKernel`,
  `nearFlatConn`, `weakGauss`, `firstChargeMap`, and `gaussTaylorCoeff`.
- `Statement`: exact target propositions `FlatGaussTarget`, `FirstChargeRankThree`, and
  `NearFlatGaussCostTarget` (independently audited in `WeakGauss/StatementAudit.lean`).
- `FlatSolver`: bounded zero-extension negative-divergence solver `flatDivSolver` reusing
  `FlatCorrection.S_H`, weak adjoint kernel identification `isWeakFlatGaussKernel_iff`, both range
  inclusions `range_weakNegDivB_eq_zeroCharge`, and `flatGaussTarget`.
- `NearFlat`: rank-3 proof `firstChargeMap_rank_three`, exact right inverse `gaussRightInv`,
  two-scale `O(1)`/`O(1/|ε|)` upper bounds, universal `Ω(1/|ε|)` lower bounds in `H¹`, `L²`, `Ḣ¹`,
  `Gromov.Physics.Projected` classification at `k = 1`, and `nearFlatGaussCostTarget` (plus
  concrete instantiations `nearFlatGaussCostTarget_std` and `nearFlatGaussCostTarget_e12`).
-/

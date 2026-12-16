import gromov.curved.convergence
import gromov.curved.extension
import gromov.curved_nonlinear.analytic
import gromov.curved_nonlinear.eleven
import gromov.curved_nonlinear.next42
import gromov.local_decomp.spacetime_germ
import gromov.physics.antipodal
import gromov.physics.cost_law
import gromov.physics.curvature
import gromov.physics.defect
import gromov.physics.dilation
import gromov.physics.einstein.augmented
import gromov.physics.einstein.flat_correction
import gromov.physics.einstein.sharp_cost
import gromov.physics.exponents
import gromov.physics.fixed
import gromov.physics.frames
import gromov.physics.freedom
import gromov.physics.modes
import gromov.physics.moments
import gromov.physics.nonlinear_cost
import gromov.physics.observation
import gromov.physics.obstruction
import gromov.physics.prescribe
import gromov.physics.projected
import gromov.physics.scaling
import gromov.physics.sensors
import gromov.physics.shrinking
import gromov.physics.sobolev
import gromov.physics.transition
import gromov.physics.weak_constraint
import gromov.physics.yang_mills.prolonged
import gromov.physics.yang_mills.weak_gauss
import gromov.quantum
import higher_order_pde.higher_isometric.all_dimensions
import higher_order_pde.higher_isometric.all_points
import higher_order_pde.higher_isometric.axis
import higher_order_pde.waring.bounds
import higher_order_pde.waring.cone
import higher_order_pde.waring.exact_result
import ym_mass_gap
import ym_mass_gap.lattice.excitation
import ym_mass_gap.lattice.survival

/- Check that both proofs cover exactly the same operator and quantifier order. -/
set_option autoImplicit false
open HigherOrderPDE.HigherIsometric

example (n q : ℕ) : AllPoints.AllPointsOpenness2 n q = AllDimensions.AllPointsOpen n q := rfl
example : AllPoints.Target_general :=
  fun _ _ hn hq => AllDimensions.allPointsOpen_above hn hq
example : AllDimensions.AllPointsOpenAbove :=
  fun {_ _} hn hq => Axis.all_points hn hq

/- Check that the extensions apply to the existing targets in one environment. -/
open Gromov.Physics.YangMills
example : WeakGauss.FlatGaussTarget := WeakGauss.flatGaussTarget
example : WeakGauss.NearFlatGaussCostTarget WeakGauss.stdAxis1 WeakGauss.stdAxis2 :=
  WeakGauss.nearFlatGaussCostTarget_std
example : Prolonged.TargetNonlinearLocalized := Prolonged.targetNonlinearLocalized_proved
example : Prolonged.TargetReducibleObstruction := Prolonged.targetReducibleObstruction_proved

open YMMassGap YMMassGap.Excitation
example {β : ℝ} (h : 0 < β ∧ β < 1 / 72) : plaqExcitedVec β h ≠ 0 :=
  (wilson4D_plaq_excited_nonzero h).1
example {β : ℝ} (h : 0 < β ∧ β < 1 / 72) (hs : β < betaStar) :
    osTransfer (wilson4DInfiniteOS β h) (plaqExcitedVec β h) ≠ 0 :=
  (wilson4D_plaq_one_step_pos h hs).2

/- Apply the reduced inverse to the existing nonzero centered plaquette. -/
example {β : ℝ} (h : 0 < β ∧ β < 1 / 72) :
    ∃ y : OSHilbert (wilson4DInfiniteOS β h),
      y - osTransfer (wilson4DInfiniteOS β h) y = plaqExcitedVec β h ∧
      ‖y‖ ≤ (1 - 72 * β)⁻¹ * ‖plaqExcitedVec β h‖ := by
  obtain ⟨R, hR, hc⟩ := Gromov.Quantum.Transfer.wilson4D_inverse h
  exact ⟨R _, (hR.right _).trans
    (Gromov.Quantum.Transfer.center_eq (plaqExcitedVec_orth_vac h)),
    R.le_of_opNorm_le hc _⟩

open Gromov.Curved Gromov.CurvedNonlinear
example : ¬ Case42 11 67 → Conormal.Coisotropic.Persistent 11 67 :=
  Eleven.eleven_sixty_seven_persistent_only
example : Conormal.Dilation.Lift 11 67 → NonlinearCase42 11 67 :=
  Eleven.nonlinear_case42_11_67_of_dilation_lift

open Gromov.Targets Gromov.LocalDecomp
example : RegularPseudoFlatGerm 3 1 10 1 := SpacetimeGerm.spacetimeFlatGerm
example {g : R 4 → Mat 4} (hg : PseudoRiemannianAt (p := 3) (m := 1) g 0) :
    LocalPseudoEmbedding g 10 1 := SpacetimeGerm.spacetimeLocalEmbed hg

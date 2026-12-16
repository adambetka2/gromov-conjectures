import Gromov.Curved.Convergence
import Gromov.Curved.Extension
import Gromov.CurvedNonlinear.Analytic
import Gromov.CurvedNonlinear.Eleven
import Gromov.CurvedNonlinear.Next42
import Gromov.LocalDecomp.SpacetimeGerm
import Gromov.Physics.Antipodal
import Gromov.Physics.CostLaw
import Gromov.Physics.Curvature
import Gromov.Physics.Defect
import Gromov.Physics.Dilation
import Gromov.Physics.Einstein.Augmented
import Gromov.Physics.Einstein.FlatCorrection
import Gromov.Physics.Einstein.SharpCost
import Gromov.Physics.Exponents
import Gromov.Physics.Fixed
import Gromov.Physics.Frames
import Gromov.Physics.Freedom
import Gromov.Physics.Modes
import Gromov.Physics.Moments
import Gromov.Physics.NonlinearCost
import Gromov.Physics.Observation
import Gromov.Physics.Obstruction
import Gromov.Physics.Prescribe
import Gromov.Physics.Projected
import Gromov.Physics.Scaling
import Gromov.Physics.Sensors
import Gromov.Physics.Shrinking
import Gromov.Physics.Sobolev
import Gromov.Physics.Transition
import Gromov.Physics.WeakConstraint
import Gromov.Physics.YangMills.Prolonged
import Gromov.Physics.YangMills.WeakGauss
import HigherOrderPDE.HigherIsometric.AllDimensions
import HigherOrderPDE.HigherIsometric.AllPoints
import HigherOrderPDE.HigherIsometric.Axis
import HigherOrderPDE.Waring.Bounds
import HigherOrderPDE.Waring.Cone
import HigherOrderPDE.Waring.Exact
import YMMassGap
import YMMassGap.Lattice.Excitation
import YMMassGap.Lattice.Survival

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

open Gromov.Curved Gromov.CurvedNonlinear
example : ¬ Case42 11 67 → Conormal.Coisotropic.Persistent 11 67 :=
  Eleven.eleven_sixty_seven_persistent_only
example : Conormal.Dilation.Lift 11 67 → NonlinearCase42 11 67 :=
  Eleven.nonlinear_case42_11_67_of_dilation_lift

open Gromov.Targets Gromov.LocalDecomp
example : RegularPseudoFlatGerm 3 1 10 1 := SpacetimeGerm.spacetimeFlatGerm
example {g : R 4 → Mat 4} (hg : PseudoRiemannianAt (p := 3) (m := 1) g 0) :
    LocalPseudoEmbedding g 10 1 := SpacetimeGerm.spacetimeLocalEmbed hg

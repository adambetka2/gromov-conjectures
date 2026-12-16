import Gromov.Curved.Convergence
import Gromov.Curved.Extension
import Gromov.CurvedNonlinear.Analytic
import Gromov.CurvedNonlinear.Next42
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
import HigherOrderPDE.HigherIsometric.AllDimensions
import HigherOrderPDE.HigherIsometric.AllPoints
import HigherOrderPDE.HigherIsometric.Axis
import HigherOrderPDE.Waring.Bounds
import HigherOrderPDE.Waring.Cone
import HigherOrderPDE.Waring.Exact
import YMMassGap
import YMMassGap.Lattice.Survival

/- Check that both proofs cover exactly the same operator and quantifier order. -/
set_option autoImplicit false
open HigherOrderPDE.HigherIsometric

example (n q : ℕ) : AllPoints.AllPointsOpenness2 n q = AllDimensions.AllPointsOpen n q := rfl
example : AllPoints.Target_general :=
  fun _ _ hn hq => AllDimensions.allPointsOpen_above hn hq
example : AllDimensions.AllPointsOpenAbove :=
  fun {_ _} hn hq => Axis.all_points hn hq

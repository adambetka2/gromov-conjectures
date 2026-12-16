module

public import gromov.physics.defect.regular
public import gromov.physics.frames.system
public import gromov.physics.defect.mode0
public import gromov.physics.defect.mode1
public import gromov.physics.defect.mode2
public import gromov.physics.defect.mode3
public import gromov.physics.defect.mode4
public import gromov.physics.defect.mode5
public import gromov.physics.defect.mode6
public import gromov.physics.defect.mode7
public import gromov.physics.defect.mode8
public import gromov.physics.defect.mode9

@[expose] public section

/-! Each polynomial cancels every lower order term. The leading residue factors through its assigned weight. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Defect
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors Frames Obstruction


theorem cancels (k : Fin 10) : Cancels (Frames.frame k) := by
  fin_cases k
  · exact cancels0
  · exact cancels1
  · exact cancels2
  · exact cancels3
  · exact cancels4
  · exact cancels5
  · exact cancels6
  · exact cancels7
  · exact cancels8
  · exact cancels9

theorem weighted (k : Fin 10) : Weighted (Frames.frame k) k := by
  fin_cases k
  · exact weight_one regular0 (by intro; rfl)
  · exact weight_one regular1 (by intro; rfl)
  · exact weight_one regular2 (by intro; rfl)
  · exact weight_one regular3 (by intro; rfl)
  · exact weight_one regular4 (by intro; rfl)
  · exact weight_one regular5 (by intro; rfl)
  · exact weighted6
  · exact weighted7
  · exact weighted8
  · exact weighted9

end Gromov.Physics.Defect

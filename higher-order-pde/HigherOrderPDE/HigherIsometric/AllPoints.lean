module

public import HigherOrderPDE.HigherIsometric.AllPoints.Statement
public import HigherOrderPDE.HigherIsometric.AllPoints.Frame
public import HigherOrderPDE.HigherIsometric.AllPoints.Descent
public import HigherOrderPDE.HigherIsometric.AllPoints.Avoid
public import HigherOrderPDE.HigherIsometric.AllPoints.Theorem

@[expose] public section

/-!
Entry point `HigherOrderPDE.HigherIsometric.AllPoints` for all-points global strong Whitney
openness of the Gromov 73–74 (`l = 2`) higher isometric immersion operator
`Ψ₂(f) = (g(f), K⁺(f))`.

Main exported theorems (all proved with only `[propext, Classical.choice, Quot.sound]`):
- `HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_two_nine : AllPointsOpen29`
- `HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_above : AllPointsOpenAbove`
- `HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_two_nine : HasRegularCover 2 9`
- `HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_above`
- `HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_two_nine : IdealAvoids 2 9`
- `HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_above`
- `HigherOrderPDE.HigherIsometric.AllPoints.psi2_descent_impossible`
-/

end

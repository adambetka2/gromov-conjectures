import HigherOrderPDE.HigherIsometric.AllPoints

/-!
Independent theorem-type and axiom audit for `HigherOrderPDE.HigherIsometric.AllPoints`.
Prints exact types and `#print axioms` for every main root theorem; allowed axioms are
exclusively subsets of `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

#check @HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_two_nine
#check @HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_above
#check @HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_two_nine
#check @HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_above
#check @HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_two_nine
#check @HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_above
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion
#check @HigherOrderPDE.HigherIsometric.AllPoints.psi2_descent_impossible

#print axioms HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.allPointsOpen_above
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.hasRegularCover_above
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_two_nine
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.idealAvoids_above
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_exclusion
#print axioms HigherOrderPDE.HigherIsometric.AllPoints.psi2_descent_impossible

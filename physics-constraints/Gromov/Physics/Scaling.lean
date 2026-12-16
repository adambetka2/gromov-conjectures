module

public import Gromov.Physics.Scaling.Upper

/-!
For the Euclidean vacuum family, one linear solver per (t,r) has a common
O(r⁻⁴) bound on the whole target and O(r⁻³) on the annihilator of the ten flat
KIDs. These are upper bounds. The measured estimate separates the two terms.
See `Gromov.Physics.Scaling.fourth_power` and `measured_upper`.
-/

import gromov.quantum.local_sweep

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer Gromov.Quantum.LocalSweep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Q : W →L[ℝ] W} {Ω : W}

example (B : Block Q Ω) (N : ℕ) {L u v : W} {b w a : ℝ}
    (ha : 0 < a) (hu : ‖u‖^2 ≤ b) (hv : ‖v‖^2 ≤ b) (hc : ⟪u,v⟫ = w)
    (hl : ⟪L,u⟫ = b) (hr : ⟪L,v⟫ = b)
    (he : (N:ℝ) * (‖(2:ℝ)⁻¹ • (u+v)‖^2 -
      ⟪(2:ℝ)⁻¹ • (u+v), Q ((2:ℝ)⁻¹ • (u+v))⟫) ≤ a * ((b-w)/2)) :
    ‖L‖^2 - ⟪L,Q^[N] L⟫ ≤ (1+a) * (‖L‖^2-b) :=
  two_sided B N ha hu hv hc hl hr he

example {L V Z : W} {b w price : ℝ} (hb : ⟪L,V⟫ = b)
    (hv : ‖V‖^2 + (b-w)/2 ≤ b) (hp : 0 ≤ price) (hw : w ≤ b)
    (hc : ⟪Z,V⟫^2 ≤ price * ((b-w)/2)) :
    b ≤ ‖L-Z‖^2 + price :=
  local_correction hb hv hp hw hc

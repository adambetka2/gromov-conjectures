module

public import ym_mass_gap.thermal.periods
public import ym_mass_gap.self_rotor.cumulant

/-! Optional point of contact. The two routes must describe the same three readings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget
open YMMassGap.SelfRotor

namespace YMMassGap.Periods

/-- An alternative if each reading is identified via the force-window
estimates. No independent drop inequality for those windows is needed. -/
theorem of_windows {P : ℕ → Sample} (hs : Tendsto (fun n => (P n).size) atTop atTop)
    {a b c : ℝ}
    (h₀ : Matches (fun n => (P n).observed 0) a)
    (h₁ : Matches (fun n => (P n).observed 1) b)
    (h₂ : Matches (fun n => (P n).observed 2) c) :
    Linked (a-b) (b-c) :=
  of_observed hs (cumulant_limit h₀) (cumulant_limit h₁) (cumulant_limit h₂)

end YMMassGap.Periods

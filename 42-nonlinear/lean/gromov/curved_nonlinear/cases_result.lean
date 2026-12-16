module

public import gromov.curved_nonlinear.curved_lifting
public import gromov.curved.reorder.range
public import gromov.curved.layer.range
public import gromov.curved.background.periodic
public import gromov.curved.free_manifold

@[expose] public section

/-! Nonlinear curved-target local openness (`CurvedLocallyOpen`) and parametric short
homotopy lifting (`CurvedLifts`) across all proved Item 42 cases:
- `n ≤ 9` (including the threshold case `9 → 46`)
- all `Reorder.range42` ranges (`n ≤ 9 ∨ n ≤ 3(q-s)+5 ∨ (n ≤ 4(q-s)+3 ∧ n < 3(q-s+3))`)
- classical generic free range `q ≥ s + 2n`
- all `FiniteAlgebra`, `Generated`, and `FiniteMetric` metrics in every dimension `q > s(n)`
- explicit periodic conformal metrics in every dimension `q > s(n)`, including `10 → 56`
- compact-source specialization preserving the original `Generic ∧ Inverts` class `U₀`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets Gromov.Jets

namespace Gromov.CurvedNonlinear

variable {n q : ℕ}

/-- Nonlinear upgrade of any `Curved.Case42 n q`: yields a generic smooth open class `U`
satisfying simultaneous linearized inversion, nonlinear smooth local openness
(`CurvedLocallyOpen`), and parametric short homotopy lifting (`CurvedLifts`) for every
arbitrary-signature smooth pseudo-metric `h` on `(N^q, h)`. -/
def NonlinearCase42 (n q : ℕ) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N],
    ∀ h : Tensors q N, Curved.PseudoMetric h →
      ∃ U : Set (M → N),
        Curved.Generic n q U ∧ Curved.Inverts n h U ∧
        CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U

/-- Any `Curved.Case42 n q` upgrades immediately to `NonlinearCase42 n q`. -/
theorem case42_nonlinear (h42 : Curved.Case42 n q) : NonlinearCase42 n q := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U₀, hG, hI⟩ := h42 M N h hh
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Compact-source upgrade of `Curved.Case42 n q`: on a compact source manifold `M`,
`CurvedLocallyOpen` and `CurvedLifts` hold on the original `Generic ∧ Inverts` class `U₀`. -/
theorem case42_nonlinear_compact (h42 : Curved.Case42 n q)
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [Nonempty M] [CompactSpace M] [Nonempty N]
    [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} (hh : Curved.PseudoMetric h) :
    ∃ U₀ : Set (M → N),
      Curved.Generic n q U₀ ∧ Curved.Inverts n h U₀ ∧
      CurvedLocallyOpen n q h U₀ ∧ CurvedLifts n q h U₀ := by
  obtain ⟨U₀, hG, hI⟩ := h42 M N h hh
  exact ⟨U₀, hG, hI, curved_locally_open hh.1 hG hI, curved_lifts_compact hh.1 hG hI⟩

/-! ### 1. All proved dimension ranges (`n ≤ 9`, `Layer`, `Reorder`, `FreeMap`) -/

/-- Nonlinear curved local openness and parametric lifting for all `n ≤ 9` and `q > slots n`. -/
theorem curved_nonlinear_n_le_9 (hn : 0 < n) (hn9 : n ≤ 9) (hq : slots n < q) :
    NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Layer.range42 hn hq (Or.inl hn9))

/-- Nonlinear curved local openness and parametric lifting at the threshold `9 → 46`. -/
theorem curved_nonlinear_nine_forty_six : NonlinearCase42 9 46 :=
  case42_nonlinear Curved.Conormal.Layer.nine_forty_six

/-- Nonlinear curved local openness and parametric lifting across the entire `Reorder.range42`
region: `n ≤ 9 ∨ n ≤ 3(q - s) + 5 ∨ (n ≤ 4(q - s) + 3 ∧ n < 3(q - s + 3))`. -/
theorem curved_nonlinear_reorder (hn : 0 < n) (hq : slots n < q)
    (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5 ∨
      n ≤ 4 * (q - slots n) + 3 ∧ n < 3 * (q - slots n + 3)) :
    NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Reorder.range42 hn hq h)

/-- Explicit `Reorder` benchmark cases `15 → 123`, `19 → 194`, `23 → 281`. -/
theorem curved_nonlinear_fifteen_123 : NonlinearCase42 15 123 :=
  case42_nonlinear Curved.Conormal.Reorder.fifteen_123

theorem curved_nonlinear_nineteen_194 : NonlinearCase42 19 194 :=
  case42_nonlinear Curved.Conormal.Reorder.nineteen_194

theorem curved_nonlinear_twenty_three_281 : NonlinearCase42 23 281 :=
  case42_nonlinear Curved.Conormal.Reorder.twenty_three_281

/-- Nonlinear curved local openness and parametric lifting in the `Reorder.through_two` range
(`q ≥ slots n + 5` and `n < 3(q - slots n + 3)`). -/
theorem curved_nonlinear_through_two (hn : 0 < n) (hq : slots n + 5 ≤ q)
    (hu : n < 3 * (q - slots n + 3)) : NonlinearCase42 n q :=
  case42_nonlinear (Curved.Conormal.Reorder.through_two hn hq hu)

/-- Nonlinear curved local openness and parametric lifting in the classical free range
`q ≥ slots n + 2n`. -/
theorem curved_nonlinear_free (hn : 0 < n) (hq : slots n + 2 * n ≤ q) :
    NonlinearCase42 n q :=
  case42_nonlinear fun M N _ _ _ _ _ _ _ _ _ _ _ _ _h hh =>
    Curved.FreeMap.manifold hn hq M N hh

/-! ### 2. All `FiniteAlgebra` and `FiniteMetric` ambient metrics in every dimension `q > slots n` -/

/-- Nonlinear curved local openness and parametric lifting for ANY `FiniteAlgebra` ambient
pseudo-metric `(N^q, h)` in ANY dimension `q > slots n` (including `10 → 56` and all higher `n`). -/
theorem curved_nonlinear_finiteAlgebra
    (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (hn : 0 < n) (hq : slots n < q)
    {C₀ : Curved.Conormal.Background.Metrics q} {h : Tensors q N}
    (hh : Curved.PseudoMetric h)
    (hc : Curved.Conormal.Background.Covered C₀ h)
    (ha : Curved.Conormal.Background.FiniteAlgebra C₀) :
    ∃ U : Set (M → N),
      Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.manifold M hn hq hh hc ha
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for ANY `FiniteMetric` ambient
pseudo-metric on `R^q` in ANY dimension `q > slots n`. -/
theorem curved_nonlinear_finiteMetric
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q)
    {g : Tensors q (R q)} (hh : Curved.PseudoMetric g)
    (ha : Curved.Conormal.Background.FiniteMetric (g (Compare.std q))) :
    ∃ U : Set (M → R q),
      Curved.Generic n q U ∧ Curved.Inverts n g U ∧
      CurvedLocallyOpen n q g U ∧ CurvedLifts n q g U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.finite_metric M hn hq hh ha
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts hh.1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for the explicit periodic conformal
metric `(2 + sin y_j) δ` in every dimension `q > slots n`. -/
theorem curved_nonlinear_periodic
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q) (j : Fin q) :
    ∃ U : Set (M → R q),
      Curved.Generic n q U ∧
      Curved.Inverts n (Curved.Conormal.Background.Periodic.tensor j) U ∧
      CurvedLocallyOpen n q (Curved.Conormal.Background.Periodic.tensor j) U ∧
      CurvedLifts n q (Curved.Conormal.Background.Periodic.tensor j) U := by
  obtain ⟨U₀, hG, hI⟩ := Curved.Conormal.Background.Periodic.generic M hn hq j
  obtain ⟨U, _, hG', hI', hOpen, hLift⟩ :=
    curved_open_and_lifts_of_generic_inverts
      (Curved.Conormal.Background.Periodic.metric j).1 hG hI
  exact ⟨U, hG', hI', hOpen, hLift⟩

/-- Nonlinear curved local openness and parametric lifting for the periodic conformal metric
at the first open Gromov 42 dimension pair `10 → 56`. -/
theorem curved_nonlinear_ten_fifty_six_periodic
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 10) M] [IsManifold 𝓘(ℝ, R 10) ∞ M] :
    ∃ U : Set (M → R 56),
      Curved.Generic 10 56 U ∧
      Curved.Inverts 10 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U ∧
      CurvedLocallyOpen 10 56 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U ∧
      CurvedLifts 10 56 (Curved.Conormal.Background.Periodic.tensor (0 : Fin 56)) U :=
  curved_nonlinear_periodic M (by decide) (by decide) 0

end Gromov.CurvedNonlinear
end

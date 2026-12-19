module

public import ym_mass_gap.axis.periodic
public import ym_mass_gap.axis.spectrum
public import ym_mass_gap.axis.ultraviolet
public import ym_mass_gap.axis.walls
public import ym_mass_gap.axis.row

/-!
A conditional one-axis test for a supplied continuous OS system.
This module constructs neither a gauge theory nor its Ward identities.
No hypothesis about packet completeness or a detector edge is used.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Axis
universe v

/-- All lengths use the same OS theory. The physical energies are s₀/2^j.
K j represents the point insertion at the center of the corresponding slab.
The estimates in this file do not identify these inputs with Yang-Mills. -/
structure Family (S : ContinuousOSSystem) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  embed : OSContHilbert S →ₗᵢ[ℝ] H
  s₀ : ℝ
  U : ℕ → Descent.Channel (H →L[ℝ] H) 44
  K : ℕ → H →L[ℝ] H
  p : ℕ → H →L[ℝ] H
  h : ℕ → H →L[ℝ] H
  generate : ∀ j, (U j).Translation
  words : ∀ j, Local.{_,v} (U j) (embed (osContVac S)) (p j)
  boosts : ∀ j, Boost (U j) (p j) (h j)
  spectrum : ∀ j, Spectral S embed (s₀ / 2^j) (U j) (h j)
  slabs : ∀ j, Slabs (U j) K j
  uv : Ultraviolet (fun j => (slabs j).tail)

namespace Family

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : ContinuousOSSystem} (F : Family S H) {d : ℕ → ℝ} {z : ℕ → ℕ → ℝ}

/-- The scale is selected after the two estimates have been combined. -/
theorem of_mean (hm : SmallMean (fun j => ‖F.K j‖)) :
    ∃ᶠ j : ℕ in atTop,
      HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) :=
  (select F.slabs F.generate F.uv.vanish hm).mono fun j test =>
    (F.spectrum j).gap test (F.words j) (F.boosts j)

/-- Input on two signed rows, with endpoint costs and actual reflection
and spectral identities supplied by the theory. -/
theorem of_rows (R : ∀ j, Rows (F.K j) (z j)) (hd : ∀ j, 0 ≤ d j)
    (hz : ∀ j, ∃ᶠ n : ℕ in atTop, z j n ≤ d j ^ (4*n)) (hm : SmallMean d) :
    ∃ j : ℕ, HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) ∧
      OSContHasExpDecay S (F.s₀ / 2^j / 2) := by
  obtain ⟨j,hj⟩ := (F.of_mean (rows_mean R hd hz hm)).exists
  exact ⟨j,hj,(os_continuous_mass_gap_iff_exp_decay S _).mp hj⟩

/-- Gaplessness forces an eventual lower bound on every long prefix,
even if individual lengths have very small response. -/
theorem obstruction (h : ¬ ∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) / 10^25 < ∑ j ∈ Finset.range n, ‖F.K j‖ := by
  by_contra hn
  have hm : SmallMean (fun j => ‖F.K j‖) :=
    (not_eventually.mp hn).mono (fun _ he => le_of_not_gt he)
  obtain ⟨j,hj⟩ := (F.of_mean hm).exists
  exact h ⟨_,hj⟩

/-- A nonzero centered witness makes the supremum of admissible rates
finite. It also has positive correlation at every finite positive time. -/
theorem nontrivial (R : ∀ j, Rows (F.K j) (z j)) (hd : ∀ j, 0 ≤ d j)
    (hz : ∀ j, ∃ᶠ n : ℕ in atTop, z j n ≤ d j ^ (4*n)) (hm : SmallMean d)
    {x : OSContHilbert S} (hx : inner ℝ x (osContVac S) = 0) (hn : x ≠ 0) :
    (∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) ∧
    BddAbove {m | HasContinuousGap (osContSemigroup S) (osContVac S) m} ∧
    ∀ t : ℝ, 0 < t → 0 < inner ℝ x (osContSemigroup S t x) := by
  obtain ⟨j,hj,_⟩ := F.of_rows R hd hz hm
  exact ⟨⟨_,hj⟩, (F.spectrum j).bounded hx hn, fun _ ht => (F.spectrum j).survival hx hn ht.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : ℕ → E →L[ℝ] E} {t : ℕ → ℕ × ℕ → ℝ}

/-- The periodic transfer may act before phase selection. Its norm must
dominate that in the tested phase. This comparison is explicit. -/
theorem of_periodic (P : ∀ j, Periodic (V j) (t j)) (dom : ∀ j, ‖F.K j‖ ≤ ‖V j‖)
    (hm : CutoffMean t) :
    ∃ j : ℕ, HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) ∧
      OSContHasExpDecay S (F.s₀ / 2^j / 2) := by
  obtain ⟨j,hj⟩ := (F.of_mean (cutoff_mean P dom hm)).exists
  exact ⟨j,hj,(os_continuous_mass_gap_iff_exp_decay S _).mp hj⟩

/-- A gapless phase forces an eventual lower bound in the original order
of limits. Each mesh threshold may depend on the prefix and the period. -/
theorem periodic_obstruction (P : ∀ j, Periodic (V j) (t j))
    (dom : ∀ j, ‖F.K j‖ ≤ ‖V j‖)
    (h : ¬ ∃ m, HasContinuousGap (osContSemigroup S) (osContVac S) m) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      (n:ℝ) / 10^25 < ∑ j ∈ Finset.range n, t j (r,m) := by
  have hn : ¬ CutoffMean t := by
    intro hm
    obtain ⟨j,hj,_⟩ := F.of_periodic P dom hm
    exact h ⟨_,hj⟩
  simpa only [CutoffMean,Filter.Frequently,not_not,not_le] using hn

end Family
end YMMassGap.Axis

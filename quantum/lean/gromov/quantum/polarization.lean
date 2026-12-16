module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.Linarith

/-!
# Scalar pressure comparison by copying one coordinate direction

The six entries are the colors on 12, 13, 14, 23, 24, 34 in that order.
For a pair ij, copying i to j replaces the two colors jk for k outside
the pair by ik. The shared edge ij and the edge opposite it are unchanged.

The proof is finite even if the available colors form an infinite set.
It requires the copying inequalities on all tuples drawn from the initial
six colors. There is no measure, symmetry of p or group action assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Polarization

abbrev Six (α : Type*) := α × α × α × α × α × α

variable {α β : Type*}

def mono (a : α) : Six α := (a,a,a,a,a,a)

/-- On each line the first term copies the lower numbered vertex onto
the higher and the second term copies in the reverse direction. -/
structure Polarized (p : Six α → ℝ) : Prop where
  h12 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,b,c,f) + p (a,d,e,d,e,f)) / 2
  h13 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,a,e,c) + p (d,b,f,d,e,f)) / 2
  h14 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,c,d,a,b) + p (e,f,c,d,e,f)) / 2
  h23 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,a,c,d,e,e) + p (b,b,c,d,f,f)) / 2
  h24 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,a,d,e,d) + p (c,b,c,f,e,f)) / 2
  h34 : ∀ a b c d e f,
    p (a,b,c,d,e,f) ≤ (p (a,b,b,d,d,f) + p (a,c,c,e,e,f)) / 2

def mean (p : Six α → ℝ) : Six α → ℝ
  | (a,b,c,d,e,f) =>
    (p (mono a) + p (mono b) + p (mono c) + p (mono d) + p (mono e) + p (mono f)) / 6

def deficit (p : Six α → ℝ) (x : Six α) : ℝ := p x - mean p x

def relabel (g : β → α) : Six β → Six α
  | (a,b,c,d,e,f) => (g a,g b,g c,g d,g e,g f)

variable {p : Six α → ℝ}

theorem Polarized.relabeling (h : Polarized p) (g : β → α) :
    Polarized (fun x => p (relabel g x)) :=
  ⟨fun _ _ _ _ _ _ => h.h12 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h13 _ _ _ _ _ _,
   fun _ _ _ _ _ _ => h.h14 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h23 _ _ _ _ _ _,
   fun _ _ _ _ _ _ => h.h24 _ _ _ _ _ _, fun _ _ _ _ _ _ => h.h34 _ _ _ _ _ _⟩

/-- Each original color occurs twice across the two children. -/
theorem Polarized.subtract (h : Polarized p) : Polarized (deficit p) := by
  constructor <;> intro a b c d e f <;> simp only [deficit,mean]
  · linarith only [h.h12 a b c d e f]
  · linarith only [h.h13 a b c d e f]
  · linarith only [h.h14 a b c d e f]
  · linarith only [h.h23 a b c d e f]
  · linarith only [h.h24 a b c d e f]
  · linarith only [h.h34 a b c d e f]

/-- At a maximum, averaging cannot decrease either child. Copying
1 to 3, 2 to 3, 1 to 4, 2 to 4 spreads the 12 color to every edge. -/
theorem consensus (h : Polarized p) (a b c d e f : α)
    (hmax : ∀ x, p x ≤ p (a,b,c,d,e,f)) :
    p (a,b,c,d,e,f) = p (mono a) := by
  let m := p (a,b,c,d,e,f)
  have step {u v w : Six α} (hu : p u = m) (hav : p u ≤ (p v + p w)/2) :
      p v = m := by
    exact le_antisymm (hmax v) (by unfold m at *; linarith only [hu,hav,hmax w])
  have s₁ := step (u := (a,b,c,d,e,f)) rfl (h.h13 a b c d e f)
  have s₂ := step s₁ (h.h23 a b c a e c)
  have s₃ := step s₂ (h.h14 a a c a e e)
  exact (step s₃ (h.h24 a a c a a a)).symm

theorem finite_comparison [Finite α] (h : Polarized p) (x : Six α) :
    p x ≤ mean p x := by
  have : Nonempty (Six α) := ⟨x⟩
  obtain ⟨⟨a,b,c,d,e,f⟩,hm⟩ := Finite.exists_max (deficit p)
  have hc := consensus h.subtract a b c d e f hm
  have hz : deficit p (mono a) = 0 := by
    simp only [deficit,mean,mono]
    ring
  exact sub_nonpos.mp ((hm x).trans_eq (hc.trans hz))

/-- Local version. The six colors may repeat. The inequalities only
have to hold on the finite palette specified by g. -/
theorem palette (p : Six α → ℝ) (g : Fin 6 → α)
    (h : Polarized (fun x => p (relabel g x))) :
    p (g 0,g 1,g 2,g 3,g 4,g 5) ≤
      (p (mono (g 0)) + p (mono (g 1)) + p (mono (g 2)) +
       p (mono (g 3)) + p (mono (g 4)) + p (mono (g 5))) / 6 :=
  finite_comparison h (0,1,2,3,4,5)

/-- The diagonal average bounds the pressure at every assignment. -/
theorem comparison (h : Polarized p) (x : Six α) : p x ≤ mean p x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  let g : Fin 6 → α := ![a,b,c,d,e,f]
  exact palette p g (h.relabeling g)

/-- Expanded form with no edge indexing implicit in the conclusion. -/
theorem pressure (h : Polarized p) (a b c d e f : α) :
    p (a,b,c,d,e,f) ≤
      (p (a,a,a,a,a,a) + p (b,b,b,b,b,b) + p (c,c,c,c,c,c) +
       p (d,d,d,d,d,d) + p (e,e,e,e,e,e) + p (f,f,f,f,f,f)) / 6 :=
  comparison h _

end Gromov.Quantum.Polarization

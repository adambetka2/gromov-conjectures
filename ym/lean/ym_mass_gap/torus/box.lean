module

public import ym_mass_gap.torus.grid
public import ym_mass_gap.rigidity_step.wilson

/-!
# One box controls every larger box, for every compact gauge group

The rectangular four-torus with links in a compact group G. We prove the
three finite identities which the thermal argument needed as hypotheses,
exchange of time with each spatial axis, gluing of slabs and reversal. The
conclusion therefore refers to the Haar integrals themselves. The link law
need only be invariant under inversion and have full support. There is no
smallness condition on the coupling.

The single remaining input is the number in `Test`, a comparison of two
partition functions at one coupling. Nothing here estimates it.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

abbrev Sites (a b c t : ℕ) := Fin a × Fin b × Fin c × Fin t
abbrev Cube (a b c : ℕ) := Fin a × Fin b × Fin c

/-- The four periodic unit shifts. Direction 3 is the last coordinate. -/
def shift (a b c t : ℕ) : Fin 4 → Sites a b c t → Sites a b c t :=
  ![fun p => (finRotate a p.1,p.2.1,p.2.2.1,p.2.2.2),
    fun p => (p.1,finRotate b p.2.1,p.2.2.1,p.2.2.2),
    fun p => (p.1,p.2.1,finRotate c p.2.2.1,p.2.2.2),
    fun p => (p.1,p.2.1,p.2.2.1,finRotate t p.2.2.2)]

def shift₃ (a b c : ℕ) : Fin 3 → Cube a b c → Cube a b c :=
  ![fun p => (finRotate a p.1,p.2.1,p.2.2),
    fun p => (p.1,finRotate b p.2.1,p.2.2),
    fun p => (p.1,p.2.1,finRotate c p.2.2)]

variable {G : Type} [Group G] [TopologicalSpace G]

section Exchange
variable [MeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

/-- The partition function on the torus with sides a, b, c, t in links. -/
def torus (ν : Measure G) (a b c t : ℕ) : ℝ := part A ν (shift a b c t)

theorem exchange_x (a b c t : ℕ) : torus A ν a b c t = torus A ν t b c a :=
  part_congr A
    (⟨fun p => (p.2.2.2,p.2.1,p.2.2.1,p.1),fun p => (p.2.2.2,p.2.1,p.2.2.1,p.1),
      fun _ => rfl,fun _ => rfl⟩ : Sites a b c t ≃ Sites t b c a)
    (Equiv.swap 0 3) (by intro i p; fin_cases i <;> rfl)

theorem exchange_y (a b c t : ℕ) : torus A ν a b c t = torus A ν a t c b :=
  part_congr A
    (⟨fun p => (p.1,p.2.2.2,p.2.2.1,p.2.1),fun p => (p.1,p.2.2.2,p.2.2.1,p.2.1),
      fun _ => rfl,fun _ => rfl⟩ : Sites a b c t ≃ Sites a t c b)
    (Equiv.swap 1 3) (by intro i p; fin_cases i <;> rfl)

theorem exchange_z (a b c t : ℕ) : torus A ν a b c t = torus A ν a b t c :=
  part_congr A
    (⟨fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1),fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1),
      fun _ => rfl,fun _ => rfl⟩ : Sites a b c t ≃ Sites a b t c)
    (Equiv.swap 2 3) (by intro i p; fin_cases i <;> rfl)

/-- Three spatial directions and time. -/
def directions : Fin 4 ≃ Fin 3 ⊕ Unit where
  toFun := ![.inl 0,.inl 1,.inl 2,.inr ()]
  invFun := Sum.elim ![0,1,2] fun _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by
    rcases i with i|⟨⟩
    · fin_cases i <;> rfl
    · rfl

theorem torus_cyl (a b c t : ℕ) : torus A ν a b c t = part A ν (cyl (shift₃ a b c) t) :=
  part_congr A
    (⟨fun p => ((p.1,p.2.1,p.2.2.1),p.2.2.2),fun q => (q.1.1,q.1.2.1,q.1.2.2,q.2),
      fun _ => rfl,fun _ => rfl⟩ : Sites a b c t ≃ Cube a b c × Fin t)
    directions (by intro i p; fin_cases i <;> rfl)

end Exchange

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)

/-- The t-step transfer kernel on a spatial grid. -/
def slab (ν : Measure G) {V : Type} [Fintype V] (s : Fin 3 → V → V) (t : ℕ) :
    Slice G V → Slice G V → ℝ :=
  chain (links ν (V × Fin 3)) (kern A s ν) t

theorem slab_gluing {V : Type} [Fintype V] (s : Fin 3 → V → V) :
    Gluing (links ν (V × Fin 3)) (slab A ν s) :=
  gluing (kern_cont A s) (kern_pos A s) (kern_sym A s)

omit [ν.IsOpenPosMeasure] in
/-- The doubled time circle is the square integral of one slab kernel. -/
theorem part_hs {V : Type} [Fintype V] (s : Fin 3 → V → V) {t : ℕ} (ht : 0 < t) :
    part A ν (cyl s (2*t)) = hs (links ν (V × Fin 3)) (slab A ν s t) :=
  (part_circle A s (2*t)).trans (circle_hs (kern_cont A s) (kern_sym A s) ht)

/-- Log partition functions on all tori with even sides. Every entry is
in units of two links, with the one plaquette energy A throughout. -/
def table (ν : Measure G) : Table :=
  fun a b c t => log (torus A ν (2*a) (2*b) (2*c) (2*t))

omit [ν.IsOpenPosMeasure] in
theorem table_hs (a b c : ℕ) {t : ℕ} (ht : 0 < t) :
    table A ν a b c t = log (hs (links ν (Cube (2*a) (2*b) (2*c) × Fin 3))
      (slab A ν (shift₃ (2*a) (2*b) (2*c)) t)) := by
  unfold table
  rw [torus_cyl,part_hs A _ ht]

/-- Every hypothesis on rectangular tori is now a theorem. -/
theorem rectangles : Rectangles (table A ν) where
  repr a b c _ _ _ := ⟨{
    Y := Slice G (Cube (2*a) (2*b) (2*c))
    m := links ν _
    F := slab A ν (shift₃ (2*a) (2*b) (2*c))
    join := slab_gluing A _
    eq := fun t ht => table_hs A a b c (by omega) }⟩
  x a b c t _ _ _ _ := congrArg log (exchange_x A _ _ _ _)
  y a b c t _ _ _ _ := congrArg log (exchange_y A _ _ _ _)
  z a b c t _ _ _ _ := congrArg log (exchange_z A _ _ _ _)

/-- **One box suffices.** If the two-box comparison holds at one block
length t, then on every larger even cube the transfer across that block
contracts every boundary state orthogonal to the vacuum by 98/125, at every
later step. The coupling and the gauge group are arbitrary. -/
theorem one_box {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (test : Test (table A ν) t) :
    ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
      ∀ u, Continuous u → dot (links ν _) w u = 0 →
        Growth (signal (links ν _) (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain :=
  all_steps (slab_gluing A _) (rectangles A) ht hn test
    fun _ hs => table_hs A n n n (by omega)

end YMMassGap.Torus

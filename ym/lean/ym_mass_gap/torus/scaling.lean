module

public import ym_mass_gap.torus.limit

/-!
# Where the infrared problem sits after the one-box theorem

Follow one box of fixed physical size while the mesh is halved. Suppose its
two-box number changes by at most ε k at step k. These comparisons concern a
fixed finite volume. If the changes have a finite total and the number at
the first mesh lies below 1/1000 by more than that total, every later mesh
has a gap on every larger volume with one physical rate. The first number is
a single ratio of integrals over finitely many copies of the gauge group.

No infinite volume, late time or family of probes enters either input. We
do not prove the comparison and do not evaluate the first number.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

/-- The number read on the two boxes (6t)³×2t and (6t)³×4t, in links. -/
def number (A : Action G) (ν : Measure G) (t : ℕ) : ℝ := ThermalBridge.defect (table A ν) t

/-- The same physical box on successively halved meshes. Step k uses the
energy A k and the block length 2^k t. -/
structure Refinement (ν : Measure G) where
  A : ℕ → Action G
  t : ℕ
  ht : 3 ≤ t
  ε : ℕ → ℝ
  compare : ∀ k, number (A (k+1)) ν (2^(k+1)*t) ≤ number (A k) ν (2^k*t) + ε k
  budget : ∀ m, number (A 0) ν t + ∑ k ∈ Finset.range m, ε k ≤ 1/1000

namespace Refinement
variable (R : Refinement ν)

theorem number_le (k : ℕ) :
    number (R.A k) ν (2^k*R.t) ≤ number (R.A 0) ν R.t + ∑ j ∈ Finset.range k, R.ε j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith only [R.compare k, ih]

theorem test (k : ℕ) : Test (table (R.A k) ν) (2^k*R.t) :=
  (R.number_le k).trans (R.budget k)

theorem long (k : ℕ) : 3 ≤ 2^k*R.t :=
  R.ht.trans (Nat.le_mul_of_pos_left _ (by positivity))

variable [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- The regulated theories obtained by halving the mesh a₀ each time. -/
def cutoff (a : ℝ) (ha : 0 < a) (n : ℕ → ℕ) (hn : ∀ k, 3*(2^k*R.t) ≤ n k) (k : ℕ) : Cutoff ν where
  A := R.A k
  t := 2^k*R.t
  n := n k
  a := a/2^k
  ha := by positivity
  ht := R.long k
  hn := hn k
  test := R.test k

/-- The physical duration of the test block never changes. -/
theorem duration (a : ℝ) (ha : 0 < a) (n : ℕ → ℕ) (hn : ∀ k, 3*(2^k*R.t) ≤ n k) (k : ℕ) :
    (R.cutoff a ha n hn k).a * (2*(R.cutoff a ha n hn k).t) = 2*a*R.t := by
  change a/2^k * (2*((2^k*R.t : ℕ) : ℝ)) = _
  push_cast
  field_simp

/-- **Every mesh, every larger volume, one physical rate.** -/
theorem all_meshes (k n : ℕ) (hn : 3*(2^k*R.t) ≤ n) :
    ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab (R.A k) ν (shift₃ (2*n) (2*n) (2*n)) (2*(2^k*R.t))) w L ∧
      ∀ u, Continuous u → dot (links ν _) w u = 0 →
        Growth (signal (links ν _)
          (slab (R.A k) ν (shift₃ (2*n) (2*n) (2*n)) (2*(2^k*R.t))) L u) gain :=
  one_box (R.A k) (R.long k) hn (R.test k)

end Refinement

/-- A limit of the number strictly below 1/1000 is enough. Convergence at
one fixed physical size replaces the sum of the steps. -/
theorem tests_of_limit {A : ℕ → Action G} {t : ℕ → ℕ} {L : ℝ}
    (h : Tendsto (fun k => number (A k) ν (t k)) atTop (𝓝 L)) (small : L < 1/1000) :
    ∀ᶠ k in atTop, Test (table (A k) ν) (t k) :=
  (h.eventually (gt_mem_nhds small)).mono fun _ hk => hk.le

/-- With an explicit error e for the remaining refinements, the limit is
certified by a value at any single mesh k. -/
theorem certified {A : ℕ → Action G} {t : ℕ → ℕ} {L e : ℝ} {k : ℕ}
    (error : |number (A k) ν (t k) - L| ≤ e) (value : number (A k) ν (t k) + e < 1/1000) :
    L < 1/1000 := by
  have := (abs_le.mp error).1
  linarith only [this,value]

end YMMassGap.Torus

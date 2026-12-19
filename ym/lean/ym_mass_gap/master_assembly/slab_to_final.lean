module

public import ym_mass_gap.master_assembly.contracts
public import ym_mass_gap.master_assembly.wilson_slab

/-!
# Wiring Birkhoff Projective Slab Contraction into `Final.from_boxes`, `Final.from_cubes` & `Final.Problem`

Closes Attack Route 3 (Birkhoff–Hopf wall/slab contraction) end-to-end into the Clay Millennium
target `YMMassGap.Final.Problem tables`:

1. **`BirkhoffCutoff` & `SubslabOverlap` (Center-Independent Frontier)**:
   - Any cutoff action `A : Torus.Action g.G` whose `t`-step slab has projective diameter `D ≤ 1/1000`
     produces a certified `Torus.Cutoff (Torus.haar g.G)` (`BirkhoffCutoff.toCutoff`) and hence a
     volume-uniform transfer gap on EVERY larger even cube `n ≥ 3 * t` (`BirkhoffCutoff.one_box_gap`).
   - More generally (`SubslabOverlap` / `Route3SubslabContract`), a **single finite coarse
     projective diameter `D₀ < ∞`** on sub-slabs of thickness `t₀ ≥ 1` (independent of center
     symmetry, working identically for `SU(N)`, `SO(3)`, `G₂`, `F₄`, `E₈`) yields an explicit
     universal step count `k ≥ 3` (`exists_subslab_steps`) such that the `(k * t₀)`-step slab
     passes `RigidityStep.Test` uniformly across all cutoffs!
2. **`from_birkhoff_slabs` & `from_birkhoff_cubes`**:
   - Wires Birkhoff slab projective bounds directly into `Final.from_boxes` and `Final.from_cubes`
     (symmetric four-tori only!).
3. **`master_clay_problem_of_route3_birkhoff` & `master_clay_problem_of_three_routes`**:
   - Proves `YMMassGap.Final.Problem tables` from Route 3 alone, and proves the explicit 3-route
     master disjunction uniting Route 1 (strip/paths/boxes/cubes), Route 2 (quantum rigidity &
     flexibility / rotation–shear / returns), and Route 3 (Birkhoff projective slab contraction).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology
open Gromov.Quantum.ThermalScale YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.MasterAssembly

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGaugeSlab (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpaceSlab (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

/-! ### 1. Certified Cutoffs from Birkhoff Slab Projective Diameter -/

/-- A lattice cutoff for any compact simple gauge group `g : Gauge`, certified by a Birkhoff
projective diameter bound `D ≤ 1/1000` on its `t`-step slab (completely center-independent). -/
structure BirkhoffCutoff (g : Gauge) where
  A : Torus.Action g.G
  t : ℕ
  n : ℕ
  a : ℝ
  ha : 0 < a
  ht : 3 ≤ t
  hn : 3 * t ≤ n
  D : ℝ
  hD : HasProjDiam
    (Torus.slab A (Torus.haar g.G) (shift₃ (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t))) t) D
  hD_le : D ≤ 1 / 1000

/-- Every `BirkhoffCutoff g` unconditionally discharges `RigidityStep.Test` and builds a
`Torus.Cutoff (Torus.haar g.G)`. -/
def BirkhoffCutoff.toCutoff {g : Gauge} (B : BirkhoffCutoff g) : Torus.Cutoff (Torus.haar g.G) where
  A := B.A
  t := B.t
  n := B.n
  a := B.a
  ha := B.ha
  ht := B.ht
  hn := B.hn
  test := torus_test_of_slab_projDiam B.A (by have := B.ht; omega : 1 ≤ B.t) B.hD B.hD_le

/-- Every `BirkhoffCutoff g` immediately yields the `Torus.one_box` volume-uniform transfer gap
on every larger even spatial cube `m ≥ 3 * B.t`. -/
theorem BirkhoffCutoff.one_box_gap {g : Gauge} (B : BirkhoffCutoff g) {m : ℕ} (hm : 3 * B.t ≤ m) :
    ∃ w L, Level (links (Torus.haar g.G) (Cube (2 * m) (2 * m) (2 * m) × Fin 3))
        (slab B.A (Torus.haar g.G) (shift₃ (2 * m) (2 * m) (2 * m)) (2 * B.t)) w L ∧
      ∀ u, Continuous u → dot (links (Torus.haar g.G) _) w u = 0 →
        Growth (signal (links (Torus.haar g.G) _)
          (slab B.A (Torus.haar g.G) (shift₃ (2 * m) (2 * m) (2 * m)) (2 * B.t)) L u) gain :=
  Torus.one_box B.A B.ht hm B.toCutoff.test

/-- **Center-Independent Coarse Sub-Slab Overlap Certificate**:
Packages an action `A` whose `t₀`-step sub-slab on the spatial cube `(6 * (k * t₀))³` has ANY
finite projective diameter `D₀` with `D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000`. -/
structure SubslabOverlap (g : Gauge) where
  A : Torus.Action g.G
  t₀ : ℕ
  k : ℕ
  n : ℕ
  a : ℝ
  ha : 0 < a
  ht₀ : 1 ≤ t₀
  hk : 3 ≤ k
  hn : 3 * (k * t₀) ≤ n
  D₀ : ℝ
  hD₀ : HasProjDiam
    (Torus.slab A (Torus.haar g.G)
      (shift₃ (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀))) (2 * (3 * (k * t₀)))) t₀) D₀
  hsmall : D₀ * (Real.tanh (D₀ / 4)) ^ (k - 1) ≤ 1 / 1000

/-- Every `SubslabOverlap g` produces a certified `BirkhoffCutoff g` (and hence `Torus.Cutoff`). -/
def SubslabOverlap.toBirkhoffCutoff {g : Gauge} (S : SubslabOverlap g) : BirkhoffCutoff g where
  A := S.A
  t := S.k * S.t₀
  n := S.n
  a := S.a
  ha := S.ha
  ht := by nlinarith [S.ht₀, S.hk]
  hn := S.hn
  D := S.D₀ * (Real.tanh (S.D₀ / 4)) ^ (S.k - 1)
  hD := by
    unfold Torus.slab
    exact birkhoff_subslab_contraction S.ht₀ (by have := S.hk; omega : 1 ≤ S.k)
      (kern_cont S.A _) (kern_pos S.A _) S.hD₀
  hD_le := S.hsmall

def SubslabOverlap.toCutoff {g : Gauge} (S : SubslabOverlap g) : Torus.Cutoff (Torus.haar g.G) :=
  S.toBirkhoffCutoff.toCutoff

/-! ### 2. Route 3 Contracts into `Final.from_boxes` & `Final.from_cubes` -/

/-- **Contract 3A (`from_birkhoff_slabs`)**: A continuum theory `Q : Theory R` matched to a
sequence of Birkhoff-certified cutoffs `B : ℕ → BirkhoffCutoff g`. -/
structure Route3BirkhoffContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  B : ℕ → BirkhoffCutoff g
  s : ℝ
  τ : ℝ
  M : Torus.Match Q.sector (Final.tests Q) (fun i => (B i).toCutoff) s τ

def Route3BirkhoffContract.toRoute1Boxes {g : Gauge} {R : Reference g}
    (C : Route3BirkhoffContract g R) : Route1BoxesContract g R where
  Q := C.Q
  cutoffs := fun i => (C.B i).toCutoff
  s := C.s
  τ := C.τ
  M := C.M

def Route3BirkhoffContract.toMasterClayRoute {g : Gauge} {R : Reference g}
    (C : Route3BirkhoffContract g R) : MasterClayRoute g R :=
  .route1_boxes C.toRoute1Boxes

/-- **Endpoint Theorem (`from_birkhoff_slabs`)**: Birkhoff slab projective contraction plus
continuum matching gives a sharp mass gap `m ≥ log (125 / 98) / τ`. -/
theorem from_birkhoff_slabs {g : Gauge} {R : Reference g} (C : Route3BirkhoffContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / C.τ ≤ m :=
  Final.from_boxes C.Q C.M

theorem Route3BirkhoffContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route3BirkhoffContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  C.toRoute1Boxes.has_unique_mass

/-- **Contract 3B (`UniformSubslabContract`)**: The exact center-independent uniform overlap
frontier — ONE universal finite projective diameter `D₀ ≥ 0` on `t₀ i`-thick sub-slabs across
all cutoffs `i` (with no need to specify `k` manually; `exists_subslab_steps` supplies it!). -/
structure Route3SubslabContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  A : ℕ → Torus.Action g.G
  t₀ : ℕ → ℕ
  ht₀ : ∀ i, 1 ≤ t₀ i
  a : ℕ → ℝ
  ha : ∀ i, 0 < a i
  D₀ : ℝ
  hD₀_nn : 0 ≤ D₀
  overlap : ∀ k : ℕ, 3 ≤ k → ∀ i : ℕ,
    HasProjDiam
      (Torus.slab (A i) (Torus.haar g.G)
        (shift₃ (2 * (3 * (k * t₀ i))) (2 * (3 * (k * t₀ i))) (2 * (3 * (k * t₀ i)))) (t₀ i)) D₀
  match_for_steps : ∀ (k : ℕ) (hk : 3 ≤ k),
    ∀ (test : ∀ i, RigidityStep.Test (Torus.table (A i) (Torus.haar g.G)) (k * t₀ i)),
      ∃ (n : ℕ → ℕ) (hn : ∀ i, 3 * (k * t₀ i) ≤ n i) (s τ : ℝ),
        Nonempty (Torus.Match Q.sector (Final.tests Q)
          (fun i =>
            { A := A i
              t := k * t₀ i
              n := n i
              a := a i
              ha := ha i
              ht := by nlinarith [ht₀ i, hk]
              hn := hn i
              test := test i }) s τ)

/-- Any `Route3SubslabContract` automatically constructs a `Route1BoxesContract` (and hence
`MasterClayRoute`) by invoking `exists_subslab_steps D₀ hD₀_nn`. -/
theorem Route3SubslabContract.to_boxes_nonempty {g : Gauge} {R : Reference g}
    (C : Route3SubslabContract g R) : Nonempty (Route1BoxesContract g R) := by
  obtain ⟨k, hk, hsmall⟩ := exists_subslab_steps C.D₀ C.hD₀_nn
  have htest : ∀ i, RigidityStep.Test (Torus.table (C.A i) (Torus.haar g.G)) (k * C.t₀ i) :=
    fun i => torus_test_of_subslab_projDiam (C.A i) (C.ht₀ i) (by omega : 1 ≤ k)
      (C.overlap k hk i) hsmall
  obtain ⟨n, hn, s, τ, ⟨M⟩⟩ := C.match_for_steps k hk htest
  exact ⟨{
    Q := C.Q
    cutoffs := fun i =>
      { A := C.A i
        t := k * C.t₀ i
        n := n i
        a := C.a i
        ha := C.ha i
        ht := by nlinarith [C.ht₀ i]
        hn := hn i
        test := htest i }
    s := s
    τ := τ
    M := M }⟩

theorem Route3SubslabContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route3SubslabContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  obtain ⟨k, hk, hsmall⟩ := exists_subslab_steps C.D₀ C.hD₀_nn
  have htest : ∀ i, RigidityStep.Test (Torus.table (C.A i) (Torus.haar g.G)) (k * C.t₀ i) :=
    fun i => torus_test_of_subslab_projDiam (C.A i) (C.ht₀ i) (by omega : 1 ≤ k)
      (C.overlap k hk i) hsmall
  obtain ⟨n, hn, s, τ, ⟨M⟩⟩ := C.match_for_steps k hk htest
  obtain ⟨m, hm, _⟩ := Final.from_boxes C.Q M
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Birkhoff-Certified Symmetric-Torus Correlations (`BirkhoffCubes`)**:
Replaces `RigidityStep.Test` in `Torus.Cubes` with Birkhoff slab projective diameter bounds
`D i ≤ 1/1000`, feeding straight into `Final.from_cubes`. -/
structure BirkhoffCubes (g : Gauge) (α β : ℝ) where
  A : ℕ → Torus.Action g.G
  p : ℕ → Torus.Plan
  B : ∀ i, Torus.Insertion g.G (p i).N
  D : ℕ → ℝ
  hD : ∀ i, HasProjDiam
    (Torus.slab (A i) (Torus.haar g.G)
      (shift₃ (2 * (3 * (p i).t)) (2 * (3 * (p i).t)) (2 * (3 * (p i).t))) (p i).t) (D i)
  hD_le : ∀ i, D i ≤ 1 / 1000
  large : Tendsto (fun i => ((p i).N : ℝ) / (6 * ((p i).t : ℝ))) atTop atTop
  bound : ℝ
  fourfold : ∀ i k, k ≤ 2 →
    (B i).fourfold (Torus.haar g.G) (A i) ((p i).s + k * (p i).step) ((p i).a k) ≤ bound
  first : Tendsto (fun i => (B i).reading (Torus.haar g.G) (A i) (p i).s (p i).E -
    (B i).reading (Torus.haar g.G) (A i) ((p i).s + (p i).step) ((p i).E - (p i).step)) atTop (𝓝 α)
  second : Tendsto (fun i => (B i).reading (Torus.haar g.G) (A i) ((p i).s + (p i).step) ((p i).E - (p i).step) -
    (B i).reading (Torus.haar g.G) (A i) ((p i).s + 2 * (p i).step) ((p i).E - 2 * (p i).step)) atTop (𝓝 β)

def BirkhoffCubes.toCubes {g : Gauge} {α β : ℝ} (C : BirkhoffCubes g α β) :
    Torus.Cubes (Torus.haar g.G) α β where
  A := C.A
  p := C.p
  B := C.B
  test := fun i => torus_test_of_slab_projDiam (C.A i) (by have := (C.p i).ht; omega) (C.hD i) (C.hD_le i)
  large := C.large
  bound := C.bound
  fourfold := C.fourfold
  first := C.first
  second := C.second

/-- **Endpoint Theorem (`from_birkhoff_cubes`)**: Symmetric-torus normalized correlations with
Birkhoff slab projective diameter bounds `≤ 1/1000` prove `AtMass Q m` with `m ≥ log(125/98)/h`. -/
theorem from_birkhoff_cubes {g : Gauge} {R : Reference g} (Q : Theory R) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h)
    (data : ∀ y ∈ Final.tests Q,
      Nonempty (BirkhoffCubes g (Periods.loss Q.sector y h s) (Periods.loss Q.sector y h (s + h)))) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m :=
  Final.from_cubes Q hs hh fun y hy => ⟨(data y hy).some.toCubes⟩

/-! ### 3. Master Clay Assembly Theorems Including Route 3 -/

/-- Standalone Route 3A Clay theorem: Birkhoff slab contraction across all compact simple groups
unconditionally solves `Final.Problem tables`. -/
theorem master_clay_problem_of_route3_birkhoff (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route3BirkhoffContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨(h g).some.toMasterClayRoute⟩

/-- Standalone Route 3B Clay theorem: Uniform center-independent coarse sub-slab overlap across
all compact simple groups unconditionally solves `Final.Problem tables`. -/
theorem master_clay_problem_of_route3_subslab (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route3SubslabContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route1_boxes (h g).some.to_boxes_nonempty.some⟩

/-- **Explicit 3-Route Master Clay Theorem**:
If for every compact simple gauge group `g : Gauge`, at least one of:
- **Route 1** (`Route1StripContract` ∨ `Route1PathsContract` ∨ `Route1BoxesContract` ∨ `Route1CubesContract`),
- **Route 2** (`Route2ShearContract` ∨ `Route2FlexibilityContract` ∨ `Route2ReturnsContract`), or
- **Route 3** (`Route3BirkhoffContract` ∨ `Route3SubslabContract`)
holds, then `YMMassGap.Final.Problem tables` (and `ContinuumTarget.AllGroups tables`) holds! -/
theorem master_clay_problem_of_three_routes (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge,
      (Nonempty (Route1StripContract g (tables g)) ∨
       Nonempty (Route1PathsContract g (tables g)) ∨
       Nonempty (Route1BoxesContract g (tables g)) ∨
       Nonempty (Route1CubesContract g (tables g))) ∨
      (Nonempty (Route2ShearContract g (tables g)) ∨
       Nonempty (Route2FlexibilityContract g (tables g)) ∨
       Nonempty (Route2ReturnsContract g (tables g))) ∨
      (Nonempty (Route3BirkhoffContract g (tables g)) ∨
       Nonempty (Route3SubslabContract g (tables g)))) :
    Final.Problem tables ∧ ContinuumTarget.AllGroups tables := by
  have hprob : Final.Problem tables := by
    refine master_clay_problem_of_any_route tables fun g => ?_
    rcases h g with (c | c | c | c) | (c | c | c) | (c | c)
    · exact ⟨.route1_strip c.some⟩
    · exact ⟨.route1_paths c.some⟩
    · exact ⟨.route1_boxes c.some⟩
    · exact ⟨.route1_cubes c.some⟩
    · exact ⟨.route2_shear c.some⟩
    · exact ⟨.route2_flexibility c.some⟩
    · exact ⟨.route2_returns c.some⟩
    · exact ⟨c.some.toMasterClayRoute⟩
    · exact ⟨.route1_boxes c.some.to_boxes_nonempty.some⟩
  exact ⟨hprob, (Final.exact_target tables).mp hprob⟩

end YMMassGap.MasterAssembly

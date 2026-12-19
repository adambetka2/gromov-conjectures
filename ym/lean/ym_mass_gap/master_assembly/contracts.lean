module

public import ym_mass_gap.final
public import ym_mass_gap.continuum_target.foundations

/-!
# Master Clay Assembly Contracts (`Final.Problem`)

Pre-frozen Lean 4 interface contracts uniting all parallel attack routes of the
7-agent Yang–Mills mass gap campaign into the single Clay Millennium target
`YMMassGap.Final.Problem tables` (`∀ g : Gauge, ∃ Q : Theory (tables g), ∃! m, AtMass Q m`):

* **Route 1 (Finite-Box Strip / Paths / One-Box / Boxes / Cubes)**:
  `Route1StripContract` (Agent 1 `strip_response` + Agent 4 `general_group` + Agent 5 `continuum_bridge` → `Final.from_strip`),
  `Route1PathsContract` (modified bulk-transition-free actions → `Final.from_paths`),
  `Route1OneBoxContract` (refinement box → `Final.from_one_box`),
  `Route1BoxesContract` (faithful calibration / general passed boxes → `Final.from_boxes`),
  `Route1CubesContract` (symmetric-torus normalized correlations only → `Final.from_cubes`).
* **Route 2 (Quantum Rigidity & Flexibility / Rotation–Shear / Returns)**:
  `Route2ShearContract` (Agent 3 `rotation_shear` + Agent 5 `continuum_bridge` → `Final.from_shear`),
  `Route2FlexibilityContract` (Agent 3 `rotation_shear` + Agent 6 `rigidity_feedback` → `Final.from_flexibility`),
  `Route2VacuumContract` (`Final.from_vacuum`),
  `Route2ReturnsContract` (`Final.from_returns`).
* **Route 3 (Birkhoff Projective Wall & Slab Contraction)**:
  Instantiated via `Route1BoxesContract` / `Route1CubesContract` in `master_assembly/slab_to_final.lean`,
  directly converting finite-slab Hilbert projective diameter bounds (`birkhoff.lean`, `wilson_slab.lean`)
  into `RigidityStep.Test` and `Final.from_boxes` / `Final.from_cubes`.

Because `ContinuumTarget.su2Gauge` already witnesses `Nonempty Gauge`, supplying ANY route
(potentially a different route per compact simple gauge group `g`) unconditionally yields
`YMMassGap.Final.Problem tables` (`master_clay_problem_of_any_route`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.MasterAssembly

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

/-- The class of compact simple gauge presentations is unconditionally nonempty (`SU(2)`). -/
theorem gauge_nonempty : Nonempty Gauge := ⟨ContinuumTarget.su2Gauge⟩

/-- Helper turning any `Final.AtMass Q m` witness into the unique-mass Clay certificate. -/
theorem unique_atMass_of_exists {g : Gauge} {R : Reference g} (Q : Theory R)
    (h : ∃ m : ℝ, Final.AtMass Q m) : ∃! m : ℝ, Final.AtMass Q m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm, fun _ hm' => ((Final.sharp_iff Q).mp hm').2.unique ((Final.sharp_iff Q).mp hm).2⟩

/-! ### Route 1 Contracts: Finite-Box Strip, Paths, One-Box, Boxes & Symmetric Cubes -/

/-- **Contract 1A (`Final.from_strip`)**: Complex-size upper bound `S.Stable` along a running
coupling family (`Agent 1` + `Agent 4`) paired with continuum matching (`Agent 5`). -/
structure Route1StripContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  S : Torus.Family (Torus.haar g.G)
  stable : S.Stable
  ℓ : ℝ
  hℓ : 0 < ℓ
  match_large :
    ∀ R₀ > 0, ∃ (r : ℝ) (hr : 0 < r), R₀ ≤ r ∧
      ∀ (k₀ : ℕ)
        (test : ∀ k, RigidityStep.Test
          (Torus.table (S.A (Real.log (Torus.rung (k + k₀) / r))) (Torus.haar g.G))
          (Torus.rung (k + k₀))),
        ∃ (n : ℕ → ℕ) (hn : ∀ k, 3 * Torus.rung (k + k₀) ≤ n k) (s : ℝ),
          Nonempty (Torus.Match Q.sector (Final.tests Q) (S.cutoff hr hℓ k₀ test n hn) s (2 * ℓ * r))

theorem Route1StripContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1StripContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  obtain ⟨R₀, hR₀, htests⟩ := Final.from_strip C.Q C.S C.stable C.hℓ
  obtain ⟨r, hr, hRr, hmatch⟩ := C.match_large R₀ hR₀
  obtain ⟨k₀, test, hbox⟩ := htests r hr hRr
  obtain ⟨n, hn, s, ⟨M⟩⟩ := hmatch k₀ test
  obtain ⟨m, hm, _⟩ := hbox n hn s M
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 1B (`Final.from_paths`)**: Blocked theories joined by zero-free paths with common
constants (supporting non-Wilson bulk-transition-free actions for `SU(N ≥ 5)`). -/
structure Route1PathsContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  r : ℝ
  a : ℝ
  K : ℝ
  ℓ : ℝ
  t₀ : ℕ
  hr : 0 < r
  ha : 0 < a
  ha' : a ≤ 1
  hK : 0 < K
  ht₀ : 3 ≤ t₀
  D : Torus.Blocked (Torus.haar g.G) r a K ℓ t₀
  match_blocked :
    ∀ (t : ℕ) (ht : 3 ≤ t)
      (test : ∀ i, RigidityStep.Test (Torus.table (D.A i) (Torus.haar g.G)) (D.m i * t)),
      ∃ (n : ℕ → ℕ) (hn : ∀ i, 3 * (D.m i * t) ≤ n i) (s : ℝ),
        Nonempty (Torus.Match Q.sector (Final.tests Q) (D.cutoff ht test n hn) s (2 * ℓ * t))

theorem Route1PathsContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1PathsContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  obtain ⟨t, ht, hpaths⟩ := Final.from_paths C.Q (ℓ := C.ℓ) C.hr C.ha C.ha' C.hK C.ht₀
  obtain ⟨test, hbox⟩ := hpaths C.D
  obtain ⟨n, hn, s, ⟨M⟩⟩ := C.match_blocked t ht test
  obtain ⟨m, hm, _⟩ := hbox n hn s M
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 1C (`Final.from_one_box`)**: One passed box at an initial mesh plus summable
comparisons between consecutive meshes. -/
structure Route1OneBoxContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Torus.Refinement (Torus.haar g.G)
  a : ℝ
  s : ℝ
  ha : 0 < a
  n : ℕ → ℕ
  hn : ∀ k, 3 * (2 ^ k * F.t) ≤ n k
  M : Torus.Match Q.sector (Final.tests Q) (F.cutoff a ha n hn) s (2 * a * F.t)

theorem Route1OneBoxContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1OneBoxContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / (2 * C.a * C.F.t) ≤ m :=
  Final.from_one_box C.Q C.F C.M

theorem Route1OneBoxContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1OneBoxContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 1D (`Final.from_boxes`)**: General sequence of passed-box cutoffs (covering
faithful calibration from Agent 4, ladder rigidity from Agent 1+2, and Birkhoff slabs from
Agent 7) matched to `Q` at three positive separations. -/
structure Route1BoxesContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  cutoffs : ℕ → Torus.Cutoff (Torus.haar g.G)
  s : ℝ
  τ : ℝ
  M : Torus.Match Q.sector (Final.tests Q) cutoffs s τ

theorem Route1BoxesContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1BoxesContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / C.τ ≤ m :=
  Final.from_boxes C.Q C.M

theorem Route1BoxesContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1BoxesContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 1E (`Final.from_cubes`)**: Normalized reflected correlations on symmetric
four-tori only (no elongated boxes, eigenvalues, or vacuum vectors in the matching data). -/
structure Route1CubesContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  s : ℝ
  h : ℝ
  hs : 0 ≤ s
  hh : 0 < h
  data : ∀ y ∈ Final.tests Q,
    Nonempty (Torus.Cubes (Torus.haar g.G)
      (Periods.loss Q.sector y h s) (Periods.loss Q.sector y h (s + h)))

theorem Route1CubesContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1CubesContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / C.h ≤ m :=
  Final.from_cubes C.Q C.hs C.hh C.data

theorem Route1CubesContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1CubesContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

/-! ### Route 2 Contracts: Quantum Rigidity & Flexibility, Rotation–Shear & Returns -/

/-- **Contract 2A (`Final.from_shear`)**: Continuum rotation–shear small-mean contraction
(`Agent 3` `rotation_shear` + `Agent 5` `continuum_bridge`), bypassing thermal purity. -/
structure Route2ShearContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : AxisContinuum.Family Q
  d : ℕ → ℝ
  hd : ∀ j, 0 ≤ d j
  test : ∀ j, ∀ x y : Q.H, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y, F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d j
  mean : Axis.SmallMean d

theorem Route2ShearContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2ShearContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  have hfreq := Final.from_shear C.Q C.F C.hd C.test C.mean
  obtain ⟨_, m, hm, _⟩ := hfreq.exists
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 2B (`Final.from_flexibility`)**: Vacuum flexibility–rigidity prediction error test
in the critical spacing window (`Agent 3` + `Agent 6`). -/
structure Route2FlexibilityContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Vacuum.Family Q.sector
  p : F.Predictions
  spacing : ℕ → ℝ
  δ : ℝ
  hδ : 0 < δ
  test : F.PredictionTest p spacing δ

theorem Route2FlexibilityContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route2FlexibilityContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ C.δ ≤ m :=
  Final.from_flexibility C.Q C.F C.p C.hδ C.test

theorem Route2FlexibilityContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2FlexibilityContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 2C (`Final.from_vacuum`)**: Direct signed vacuum remainder survival on a total
family of centered deformations. -/
structure Route2VacuumContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Vacuum.Family Q.sector
  δ : ℝ
  hδ : 0 < δ
  survives : F.Survives δ

theorem Route2VacuumContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route2VacuumContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ C.δ ≤ m :=
  Final.from_vacuum C.Q C.F C.hδ C.survives

theorem Route2VacuumContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2VacuumContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

/-- **Contract 2D (`Final.from_returns`)**: Matched centered scalar force-return drops on a
non-meagre set in a locally total continuous probe family. -/
structure Route2ReturnsContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  E : Type
  instTop : TopologicalSpace E
  A : E → Q.H
  hc : let _ := instTop; Continuous A
  ht : let _ := instTop; LocallyTotal A
  K : E → ℝ → ℕ → ℝ
  U : Set E
  hu : let _ := instTop; ¬ IsMeagre U
  hm : ∀ u ∈ U, ∀ t > 0, SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t)
  hr : ∀ u ∈ U, ∃ d > 0, SelfRotor.Drops (K u) d

theorem Route2ReturnsContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2ReturnsContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  let _ : TopologicalSpace C.E := C.instTop
  exact Final.from_returns C.Q C.hc C.ht C.hu C.hm C.hr

/-! ### Unified 3-Route Master Disjunction & Clay Millennium Assembly Theorem -/

/-- A per-group proof certificate from **any** of the independent campaign routes
(Route 1 finite-box strip/paths/one-box/boxes/cubes, Route 2 quantum rigidity–flexibility /
shear / returns, or Route 3 Birkhoff wall/slab contraction via `route1_boxes`/`route1_cubes`). -/
inductive MasterClayRoute (g : Gauge) (R : Reference g) : Type 1 where
  | route1_strip (c : Route1StripContract g R)
  | route1_paths (c : Route1PathsContract g R)
  | route1_one_box (c : Route1OneBoxContract g R)
  | route1_boxes (c : Route1BoxesContract g R)
  | route1_cubes (c : Route1CubesContract g R)
  | route2_shear (c : Route2ShearContract g R)
  | route2_flexibility (c : Route2FlexibilityContract g R)
  | route2_vacuum (c : Route2VacuumContract g R)
  | route2_returns (c : Route2ReturnsContract g R)

/-- Every single branch of `MasterClayRoute g R` yields a continuum theory `Q : Theory R` with
a unique sharp positive mass gap `∃! m, Final.AtMass Q m`. -/
theorem MasterClayRoute.solves_group {g : Gauge} {R : Reference g}
    (r : MasterClayRoute g R) : ∃ Q : Theory R, ∃! m : ℝ, Final.AtMass Q m := by
  cases r with
  | route1_strip c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_paths c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_one_box c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_boxes c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_cubes c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_shear c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_flexibility c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_vacuum c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_returns c => exact ⟨c.Q, c.has_unique_mass⟩

/-- **Master Clay Disjunction Theorem**: Supplying ANY valid route (even different routes for
different compact simple gauge groups `g`) unconditionally proves `YMMassGap.Final.Problem tables`
and hence `ContinuumTarget.AllGroups tables`. -/
theorem master_clay_problem_of_any_route (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (MasterClayRoute g (tables g))) :
    Final.Problem tables :=
  ⟨gauge_nonempty, fun g => (routes g).some.solves_group⟩

/-- Equivalent formulation directly in terms of `ContinuumTarget.AllGroups tables`. -/
theorem master_allGroups_of_any_route (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (MasterClayRoute g (tables g))) :
    ContinuumTarget.AllGroups tables :=
  (Final.exact_target tables).mp (master_clay_problem_of_any_route tables routes)

/-- Standalone Route 1A corollary (`Final.from_strip` across all compact simple groups). -/
theorem master_clay_problem_of_route1_strip (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1StripContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route1_strip (h g).some⟩

/-- Standalone Route 1B corollary (`Final.from_paths` across all compact simple groups). -/
theorem master_clay_problem_of_route1_paths (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1PathsContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route1_paths (h g).some⟩

/-- Standalone Route 1D corollary (`Final.from_boxes` across all compact simple groups). -/
theorem master_clay_problem_of_route1_boxes (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1BoxesContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route1_boxes (h g).some⟩

/-- Standalone Route 1E corollary (`Final.from_cubes` across all compact simple groups). -/
theorem master_clay_problem_of_route1_cubes (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1CubesContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route1_cubes (h g).some⟩

/-- Standalone Route 2A corollary (`Final.from_shear` across all compact simple groups). -/
theorem master_clay_problem_of_route2_shear (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route2ShearContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route2_shear (h g).some⟩

/-- Standalone Route 2B corollary (`Final.from_flexibility` across all compact simple groups). -/
theorem master_clay_problem_of_route2_flexibility (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route2FlexibilityContract g (tables g))) :
    Final.Problem tables :=
  master_clay_problem_of_any_route tables fun g => ⟨.route2_flexibility (h g).some⟩

end YMMassGap.MasterAssembly

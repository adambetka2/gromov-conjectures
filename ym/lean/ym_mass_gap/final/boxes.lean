module

public import ym_mass_gap.shared.target
public import ym_mass_gap.axis_continuum.density
public import ym_mass_gap.torus

/-!
# Finite boxes and the continuum mass

On the lattice the transfer spectrum, gluing, reversal and exchange of axes
are theorems for the Haar integrals of every compact gauge group (torus/). An
application supplies one passed box per cutoff and the agreement of two
correlation differences with the continuum theory. Four sources of a passed box
follow, one number with comparisons between meshes, a path without zeros, and
two forms of a bound at complex physical size. The last theorem uses
correlations on symmetric tori only. No such input and no continuum theory is
constructed here.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Final

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

/-- Borel sets on the gauge group of a presentation. -/
local instance borelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

/-- Finite complex combinations of compactly smeared field words. -/
abbrev tests {g : Gauge} {R : Reference g} (Q : Theory R) : Set Q.H :=
  (Submodule.span ℂ (AxisContinuum.compactStates Q.fields) : Set Q.H)

/-- **The endpoint.** Cutoffs with links in the gauge group itself, normalized
Haar law and one passed box each, matched to Q at three separations. Every
compact simple group is allowed and the action may vary with the cutoff. -/
theorem from_boxes {g : Gauge} {R : Reference g} (Q : Theory R)
    {C : ℕ → Torus.Cutoff (Torus.haar g.G)} {s τ : ℝ}
    (M : Torus.Match Q.sector (tests Q) C s τ) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m :=
  lower_bound Q (M.gap (AxisContinuum.total Q.fields))

/-- The full quantifiers. The duration, the action and the theory may
depend on the group. Each group needs its own construction and its own box. -/
theorem problem_of_boxes (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ (Q : Theory (tables g)) (C : ℕ → Torus.Cutoff (Torus.haar g.G))
      (s τ : ℝ), Nonempty (Torus.Match Q.sector (tests Q) C s τ)) : Problem tables := by
  refine ⟨present,fun g => ?_⟩
  obtain ⟨Q,C,s,τ,⟨M⟩⟩ := build g
  obtain ⟨m,hm,_⟩ := from_boxes Q M
  exact ⟨Q,m,hm,fun _ h => ((sharp_iff Q).mp h).2.unique ((sharp_iff Q).mp hm).2⟩

/-! ## Where a passed box can come from -/

/-- **One number.** The infrared input is the value at the first mesh, together
with finite-volume comparisons between consecutive meshes. The mass is at
least log(125/98) divided by the physical duration 2at of the first box. -/
theorem from_one_box {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Torus.Refinement (Torus.haar g.G)) {a s : ℝ} {ha : 0 < a} {n : ℕ → ℕ}
    {hn : ∀ k, 3*(2^k*F.t) ≤ n k}
    (M : Torus.Match Q.sector (tests Q) (F.cutoff a ha n hn) s (2*a*F.t)) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / (2*a*F.t) ≤ m :=
  from_boxes Q M

/-- **No zeros along a path.** The cutoffs are blocked to cells of one size ℓ.
Each blocked theory is joined, by a path with common constants on which the
pressure extends to complex parameters within r, to a theory in which a fixed
box passes. The number t of cells depends on the constants alone. -/
theorem from_paths {g : Gauge} {R : Reference g} (Q : Theory R) {r a C ℓ : ℝ} {t₀ : ℕ}
    (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1) (hC : 0 < C) (h₀ : 3 ≤ t₀) :
    ∃ (t : ℕ) (ht : 3 ≤ t), ∀ D : Torus.Blocked (Torus.haar g.G) r a C ℓ t₀,
      ∃ test : ∀ i, RigidityStep.Test (Torus.table (D.A i) (Torus.haar g.G)) (D.m i*t),
        ∀ (n : ℕ → ℕ) (hn : ∀ i, 3*(D.m i*t) ≤ n i) (s : ℝ),
          Torus.Match Q.sector (tests Q) (D.cutoff ht test n hn) s (2*ℓ*t) →
          ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / (2*ℓ*t) ≤ m := by
  obtain ⟨t,ht,h⟩ := Torus.blocked_passes (Torus.haar g.G) (ℓ := ℓ) hr ha ha' hC h₀
  exact ⟨t,ht,fun D => ⟨h D,fun _ _ _ M => from_boxes Q M⟩⟩

/-- **Bounds at complex size.** Relative to a volume term the partition
function of every cutoff, read as a function of the physical size, has
polynomial bounds in one complex sector and tends to one exponentially fast
where the lattice coupling is strong. One size R₀ then works for all cutoffs,
and it depends on the constants alone. -/
theorem from_scaling {g : Gauge} {R : Reference g} (Q : Theory R) {K C c : ℝ} {d : ℕ}
    (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r, R₀ ≤ r → ∀ D : Torus.Scaled (Torus.haar g.G) K C c d r,
      ∃ test : ∀ i, RigidityStep.Test (Torus.table (D.A i) (Torus.haar g.G)) (D.t i),
        ∀ (n : ℕ → ℕ) (hn : ∀ i, 3*D.t i ≤ n i) (s τ : ℝ),
          Torus.Match Q.sector (tests Q) (D.cutoff test n hn) s τ →
          ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m := by
  obtain ⟨R₀,h₀,h⟩ := Torus.scaled_passes (ν := Torus.haar g.G) (C := C) (m := d) hK hc
  exact ⟨R₀,h₀,fun r hr D => ⟨h r hr D,fun _ _ _ _ M => from_boxes Q M⟩⟩

/-- **Along the running coupling.** Let S x be the regulated theory with mesh
ℓ exp(-x), for example with the bare coupling on its asymptotically free
trajectory. Suppose that the partition functions of symmetric tori, divided by
a volume term, extend to |Im x| < π/2 with a bound by a power of the complex
physical size, away from the edges. Then one physical size R₀ passes the test
on all fine meshes, and every Q matched to these cutoffs has a positive mass.
This bound on partition functions is the only infrared input. -/
theorem from_strip {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : Torus.Family (Torus.haar g.G)) (h : S.Stable) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ R₀ > 0, ∀ (r : ℝ) (hr : 0 < r), R₀ ≤ r → ∃ k₀, ∃ test : ∀ k, RigidityStep.Test
        (Torus.table (S.A (Real.log (Torus.rung (k+k₀)/r))) (Torus.haar g.G)) (Torus.rung (k+k₀)),
      ∀ (n : ℕ → ℕ) (hn : ∀ k, 3*Torus.rung (k+k₀) ≤ n k) (s : ℝ),
        Torus.Match Q.sector (tests Q) (S.cutoff hr hℓ k₀ test n hn) s (2*ℓ*r) →
        ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / (2*ℓ*r) ≤ m := by
  obtain ⟨R₀,h₀,h⟩ := h.tests
  refine ⟨R₀,h₀,fun r hr big => ?_⟩
  obtain ⟨k₀,test⟩ := h r big
  exact ⟨k₀,test,fun _ _ _ M => from_boxes Q M⟩

/-- **Calibrated couplings.** Every compact simple group has a sequence of lattice
theories, here with the adjoint Wilson action, whose meshes ℓ/3^(k+1) tend to
zero and which pass the test at one physical size. This needs no infrared
input. Whatever theory Q is matched to them has a mass. Whether the couplings
tend to infinity, as asymptotic freedom requires, is equivalent to a gap at
every coupling. It is not claimed, and may fail for this particular action. -/
theorem from_calibration (g : Gauge) :
    ∃ B : Torus.Calibration (Torus.Lie.adjoint g) (Torus.haar g.G),
      ∀ {R : Reference g} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3*Torus.rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (tests Q) (B.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / τ ≤ m := by
  obtain ⟨H⟩ := Torus.Lie.adjoint_sized g
  obtain ⟨B⟩ := H.calibration
  exact ⟨B,fun Q _ _ _ _ _ _ M => from_boxes Q M⟩

/-! ## Cubic periodic correlations only -/

/-- **Normalized correlations on symmetric tori.** For every test vector the
two differences of losses are limits of normalized reflected correlations on
four-tori with equal sides, at cutoffs which pass the two-box test. The
eigenvalues, the vacuum and the elongated tori are not part of the input. -/
theorem from_cubes {g : Gauge} {R : Reference g} (Q : Theory R) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h)
    (data : ∀ y ∈ tests Q, Nonempty (Torus.Cubes (Torus.haar g.G)
      (Periods.loss Q.sector y h s) (Periods.loss Q.sector y h (s+h)))) :
    ∃ m : ℝ, AtMass Q m ∧ Real.log (125/98) / h ≤ m :=
  lower_bound Q (Periods.fixed Q.sector (AxisContinuum.total Q.fields) hs hh
    fun y hy => (data y hy).some.linked)

end YMMassGap.Final

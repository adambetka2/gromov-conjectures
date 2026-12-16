import ym_mass_gap.continuum_target

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {Δ : ℝ} (g : Gauge)

example (A : YMField 4 g.d) (x : Fin 4 → ℝ) (i j k l : Fin 4) :
    (g.curvaturePair i j k l).val (g.jet A x) =
    euclInner (ymCurvature g.alg A x i j) (ymCurvature g.alg A x k l) :=
  g.curvaturePair_eval A x i j k l

example (x : H) (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ a, inner ℂ x (S.U a x) = ∫ p,
      Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ) : μ = S.law x :=
  S.unique_law x μ h

example (x : H) : S.law x = S.law (x - inner ℂ S.Ω x • S.Ω) +
    ENNReal.ofReal (‖inner ℂ S.Ω x‖^2) • Measure.dirac 0 := S.law_split x

example : S.HasGap Δ ↔ 0 < Δ ∧ ∀ x, S.law x {p | 0 < p 0 ∧ p 0 < Δ} = 0 :=
  S.gap_iff_open

example : S.HasGap Δ ↔ 0 < Δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, inner ℂ S.Ω x = 0 →
    (inner ℂ x (S.T t x)).re ≤ Real.exp (-Δ*t)*‖x‖^2 := S.gap_iff_decay

example {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) :
    S.HasGap Δ ↔ 0 < Δ ∧ ∀ x ∈ P, ∃ C : ℝ, ∀ R : ℝ, ∃ t : ℝ, R ≤ t ∧
      (inner ℂ (S.center x) (S.T t (S.center x))).re ≤ Real.exp (-Δ*t) * C :=
  S.gap_iff_total hd

example {E : Type*} [TopologicalSpace E] {A : E → H} (ha : Continuous A)
    (ht : ∀ U : Set E, IsOpen U → U.Nonempty → Dense (Submodule.span ℂ (A '' U) : Set H))
    (h : ¬ IsMeagre {u | ∃ d : ℝ, 0 < d ∧ S.Sparse (S.center (A u)) d}) :
    ∃ d, 0 < d ∧ ∀ x, S.law x {p | 0 < p 0 ∧ p 0 < d} = 0 :=
  (S.gap_of_nonmeagre ha ht h).imp (fun _ hg => S.gap_iff_open.mp hg)

example (F : Fields g S) (A B : g.Label) (f h : Test)
    (hs : ∀ x ∈ tsupport f, ∀ y ∈ tsupport h, mink (x-y) (x-y) < 0) (v : F.D) :
    F.Φ A f (F.Φ B h v) = F.Φ B h (F.Φ A f v) := F.locality A B f h hs v

example (F : Fields g S) (T : Stress F) (j : Index) (f : Test) (v : F.D) :
    (∑ i, (sign i : ℂ) • F.Φ (T.B i j) (partialTest i f) v) = 0 := T.conserved j f v

example (F : Fields g S) (T : Stress F) (h : T.TraceLaw) :
    ∃ f k, T.connected f k ≠ 0 := T.nonzero_trace h

variable (R : Reference g) (Q : Theory R)

example : Q.Massive ↔ ∃ d : ℝ, 0 < d ∧ ∀ n B f,
    Q.sector.Sparse (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)) d :=
  Q.massive_iff_words

example : Q.Massive ↔ ∃ d : ℝ, 0 < d ∧ ∀ x, inner ℂ Q.sector.Ω x = 0 →
    ∀ᵐ p ∂Q.sector.law x, d ≤ p 0 := Q.massive_iff

example : YangMills4D R ↔ ∃ T : Theory R, (∃ d, T.sector.OpenGap d) ∧
    ∃ m : ℝ, 0 < m ∧ IsLUB {a | T.sector.OpenGap a} m := Iff.rfl

example (tables : (k : Gauge) → Reference k) : AllGroups tables ↔
    Nonempty Gauge ∧ ∀ k : Gauge, ∃ T : Theory (tables k), T.Massive := Iff.rfl

module

public import gromov.physics.yang_mills.nonlinear

@[expose] public section

/-!
# Statements for Second Covariant Derivative Recovery for the Yang–Mills Gauss Law

Defines the order-`≤ 3` variable-coefficient differential operator engine (`DiffOp3`), the second
covariant derivative of Yang–Mills curvature `ymCurvatureDeriv2` ($D_s D_r F_{mk}$), the prolonged
holonomy Gram matrix `ymGram2` extending `Gromov.Physics.YangMills.ymGram` (`defs.lean#L244`),
the prolonged irreducibility predicate `YMProlongedIrreducible`, the gauge-transformation covariance
structure `YMGaugeTransform`, the order-`≤ 3` left inverse `ymLeftInv2` and transposed
support-preserving order-`≤ 3` right inverse `ymRightInv2` of `ymGauss`, the explicit 3D cubic
connection `ymCubicConn` ($A_0 = 0, A_1 = x_0 e_1, A_2 = x_0^3 e_2$), the non-flat reducible
counterexample `ymReducibleConn` ($A_0 = 0, A_1 = x_0 e_1, A_2 = 0$), and the exact target
propositions (`TargetInhomogeneousIdentity`, `TargetCovariance`, `TargetLinearRightInverse`,
`TargetCubicWitness`, `TargetReducibleObstruction`, `TargetNonlinearLocalized`).

This module concerns classical smooth gauge constraints only (leaving weak / shrinking-ball
estimates to #11).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills.Prolonged

/-! ### 1. Variable-Coefficient Order-`≤ 3` Differential Operator Engine -/

/-- A variable-coefficient linear partial differential operator of order `≤ 3` on `ℝⁿ`,
mapping `(ι → ℝ)`-valued fields to `(κ → ℝ)`-valued fields:
`(P u)(x) = c0(x) u(x) + ∑_i c1_i(x) ∂_i u(x) + ∑_{i,j} c2_{ij}(x) ∂_i ∂_j u(x)
           + ∑_{i,j,l} c3_{ijl}(x) ∂_i ∂_j ∂_l u(x)`. -/
structure DiffOp3 (n : ℕ) (ι κ : Type*) where
  c0 : Vec n → Matrix κ ι ℝ
  c1 : Fin n → Vec n → Matrix κ ι ℝ
  c2 : Fin n → Fin n → Vec n → Matrix κ ι ℝ
  c3 : Fin n → Fin n → Fin n → Vec n → Matrix κ ι ℝ

namespace DiffOp3

variable {n : ℕ} {ι κ μ : Type*}

/-- Apply an order-`≤ 3` differential operator `P` to a field `u : Vec n → (ι → ℝ)`. -/
def apply [Fintype ι] (P : DiffOp3 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) (b : κ) : ℝ :=
  ∑ a : ι,
    (P.c0 x b a * u x a +
     ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => u y a) x +
     ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
       pderiv i (fun y => pderiv j (fun z => u z a) y) x +
     ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
       pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u w a) z) y) x)

/-- Smoothness of all coefficient matrices of `P` on a set `U`. -/
def SmoothOn (P : DiffOp3 n ι κ) (U : Set (Vec n)) : Prop :=
  ∀ x ∈ U,
    (∀ b a, ContDiffAt ℝ ∞ (fun y => P.c0 y b a) x) ∧
    (∀ i b a, ContDiffAt ℝ ∞ (fun y => P.c1 i y b a) x) ∧
    (∀ i j b a, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a) x) ∧
    (∀ i j l b a, ContDiffAt ℝ ∞ (fun y => P.c3 i j l y b a) x)

/-- Explicit closed-form `L²(dx)` formal adjoint `P.adj : DiffOp3 n κ ι`, obtained by
integrating by parts up to three times on every variable-coefficient term (including all
derivatives of `c1, c2, c3`):
`∫ c3_{ijl} (∂_i ∂_j ∂_l v) w = -∫ v · ∂_l ∂_j ∂_i (c3_{ijl} w)`. -/
def adj (P : DiffOp3 n ι κ) : DiffOp3 n κ ι where
  c0 x a b :=
    P.c0 x b a -
    (∑ i : Fin n, pderiv i (fun y => P.c1 i y b a) x) +
    (∑ i : Fin n, ∑ j : Fin n,
      pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x) -
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv j (fun z => pderiv i (fun w => P.c3 i j l w b a) z) y) x)
  c1 p x a b :=
    -P.c1 p x b a +
    (∑ j : Fin n, pderiv j (fun y => P.c2 j p y b a) x) +
    (∑ i : Fin n, pderiv i (fun y => P.c2 p i y b a) x) -
    (∑ i : Fin n, ∑ j : Fin n,
      pderiv j (fun y => pderiv i (fun z => P.c3 i j p z b a) y) x) -
    (∑ i : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv i (fun z => P.c3 i p l z b a) y) x) -
    (∑ j : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv j (fun z => P.c3 p j l z b a) y) x)
  c2 p q x a b :=
    P.c2 q p x b a -
    (∑ i : Fin n, pderiv i (fun y => P.c3 i q p y b a) x) -
    (∑ j : Fin n, pderiv j (fun y => P.c3 q j p y b a) x) -
    (∑ l : Fin n, pderiv l (fun y => P.c3 q p l y b a) x)
  c3 p q r x a b :=
    -P.c3 r q p x b a

/-- Embed an order-`≤ 2` operator `DiffOp2` into `DiffOp3` with `c3 = 0`. -/
def ofDiffOp2 (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 := P.c0
  c1 := P.c1
  c2 := P.c2
  c3 _ _ _ _ := 0

/-- Zero order-`≤ 3` operator. -/
def zero : DiffOp3 n ι κ where
  c0 _ := 0
  c1 _ _ := 0
  c2 _ _ _ := 0
  c3 _ _ _ _ := 0

/-- Sum of two order-`≤ 3` operators. -/
def add (P Q : DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := P.c0 x + Q.c0 x
  c1 i x := P.c1 i x + Q.c1 i x
  c2 i j x := P.c2 i j x + Q.c2 i j x
  c3 i j l x := P.c3 i j l x + Q.c3 i j l x

/-- Negation of an order-`≤ 3` operator. -/
def neg (P : DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := -P.c0 x
  c1 i x := -P.c1 i x
  c2 i j x := -P.c2 i j x
  c3 i j l x := -P.c3 i j l x

/-- Difference of two order-`≤ 3` operators. -/
def sub (P Q : DiffOp3 n ι κ) : DiffOp3 n ι κ := P.add Q.neg

/-- Left-multiply an order-`≤ 3` operator by a matrix field `A : Vec n → Matrix μ κ ℝ`. -/
def leftMul [Fintype κ] (A : Vec n → Matrix μ κ ℝ) (P : DiffOp3 n ι κ) : DiffOp3 n ι μ where
  c0 x := A x * P.c0 x
  c1 i x := A x * P.c1 i x
  c2 i j x := A x * P.c2 i j x
  c3 i j l x := A x * P.c3 i j l x

/-- Finite sum of order-`≤ 3` operators. -/
def sumFinset {α : Type*} (s : Finset α) (P : α → DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := ∑ a ∈ s, (P a).c0 x
  c1 i x := ∑ a ∈ s, (P a).c1 i x
  c2 i j x := ∑ a ∈ s, (P a).c2 i j x
  c3 i j l x := ∑ a ∈ s, (P a).c3 i j l x

/-- Apply coordinate partial derivative `∂_d` on the left of a `DiffOp2` operator, producing a
`DiffOp3` operator `(pderivLeftOfDiffOp2 d P)(u) = ∂_d(P u)` with exact product-rule expansion. -/
def pderivLeftOfDiffOp2 (d : Fin n) (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 x b a := pderiv d (fun y => P.c0 y b a) x
  c1 i x b a := (if i = d then P.c0 x b a else 0) + pderiv d (fun y => P.c1 i y b a) x
  c2 i j x b a := (if i = d then P.c1 j x b a else 0) + pderiv d (fun y => P.c2 i j y b a) x
  c3 i j l x b a := if i = d then P.c2 j l x b a else 0

end DiffOp3

/-! ### 2. Second Covariant Derivative of Curvature, Prolonged Gram Matrix, and Recovery Operators -/

variable {n d : ℕ}

/-- Second covariant derivative of Yang–Mills curvature:
`D_s D_r F_{mk}(A)(x) = ∂_s (D_r F_{mk})(x) + [A_s(x), D_r F_{mk}(A)(x)]`. -/
def ymCurvatureDeriv2 (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (s r m k : Fin n) : Vec d :=
  pderiv s (fun y => ymCurvatureDeriv L A y r m k) x +
    L.bracket (A x s) (ymCurvatureDeriv L A x r m k)

/-- Prolonged infinitesimal holonomy Gram matrix at `x` from `F`, `D_A F`, and `D_A^2 F`:
`G_A^{(2)}(x) = ymGram L A x + ∑_{s,r,m,k} (ad_{D_s D_r F_{mk}})ᵀ ad_{D_s D_r F_{mk}}`. -/
def ymGram2 (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Matrix (Fin d) (Fin d) ℝ :=
  ymGram L A x +
  ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
    (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ * L.adMat (ymCurvatureDeriv2 L A x s r m k)

/-- Pointwise order-2 prolonged infinitesimal irreducibility: `0 < det(ymGram2 L A x)`
(equivalently, `ker(ad_F, ad_{DF}, ad_{D^2 F}) = {0}`).
Packaged as a 1-field `Prop` structure so `whnf` (including during paranoid kernel replay at
concrete dimension `n = d = 3`) never unfolds `Real.lt` into `Matrix.det`. -/
structure YMProlongedIrreducible (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Prop where
  det_pos : 0 < (ymGram2 L A x).det

/-- Order-`≤ 3` differential operator recovering `[D_s D_r F_{mk}(A), φ]` from `η = ymFlat (D_A φ)`:
`ymCurvDeriv2Op L A s r m k η = ∂_s(C_{rmk}) + [A_s, C_{rmk}] - [D_r F_{mk}, η_s]`,
where `C_{rmk} = ymCurvDerivOp L A r m k η`. -/
def ymCurvDeriv2Op (L : MetricLieAlg d) (A : YMField n d) (s r m k : Fin n) :
    DiffOp3 n (Fin n × Fin d) (Fin d) :=
  ((DiffOp3.pderivLeftOfDiffOp2 s (ymCurvDerivOp L A r m k)).add
    (DiffOp3.leftMul (fun x => L.adMat (A x s))
      (DiffOp3.ofDiffOp2 (ymCurvDerivOp L A r m k)))).sub
    (DiffOp3.leftMul (fun x => L.adMat (ymCurvatureDeriv L A x r m k))
      (DiffOp3.ofDiffOp2 (ymExtract s)))

/-- Order-`≤ 3` prolonged Gram operator recovering `ymGram2 L A x *ᵥ φ x` from `ymFlat (D_A φ)`. -/
def ymGram2Op (L : MetricLieAlg d) (A : YMField n d) : DiffOp3 n (Fin n × Fin d) (Fin d) :=
  (DiffOp3.ofDiffOp2 (ymGramOp L A)).add
    (DiffOp3.sumFinset Finset.univ fun s : Fin n =>
      DiffOp3.sumFinset Finset.univ fun r : Fin n =>
        DiffOp3.sumFinset Finset.univ fun m : Fin n =>
          DiffOp3.sumFinset Finset.univ fun k : Fin n =>
            DiffOp3.leftMul (fun x => (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ)
              (ymCurvDeriv2Op L A s r m k))

/-- Explicit order-`≤ 3` left inverse of `D_A` at prolonged-irreducible points:
`ymLeftInv2 L A = (det G_2)⁻¹ G_2.adjugate * ymGram2Op L A`. -/
def ymLeftInv2 (L : MetricLieAlg d) (A : YMField n d) : DiffOp3 n (Fin n × Fin d) (Fin d) :=
  DiffOp3.leftMul (fun x => (ymGram2 L A x).det⁻¹ • (ymGram2 L A x).adjugate) (ymGram2Op L A)

/-- Explicit support-preserving order-`≤ 3` right inverse of `ymGauss L A`:
defined as the full variable-coefficient formal `L²(dx)`-transpose of `ymLeftInv2 L A`.
Its derivative order in the source `ρ` is `≤ 3` (and its coefficients depend on the `6`-jet of `A`). -/
def ymRightInv2 (L : MetricLieAlg d) (A : YMField n d) (ρ : YMGauge n d) : YMField n d :=
  ymUnflat ((ymLeftInv2 L A).adj.apply ρ)

/-! ### 3. Gauge Transformations and Exact Covariance Structure -/

/-- A smooth adjoint-bundle gauge transformation on an open set `U ⊆ ℝⁿ` for a metric Lie algebra
`L`: an orthogonal Lie-algebra automorphism field `g : Vec n → Mat_{d×d}(ℝ)` together with its
Maurer–Cartan 1-form `θ : YMField n d` satisfying `(∂_i g) v = -[θ_i, g v]` and the flat
Maurer–Cartan identity `∂_i θ_j - ∂_j θ_i + [θ_i, θ_j] = 0` on `U`.
In a matrix Lie group, `g = Ad_u` and `θ_i = -(∂_i u) u⁻¹`, so `A'_i = g A_i + θ_i` matches
`u A_i u⁻¹ - (∂_i u) u⁻¹`. -/
structure YMGaugeTransform {n d : ℕ} (L : MetricLieAlg d) (U : Set (Vec n)) where
  g : Vec n → Matrix (Fin d) (Fin d) ℝ
  θ : YMField n d
  g_smooth : ∀ x ∈ U, ∀ a b : Fin d, ContDiffAt ℝ ∞ (fun y => g y a b) x
  θ_smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ θ x
  g_orth : ∀ x ∈ U, (g x)ᵀ * g x = 1
  g_bracket : ∀ x ∈ U, ∀ X Y : Vec d, g x *ᵥ L.bracket X Y = L.bracket (g x *ᵥ X) (g x *ᵥ Y)
  g_pderiv : ∀ x ∈ U, ∀ (i : Fin n) (v : Vec d),
    pderiv i (fun y => g y *ᵥ v) x = -L.bracket (θ x i) (g x *ᵥ v)
  θ_mc : ∀ x ∈ U, ∀ (i j : Fin n),
    pderiv i (fun y => θ y j) x - pderiv j (fun y => θ y i) x + L.bracket (θ x i) (θ x j) = 0

namespace YMGaugeTransform

/-- Adjoint gauge action on a `𝔤`-valued 0-form (gauge parameter or charge density). -/
def actGauge {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (φ : YMGauge n d) : YMGauge n d :=
  fun x => gt.g x *ᵥ φ x

/-- Adjoint gauge action on a `𝔤`-valued 1-form (electric field or `D_A φ`). -/
def actField {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (E : YMField n d) : YMField n d :=
  fun x i => gt.g x *ᵥ E x i

/-- Affine gauge action on a connection: `(gt.actConn A)_i = g A_i + θ_i`. -/
def actConn {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (A : YMField n d) : YMField n d :=
  fun x i => gt.g x *ᵥ A x i + gt.θ x i

end YMGaugeTransform

/-! ### 4. Concrete 3D Witnesses: Cubic Irreducible Witness & Non-Flat Reducible Counterexample -/

/-- Explicit 3D `su(2)` connection `A_0 = 0`, `A_1 = x_0 e_1`, `A_2 = x_0³ e_2` along two
color axes `e₁, e₂ : Vec 3`. -/
def ymCubicConn (e₁ e₂ : Vec 3) : YMField 3 3 := fun x i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0 • e₁
  | ⟨2, _⟩ => (x 0) ^ 3 • e₂

/-- Standard orthonormal instantiation `A_0 = 0`, `A_1 = x_0 e_0`, `A_2 = x_0³ e_1` in `su(2)`. -/
abbrev ymCubicWitness : YMField 3 3 := ymCubicConn (eVec 0) (eVec 1)

/-- Non-flat reducible 3D `su(2)` connection `A_0 = 0`, `A_1 = x_0 e_1`, `A_2 = 0` along a single
color axis `e₁`: `F_{01} = e₁ ≠ 0` everywhere, yet `φ ≡ e₁` lies in `ker D_A` and even the
order-2 prolonged Gram matrix `ymGram2` is singular everywhere. -/
def ymReducibleConn (e₁ : Vec 3) : YMField 3 3 := fun x i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0 • e₁
  | ⟨2, _⟩ => 0

/-- Standard non-flat reducible `su(2)` witness `A_0 = 0`, `A_1 = x_0 e_0`, `A_2 = 0`. -/
abbrev ymReducibleWitness : YMField 3 3 := ymReducibleConn (eVec 0)

/-! ### 5. Exact Target Propositions -/

/-- **Target 1 (Full Inhomogeneous Commutator Identity)**:
For any metric Lie algebra `L`, smooth connection `A` on open `U`, and smooth gauge parameter `φ`
with `η = D_A φ`:
1. Recursive second covariant prolongation identity
   `[D_s D_r F_{mk}, φ] = ∂_s([D_r F_{mk}, φ]) + [A_s, [D_r F_{mk}, φ]] - [D_r F_{mk}, η_s]`.
2. Expanded identity directly in terms of covariant derivatives of `η = D_A φ`:
   `[D_s D_r F_{mk}, φ] = D_s D_r(D_m η_k - D_k η_m) - [D_s F_{mk}, η_r] - [F_{mk}, D_s η_r] - [D_r F_{mk}, η_s]`.
3. Operator identity `(ymCurvDeriv2Op L A s r m k).apply (ymFlat (D_A φ)) x = ad(D_s D_r F_{mk}) *ᵥ φ x`.
4. Gram operator identity `(ymGram2Op L A).apply (ymFlat (D_A φ)) x = ymGram2 L A x *ᵥ φ x`. -/
def TargetInhomogeneousIdentity : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    {A : YMField n d} {φ : YMGauge n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (_hx : x ∈ U) (_hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y),
    (∀ s r m k : Fin n,
      L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
        pderiv s (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x +
        L.bracket (A x s) (L.bracket (ymCurvatureDeriv L A x r m k) (φ x)) -
        L.bracket (ymCurvatureDeriv L A x r m k) (ymCovDeriv L A φ x s)) ∧
    (∀ s r m k : Fin n,
      let η : YMField n d := ymCovDeriv L A φ
      let B : Vec n → Vec d := fun y =>
        ymCovDeriv L A (fun z => η z k) y m - ymCovDeriv L A (fun z => η z m) y k
      L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
        ymCovDeriv L A (fun y => ymCovDeriv L A B y r) x s -
        L.bracket (ymCurvatureDeriv L A x s m k) (η x r) -
        L.bracket (ymCurvature L A x m k) (ymCovDeriv L A (fun y => η y r) x s) -
        L.bracket (ymCurvatureDeriv L A x r m k) (η x s)) ∧
    (∀ s r m k : Fin n,
      (ymCurvDeriv2Op L A s r m k).apply (ymFlat (ymCovDeriv L A φ)) x =
        L.adMat (ymCurvatureDeriv2 L A x s r m k) *ᵥ φ x) ∧
    ((ymGram2Op L A).apply (ymFlat (ymCovDeriv L A φ)) x = ymGram2 L A x *ᵥ φ x)

/-- **Target 2 (Gauge Covariance)**:
Under any smooth gauge transformation `gt : YMGaugeTransform L U` on open `U`:
`F`, `D_A F`, `D_A^2 F`, `ymGram2`, `det (ymGram2)` (invariant!), the prolonged recovery
operators (`ymCurvDeriv2Op`, `ymGram2Op`, `ymLeftInv2`), `ymGauss`, and the transposed right
inverse `ymRightInv2` are all exactly gauge-covariant on `U`. -/
def TargetCovariance : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x),
    (∀ x ∈ U, ∀ s r m k : Fin n,
      ymCurvatureDeriv2 L (gt.actConn A) x s r m k = gt.g x *ᵥ ymCurvatureDeriv2 L A x s r m k) ∧
    (∀ x ∈ U, ymGram2 L (gt.actConn A) x = gt.g x * ymGram2 L A x * (gt.g x)ᵀ) ∧
    (∀ x ∈ U, (ymGram2 L (gt.actConn A) x).det = (ymGram2 L A x).det) ∧
    (∀ x ∈ U, YMProlongedIrreducible L (gt.actConn A) x ↔ YMProlongedIrreducible L A x) ∧
    (∀ {η : YMField n d}, (∀ x ∈ U, ContDiffAt ℝ ∞ η x) → ∀ x ∈ U, ∀ s r m k : Fin n,
      (ymCurvDeriv2Op L (gt.actConn A) s r m k).apply (ymFlat (gt.actField η)) x =
        gt.g x *ᵥ (ymCurvDeriv2Op L A s r m k).apply (ymFlat η) x) ∧
    (∀ (_hirr : ∀ x ∈ U, YMProlongedIrreducible L A x) {ρ : YMGauge n d},
      (∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) → ∀ x ∈ U,
        ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x = gt.actField (ymRightInv2 L A ρ) x)

/-- **Target 3 (Prolonged Recovery & Order-`≤ 3` Support-Preserving Right Inverse of `ymGauss`)**:
On any open patch `U` where `A` is smooth and `YMProlongedIrreducible L A x` holds everywhere on
`U` (which is strictly weaker than `YMInfinitesimallyIrreducible` and open in `U`):
1. `ymLeftInv2 L A` is a smooth order-`≤ 3` left inverse of `D_A` (hence `YMIrreducibleOn L U A`).
2. Its formal transpose `e = ymRightInv2 L A ρ` is smooth on `U`, preserves closed support
   (`Off K ρ → Off K e`), has derivative order `≤ 3` in `ρ` (depends only on `jet 3 ρ x`), and
   solves `ymGauss L A e x = ρ x` for every `x ∈ U`. -/
def TargetLinearRightInverse : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    {A : YMField n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (_hirr : ∀ x ∈ U, YMProlongedIrreducible L A x),
    YMIrreducibleOn L U A ∧
    ∀ {ρ : YMGauge n d}, (∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) →
      let e := ymRightInv2 L A ρ
      (∀ x ∈ U, ContDiffAt ℝ ∞ e x) ∧
      (∀ {K : Set (Vec n)}, IsClosed K → Off K ρ → Off K e) ∧
      (∀ {ρ' : YMGauge n d} {x : Vec n}, ContDiffAt ℝ ∞ ρ x → ContDiffAt ℝ ∞ ρ' x →
        jet 3 ρ x = jet 3 ρ' x → ymRightInv2 L A ρ x = ymRightInv2 L A ρ' x) ∧
      (∀ x ∈ U, ymGauss L A e x = ρ x)

/-- **Target 4 (Explicit 3D Cubic Connection Witness `A_0 = 0, A_1 = x_0 e_1, A_2 = x_0³ e_2`)**:
1. For any two independent color axes `e₁, e₂ : Vec 3` (`su2.bracket e₁ e₂ ≠ 0`), at `x = 0`:
   - `F_{01}(0) = e₁` and `D_0 D_0 F_{02}(0) = 6 • e₂`,
   - `ymGram su2 (ymCubicConn e₁ e₂) 0 *ᵥ w = 0 ↔ su2.bracket e₁ w = 0` (non-trivial kernel `ℝ e₁`),
   - `(ymGram su2 (ymCubicConn e₁ e₂) 0).det = 0` (`¬ YMInfinitesimallyIrreducible`),
   - `(ymGram2 su2 (ymCubicConn e₁ e₂) 0).det = 288 * ‖e₁ × e₂‖² * (‖e₁‖² + 36 ‖e₂‖²) > 0`.
2. For `ymCubicWitness = ymCubicConn (eVec 0) (eVec 1)`:
   - `(ymGram2 su2 ymCubicWitness 0).det = 10656`,
   - `YMProlongedIrreducible su2 ymCubicWitness x` holds at EVERY `x ∈ ℝ³` (giving one common patch
     containing the origin — in fact all of `ℝ³` — where `ymRightInv2` solves `ymGauss` with
     support control and derivative order `≤ 3`). -/
def TargetCubicWitness : Prop :=
  (∀ (e₁ e₂ : Vec 3), su2.bracket e₁ e₂ ≠ 0 →
    ContDiff ℝ ∞ (ymCubicConn e₁ e₂) ∧
    ymCurvature su2 (ymCubicConn e₁ e₂) 0 0 1 = e₁ ∧
    ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) 0 0 0 0 2 = (6 : ℝ) • e₂ ∧
    (∀ w : Vec 3, ymGram su2 (ymCubicConn e₁ e₂) 0 *ᵥ w = 0 ↔ su2.bracket e₁ w = 0) ∧
    (ymGram su2 (ymCubicConn e₁ e₂) 0).det = 0 ∧
    ¬ YMInfinitesimallyIrreducible su2 (ymCubicConn e₁ e₂) 0 ∧
    (ymGram2 su2 (ymCubicConn e₁ e₂) 0).det =
      288 * euclInner (su2.bracket e₁ e₂) (su2.bracket e₁ e₂) *
        (euclInner e₁ e₁ + 36 * euclInner e₂ e₂) ∧
    YMProlongedIrreducible su2 (ymCubicConn e₁ e₂) 0) ∧
  ((ymGram2 su2 ymCubicWitness 0).det = 10656 ∧
   (∀ x : Vec 3, YMProlongedIrreducible su2 ymCubicWitness x))

/-- **Target 5 (Non-Flat Reducible Counterexample Where Even the Order-2 Test Fails)**:
`ymReducibleWitness` (`A_0 = 0, A_1 = x_0 e_0, A_2 = 0`) is smooth and non-flat everywhere
(`F_{01}(x) = eVec 0 ≠ 0`), yet reducible on every nonempty open set `U`, has
`(ymGram2 su2 ymReducibleWitness x).det = 0` everywhere (`¬ YMProlongedIrreducible`), and admits
NO compactly supported smooth right inverse of `ymGauss` on any nonempty open set `U`. -/
def TargetReducibleObstruction : Prop :=
  ContDiff ℝ ∞ ymReducibleWitness ∧
  (∀ x : Vec 3, ymCurvature su2 ymReducibleWitness x 0 1 = eVec 0 ∧
    ymCurvature su2 ymReducibleWitness x 0 1 ≠ 0) ∧
  (∀ x : Vec 3, (ymGram2 su2 ymReducibleWitness x).det = 0 ∧
    ¬ YMProlongedIrreducible su2 ymReducibleWitness x) ∧
  (∀ U : Set (Vec 3), IsOpen U → U.Nonempty →
    ¬ YMIrreducibleOn su2 U ymReducibleWitness ∧
    ¬ (∀ ρ : YMGauge 3 3, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
        ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ tsupport e ⊆ U ∧
          ∀ x ∈ U, ymGauss su2 ymReducibleWitness e x = ρ x))

/-- **Target 6 (Nonlinear Localized Gauss-Law Correction Under Prolonged Irreducibility)**:
Extends `ym_nonlinear_localized_correction` and `ym_nonlinear_perturbation_exists` to any smooth
connection `A` that is prolonged-irreducible on compact `Lset` (`K ⊆ interior Lset`): there exists
an open `C³`-neighborhood (`Small 3 a ε`, `Off K a`) in which exact smooth support-preserving
electric-field corrections `e` (`Off K e`) solve `ymGauss L (A + a) (E + e) = ymGauss L A E + ρ`
globally on `ℝⁿ`, with stationarity (`a = 0 → ρ = 0 → e = 0`). -/
def TargetNonlinearLocalized : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {K Lset : Set (Vec n)},
    IsClosed K → IsCompact Lset → K ⊆ interior Lset →
    ∀ {A : YMField n d}, ContDiff ℝ ∞ A →
    (∀ x ∈ Lset, YMProlongedIrreducible L A x) →
    ∃ ε > 0, ∀ (E a : YMField n d) (ρ : YMGauge n d),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off K a → Small 3 a ε → Off K ρ →
      ∃ e : YMField n d,
        ContDiff ℝ ∞ e ∧
        Off K e ∧
        (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0)

end Gromov.Physics.YangMills.Prolonged
end

module

public import Gromov.Physics.Core.Geometry

@[expose] public section

/-!
Definitions for the prescribed scalar curvature operator (cf. Corvino–Eichmair–Miao,
arXiv:1211.6168): linearized scalar curvature `L_g`, formal `L²(dμ_g)`-adjoint `L_g^*`,
static potentials, and the first-order static prolongation connection and curvature Gram matrix.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set

namespace Gromov.Physics.ScalarCurvature

variable {n : ℕ}

/-- Linearized scalar curvature operator:
`L_g(h) = -Δ_g(tr_g h) + div_g div_g h - ⟨Ric_g, h⟩_g`. -/
def linScalar (g h : Vec n → SMat n) (x : Vec n) : ℝ :=
  -(∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
      covDeriv3 g (covDerivMat g h) x a b i j) +
  (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
      covDeriv3 g (covDerivMat g h) x a b i j) -
  innerMat g (ricci g x) (h x) x

/-- Formal `L²(dμ_g)`-adjoint of linearized scalar curvature:
`(L_g^* f)_{ij} = (Hess_g f)_{ij} - (Δ_g f) g_{ij} - f Ric(g)_{ij}`. -/
def adjScalar (g : Vec n → SMat n) (f : Vec n → ℝ) (x : Vec n) (i j : Fin n) : ℝ :=
  hessian g f x i j - laplacian g f x * g x i j - f x * ricci g x i j

/-- A static potential on `U` is a smooth solution of `L_g^* f = 0` on `U`. -/
def IsStaticPotential (g : Vec n → SMat n) (U : Set (Vec n)) (f : Vec n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x ∈ U, adjScalar g f x = 0

/-- A metric `g` is non-static on `U` if it admits no nontrivial static potential on `U`. -/
def NonStaticOn (g : Vec n → SMat n) (U : Set (Vec n)) : Prop :=
  ∀ f : Vec n → ℝ, IsStaticPotential g U f → ∀ x ∈ U, f x = 0

/-! ### Static prolongation connection on `W(f) = (f, ∂_1 f, ..., ∂_n f)` -/

/-- Index type for the `(n + 1)`-dimensional static prolongation vector `W(f) = (f, ∂ f)`. -/
abbrev ScalarIdx (n : ℕ) := Unit ⊕ Fin n

/-- Prolongation state vector `W(f)(x) = (f(x), ∂_1 f(x), ..., ∂_n f(x))`. -/
def scalarState (f : Vec n → ℝ) (x : Vec n) : ScalarIdx n → ℝ
  | Sum.inl () => f x
  | Sum.inr i => pderiv i f x

/-- Adjusted Ricci tensor `T_{ij}(g) = R_{ij} - (R / (n - 1)) g_{ij}` appearing in `∇_i ∇_j f = T_{ij} f`. -/
def staticTensor (g : Vec n → SMat n) (x : Vec n) (i j : Fin n) : ℝ :=
  ricci g x i j - (scalarCurvature g x / ((n : ℝ) - 1)) * g x i j

/-- Coordinate prolongation connection matrix `M_k(g)` such that
`∂_k W(f) = M_k(g) *ᵥ W(f) + L_k(g)(L_g^* f)`. -/
def scalarConnMat (g : Vec n → SMat n) (x : Vec n) (k : Fin n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ
  | Sum.inl (), Sum.inl () => 0
  | Sum.inl (), Sum.inr l => if l = k then 1 else 0
  | Sum.inr j, Sum.inl () => staticTensor g x k j
  | Sum.inr j, Sum.inr l => christoffel g x l k j

/-- Curvature matrix of the static prolongation connection:
`F_{mk}(g) = ∂_m M_k - ∂_k M_m + M_k M_m - M_m M_k`. -/
def scalarCurvMat (g : Vec n → SMat n) (x : Vec n) (m k : Fin n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  fun r c =>
    pderiv m (fun y => scalarConnMat g y k r c) x -
    pderiv k (fun y => scalarConnMat g y m r c) x +
    (scalarConnMat g x k * scalarConnMat g x m -
     scalarConnMat g x m * scalarConnMat g x k) r c

/-- Static prolongation curvature Gram matrix `G_g(x) = ∑_{m, k} F_{mk}(g)ᵀ F_{mk}(g)`. -/
def scalarGram (g : Vec n → SMat n) (x : Vec n) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  ∑ m : Fin n, ∑ k : Fin n, (scalarCurvMat g x m k)ᵀ * scalarCurvMat g x m k

/-- Open algebraic non-static jet condition: `g(x)` is a symmetric positive-definite metric
whose static prolongation curvature Gram matrix has positive determinant. -/
def NonStaticJet (g : Vec n → SMat n) (x : Vec n) : Prop :=
  IsSymm (g x) ∧ PosDef (g x) ∧ 0 < (scalarGram g x).det

end Gromov.Physics.ScalarCurvature
end

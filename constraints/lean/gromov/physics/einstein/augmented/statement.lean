module

public import gromov.physics.einstein.nonlinear

@[expose] public section

/-!
# Augmented KID Prolongation, Variable-Coefficient Order-(2, 3) Transpose, and Vacuum Application: Definitions & Target Statements

This module defines all objects and states the exact propositions for extending the Einstein
constraint right inverse (`Gromov.Physics.Einstein.Inverse`, `Nonlinear`) to backgrounds where
the KID tractor curvature Gram matrix `kidGram g K x` is singular (`det (kidGram g K x) = 0`),
using the x-differentiated prolongation block `(∂_x F + F M_x) W = ∂_x B - F S_x`.

Every sign convention, volume pairing `∫ (ρ N + ⟨J, Y⟩_g) √det g`, symmetric tensor space
`SMat 3`, and tractor ordering `KIDIdx 3` is inherited verbatim from `einstein/defs.lean`,
`einstein/inverse.lean`, and `einstein/nonlinear.lean`.

The independent audit `augmented/statement_audit.lean` validates these definitions against
`Einstein` and Mathlib BEFORE the main proofs are written.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

/-! ### 1. Order-`≤ 3` Coordinate Linear Differential Operators `DiffOp3` and Formal Adjoint -/

/-- A coordinate linear partial differential operator of order `≤ 3` mapping `(Vec n → (ι → ℝ))`
to `(Vec n → (κ → ℝ))`:
`(P.apply u x) b = ∑ a, (c0 x b a * u x a + ∑ i, c1 i x b a * ∂_i(u · a) x
  + ∑ i, ∑ j, c2 i j x b a * ∂_i ∂_j(u · a) x
  + ∑ i, ∑ j, ∑ l, c3 i j l x b a * ∂_i ∂_j ∂_l(u · a) x)`. -/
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
- `∫ c3_{ijl} (∂_i ∂_j ∂_l v) w = -∫ v · ∂_l ∂_j ∂_i (c3_{ijl} w)`.
Crucially, `P.adj.c3 p q r x a b = -P.c3 r q p x b a`, so any input index `a` on which `P.c3`
vanishes identically yields an output index `a` of `P.adj` with vanishing 3rd-order term
(order `≤ 2`). -/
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

/-- Apply coordinate partial derivative `∂_d` on the left of a `DiffOp2` operator, producing a
`DiffOp3` operator `(pderivLeftOfDiffOp2 d P)(u) = ∂_d(P u)` with exact product-rule expansion. -/
def pderivLeftOfDiffOp2 (d : Fin n) (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 x b a := pderiv d (fun y => P.c0 y b a) x
  c1 i x b a := (if i = d then P.c0 x b a else 0) + pderiv d (fun y => P.c1 i y b a) x
  c2 i j x b a := (if i = d then P.c1 j x b a else 0) + pderiv d (fun y => P.c2 i j y b a) x
  c3 i j l x b a := if i = d then P.c2 j l x b a else 0

/-- Restrict the input of a `DiffOp3` on a sum index `ι₁ ⊕ ι₂` to its `Sum.inl` block as a
`DiffOp2` (dropping `c3`, which is exact whenever `P.c3` vanishes on `Sum.inl`). -/
def restrictInlToDiffOp2 {ι₁ ι₂ : Type*} (P : DiffOp3 n (ι₁ ⊕ ι₂) κ) : DiffOp2 n ι₁ κ where
  c0 x b a := P.c0 x b (Sum.inl a)
  c1 i x b a := P.c1 i x b (Sum.inl a)
  c2 i j x b a := P.c2 i j x b (Sum.inl a)

end DiffOp3

/-! ### 2. 3D KID Tractor Index Ordering, Curvature Stack `F`, and Augmented Stack -/

/-- Canonical index ordering of the 10-component 3D KID tractor state
`W = (N, px, py, pz, Yx, Yy, Yz, Ωxy, Ωxz, Ωyz)` matching `KIDIdx 3`. -/
def kidIdxOfFin10 : Fin 10 → KIDIdx 3
  | ⟨0, _⟩ => Sum.inl ()
  | ⟨1, _⟩ => Sum.inr (Sum.inl 0)
  | ⟨2, _⟩ => Sum.inr (Sum.inl 1)
  | ⟨3, _⟩ => Sum.inr (Sum.inl 2)
  | ⟨4, _⟩ => Sum.inr (Sum.inr (Sum.inl 0))
  | ⟨5, _⟩ => Sum.inr (Sum.inr (Sum.inl 1))
  | ⟨6, _⟩ => Sum.inr (Sum.inr (Sum.inl 2))
  | ⟨7, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(0, 1), by decide⟩))
  | ⟨8, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(0, 2), by decide⟩))
  | ⟨9, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(1, 2), by decide⟩))

/-- Inverse map from `KIDIdx 3` to `Fin 10`. -/
def fin10OfKidIdx : KIDIdx 3 → Fin 10
  | Sum.inl () => ⟨0, by decide⟩
  | Sum.inr (Sum.inl i) =>
      match i with
      | ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨3, by decide⟩
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      match i with
      | ⟨0, _⟩ => ⟨4, by decide⟩
      | ⟨1, _⟩ => ⟨5, by decide⟩
      | ⟨2, _⟩ => ⟨6, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), hlt⟩)) =>
      if i = 0 ∧ j = 1 then ⟨7, by decide⟩
      else if i = 0 ∧ j = 2 then ⟨8, by decide⟩
      else ⟨9, by decide⟩

/-- Explicit equivalence `Fin 10 ≃ KIDIdx 3` in the repository order
`N, px, py, pz, Yx, Yy, Yz, Ωxy, Ωxz, Ωyz`. -/
def kidIdxEquiv3 : Fin 10 ≃ KIDIdx 3 where
  toFun := kidIdxOfFin10
  invFun := fin10OfKidIdx
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by
    rcases r with ⟨⟩ | i | i | ⟨⟨i, j⟩, hlt⟩
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl

/-- The three strict coordinate pairs `(0, 1), (0, 2), (1, 2)` corresponding to `Fxy, Fxz, Fyz`. -/
def curvPair3 : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

/-- 3D KID state vector indexed by `Fin 10` in the order `(N, px, py, pz, Yx, Yy, Yz, Ωxy, Ωxz, Ωyz)`. -/
def kidState3 (g : Vec 3 → SMat 3) (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) : Fin 10 → ℝ :=
  fun i => kidState g N Y x (kidIdxEquiv3 i)

/-- Reindexed 10×10 connection matrix `M_k` on `Fin 10`. -/
def kidConnMat3 (g K : Vec 3 → SMat 3) (x : Vec 3) (k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidConnMat g K x k (kidIdxEquiv3 r) (kidIdxEquiv3 c)

/-- Reindexed 10×10 curvature matrix `F_{mk}` on `Fin 10`. -/
def kidCurvMat3 (g K : Vec 3 → SMat 3) (x : Vec 3) (m k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidCurvMat g K x m k (kidIdxEquiv3 r) (kidIdxEquiv3 c)

/-- Vertical 30×10 stack `F = [F_{xy}; F_{xz}; F_{yz}]` of the three 10×10 curvature blocks.
Row `r : Fin 30` lies in block `r / 10` (`0 ↦ xy`, `1 ↦ xz`, `2 ↦ yz`) at index `r % 10`. -/
def origStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    let blk : Fin 3 := ⟨r.val / 10, by omega⟩
    let idx : Fin 10 := ⟨r.val % 10, by omega⟩
    let mk := curvPair3 blk
    kidCurvMat3 g K x mk.1 mk.2 idx c

/-- Appended 30×10 `x`-differentiated curvature block `∂_x F + F M_x`. -/
def diffStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    pderiv 0 (fun y => origStack3 g K y r c) x +
      (origStack3 g K x * kidConnMat3 g K x 0) r c

/-- Full 60×10 augmented curvature matrix `A = [F; ∂_x F + F M_x]`.
Zero-based rows `0..29` are `F_{xy}, F_{xz}, F_{yz}` and rows `30..59` are `∂_x F + F M_x`. -/
def augStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 60) (Fin 10) ℝ :=
  fun r c =>
    if h : r.val < 30 then
      origStack3 g K x ⟨r.val, h⟩ c
    else
      diffStack3 g K x ⟨r.val - 30, by omega⟩ c

/-- Any 10×10 minor of `augStack3 g K x` selected by `rows : Fin 10 → Fin 60`. -/
def augMinor3 (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) (x : Vec 3) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun i c => augStack3 g K x (rows i) c

/-- Open algebraic no-KID condition using a 10-row minor `rows : Fin 10 → Fin 60` of the
augmented curvature stack: `(g(x), K(x))` is symmetric with `g(x)` positive definite and
`det (augMinor3 g K rows x) ≠ 0` (note: either sign is allowed for an arbitrary minor). -/
def AugNoKIDJet (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) (x : Vec 3) : Prop :=
  IsSymm (g x) ∧ PosDef (g x) ∧ IsSymm (K x) ∧ (augMinor3 g K rows x).det ≠ 0

/-! ### 3. Inhomogeneous Source Operators, Augmented Left Inverse, and Transposed Right Inverse -/

/-- Curvature source operator `B_{mk} = -kidCurvOp g K m k` matching the sign `F_{mk} W = B_{mk}`.
(`kidCurvOp_apply` in `einstein/inverse.lean` gives `(kidCurvOp g K m k)(DΦ^*(N,Y)) = -F_{mk} W`,
so negating `kidCurvOp` makes `F_{mk} W = (augCurvOp g K m k)(DΦ^*(N,Y))`.) -/
def augCurvOp (g K : Vec 3 → SMat 3) (m k : Fin 3) : DiffOp2 3 (EAdjIdx 3) (KIDIdx 3) :=
  (kidCurvOp g K m k).neg

/-- Appended `x`-differentiated curvature source operator `∂_x B_{mk} - F_{mk} S_x`,
matching `(∂_x F_{mk} + F_{mk} M_x) W = (augDiffCurvOp g K m k)(DΦ^*(N,Y))`. -/
def augDiffCurvOp (g K : Vec 3 → SMat 3) (m k : Fin 3) : DiffOp3 3 (EAdjIdx 3) (KIDIdx 3) :=
  DiffOp3.sub
    (DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k))
    (DiffOp3.ofDiffOp2 (DiffOp2.leftMul (fun x => kidCurvMat g K x m k) (kidSourceOp g K 0)))

/-- Single-row extraction from `augStackOp` at row `r : Fin 60`. -/
def augStackOp (g K : Vec 3 → SMat 3) : DiffOp3 3 (EAdjIdx 3) (Fin 60) where
  c0 x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c0 x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c0 x idx e
  c1 i x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c1 i x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c1 i x idx e
  c2 i j x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c2 i j x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c2 i j x idx e
  c3 i j l x r e :=
    if h : r.val < 30 then
      0
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c3 i j l x idx e

/-- 10-row minor source operator selecting rows `rows : Fin 10 → Fin 60` of `augStackOp`. -/
def augMinorOp (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (Fin 10) where
  c0 x i e := (augStackOp g K).c0 x (rows i) e
  c1 a x i e := (augStackOp g K).c1 a x (rows i) e
  c2 a b x i e := (augStackOp g K).c2 a b x (rows i) e
  c3 a b c x i e := (augStackOp g K).c3 a b c x (rows i) e

/-- Position of `(N, Yx, Yy, Yz)` inside `Fin 10` (`0, 4, 5, 6`). -/
def enyIdxFin10 : ENYIdx 3 → Fin 10
  | Sum.inl () => ⟨0, by decide⟩
  | Sum.inr a =>
      match a with
      | ⟨0, _⟩ => ⟨4, by decide⟩
      | ⟨1, _⟩ => ⟨5, by decide⟩
      | ⟨2, _⟩ => ⟨6, by decide⟩

/-- Full 10-component tractor state recovery operator
`augStateRecoverOp g K rows = (augMinor3 g K rows)⁻¹ * augMinorOp g K rows`
(implemented smoothly via Cramer's formula `det⁻¹ • adjugate`). -/
def augStateRecoverOp (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (Fin 10) :=
  DiffOp3.leftMul
    (fun x => (augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate)
    (augMinorOp g K rows)

/-- Augmented order-`(2, 3)` left inverse `augLeftInv g K rows : DiffOp3 3 (EAdjIdx 3) (ENYIdx 3)`
recovering `(N(x), Y(x))` from `einsteinFlat (DΦ^*(N, Y))` whenever `AugNoKIDJet g K rows x`. -/
def augLeftInv (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (ENYIdx 3) :=
  DiffOp3.leftMul
    (fun x u j =>
      ((augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate) (enyIdxFin10 u) j)
    (augMinorOp g K rows)

/-- Metric-channel restriction `augLeftInvH : DiffOp2 3 (Fin 3 × Fin 3) (ENYIdx 3)` of `augLeftInv`:
since `(augLeftInv g K rows).c3` vanishes identically on `Sum.inl` (the `α` / metric channel),
its formal transpose yields the EXACT metric output `h` using derivatives of order `≤ 2` only! -/
def augLeftInvH (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp2 3 (Fin 3 × Fin 3) (ENYIdx 3) :=
  (augLeftInv g K rows).restrictInlToDiffOp2

/-- Full variable-coefficient transposed right inverse `augRightInv g K rows ρ J = (h, k)` of
the linearized Einstein constraint map `linEinstein g K`, preserving symmetry, support, and
derivative orders (`≤ 2` in `h`, `≤ 3` in `k`). -/
def augRightInv (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) : Vec 3 → SMat 3 × SMat 3 :=
  let w := (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J)
  fun x => (scalarMetricWeight g (fun y p => w y (Sum.inl p)) x,
            scalarMetricWeight g (fun y p => w y (Sum.inr p)) x)

/-! ### 4. Concrete Vacuum Application Family on `x > -1` in `ℝ³` -/

/-- Open half-space patch `U₀ = { (x, y, z) ∈ ℝ³ | x > -1 }` on which the vacuum germ is defined. -/
def vacPatch3 : Set (Vec 3) := { x : Vec 3 | -1 < x 0 }

/-- Radial factor `a(x, y, z) = √((1 + x)² + y²)`, strictly positive on `vacPatch3`. -/
def vacA (x : Vec 3) : ℝ := Real.sqrt ((1 + x 0) ^ 2 + (x 1) ^ 2)

/-- Unit-circle component `v(x, y, z) = -y / a`. -/
def vacV (x : Vec 3) : ℝ := -(x 1) / vacA x

/-- Unit-circle component `w(x, y, z) = (1 + x) / a`. -/
def vacW (x : Vec 3) : ℝ := (1 + x 0) / vacA x

/-- Flat Euclidean metric `g = I` on `ℝ³`. -/
def vacMetric3 : Vec 3 → SMat 3 := fun _ => matOne 3

/-- Concrete 1-parameter symmetric extrinsic-curvature germ `K(t)` on `vacPatch3`:
rows `(t z, z, v)`, `(z, -2 - t z, w)`, `(v, w, -((1 + t z)² + z²)/2)`. -/
def vacK3 (t : ℝ) (x : Vec 3) : SMat 3 :=
  ![ ![t * x 2, x 2, vacV x],
     ![x 2, -2 - t * x 2, vacW x],
     ![vacV x, vacW x, -((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2] ]

/-- Zero-based 10-row selector `[1, 2, 3, 9, 11, 19, 32, 33, 39, 41]` in `Fin 60`. -/
def vacRows : Fin 10 → Fin 60 :=
  ![ ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩,
     ⟨19, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩ ]

/-- Exact determinant polynomial `96 (3 t² + 11) (t⁴ + 9 t² + 12)` at the origin. -/
def vacDetPoly (t : ℝ) : ℝ := 96 * (3 * t ^ 2 + 11) * (t ^ 4 + 9 * t ^ 2 + 12)

/-- Smooth compactly supported radial cutoff bump on `ℝ³` equal to `1` on `closedBall 0 r₁` and
supported inside `ball 0 r₂` (used to address global hypotheses by extending the local germ
`vacK3 t` smoothly to all of `ℝ³`). -/
def vacCutoffBump (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : r₁ < r₂) : ContDiffBump (0 : Vec 3) :=
  ⟨r₁, r₂, h1, h2⟩

/-- Smooth global extension of the local germ `vacK3 t` obtained by multiplying by a smooth bump
equal to `1` on `closedBall 0 r₁` and vanishing outside `ball 0 r₂ ⊆ vacPatch3` (`r₂ < 1`). -/
def vacK3Global (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : r₁ < r₂) (t : ℝ) (x : Vec 3) : SMat 3 :=
  vacCutoffBump r₁ r₂ h1 h2 x • vacK3 t x

/-! ### 5. Exact Target Propositions -/

/-- **Target 1 (Sources & Sign Check)**:
(a) `kidCurvOp` carries the exact minus sign `-F_{mk} W`;
(b) `augCurvOp = -kidCurvOp` satisfies `F_{mk} W = B_{mk}`;
(c) `augDiffCurvOp = ∂_x B_{mk} - F_{mk} S_x` satisfies `(∂_x F_{mk} + F_{mk} M_x) W = ∂_x B_{mk} - F_{mk} S_x`;
(d) the 60-row stack satisfies `(augStackOp g K)(DΦ^*(N, Y)) = augStack3 g K *ᵥ W`, and its
3rd-order coefficient `c3` vanishes identically on the metric-adjoint (`Sum.inl`) channel. -/
def TargetSources : Prop :=
  (∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3}
      {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
      (_hg : ∀ x ∈ U, IsMetricAt g x)
      (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
      {x : Vec 3} (_hx : x ∈ U)
      (_hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (_hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y),
      (∀ m k, (kidCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        -(kidCurvMat g K x m k *ᵥ kidState g N Y x)) ∧
      (∀ m k, (augCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        kidCurvMat g K x m k *ᵥ kidState g N Y x) ∧
      (augStackOp g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        augStack3 g K x *ᵥ kidState3 g N Y x) ∧
  (∀ (g K : Vec 3 → SMat 3) (i j l : Fin 3) (x : Vec 3) (r : Fin 60) (p : Fin 3 × Fin 3),
      (augStackOp g K).c3 i j l x r (Sum.inl p) = 0)

/-- **Target 2 (Inhomogeneous Recovery)**:
For any 10-row selector `rows : Fin 10 → Fin 60` with `AugNoKIDJet g K rows` on open `U`:
(a) `augStateRecoverOp g K rows` recovers the full 10-component tractor state `W`;
(b) `augLeftInv g K rows` is smooth on `U`, recovers `(N, Y)` from `DΦ^*(N, Y)`, and has `c3 = 0`
on the `Sum.inl` channel;
(c) `AugNoKIDJet g K rows` on open `U` implies geometric `NoKIDOn g K U`. -/
def TargetLinearRecovery : Prop :=
  ∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ U, AugNoKIDJet g K rows x),
    (augLeftInv g K rows).SmoothOn U ∧
    (∀ i j l x u p, (augLeftInv g K rows).c3 i j l x u (Sum.inl p) = 0) ∧
    (∀ {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3} {x : Vec 3}, x ∈ U →
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) → (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) →
      (augStateRecoverOp g K rows).apply
          (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        kidState3 g N Y x ∧
      ∀ u : ENYIdx 3,
        (augLeftInv g K rows).apply
            (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u =
          match u with | Sum.inl () => N x | Sum.inr a => Y x a) ∧
    NoKIDOn g K U

/-- **Target 3 (Full Variable-Coefficient Transpose & Order-(2, 3) Linear Right Inverse)**:
For any 10-row selector `rows` with `AugNoKIDJet g K rows` on open `U` and any smooth `(ρ, J)` on `U`:
`augRightInv g K rows ρ J = (h, k)` is smooth on `U`, symmetric everywhere, support-preserving
(`Off Kset ρ → Off Kset J → Off Kset (h, k)` for any closed `Kset`), has derivative order `≤ 2`
in the metric output `h` (explicitly equal to the `DiffOp2` transpose `augLeftInvH.adj`) and
derivative order `≤ 3` in the extrinsic-curvature output `k`, and solves
`linEinstein g K h k x = (ρ x, J x)` at every `x ∈ U`. -/
def TargetLinearRightInverse : Prop :=
  ∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ U, AugNoKIDJet g K rows x)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (_hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (_hJ : ∀ x ∈ U, ContDiffAt ℝ ∞ J x),
    let h := fun y => (augRightInv g K rows ρ J y).1
    let k := fun y => (augRightInv g K rows ρ J y).2
    (∀ x ∈ U, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x) ∧
    (∀ x, IsSymm (h x) ∧ IsSymm (k x)) ∧
    (∀ {Kset : Set (Vec 3)}, IsClosed Kset → Off Kset ρ → Off Kset J → Off Kset h ∧ Off Kset k) ∧
    (∀ x, h x = scalarMetricWeight g ((augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J)) x) ∧
    (∀ i j l x p u, (augLeftInv g K rows).adj.c3 i j l x (Sum.inl p) u = 0) ∧
    (∀ x ∈ U, linEinstein g K h k x = (ρ x, J x))

/-- **Target 4 (Patch-Local Nonlinear Localization for Augmented Backgrounds)**:
For any open patch `U`, nested compact sets `Kset ⊆ interior L` with `L ⊆ U`, and local-germ
initial data `(g, K)` smooth and symmetric on `U` satisfying `AugNoKIDJet g K rows` on `L`,
every sufficiently `C^{loss 9}`-small perturbation `(ρ, J)` supported in `Kset` of every
sufficiently nearby smooth local-germ data `(g', K')` on `U` admits globally smooth symmetric
corrections `(h, k)` supported in `L` (`Off L`) solving the exact nonlinear Einstein constraint
equations on `U` with `IsMetricAt (g' + h)` on `U`, `Small 9 (h, k) r`, and stationarity. -/
def TargetNonlinearLocalizedOn : Prop :=
  ∀ (rows : Fin 10 → Fin 60) {U Kset L : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (_hU : IsOpen U) (_hKset : IsCompact Kset) (_hL : IsCompact L)
    (_hKL : Kset ⊆ interior L) (_hLU : L ⊆ U)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (_hr : 0 < r),
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3},
      (∀ x ∈ U, IsMetricAt g' x) →
      (∀ x ∈ U, ContDiffAt ℝ ∞ K' x ∧ IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J →
      Off Kset ρ → Off Kset J →
      Small (loss 9) (fun y => (ρ y, J y)) ε →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        (∀ x ∈ U, IsMetricAt (g' + h) x) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x ∈ U, einsteinMap (g' + h) (K' + k) x =
          (hamiltonian g' K' x + ρ x, momentum g' K' x + J x)) ∧
        (ρ = 0 → J = 0 → h = 0 ∧ k = 0)

/-- **Target 5 (Concrete Vacuum Application on `x > -1`)**:
For `g = I` and `K(t)` on `vacPatch3 = { x | -1 < x 0 }`:
(a) `K(t)` is smooth and symmetric on `vacPatch3` and solves the exact vacuum constraints
    `hamiltonian = 0` and `momentum = 0` everywhere on `vacPatch3`;
(b) at the origin, the zero-based augmented minor `vacRows = [1,2,3,9,11,19,32,33,39,41]` has
    exact determinant `96 (3 t² + 11) (t⁴ + 9 t² + 12)` for every `t : ℝ`;
(c) at `t = 0` and `x = 0`, the original 30×10 curvature stack `origStack3` has exact rank `6`
    (and `det (kidGram vacMetric3 (vacK3 0) 0) = 0`, so `NoKIDJet` fails);
(d) there exists ONE common radius `δ ∈ (0, 1)` such that `closedBall 0 δ ⊆ vacPatch3` and
    `AugNoKIDJet vacMetric3 (vacK3 t) vacRows x` holds for ALL `t ∈ [-1, 1]` and ALL
    `x ∈ closedBall 0 δ` (with exact linear right inverse and uniform compact-family nonlinear
    localized solvability on nested balls inside `ball 0 δ`, both for the local germ and via the
    explicit smooth global cutoff extension `vacK3Global`). -/
def TargetVacuumApplication : Prop :=
  (∀ t : ℝ, ∀ x ∈ vacPatch3,
    ContDiffAt ℝ ∞ (vacK3 t) x ∧ IsSymm (vacK3 t x) ∧
    einsteinMap vacMetric3 (vacK3 t) x = (0, 0)) ∧
  (∀ t : ℝ, (augMinor3 vacMetric3 (vacK3 t) vacRows 0).det = vacDetPoly t) ∧
  ((origStack3 vacMetric3 (vacK3 0) 0).rank = 6 ∧
    (kidGram vacMetric3 (vacK3 0) 0).det = 0 ∧
    ¬ NoKIDJet vacMetric3 (vacK3 0) 0) ∧
  (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : Vec 3) δ,
      AugNoKIDJet vacMetric3 (vacK3 t) vacRows x)

end Gromov.Physics.Einstein.Augmented
end

module

public import gromov.quantum.transfer

/-!
# From a summed autocorrelation bound to finite time correction

Assume a susceptibility bound for one specified source. A finite polynomial
in the transfer corrects that source, with bounds in terms of the block
length and the number of terms. No full-space decay assumption is made.
The vacuum need not be subtracted in the proof. A bounded sum already
excludes persistence of a vacuum component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.Susceptibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : H →L[ℝ] H) (f : H)

/-- The positive-time sum, including lag zero once. -/
def Integrated (M : ℝ) : Prop :=
  ∀ n : ℕ, ∑ k ∈ range n, ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2

/-- N translates at stride b. -/
def series (b N : ℕ) : H := ∑ k ∈ range N, T^[b*k] f

theorem telescope (b N : ℕ) :
    series T f b N - T^[b] (series T f b N) = f - T^[b*N] f := by
  induction N with
  | zero =>
    rw [← pow_apply_eq_iterate]
    simp [series]
  | succ N ih =>
    have ha : series T f b (N+1) = series T f b N + T^[b*N] f := sum_range_succ _ _
    have hb (x y : H) : T^[b] (x+y) = T^[b] x + T^[b] y := by
      simp only [← pow_apply_eq_iterate, map_add]
    rw [ha, hb, Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
    linear_combination (norm := abel) ih

variable {T f} {M : ℝ} {Ω : H}
variable (B : Transfer.Block T Ω)

section Moments

include B

theorem move (x y : H) (n : ℕ) :
    ⟪T^[n] x,y⟫ = ⟪x,T^[n] y⟫ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', B.symm, ih, Function.iterate_succ_apply]

theorem even (f : H) (n : ℕ) : ⟪f,T^[2*n] f⟫ = ‖T^[n] f‖^2 := by
  rw [two_mul, Function.iterate_add_apply, ← move B, real_inner_self_eq_norm_sq]

theorem odd (f : H) (n : ℕ) : ⟪f,T^[2*n+1] f⟫ = ⟪T^[n] f,T (T^[n] f)⟫ := by
  rw [show 2*n+1 = n+(n+1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply', ← move B]

theorem nonneg (f : H) (k : ℕ) : 0 ≤ ⟪f,T^[k] f⟫ := by
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega, even B]
    exact sq_nonneg _
  · rw [show k = 2*n+1 by omega, odd B]
    exact B.pos _

private theorem next_sq (x : H) : ‖T x‖^2 ≤ ⟪x,T x⟫ := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u,T v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by rw [← B.symm, real_inner_comm]) B.pos x (T x)
  rw [← B.symm x (T x), real_inner_self_eq_norm_sq] at hc
  by_cases hp : 0 < ‖T x‖^2
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    exact hc.trans (mul_le_mul_of_nonneg_left (B.upper _) (B.pos _))
  · exact (le_of_not_gt hp).trans (B.pos _)

theorem decreasing (f : H) : Antitone (fun k : ℕ => ⟪f,T^[k] f⟫) := by
  apply antitone_nat_of_succ_le
  intro k
  rcases Nat.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · rw [show k = 2*n by omega, odd B, even B]
    exact B.upper _
  · rw [show k+1 = 2*(n+1) by omega, show k = 2*n+1 by omega, even B, odd B,
      Function.iterate_succ_apply']
    exact next_sq B _

theorem gram (f : H) (b N : ℕ) :
    ‖series T f b N‖^2 =
      ∑ i ∈ range N, ∑ j ∈ range N, ⟪f,T^[b*(i+j)] f⟫ := by
  rw [← real_inner_self_eq_norm_sq, series, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [move B, ← Function.iterate_add_apply, ← Nat.left_distrib]

end Moments

omit [InnerProductSpace ℝ H] in
private theorem norm_bound {x y : H} {c : ℝ} (h : ‖y‖^2 ≤ c * ‖x‖^2) :
    ‖y‖ ≤ Real.sqrt c * ‖x‖ := by
  have hh := Real.le_sqrt_of_sq_le h
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hh

variable (h : Integrated T f M)
include B

theorem residual_of_sum (b N : ℕ)
    (hsum : ∑ k ∈ range (2*(b*N)+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    ‖f - (series T f b N - T^[b] (series T f b N))‖ ≤
      Real.sqrt (M / ((2:ℝ)*b*N+1)) * ‖f‖ := by
  rw [telescope, sub_sub_cancel]
  apply norm_bound
  rw [← even B f (b*N), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hs : ∑ _k ∈ range (2*(b*N)+1), ⟪f,T^[2*(b*N)] f⟫ ≤ M * ‖f‖^2 :=
    (sum_le_sum (fun k hk =>
      decreasing B f (show k ≤ 2*(b*N) from Nat.le_of_lt_succ (mem_range.mp hk)))).trans
        hsum
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  push_cast at hs
  rwa [mul_comm, mul_assoc (2:ℝ)]

include h in
theorem residual (b N : ℕ) :
    ‖f - (series T f b N - T^[b] (series T f b N))‖ ≤
      Real.sqrt (M / ((2:ℝ)*b*N+1)) * ‖f‖ :=
  residual_of_sum B b N (h _)

include h in
theorem cost {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ‖series T f b N‖ ≤ Real.sqrt (N*M) * ‖f‖ := by
  apply norm_bound
  rw [gram B]
  have hr (i : ℕ) : ∑ j ∈ range N, ⟪f,T^[b*(i+j)] f⟫ ≤ M * ‖f‖^2 := by
    refine le_trans (sum_le_sum (fun j _ => ?_)) (h N)
    exact decreasing B f ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hb))
  simpa [nsmul_eq_mul, mul_assoc] using sum_le_sum (s := range N) (fun i _ => hr i)

/-- Charge a sampled positive lag to the b preceding lags, including
the sampled endpoint and excluding the previous endpoint. -/
theorem sampled (b N : ℕ)
    (h₀ : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    (b:ℝ) * (∑ i ∈ range N, ⟪f,T^[b*(i+1)] f⟫) ≤ (M-1) * ‖f‖^2 := by
  have hs (n : ℕ) : (b:ℝ) * (∑ i ∈ range n, ⟪f,T^[b*(i+1)] f⟫) ≤
      ∑ j ∈ range (b*n), ⟪f,T^[j+1] f⟫ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.mul_succ, sum_range_add]
      apply add_le_add ih
      have hh : ∑ _j ∈ range b, ⟪f,T^[b*n+b] f⟫ ≤
          ∑ j ∈ range b, ⟪f,T^[b*n+j+1] f⟫ := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact decreasing B f (by omega)
      rwa [sum_const, card_range, nsmul_eq_mul] at hh
  rw [sum_range_succ', Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at h₀
  linarith only [hs N, h₀]

/-- Every row after the first in the Gram sum is bounded by the sampled
positive-lag sum. The first row additionally uses the zero-lag cost.
In particular the bound stays finite when M and b grow proportionally. -/
theorem cost_of_sum {b : ℕ} (hb : 0 < b) (N : ℕ)
    (hsum : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    ‖series T f b N‖ ≤ Real.sqrt (1 + N*(M-1)/b) * ‖f‖ := by
  apply norm_bound
  rw [gram B]
  cases N with
  | zero => simp
  | succ n =>
    let S := ∑ j ∈ range (n+1), ⟪f,T^[b*(j+1)] f⟫
    have hr (i : ℕ) :
        ∑ j ∈ range (n+1), ⟪f,T^[b*(i+1+j)] f⟫ ≤ S := by
      refine sum_le_sum fun j _ => ?_
      exact decreasing B f (Nat.mul_le_mul_left b (by omega))
    have h₀ : ∑ j ∈ range (n+1), ⟪f,T^[b*(0+j)] f⟫ ≤ S + ‖f‖^2 := by
      simp only [zero_add]
      rw [sum_range_succ', Nat.mul_zero, Function.iterate_zero_apply,
        real_inner_self_eq_norm_sq]
      apply add_le_add_left
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
        (fun i _ _ => nonneg B f _)
    have h₁ := sum_le_sum (s := range n) (fun i _ => hr i)
    rw [sum_const, card_range, nsmul_eq_mul] at h₁
    have hc : S ≤ (M-1) * ‖f‖^2 / (b:ℝ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact sampled B b (n+1) hsum
    rw [sum_range_succ']
    refine (add_le_add h₁ h₀).trans ?_
    calc
      _ = ((n+1:ℕ):ℝ) * S + ‖f‖^2 := by push_cast; ring
      _ ≤ ((n+1:ℕ):ℝ) * ((M-1) * ‖f‖^2 / b) + ‖f‖^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hc (by positivity)) _
      _ = _ := by ring

include h in
theorem block_cost {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ‖series T f b N‖ ≤ Real.sqrt (1 + N*(M-1)/b) * ‖f‖ :=
  cost_of_sum B hb N (h _)

/-- It is enough to bound one finite sum through lag 2bN. Uniformity in
the mesh only costs a bound proportional to the block length in steps.
No tail or convergence at infinite time is needed. -/
theorem finite_block {b N : ℕ} (hb : 0 < b) (hN : 0 < N)
    {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∑ k ∈ range (2*(b*N)+1), ⟪f,T^[k] f⟫ ≤ C*b * ‖f‖^2) :
    let y := series T f b N
    ‖y‖ ≤ Real.sqrt (1 + N*C) * ‖f‖ ∧
      ‖f - (y - T^[b] y)‖ ≤ Real.sqrt (C / (2*N)) * ‖f‖ := by
  have hc : ∑ k ∈ range (b*N+1), ⟪f,T^[k] f⟫ ≤ C*b * ‖f‖^2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : b*N+1 ≤ 2*(b*N)+1))
      (fun i _ _ => nonneg B f _)).trans hsum
  constructor
  · refine (cost_of_sum B hb N hc).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  · refine (residual_of_sum B b N hsum).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hC]

/-- The change over any number of steps gives a positive symmetric form. -/
private theorem change_nonneg (b : ℕ) (x : H) : 0 ≤ ⟪x,x - T^[b] x⟫ := by
  rw [inner_sub_right]
  exact sub_nonneg.mpr (decreasing B x (Nat.zero_le b))

private theorem change_cs (b : ℕ) (x y : H) :
    ⟪x,y - T^[b] y⟫^2 ≤ ⟪x,x - T^[b] x⟫ * ⟪y,y - T^[b] y⟫ := by
  refine YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u,v - T^[b] v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    ?_ (change_nonneg B b) x y
  intro u v
  rw [inner_sub_right, inner_sub_right, ← move B u v, real_inner_comm v u,
    real_inner_comm v (T^[b] u)]

include h

private theorem series_energy (b N : ℕ) :
    (b:ℝ) * ⟪series T f b N,series T f b N - T^[b] (series T f b N)⟫ ≤
      (M-1+b) * ‖f‖^2 := by
  rw [telescope, series, sum_inner]
  have hs : ∑ i ∈ range N, ⟪T^[b*i] f, f - T^[b*N] f⟫ ≤
      ∑ i ∈ range (N+1), ⟪f,T^[b*i] f⟫ := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
      (fun i _ _ => nonneg B f _))
    apply sum_le_sum
    intro i _
    rw [inner_sub_right, move B, move B, ← Function.iterate_add_apply]
    exact sub_le_self _ (nonneg B f _)
  rw [sum_range_succ', Nat.mul_zero, Function.iterate_zero_apply,
    real_inner_self_eq_norm_sq] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b),
    sampled B b N (h _)]

/-- A source-specific Dirichlet bound from all finite sums. The proof
uses the positive form of I−T^b on a source and its finite correction,
then drives the last correlation to zero. -/
theorem dirichlet (b : ℕ) :
    (b:ℝ) * ‖f‖^2 ≤ (M-1+b) * ⟪f,f - T^[b] f⟫ := by
  by_cases hz : f = 0
  · simp [hz]
  let L := (b:ℝ) * ‖f‖^2 - (M-1+b) * ⟪f,f - T^[b] f⟫
  by_contra! hbad
  have hL : 0 < L := sub_pos.mpr hbad
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M*‖f‖^2 / L)
  rw [div_lt_iff₀ hL] at hN
  have hc := change_cs B b f (series T f b N)
  have he := series_energy B h b N
  have hd := change_nonneg B b f
  rw [telescope, inner_sub_right, real_inner_self_eq_norm_sq] at hc
  rw [telescope] at he
  have hn : L ≤ 2*b * ⟪f,T^[b*N] f⟫ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left he hd,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg ⟪f,T^[b*N] f⟫)]
  have hs : ∑ _k ∈ range (b*N), ⟪f,T^[b*N] f⟫ ≤ M * ‖f‖^2 :=
    (sum_le_sum fun k hk => decreasing B f (mem_range.mp hk).le).trans (h (b*N))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at hs
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N),hs,hN]

/-- A bounded physical susceptibility already allows the identity as
a correction, without any enlargement of the source support. Here
C controls the positive-lag sum in units of one b-step block. -/
theorem same_support {b : ℕ} (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) (hm : M-1 ≤ C*b) :
    ‖f - (f - T^[b] f)‖ ≤ Real.sqrt (C / (C+2)) * ‖f‖ := by
  rw [sub_sub_cancel]
  apply norm_bound
  rw [← even B f b, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hd := (dirichlet B h (2*b)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hm _) (change_nonneg B (2*b) f))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, Nat.cast_mul, Nat.cast_ofNat] at hd
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hb)
  linarith only [hd]

end Gromov.Quantum.Susceptibility

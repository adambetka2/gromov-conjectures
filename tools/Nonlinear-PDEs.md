# Exact nonlinear pullback equations

The baseline is `507fc58499f0b5b9ca2b2e4f6a59b3dd31a0f45a`.
The original toolchain and patched Mathlib pin are unchanged.

## Symmetric cubic tensor

`Gromov.Nonlinear.Cubic.exists_exact_cubic_immersion` realizes any smooth
symmetric covariant cubic tensor on ℝⁿ as the pullback of the fixed tensor
∑ₐ (dyₐ)⊗³ on ℝ^(28n³+2n). The source is all of ℝⁿ. No smallness, positivity,
or genericity is assumed. The conclusion quantifies over all three tangent
vectors independently; the map and its differential are injective. This is
exact realization, not local openness at arbitrary given immersions or a sharp
ambient dimension theorem.

The construction uses the differential product rule. On any tangent vector,
write d for evaluation of differentials on that vector. Then

    a db dc de = d(ab) dc de
      − (da / 2) [d(bc) de + d(be) dc − d(ce) db].

Each product of three differentials is a signed sum of seven cubes by
polarization, with the factor 1/6 absorbed into its first argument. Apply
this to each coefficient of the tensor and to the coordinate differentials.
Append each coordinate and its negative, which cancel in the cubic pullback
while furnishing injectivity. Symmetric trilinear polarization converts
the resulting diagonal identity to the full tensor identity.
The relative theorem `exists_relative_cubic_lift` also realizes arbitrary changes
while fixing the canonical immersion pointwise wherever the coefficients are unchanged.

For classical context, see Hông Vân Lê,
[Monotone invariants and embeddings of statistical manifolds, §5.3](https://arxiv.org/pdf/math/0506163#page=15),
which states Gromov’s symmetric-cubic immersion theorem with a much smaller
ambient dimension. This module formalizes the explicit Cartesian
construction and its relative lifting property, not the general manifold
theorem or an improvement of its dimension bound.

## Exact alternating two-form

`Gromov.Nonlinear.ExactTwoForm.exists_exact_symplectic_immersion` takes the
smooth components of a one-form α=∑ᵢ aᵢ(x)d xᵢ on ℝⁿ and realizes dα as
the pullback of the fixed symplectic form ∑ᵢ d pᵢ ∧ d qᵢ on ℝ²ⁿ. It checks
the full bilinear form at all points. The proof formalizes the classical
cotangent graph x↦(x,a(x)); it does not assume that α or dα is nondegenerate
or claim a solution when the input has no global primitive.

## Reproduce

With the original `lean-toolchain` installed, build and replay the audited
roots and all their transitive dependencies:

    ./bootstrap.sh +Gromov.Nonlinear.Cubic +Gromov.Nonlinear.ExactTwoForm
    ./tools/verification/check-nonlinear.sh

The checker script prints the compiler and dependency revisions, audits the
axioms of the three named theorems, and runs standalone export checks with
Lean, Lean's paranoid kernel, con-leche, and con-ron. It does not check other
theorems in the baseline project.

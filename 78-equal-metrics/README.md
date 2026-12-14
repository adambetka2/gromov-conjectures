# 78 · Approximation by maps with a common metric

**Proposed target.** We want to know for which $n,k,q$ every continuous $k$-tuple $f_i:M^n\to\mathbb R^q$ can be approximated in $C^0$ by smooth maps $F_i$ satisfying

$$
F_1^*\delta=F_2^*\delta=\cdots=F_k^*\delta.
$$

This is the smooth part of [Gromov’s question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69). He gives some ranges for $C^1$ maps and analytic pairs. We found no full classification in our [14 December 2026 review](../tools/FRONTIERS.md). We have no Lean proof of this target.

## Why start with two maps?

We can write the difference of the two metrics as one pullback,

$$
F_1^*\delta-F_2^*\delta=(F_1,F_2)^*(\delta\oplus(-\delta)).
$$

This puts the pair equation within reach of the [indefinite target calculations for 42](../42-curved-targets/README.md). We would first test whether we can drive the residual to zero while keeping both maps close to their respective starting maps. The inverse works near regular maps. We have no estimate putting zero within the attainable neighborhood for an arbitrary starting pair.

Our [multiplicity theorem](../77-multiplicity/README.md) provides many maps near one immersion. Here the prescribed maps can be far apart. For $k>2$ the metric differences share the first map, so we would also need simultaneous corrections.

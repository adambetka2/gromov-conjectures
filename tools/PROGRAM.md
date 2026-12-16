# What can we change, and what can we detect?

[Results](../README.md) · [Local inverses](Gromov/Unification/README.md) · [Einstein data](FREEDOM.md) · [Yang–Mills](../ym-mass-gap/README.md)

Our starting question was whether different bends of an immersed spacetime could look identical to someone measuring only distances along it. We now have three ways to make the question precise. Each involves a choice of what we observe and a test for what the observation loses.

## 1. Which changes of geometry can we prescribe?

Write $L=D\Phi$ at the map of interest. A right inverse $R$ gives two identities.

$$
LR=I,\qquad P=I-RL,\qquad P^2=P,\qquad \operatorname{im}P=\ker L.
$$

We use $R$ to change the measured data and $P$ to move while preserving them to first order. To infer rigidity we must analyze the latter motions modulo symmetries. To obtain genuine nonlinear freedom we must also control the error of linearization. [Localized bendings](Gromov/Bendings/README.md) and [nonlinear constraint coordinates](NONLINEAR.md) do this under different hypotheses.

One way to find $R$ is to let $A$ send a finite jet of an adjoint field $u$ to the differentiated equations for $L^*u$, and let $E$ extract $u$ at the point. In finite dimensions

$$
E(\ker A)=0\quad\Longleftrightarrow\quad E=BA\ \text{for some linear }B.
$$

Indeed $B(Az)=Ez$ is then well defined on the image and extends linearly. This pointwise argument leaves smooth dependence, uniform order and control near rank loss to be proved. When a smooth differential recovery rule $BL^*=I$ exists, formal transposition gives $R=B^*$. Reconstructing every derivative of $u$ can cost more than recovering its value.

**Three tests of this idea.** The [two proofs for the second-order metric operator](../higher-order-pde/AXIS.md) keep one finite rule across the whole source. For [smooth curved targets](../42-curved-nonlinear/Gromov/CurvedNonlinear/Next42/README.md) we can sometimes exclude a persistent defect even while another obstruction remains. For [Einstein data](VACUUM.md), differentiating the equations once restores missing rank in a vacuum example. The [projected Taylor calculation](PROJECTED.md) then predicts which sources pay for a near symmetry.

### Why eleven dimensions entered the question

A spacetime metric in four dimensions has ten components. Eleven is the first target dimension strictly above that count. In signature $(10,1)$ we have [short lifting on the regular class](../lorentzian-lifting/Gromov/Lorentz/LorentzianLifting.lean#L273). The [seven null bends](../local-and-decomp/Gromov/LocalDecomp/SpacetimeGerm/Statement.lean) give a regular intrinsically flat germ. A [finite-order inverse on a ball](../local-and-decomp/Gromov/LocalDecomp/SpacetimeGerm/Machine.lean) lets us apply the [local embedding argument](../local-and-decomp/Gromov/LocalDecomp/PseudoEmbed.lean#L322) to every smooth metric germ of signature $(3,1)$. The outstanding smooth case $11\to67$ of item 42 has **source** dimension eleven and is a different question.

There is a useful check on the physics. Suppose an action depends on the immersion only through its metric. Write $e$ for its metric Euler–Lagrange expression. On a regular patch the immersion equation $L^*e=0$ forces $e=R^*L^*e=0$ by testing with compactly supported variations. So the freedom to bend by itself supplies neither a new force law nor an energy scale. A proposed physical effect needs additional structure and an observable that can distinguish it.

## 2. Can finite observations recover the geometry?

The [flat Einstein solver](../physics-constraints/Gromov/Physics/Einstein/FlatCorrection/Solver.lean#L154) separates ten obstruction moments. On a particular varying vacuum background, [ten weighted measurements](THREE.md) and the norm of the source control the cost of a repair. Yet on the same nonlinear constraint surface, [any finite collection of continuous measurements](FREEDOM.md) can miss two solutions with quantitatively separated curvature components. The distinction is between estimating the cost of reaching a fibre and identifying a point in it.

## 3. Does a quantum excitation survive at a physical scale?

For the Osterwalder–Schrader (OS) form, first quotient out zero-norm observations and complete. Then restrict the positive transfer operator to $v\perp\Omega$, where $\Omega$ is the vacuum. On this space a one-step bound at spacing $a$ and physical rate $\delta$ reads

$$
\langle v,(I-T_a)v\rangle \ge (1-e^{-\delta a})\lVert v\rVert^2.
$$

The [Dirichlet formulation](../ym-mass-gap/YMMassGap/Lattice/MassGapTransfer.lean) makes a useful comparison with the PDE problem. In each case we must identify the directions that genuinely matter and estimate them uniformly. The classical adjoint, gauge directions, OS null space and vacuum line are distinct objects. No theorem here transfers classical rigidity into a quantum gap.

There are **two bounds to earn**. We want sufficiently fast decay to give a positive physical gap. We also need some fluctuation to remain at positive physical time. [Sampling a given semigroup](ym-crossover/README.md) shows why the old abstract crossover assumption can hide the entire first bound. [Survival](../ym-mass-gap/YMMassGap/Lattice/Survival.lean) shows why a one-step estimate can be too strong for the second. With convergence of the specified correlations, if a centered vector survives and $m_k$ are proven one-step rates, then

$$
m_k < C a_k \quad\text{eventually}.
$$

Our Wilson estimate $m_k=-\log(72\beta_k)$ therefore rules out a surviving limit along any sequence staying uniformly below $1/72$. This tests one range of one estimate. It gives no critical coupling and leaves the weak-coupling problem open.

## What the tests showed

| Starting point | Result | Remaining question |
| --- | --- | --- |
| [Wilson observables](../ym-mass-gap/YMMassGap/Lattice/Excitation.lean) | The centered spatial plaquette has positive OS norm throughout the proved interval. Its one-step correlation is positive on a smaller interval. | Can a renormalized observable keep a nonzero correlation at a fixed physical time as the spacing shrinks? |
| [Block estimates](../ym-mass-gap/YMMassGap/Lattice/Survival.lean) | A fixed coupling in the proved interval rules out survival under the stated convergence assumptions. | For integer blocks with $b_k a_k\to\tau>0$, can we bound the centered block transfer by a contraction independent of the mesh while retaining a nonzero signal? |
| [Higher curvature derivatives](../physics-constraints/Gromov/Physics/YangMills/Prolonged.lean) | A cubic connection loses rank in the first test and recovers it with $D_A^2F_A$. The resulting right inverse is gauge-covariant. | Which higher derivatives suffice at other singular connections? |
| [Weak Gauss law](../physics-constraints/Gromov/Physics/YangMills/WeakGauss.lean) | Three charges obstruct flat recovery. Along a specific family, each fixed charged source costs order $1/\lvert\varepsilon\rvert$ in the solution norm. | Which costs persist for nonlinear corrections in weak norms? |
| [Smooth item 42](../42-curved-nonlinear/Gromov/CurvedNonlinear/Eleven.lean) | The moving obstruction is excluded at $11\to67$. A failure would have to be persistent. | Can we produce a universal multiplier that stays nonzero upon projection to the flat case? |

For a continuum claim we still need independently specified lattice dynamics and observable maps, a nontrivial limit, continuity at zero, the required field theory axioms and a uniform positive physical gap. The [Jaffe–Witten statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) covers every compact simple gauge group.

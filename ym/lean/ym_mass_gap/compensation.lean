module

public import ym_mass_gap.compensation.split
public import ym_mass_gap.compensation.flow
public import ym_mass_gap.compensation.controls

/-! How much of an excitation's cost the vacuum can cancel.

For a lattice Hamiltonian `(s/2) E + (1/s) B` the mass of an excitation is the
sum of an electric and a magnetic part, each measured against the vacuum, and
the slope of the mass in the logarithm of the squared coupling is their
difference. The magnetic part can be negative. The vacuum then gives back part
of the electric cost. If it gives back at most a fixed fraction, the mass obeys
a power law in the coupling. With the fraction of asymptotic scaling it obeys
the scaling law. If the gap closes at a positive coupling the cancellation is
complete there in the limit.

The identities are proved for bounded symmetric operators and a differentiable
branch of unit eigenvectors. The laws are proved for real functions. A crossing
of two levels and the scaling law are controls. The bound on the fraction for
a gauge theory is open. The strain identity of `ym/notes/compensation.md` is
proved there on paper. -/

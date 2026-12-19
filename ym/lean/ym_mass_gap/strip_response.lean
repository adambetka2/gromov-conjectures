module

public import ym_mass_gap.strip_response.benchmark
public import ym_mass_gap.strip_response.corridor
public import ym_mass_gap.strip_response.control
public import ym_mass_gap.strip_response.energy
public import ym_mass_gap.strip_response.critical
public import ym_mass_gap.strip_response.guard
public import ym_mass_gap.strip_response.endpoint

/-! The response of the pressure to the coupling, for lattice gauge theories
with any compact group. On blocks of length 3^(k+1) a gap at every coupling up
to B is equivalent to each of four statements. The blocks absorb increases of
the coupling with a divergent sum. The response of the pressure in the
corridor between 1/2000 and 3/2000 has a bound with divergent inverse sum. The
difference of the mean energies of two tori has such a bound there. The larger
partition function has no zero in discs around the couplings of the corridor
and a quotient of partition functions is bounded on them, where the discs may
shrink like the inverse logarithm of the size. Without input the discs have
the radius of the inverse volume and the response the size of the volume.

A soft coupling has a least one below it and carries one corridor crossing
for each block, with summable lengths. A solvable benchmark fixes the width of
the strip of couplings and shows that it is proportional to the one-loop
coefficient, which vanishes for an abelian group. Two model controls show that
the criteria accept an asymptotically free mass law and that the structural
facts alone do not exclude a critical coupling.

The estimate itself is open for every non-abelian group. Under it the
calibrated couplings of `Final.from_calibration` tend to infinity. -/

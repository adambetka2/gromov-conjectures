module

public import ym_mass_gap.torus.chain
public import ym_mass_gap.torus.grid
public import ym_mass_gap.torus.box
public import ym_mass_gap.torus.su2
public import ym_mass_gap.torus.spectrum
public import ym_mass_gap.torus.plaquette
public import ym_mass_gap.torus.couplings
public import ym_mass_gap.torus.limit
public import ym_mass_gap.torus.scaling
public import ym_mass_gap.torus.resolution
public import ym_mass_gap.torus.cubes
public import ym_mass_gap.torus.bulk
public import ym_mass_gap.torus.ladder
public import ym_mass_gap.torus.carry
public import ym_mass_gap.torus.zeros
public import ym_mass_gap.torus.blocking
public import ym_mass_gap.torus.higgs
public import ym_mass_gap.torus.sector
public import ym_mass_gap.torus.continuation
public import ym_mass_gap.torus.strip
public import ym_mass_gap.torus.factors
public import ym_mass_gap.torus.flat
public import ym_mass_gap.torus.weak
public import ym_mass_gap.torus.gauge

/-! Finite-volume results for gauge theories on the four-torus, for the Haar
integrals of every compact gauge group and at every coupling. One passed box
controls all larger ones, and a box passes exactly when the partition function
of large cubes is a volume term up to a vanishing error. A theory with a gap
keeps it along a path of actions as long as the partition functions have no
zeros nearby, or as long as the vacuum energy continues analytically and
bounds them. The same bounds at complex physical size are uniform in the
cutoff. The bounds themselves and the continuum theory remain inputs. -/

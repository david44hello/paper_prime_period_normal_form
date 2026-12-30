-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Variational
public import PrimePeriod.Return
public import PrimePeriod.RigidityTaylor
@[expose] public section
namespace PrimePeriod.Rigidity

/-- For positive period, nonzero exponent, positive analytic periodic weight
and mean-zero analytic periodic drift and potential, the dense formal loop
hypothesis of Proposition 2.1 forces the drift and potential to vanish. -/
theorem proposition21 : Proposition21 :=
  rigidity_of_taylor_and_return taylor_gap (return_map analytic_flow)

end PrimePeriod.Rigidity

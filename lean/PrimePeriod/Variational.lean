-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.InitialFlow
public import PrimePeriod.AnalyticFlow
public import PrimePeriod.Cost
public import PrimePeriod.RigidityStraight
public import PrimePeriod.CornerGap
public import PrimePeriod.FieldGap
public import PrimePeriod.RiseGap
public import PrimePeriod.StrictGap
public import PrimePeriod.SideGap
@[expose] public section
namespace PrimePeriod.Rigidity

theorem initial_flow : InitialFlowGap := Initial.initial_flow analytic_flow

theorem rigidity_of_taylor_and_return (ht : TaylorGap) (hr : ReturnMapGap) : Proposition21 :=
  proposition21_of_flows Crossing.lemma31 initial_flow ht lift_of_shooting hr
    proveFieldGap proveCornerGap proveRiseGap proveSideGap proveStrictGap

end PrimePeriod.Rigidity

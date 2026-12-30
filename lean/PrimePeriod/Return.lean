-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Flow
public import PrimePeriod.RigidityShooting
public import PrimePeriod.ReturnClosed

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity
open Set Filter Real PrimePeriod.Crossing
open scoped Topology

open ReturnIVP in
/-- Analytic displacement and integrated action near a periodic extremal,
with a global Jacobi field for the initial-velocity derivative. -/
theorem return_map (h : FlowPrinciple) : ReturnMapGap := by
  intro μ T c V H W v hr hv
  obtain ⟨B,h₂⟩ := exists_box h hr hv (T+T)
  have hb : Icc 0 (T+T) ⊆ B.I :=
    (convex_iff_ordConnected.mp B.cv).out B.zero h₂
  have ht : T ∈ B.I := hb ⟨hr.period.le,le_add_of_nonneg_right hr.period.le⟩
  exact ⟨{
    domain := B.D
    opened := B.opened
    base := B.base
    shift := B.shift T
    mismatch := B.mismatch T
    integral := B.integral T
    curve := B.curve hr.period
    posAnalytic := B.shift_analytic ht
    velAnalytic := B.mismatch_analytic ht
    actAnalytic := B.integral_analytic ht
    tangent := tangent h hr hv B ht
    test := B.test h hr hb
    solve := fun _ hz hp hq => B.solve h hr hb hz hp hq
    flow := fun _ hz _ _ => B.flow h hr hb hz
  }⟩

end PrimePeriod.Rigidity

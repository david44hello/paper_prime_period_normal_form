-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod.Rigidity

/-- Autonomous analytic flow along a given solution on a compact time interval.
Adjoin time and constant parameters to handle nonautonomous equations. -/
def FlowPrinciple : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (u : ℝ → E) (T : ℝ), 0 < T →
    (∀ x, AnalyticAt ℝ F x) →
    (∀ x ∈ Icc 0 T, HasDerivAt u (F (u x)) x) →
    ∃ (V : Set E) (r : ℝ) (φ : E → ℝ → E), IsOpen V ∧ u 0 ∈ V ∧ 0 < r ∧
      (∀ v ∈ V, φ v 0 = v) ∧
      (∀ v ∈ V, ∀ t ∈ Ioo (-r) (T+r), AnalyticAt ℝ (Function.uncurry φ) (v,t) ∧
        HasDerivAt (φ v) (F (φ v t)) t) ∧
      (∀ v ∈ V, ∀ w : ℝ → E, w 0 = v →
        (∀ x ∈ Icc 0 T, HasDerivAt w (F (w x)) x) →
        ∀ x ∈ Icc 0 T, φ v x = w x)

end PrimePeriod.Rigidity

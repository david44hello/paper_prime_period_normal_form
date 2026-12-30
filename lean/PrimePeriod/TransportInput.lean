-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
namespace PrimePeriod
def MovingIntegralRule : Prop :=
  ∀ (g h : ℝ → ℝ → ℝ), Continuous (Function.uncurry g) →
    Continuous (Function.uncurry h) →
    (∀ x y, HasDerivAt (fun r ↦ g r y) (h x y) x) →
    (∀ x, g x x = 0) →
    let F := fun z : ℝ × ℝ ↦ ∫ s in z.1..z.2, g z.1 s
    ContDiff ℝ 1 F ∧ ∀ x y p : ℝ, fderiv ℝ F (x,y) (1,p) =
      p * g x y + ∫ s in x..y, h x s
end PrimePeriod

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.PrimitiveBridge
@[expose] public section
noncomputable section
namespace PrimePeriod.Primitive.Bridge
open PrimePeriod.Passage

theorem effective {G : Grid} {J : Finite G} {q : ℝ → Square}
    (h : ReducedSteps G) (hj : ScaledStationary J)
    (hc : TaylorLimit G J.L (fun x ↦ (q x).edge)) (hb : ∀ x, (q x).Base) :
    ∃ U P V, Limits J U P V ∧ Solution G (fun x ↦ (q x).evaluate) U P :=
  scaled_passage (sampling h) (primitive_passage h) hj hc hb


end PrimePeriod.Primitive.Bridge
namespace PrimePeriod.Primitive.Bridge
open PrimePeriod.Passage

/-- Under the reduced-step, finite test, model and uniform Taylor hypotheses
of Lemma 4.2, the coefficientwise limits satisfy the effective stationary
equations with zero action. -/
theorem limit_action {G : Grid} {L : Lagrangian} {β lam : ℝ} {m : Model}
    {u p : Family G Motion} {N : ℕ → ℕ} (h : ReducedSteps G)
    (hj : Tested G L β lam u p N) (hm : m.Hypotheses)
    (hc : UniformTaylorLimit G L β lam m) :
    ∃ U P V, Limits (G := G) ⟨scaledJets G L β lam, u, p, N⟩ U P V ∧
      FormalStationary G.T G.y (effectiveIntegrand G m) U P :=
  divided_passage (sampling h) (primitive_passage h) hj hm hc

end PrimePeriod.Primitive.Bridge

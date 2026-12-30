-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.ResonanceStep
public import PrimePeriod.Limits
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod

/-- At any step in the domain of an admissible edge, the anchored solution
and its value are jointly analytic in phase and amplitude near (y,0).
Every positive-radius anchored branch through zero agrees as a germ on the cycle.
The exponent and cycle length are arbitrary. No tests are required. -/
theorem anchored_branch {L : Edge} {I : Set ℝ} {t : ℝ} (h : Admissible L I)
    (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    ∃ u : ℝ × ℝ → ℕ → ℝ,
      (∃ r > 0, Branch L μ q y t r (fun b => u (y,b))) ∧
      (∀ i, AnalyticAt ℝ (fun x => u x i) (y,0)) ∧
      AnalyticAt ℝ (fun x => action L μ q x.1 t x.2 (u x)) (y,0) ∧
      (∀ᶠ x in 𝓝 ((y,0) : ℝ × ℝ), Anchored L μ q x.1 t x.2 (u x)) ∧
      (∀ᶠ a in 𝓝 y, (∀ i, u (a,0) i = 0) ∧
        ∀ r > 0, ∀ v, Branch L μ q a t r v →
          ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i ≤ q, u (a,b) i = v b i) := by
  obtain ⟨u,hu⟩ := AnchorJets.exists_joint h ht μ y q
  refine ⟨fun x => AnchorJets.path (u x), hu.branch h ht,
    AnchorJets.path_an hu.an, ?_, ?_, ?_⟩
  · exact AnchorJets.value_an hu.an (hu.regular h ht).self_of_nhds.2.1
  · filter_upwards [hu.regular h ht] with x hx
    exact AnchorJets.anchored_of_gradient hx.2.1 hx.2.2
  · filter_upwards [AnchorJets.horizontal hu.unique] with a ha
    have hz : (0 : AnchorJets.W q) = u (a,0) :=
      ha.self_of_nhds (AnchorJets.gradient_zero h ht μ a q)
    refine ⟨fun i => ?_, fun r hr v hv => AnchorJets.branch_eq hr hv h ht ha⟩
    rw [← hz, AnchorJets.path_zero]

/-- For the edge data of Theorem 1.1 under the general sequence tests at
reduced rational steps in the interval, every analytic periodic change and
endpoint subtraction vanishing at zero gives the finite stationary data of
Lemma 4.2. This applies at every starting phase and positive scaling exponent.
All steps lie in the interval with strictly positive gaps from the base step.
For any square model satisfying Model.Hypotheses and UniformTaylorLimit, it also gives
the anchored formal stationary loop with zero action. -/
theorem tested_application {L : Edge} {μ : ℝ} {I : Set ℝ} (h : Data L μ I)
    (hs : SequenceTests L μ I) (S : Stages.Stage L μ I)
    (p q : ℕ) (hq : 0 < q) (hc : p.Coprime q) (ht : step p q ∈ I)
    (y β : ℝ) (hβ : 0 < β) :
    ∃ G : Passage.Grid, G.t₀ = step p q ∧ G.q₀ = q ∧ G.y = y ∧
      Primitive.Bridge.ReducedSteps G ∧ (∀ n, G.t n ∈ I ∧ 0 < G.ν n) ∧
      ∃ (v w : Passage.Family G Passage.Motion) (N : ℕ → ℕ),
        Passage.Tested G S.edge β μ v w N ∧
        ∀ m : Passage.Model, m.Hypotheses → Passage.UniformTaylorLimit G S.edge β μ m →
          ∃ X P, Passage.FormalStationary G.T y (Passage.effectiveIntegrand G m) X P := by
  obtain ⟨G,hgt,hgq,hg,_,hsteps,hall⟩ := S.grid h hs hq hc ht
  let J := Passage.Resonance.reanchor G y
  have hJ : Primitive.Bridge.ReducedSteps J := ⟨hg.base,hg.large,hg.steps,hg.bounded⟩
  obtain ⟨v,w,N,hvw⟩ := hall y β hβ
  refine ⟨J,hgt,hgq,rfl,hJ,hsteps,v,w,N,hvw,?_⟩
  intro m hm hd
  obtain ⟨X,P,_,_,hp⟩ := Primitive.Bridge.limit_action hJ hvw hm hd
  exact ⟨X,P,hp⟩

end PrimePeriod

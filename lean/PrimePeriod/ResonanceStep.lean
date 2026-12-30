-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Drift
public import PrimePeriod.JetScaled
public import PrimePeriod.PrimitiveBridge
public import PrimePeriod.Resonance
@[expose] public section
noncomputable section
open Filter Set Topology
namespace PrimePeriod.Stages
open JetChanges Passage.ScaledLimits Primitive.Bridge
open Passage.Resonance

variable {L : Edge} {μ t : ℝ} {I : Set ℝ} {p q j : ℕ}

theorem Stage.admissible (S : Stage L μ I) (h : Data L μ I) : Admissible S.edge I := by
  intro u hu y
  have hp := patch_residual (patch_of_domain h.domain hu) (S.change u hu)
    (S.potential u hu) μ h.openSet hu S.change S.potential y
  refine ⟨hp.1,?_,?_,?_,?_⟩
  · have hc : Continuous (fun v : ℝ × ℝ ↦ (y,v.1,v.2,u)) := by fun_prop
    exact (hc.tendsto (0,0)).eventually hp.2
  · exact (congrFun (S.base hu y) 0).trans (h.base u hu y).2.2.1
  · rw [S.base hu y]
    exact (h.base u hu y).2.2.2.1
  · rw [S.base hu y]
    exact (h.base u hu y).2.2.2.2

theorem Stage.grid (S : Stage L μ I) (h : Data L μ I) (hs : SequenceTests L μ I)
    (hq : 0 < q) (hc : p.Coprime q) (ht : step p q ∈ I) :
    ∃ G : Passage.Grid, G.t₀ = step p q ∧ G.q₀ = q ∧
      ReducedSteps G ∧ Approach G ∧ (∀ n, G.t n ∈ I ∧ 0 < G.ν n) ∧
      ∀ z : ℝ, ∀ β > (0:ℝ), ∃ (v w : Passage.Family (reanchor G z) Passage.Motion) (N : ℕ → ℕ),
        Passage.Tested (reanchor G z) S.edge β μ v w N := by
  obtain ⟨P,Q,M,K,hQ,hM,htend,hseq,hth⟩ := hs _ _ hq hc ht
  obtain ⟨r,hr⟩ := eventually_atTop.1 hth
  let σ : ℕ → ℕ := fun i ↦ i+r
  have hσ : Tendsto σ atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (Nat.le_add_right _ _)
  let G := gridOfSteps 0 p hq (P ∘ σ) (Q ∘ σ)
  have hg : ReducedSteps G :=
    reducedSteps_of_sequence (K := K) hq hc (hQ.comp hσ)
      (fun i ↦ ⟨(hseq (σ i)).1,(hseq (σ i)).2.1,(hseq (σ i)).2.2.2⟩) 0
  have hlim : Tendsto G.t atTop (𝓝 G.t₀) := htend.comp hσ
  have hν : ∀ i, 0 < G.ν i := fun i ↦ sub_pos.mpr (hseq (σ i)).2.2.2.1
  have hi : ∀ i, G.t i ∈ I := fun i ↦ (hseq (σ i)).2.2.1
  refine ⟨G,rfl,rfl,hg,⟨hlim,Eventually.of_forall hν⟩,fun n => ⟨hi n,hν n⟩,?_⟩
  intro z β hβ
  have ha : AnchorAt (pullAnchor S.a μ 0) G.t₀ :=
    (anchorAt_zero G.t₀).pull (S.change _ ht) μ
  have hj : ∀ i, Admits S.edge μ (G.Q i + 1) (G.t i) (M (σ i)) (pullAnchor S.a μ 0) := by
    intro i
    have hsize : G.Q i + 1 = Q (σ i) := Nat.sub_add_cancel (hseq (σ i)).1
    rw [hsize]
    have htest := hr (σ i) (Nat.le_add_left r i)
    exact (of_through h.base (hi i) htest).at_step (hseq (σ i)).1
      (S.change _ (hi i)) (S.potential _ (hi i))
  obtain ⟨v,w,hvw⟩ := JetScaled.exists_tested (G := reanchor G z)
    (S.admissible h) hi hν hlim hβ (hM.comp hσ) ha hj
  exact ⟨v,w,M ∘ σ,hvw⟩

theorem cyclic_of_projection {G : Passage.Grid} {f : ℝ → ℝ}
    (hg : ReducedSteps G) (hf : Function.Periodic f (2*Real.pi)) (he : G.proj f = 0)
    (y : ℝ) :
    (1/(G.q₀:ℝ)) * ∑ i ∈ Finset.range G.q₀, f (y+i*G.t₀) = 0 := by
  have hh := congrFun ((project_eq hg hf).trans he) y
  simpa only [Primitive.project,Primitive.mean,Pi.zero_apply,div_eq_mul_inv,
    one_mul,mul_one,mul_comm] using hh

theorem Stage.odd_zero (S : Stage L μ I) (h : Data L μ I) (hs : SequenceTests L μ I)
    (hj : 0 < j) (hv : Vanish S.edge I (oddOrder j) j) :
    ResonantZero I (coef S.edge 0 (oddOrder j)) := by
  intro p q hq hc ht y
  obtain ⟨G,ht',hq',hg,ha,_,hall⟩ := S.grid h hs hq hc ht
  have hi : G.t₀ ∈ I := ht'.symm ▸ ht
  obtain ⟨v,w,N,htest⟩ := hall G.y _ (oddScale_pos hj)
  have he := odd_resonance (S.data h hi) ha hj (hv.orders h.openSet hi)
    (S.positive h hi) (sampling hg) (primitive_passage hg) h.exponent
    (u := v) (p := w) (N := N) htest
  have hp := ((S.data h hi).regular_coef 0 (oddOrder j)).per
  have hz := cyclic_of_projection hg hp he y
  rw [ht',hq'] at hz
  exact hz

theorem Stage.even_zero (S : Stage L μ I) (h : Data L μ I) (hs : SequenceTests L μ I)
    (prop : Rigidity.Proposition21) (hj : 0 < j) (hv : Vanish S.edge I (2*j) j)
    (hm : ∀ t ∈ I, (∫ x in (0:ℝ)..2*Real.pi, D S.edge t j x) = 0) :
    ResonantZero I (fun y t ↦ D S.edge t j y) ∧
    ResonantZero I (fun y t ↦ U S.edge t j y) := by
  have all (p q : ℕ) (hq : 0 < q) (hc : p.Coprime q) (ht : step p q ∈ I) (y : ℝ) :
      (1/(q:ℝ)) * ∑ i ∈ Finset.range q, D S.edge (step p q) j (y+i*step p q) = 0 ∧
      (1/(q:ℝ)) * ∑ i ∈ Finset.range q, U S.edge (step p q) j (y+i*step p q) = 0 := by
    obtain ⟨G,ht',hq',hg,ha,_,hall⟩ := S.grid h hs hq hc ht
    have hi : G.t₀ ∈ I := ht'.symm ▸ ht
    have hm' : Passage.circleMean (D S.edge G.t₀ j) = 0 := by
      rw [Passage.circleMean,hm _ hi,zero_div]
    have hd := S.data h hi
    have hk := S.positive h hi
    obtain ⟨hD,hU⟩ := even_resonance_of_dense_tests prop hd ha hj (hv.orders h.openSet hi)
      hk (sampling hg) (primitive_passage hg) h.exponent hm'
      (dense_univ.mono (fun z _ ↦ hall z _ (evenScale_pos hj)))
    have h1 := cyclic_of_projection hg (regular_D hd hk j).per hD y
    have h2 := cyclic_of_projection hg (regular_U hd hk j).per hU y
    rw [ht',hq'] at h1 h2
    exact ⟨h1,h2⟩
  exact ⟨fun p q hq hc ht y ↦ (all p q hq hc ht y).1,
    fun p q hq hc ht y ↦ (all p q hq hc ht y).2⟩

end PrimePeriod.Stages

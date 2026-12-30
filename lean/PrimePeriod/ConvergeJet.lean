-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeUniform

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Exact finite Taylor substitution. The term indexed by a one-block
partition is the only possible occurrence of the unknown highest coefficient.
Its state contribution vanishes by flatness. -/

variable {F : Nonlinearity} {t : ℂ} {j : ℕ}

def jetArg {j : ℕ} (v : Fin j → State) (n : ℕ) : Arguments :=
  (0, iteratedDeriv n (id : ℂ → ℂ) 0,
    if hn : n < j then (n.factorial : ℂ) • v ⟨n,hn⟩ else 0)

def taylorJet (F : Nonlinearity) : Jet := fun j t v =>
  (j.factorial : ℂ)⁻¹ • ∑ p : OrderedFinpartition j,
    iteratedFDeriv ℂ p.length (total F) (t,0,0) (fun i => jetArg v (p.partSize i))

lemma part_lt (p : OrderedFinpartition j) (h : p.length ≠ 1) (i : Fin p.length) :
    p.partSize i < j := by
  have eq : ∑ i, p.partSize i = j := by
    simpa [Fintype.card_sigma] using Fintype.card_congr p.equivSigma
  have h₁ : (∑ k, (p.partSize k - 1)) + p.length = j := by
    have he (k) : p.partSize k = (p.partSize k - 1) + 1 := by
      have := p.partSize_pos k; omega
    conv_rhs => rw [← eq]
    conv_rhs => arg 2; ext k; rw [he]
    simp [Finset.sum_add_distrib]
  have h₂ : p.partSize i - 1 ≤ ∑ k, (p.partSize k - 1) :=
    Finset.single_le_sum (f := fun k => p.partSize k - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := i.isLt
  omega

lemma flat_first (ha : AnalyticAt ℂ (total F) (t,0,0)) (h0 : Flat F t)
    {n : ℕ} (hn : n = 1) (u v : Fin n → Arguments)
    (he : ∀ i, (u i).1 = (v i).1 ∧ (u i).2.1 = (v i).2.1) :
    iteratedFDeriv ℂ n (total F) (t,0,0) u =
      iteratedFDeriv ℂ n (total F) (t,0,0) v := by
  subst n
  let L : State →L[ℂ] Arguments := (0 : State →L[ℂ] ℂ).prod
    ((0 : State →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ State))
  have hi : HasFDerivAt (fun w => (t,(0:ℂ),w)) L 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hz : (fderiv ℂ (total F) (t,0,0)).comp L = 0 :=
    (ha.differentiableAt.hasFDerivAt.comp (f := fun w : State => (t,(0:ℂ),w)) 0 hi).unique h0.2
  have huv : u 0 - v 0 = L ((u 0).2.2 - (v 0).2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact sub_eq_zero.mpr (he 0).1
    · exact sub_eq_zero.mpr (he 0).2
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, ← sub_eq_zero, ← map_sub, huv]
  exact DFunLike.congr_fun hz _

lemma iterated_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    L (iteratedDeriv n f 0) = iteratedDeriv n (L ∘ f) 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left (hf.contDiffAt (n := n)) le_rfl]
  rfl

theorem taylorJet_subst (h : AnalyticAt ℂ (total F) (t,0,0)) (h0 : Flat F t)
    {f : ℂ → State} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (j : ℕ) :
    coeff (fun s => F t s (f s)) j = taylorJet F j t (fun i => coeff f i.val) := by
  let g : ℂ → Arguments := fun s => (t,s,f s)
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.prod (analyticAt_id.prod hf)
  have hg0 : g 0 = (t,0,0) := by simp [g,hf0]
  have ha : AnalyticAt ℂ (total F) (g 0) := hg0.symm ▸ h
  have hfirst (n : ℕ) (hn : 0 < n) : (iteratedDeriv n g 0).1 = 0 := by
    have he := iterated_clm (ContinuousLinearMap.fst ℂ ℂ (ℂ × State)) hg n
    change (iteratedDeriv n g 0).1 = iteratedDeriv n (fun _ : ℂ => t) 0 at he
    simpa [iteratedDeriv_const, hn.ne'] using he
  have hsecond (n : ℕ) : (iteratedDeriv n g 0).2.1 = iteratedDeriv n (id : ℂ → ℂ) 0 :=
    iterated_clm ((ContinuousLinearMap.fst ℂ ℂ State).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × State))) hg n
  have hthird (n : ℕ) : (iteratedDeriv n g 0).2.2 = iteratedDeriv n f 0 :=
    iterated_clm ((ContinuousLinearMap.snd ℂ ℂ State).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × State))) hg n
  change (j.factorial : ℂ)⁻¹ • iteratedDeriv j (total F ∘ g) 0 = _
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (ha.contDiffAt (n := j)) hg.contDiffAt le_rfl, hg0, taylorJet]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.length = 1
  · exact flat_first h h0 hp _ _ (fun i => ⟨hfirst _ (p.partSize_pos i), hsecond _⟩)
  congr 1
  funext i
  refine Prod.ext (hfirst _ (p.partSize_pos i)) (Prod.ext (hsecond _) ?_)
  rw [hthird]
  simp only [jetArg, dite_eq_left (part_lt p hp i), coeff]
  exact (smul_inv_smul₀ (by positivity : ((p.partSize i).factorial : ℂ) ≠ 0) _).symm

theorem taylorJet_rule {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ t ∈ U, AnalyticAt ℂ (total F) (t,0,0))
    (h0 : ∀ t ∈ U, Flat F t) : TaylorRule U F (taylorJet F) := by
  refine ⟨?_, fun t ht _ hf hf0 j => taylorJet_subst (h t ht) (h0 t ht) hf hf0 j⟩
  intro j v hv t ht
  suffices ha : AnalyticAt ℂ (fun z => taylorJet F j z (fun i => v i z)) t from
    ha.differentiableAt.differentiableWithinAt
  have hv' (i : Fin j) := (hv i).analyticAt (hU.mem_nhds ht)
  have harg (n : ℕ) : AnalyticAt ℂ (fun z => jetArg (fun i => v i z) n) t := by
    unfold jetArg
    split_ifs with hn
    · exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.fun_smul (hv' ⟨n,hn⟩)))
    exact analyticAt_const
  have hset : AnalyticOnNhd ℂ (total F) {q | AnalyticAt ℂ (total F) q} := fun _ hq => hq
  unfold taylorJet
  refine analyticAt_const.fun_smul (Finset.analyticAt_fun_sum _ ?_)
  intro p _
  have hD : AnalyticAt ℂ (fun z => iteratedFDeriv ℂ p.length (total F) (z,0,0)) t :=
    ((hset.iteratedFDeriv p.length) _ (h t ht)).comp
      (f := fun z => (z,0,0)) (analyticAt_id.prod analyticAt_const)
  have hv'' : AnalyticAt ℂ (fun z i => jetArg (fun k => v k z) (p.partSize i)) t :=
    analyticAt_pi_iff.mpr (fun i => harg _)
  exact ContinuousMultilinearMap.analyticAt_apply.comp₂ hD hv''

end PrimePeriod.Converge

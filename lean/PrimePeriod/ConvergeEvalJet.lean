-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeScalarTaylor

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! A concrete comparison of finite coefficient extraction on scalar
edges and on the lifted operator. -/

def scalarRhs (f : Scalar) (a : ℝ) (u p : Rows) (j : ℕ) (y t : ℝ) :=
  realCoeff (fun s => f (y,coords (t-a) s (truncReal u j y t s) (truncReal p j y t s))) j

def JetEvaluation (ρ a t : ℝ) (F : Nonlinearity) (f g : Scalar) : Prop :=
  ∀ (u p : Rows) (j : ℕ) (v : Fin j → State) (y : ℝ), poly v 0 = 0 →
  (∀ i, reads y ρ (v i) = ((u i.val y t : ℂ), (p i.val y t : ℂ))) →
  reads y ρ (taylorJet F j t v) =
    ((scalarRhs f a u p j y t : ℂ),(scalarRhs g a u p j y t : ℂ))

variable {ρ a t R : ℝ} {f g : Scalar} {N G : Arguments → B} {L : Edge} {lam : ℝ}

lemma Lifted.polynomial (h : Lifted ρ R f N) (hρ : 0 < ρ) (ht : |t-a| < R)
    (ha : AnalyticAt ℂ N ((t:ℂ)-a,0,0)) {u p : Rows} {j : ℕ}
    {v : Fin j → State} {y : ℝ} (hz : poly v 0 = 0)
    (hv : ∀ i, reads y ρ (v i) = ((u i.val y t : ℂ),(p i.val y t : ℂ))) :
    evaluator ρ y (coeff (fun z => N ((t:ℂ)-a,z,poly v z)) j) =
      (scalarRhs f a u p j y t : ℂ) := by
  let Q := fun z : ℂ => ((t:ℂ)-a,z,poly v z)
  have hq : AnalyticAt ℂ Q 0 := analyticAt_const.prod (analyticAt_id.prod (poly_analytic _))
  have he : Q 0 = ((t:ℂ)-a,0,0) := by simp [Q,hz]
  have hN : AnalyticAt ℂ (N ∘ Q) 0 := ha.comp_of_eq hq he
  have hc : AnalyticAt ℂ (evaluator ρ y ∘ (N ∘ Q)) 0 :=
    ((evaluator ρ y).analyticAt _).comp hN
  change evaluator ρ y (coeff (N ∘ Q) j) = _
  rw [← coeff_comp (evaluator ρ y) hN]
  apply coeff_restrict hc
  have hq0 : ‖Q 0‖ < R := by simpa [he, Prod.norm_def, ← Complex.ofReal_sub] using ht
  have ht₀ : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [ht₀.eventually (hq.continuousAt.norm.eventually (gt_mem_nhds hq0))] with s hs
  refine h.real_eval _ hs y _ ?_
  unfold Q
  rw [← Complex.ofReal_sub]
  have he' := poly_reads hv s
  exact at_coords hρ (congrArg Prod.fst he') (congrArg Prod.snd he')

lemma local_jet_evaluation {r₁ r₂ : ℝ} (hρ : 0 < ρ)
    (hf : Lifted ρ r₁ f N) (hg : Lifted ρ r₂ g G) (a : ℝ) :
    ∀ᶠ t : ℂ in 𝓝 (a:ℂ), ∀ t' : ℝ, (t':ℂ) = t →
      Flat (liftedN a N G) t' → JetEvaluation ρ a t' (liftedN a N G) f g := by
  have ht : Tendsto (fun z : ℂ => (z-a,(0:ℂ),(0:State))) (𝓝 a) (𝓝 0) := by
    have hh : Continuous (fun z : ℂ => (z-a,(0:ℂ),(0:State))) := by fun_prop
    have hd := hh.tendsto (a:ℂ)
    simp only [sub_self] at hd
    exact hd
  filter_upwards [ht.eventually hf.hol.eventually_analyticAt,
    ht.eventually hg.hol.eventually_analyticAt, ball_mem_nhds (a:ℂ) hf.radius,
    ball_mem_nhds (a:ℂ) hg.radius] with z hN hG h₁ h₂ t he
  subst z
  rw [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq] at h₁ h₂
  intro flat u p j v y hz hv
  let F := liftedN a N G
  have ha : AnalyticAt ℂ (total F) (t,0,0) := by
    let q := fun x : Arguments => (x.1 - (a:ℂ),x.2)
    have hq : AnalyticAt ℂ q (t,0,0) := (analyticAt_fst.fun_sub analyticAt_const).prod analyticAt_snd
    exact (hN.prod hG).comp (f := q) hq
  have hpoly : AnalyticAt ℂ (fun s => F t s (poly v s)) 0 :=
    (analytic_slice ha).comp_of_eq (analyticAt_id.prod (poly_analytic v)) (by simp [hz])
  have hm (h0 : Flat F t) : coeff (fun s => F t s (poly v s)) j = taylorJet F j t v := by
    rw [taylorJet_subst ha h0 (poly_analytic v) hz j]
    congr 1
    funext i
    simp [poly_coeff, pad, i.isLt]
  rw [← hm flat]
  · have hfst := coeff_comp (ContinuousLinearMap.fst ℂ B B) hpoly j
    have hsnd := coeff_comp (ContinuousLinearMap.snd ℂ B B) hpoly j
    change reads y ρ (coeff (fun s => F t s (poly v s)) j) = _
    unfold reads
    rw [show (coeff (fun s => F t s (poly v s)) j).1 = _ from hfst.symm,
      show (coeff (fun s => F t s (poly v s)) j).2 = _ from hsnd.symm]
    exact Prod.ext (hf.polynomial hρ h₁ hN hz hv) (hg.polynomial hρ h₂ hG hz hv)

theorem ScalarChart.realizeJets {b : Scalar} (he : ScalarChart L lam a b f g)
    {A : Set ℂ} (hA : IsOpen A) (ha : (a:ℂ) ∈ A) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∃ U R M F, U ⊆ A ∧ Realized L lam a U ρ R M F ∧
        (∀ t : ℝ, (t:ℂ) ∈ U → JetEvaluation ρ a t F f g) := by
  obtain ⟨r,hr,hh⟩ := he.realizeWithin hA ha
  obtain ⟨r₁,h₁,hf⟩ := lift_analytic he.fst
  obtain ⟨r₂,h₂,hg⟩ := lift_analytic he.snd
  refine ⟨min r (min r₁ r₂), by positivity, ?_⟩
  intro ρ hρ hs
  obtain ⟨U,R,hsub,hU,h₀,⟨m,μ,H,hB⟩,_,hE⟩ := hh ρ hρ (le_min_iff.mp hs).1
  obtain ⟨_,hf'⟩ := hf ρ hρ (le_min_iff.mp (le_min_iff.mp hs).2).1
  obtain ⟨_,hg'⟩ := hg ρ hρ (le_min_iff.mp (le_min_iff.mp hs).2).2
  have hl := local_jet_evaluation hρ hf' hg' a
  have hN := lifted_hol a hf'.hol hg'.hol
  have hc := complex_flat hN (lifted_flat hρ he hf' hg')
  have ht : ContinuousAt (fun t : ℂ => (t,(0:ℂ),(0:State))) (a:ℂ) := by fun_prop
  obtain ⟨W,hw,ho,hwa⟩ := _root_.eventually_nhds_iff.mp
    (hl.and (hc.and (ht.eventually hN.eventually_analyticAt)))
  refine ⟨U ∩ W, R, _, _, inter_subset_left.trans hsub, ⟨hU.inter ho, ⟨h₀,hwa⟩,
    ⟨m,μ,H,hB.shrink inter_subset_left hB.Rpos le_rfl⟩, ?_,
    ⟨hE.1,fun t ht => hE.2 t ht.1⟩⟩, ?_⟩
  · exact taylorJet_rule (hU.inter ho) (fun z hz => (hw z hz.2).2.2)
      (fun z hz => (hw z hz.2).2.1)
  exact fun t h => (hw t h.2).1 t rfl (hw t h.2).2.1

end PrimePeriod.Converge

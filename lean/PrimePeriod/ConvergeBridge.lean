-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeBridgeInput

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! ## Convergence of a centered formal displacement and physical momentum -/

open PrimePeriod.Passage (tcoef)
open Evaluation

def fieldOf (ρ : ℝ) (v : ℂ × ℂ → B) : Vertex :=
  fun y s t => readPhase ρ (v (t,s)) y

theorem fieldOf_periodic (ρ : ℝ) (v : ℂ × ℂ → B) (s t : ℝ) :
    Function.Periodic (fun y => fieldOf ρ v y s t) period :=
  fun y => congrArg Complex.re (phase_periodic (ρ := ρ) (v (t,s)) y)

lemma fieldOf_zero {ρ t : ℝ} {v : ℂ × ℂ → B} (hv : v (t,0) = 0) (y : ℝ) :
    fieldOf ρ v y 0 t = 0 := by
  simp [fieldOf,readPhase,hv,phase]

variable {ρ S : ℝ} {V : Set ℂ} {u p : Rows}

lemma fieldOf_realization (hρ : 0 < ρ) (hS : 0 < S)
    {v : ℂ × ℂ → B} (hv : AnalyticOnNhd ℂ v (V ×ˢ ball 0 S))
    (he : ∀ t : ℝ, (t:ℂ) ∈ V → ∀ j (y : ℝ),
      evaluator ρ y (coeff (fun z => v (t,z)) j) = (u j y t : ℂ)) :
    PhaseRealization ρ S (Complex.ofReal ⁻¹' V) v (fieldOf ρ v) ∧
    (∀ t : ℝ, (t:ℂ) ∈ V → ∀ y, ∀ j, tcoef (fun s => fieldOf ρ v y s t) j = u j y t) ∧
    Reality ρ S (Complex.ofReal ⁻¹' V) v := by
  have hs (t : ℝ) (ht : (t:ℂ) ∈ V) :
      AnalyticOnNhd ℂ (fun z => v (t,z)) (ball 0 S) :=
    fun z hz => (hv (t,z) ⟨ht,hz⟩).comp₂ analyticAt_const analyticAt_id
  have hreal : Reality ρ S (Complex.ofReal ⁻¹' V) v := by
    apply reality_of_coefficients hρ hs
    intro t ht j y
    rw [phase_eq hρ, he t ht j y, Complex.ofReal_im]
  have hphase := reconstruct hρ hv
    (I := Complex.ofReal ⁻¹' V) (S := S)
    (fun t ht z hz => ⟨ht,by simpa [mem_ball_zero_iff] using hz⟩) hreal
  refine ⟨hphase, ?_, hreal⟩
  intro t ht y j
  have h₀ := hs t ht 0 (mem_ball_self hS)
  have heq : ∀ᶠ s : ℝ in 𝓝 0,
      (evaluator ρ y ∘ (fun z => v (t,z))) s = (fieldOf ρ v y s t : ℂ) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hS] with s hs'
    rw [Function.comp_apply, ← phase_eq hρ]
    exact (hphase y s t ht (by simpa [mem_ball_zero_iff] using hs')).1
  have hc := coeff_restrict (((evaluator ρ y).analyticAt _).comp h₀) heq j
  rw [coeff_comp _ h₀, he t ht] at hc
  rw [tcoef_eq]
  exact Complex.ofReal_injective hc.symm

variable {L : PrimePeriod.Edge} {I : Set ℝ} {lam t₀ : ℝ}

/-- The local passage from a centered formal solution to the joint analytic
displacement and physical momentum, with no loss of any Taylor coefficients. -/
theorem Centered.trajectory (hs : Centered L lam I u p) (h : Admissible L I)
    (ht₀ : t₀ ∈ I) (ho : IsOpen I) (hp : PeriodicAt L t₀) :
    ∃ (J : Set ℝ) (R : ℝ) (a P : Vertex),
      IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧ 0 < R ∧ Trajectory L lam J R u p a P := by
  obtain ⟨U,ρ,R,M,F,hI,⟨hU,ht,⟨m,μ,H,hB⟩,hj,he⟩,hf⟩ := hs.inputs h ht₀ ho hp
  obtain ⟨V,S,w,hV,hK,hvu,hS,hSR,hsmall,hw,hw'⟩ := joint_solution hU hB hj hf
    (isCompact_singleton (x := t₀)) (by simpa using ht)
  let J := Complex.ofReal ⁻¹' V
  have hi : J ⊆ I := fun _ ht => hI (hvu ht)
  let a := fun q => (w q).1
  let P := fun q => (w q).2
  have ha : AnalyticOnNhd ℂ a (V ×ˢ ball 0 S) :=
    fun q hq => ((ContinuousLinearMap.fst ℂ B B).analyticAt _).comp (hw q hq)
  have hP : AnalyticOnNhd ℂ P (V ×ˢ ball 0 S) :=
    fun q hq => ((ContinuousLinearMap.snd ℂ B B).analyticAt _).comp (hw q hq)
  have hcoef (t : ℝ) (ht : (t:ℂ) ∈ V) (j : ℕ) (y : ℝ) :=
    hs.eval_rows ho he.1 (hi ht) ((hw' t ht).2.1 j) y
  have h₀ (t : ℝ) (ht : (t:ℂ) ∈ V) : AnalyticAt ℂ (fun s => w (t,s)) 0 :=
    (hw (t,0) ⟨ht,mem_ball_self hS⟩).comp₂ analyticAt_const analyticAt_id
  obtain ⟨ha',haj,har⟩ := fieldOf_realization (u := u) he.1 hS ha (by
    intro t ht j y
    have hh := coeff_comp (ContinuousLinearMap.fst ℂ B B) (h₀ t ht) j
    exact (congrArg (evaluator ρ y) hh).trans (congrArg Prod.fst (hcoef t ht j y)))
  obtain ⟨hP',hPj,hPr⟩ := fieldOf_realization (u := p) he.1 hS hP (by
    intro t ht j y
    have hh := coeff_comp (ContinuousLinearMap.snd ℂ B B) (h₀ t ht) j
    exact (congrArg (evaluator ρ y) hh).trans (congrArg Prod.snd (hcoef t ht j y)))
  refine ⟨J,S,fieldOf ρ a,fieldOf ρ P,hV.preimage Complex.continuous_ofReal,
    hK _ (mem_singleton _),hi,hS,?_⟩
  refine ⟨fun t ht y z hz => ⟨(ha' y z t ht hz).2.2,(hP' y z t ht hz).2.2⟩,
    fun t _ z => ⟨fieldOf_periodic _ _ _ _,fieldOf_periodic _ _ _ _⟩,?_,
    fun t ht y j => ⟨haj t ht y j,hPj t ht y j⟩,?_⟩
  · intro t ht y
    exact ⟨fieldOf_zero (v := a) (congrArg Prod.fst (hw' t ht).1) y,
      fieldOf_zero (v := P) (congrArg Prod.snd (hw' t ht).1) y⟩
  intro t ht y z hz
  have hz' : (z:ℂ) ∈ ball 0 S := by simpa [mem_ball_zero_iff] using hz
  exact physical_equations he (t := t) (s := z) (hvu ht) (hz.le.trans hSR)
    (hsmall _ ht _ hz') (har t ht z hz) (hPr t ht z hz) ((hw' t ht).2.2 _ hz') y

/-- Pass data.base, data.openSet, data.domain, the step membership and the
centered coefficient data. The third argument unfolds CircleDomain. -/
theorem centered_bridge (h : Admissible L I) (ho : IsOpen I)
    (hdom : ∀ t ∈ I, ∃ V ∈ 𝓝 t, ∃ R > 0, ∀ w ∈ V, ∀ d z : ℝ, |d| < R → |z| < R →
      Function.Periodic (fun y ↦ L y d z w) (2*Real.pi) ∧
      ∀ y : ℝ, AnalyticAt ℝ (edgeMap L) (y,d,z,w))
    (ht₀ : t₀ ∈ I) (hs : Centered L lam I u p) :
    ∃ (J : Set ℝ) (R : ℝ) (a P : Vertex),
      IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧ 0 < R ∧ Trajectory L lam J R u p a P := by
  obtain ⟨V,hV,r,hr,hp⟩ := hdom t₀ ht₀
  exact hs.trajectory h ht₀ ho (periodicAt_of_domain hV hr
    (fun w hw d z hd hz => (hp w hw d z hd hz).1))

end PrimePeriod.Converge

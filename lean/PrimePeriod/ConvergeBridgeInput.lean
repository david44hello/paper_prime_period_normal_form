-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergePhysical

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! The unweighted scalar hypotheses of Centered imply exactly the
Banach-valued input of joint_solution, including the discarded mean. -/

variable {L : Edge} {I : Set ℝ} {U : Set ℂ} {u p : Rows}
    {lam a t ρ R : ℝ} {M : Multiplier} {F : Nonlinearity} {f g : Scalar}

lemma modes_zero {v : Row} (hv : ∀ y, v y t = 0) (ρ : ℝ) :
    modes ρ v t = 0 := by
  funext n
  simp [modes,Division.coeff,hv]

lemma Centered.raw_zero (hs : Centered L lam I u p) (ht : t ∈ I) (ρ : ℝ) :
    rawData ρ u p 0 t = 0 :=
  Prod.ext (modes_zero (hs.disp_zero t ht) ρ) (modes_zero (hs.mom_zero t ht) ρ)

lemma Centered.mean_zero (hs : Centered L lam I u p) (ht : t ∈ I) (j : ℕ) (ρ : ℝ) :
    modes ρ (u j) t 0 = 0 := by
  simp [modes, Division.coeff, Division.wave, Division.τ, intervalIntegral.integral_ofReal,
    hs.mean t ht j]

lemma Centered.eval_rows (hs : Centered L lam I u p) (ho : IsOpen I) (hρ : 0 < ρ)
    (ht : t ∈ I) {v : State} {j : ℕ} (he : tracePair v = rawData ρ u p j t) (y : ℝ) :
    reads y ρ v = ((u j y t:ℂ),(p j y t:ℂ)) :=
  Prod.ext (mode_eval hρ ho (hs.disp j) ht (congrFun (congrArg Prod.fst he)) y)
    (mode_eval hρ ho (hs.mom j) ht (congrFun (congrArg Prod.snd he)) y)

theorem Centered.formal (hs : Centered L lam I u p)
    (h : Admissible L I) (ho : IsOpen I) (hi : Complex.ofReal ⁻¹' U ⊆ I)
    (hE : Evaluation.EdgeRealization L (curvature L) lam ρ R (Complex.ofReal ⁻¹' U) M F)
    (hc : ∀ t : ℝ, (t:ℂ) ∈ U → StepChart L lam a t f g)
    (hj : ∀ t : ℝ, (t:ℂ) ∈ U → JetEvaluation ρ a t F f g) :
    FormalSolution U M (taylorJet F) (rawData ρ u p) := by
  have hρ := hE.1
  refine ⟨fun j t ht i => ⟨mode_continuous ho (hs.disp j) (hi ht) ρ i,
    mode_continuous ho (hs.mom j) (hi ht) ρ i⟩, fun t ht => hs.raw_zero (hi ht) ρ, ?_⟩
  intro j t ht v hv
  have ht' : t ∈ I := hi ht
  have hv0 : poly v 0 = 0 := by
    apply poly_zero
    intro i h₀
    apply tracePair_injective
    rw [hv, h₀, hs.raw_zero ht']
    rfl
  let q := taylorJet F j t v
  have hq (y : ℝ) := hj t ht u p j v y hv0 (fun i => hs.eval_rows ho hρ ht' (hv i) y)
  have hb (n : ℤ) : backward t n * modes ρ (p j) t n = q.2 n := by
    apply backward_modes hρ (hs.mom j) ht'
    intro y
    rw [(hs.divided h ht' (hc t ht) j y).2]
    exact congrArg Prod.snd (hq y)
  refine ⟨⟨hs.mean_zero ht' j ρ, fun l _ => hb l, ?_⟩,
    (hb 0).symm.trans (by rw [backward_divisor.zero,zero_mul])⟩
  intro w hw n
  change forward t n * modes ρ (u j) t n = (M t w + q.1) n
  apply forward_modes hρ (hs.disp j) ht'
  intro y
  have hmw := (hE.2 t ht).1 w y
  rw [phase_eq hρ, phase_eq hρ, mode_eval hρ ho (hs.mom j) ht' hw] at hmw
  have hm : evaluator ρ y (M t w) = (curvature L y t : ℂ)⁻¹ * (p j y t:ℂ) := by
    rw [← hmw, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Admissible_curvature h ht' y).ne')]
  rw [map_add, hm, (hs.divided h ht' (hc t ht) j y).1]
  push_cast
  exact congrArg (_ + ·) (congrArg Prod.fst (hq y))

/-- No uniform analyticity hypothesis on the real coefficients is needed. -/
theorem Centered.inputs (hs : Centered L lam I u p) (h : Admissible L I)
    (ha : a ∈ I) (ho : IsOpen I) (hp : PeriodicAt L a) :
    ∃ (U : Set ℂ) (ρ R : ℝ) (M : Multiplier) (F : Nonlinearity),
      Complex.ofReal ⁻¹' U ⊆ I ∧ Realized L lam a U ρ R M F ∧
      FormalSolution U M (taylorJet F) (rawData ρ u p) := by
  have he := scalar_chart h ha ho hp lam
  obtain ⟨V,hv,hV,hva⟩ := _root_.eventually_nhds_iff.mp ((ho.eventually_mem ha).and he.steps)
  obtain ⟨r,hr,hh⟩ := he.realizeJets (hV.preimage Complex.continuous_re)
    (show (a:ℂ) ∈ Complex.re ⁻¹' V from hva)
  obtain ⟨U,R,M,F,hu,hreal,hj⟩ := hh r hr le_rfl
  have hi : Complex.ofReal ⁻¹' U ⊆ I := fun t ht => (hv t (hu ht)).1
  exact ⟨U,r,R,M,F,hi,hreal,hs.formal h ho hi hreal.2.2.2.2 (fun t ht => (hv t (hu ht)).2) hj⟩

end PrimePeriod.Converge

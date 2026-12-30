-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetSubstitution

@[expose] public section
noncomputable section
namespace PrimePeriod.JetScaled
open Filter Topology Passage Passage.Taylor AnchorJets

variable {F : Tri} {u v : ℝ → ℝ} {x r w : ℝ}

def mom (F : Tri) : Tri := fun x w r => -deriv (fun z => F x z r) w
def force (F : Tri) : Tri := fun x w r => -deriv (fun z => F z w r) x
def eu : Point := ((1,0),0)
def ev : Point := ((0,0),1)

theorem mom_eq (hf : AnalyticAt ℝ (tri F) ((x,r),w)) :
    mom F x w r = -fderiv ℝ (tri F) ((x,r),w) ev := by
  have h : HasDerivAt (fun z => ((x,r),z)) ev w :=
    (hasDerivAt_const w (x,r)).prodMk (hasDerivAt_id' _)
  exact congrArg Neg.neg (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt w h).deriv

theorem force_eq (hf : AnalyticAt ℝ (tri F) ((x,r),w)) :
    force F x w r = -fderiv ℝ (tri F) ((x,r),w) eu := by
  have h : HasDerivAt (fun z => ((z,r),w)) eu x :=
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const x r)).prodMk (hasDerivAt_const x w)
  have hx := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x h
  exact congrArg Neg.neg hx.deriv

theorem along {b du dv : ℝ} (hu : HasDerivAt u du b) (hv : HasDerivAt v dv b)
    (hf : AnalyticAt ℝ (tri F) ((u b,r),v b)) :
    HasDerivAt (fun z => F (u z) (v z) r)
      (-force F (u b) (v b) r * du - mom F (u b) (v b) r * dv) b := by
  have ht := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt b
    ((hu.prodMk (hasDerivAt_const b r)).prodMk hv)
  have he : ((du, (0 : ℝ)),dv) = du • eu + dv • ev := by
    simp [eu, ev, Prod.smul_mk, Prod.mk_add_mk]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ht
  rw [force_eq hf, mom_eq hf, neg_neg, neg_mul, sub_neg_eq_add, mul_comm _ du, mul_comm _ dv]
  exact ht

theorem Regular.momentum (hf : Regular F) : Regular (mom F) := by
  unfold Regular at *
  apply (eval_analytic hf.fderiv ev).neg.congr
  filter_upwards [hf.eventually_analyticAt] with z hz
  exact (mom_eq hz).symm

theorem Regular.load (hf : Regular F) : Regular (force F) := by
  unfold Regular at *
  apply (eval_analytic hf.fderiv eu).neg.congr
  filter_upwards [hf.eventually_analyticAt] with z hz
  exact (force_eq hz).symm

theorem Regular.curve (hf : Regular F) (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hv : AnalyticAt ℝ v 0) (hw : v 0 = 0) :
    AnalyticAt ℝ (fun r => F (u r) (v r) r) 0 ∧
    ∀ᶠ r in 𝓝 (0 : ℝ), AnalyticAt ℝ (tri F) ((u r,r),v r) := by
  have hg : AnalyticAt ℝ (fun r => ((u r,r),v r)) 0 := (hu.prod analyticAt_id).prod hv
  have h : AnalyticAt ℝ (tri F) ((u 0,0),v 0) := by rw [hz,hw]; exact hf
  exact ⟨h.comp (x := 0) (f := fun r => ((u r,r),v r)) hg,
    hg.continuousAt.eventually h.eventually_analyticAt⟩

theorem coef_neg (f : ℝ → ℝ) (j : ℕ) :
    tcoef (fun r => -f r) j = -tcoef f j := by
  simpa using ScaledLimits.const_coef (-1) f j

theorem coef_neg_deriv (f : ℝ → ℝ) (j : ℕ) :
    tcoef (fun z => -deriv f z) j = -((j : ℝ)+1) * tcoef f (j+1) := by
  rw [coef_neg, tcoef, tcoef, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  have h1 : 0 < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j.factorial : ℝ) := by positivity
  field_simp

theorem edgeJet_mom (F : Tri) : edgeJet (mom F) = Passage.Edge.mom (edgeJet F) := by
  funext a b c
  simp only [edgeJet, Passage.Edge.mom, mom, coef_neg_deriv, ScaledLimits.const_coef]

/-- Commute the displacement derivative through both inner extractions. -/
theorem force_coef (hf : AnalyticAt ℝ (tri F) ((x,0),0)) (b c : ℕ) :
    tcoef (fun r => tcoef (fun v => force F x v r) b) c =
      -deriv (fun z => tcoef (fun r => tcoef (fun v => F z v r) b) c) x := by
  have hb : AnalyticAt ℝ (fun z : Param => tcoef (fun w => F z.1 w z.2) b) (x,0) :=
    Taylor.analytic_coef hf b
  rw [deriv_coef hb, ← coef_neg]
  apply tcoef_congr
  have hg : Tendsto (fun r : ℝ => ((x,r),(0 : ℝ))) (𝓝 0) (𝓝 ((x,0),0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  filter_upwards [hg.eventually hf.eventually_analyticAt] with r hr
  have h : AnalyticAt ℝ (fun z : Param => F z.1 z.2 r) (x,0) :=
    hr.comp_of_eq (f := fun z : Param => ((z.1,r),z.2))
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  unfold force
  rw [coef_neg, deriv_coef h]

theorem edgeJet_force (hf : Regular F) : edgeJet (force F) = Passage.Edge.force (edgeJet F) := by
  funext a b c
  have he : (fun x => tcoef (fun r => tcoef (fun v => force F x v r) b) c) =ᶠ[𝓝 0]
      fun x => -deriv (fun z => tcoef (fun r => tcoef (fun v => F z v r) b) c) x := by
    have hg : Tendsto (fun x : ℝ => ((x,(0 : ℝ)),(0 : ℝ))) (𝓝 0) (𝓝 ((0,0),0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    unfold Regular at hf
    exact (hg.eventually hf.eventually_analyticAt).mono fun _ h => force_coef h b c
  exact (tcoef_congr he a).trans (coef_neg_deriv _ a)

theorem raw_coef (hf : Regular F) (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hv : AnalyticAt ℝ v 0) (hw : v 0 = 0) (j : ℕ) :
    cf j (raw (edgeJet F) (motion u) (motion v)) = tcoef (fun r => F (u r) (v r) r) j := by
  rw [raw_jet hf hu hz hv hw]
  exact PowerSeries.coeff_mk _ _

end PrimePeriod.JetScaled

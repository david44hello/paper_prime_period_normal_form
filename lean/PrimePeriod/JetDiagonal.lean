-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetMechanics
public import PrimePeriod.Drift

@[expose] public section
noncomputable section
namespace PrimePeriod.JetLadder
open Set Filter Topology Stages JetChanges JetScaled Passage AnchorJets
open Passage.ScaledLimits (oddOrder)

variable {L : Lagrangian} {μ y t s : ℝ} {I : Set ℝ} {m : ℕ}

def diag (L : Lagrangian) (t : ℝ) (x : Param) := L x.1 0 x.2 t
def sl (L : Lagrangian) (t : ℝ) (x : Param) := slope L x.1 x.2 t

/-- Incoming derivative minus outgoing derivative plus the derivative
along the common phase and amplitude shift. -/
def error (L : Lagrangian) (μ t : ℝ) (x : Param) :=
  (sl L t (x.1-t,x.2) - sl L t x) +
    (dx (diag L t) x + μ * x.2 * ds (diag L t) x)

theorem diag_an (hL : Admissible L I) (ht : t ∈ I) (y : ℝ) :
    AnalyticAt ℝ (diag L t) (y,0) :=
  (hL t ht y).1.comp_of_eq (f := fun x : Param => (x.1,0,x.2,t))
    (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.prod analyticAt_const))) rfl

theorem sl_an (hL : Admissible L I) (ht : t ∈ I) (y : ℝ) :
    AnalyticAt ℝ (sl L t) (y,0) :=
  (slope_analytic (hL t ht y).1).comp_of_eq (f := fun x : Param => (x.1,x.2,t))
    (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl

theorem error_an (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) :
    AnalyticAt ℝ (error L μ t) (y,0) := by
  have hd := diag_an hL ht y
  have hs := (sl_an hL ht (y-t)).comp_of_eq (f := fun x : Param => (x.1-t,x.2))
    (x := (y,0)) ((analyticAt_fst.sub analyticAt_const).prod analyticAt_snd) rfl
  exact (hs.sub (sl_an hL ht y)).add ((eval_analytic hd.fderiv ex).add
    ((analyticAt_const.mul analyticAt_snd).mul (eval_analytic hd.fderiv ed)))

theorem diag_zero (hv : Vanish L I (oddOrder (m+1)) (m+1)) (ht : t ∈ I)
    (y : ℝ) (j : ℕ) (hj : j ≤ m) : iteratedDeriv j (fun s => diag L t (y,s)) 0 = 0 := by
  have he := (hv t ht).1 j (by unfold oddOrder; omega) y
  rw [ScaledLimits.coef_diagonal, tcoef] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

theorem sl_zero (hv : Vanish L I (oddOrder (m+1)) (m+1)) (ht : t ∈ I)
    (y : ℝ) (j : ℕ) (hj : j ≤ m) : iteratedDeriv j (fun s => sl L t (y,s)) 0 = 0 := by
  have he := (hv t ht).2 j (Nat.lt_succ_of_le hj) y
  rw [ScaledLimits.coef_linear, tcoef] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

theorem error_zero (hL : Admissible L I) (ht : t ∈ I)
    (hv : Vanish L I (oddOrder (m+1)) (m+1)) (μ y : ℝ)
    (j : ℕ) (hj : j ≤ m) : iteratedDeriv j (fun s => error L μ t (y,s)) 0 = 0 := by
  have hd := diag_an hL ht y
  have hx : AnalyticAt ℝ (fun s => dx (diag L t) (y,s)) 0 :=
    (eval_analytic hd.fderiv ex).curry_right
  have hs : AnalyticAt ℝ (fun s => μ * s * ds (diag L t) (y,s)) 0 :=
    (analyticAt_const.mul analyticAt_id).mul (eval_analytic hd.fderiv ed).curry_right
  have hx0 : iteratedDeriv j (fun s => dx (diag L t) (y,s)) 0 = 0 := by
    have h : (fun z => iteratedDeriv j (fun s => diag L t (z,s)) 0) = fun _ => 0 :=
      funext fun z => diag_zero hv ht z j hj
    rw [mixed_jets hd, h, deriv_const']
  have hs0 : iteratedDeriv j (fun s => μ * s * ds (diag L t) (y,s)) 0 = 0 := by
    have he : (fun s => μ * s * ds (diag L t) (y,s)) =ᶠ[𝓝 0]
        fun s => μ * s * deriv (fun r => diag L t (y,r)) s := by
      filter_upwards [vertical hd.eventually_analyticAt] with s ha
      rw [d_deriv ha.differentiableAt]
      rfl
    exact (he.iteratedDeriv_eq j).trans (euler_jet hd.curry_right (diag_zero hv ht y j hj) μ)
  have ha : AnalyticAt ℝ (fun s => sl L t (y-t,s)) 0 := (sl_an hL ht (y-t)).curry_right
  have hb : AnalyticAt ℝ (fun s => sl L t (y,s)) 0 := (sl_an hL ht y).curry_right
  have h1 : AnalyticAt ℝ (fun s => sl L t (y-t,s) - sl L t (y,s)) 0 := ha.sub hb
  have h2 : AnalyticAt ℝ (fun s => dx (diag L t) (y,s) + μ * s * ds (diag L t) (y,s)) 0 :=
    hx.add hs
  dsimp only [error]
  rw [iteratedDeriv_fun_add h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_fun_sub ha.contDiffAt hb.contDiffAt,
    iteratedDeriv_fun_add hx.contDiffAt hs.contDiffAt, sl_zero hv ht _ j hj, sl_zero hv ht _ j hj,
    hx0,hs0]
  ring

def pair (L : Lagrangian) (μ y t s l b r : ℝ) :=
  localEdge L μ (y-t) t l (b-l) s + localEdge L μ y t b (r-b) s

/-- Derivative of two consecutive edges with respect to the middle site. -/
theorem pair_zero_deriv (h₁ : AnalyticAt ℝ (edgeMap L) (y-t,0,s,t))
    (h₂ : AnalyticAt ℝ (edgeMap L) (y,0,s,t)) (μ : ℝ) :
    HasDerivAt (fun w => pair L μ y t s 0 w 0) (error L μ t (y,s)) 0 := by
  have hprev : AnalyticAt ℝ (fun d => L (y-t) d s t) 0 :=
    h₁.comp_of_eq (f := fun d => (y-t,d,s,t)) (analyticAt_const.prod
      (analyticAt_id.prod analyticAt_const)) rfl
  let F := fun z : Param × ℝ => L z.1.1 z.2 z.1.2 t
  let p : Param × ℝ := ((y,s),0)
  have hf : AnalyticAt ℝ F p := h₂.comp_of_eq
    (f := fun z : Param × ℝ => (z.1.1,z.2,z.1.2,t))
    ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_const))) rfl
  let B := fderiv ℝ F p
  have hdiag : fderiv ℝ (diag L t) (y,s) = B.comp (ContinuousLinearMap.inl ℝ Param ℝ) :=
    (HasFDerivAt.comp (𝕜 := ℝ) (g := F) (f := fun z => (z,0)) (y,s)
      hf.differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left _ _)).fderiv
  have hsl : sl L t (y,s) = B (0,1) := by
    have hd : HasDerivAt (fun w : ℝ => ((y,s),w)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have hc : HasDerivAt (fun w => (shiftCurve μ y s w,-w)) ((1,μ*s),-1) 0 :=
    (shiftCurve_deriv μ y s).prodMk (hasDerivAt_id' (0:ℝ)).neg
  have ht : DifferentiableAt ℝ F (shiftCurve μ y s 0,-0) := by
    rw [shiftCurve_zero, neg_zero]; exact hf.differentiableAt
  have hc' := ht.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [shiftCurve_zero, neg_zero] at hc'
  have he : error L μ t (y,s) =
      deriv (fun d => L (y-t) d s t) 0 + B ((1,μ*s),-1) := by
    unfold error dx ds
    rw [hsl,hdiag,show ((1,μ*s),(-1:ℝ)) = (ex,(0:ℝ)) + (μ*s) • (ed,(0:ℝ)) - ((0:Param),1)
      by simp [ex,ed,Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk],map_sub,map_add,map_smul]
    simp only [sl,slope,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,smul_eq_mul]
    ring
  rw [he]
  simpa [pair,localEdge,Function.comp_def,F,shiftCurve,amp,B,p] using!
    hprev.differentiableAt.hasDerivAt.add hc'

theorem pair_shift (L : Lagrangian) (μ y t s c w : ℝ) :
    pair L μ y t s c w c = pair L μ (y+c) t (amp μ s c) 0 (w-c) 0 := by
  unfold pair localEdge
  rw [amp_add, amp_add, add_zero c, show c + (w-c) = w by ring,
    show y+c-t+0 = y-t+c by ring, show y+c+(w-c) = y+w by ring,
    sub_zero, show 0-(w-c) = c-w by ring]

end PrimePeriod.JetLadder

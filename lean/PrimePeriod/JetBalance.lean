-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetDiagonal

@[expose] public section
noncomputable section
namespace PrimePeriod.JetLadder
open Set Filter Topology Stages JetChanges JetScaled Passage AnchorJets
open Passage.ScaledLimits (oddOrder)

variable {L : Lagrangian} {μ y t s : ℝ} {I : Set ℝ} {m : ℕ} {u a W : Vertex}

def potential (W : Vertex) (μ y t s b : ℝ) := W (y+b) (amp μ s b) t

theorem endpoint (L : Lagrangian) (a W : Vertex) (μ y t s b r : ℝ) :
    localEdge (residual L a W μ) μ y t b (r-b) s =
      localEdge L μ y t (change a μ y t s b)
        (change a μ (y+t) t s r - change a μ y t s b) s -
      (potential W μ (y+t) t s r - potential W μ y t s b) := by
  unfold localEdge residual transformed delta potential change
  rw [show y+b+t+(r-b) = y+t+r by ring, amp_add, show b+(r-b) = r by ring, amp_add]
  congr 2 <;> ring

theorem pair_chain (L : Lagrangian) (a W : Vertex) (μ y t s c w : ℝ) :
    pair (residual L a W μ) μ y t s c w c =
      pair L μ y t s (change a μ (y-t) t s c) (change a μ y t s w)
        (change a μ (y+t) t s c) -
      (potential W μ (y+t) t s c - potential W μ (y-t) t s c) := by
  unfold pair
  rw [endpoint,endpoint,sub_add_cancel]
  ring

theorem pair_balance (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t) (μ y : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt
      (fun w => pair L μ y t s (u (y-t) s t) w (u (y+t) s t))
      (balance L μ u y s t) (u y s t) := by
  filter_upwards [state_local hL ht hu μ (y-t), state_local hL ht hu μ y] with s h₁ h₂
  have h1 := along (F := localEdge L μ (y-t) t) (r := s)
    (hasDerivAt_const (u y s t) (u (y-t) s t))
    ((hasDerivAt_id' (u y s t)).sub_const (u (y-t) s t))
    (by simpa only [inc,sub_add_cancel] using h₁)
  have h2 := along (F := localEdge L μ y t) (r := s)
    (hasDerivAt_id' (u y s t)) ((hasDerivAt_id' (u y s t)).const_sub (u (y+t) s t)) h₂
  have he := h1.add h2
  simp only [mul_zero,mul_one,zero_sub,mul_neg,sub_neg_eq_add] at he
  have hinc : inc u (y-t) s t = u y s t - u (y-t) s t := by simp [inc]
  unfold balance momentum load
  rw [hinc]
  convert he using 1
  · rfl
  · unfold inc
    ring

theorem pair_shift_deriv (hL : Admissible L I) (ht : t ∈ I)
    (c : Translation I) (μ y : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun w => pair L μ y t s (c.val s t) w (c.val s t))
      (error L μ t (shiftCurve μ y s (c.val s t))) (c.val s t) := by
  have hc : AnalyticAt ℝ (fun s => c.val s t) 0 := (c.analytic t ht).curry_left
  have hg : AnalyticAt ℝ (fun s => shiftCurve μ y s (c.val s t)) 0 :=
    (analyticAt_const.add hc).prod (analyticAt_id.mul (analyticAt_const.mul hc).rexp)
  have hl := hg.continuousAt.tendsto
  rw [c.zero t ht,shiftCurve_zero] at hl
  have h₁ : Tendsto (fun z : Param => (z.1-t,(0:ℝ),z.2,t)) (𝓝 (y,0)) (𝓝 (y-t,0,0,t)) :=
    (continuous_fst.continuousAt.sub continuousAt_const).tendsto.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (continuous_snd.continuousAt.tendsto.prodMk_nhds
        tendsto_const_nhds))
  have h₂ : Tendsto (fun z : Param => (z.1,(0:ℝ),z.2,t)) (𝓝 (y,0)) (𝓝 (y,0,0,t)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (continuous_snd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds))
  filter_upwards [(h₁.comp hl).eventually (hL t ht (y-t)).1.eventually_analyticAt,
    (h₂.comp hl).eventually (hL t ht y).1.eventually_analyticAt] with s h1 h2
  let d := c.val s t
  have h := pair_zero_deriv (L := L) (t := t) (y := y+d) (s := amp μ s d) h1 h2 μ
  have hh := HasDerivAt.comp_sub_const d d
    (f := fun w => pair L μ (y+d) t (amp μ s d) 0 w 0)
    (f' := error L μ t (y+d, amp μ s d)) (by rw [sub_self]; exact h)
  simp_rw [pair_shift L μ y t s (c.val s t)]
  exact hh

def jac (a : Vertex) (c : Translation I) (μ y t s : ℝ) :=
  deriv (change a μ y t s) (c.val s t)

theorem jac_regular (ha : RegularAt a t) (ht : t ∈ I) (c : Translation I) (μ y : ℝ) :
    AnalyticAt ℝ (jac a c μ y t) 0 ∧ jac a c μ y t 0 = 1 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (change a μ y t s) (c.val s t) := by
  let F := fun z : Param => change a μ y t z.1 z.2
  let g := fun s => (s,c.val s t)
  have hf : AnalyticAt ℝ F (0,0) :=
    RegularAt.change_an (Y := fun _ => y) (T := fun _ => t) (S := Prod.fst) (U := Prod.snd)
      ha μ analyticAt_const analyticAt_const analyticAt_fst analyticAt_snd rfl
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.prod (c.analytic t ht).curry_left
  rw [← show g 0 = (0,0) by simp [g,c.zero t ht]] at hf
  have he := hg.continuousAt.eventually hf.eventually_analyticAt
  refine ⟨?_,by simp [jac,ha.change_zero],he.mono fun _ h => h.curry_right.differentiableAt⟩
  apply ((eval_analytic hf.fderiv ed).comp hg).congr
  filter_upwards [he] with s hs
  exact (d_deriv hs.differentiableAt).symm

theorem balance_chain (S : Stage L μ I) (hL : Admissible L I)
    (hE : Admissible S.edge I) (ht : t ∈ I) (c : Translation I) (y : ℝ) :
    (fun s => balance L μ (c.center S.a μ) y s t * jac S.a c μ y t s) =ᶠ[𝓝 0]
      fun s => error S.edge μ t (shiftCurve μ y s (c.val s t)) := by
  have ha := S.change t ht
  filter_upwards [pair_balance hL ht (c.center_regular ht ha μ) μ y,
    pair_shift_deriv hE ht c μ y, (jac_regular ha ht c μ y).2.2] with s h1 h2 h3
  let d := c.val s t
  have h : HasDerivAt (fun w => pair L μ y t s (change S.a μ (y-t) t s d) w
      (change S.a μ (y+t) t s d)) (balance L μ (c.center S.a μ) y s t)
      (change S.a μ y t s d) := h1
  have he := (h.comp d h3.hasDerivAt).sub_const
    (potential S.W μ (y+t) t s d - potential S.W μ (y-t) t s d)
  have heq : (fun w => pair S.edge μ y t s d w d) =
      fun w => pair L μ y t s (change S.a μ (y-t) t s d)
        (change S.a μ y t s w) (change S.a μ (y+t) t s d) -
        (potential S.W μ (y+t) t s d - potential S.W μ (y-t) t s d) :=
    funext (pair_chain L S.a S.W μ y t s d)
  rw [show (fun w => pair S.edge μ y t s (c.val s t) w (c.val s t)) = _ from heq] at h2
  exact he.unique h2

theorem balance_zero (S : Stage L μ I) (hL : Admissible L I)
    (hE : Admissible S.edge I) (ht : t ∈ I) (c : Translation I) (y : ℝ)
    (hv : Vanish S.edge I (oddOrder (m+1)) (m+1)) (j : ℕ) (hj : j ≤ m) :
    coeff (balance L μ (c.center S.a μ)) j y t = 0 := by
  let g := fun s => shiftCurve μ y s (c.val s t)
  have hc : AnalyticAt ℝ (fun s => c.val s t) 0 := (c.analytic t ht).curry_left
  have hg : AnalyticAt ℝ g 0 :=
    (analyticAt_const.add hc).prod (analyticAt_id.mul (analyticAt_const.mul hc).rexp)
  have h0 : g 0 = (y,0) := by simp [g,c.zero t ht]
  have he := error_an hE ht μ y
  have hz := jet_on_curve he hg h0 (n := m)
    (Eventually.of_forall fun z => error_zero hE ht hv μ z)
  obtain ⟨ha,h1,_⟩ := jac_regular (S.change _ ht) ht c μ y
  have hn : jac S.a c μ y t 0 ≠ 0 := by rw [h1]; exact one_ne_zero
  have hid : (fun s => balance L μ (c.center S.a μ) y s t) =ᶠ[𝓝 0]
      fun s => error S.edge μ t (g s) * (jac S.a c μ y t s)⁻¹ := by
    filter_upwards [balance_chain S hL hE ht c y,ha.continuousAt.eventually_ne hn] with s hs hs'
    change _ * _ = error S.edge μ t (g s) at hs
    rw [← hs, mul_inv_cancel_right₀ hs']
  unfold coeff tcoef
  rw [hid.iteratedDeriv_eq, mul_jet (f := fun s => error S.edge μ t (g s))
    (g := fun s => (jac S.a c μ y t s)⁻¹) (he.comp_of_eq hg h0) (ha.inv hn) hz j hj, zero_div]

end PrimePeriod.JetLadder

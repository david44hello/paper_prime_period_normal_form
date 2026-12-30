-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetRows

@[expose] public section

/-!
# From analytically anchored tests to the divided action of §4.2

`exists_tested` selects a periodic configuration for each step at the
phase of the grid. Its displacement and the negative velocity derivative
of the divided edge supply the two fields. The balance law and the value
test follow by taking Taylor coefficients in exact real identities.
Neither a common radius nor a bound on the other displacements is assumed.
-/

noncomputable section
namespace PrimePeriod.JetScaled
open Filter Topology Finset Passage AnchorJets JetChanges

variable {G : Grid} {L : Lagrangian} {β μ : ℝ} {I : Set ℝ} {b : Anchor} {N : ℕ → ℕ}

theorem scale_zero {f : ℝ → ℝ} {j : ℕ} (h : iteratedDeriv j f 0 = 0) (c d : ℝ) :
    tcoef (fun r => f (c * r) / d) j = 0 := by
  rw [coef_div, ScaledLimits.scale_coef, tcoef, h, zero_div, mul_zero, zero_div]

namespace Samples
variable (D : Samples G L β μ I b N)

def defect (n : ℕ) (i : G.Site n) (r : ℝ) :=
  (D.P n i r - D.P n ((finRotate _).symm i) r) / G.ν n - D.H n i r

theorem defect_eq (n : ℕ) (i : G.Site n) :
    D.defect n i =ᶠ[𝓝 0] fun r =>
      partialAt L μ (G.Q n + 1) G.y (G.t n) (G.ν n ^ β * r) (D.w n (G.ν n ^ β * r))
        i.val / G.ν n ^ 2 := by
  have ht : Tendsto (fun r => G.ν n ^ β * r) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul (G.ν n ^ β)
  have ha : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k : G.Site n,
      AnalyticAt ℝ (tri (edge G L β μ n k)) ((D.X n k r,r),D.V n k r) := by
    apply Filter.eventually_all.mpr
    intro k
    exact ((D.regular n k).curve (D.x_an n k) (D.x_zero n k) (D.v_an n k) (D.v_zero n k)).2
  filter_upwards [ha, ht.eventually (D.jets n).genuine] with r hr hg
  let w := D.w n (G.ν n ^ β * r)
  have hd := cost_deriv (r := r) (edge G L β μ n) (restrictSite G n w) i hr
  rw [cost_variation G L β μ n r (D.right n) ((D.row n).closed _) i] at hd
  exact hd.unique ((hg i.val i.isLt).div_const (G.ν n ^ 2))

theorem defect_coeff (n : ℕ) (i : G.Site n) (h : ℕ) (hh : h < N n) :
    tcoef (D.defect n i) (h+1) = 0 := by
  rw [Taylor.tcoef_congr (D.defect_eq n i)]
  exact scale_zero ((D.jets n).partial_zero i.val i.isLt (h+1) hh) _ _

theorem balance (n h : ℕ) (hh : h < N n) (i : G.Site n) :
    G.bwd (fun m j => D.p m j h) n i =
      cf (h+1) (raw (Passage.Edge.force (scaledJets G L β μ n i))
        (D.u n i) (D.finite.velocity n i)) := by
  rw [D.force_coeff]
  let k := (finRotate (G.Q n+1)).symm i
  have ha : AnalyticAt ℝ (fun r => (D.P n i r - D.P n k r) / G.ν n) 0 := by
    simp only [div_eq_mul_inv]
    exact ((D.p_an n i).sub (D.p_an n k)).mul analyticAt_const
  have he := D.defect_coeff n i h hh
  unfold defect at he
  rw [coef_sub ha (D.h_an n i), coef_div, coef_sub (D.p_an n i) (D.p_an n k)] at he
  exact sub_eq_zero.mp he

theorem sum_eq (n : ℕ) (r : ℝ) :
    (∑ i, D.B n i r) = action L μ (G.Q n + 1) G.y (G.t n) (G.ν n ^ β * r)
      (D.w n (G.ν n ^ β * r)) / G.ν n ^ 2 :=
  cost_eq G L β μ n r (D.right n) ((D.row n).closed _)

theorem sum_zero (n h : ℕ) (hh : h < N n) : ∑ i, tcoef (D.B n i) (h+1) = 0 := by
  have he : tcoef (fun r => ∑ i, D.B n i r) (h+1) = 0 := by
    simp_rw [D.sum_eq]
    exact scale_zero ((D.jets n).value_zero (h+1) hh) _ _
  unfold tcoef at he ⊢
  rw [iteratedDeriv_fun_sum (f := D.B n) (fun i _ => (D.b_an n i).contDiffAt), sum_div] at he
  exact he

theorem value (n h : ℕ) (hh : h < N n) :
    G.mean (fun m j => cf (h+1) (raw (scaledJets G L β μ m j)
      (D.u m j) (D.finite.velocity m j))) n = 0 := by
  unfold Grid.mean
  simp only [D.value_coeff, D.sum_zero n h hh, zero_div]

include D in
theorem base (n : ℕ) (i : G.Site n) : Passage.Edge.Base (scaledJets G L β μ n i) := by
  have h := D.admissible (G.t n) (D.steps n)
  refine ScaledLimits.divided_base G L β μ n (D.right n) ?_
    (fun x => (h x).2.2.1) (fun x => (h x).2.2.2.1) (G.phase n i)
  intro x
  rw [ScaledLimits.base_k]
  exact neg_pos.mpr (h x).2.2.2.2

theorem tested : Tested G L β μ D.u D.p N := by
  change ScaledStationary D.finite
  exact ⟨D.base, D.orders, D.anchor_limit, fun n h _ i => D.momentum n i h,
    D.balance, D.value⟩

end Samples

/-- The concrete hypotheses suffice for the unexpanded equations of
`Passage.Tested` with exactly the given order function N. -/
theorem exists_tested (hL : Admissible L I) (ht : ∀ n, G.t n ∈ I)
    (hr : ∀ n, 0 < G.ν n) (hl : Tendsto G.t atTop (𝓝 G.t₀)) (hβ : 0 < β)
    (hN : Tendsto N atTop atTop) (hb : AnchorAt b G.t₀)
    (hj : ∀ n, Admits L μ (G.Q n + 1) (G.t n) (N n) b) :
    ∃ u p : Family G Motion, Tested G L β μ u p N := by
  choose w hw hs using fun n => (hj n).tests G.y
  let D : Samples G L β μ I b N := ⟨hL,ht,hr,hl,hβ,hN,hb,w,hw,hs⟩
  exact ⟨D.u,D.p,D.tested⟩

end PrimePeriod.JetScaled

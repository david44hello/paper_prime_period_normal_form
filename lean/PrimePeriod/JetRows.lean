-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetVariation
public import PrimePeriod.JetAnchorBounds

@[expose] public section
noncomputable section
namespace PrimePeriod.JetScaled
open Filter Topology Finset Passage AnchorJets JetChanges

variable {G : Grid} {n : ℕ} {L : Lagrangian} {β μ : ℝ}
    {I : Set ℝ} {b : Anchor} {N : ℕ → ℕ}

theorem regular_edge (hL : Admissible L I) (ht : G.t n ∈ I) (β μ : ℝ) (i : G.Site n) :
    Regular (edge G L β μ n i) := by
  let g := fun z : Point => (G.phase n i + z.1.1, G.ν n * z.2,
    G.ν n ^ β * z.1.2 * Real.exp (μ * z.1.1), G.t n)
  have hg : AnalyticAt ℝ g ((0,0),0) := by
    unfold g
    exact (analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)).prod
      ((analyticAt_const.mul analyticAt_snd).prod
        (((analyticAt_const.mul (analyticAt_snd.comp analyticAt_fst)).mul
          (analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).rexp).prod analyticAt_const))
  have he := (hL (G.t n) ht (G.phase n i)).1.comp_of_eq hg (by simp [g])
  unfold Regular tri edge divided
  simp only [div_eq_mul_inv]
  exact he.mul analyticAt_const

/-- One choice of the configurations for the fixed phase G.y. -/
structure Samples (G : Grid) (L : Lagrangian) (β μ : ℝ) (I : Set ℝ)
    (b : Anchor) (N : ℕ → ℕ) where
  admissible : Admissible L I
  steps : ∀ n, G.t n ∈ I
  right : ∀ n, 0 < G.ν n
  limit : Tendsto G.t atTop (𝓝 G.t₀)
  positive : 0 < β
  orders : Tendsto N atTop atTop
  anchor : AnchorAt b G.t₀
  w : ℕ → ℝ → ℕ → ℝ
  row : ∀ n, Row (G.Q n + 1) (b G.y (G.t n)) (w n)
  jets : ∀ n, StationaryJets L μ (G.Q n + 1) G.y (G.t n) (w n) (N n)

namespace Samples
variable (D : Samples G L β μ I b N)

def X (n : ℕ) (i : G.Site n) (r : ℝ) := D.w n (G.ν n ^ β * r) i.val
def V (n : ℕ) (i : G.Site n) (r : ℝ) := speed G n (fun k => D.X n k r) i
def P (n : ℕ) (i : G.Site n) (r : ℝ) := mom (edge G L β μ n i) (D.X n i r) (D.V n i r) r
def H (n : ℕ) (i : G.Site n) (r : ℝ) := force (edge G L β μ n i) (D.X n i r) (D.V n i r) r
def B (n : ℕ) (i : G.Site n) (r : ℝ) := edge G L β μ n i (D.X n i r) (D.V n i r) r

def u : Family G Motion := fun n i => motion (D.X n i)
def p : Family G Motion := fun n i => motion (D.P n i)
def finite : Passage.Finite G := ⟨scaledJets G L β μ, D.u, D.p, N⟩

include D in
theorem regular (n : ℕ) (i : G.Site n) : Regular (edge G L β μ n i) :=
  regular_edge D.admissible (D.steps n) β μ i

theorem x_an (n : ℕ) (i : G.Site n) : AnalyticAt ℝ (D.X n i) 0 :=
  ((D.row n).analytic i.val).comp_of_eq (f := fun r => G.ν n ^ β * r)
    (analyticAt_const.mul analyticAt_id) (mul_zero _)

theorem x_zero (n : ℕ) (i : G.Site n) : D.X n i 0 = 0 := by simp [X, (D.row n).zero]

theorem v_an (n : ℕ) (i : G.Site n) : AnalyticAt ℝ (D.V n i) 0 := by
  unfold V speed
  simp only [div_eq_mul_inv]
  exact ((D.x_an n _).sub (D.x_an n i)).mul analyticAt_const

theorem v_zero (n : ℕ) (i : G.Site n) : D.V n i 0 = 0 := by simp [V, speed, D.x_zero]

theorem p_an (n : ℕ) (i : G.Site n) : AnalyticAt ℝ (D.P n i) 0 :=
  ((D.regular n i).momentum.curve (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i)).1

theorem h_an (n : ℕ) (i : G.Site n) : AnalyticAt ℝ (D.H n i) 0 :=
  ((D.regular n i).load.curve (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i)).1

theorem b_an (n : ℕ) (i : G.Site n) : AnalyticAt ℝ (D.B n i) 0 :=
  ((D.regular n i).curve (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i)).1

theorem velocity (n : ℕ) (i : G.Site n) : D.finite.velocity n i = motion (D.V n i) := by
  funext h
  change (tcoef (D.X n (finRotate _ i)) (h+1) - tcoef (D.X n i) (h+1)) / G.ν n =
    tcoef (fun r => (D.X n (finRotate _ i) r - D.X n i r) / G.ν n) (h+1)
  rw [coef_div, coef_sub (D.x_an n _) (D.x_an n _)]

theorem momentum (n : ℕ) (i : G.Site n) (h : ℕ) :
    D.p n i h = cf (h+1) (raw (Passage.Edge.mom (scaledJets G L β μ n i))
      (D.u n i) (D.finite.velocity n i)) := by
  change tcoef (D.P n i) (h+1) = cf (h+1) (raw (Passage.Edge.mom (edgeJet (edge G L β μ n i)))
    (motion (D.X n i)) (D.finite.velocity n i))
  rw [D.velocity, ← edgeJet_mom, raw_coef (D.regular n i).momentum
    (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i)]
  rfl

theorem force_coeff (n : ℕ) (i : G.Site n) (h : ℕ) :
    cf h (raw (Passage.Edge.force (scaledJets G L β μ n i))
      (D.u n i) (D.finite.velocity n i)) = tcoef (D.H n i) h := by
  change cf h (raw (Passage.Edge.force (edgeJet (edge G L β μ n i)))
    (motion (D.X n i)) (D.finite.velocity n i)) = _
  rw [D.velocity, ← edgeJet_force (D.regular n i)]
  exact raw_coef (D.regular n i).load (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i) h

theorem value_coeff (n : ℕ) (i : G.Site n) (h : ℕ) :
    cf h (raw (scaledJets G L β μ n i) (D.u n i) (D.finite.velocity n i)) =
      tcoef (D.B n i) h := by
  rw [D.velocity]
  exact raw_coef (D.regular n i) (D.x_an n i) (D.x_zero n i) (D.v_an n i) (D.v_zero n i) h

theorem anchor_limit (h : ℕ) : Tendsto (fun n => D.u n 0 h) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := D.anchor.local_bound G.y (h+1)
  have ht : Tendsto (fun n => (G.y,G.t n)) atTop (𝓝 (G.y,G.t₀)) :=
    tendsto_const_nhds.prodMk_nhds D.limit
  refine ScaledLimits.anchor_limit (G := G) (h := h) (C := C)
    ⟨D.limit, Eventually.of_forall D.right⟩ D.positive ?_
  filter_upwards [ht.eventually hc] with n hn
  have he : D.X n 0 = fun r => b G.y (G.t n) (G.ν n ^ β * r) := by
    funext r
    exact (D.row n).anchor _
  change |tcoef (D.X n 0) (h+1)| ≤ _
  rw [he, ScaledLimits.scale_coef, abs_mul, abs_of_nonneg
    (pow_nonneg (Real.rpow_nonneg (D.right n).le β) (h+1)), mul_comm]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (Real.rpow_nonneg (D.right n).le _) _)

end Samples
end PrimePeriod.JetScaled

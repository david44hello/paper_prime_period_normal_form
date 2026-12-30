-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetChanges
public import PrimePeriod.Passage

@[expose] public section

/-!
# The anchor estimate used in §4.1

The normalized Taylor coefficients used by `Passage` are analytic in phase
and step. In particular the coefficient of the first displacement converges
along a sequence of tested rows, with no assumption on their radii.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Set Filter Topology
open Passage (tcoef)

variable {b : Anchor} {t y : ℝ}

theorem AnchorAt.coeff (hb : AnchorAt b t) (y : ℝ) (n : ℕ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => tcoef (b p.1 p.2) n) (y,t) := by
  let f := fun z : (ℝ × ℝ) × ℝ => b z.1.1 z.1.2 z.2
  have hf : AnalyticAt ℝ f ((y,t),0) := (hb.analytic y).comp_of_eq
    (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.2,z.2))
    ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  exact Passage.Taylor.analytic_coef hf n

theorem AnchorAt.local_bound (hb : AnchorAt b t) (y : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (y,t), |tcoef (b z.1 z.2) n| ≤ C := by
  let C := |tcoef (b y t) n| + 1
  have he : |tcoef (b y t) n| < C := lt_add_one _
  refine ⟨C, (abs_nonneg _).trans_lt he, ?_⟩
  exact ((hb.coeff y n).continuousAt.abs.eventually (gt_mem_nhds he)).mono
    fun _ h => le_of_lt h

/-- This applies even if the witnesses exist only eventually along the
sequence of steps. The zeroth site need not be fixed at displacement zero. -/
theorem AnchorAt.row_limit (hb : AnchorAt b t) {q : ℕ → ℕ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 t)) {u : ℕ → ℝ → ℕ → ℝ}
    (hu : ∀ᶠ i in atTop, Row (q i) (b y (x i)) (u i)) (n : ℕ) :
    Tendsto (fun i => tcoef (fun s => u i s 0) n) atTop (𝓝 (tcoef (b y t) n)) := by
  have he : Tendsto (fun i => (y,x i)) atTop (𝓝 (y,t)) :=
    tendsto_const_nhds.prodMk_nhds hx
  refine ((hb.coeff y n).continuousAt.tendsto.comp he).congr' ?_
  filter_upwards [hu] with i hi
  exact congrArg (fun f => tcoef f n) (funext hi.anchor).symm

theorem AnchorAt.scaled_row_limit (hb : AnchorAt b t) {q : ℕ → ℕ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 t)) {u : ℕ → ℝ → ℕ → ℝ}
    (hu : ∀ᶠ i in atTop, Row (q i) (b y (x i)) (u i)) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => tcoef (fun s => u i s 0) (n+1) * (w i)^(n+1)) atTop (𝓝 0) := by
  simpa using (hb.row_limit hx hu (n+1)).mul (hw.pow (n+1))

/-- With a periodic anchor, a single bound works on a compact set of
steps, simultaneously for every phase and all periods. -/
theorem compact_bound {J : Set ℝ} (hJ : IsCompact J)
    (hb : ∀ t ∈ J, AnchorAt b t)
    (hp : ∀ t ∈ J, ∀ s, Function.Periodic (fun y => b y t s) (2 * Real.pi)) (n : ℕ) :
    ∃ C > 0, ∀ t ∈ J, ∀ y, |tcoef (b y t) n| ≤ C := by
  let P := fun t y r => t ∈ J → r * |tcoef (b y t) n| ≤ 1
  have hper : ∀ t r, Function.Periodic (fun y => P t y r) (2 * Real.pi) := by
    intro t r y
    apply propext
    have he (ht : t ∈ J) : b (y+2*Real.pi) t = b y t := funext fun s => hp t ht s y
    constructor
    · intro h ht
      simpa only [he ht] using h ht
    · intro h ht
      rw [he ht]
      exact h ht
  have hm : ∀ t y a d, 0 < a → a ≤ d → P t y d → P t y a := by
    intro t y a d _ had h ht
    exact (mul_le_mul_of_nonneg_right had (abs_nonneg _)).trans (h ht)
  have hl : ∀ t ∈ J, ∀ y, ∃ r > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (t,y), P z.1 z.2 r := by
    intro t ht y
    obtain ⟨C,hC,h⟩ := (hb t ht).local_bound y n
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    have he : Tendsto (fun z : ℝ × ℝ => (z.2,z.1)) (𝓝 (t,y)) (𝓝 (y,t)) :=
      continuous_snd.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto
    filter_upwards [he.eventually h] with z hz
    intro _
    exact (inv_mul_le_iff₀ hC).mpr (by simpa using hz)
  obtain ⟨r,hr,h⟩ := phase_uniform hJ P hper hm hl
  refine ⟨r⁻¹, inv_pos.mpr hr, fun t ht y => ?_⟩
  rw [← one_div, le_div_iff₀ hr, mul_comm]
  exact h t ht y ht

end PrimePeriod.JetChanges

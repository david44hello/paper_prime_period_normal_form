-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Action
public import PrimePeriod.Implicit

@[expose] public section

/-!
# Pulling back an analytic anchor

Arguments of an anchor are in the order phase, step, amplitude.
A single choice of inverse works along the entire zero section. We select
the root of smallest absolute value when it is unique. Near any point of
the zero section the implicit solution is exactly this root. This avoids
any compatibility assumption on independently chosen local inverses.
-/

noncomputable section
namespace PrimePeriod.JetChanges
open Set Filter Topology

abbrev Anchor := ℝ → ℝ → ℝ → ℝ
abbrev Parameters := ℝ × ℝ × ℝ
abbrev Inputs := ℝ × ℝ × ℝ × ℝ

def anchorMap (b : Anchor) (x : Parameters) := b x.1 x.2.1 x.2.2

structure AnchorAt (b : Anchor) (t : ℝ) : Prop where
  analytic : ∀ y, AnalyticAt ℝ (anchorMap b) (y,t,0)
  zero : ∀ y, b y t 0 = 0

/-- At one step, with joint analyticity including variation of that step. -/
structure RegularAt (a : Vertex) (t : ℝ) : Prop where
  analytic : ∀ y, AnalyticAt ℝ (vertexMap a) (y,0,t)
  zero : ∀ y, a y 0 t = 0
  periodic : ∀ z, Function.Periodic (fun y => a y z t) (2 * Real.pi)

variable {a : Vertex} {b : Anchor} {μ t y : ℝ}

theorem anchorAt_zero (t : ℝ) : AnchorAt 0 t :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩

theorem regularAt_zero (t : ℝ) : RegularAt 0 t :=
  ⟨fun _ => analyticAt_const, fun _ => rfl, fun _ _ => rfl⟩

theorem RegularAt.change_zero (ha : RegularAt a t) (μ y : ℝ) :
    change a μ y t 0 = id := by
  funext w
  simp [change, amp, ha.zero]

theorem RegularAt.change_periodic (ha : RegularAt a t) (μ s : ℝ) :
    Function.Periodic (fun y => change a μ y t s) (2 * Real.pi) := by
  intro y
  funext w
  dsimp only [change]
  rw [add_right_comm y (2 * Real.pi) w]
  exact congrArg (w + ·) (ha.periodic (amp μ s w) (y+w))

theorem RegularAt.change_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {Y T S U : E → ℝ} (ha : RegularAt a (T x)) (μ : ℝ)
    (hy : AnalyticAt ℝ Y x) (ht : AnalyticAt ℝ T x) (hs : AnalyticAt ℝ S x)
    (hu : AnalyticAt ℝ U x) (hz : S x = 0) :
    AnalyticAt ℝ (fun z => change a μ (Y z) (T z) (S z) (U z)) x := by
  have he : AnalyticAt ℝ (fun z => amp μ (S z) (U z)) x :=
    hs.mul (analyticAt_const.mul hu).rexp
  exact hu.add ((ha.analytic (Y x + U x)).comp_of_eq ((hy.add hu).prod (he.prod ht))
    (by simp [hz, amp]))

/-- A selection on functions, so that periodicity of the data implies
periodicity even where the selected root has no local interpretation. -/
def nearestRoot (f : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ u, f u = 0 ∧ ∀ v, f v = 0 → |v| ≤ |u| → v = u then h.choose else 0

theorem nearestRoot_eq {f : ℝ → ℝ} {u : ℝ} (hu : f u = 0)
    (hmin : ∀ v, f v = 0 → |v| ≤ |u| → v = u) : nearestRoot f = u := by
  have h : ∃ w, f w = 0 ∧ ∀ v, f v = 0 → |v| ≤ |w| → v = w := ⟨u, hu, hmin⟩
  unfold nearestRoot
  rw [dite_eq_left h]
  rcases le_total |h.choose| |u| with hl | hl
  · exact hmin _ h.choose_spec.1 hl
  · exact (h.choose_spec.2 _ hu hl).symm

theorem implicit_nearest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : E} {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (x,0)) (hz : f (x,0) = 0)
    (hd : deriv (fun w => f (x,w)) 0 ≠ 0) :
    AnalyticAt ℝ (fun z => nearestRoot (fun w => f (z,w))) x ∧
      ∀ᶠ z in 𝓝 x, f (z, nearestRoot (fun w => f (z,w))) = 0 := by
  obtain ⟨U,V,g,hU,hx,hV,h0,he,ha,hg,hs⟩ :=
    hf.exists_analyticOnNhd_implicit_scalar hz hd
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0)
  have hsmall : ∀ᶠ z in 𝓝 x, |g z| < r :=
    (ha x hx).continuousAt.abs.eventually (gt_mem_nhds (by simpa [he] using hr))
  have hroot (z : E) (hu : z ∈ U) : f (z, g z) = 0 := (hs z hu _ (hg z hu)).mpr rfl
  have heq : g =ᶠ[𝓝 x] fun z => nearestRoot (fun w => f (z,w)) := by
    filter_upwards [hU.mem_nhds hx, hsmall] with z hu hb
    symm
    apply nearestRoot_eq (hroot z hu)
    intro v hv hl
    have hv' : v ∈ V := hrV (by simpa [Metric.mem_ball, Real.dist_eq] using hl.trans_lt hb)
    exact (hs z hu v hv').mp hv
  refine ⟨(ha x hx).congr heq, ?_⟩
  filter_upwards [hU.mem_nhds hx, heq] with z hu he'
  exact he' ▸ hroot z hu

/-- The last argument is the displacement before the change of variables. -/
def inverse (a : Vertex) (μ y t s u : ℝ) :=
  nearestRoot fun w => change a μ y t s w - u

def inverseMap (a : Vertex) (μ : ℝ) (x : Inputs) :=
  inverse a μ x.1 x.2.1 x.2.2.1 x.2.2.2

theorem RegularAt.inverse_zero (ha : RegularAt a t) (μ y : ℝ) :
    inverse a μ y t 0 0 = 0 := by
  apply nearestRoot_eq
  · simp [ha.change_zero]
  · intro v hv _
    simpa [ha.change_zero] using hv

theorem RegularAt.inverse_periodic (ha : RegularAt a t) (μ s u : ℝ) :
    Function.Periodic (fun y => inverse a μ y t s u) (2 * Real.pi) := by
  intro y
  dsimp only [inverse]
  rw [show change a μ (y + 2 * Real.pi) t s = change a μ y t s from ha.change_periodic μ s y]

theorem RegularAt.inverse_local (ha : RegularAt a t) (μ y : ℝ) :
    AnalyticAt ℝ (inverseMap a μ) (y,t,0,0) ∧
    ∀ᶠ x : Inputs in 𝓝 (y,t,0,0),
      change a μ x.1 x.2.1 x.2.2.1 (inverseMap a μ x) = x.2.2.2 := by
  let x : Inputs := (y,t,0,0)
  let f := fun p : Inputs × ℝ => change a μ p.1.1 p.1.2.1 p.1.2.2.1 p.2 - p.1.2.2.2
  have h₁ : AnalyticAt ℝ (fun p : Inputs × ℝ => p.1) (x,0) := analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun p : Inputs × ℝ => p.1.2) (x,0) := analyticAt_snd.comp h₁
  have h₃ : AnalyticAt ℝ (fun p : Inputs × ℝ => p.1.2.2) (x,0) := analyticAt_snd.comp h₂
  have hf : AnalyticAt ℝ f (x,0) := by
    apply AnalyticAt.sub _ (analyticAt_snd.comp h₃)
    exact RegularAt.change_an (T := fun p : Inputs × ℝ => p.1.2.1) ha μ
      (analyticAt_fst.comp h₁) (analyticAt_fst.comp h₂) (analyticAt_fst.comp h₃) analyticAt_snd rfl
  have hz : f (x,0) = 0 := by simp [f, x, ha.change_zero]
  have hd : deriv (fun w => f (x,w)) 0 ≠ 0 := by simp [f, x, ha.change_zero]
  obtain ⟨han, hsol⟩ := implicit_nearest hf hz hd
  exact ⟨han, hsol.mono fun _ h => sub_eq_zero.mp h⟩

/-- A curve through the zero section can be pulled back using the same
inverse as the anchor. -/
theorem RegularAt.inverse_curve (ha : RegularAt a t) (μ y : ℝ)
    {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    AnalyticAt ℝ (fun s => inverse a μ y t s (u s)) 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), change a μ y t s (inverse a μ y t s (u s)) = u s := by
  let g := fun s => (y,t,s,u s)
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.prod
    (analyticAt_const.prod (analyticAt_id.prod hu))
  have he : g 0 = (y,t,0,0) := by simp [g, hz]
  have h := ha.inverse_local μ y
  rw [← he] at h
  exact ⟨h.1.comp hg, hg.continuousAt.eventually h.2⟩

def pullAnchor (a : Vertex) (μ : ℝ) (b : Anchor) : Anchor :=
  fun y t s => inverse a μ y t s (b y t s)

theorem AnchorAt.pull (hb : AnchorAt b t) (ha : RegularAt a t) (μ : ℝ) :
    AnchorAt (pullAnchor a μ b) t := by
  constructor
  · intro y
    let g := fun x : Parameters => (x.1,x.2.1,x.2.2,anchorMap b x)
    have hg : AnalyticAt ℝ g (y,t,0) := analyticAt_fst.prod
      ((analyticAt_fst.comp analyticAt_snd).prod
        ((analyticAt_snd.comp analyticAt_snd).prod (hb.analytic y)))
    exact (ha.inverse_local μ y).1.comp_of_eq hg (by simp [g, anchorMap, hb.zero])
  · intro y
    simp [pullAnchor, hb.zero, ha.inverse_zero]

theorem AnchorAt.pull_eq (hb : AnchorAt b t) (ha : RegularAt a t) (μ y : ℝ) :
    ∀ᶠ x : Parameters in 𝓝 (y,t,0),
      change a μ x.1 x.2.1 x.2.2 (anchorMap (pullAnchor a μ b) x) = anchorMap b x := by
  let g := fun x : Parameters => (x.1,x.2.1,x.2.2,anchorMap b x)
  have hg : AnalyticAt ℝ g (y,t,0) := analyticAt_fst.prod
    ((analyticAt_fst.comp analyticAt_snd).prod
      ((analyticAt_snd.comp analyticAt_snd).prod (hb.analytic y)))
  have h := (ha.inverse_local μ y).2
  rw [← show g (y,t,0) = (y,t,0,0) by simp [g, anchorMap, hb.zero]] at h
  exact hg.continuousAt.eventually h

theorem RegularAt.pull_periodic (ha : RegularAt a t) (μ s : ℝ)
    (hb : Function.Periodic (fun y => b y t s) (2 * Real.pi)) :
    Function.Periodic (fun y => pullAnchor a μ b y t s) (2 * Real.pi) := by
  intro y
  dsimp only [pullAnchor]
  rw [show b (y + 2 * Real.pi) t s = b y t s from hb y]
  exact ha.inverse_periodic μ s _ y

end PrimePeriod.JetChanges

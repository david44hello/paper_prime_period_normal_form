-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetCenter
public import PrimePeriod.JetFields

@[expose] public section
noncomputable section
namespace PrimePeriod.JetLadder
open Set Filter Topology JetChanges JetScaled Passage Passage.Substitution

variable {L : Lagrangian} {μ y t s : ℝ} {I : Set ℝ} {u : Vertex} {j : ℕ}

/-- Displacement and increment are independent arguments of the local edge. -/
def localEdge (L : Lagrangian) (μ y t : ℝ) : Tri :=
  fun x d s => L (y+x) d (amp μ s x) t

def inc (u : Vertex) : Vertex := fun y s t => u (y+t) s t - u y s t
def momentum (L : Lagrangian) (μ : ℝ) (u : Vertex) : Vertex :=
  fun y s t => mom (localEdge L μ y t) (u y s t) (inc u y s t) s
def load (L : Lagrangian) (μ : ℝ) (u : Vertex) : Vertex :=
  fun y s t => force (localEdge L μ y t) (u y s t) (inc u y s t) s
def balance (L : Lagrangian) (μ : ℝ) (u : Vertex) : Vertex :=
  fun y s t => momentum L μ u y s t - momentum L μ u (y-t) s t - load L μ u y s t

theorem local_regular (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) :
    JetScaled.Regular (localEdge L μ y t) := by
  let g : Point → ℝ × ℝ × ℝ × ℝ := fun z => (y+z.1.1,z.2,amp μ z.1.2 z.1.1,t)
  have hx : AnalyticAt ℝ (fun z : Point => z.1.1) ((0,0),0) := analyticAt_fst.comp analyticAt_fst
  have hg : AnalyticAt ℝ g ((0,0),0) :=
    (analyticAt_const.add hx).prod (analyticAt_snd.prod
      (((analyticAt_snd.comp analyticAt_fst).mul (analyticAt_const.mul hx).rexp).prod analyticAt_const))
  exact (hL t ht y).1.comp_of_eq hg (by simp [g,amp])

theorem inc_regular (hu : RegularAt u t) : RegularAt (inc u) t := by
  constructor
  · intro y
    have h : AnalyticAt ℝ (fun x : Parameters => x.2) (y,0,t) := analyticAt_snd
    exact ((hu.analytic (y+t)).comp_of_eq
      ((analyticAt_fst.add (analyticAt_snd.comp h)).prod h) rfl).sub (hu.analytic y)
  · intro y
    simp [inc,hu.zero]
  · intro s y
    dsimp only [inc]
    rw [add_right_comm y]
    exact congrArg₂ (· - ·) (hu.periodic s (y+t)) (hu.periodic s y)

theorem state_local (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t) (μ y : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ (tri (localEdge L μ y t))
      ((u y s t,s),inc u y s t) :=
  ((local_regular hL ht μ y).curve (amp_an hu y) (hu.zero _)
    (amp_an (inc_regular hu) y) ((inc_regular hu).zero _)).2

theorem load_an (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t) (μ y : ℝ) :
    AnalyticAt ℝ (fun s => load L μ u y s t) 0 :=
  ((local_regular hL ht μ y).load.curve (amp_an hu y) (hu.zero _)
    (amp_an (inc_regular hu) y) ((inc_regular hu).zero _)).1

def args (μ : ℝ) (u : Vertex) (x : Parameters) :=
  (x.1 + vertexMap u x,vertexMap (inc u) x,amp μ x.2.1 (vertexMap u x),x.2.2)

theorem args_zero (hu : RegularAt u t) (μ y : ℝ) : args μ u (y,0,t) = (y,0,0,t) := by
  simp [args, vertexMap, hu.zero, (inc_regular hu).zero, amp]

theorem args_an (hu : RegularAt u t) (μ y : ℝ) : AnalyticAt ℝ (args μ u) (y,0,t) := by
  have hs : AnalyticAt ℝ (fun x : Parameters => x.2) (y,0,t) := analyticAt_snd
  exact (analyticAt_fst.add (hu.analytic y)).prod (((inc_regular hu).analytic y).prod
    (((analyticAt_fst.comp hs).mul (analyticAt_const.mul (hu.analytic y)).rexp).prod
      (analyticAt_snd.comp hs)))

theorem momentum_an (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t) (μ y : ℝ) :
    AnalyticAt ℝ (vertexMap (momentum L μ u)) (y,0,t) := by
  let d : Inputs := (0,1,0,0)
  have hg := args_an hu μ y
  have hf := (hL t ht y).1
  rw [← args_zero hu μ y] at hf
  have h := AnchorJets.eval_analytic (hf.fderiv.comp hg) d
  apply h.neg.congr
  filter_upwards [hg.continuousAt.eventually hf.eventually_analyticAt] with x hx
  let z := args μ u x
  have hl : HasDerivAt (fun v => (z.1,v,z.2.2)) d z.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hd := hx.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2.1 hl
  exact congrArg Neg.neg hd.deriv.symm

theorem momentum_zero (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t) (μ y : ℝ) :
    momentum L μ u y 0 t = 0 := by
  simp [momentum,mom,localEdge,hu.zero,(inc_regular hu).zero,amp,(hL t ht y).2.2.2.1]

theorem momentum_period (h : Data L μ I) (ht : t ∈ I) (hu : RegularAt u t) (j : ℕ) :
    Function.Periodic (fun y => coeff (momentum L μ u) j y t) (2*Real.pi) := by
  intro y
  apply Taylor.tcoef_congr
  have hlim : Tendsto (fun s => args μ u (y,s,t)) (𝓝 0) (𝓝 (y,0,0,t)) := by
    rw [← args_zero hu μ y]
    exact (args_an hu μ y).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have he := eventually_eventually_nhds.mpr (Stages.patch_of_domain h.domain ht y).2
  filter_upwards [hlim.eventually he] with s hs
  have hp : u (y+2*Real.pi) s t = u y s t := hu.periodic s y
  have hd : inc u (y+2*Real.pi) s t = inc u y s t := (inc_regular hu).periodic s y
  dsimp only [momentum,mom,localEdge]
  rw [hp,hd,add_right_comm y]
  apply congrArg Neg.neg
  apply Filter.EventuallyEq.deriv_eq
  have hv : Tendsto (fun d => (y+u y s t,d,amp μ s (u y s t),t))
      (𝓝 (inc u y s t)) (𝓝 (args μ u (y,s,t))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact hv.eventually hs

theorem momentum_coeff_an (hL : Admissible L I) (ht : t ∈ I) (hu : RegularAt u t)
    (μ : ℝ) (j : ℕ) (y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (coeff (momentum L μ u) j)) (y,t) := by
  have hb : AnchorAt (fun y t s => momentum L μ u y s t) t := by
    refine ⟨fun x => ?_, momentum_zero hL ht hu μ⟩
    exact (momentum_an hL ht hu μ x).comp_of_eq
      (f := fun z : Parameters => (z.1,z.2.2,z.2.1))
      (analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod
        (analyticAt_fst.comp analyticAt_snd))) rfl
  exact hb.coeff y j

/-- Formal substitution needs only the finite input jets. -/
theorem raw_cut (A : Passage.Edge) (u v : Motion) (n : ℕ) :
    cf n (raw A u v) = cf n (raw A (cut n u) (cut n v)) := by
  unfold raw
  apply plug_prefix v (h := n) _ _ _ le_rfl
  intro a j hj
  simp only [col, PowerSeries.coeff_mk]
  exact plug_prefix u _ _ (fun _ _ _ => rfl) hj

theorem eval_prefix {F : Tri} (hf : JetScaled.Regular F) {u v u' v' : ℝ → ℝ}
    (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0) (hv : AnalyticAt ℝ v 0) (hw : v 0 = 0)
    (hu' : AnalyticAt ℝ u' 0) (hz' : u' 0 = 0) (hv' : AnalyticAt ℝ v' 0) (hw' : v' 0 = 0)
    (he : ∀ i ≤ j, tcoef u i = tcoef u' i) (hd : ∀ i ≤ j, tcoef v i = tcoef v' i) :
    tcoef (fun s => F (u s) (v s) s) j = tcoef (fun s => F (u' s) (v' s) s) j := by
  have h1 : cut j (motion u) = cut j (motion u') := by
    funext i
    by_cases h : i < j <;> simp [cut,motion,h,he]
  have h2 : cut j (motion v) = cut j (motion v') := by
    funext i
    by_cases h : i < j <;> simp [cut,motion,h,hd]
  rw [← raw_coef hf hu hz hv hw, ← raw_coef hf hu' hz' hv' hw',
    raw_cut _ (motion u), raw_cut _ (motion u'), h1,h2]

end PrimePeriod.JetLadder

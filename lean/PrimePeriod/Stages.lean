-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Main
public import PrimePeriod.ScaledLimits
public import PrimePeriod.Compose
public import PrimePeriod.JetAnchorBounds
public import PrimePeriod.PowerJet
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod.Stages
open JetChanges Passage.ScaledLimits

variable {L : Edge} {I : Set ℝ} {μ t : ℝ} {a W : Vertex}

def Patch (L : Edge) (t : ℝ) : Prop :=
  ∀ y, AnalyticAt ℝ (edgeMap L) (y,0,0,t) ∧
    ∀ᶠ x : ℝ × ℝ × ℝ × ℝ in 𝓝 (y,0,0,t),
      L (x.1+2*Real.pi) x.2.1 x.2.2.1 x.2.2.2 = edgeMap L x

theorem patch_of_domain (hd : CircleDomain L I) (ht : t ∈ I) : Patch L t := by
  obtain ⟨V,hV,R,hR,h⟩ := hd t ht
  have h0 : |(0:ℝ)| < R := by simpa using hR
  intro y
  refine ⟨(h _ (mem_of_mem_nhds hV) _ _ h0 h0).2 y,?_⟩
  have hu : Continuous (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) := by fun_prop
  have hd' : Continuous (fun x : ℝ × ℝ × ℝ × ℝ ↦ |x.2.1|) := by fun_prop
  have hz : Continuous (fun x : ℝ × ℝ × ℝ × ℝ ↦ |x.2.2.1|) := by fun_prop
  filter_upwards [(hu.tendsto (y,0,0,t)) hV,(hd'.tendsto (y,0,0,t)) (gt_mem_nhds h0),
    (hz.tendsto (y,0,0,t)) (gt_mem_nhds h0)] with x hx h1 h2
  exact (h _ hx _ _ h1 h2).1 x.1

theorem data_of_patch (ho : IsOpen I) (h : ∀ u ∈ I, Patch L u) (ht : t ∈ I) :
    EdgeData L t := by
  constructor
  · intro x
    let p : ((ℝ × ℝ) × ℝ) × ℝ := (((x,t),0),0)
    have h1 : AnalyticAt ℝ (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦ z.1) p := analyticAt_fst
    have h2 := analyticAt_fst.comp h1
    exact (h _ ht x).1.comp_of_eq ((analyticAt_fst.comp h2).prod
      (analyticAt_snd.prod ((analyticAt_snd.comp h1).prod (analyticAt_snd.comp h2)))) rfl
  · filter_upwards [ho.mem_nhds ht] with u hu x
    have hg : Continuous (fun p : ℝ × ℝ ↦ (x,p.2,p.1,u)) := by fun_prop
    have hnear := (hg.tendsto (0,0)).eventually (h u hu x).2
    obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hnear
    filter_upwards [hA] with z hz
    filter_upwards [hB] with d hd
    exact hsub (show (z,d) ∈ A ×ˢ B from ⟨hz,hd⟩)

def arg (a : Vertex) (μ : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :=
  let y := x.1
  let d := x.2.1
  let z := x.2.2.1
  let t := x.2.2.2
  (y + a y z t,d + a (y+t+d) (amp μ z d) t - a y z t,amp μ z (a y z t),t)

theorem arg_base (ha : RegularAt a t) (μ y : ℝ) :
    arg a μ (y,0,0,t) = (y,0,0,t) := by simp [arg,amp,ha.zero]

theorem arg_regular (ha : RegularAt a t) (μ y : ℝ) :
    AnalyticAt ℝ (arg a μ) (y,0,0,t) ∧ AnalyticAt ℝ (edgeMap (delta a μ)) (y,0,0,t) := by
  let x : ℝ × ℝ × ℝ × ℝ := (y,0,0,t)
  have hy : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.1) x := analyticAt_fst
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2) x := analyticAt_snd
  have hd := analyticAt_fst.comp hs
  have hzt := analyticAt_snd.comp hs
  have hz := analyticAt_fst.comp hzt
  have ht := analyticAt_snd.comp hzt
  have h0 := (ha.analytic y).comp_of_eq (hy.prod hzt) rfl
  have hm := hz.mul (((analyticAt_const (v := μ)).mul hd).rexp)
  have h1 := (ha.analytic (y+t)).comp_of_eq (((hy.add ht).add hd).prod (hm.prod ht))
    (by simp [x])
  exact ⟨(hy.add h0).prod (((hd.add h1).sub h0).prod
    ((hz.mul (((analyticAt_const (v := μ)).mul h0).rexp)).prod ht)),h1.sub h0⟩

theorem patch_residual (h : Patch L t) (ha : RegularAt a t) (hW : RegularAt W t)
    (μ : ℝ) {I : Set ℝ} (ho : IsOpen I) (ht : t ∈ I)
    (hap : ∀ u ∈ I, RegularAt a u) (hWp : ∀ u ∈ I, RegularAt W u) :
    Patch (residual L a W μ) t := by
  intro y
  have har := (arg_regular ha μ y).1
  have hb := arg_base ha μ y
  refine ⟨((h y).1.comp_of_eq har hb).sub (arg_regular hW μ y).2,?_⟩
  have hlim := har.continuousAt.tendsto
  rw [hb] at hlim
  have hc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) := by fun_prop
  filter_upwards [hlim.eventually (h y).2,(hc.tendsto (y,0,0,t)) (ho.mem_nhds ht)]
    with x hx hxt
  rcases x with ⟨v,d,z,u⟩
  have he (w b : ℝ) : a (w+2*Real.pi) b u = a w b u := (hap u hxt).periodic b w
  have hf (w b : ℝ) : W (w+2*Real.pi) b u = W w b u := (hWp u hxt).periodic b w
  dsimp only [edgeMap,residual,transformed,delta]
  rw [show v+2*Real.pi+u+d = v+u+d+2*Real.pi by ring, he,he,hf,hf,add_right_comm v]
  exact congrArg (· - (W (v+u+d) (amp μ z d) u - W v z u)) hx

theorem residual_base (ha : RegularAt a t) (hW : RegularAt W t)
    (L : Edge) (μ y d : ℝ) : residual L a W μ y d 0 t = L y d 0 t := by
  simp [residual,transformed,delta,amp,ha.zero,hW.zero]

/-- The current edge is always a finite coordinate change and endpoint subtraction. -/
structure Stage (L : Edge) (μ : ℝ) (I : Set ℝ) where
  a : Vertex
  W : Vertex
  change : ∀ t ∈ I, RegularAt a t
  potential : ∀ t ∈ I, RegularAt W t

def Stage.edge (S : Stage L μ I) : Edge := residual L S.a S.W μ

def initial (L : Edge) (μ : ℝ) (I : Set ℝ) : Stage L μ I :=
  ⟨0,0,fun t _ ↦ regularAt_zero t, fun t _ ↦ regularAt_zero t⟩

theorem initial_edge (L : Edge) (μ : ℝ) (I : Set ℝ) : (initial L μ I).edge = L := by
  funext y d z t
  simp [initial,Stage.edge,residual,transformed,delta,amp]

theorem Stage.data (S : Stage L μ I) (h : Data L μ I) (ht : t ∈ I) :
    EdgeData S.edge t :=
  data_of_patch h.openSet (fun u hu ↦ patch_residual (patch_of_domain h.domain hu)
    (S.change u hu) (S.potential u hu) μ h.openSet hu S.change S.potential) ht

theorem Stage.base (S : Stage L μ I) (ht : t ∈ I) (y : ℝ) :
    (fun d ↦ S.edge y d 0 t) = fun d ↦ L y d 0 t :=
  funext (residual_base (S.change _ ht) (S.potential _ ht) L μ y)

theorem Stage.positive (S : Stage L μ I) (h : Data L μ I) (ht : t ∈ I) (y : ℝ) :
    0 < k S.edge t y := by
  simp only [k,coef,Passage.tcoef,iteratedDeriv_zero, Nat.factorial_zero,Nat.cast_one,div_one]
  change 0 < -2 * (iteratedDeriv 2 (fun d ↦ S.edge y d 0 t) 0 / ((2:ℕ).factorial:ℝ))
  rw [S.base ht]
  have hh := (h.base _ ht y).2.2.2.2
  norm_num [Nat.factorial]
  linarith

end PrimePeriod.Stages

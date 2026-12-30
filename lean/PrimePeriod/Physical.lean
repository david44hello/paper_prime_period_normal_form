-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Preparation
public import PrimePeriod.Stages
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod

def physicalEdge (L : Edge) (μ y z t u d : ℝ) := L (y+u) d (amp μ z u) t
def increment (a : Vertex) (y z t : ℝ) := a (y+t) z t - a y z t

/-- The two real equations, before pulling stationarity back to the new coordinates. -/
def Physical (L : Edge) (a p : Vertex) (μ y z t : ℝ) :=
  let d := increment a y z t
  let E := physicalEdge L μ y z t
  p y z t = -deriv (E (a y z t)) d ∧
    p y z t - p (y-t) z t = -deriv (fun u ↦ E u d) (a y z t)

def dilation (a : Vertex) (μ y z t : ℝ) := deriv (change a μ y t z) 0

private theorem along {f : ℝ → ℝ → ℝ} {x y : ℝ → ℝ} {u d h k : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (u,d))
    (hx : HasDerivAt x h 0) (hy : HasDerivAt y k 0) (h0 : x 0 = u) (h1 : y 0 = d) :
    HasDerivAt (fun b ↦ f (x b) (y b))
      (h * deriv (fun r ↦ f r d) u + k * deriv (f u) d) 0 := by
  let J := fderiv ℝ (Function.uncurry f) (u,d)
  have he : HasFDerivAt (Function.uncurry f) J (u,d) := hf.hasFDerivAt
  have h₁ : deriv (fun r ↦ f r d) u = J (1,0) := by
    let g := fun x : ℝ ↦ (x,d)
    have hg : HasDerivAt g (1,0) u := (hasDerivAt_id' u).prodMk (hasDerivAt_const u d)
    have hh : HasFDerivAt (Function.uncurry f) J (g u) := he
    exact (hh.comp_hasDerivAt u hg).deriv
  have h₂ : deriv (f u) d = J (0,1) := by
    let g := fun x : ℝ ↦ (u,x)
    have hg : HasDerivAt g (0,1) d := (hasDerivAt_const d u).prodMk (hasDerivAt_id' d)
    have hh : HasFDerivAt (Function.uncurry f) J (g d) := he
    exact (hh.comp_hasDerivAt d hg).deriv
  have ho : HasFDerivAt (Function.uncurry f) J (x 0, y 0) := by rwa [h0,h1]
  have ht := ho.comp_hasDerivAt 0 (hx.prodMk hy)
  have hu : J (h,k) = h * J (1,0) + k * J (0,1) := by
    rw [show (h,k) = h • ((1,0):ℝ × ℝ) + k • ((0,1):ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [hu] at ht
  rw [h₁,h₂]
  exact ht

variable {L : Edge} {a p : Vertex} {μ t y z : ℝ}

theorem physical_regular
    (h : AnalyticAt ℝ (edgeMap L) (Stages.arg a μ (y,0,z,t))) :
    DifferentiableAt ℝ (Function.uncurry (physicalEdge L μ y z t)) (a y z t,increment a y z t) := by
  let g := fun x : ℝ × ℝ ↦ (y+x.1,x.2,amp μ z x.1,t)
  have he : Stages.arg a μ (y,0,z,t) = g (a y z t,increment a y z t) := by
    simp [Stages.arg,g,increment,amp]
  rw [he] at h
  exact h.differentiableAt.comp _ (f := g) (by unfold g amp; fun_prop)

theorem derivative_change (ha : AnalyticAt ℝ (vertexMap a) (y,z,t)) (μ : ℝ) :
    HasDerivAt (change a μ y t z) (dilation a μ y z t) 0 := by
  have h : AnalyticAt ℝ (change a μ y t z) 0 := by
    have hm : AnalyticAt ℝ (fun d ↦ amp μ z d) 0 :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp)
    have hp : AnalyticAt ℝ (fun d ↦ (y+d,amp μ z d,t)) 0 :=
      (analyticAt_const.add analyticAt_id).prod (hm.prod analyticAt_const)
    exact analyticAt_id.add (ha.comp_of_eq hp (by simp [amp]))
  exact h.differentiableAt.hasDerivAt

theorem transformed_slope (h : Physical L a p μ y z t)
    (ha : AnalyticAt ℝ (vertexMap a) (y+t,z,t))
    (hL : AnalyticAt ℝ (edgeMap L) (Stages.arg a μ (y,0,z,t))) :
    slope (transformed L a μ) y z t = -p y z t * dilation a μ (y+t) z t := by
  have h0 : change a μ (y+t) t z 0 - a y z t = increment a y z t := by
    simp [change,amp,increment]
  have he := along (f := physicalEdge L μ y z t) (physical_regular hL)
    (hasDerivAt_const (0:ℝ) (a y z t)) ((derivative_change ha μ).sub_const (a y z t)) rfl h0
  have hd : deriv (physicalEdge L μ y z t (a y z t)) (increment a y z t) = -p y z t :=
    by rw [h.1,neg_neg]
  rw [zero_mul,zero_add,hd,mul_comm] at he
  exact he.deriv

theorem diagonal_shift (h : ∀ x, Physical L a p μ x z t)
    (ha : ∀ x, AnalyticAt ℝ (vertexMap a) (x,z,t))
    (hL : ∀ x, AnalyticAt ℝ (edgeMap L) (Stages.arg a μ (x,0,z,t))) (y : ℝ) :
    slope (transformed L a μ) (y+t) z t = slope (transformed L a μ) y z t +
      deriv (fun b ↦ transformed L a μ (y+t+b) 0 (amp μ z b) t) 0 := by
  let x := y+t
  have h₁ := derivative_change (ha x) μ
  have h₂ := derivative_change (ha (x+t)) μ
  have hd := along (f := physicalEdge L μ x z t) (physical_regular (hL x))
    h₁ (h₂.sub h₁) (by simp [change,amp]) (by simp [increment,change,amp])
  have he : (fun b ↦ transformed L a μ (x+b) 0 (amp μ z b) t) =
      (fun b ↦ physicalEdge L μ x z t (change a μ x t z b)
        (change a μ (x+t) t z b - change a μ x t z b)) := by
    funext b
    simp only [transformed,physicalEdge,change,amp,mul_zero,Real.exp_zero,mul_one,
      zero_add,add_zero,add_right_comm x b t]
    rw [mul_add μ b,Real.exp_add]
    congr 1 <;> ring
  rw [transformed_slope (h (y+t)) (ha _) (hL _),transformed_slope (h y) (ha _) (hL _)]
  change -p x z t * dilation a μ (x+t) z t = -p y z t * dilation a μ x z t +
    deriv (fun b ↦ transformed L a μ (x+b) 0 (amp μ z b) t) 0
  simp only [Pi.sub_apply] at hd
  rw [he,hd.deriv]
  have h₃ : deriv (fun u ↦ physicalEdge L μ x z t u (increment a x z t)) (a x z t) =
      -(p x z t - p y z t) := by
    have hh := (h x).2
    rw [show x-t=y by dsimp [x]; ring] at hh
    rw [hh,neg_neg]
  have h₄ : deriv (physicalEdge L μ x z t (a x z t)) (increment a x z t) = -p x z t :=
    by rw [(h x).1,neg_neg]
  rw [h₃,h₄]
  ring

end PrimePeriod

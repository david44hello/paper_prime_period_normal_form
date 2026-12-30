-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Stages
public import PrimePeriod.Division
public import PrimePeriod.MeanFix
@[expose] public section
noncomputable section
open Filter Set Topology Finset
namespace PrimePeriod.Stages
open JetChanges Passage.ScaledLimits

variable {L : Edge} {I : Set ℝ} {μ t : ℝ} {a W : Vertex} {j l : ℕ}

theorem reg_add (ha : RegularAt a t) (hW : RegularAt W t) : RegularAt (a+W) t := by
  refine ⟨fun y ↦ (ha.analytic y).add (hW.analytic y),?_,?_⟩
  · intro y; simp [ha.zero,hW.zero]
  · exact fun z y ↦ congrArg₂ (· + ·) (ha.periodic z y) (hW.periodic z y)

theorem reg_pull (ha : RegularAt a t) (hW : RegularAt W t) (μ : ℝ) :
    RegularAt (pull a W μ) t := by
  constructor
  · intro y
    have hy : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.1) (y,0,t) := analyticAt_fst
    have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2) (y,0,t) := analyticAt_snd
    have hz := analyticAt_fst.comp hs
    have ht := analyticAt_snd.comp hs
    have hm := (analyticAt_const (v := μ)).mul (ha.analytic y)
    exact (hW.analytic y).comp_of_eq
      ((hy.add (ha.analytic y)).prod ((hz.mul hm.rexp).prod ht))
      (by simp [vertexMap,ha.zero])
  · intro y
    simp [pull,amp,hW.zero]
  · intro z y
    have he : a (y+2*Real.pi) z t = a y z t := ha.periodic z y
    dsimp only [pull]
    rw [he, add_right_comm]
    exact hW.periodic _ _

def Stage.applyChange (S : Stage L μ I) (b V : Vertex)
    (hb : ∀ t ∈ I, RegularAt b t) (hV : ∀ t ∈ I, RegularAt V t) : Stage L μ I where
  a := b + pull b S.a μ
  W := pull b S.W μ + V
  change u hu := reg_add (hb u hu) (reg_pull (hb u hu) (S.change u hu) μ)
  potential u hu := reg_add (reg_pull (hb u hu) (S.potential u hu) μ) (hV u hu)

theorem Stage.apply_edge (S : Stage L μ I) (b V : Vertex)
    (hb : ∀ t ∈ I, RegularAt b t) (hV : ∀ t ∈ I, RegularAt V t) :
    (S.applyChange b V hb hV).edge = residual S.edge b V μ :=
  (compose_change L μ S.a S.W b V).symm

structure Coefficient (I : Set ℝ) where
  val : ℝ → ℝ → ℝ
  analytic : ∀ t ∈ I, ∀ y, AnalyticAt ℝ (Function.uncurry val) (y,t)
  periodic : ∀ t ∈ I, Function.Periodic (fun y ↦ val y t) (2*Real.pi)

def Coefficient.term (A : Coefficient I) (j : ℕ) : Vertex := fun y z t ↦ z^j * A.val y t

theorem Coefficient.reg (A : Coefficient I) (hj : 0 < j) (t : ℝ) (ht : t ∈ I) :
    RegularAt (A.term j) t := by
  constructor
  · intro y
    have hy : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.1) (y,0,t) := analyticAt_fst
    have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2) (y,0,t) := analyticAt_snd
    exact ((analyticAt_fst.comp hs).pow j).mul
      ((A.analytic _ ht y).comp_of_eq (hy.prod (analyticAt_snd.comp hs)) rfl)
  · intro y; simp [term,hj.ne']
  · exact fun z y ↦ congrArg (z^j * ·) (A.periodic _ ht y)

def difference (A : Coefficient I) (y t : ℝ) := A.val (y+t) t - A.val y t

def ResonantZero (I : Set ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → step p q ∈ I → ∀ y : ℝ,
    (1/(q:ℝ)) * ∑ i ∈ range q, F (y+i*step p q) (step p q) = 0

theorem solve_coefficient {F : ℝ → ℝ → ℝ} (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi)
    (hp : ∀ t ∈ I, Function.Periodic (fun y ↦ F y t) (2*Real.pi))
    (ha : ∀ t ∈ I, ∀ y, AnalyticAt ℝ (Function.uncurry F) (y,t))
    (hz : ResonantZero I F) :
    ∃ A : Coefficient I, ∀ t ∈ I, ∀ y, difference A y t = F y t := by
  obtain ⟨v,hv,hav,_,he⟩ := Division.lemma4_3 ho hi hp ha hz
  exact ⟨⟨v,hav,hv⟩,he⟩

def Stage.subtract (S : Stage L μ I) (A : Coefficient I) (hj : 0 < j) : Stage L μ I where
  a := S.a
  W := S.W + A.term j
  change := S.change
  potential t ht := reg_add (S.potential _ ht) (A.reg hj _ ht)

theorem Stage.sub_edge (S : Stage L μ I) (A : Coefficient I) (hj : 0 < j)
    (y d z t : ℝ) :
    (S.subtract A hj).edge y d z t = S.edge y d z t -
      z^j * (Real.exp (μ*d)^j * A.val (y+t+d) t - A.val y t) := by
  simp only [subtract,edge,residual,delta,Pi.add_apply,Coefficient.term,amp,mul_pow]
  ring

theorem Stage.sub_value (S : Stage L μ I) (h : Data L μ I) (A : Coefficient I)
    (hj : 0 < j) (ht : t ∈ I) (y : ℝ) (i : ℕ) :
    coef (S.subtract A hj).edge 0 i y t =
      coef S.edge 0 i y t - (if i = j then difference A y t else 0) := by
  have hl := patch_residual (patch_of_domain h.domain ht) (S.change _ ht)
    (S.potential _ ht) μ h.openSet ht S.change S.potential
  have ha : AnalyticAt ℝ (fun z ↦ S.edge y 0 z t) 0 :=
    (hl y).1.comp_of_eq (analyticAt_const.prod
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))) rfl
  rw [coef_diagonal,coef_diagonal]
  simp_rw [S.sub_edge, mul_zero, Real.exp_zero, one_pow,one_mul,add_zero]
  exact subtract_monomial ha j (difference A y t) i

def slopeChange (A : Coefficient I) (j : ℕ) (μ y t : ℝ) :=
  deriv (fun d ↦ Real.exp (μ*d)^j * A.val (y+t+d) t - A.val y t) 0

theorem Stage.sub_slope (S : Stage L μ I) (h : Data L μ I) (A : Coefficient I)
    (hj : 0 < j) (ht : t ∈ I) (y : ℝ) (i : ℕ) :
    coef (S.subtract A hj).edge 1 i y t =
      coef S.edge 1 i y t - (if i = j then slopeChange A j μ y t else 0) := by
  have hl := patch_residual (patch_of_domain h.domain ht) (S.change _ ht)
    (S.potential _ ht) μ h.openSet ht S.change S.potential
  have ha : AnalyticAt ℝ (fun z ↦ slope S.edge y z t) 0 :=
    (slope_analytic (hl y).1).comp_of_eq
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  rw [coef_linear,coef_linear]
  refine (Passage.Taylor.tcoef_congr ?_ i).trans
    (subtract_monomial ha j (slopeChange A j μ y t) i)
  have hc : Continuous (fun z : ℝ ↦ (y,(0:ℝ),z,t)) := by fun_prop
  filter_upwards [(hc.tendsto 0).eventually (hl y).1.eventually_analyticAt] with z hz
  have h1 : DifferentiableAt ℝ (fun d ↦ S.edge y d z t) 0 :=
    hz.differentiableAt.comp 0 (f := fun d ↦ (y,d,z,t)) (by fun_prop)
  have h2 : DifferentiableAt ℝ (fun d ↦ A.val (y+t+d) t) 0 :=
    ((A.analytic _ ht (y+t)).comp_of_eq
      ((analyticAt_const.add analyticAt_id).prod analyticAt_const) (by simp)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun d ↦ Real.exp (μ*d)^j * A.val (y+t+d) t - A.val y t) 0 :=
    ((DifferentiableAt.pow (by fun_prop : DifferentiableAt ℝ (fun d ↦ Real.exp (μ*d)) 0) _).mul
      h2).sub_const _
  have hd := h1.hasDerivAt.sub (h3.hasDerivAt.const_mul (z^j))
  simp_rw [S.sub_edge]
  exact hd.deriv

end PrimePeriod.Stages

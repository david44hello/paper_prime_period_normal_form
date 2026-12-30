-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Action
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

def exampleEdge (μ : ℝ) : Edge := fun _ d z _ ↦ amp μ z d - z - d^2 / 2

private theorem analytic_second_coord (x : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2.1) x := by
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.2) x := by
    apply analyticAt_snd
  have hf : AnalyticAt ℝ (fun v : ℝ × ℝ ↦ v.1) x.2 := by
    apply analyticAt_fst
  exact hf.comp hs

theorem example_edge_analytic (μ : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (edgeMap (exampleEdge μ)) x := by
  have hs : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2) x := by
    apply analyticAt_snd
  have hf : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ ↦ v.1) x.2 := by
    apply analyticAt_fst
  have hd : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.1) x :=
    hf.comp hs
  have hz : AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦ v.2.2.1) x :=
    (analytic_second_coord x.2).comp hs
  have hm : AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ × ℝ ↦ μ) x := by
    apply analyticAt_const
  have hh : AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ × ℝ ↦ (2 : ℝ)⁻¹) x := by
    apply analyticAt_const
  change AnalyticAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ ↦
    v.2.2.1 * Real.exp (μ * v.2.1) - v.2.2.1 - v.2.1 ^ 2 / 2) x
  simp only [pow_two, div_eq_mul_inv]
  exact ((hz.mul (hm.mul hd).rexp).sub hz).sub ((hd.mul hd).mul hh)

private theorem example_edge_deriv (μ y t : ℝ) :
    deriv (fun d ↦ exampleEdge μ y d 0 t) = fun d ↦ -d := by
  have he : (fun d ↦ exampleEdge μ y d 0 t) =
      (fun d : ℝ ↦ -(d ^ 2 / 2)) := by
    funext d
    simp [exampleEdge, amp]
  rw [he]
  funext d
  have hd : HasDerivAt (fun x : ℝ ↦ x) 1 d := hasDerivAt_id d
  have h : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2))
      (-((1 * d + d * 1) / 2)) d := by
    simp only [pow_two]
    exact ((hd.mul hd).div_const 2).neg
  rw [h.deriv]
  ring

theorem example_admissible (μ : ℝ) (I : Set ℝ) : Admissible (exampleEdge μ) I := by
  intro t _ y
  refine ⟨example_edge_analytic μ (y, 0, 0, t), ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  · simp [exampleEdge, amp]
  · rw [example_edge_deriv]
    simp
  · have hneg : HasDerivAt (fun d : ℝ ↦ -d) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      example_edge_deriv, hneg.deriv]
    norm_num

theorem example_chart (μ : ℝ) (I : Set ℝ) : NormalForm (exampleEdge μ) μ I := by
  intro t _
  refine ⟨Set.univ, Filter.univ_mem, 1, ⟨?_⟩⟩
  refine {
    a := fun _ _ _ ↦ 0
    W := fun _ z _ ↦ z
    K := fun _ _ _ _ ↦ 1
    pos := zero_lt_one
    regular := ?_
    zero := ?_
    periodic := ?_
    weight := ?_
    identity := ?_
  }
  · intro t _ y z _
    constructor
    · change AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) (y, z, t)
      apply analyticAt_const
    · exact analytic_second_coord (y, z, t)
  · intro t _ y
    exact ⟨rfl, rfl⟩
  · intro t _ z
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro t _ y d z _ _
    refine ⟨?_, zero_lt_one, rfl⟩
    change AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ × ℝ ↦ (1 : ℝ)) (y, d, z, t)
    apply analyticAt_const
  · intro t _ y d z _ _
    simp [transformed, exampleEdge, amp]

end PrimePeriod

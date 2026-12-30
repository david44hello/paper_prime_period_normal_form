-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Reconstruct
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod

/-- The analytic vertex change and the remaining diagonal obstruction. -/
structure StationaryChange (L : Edge) (μ : ℝ) (U : Set ℝ) (R : ℝ) where
  a : Vertex
  openSet : IsOpen U
  pos : 0 < R
  regular : ∀ t ∈ U, ∀ y z, |z| < R → AnalyticAt ℝ (vertexMap a) (y,z,t)
  zero : ∀ t ∈ U, ∀ y, a y 0 t = 0
  periodic : ∀ t ∈ U, ∀ z, Function.Periodic (fun y ↦ a y z t) (2*Real.pi)
  analytic : ∀ t ∈ U, ∀ y d z, |d| < R → |z| < R →
    AnalyticAt ℝ (edgeMap (transformed L a μ)) (y,d,z,t)
  phase : ∀ t ∈ U, ∀ d z, |d| < R → |z| < R →
    Function.Periodic (fun y ↦ transformed L a μ y d z t) (2*Real.pi)
  stationary : StationaryDiagonal (transformed L a μ) μ U R
  sums : ∀ p q : ℕ, 0 < q → p.Coprime q → step p q ∈ U → ∀ y z, |z| < R →
    (1/(q:ℝ)) * ∑ i ∈ range q, transformed L a μ (y+i*step p q) 0 z (step p q) = 0

variable {L : Edge} {μ R t : ℝ} {U I : Set ℝ}

theorem StationaryChange.base (C : StationaryChange L μ U R) (ht : t ∈ U) (y : ℝ) :
    (fun d ↦ transformed L C.a μ y d 0 t) = fun d ↦ L y d 0 t := by
  ext d
  simp [transformed,amp,C.zero t ht]

structure SolutionOf (F : Edge) (U : Set ℝ) (R : ℝ) where
  W : Vertex
  regular : ∀ t ∈ U, ∀ y z, |z| < R → AnalyticAt ℝ (vertexMap W) (y,z,t)
  zero : ∀ t ∈ U, ∀ y, W y 0 t = 0
  periodic : ∀ t ∈ U, ∀ z, Function.Periodic (fun y ↦ W y z t) (2*Real.pi)
  equation : ∀ t ∈ U, ∀ y z, |z| < R → W (y+t) z t - W y z t = F y 0 z t

theorem StationaryChange.prepare (C : StationaryChange L μ U R)
    (hL : Admissible L U) (D : SolutionOf (transformed L C.a μ) U R) :
    ∃ r, Nonempty (PrimitiveChart L μ U r) := by
  obtain ⟨r,hr,hrR,hamp⟩ := amp_small C.pos μ
  have h0 : |(0:ℝ)| < R := by simpa using C.pos
  have hz0 : ∀ u ∈ U, ∀ y,
      (fun d ↦ residual L C.a D.W μ y d 0 u) = fun d ↦ L y d 0 u := by
    intro u hu y
    funext d
    have hb := congrFun (C.base hu y) d
    simp only [residual,hb,delta,amp,zero_mul,D.zero u hu,sub_zero]
  refine ⟨r,⟨{
    a := C.a
    W := D.W
    regular := fun u hu y z hz ↦ ⟨C.regular u hu y z (hz.trans_le hrR),
      D.regular u hu y z (hz.trans_le hrR)⟩
    zero := fun u hu y ↦ ⟨C.zero u hu y, D.zero u hu y⟩
    periodic := fun u hu z ↦ ⟨C.periodic u hu z,D.periodic u hu z⟩
    normalized := ⟨C.openSet,hr,?_,?_,?_,?_,?_,?_⟩ }⟩⟩
  · intro u hu y d z hd hz
    have hf := C.analytic _ hu y d z (hd.trans_le hrR) (hz.trans_le hrR)
    exact hf.sub (endpoint_analytic (D.regular _ hu (y+u+d) _ (hamp d z hd hz))
      (D.regular _ hu y z (hz.trans_le hrR)))
  · intro u hu d z hd hz y
    have hv : transformed L C.a μ (y+2*Real.pi) d z u = transformed L C.a μ y d z u :=
      C.phase u hu d z (hd.trans_le hrR) (hz.trans_le hrR) y
    have hp (x w : ℝ) : D.W (x+2*Real.pi) w u = D.W x w u := D.periodic u hu w x
    dsimp only [residual,delta]
    rw [hv,show y+2*Real.pi+u+d = y+u+d+2*Real.pi by ring,hp,hp]
  · intro u hu y z hz
    have he := D.equation u hu y z (hz.trans_le hrR)
    simp only [residual,delta,amp,mul_zero,Real.exp_zero,mul_one,add_zero,he,sub_self]
  · intro u hu y z hz
    have hz' := hz.trans_le hrR
    exact consecutive_slope C.stationary hu hz' (fun x ↦ D.regular _ hu x z hz')
      (D.equation _ hu) (fun x ↦ (C.analytic _ hu x 0 z h0 hz').differentiableAt.comp 0
        (f := fun d ↦ (x,d,z,u)) (by fun_prop)) y
  · intro u hu y
    unfold slope
    rw [hz0 u hu y]
    exact (hL u hu y).2.2.2.1
  · intro u hu y
    rw [hz0 u hu y]
    exact (hL u hu y).2.2.2.2

theorem StationaryChange.chart (C : StationaryChange L μ U R)
    (hL : Admissible L U) (D : SolutionOf (transformed L C.a μ) U R)
    (ht : t ∈ U) (hμ : μ ≠ 0) :
    ∃ V ∈ 𝓝 t, ∃ r, Nonempty (Chart L μ V r) := by
  obtain ⟨_,⟨P⟩⟩ := C.prepare hL D
  exact P.to_chart ht hμ

end PrimePeriod

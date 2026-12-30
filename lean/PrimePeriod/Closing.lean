-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Preparation
public import PrimePeriod.ParamDivision
@[expose] public section
noncomputable section
open Filter Topology Set

namespace PrimePeriod
variable {L : Edge} {μ R t : ℝ} {U I : Set ℝ}

theorem StationaryChange.primitive (C : StationaryChange L μ U R)
    (hi : U ⊆ Ioo 0 Real.pi) (hL : Admissible L U) :
    Nonempty (SolutionOf (transformed L C.a μ) U R) := by
  let F : Vertex := fun y z t ↦ transformed L C.a μ y 0 z t
  have h0 : |(0:ℝ)| < R := by simpa using C.pos
  have ha : ∀ u ∈ U, ∀ y z, |z| < R → AnalyticAt ℝ (vertexMap F) (y,z,u) := by
    intro u hu y z hz
    have hm : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦ (x.1,(0:ℝ),x.2)) (y,z,u) :=
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    exact (C.analytic _ hu y 0 z h0 hz).comp_of_eq hm rfl
  have hf : ∀ u ∈ U, ∀ y, F y 0 u = 0 := by
    intro u hu y
    exact (congrFun (C.base hu y) 0).trans (hL u hu y).2.2.1
  obtain ⟨W,hper,han,hzero,_,he⟩ := ParamDivision.paramDivision
    (F := F) C.openSet hi C.pos (fun u hu z hz ↦ C.phase _ hu _ _ h0 hz) ha hf C.sums
  let w : Vertex := fun y z u ↦ if |z| < R then W y z u else 0
  refine ⟨⟨w,?_,?_,?_,?_⟩⟩
  · intro u hu y z hz
    apply (han u hu y z hz).congr
    have hc : Continuous (fun x : ℝ × ℝ × ℝ ↦ |x.2.1|) := by fun_prop
    filter_upwards [(hc.tendsto (y,z,u)) (gt_mem_nhds hz)] with x hx
    have hx' : |x.2.1| < R := hx
    simp [vertexMap,w,hx']
  · intro u hu y
    simp [w,h0,hzero _ hu y]
  · intro u hu z y
    by_cases h : |z| < R
    · simpa only [w, if_pos h] using hper u hu z h y
    · simp [w,h]
  · intro u hu y z hz
    simpa [w,hz,F] using he _ hu y z hz

/-- Target of the stationary formal construction and analytic convergence.
The difference primitive, linear correction and positive quotient are not
included in this predicate. -/
def StationaryNormalisation (L : Edge) (μ : ℝ) (I : Set ℝ) :=
  ∀ t ∈ I, ∃ U ⊆ I, t ∈ U ∧ ∃ R, Nonempty (StationaryChange L μ U R)

theorem stationary_to_normal (hd : Data L μ I) (h : StationaryNormalisation L μ I) :
    NormalForm L μ I := by
  intro t ht
  obtain ⟨U,hU,hu,R,⟨C⟩⟩ := h t ht
  have hL : Admissible L U := fun u hh ↦ hd.base _ (hU hh)
  obtain ⟨D⟩ := C.primitive (hU.trans hd.inside) hL
  exact C.chart hL D hu hd.exponent

theorem prime_from_stationary_construction (hd : Data L μ I) {S : Set ℕ} {N : ℕ → ℕ}
    (h : PrimeTests L μ I S N)
    (build : SequenceTests L μ I → StationaryNormalisation L μ I) :
    NormalForm L μ I ∧ UniformVanishing L μ I := by
  have hn := stationary_to_normal hd (build (h.sequence hd.openSet hd.inside))
  exact ⟨hn,normal_implies_vanishing hn⟩

end PrimePeriod

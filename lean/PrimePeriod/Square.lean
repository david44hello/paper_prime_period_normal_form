-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Cylinder
public import PrimePeriod.Quotient
@[expose] public section
noncomputable section
open Set Filter Topology
namespace PrimePeriod

def kernel (B : Edge) : Edge :=
  fun y d z t ↦ -2 * quotient (quotient (flipEdge B)) (d,y,z,t)

structure Flat (B : Edge) (U : Set ℝ) (R : ℝ) : Prop where
  openSet : IsOpen U
  pos : 0 < R
  analytic : ∀ t ∈ U, ∀ y d z, |d| < R → |z| < R → AnalyticAt ℝ (edgeMap B) (y,d,z,t)
  periodic : ∀ t ∈ U, ∀ d z, |d| < R → |z| < R →
    Function.Periodic (fun y ↦ B y d z t) (2*Real.pi)
  diagonal : ∀ t ∈ U, ∀ y z, |z| < R → B y 0 z t = 0
  slope_zero : ∀ t ∈ U, ∀ y z, |z| < R → slope B y z t = 0
  concave : ∀ t ∈ U, ∀ y, iteratedDeriv 2 (fun d ↦ B y d 0 t) 0 < 0

variable {B : Edge} {U : Set ℝ} {R t z d : ℝ}

theorem Flat.eq_square (h : Flat B U R) (ht : t ∈ U) (hz : |z| < R) (y d : ℝ) :
    B y d z t = -(d^2 / 2) * kernel B y d z t := by
  have h1 : flipEdge B (0,y,z,t) = 0 := h.diagonal t ht y z hz
  have h2 : quotient (flipEdge B) (0,y,z,t) = 0 := by
    simpa [quotient,flipEdge,slope] using h.slope_zero t ht y z hz
  change flipEdge B (d,y,z,t) = _
  rw [← quotient_mul (f := flipEdge B) (d,y,z,t) h1,
    ← quotient_mul (f := quotient (flipEdge B)) (d,y,z,t) h2]
  unfold kernel
  dsimp only
  ring

theorem Flat.zeros (h : Flat B U R) (ht : t ∈ U) (hz : |z| < R) (y : ℝ) :
    ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (y,z,t), flipEdge B (0,v) = 0 ∧
      quotient (flipEdge B) (0,v) = 0 := by
  have hc : Continuous (fun v : ℝ × ℝ × ℝ ↦ v.2.2) := by fun_prop
  have hd : Continuous (fun v : ℝ × ℝ × ℝ ↦ |v.2.1|) := by fun_prop
  filter_upwards [(hc.tendsto (y,z,t)) (h.openSet.mem_nhds ht),
    (hd.tendsto (y,z,t)) (gt_mem_nhds hz)] with v ht' hz'
  refine ⟨h.diagonal _ ht' _ _ hz', ?_⟩
  simpa [quotient,flipEdge,slope] using h.slope_zero _ ht' v.1 _ hz'

private theorem swap_analytic (v : ℝ × ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ ↦ (x.2.1,x.1,x.2.2)) v := by
  have hs : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2) v := analyticAt_snd
  exact (analyticAt_fst.comp hs).prod (analyticAt_fst.prod (analyticAt_snd.comp hs))

theorem Flat.flip (h : Flat B U R) (ht : t ∈ U) (hz : |z| < R) (y : ℝ) :
    AnalyticAt ℝ (flipEdge B) (0,y,z,t) := by
  have ha := h.analytic _ ht y 0 z (by simpa using h.pos) hz
  exact ha.comp_of_eq (swap_analytic (0,y,z,t)) rfl

theorem Flat.analytic_kernel (h : Flat B U R) (ht : t ∈ U) (hz : |z| < R)
    (hd : |d| < R) (y : ℝ) : AnalyticAt ℝ (edgeMap (kernel B)) (y,d,z,t) := by
  by_cases hd0 : d = 0
  · subst d
    have hh := h.zeros ht hz y
    have hq := quotient_analytic (h.flip ht hz y) (hh.mono fun _ hh' ↦ hh'.1)
    have hqq := quotient_analytic hq (hh.mono fun _ hh' ↦ hh'.2)
    exact analyticAt_const.mul (hqq.comp_of_eq (swap_analytic (y,0,z,t)) rfl)
  · have hf : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) (y,d,z,t) :=
      analyticAt_fst.comp analyticAt_snd
    have hh := ((h.analytic _ ht y d z hd hz).div hf hd0).div hf hd0
    have hmul := (analyticAt_const (v := (-2:ℝ))).mul hh
    apply hmul.congr
    filter_upwards [hf.continuousAt.eventually_ne hd0] with v hv
    simp [edgeMap,kernel,quotient,flipEdge,hv]

theorem Flat.kernel_origin (h : Flat B U R) (ht : t ∈ U) (y : ℝ) :
    kernel B y 0 0 t = -iteratedDeriv 2 (fun d ↦ B y d 0 t) 0 := by
  have h0 : |(0 : ℝ)| < R := by simpa using h.pos
  unfold kernel
  rw [quotient_twice_zero (h.flip ht h0 y) ((h.zeros ht h0 y).mono fun _ h' ↦ h'.1)]
  simp only [flipEdge]
  ring


theorem Flat.periodic_kernel (h : Flat B U R) (ht : t ∈ U) (hz : |z| < R)
    (hd : |d| < R) (y : ℝ) : kernel B (y+2*Real.pi) d z t = kernel B y d z t := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, B (y+2*Real.pi) r z t = B y r z t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos] with r hr
    exact h.periodic t ht r z (by simpa [Metric.mem_ball, Real.dist_eq] using hr) hz y
  have hs : slope B (y+2*Real.pi) z t = slope B y z t :=
    (h.slope_zero t ht _ z hz).trans (h.slope_zero t ht _ z hz).symm
  have hq : (fun r ↦ quotient (flipEdge B) (r,y+2*Real.pi,z,t)) =ᶠ[𝓝 0]
      (fun r ↦ quotient (flipEdge B) (r,y,z,t)) := by
    filter_upwards [he] with r hr
    change deriv (fun d ↦ B (y+2*Real.pi) d z t) 0 = deriv (fun d ↦ B y d z t) 0 at hs
    simp only [quotient,flipEdge,hr,hs]
  by_cases h0 : d = 0
  · subst d
    unfold kernel
    simp only [quotient, ite_true]
    exact congrArg (fun x : ℝ ↦ -2*x) hq.deriv_eq
  · have he' : B (y+2*Real.pi) d z t = B y d z t := h.periodic t ht d z hd hz y
    simp [kernel,quotient,flipEdge,h0,he']

theorem Flat.positive_tube (h : Flat B U R) (ht : t ∈ U) :
    ∃ r > 0, ∀ y d z u, |d| < r → |z| < r → |u - t| < r →
      u ∈ U → |d| < R → |z| < R → 0 < kernel B y d z u := by
  apply tube (t₀ := t) (fun y d z u ↦ u ∈ U → |d| < R → |z| < R → 0 < kernel B y d z u)
  · intro u d z y
    apply propext
    constructor <;> intro hh hu hd hz
    · rw [← h.periodic_kernel hu hz hd y]; exact hh hu hd hz
    · rw [h.periodic_kernel hu hz hd y]; exact hh hu hd hz
  · intro y
    have h0 : |(0 : ℝ)| < R := by simpa using h.pos
    have hp : 0 < edgeMap (kernel B) (y,0,0,t) := by
      unfold edgeMap
      rw [h.kernel_origin ht y]
      exact neg_pos.mpr (h.concave _ ht y)
    exact ((h.analytic_kernel ht h0 h0 y).continuousAt.eventually
      (lt_mem_nhds hp)).mono fun _ hk _ _ _ ↦ hk

/-- Once the diagonal and the linear coefficient vanish, the quotient is jointly
analytic even at d = 0 and positive on a smaller product neighborhood. -/
theorem chart_of_flat {L : Edge} {a W : Vertex} {μ : ℝ}
    (h : Flat (residual L a W μ) U R) (ht : t ∈ U)
    (ha : ∀ u ∈ U, ∀ y z : ℝ, |z| < R →
      AnalyticAt ℝ (vertexMap a) (y,z,u) ∧ AnalyticAt ℝ (vertexMap W) (y,z,u))
    (hzero : ∀ u ∈ U, ∀ y, a y 0 u = 0 ∧ W y 0 u = 0)
    (hper : ∀ u ∈ U, ∀ z, Function.Periodic (fun y ↦ a y z u) (2*Real.pi) ∧
      Function.Periodic (fun y ↦ W y z u) (2*Real.pi)) :
    ∃ V ∈ 𝓝 t, ∃ r, Nonempty (Chart L μ V r) := by
  obtain ⟨ε,hε,hpos⟩ := h.positive_tube ht
  refine ⟨U ∩ Metric.ball t ε, inter_mem (h.openSet.mem_nhds ht) (Metric.ball_mem_nhds t hε),
    min ε R, ⟨{
      a := a, W := W, K := kernel (residual L a W μ), pos := lt_min hε h.pos
      regular := fun u hu y z hz ↦ ha u hu.1 y z (lt_min_iff.mp hz).2
      zero := fun u hu ↦ hzero u hu.1
      periodic := fun u hu ↦ hper u hu.1
      weight := ?_
      identity := ?_ }⟩⟩
  · intro u hu y d z hd hz
    obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
    exact ⟨h.analytic_kernel hu.1 hz₂ hd₂ y, hpos y d z u hd₁ hz₁
      (by simpa [Metric.mem_ball,Real.dist_eq] using hu.2) hu.1 hd₂ hz₂,
      h.periodic_kernel hu.1 hz₂ hd₂ y⟩
  · intro u hu y d z _ hz
    have he := h.eq_square hu.1 (lt_min_iff.mp hz).2 y d
    change transformed L a μ y d z u - delta W μ y d z u = _ at he
    unfold delta at he
    linarith

end PrimePeriod

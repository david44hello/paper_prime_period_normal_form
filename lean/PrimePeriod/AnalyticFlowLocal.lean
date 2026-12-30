-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.AnalyticFlowPath
public import PrimePeriod.AnalyticFlowUnique
@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace PrimePeriod.Rigidity.AnalyticFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

/-- A solution with speed a, in ordinary time. -/
lemma unscale {F : C(E, E)} {v : E} {a : ℝ} {w : Curve E}
    (ha : 0 < a) (hw : w = constant v + a • integrate (applyField F w))
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    HasDerivAt (fun s : ℝ => extend w (s / a)) (F (extend w (t / a))) t := by
  have h : t / a ∈ Ioo (-2 : ℝ) 2 :=
    ⟨(lt_div_iff₀ ha).mpr (by linarith [ht.1]), (div_lt_iff₀ ha).mpr (by linarith [ht.2])⟩
  have hd := (path_deriv hw h).scomp t ((hasDerivAt_id' t).div_const a)
  rw [smul_smul, div_mul_cancel₀ _ ha.ne', one_smul] at hd
  exact hd

/-- Compare normalized time 1 at duration t with normalized time t/a at
a fixed positive duration a. Both paths start at v and have velocity t • F
when parametrized on [0, 1]. This also covers zero and negative t. -/
lemma path_end {F : C(E, E)} (hF : ∀ x, AnalyticAt ℝ F x)
    {v : E} {a t : ℝ} {w z : Curve E} (ha : 0 < a)
    (hw : w = constant v + a • integrate (applyField F w))
    (ht : t ∈ Ioo (-a) a)
    (hz : z = constant v + t • integrate (applyField F z)) :
    extend z 1 = extend w (t / a) := by
  let f : ℝ → E := fun s => extend w (s / a)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => f (t * r)) (t • F (f (t * s))) s := by
    intro s hs
    have h : t * s ∈ Ioo (-a) a := by
      apply abs_lt.mp
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg t) hs.2).trans_lt (abs_lt.mpr ht)
    have hd := (unscale ha hw h).scomp s ((hasDerivAt_id' s).const_mul t)
    rw [mul_one] at hd
    exact hd
  have he := uniqueOn (F := fun y => t • F y)
    (fun y => analyticAt_const.fun_smul (hF y)) (f := extend z) (g := fun r => f (t * r))
    (fun s hs => path_deriv hz (by constructor <;> linarith [hs.1, hs.2])) hf
    (by simp [f, path_start hz, path_start hw])
  simpa only [f, mul_one] using he (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)

/-- An analytic family of solutions on an open time interval containing zero. -/
structure Chart (F : E → E) (x : E) where
  V : Set E
  lo : ℝ
  hi : ℝ
  flow : E → ℝ → E
  isOpen : IsOpen V
  mem : x ∈ V
  neg : lo < 0
  pos : 0 < hi
  start : ∀ v ∈ V, flow v 0 = v
  analytic : ∀ v ∈ V, ∀ t ∈ Ioo lo hi, AnalyticAt ℝ (Function.uncurry flow) (v, t)
  deriv : ∀ v ∈ V, ∀ t ∈ Ioo lo hi, HasDerivAt (flow v) (F (flow v t)) t

/-- Evaluation at 1 is continuous linear, hence gives joint analyticity.
The fixed-duration formula from `path_end` gives the time derivative. -/
lemma local_chart (F : E → E) (hF : ∀ x, AnalyticAt ℝ F x) (x : E) :
    Nonempty (Chart F x) := by
  let G : C(E, E) := ⟨F, continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt⟩
  obtain ⟨V, r, g, hV, hx, hr, hg⟩ := implicit_paths G x (hF x)
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have har : a ∈ Ioo (-r) r := ⟨by linarith, half_lt_self hr⟩
  have hs : Ioo (-a) a ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg har.2.le) har.2.le
  let φ : E → ℝ → E := fun v t => extend (g (v, t)) 1
  have heq (v) (hv : v ∈ V) (t) (ht : t ∈ Ioo (-a) a) :
      φ v t = extend (g (v, a)) (t / a) :=
    path_end (F := G) hF ha (hg v hv a har).2 ht (hg v hv t (hs ht)).2
  refine ⟨⟨V, -a, a, φ, hV, hx, neg_lt_zero.mpr ha, ha, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [heq v hv 0 ⟨neg_lt_zero.mpr ha, ha⟩, zero_div]
    exact path_start (hg v hv a har).2
  · intro v hv t ht
    exact ((ContinuousMap.evalCLM ℝ (M := E) (clamp 1)).analyticAt _).comp
      (hg v hv t (hs ht)).1
  · intro v hv t ht
    rw [heq v hv t ht]
    apply (unscale ha (hg v hv a har).2 ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
    exact heq v hv s hs'

end PrimePeriod.Rigidity.AnalyticFlow

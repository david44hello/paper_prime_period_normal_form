-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityProfile

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology

variable {μ T c : ℝ} {V H W J : ℝ → ℝ} {s : Set ℝ} {v : ℝ → ℝ}

/-- Coefficients after straightening. -/
structure Regular (μ T : ℝ) (V H W : ℝ → ℝ) : Prop where
  pos : 0 < μ
  period : 0 < T
  hV : ∀ x, AnalyticAt ℝ V x
  hH : ∀ x, AnalyticAt ℝ H x
  hW : ∀ x, AnalyticAt ℝ W x
  pV : Function.Periodic V T
  pH : Function.Periodic H T
  pW : Function.Periodic W T

/-- The original value of the straightened integrand at velocity p. -/
def straight (μ : ℝ) (V H W : ℝ → ℝ) (x y p : ℝ) :=
  p^2/2 + U μ V H W x y

structure Extremal (μ T c : ℝ) (V H W v : ℝ → ℝ) : Prop where
  loop : Loop T v
  smooth : ContDiff ℝ 2 v
  equation : ∀ x, HasDerivAt (deriv (Y v)) (deriv (U μ V H W x) (Y v x)) x
  value : (∫ x in (0:ℝ)..T, straight μ V H W x (Y v x) (deriv (Y v) x)) = c

/-- Ordered shooting branch, parameterized by the initial value of Y. -/
structure Branch (μ T c : ℝ) (V H W : ℝ → ℝ) (s : Set ℝ) (b : ℝ → ℝ → ℝ) : Prop where
  lower : IsLowerSet s
  opened : IsOpen s
  reg : ∀ a ∈ s, ∀ x, AnalyticAt ℝ (fun z : ℝ × ℝ => b z.1 z.2) (a,x)
  start : ∀ a ∈ s, b a 0 = a
  positive : ∀ a ∈ s, ∀ x, 0 < deriv (fun t => b t x) a
  negativeEnd : ∀ L : ℝ, ∀ᶠ a in atBot, a ∈ s ∧ ∀ x, b a x ≤ L
  solves : ∀ a ∈ s, Extremal μ T c V H W (b a)

def Tall (μ : ℝ) (s : Set ℝ) (b : ℝ → ℝ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ a ∈ s, ∃ x, R ≤ M μ (b a) x

/-- Extend an ordered analytic branch to arbitrary maximum height. -/
def ContinuationGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ) (L : ℝ) (b : ℝ → ℝ → ℝ),
    Regular μ T V H W → Branch μ T c V H W (Iio L) b →
    ∃ s b', Branch μ T c V H W s b' ∧ Tall μ s b' ∧ ∀ a < L, b' a = b a

/-- Uniform estimate from the upper energy equation of §2.3. -/
def UpperGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ), Regular μ T V H W →
    ∃ K : ℝ, 0 < K ∧ ∀ v, Extremal μ T c V H W v → ∀ R : ℝ, 1 ≤ R →
      (∀ x, M μ v x ≤ R) → ∀ x, |deriv (Y v) x ^ 2 - M μ v x ^ 2 * H (Y v x)| ≤ K * R

/-- Lower energy estimate at the minimum, for a nontrivial profile. -/
def MinimumGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ), Regular μ T V H W → Shape μ T H →
    ∃ η L : ℝ, 0 < η ∧ ∀ v, Extremal μ T c V H W v →
      ∀ x, L ≤ M μ v x → ∀ y, η * M μ v x ≤ M μ v y

/-- Existence of the slope field and of the primitive of its closed
one-form on the plane, for a branch filling the cylinder. -/
def FieldGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ) (b : ℝ → ℝ → ℝ), Regular μ T V H W →
    Branch μ T c V H W univ b → (∀ x, Function.Surjective (fun a => b a x)) →
    ∃ P G, Calibration μ T V H W P G ∧ ∀ a x, deriv (Y (b a)) x = P x (Y (b a) x)

/-- The one-sided analytic regularity of the periodic primitive of √H. -/
def CornerGap : Prop :=
  ∀ (μ T : ℝ) (H J : ℝ → ℝ), Shape μ T H → Smoothing μ T H J → Corners T H J

theorem periodic_range {f : ℝ → ℝ} (hT : 0 < T) (hp : Function.Periodic f T) (x : ℝ) :
    ∃ y ∈ Icc (0:ℝ) T, f y = f x := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico hT x 0
  rw [zero_add] at hn
  exact ⟨_,Ico_subset_Icc_self hn,hp.zsmul n x⟩

theorem periodic_max {f : ℝ → ℝ} (hT : 0 < T) (hp : Function.Periodic f T)
    (hc : Continuous f) : ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  refine ⟨x,fun y => ?_⟩
  obtain ⟨z,hz,he⟩ := periodic_range hT hp y
  exact he ▸ hx hz

/-- Every target residue is hit high on the loop. Use the forward interval
from Y(x) to Y(x)+T. At any hit in [x,x+T], v has lost at most T. -/
theorem covers_high (hT : 0 < T) (hm : 0 < μ) (hp : Function.Periodic H T)
    (hv : Loop T v) (x a : ℝ) :
    ∃ y, H (Y v y) = H a ∧ exp (-(μ*T)) * M μ v x ≤ M μ v y := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico hT a (Y v x)
  have he : Y v (x+T) = Y v x + T := by rw [Y,Y,hv.1 x]; ring
  have hmem : a + n • T ∈ Icc (Y v x) (Y v (x+T)) := by rw [he]; exact Ico_subset_Icc_self hn
  obtain ⟨_,hl⟩ := lipY hv
  obtain ⟨y,hy,heq⟩ := intermediate_value_Icc (le_add_of_nonneg_right hT.le)
    hl.continuous.continuousOn hmem
  refine ⟨y, by rw [heq, hp.zsmul n a], ?_⟩
  have hxy : Y v x ≤ Y v y := heq.symm ▸ hn.1
  unfold Y at hxy
  rw [M, M, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (show v x - T ≤ v y by linarith [hy.2]) hm.le]

theorem Extremal.slope_at_max (h : Extremal μ T c V H W v) {x : ℝ}
    (hx : ∀ y, v y ≤ v x) : deriv (Y v) x = 1 := by
  have he : IsLocalMax v x := Filter.Eventually.of_forall hx
  have hd := (h.smooth.differentiable (by norm_num) x).hasDerivAt
  unfold Y
  simpa only [he.deriv_eq_zero, add_zero] using ((hasDerivAt_id' x).fun_add hd).deriv

variable {b : ℝ → ℝ → ℝ}

theorem Branch.high_max (h : Branch μ T c V H W s b) (hr : Regular μ T V H W)
    (ht : Tall μ s b) (L : ℝ) :
    ∃ a ∈ s, ∃ x, L ≤ M μ (b a) x ∧ (∀ y, b a y ≤ b a x) ∧
      (∀ y, M μ (b a) y ≤ M μ (b a) x) := by
  obtain ⟨a,ha,y,hy⟩ := ht L
  have ho := h.solves a ha
  obtain ⟨x,hx⟩ := periodic_max hr.period ho.loop.1 ho.smooth.continuous
  have he (t : ℝ) : M μ (b a) t ≤ M μ (b a) x :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx t) hr.pos.le)
  exact ⟨a,ha,x,hy.trans (he y),hx,he⟩

theorem Branch.shape (h : Branch μ T c V H W s b) (hr : Regular μ T V H W)
    (ht : Tall μ s b) (hu : UpperGap) (hne : H ≠ 0) : Shape μ T H := by
  obtain ⟨K,hK,he⟩ := hu μ T c V H W hr
  have hn (z : ℝ) : 0 ≤ H z := by
    by_contra! hz
    let e := exp (-(μ*T))
    have ep : 0 < e := exp_pos _
    obtain ⟨a,ha,x,hx,_,hm⟩ := h.high_max hr ht (max 1 (K/(e^2*(-H z))+1))
    let R := M μ (b a) x
    obtain ⟨h1,h2⟩ := max_le_iff.mp hx
    have hp : 0 < R := exp_pos _
    have hl : K < R * (e^2*(-H z)) :=
      (div_lt_iff₀ (mul_pos (pow_pos ep 2) (neg_pos.mpr hz))).mp (by linarith)
    obtain ⟨y,hy,hy'⟩ := covers_high hr.period hr.pos hr.pH (h.solves a ha).loop x z
    have hb := (abs_le.mp (he _ (h.solves a ha) R h1 hm y)).2
    rw [hy] at hb
    have hs := pow_le_pow_left₀ (mul_pos ep hp).le hy' 2
    linarith [mul_lt_mul_of_pos_right hl hp, mul_le_mul_of_nonneg_right hs (neg_pos.mpr hz).le,
      sq_nonneg (deriv (Y (b a)) y)]
  refine ⟨hr.pos,hr.period,hr.hH,hr.pH,hn,hne,?_⟩
  by_contra! hno
  obtain ⟨z,hz⟩ := periodic_max hr.period (f := fun t => -H t)
    (fun x => by simp only [hr.pH x])
    (continuous_iff_continuousAt.mpr fun t => (hr.hH t).continuousAt.neg)
  have hp : 0 < H z := (hn z).lt_of_ne (hno z).symm
  obtain ⟨a,ha,x,hx,hv,hm⟩ := h.high_max hr ht (max 1 ((K+2)/H z))
  let R := M μ (b a) x
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  have hmul := (div_le_iff₀ hp).mp h2
  have hb := (abs_le.mp (he _ (h.solves a ha) R h1 hm x)).1
  rw [(h.solves a ha).slope_at_max hv] at hb
  have hzz : H z ≤ H (Y (b a) x) := neg_le_neg_iff.mp (hz _)
  linarith [mul_le_mul_of_nonneg_right hmul (show 0 ≤ R from (exp_pos _).le),
    mul_le_mul_of_nonneg_left hzz (sq_nonneg R)]


/-- Unbounded comparable heights force the shooting domain to be the line.
Intermediate values in the parameter then give a leaf at every point. -/
theorem Branch.fills (h : Branch μ T c V H W s b) (hr : Regular μ T V H W)
    (ht : Tall μ s b) (hs : Shape μ T H) (hm : MinimumGap) :
    s = univ ∧ (∀ x, Function.Surjective (fun a => b a x)) := by
  obtain ⟨η,L,hη,hbound⟩ := hm μ T c V H W hr hs
  have high (z : ℝ) : ∃ a ∈ s, ∀ x, z ≤ b a x := by
    obtain ⟨a,ha,y,hy⟩ := ht (max L (exp (μ*z) / η))
    obtain ⟨hl,he⟩ := max_le_iff.mp hy
    refine ⟨a,ha,fun x => ?_⟩
    have hle := (div_le_iff₀ hη).mp he
    rw [mul_comm (M μ (b a) y)] at hle
    have hx := hle.trans (hbound _ (h.solves a ha) y hl x)
    exact le_of_mul_le_mul_left (exp_le_exp.mp hx) hr.pos
  have su : s = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨a,ha,hb⟩ := high z
    exact h.lower ((hb 0).trans_eq (h.start a ha)) ha
  refine ⟨su,fun x y => ?_⟩
  obtain ⟨a,_,ha⟩ := high y
  obtain ⟨d,⟨_,hd⟩,hd'⟩ := ((h.negativeEnd y).and (eventually_le_atBot a)).exists
  have hc : Continuous (fun t => b t x) := by
    have hh : Continuous (fun z : ℝ × ℝ => b z.1 z.2) :=
      continuous_iff_continuousAt.mpr fun z => (h.reg z.1 (by rw [su]; trivial) z.2).continuousAt
    exact hh.comp (continuous_id'.prodMk continuous_const)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hd' hc.continuousOn (show y ∈ Icc (b d x) (b a x)
    from ⟨hd x,ha x⟩)
  exact ⟨t,ht⟩

theorem Branch.orbits (h : Branch μ T c V H W s b) (hr : Regular μ T V H W)
    (ht : Tall μ s b) (hs : Shape μ T H) (hm : MinimumGap) (hf : FieldGap) :
    ∃ P G, Calibration μ T V H W P G ∧ HighOrbits μ T P := by
  obtain ⟨su,hsurj⟩ := h.fills hr ht hs hm
  subst s
  obtain ⟨P,G,hcal,hp⟩ := hf μ T c V H W b hr h hsurj
  obtain ⟨η,L,hη,hbound⟩ := hm μ T c V H W hr hs
  choose a ha x hx hv hmax using fun k : ℕ => h.high_max hr ht (max L (exp k))
  let r := fun k => μ * b (a k) (x k)
  have hr' : Tendsto r atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    exact fun k => exp_le_exp.mp (max_le_iff.mp (hx k)).2
  exact ⟨P,G,hcal,η,(fun k => b (a k)),r,hη,hr',fun k => (h.solves _ (ha k)).loop,
    fun k y _ => ⟨hbound _ (h.solves _ (ha k)) _ (max_le_iff.mp (hx k)).1 y,hmax k y⟩,
    fun k => hp (a k)⟩

theorem Corners.offset (hj : Corners T H J) (hr : Regular μ T V H W) :
    Corners T H (offset μ W J) := by
  refine ⟨(continuous_iff_continuousAt.mpr (fun x => (hr.hW x).continuousAt)).add
    (continuous_const.mul hj.continuous), ?_,?_,?_,?_⟩
  · intro x
    simp only [Rigidity.offset, hr.pW x, hj.periodic x]
  · intro x hx
    exact (hr.hW x).add (analyticAt_const.mul (hj.away x hx))
  · intro x hx
    obtain ⟨f,hf,he⟩ := hj.left x hx
    refine ⟨_,(hr.hW x).add (analyticAt_const (v := μ) |>.mul hf),?_⟩
    filter_upwards [he] with y hy
    simp [Rigidity.offset, hy]
  · intro x hx
    obtain ⟨f,hf,he⟩ := hj.right x hx
    refine ⟨_,(hr.hW x).add (analyticAt_const (v := μ) |>.mul hf),?_⟩
    filter_upwards [he] with y hy
    simp [Rigidity.offset, hy]

/-- One sign, after ordered continuation. -/
theorem Branch.bounds (h : Branch μ T c V H W s b) (hr : Regular μ T V H W)
    (ht : Tall μ s b) (hs : Shape μ T H) (hm : MinimumGap) (hf : FieldGap)
    (hj : Smoothing μ T H J) :
    LowerBound μ T H (offset μ W J) ∧ ComparableSequence μ T H (offset μ W J) := by
  obtain ⟨P,G,hcal,ho⟩ := h.orbits hr ht hs hm hf
  have hc : Continuous V := continuous_iff_continuousAt.mpr fun x => (hr.hV x).continuousAt
  obtain ⟨_,hK⟩ := periodic_max hr.period (f := fun x => |V x|)
    (fun x => by simp only [hr.pV x]) hc.abs
  exact comparison hr.period hcal hj hs.nonneg hs.cont
    (continuous_iff_continuousAt.mpr fun x => (hr.hW x).continuousAt) hK ho

def Small (μ T c : ℝ) (V H W : ℝ → ℝ) : Prop :=
  ∃ L b, Branch μ T c V H W (Iio L) b

/-- A pair of small ordered branches with opposite linear terms forces H = 0. -/
theorem straight_rigidity (cross : Lemma31) (hc : ContinuationGap) (hu : UpperGap)
    (hm : MinimumGap) (hf : FieldGap) (hj : CornerGap) (hrise : RiseGap)
    (hside : SideGap) (hq : StrictGap) (hr : Regular μ T V H W)
    (h₁ : Small μ T c V H W) (h₂ : Small μ T c V H (-W)) : H = 0 := by
  by_contra hne
  have hr' : Regular μ T V H (-W) :=
    ⟨hr.pos,hr.period,hr.hV,hr.hH,fun x => (hr.hW x).neg,hr.pV,hr.pH,
      fun x => by simp only [Pi.neg_apply,hr.pW x]⟩
  obtain ⟨L,b,hb⟩ := h₁
  obtain ⟨L',b',hb'⟩ := h₂
  obtain ⟨_,_,ha,hta,_⟩ := hc μ T c V H W L b hr hb
  obtain ⟨_,_,ha',hta',_⟩ := hc μ T c V H (-W) L' b' hr' hb'
  have hs := ha.shape hr hta hu hne
  obtain ⟨J,hJ⟩ := smoothing_exists hr.period hr.pos hs.cont hr.pH
  have hcor := hj μ T H J hs hJ
  exact incompatible_costs cross hrise hside hq hs (hcor.offset hr) (hcor.offset hr')
    (offset_sum_pos hJ hr.period hr.pos hs.cont hr.pH hs.nonneg hne W)
    (ha.bounds hr hta hs hm hf hJ) (ha'.bounds hr' hta' hs hm hf hJ)

end PrimePeriod.Rigidity

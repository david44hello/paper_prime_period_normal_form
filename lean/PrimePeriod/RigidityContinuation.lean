-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityJacobi

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology

variable {μ T c L R : ℝ} {V H W v : ℝ → ℝ} {b : ℝ → ℝ → ℝ}

/-- The coefficient U_YY along the limiting trajectory. -/
def jacCoeff (μ : ℝ) (V H W v : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv (U μ V H W x)) (Y v x)

def variation (b : ℝ → ℝ → ℝ) (a x : ℝ) := deriv (fun t => b t x) a

def LeftLimit (b : ℝ → ℝ → ℝ) (L T : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[<] L, ∀ x ∈ Icc 0 T,
    |b a x - v x| + |deriv (b a) x - deriv v x| < ε

/-- C1 compactness at a finite, bounded endpoint. The Jacobi field here is
only nonnegative. No invertibility of the shooting map is included. -/
def CompactnessGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ) (L : ℝ) (b : ℝ → ℝ → ℝ),
    Regular μ T V H W → Branch μ T c V H W (Iio L) b →
    (∃ B : ℝ, ∀ a < L, ∀ x, b a x ≤ B) →
    ∃ v j, Extremal μ T c V H W v ∧ v 0 = L ∧ LeftLimit b L T v ∧
      Continuous (jacCoeff μ V H W v) ∧ Function.Periodic (jacCoeff μ V H W v) T ∧
      Jacobi (jacCoeff μ V H W v) j ∧ Function.Periodic j T ∧
      (∀ x, 0 ≤ j x) ∧ ∃ x, j x = 1

/-- Local analytic shooting at a nondegenerate limiting orbit and analytic
persistence of periodicity and action. No order is imposed on the extension. -/
def LocalShootingGap : Prop :=
  ∀ (μ T c : ℝ) (V H W : ℝ → ℝ) (L : ℝ) (b : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
    Regular μ T V H W → Branch μ T c V H W (Iio L) b →
    Extremal μ T c V H W v → v 0 = L → LeftLimit b L T v →
    (∀ k, Jacobi (jacCoeff μ V H W v) k → k 0 = 0 → deriv k 0 = 1 → 0 < k T) →
    ∃ R > L, ∃ w : ℝ → ℝ → ℝ, (∀ a < L, w a = b a) ∧ w L = v ∧
      (∀ a < R, ∀ x, AnalyticAt ℝ (fun z : ℝ × ℝ => w z.1 z.2) (a,x)) ∧
      (∀ a < R, w a 0 = a) ∧ (∀ a < R, Extremal μ T c V H W (w a)) ∧
      Jacobi (jacCoeff μ V H W v) (variation w L) ∧
      ∀ x, ContinuousAt (fun z : ℝ × ℝ => variation w z.1 z.2) (L,x)

theorem variation_periodic (hw : ∀ a < R, Extremal μ T c V H W (b a)) {a : ℝ} (ha : a < R) :
    Function.Periodic (variation b a) T := by
  intro x
  exact EventuallyEq.deriv_eq (show (fun t => b t (x+T)) =ᶠ[𝓝 a] (fun t => b t x) by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact (hw t ht).loop.1 x)

/-- Extension through a finite bounded endpoint, preserving strict order. -/
theorem extend_bounded (hc : CompactnessGap) (hi : LocalShootingGap)
    (hr : Regular μ T V H W) (h : Branch μ T c V H W (Iio L) b)
    (hb : ∃ B : ℝ, ∀ a < L, ∀ x, b a x ≤ B) :
    ∃ L' > L, ∃ w, Branch μ T c V H W (Iio L') w ∧ ∀ a < L, w a = b a := by
  obtain ⟨v,j,hv,hv0,hl,hq,hqp,hj,hjp,hn,hmax⟩ := hc μ T c V H W L b hr h hb
  have hpos := hj.positive hr.period hjp hq hqp hn hmax
  obtain ⟨R,hR,w,hw,_,hreg,hstart,hsol,hd,hcont⟩ := hi μ T c V H W L b v hr h hv hv0 hl
    (fun _ hk hk0 hk1 => hj.shooting_pos hk hpos hk0 hk1 hr.period)
  have hp := variation_periodic hsol hR
  have he : (fun t => w t 0) =ᶠ[𝓝 L] (fun t => t) := by
    filter_upwards [gt_mem_nhds hR] with t ht
    exact hstart t ht
  have hd0 : variation w L 0 = 1 := he.deriv_eq.trans (hasDerivAt_id' L).deriv
  have hdT : variation w L T = 1 := by simpa [hd0] using (hp 0).trans hd0
  have hpL (x : ℝ) : 0 < variation w L x := by
    rw [hj.dirichlet hd hpos hjp hd0 hdT hr.period]
    exact div_pos (hpos x) (hpos 0)
  have hunif : ∀ᶠ a in 𝓝 L, ∀ x ∈ Icc 0 T, 0 < variation w a x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (hcont x).eventually (lt_mem_nhds (hpL x))
  obtain ⟨l,u,hlu,hsub⟩ := hunif.exists_Ioo_subset
  have hu := lt_min hlu.2 hR
  refine ⟨min u R,hu,w,⟨IsLowerSet.Iio _, isOpen_Iio,?_,?_,?_,?_,?_⟩,hw⟩
  · exact fun a ha => hreg a (lt_of_lt_of_le ha (min_le_right _ _))
  · exact fun a ha => hstart a (lt_of_lt_of_le ha (min_le_right _ _))
  · intro a ha x
    rcases lt_or_ge a L with ha'|ha'
    · have he' : (fun t => w t x) =ᶠ[𝓝 a] (fun t => b t x) := by
        filter_upwards [gt_mem_nhds ha'] with t ht
        exact congrFun (hw t ht) x
      rw [he'.deriv_eq]
      exact h.positive a ha' x
    · obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha
      obtain ⟨y,hy,hyx⟩ := periodic_range hr.period (variation_periodic hsol ha₂) x
      change 0 < variation w a x
      rw [← hyx]
      exact hsub (show a ∈ Ioo l u from ⟨hlu.1.trans_le ha',ha₁⟩) y hy
  · intro M
    filter_upwards [h.negativeEnd M] with a ha
    exact ⟨lt_trans ha.1 hu,fun x => by rw [hw a ha.1]; exact ha.2 x⟩
  · exact fun a ha => hsol a (lt_of_lt_of_le ha (min_le_right _ _))

/-- Every extension of a fixed initial germ has the same value on overlaps. -/
structure Extension (μ T c : ℝ) (V H W : ℝ → ℝ) (L : ℝ) (b : ℝ → ℝ → ℝ) where
  endpt : ℝ
  above : L ≤ endpt
  w : ℝ → ℝ → ℝ
  branch : Branch μ T c V H W (Iio endpt) w
  agrees : ∀ a < L, w a = b a

theorem Extension.agree (p q : Extension μ T c V H W L b)
    {a : ℝ} (hp : a < p.endpt) (hq : a < q.endpt) : p.w a = q.w a := by
  funext x
  have reg (w : Extension μ T c V H W L b) (hw : min p.endpt q.endpt ≤ w.endpt) :
      AnalyticOnNhd ℝ (fun t => w.w t x) (Iio (min p.endpt q.endpt)) := by
    intro t ht
    have h₁ := w.branch.reg t (lt_of_lt_of_le ht hw) x
    exact h₁.comp (f := fun r => (r,x)) (by fun_prop)
  have he : (fun t => p.w t x) =ᶠ[𝓝 (L-1)] (fun t => q.w t x) := by
    filter_upwards [gt_mem_nhds (show L-1 < L by linarith)] with t ht
    rw [p.agrees t ht,q.agrees t ht]
  exact (reg p (min_le_left _ _)).eqOn_of_preconnected_of_eventuallyEq
    (reg q (min_le_right _ _)) isPreconnected_Iio
    (show L-1 ∈ Iio (min p.endpt q.endpt) from
      lt_of_lt_of_le (by linarith : L-1 < L) (le_min p.above q.above)) he (lt_min hp hq)

/-- Union of all ordered extensions. Uniqueness on overlaps avoids a separate
choice of maximal chain. -/
theorem continuation (hc : CompactnessGap) (hi : LocalShootingGap) : ContinuationGap := by
  classical
  intro μ T c V H W L b hr h
  let E := Extension μ T c V H W L b
  let p₀ : E := ⟨L,le_rfl,b,h,fun _ _ => rfl⟩
  let s := {a : ℝ | ∃ p : E, a < p.endpt}
  let w := fun (a : ℝ) => if ha : a ∈ s then (Classical.choose ha).w a else (0 : ℝ → ℝ)
  have eq (p : E) (a : ℝ) (ha : a < p.endpt) : w a = p.w a := by
    have hm : a ∈ s := ⟨p,ha⟩
    rw [show w a = _ from dite_eq_left hm]
    exact Extension.agree _ _ (Classical.choose_spec hm) ha
  have eq₀ (a : ℝ) (ha : a < L) : w a = b a := eq p₀ a ha
  have low : IsLowerSet s := by
    rintro x y hxy ⟨p,hp⟩
    exact ⟨p,hxy.trans_lt hp⟩
  have op : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨p,hp⟩
    exact Filter.mem_of_superset (gt_mem_nhds hp) (fun _ ht => ⟨p,ht⟩)
  have hab : Branch μ T c V H W s w := by
    refine ⟨low,op,?_,?_,?_,?_,?_⟩
    · rintro a ⟨p,hp⟩ x
      apply (p.branch.reg a hp x).congr
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with z hz
      exact congrFun (eq p z.1 hz).symm z.2
    · rintro a ⟨p,hp⟩
      rw [eq p a hp]
      exact p.branch.start a hp
    · rintro a ⟨p,hp⟩ x
      have he : (fun t => w t x) =ᶠ[𝓝 a] (fun t => p.w t x) := by
        filter_upwards [gt_mem_nhds hp] with t ht
        exact congrFun (eq p t ht) x
      rw [he.deriv_eq]
      exact p.branch.positive a hp x
    · intro M
      filter_upwards [h.negativeEnd M] with a ha
      exact ⟨⟨p₀,ha.1⟩,fun t => by rw [eq₀ a ha.1]; exact ha.2 t⟩
    · rintro a ⟨p,hp⟩
      rw [eq p a hp]
      exact p.branch.solves a hp
  refine ⟨s,w,hab,?_,eq₀⟩
  unfold Tall
  by_contra! ht
  obtain ⟨R,hR⟩ := ht
  let B := R/μ
  have hb (a : ℝ) (ha : a ∈ s) (x : ℝ) : w a x ≤ B := by
    apply (le_div_iff₀ hr.pos).mpr
    have hh := hR a ha x
    unfold M at hh
    linarith [add_one_le_exp (μ*w a x)]
  have hB : BddAbove s := ⟨B,fun a ha => (hab.start a ha).symm.trans_le (hb a ha 0)⟩
  have hs : s = Iio (sSup s) := by
    ext a
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨y,hy,hy'⟩ := exists_between hp
      exact lt_of_lt_of_le hy (le_csSup hB (show y ∈ s from ⟨p,hy'⟩))
    · intro ha
      have hne : s.Nonempty := ⟨L-1,p₀,by change L-1 < L; linarith⟩
      obtain ⟨y,hy,hay⟩ := exists_lt_of_lt_csSup hne ha
      exact low hay.le hy
  have hl : L ≤ sSup s := by
    by_contra! hlt
    have hm : sSup s ∈ s := ⟨p₀,hlt⟩
    exact lt_irrefl _ (show sSup s ∈ Iio (sSup s) from hs ▸ hm)
  have hc' : Branch μ T c V H W (Iio (sSup s)) w := hs ▸ hab
  obtain ⟨R',hR',w',hw',heq⟩ := extend_bounded hc hi hr hc'
    ⟨B, fun a ha => hb a (by rw [hs]; exact ha)⟩
  let p : E := ⟨R',hl.trans hR'.le,w',hw',fun a ha =>
    (heq a (ha.trans_le hl)).trans (eq₀ a ha)⟩
  obtain ⟨y,hy,hy'⟩ := exists_between hR'
  exact not_le.mpr hy (le_csSup hB (show y ∈ s from ⟨p,hy'⟩))

end PrimePeriod.Rigidity

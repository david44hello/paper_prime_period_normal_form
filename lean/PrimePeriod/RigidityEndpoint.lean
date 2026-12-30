-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityLinearization

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing PrimePeriod.Rigidity.Compact
open scoped Topology

variable {μ T c L : ℝ} {V H W v : ℝ → ℝ} {b : ℝ → ℝ → ℝ}

def accelAt (μ : ℝ) (V H W : ℝ → ℝ) (z : ℝ × ℝ) :=
  deriv (U μ V H W z.1) (z.1+z.2)
def coeffAt (μ : ℝ) (V H W : ℝ → ℝ) (z : ℝ × ℝ) :=
  deriv (deriv (U μ V H W z.1)) (z.1+z.2)

theorem Regular.accel_cont (h : Regular μ T V H W) : Continuous (accelAt μ V H W) := by
  have hc : Continuous (Function.uncurry (fun t => deriv (U μ V H W t))) :=
    continuous_iff_continuousAt.mpr fun p => (analytic_dy (h.u_analytic p.1 p.2)).continuousAt
  exact hc.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))

theorem Regular.coeff_cont (h : Regular μ T V H W) : Continuous (coeffAt μ V H W) := by
  have hc : Continuous (Function.uncurry (fun t => deriv (deriv (U μ V H W t)))) :=
    continuous_iff_continuousAt.mpr fun p =>
      (analytic_dy (analytic_dy (h.u_analytic p.1 p.2))).continuousAt
  exact hc.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))

theorem Regular.shift (h : Regular μ T V H W) (x y : ℝ) :
    accelAt μ V H W (x+T,y) = accelAt μ V H W (x,y) ∧
    coeffAt μ V H W (x+T,y) = coeffAt μ V H W (x,y) := by
  have hu : (fun t => U μ V H W (x+T) (t+T)) = U μ V H W x := by
    funext t
    simp only [U,h.pV _,h.pH _,h.pW _,add_sub_add_right_eq_sub]
  have ha (t : ℝ) : deriv (U μ V H W (x+T)) (t+T) = deriv (U μ V H W x) t := by
    rw [← deriv_comp_add_const,hu]
  simp only [accelAt,coeffAt,add_right_comm x T y]
  exact ⟨ha _, by rw [← deriv_comp_add_const,funext ha]⟩

theorem Regular.jac_per (h : Regular μ T V H W) (hp : Function.Periodic v T) :
    Function.Periodic (jacCoeff μ V H W v) T := by
  intro x
  change coeffAt μ V H W (x+T,v (x+T)) = _
  rw [hp x]
  exact (h.shift x _).2

theorem Branch.increasing (h : Branch μ T c V H W (Iio L) b) (x : ℝ) :
    MonotoneOn (fun a => b a x) (Iio L) := by
  apply (strictMonoOn_of_deriv_pos (convex_Iio L) ?_ ?_).monotoneOn
  · exact fun a ha => (differentiableAt_of_deriv_ne_zero (h.positive a ha x).ne').continuousAt.continuousWithinAt
  · intro a ha
    exact h.positive a (interior_subset ha) x

theorem Branch.bound (h : Branch μ T c V H W (Iio L) b) (hT : 0 < T)
    (hb : ∃ B : ℝ, ∀ a < L, ∀ x, b a x ≤ B) : Bounded (𝓝[<] L) b := by
  obtain ⟨B,hB⟩ := hb
  have ha : L-1 ∈ Iio L := sub_lt_self L one_pos
  have he := h.solves (L-1) ha
  obtain ⟨y,hy⟩ := periodic_max hT (f := fun t => -b (L-1) t)
    (fun x => by simp only [he.loop.1 x]) he.smooth.continuous.neg
  refine ⟨|B|+|b (L-1) y|+1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show L-1 < L from ha)] with a hax x
  have hl : b (L-1) x ≤ b a x := h.increasing x ha hax.2 hax.1.le
  rw [abs_le]
  constructor <;> linarith [hy x,hB a hax.2 x,le_abs_self B,neg_le_abs (b (L-1) y),
    abs_nonneg B,abs_nonneg (b (L-1) y)]

theorem strip_bound {A : ℝ × ℝ → ℝ} (hc : Continuous A) (ht : 0 < T)
    (hp : ∀ t x, A (t+T,x) = A (t,x)) (h : Branch μ T c V H W (Iio L) b)
    (hb : Bounded (𝓝[<] L) b) :
    Bounded (𝓝[<] L) (fun a t => A (t,b a t)) := by
  obtain ⟨K,_,hk⟩ := hb
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (K := (Icc (0:ℝ) T ×ˢ Icc (-K) K)) hc.abs.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [hk,self_mem_nhdsWithin] with a ha ha' x
  have hf : Function.Periodic (fun t => A (t,b a t)) T := by
    intro t
    simp only [(h.solves _ ha').loop.1 t,hp]
  obtain ⟨y,hy,he⟩ := periodic_range ht hf x
  have hl : |A (y,b a y)| ≤ B := hB ⟨(y,b a y),⟨hy,abs_le.mp (ha y)⟩,rfl⟩
  exact (congrArg abs he.symm).trans_le (hl.trans ((le_abs_self B).trans (by linarith)))

theorem velocity_bound {j : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hp : ∀ᶠ a in 𝓝[<] L, Function.Periodic (j a) T ∧ Differentiable ℝ (j a))
    {G : ℝ → ℝ → ℝ} (hg : Bounded (𝓝[<] L) G)
    (hd : ∀ᶠ a in 𝓝[<] L, ∀ t, HasDerivAt (deriv (j a)) (G a t) t) :
    Bounded (𝓝[<] L) (fun a => deriv (j a)) := by
  obtain ⟨K,hK,hb⟩ := hg
  refine ⟨K*T,mul_pos hK hT,?_⟩
  filter_upwards [hp,hb,hd] with a ha hba hda x
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right x hT)
    ha.2.continuous.continuousOn (ha.1 x).symm (fun y _ => (ha.2 y).hasDerivAt)
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := deriv (j a)) (C := K) (fun y _ => (hda y).differentiableAt)
    (fun y _ => by rw [(hda y).deriv,Real.norm_eq_abs]; exact hba y)
    (mem_univ t) (mem_univ x)
  rw [hh,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht.1)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK.le)

theorem variation_bounds (h : Branch μ T c V H W (Iio L) b) (hr : Regular μ T V H W)
    (hb : Bounded (𝓝[<] L) b) : Bounded (𝓝[<] L) (variation b) ∧
      Bounded (𝓝[<] L) (fun a => deriv (variation b a)) ∧
      Bounded (𝓝[<] L) (fun a t => jacCoeff μ V H W (b a) t * variation b a t) := by
  obtain ⟨K,hK,hq⟩ := strip_bound hr.coeff_cont hr.period (fun t x => (hr.shift t x).2) h hb
  let C := exp ((1+K)*T) + 1
  have hc : 0 < C := by unfold C; positivity
  have hh : ∀ᶠ a in 𝓝[<] L, ∀ t, |variation b a t| ≤ C ∧ |deriv (variation b a) t| ≤ C := by
    filter_upwards [hq,self_mem_nhdsWithin] with a ha ha' t
    have hj := h.linearization hr ha'
    have hp := variation_periodic h.solves ha'
    have hz : variation b a 0 = 1 := by
      have he : (fun t => b t 0) =ᶠ[𝓝 a] (fun t => t) :=
        (gt_mem_nhds (show a < L from ha') : ∀ᶠ t in 𝓝 a, t < L).mono fun t ht => h.start t ht
      exact he.deriv_eq.trans (hasDerivAt_id' a).deriv
    obtain ⟨m,hm⟩ := periodic_max hr.period (f := fun t => -variation b a t)
      (fun x => by simp only [hp x]) hj.diff.continuous.neg
    have hmin : IsLocalMin (variation b a) m :=
      Eventually.of_forall fun y => neg_le_neg_iff.mp (hm y)
    have he := hj.data_bound hr.period hp (show 0 < 1+K by positivity)
      (fun x => (abs_add_le _ _).trans (add_le_add (by norm_num) (ha x))) t m
    have hm0 : variation b a m ≤ 1 := (neg_le_neg_iff.mp (hm 0)).trans_eq hz
    have hm1 : 0 < variation b a m := h.positive _ ha' m
    rw [hmin.deriv_eq_zero,Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
    have h2 := mul_le_mul_of_nonneg_left (show (variation b a m)^2 ≤ 1 by nlinarith)
      (exp_pos ((1+K)*T)).le
    have hd (x : ℝ) : |x| ≤ x^2+1 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    unfold C
    constructor <;> linarith [hd (variation b a t),hd (deriv (variation b a) t),
      sq_nonneg (variation b a t),sq_nonneg (deriv (variation b a) t)]
  refine ⟨⟨C,hc,hh.mono fun _ ha t => (ha t).1⟩,
    ⟨C,hc,hh.mono fun _ ha t => (ha t).2⟩,K*C,mul_pos hK hc,?_⟩
  filter_upwards [hh,hq] with a ha hqa t
  rw [abs_mul]
  exact mul_le_mul (hqa t) (ha t).1 (abs_nonneg _) hK.le


theorem Compact.Bounded.restrict {l l' : Filter ℝ} {F : ℝ → ℝ → ℝ}
    (h : Bounded l F) (hl : l' ≤ l) : Bounded l' F := by
  obtain ⟨K,hK,hf⟩ := h
  exact ⟨K,hK,hf.filter_mono hl⟩

theorem Branch.limits (h : Branch μ T c V H W (Iio L) b)
    (hr : Regular μ T V H W) (hb : ∃ B : ℝ, ∀ a < L, ∀ x, b a x ≤ B) :
    ∃ v, LeftLimit b L T v ∧ ∀ u : Ultrafilter ℝ, ↑u ≤ 𝓝[<] L →
      Limit u b v ∧ Limit u (fun a => deriv (b a)) (deriv v) := by
  let v := fun x => sSup ((fun a => b a x) '' Iio L)
  have hm (x : ℝ) : Tendsto (fun a => b a x) (𝓝[<] L) (𝓝 (v x)) := by
    obtain ⟨B,hB⟩ := hb
    exact (h.increasing x).tendsto_nhdsLT ⟨B,by rintro _ ⟨a,ha,rfl⟩; exact hB a ha x⟩
  have he : ∀ᶠ a in 𝓝[<] L, Extremal μ T c V H W (b a) :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun a ha => h.solves a ha
  have hg := h.bound hr.period hb
  have hh := strip_bound hr.accel_cont hr.period (fun t x => (hr.shift t x).1) h hg
  have hd := velocity_bound (j := b) hr.period
    (he.mono fun _ ha => ⟨ha.loop.1,ha.smooth.differentiable (by norm_num)⟩)
    hh (he.mono fun _ ha => ha.accel)
  have hall (u : Ultrafilter ℝ) (hu : ↑u ≤ 𝓝[<] L) :
      Limit u b v ∧ Limit u (fun a => deriv (b a)) (deriv v) := by
    have hdu : ∀ᶠ a in (u : Filter ℝ), ∀ t, HasDerivAt (b a) (deriv (b a) t) t :=
      (he.filter_mono hu).mono fun _ ha t => (ha.smooth.differentiable (by norm_num) t).hasDerivAt
    obtain ⟨f,hf⟩ := extract u (hg.restrict hu) (hd.restrict hu) hdu
    have hfv : f = v := funext fun x => tendsto_nhds_unique (hf.pt x) ((hm x).mono_left hu)
    subst f
    obtain ⟨g,hg'⟩ := extract u (hd.restrict hu) (hh.restrict hu)
      ((he.filter_mono hu).mono fun _ ha => ha.accel)
    have heq : deriv v = g := funext fun x => (hf.deriv hg' hdu x).deriv
    exact ⟨hf,heq.symm ▸ hg'⟩
  refine ⟨v,?_,hall⟩
  intro ε hε
  apply le_principal_iff.mp
  rw [le_iff_ultrafilter]
  intro u hu
  apply le_principal_iff.mpr
  obtain ⟨hv,hdv⟩ := hall u hu
  have hε' : 0 < ε/2 := by linarith
  have hp := Metric.tendstoUniformlyOn_iff.mp (hv.uniform (isCompact_Icc (a := 0) (b := T))) _ hε'
  have hq := Metric.tendstoUniformlyOn_iff.mp (hdv.uniform (isCompact_Icc (a := 0) (b := T))) _ hε'
  filter_upwards [hp,hq] with a ha ha' t ht
  have h₁ := ha t ht
  have h₂ := ha' t ht
  rw [Real.dist_eq,abs_sub_comm] at h₁ h₂
  linarith

theorem Branch.limit_extremal (h : Branch μ T c V H W (Iio L) b)
    (hr : Regular μ T V H W) (hb : Bounded (𝓝[<] L) b)
    {u : Ultrafilter ℝ} (hu : ↑u ≤ 𝓝[<] L) (hv : Limit u b v)
    (hd : Limit u (fun a => deriv (b a)) (deriv v)) :
    Extremal μ T c V H W v ∧ v 0 = L := by
  have he : ∀ᶠ a in (u : Filter ℝ), Extremal μ T c V H W (b a) :=
    (eventually_mem_set.mpr (self_mem_nhdsWithin : Iio L ∈ 𝓝[<] L)).filter_mono hu
      |>.mono fun a ha => h.solves a ha
  have hp := hv.periodic (he.mono fun _ ha => ha.loop.1)
  have hvd := hv.deriv hd (he.mono fun _ ha t =>
    (ha.smooth.differentiable (by norm_num) t).hasDerivAt)
  have hacc := hv.comp hr.accel_cont
  have hd2 := hd.deriv hacc (he.mono fun _ ha => ha.accel)
  have hv₂ : ContDiff ℝ 2 v := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun t => (hvd t).differentiableAt,by simp,?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hd2 t).differentiableAt,?_⟩
    rw [show deriv (deriv v) = _ from funext fun x => (hd2 x).deriv]
    exact hacc.cont
  have hy : deriv (Y v) = fun t => 1 + deriv v t :=
    funext fun t => ((hasDerivAt_id' t).fun_add (hvd t)).deriv
  have heq (x : ℝ) : HasDerivAt (deriv (Y v)) (deriv (U μ V H W x) (Y v x)) x := by
    rw [hy]
    exact (hd2 x).const_add 1
  have hvel := velocity_bound (j := b) hr.period
    (show ∀ᶠ a in 𝓝[<] L, Function.Periodic (b a) T ∧ Differentiable ℝ (b a) from by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact ⟨(h.solves a ha).loop.1,(h.solves a ha).smooth.differentiable (by norm_num)⟩)
    (strip_bound hr.accel_cont hr.period (fun t x => (hr.shift t x).1) h hb)
    (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (h.solves a ha).accel)
  obtain ⟨K,hK,hvel⟩ := hvel
  have hlip : LipschitzWith ⟨K,hK.le⟩ v := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hvd x).differentiableAt)
    intro x
    change ‖deriv v x‖ ≤ K
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hd.pt x).abs ((hvel.filter_mono hu).mono fun _ ha => ha x)
  refine ⟨⟨⟨hp,_,hlip⟩,hv₂,heq,?_⟩,?_⟩
  · let density := fun (x z p : ℝ) => straight μ V H W x (x+z) (1+p)
    have hc : Continuous (fun t : ℝ × ℝ × ℝ => density t.1 t.2.1 t.2.2) := by
      have hcU : Continuous (Function.uncurry (U μ V H W)) :=
        continuous_iff_continuousAt.mpr fun p => (hr.u_analytic p.1 p.2).continuousAt
      exact ((continuous_const.add continuous_snd.snd).pow 2 |>.div_const _).add
        (hcU.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd.fst)))
    have hlim : Limit u (fun a x => density x (b a x) (deriv (b a) x))
        (fun x => density x (v x) (deriv v x)) :=
      ⟨hc.comp (continuous_id'.prodMk (hv.cont.prodMk hd.cont)), fun x =>
        (hc.tendsto _).comp (tendsto_snd.prodMk_nhds ((hv.joint x).prodMk_nhds (hd.joint x)))⟩
    rw [hy]
    apply hlim.integral
    filter_upwards [he] with a ha
    have hy' : deriv (Y (b a)) = fun t => 1 + deriv (b a) t :=
      funext fun t => ((hasDerivAt_id' t).fun_add
        (ha.smooth.differentiable (by norm_num) t).hasDerivAt).deriv
    have hval := ha.value
    rw [hy'] at hval
    exact ⟨hc.comp (continuous_id'.prodMk (ha.smooth.continuous.prodMk
      (ha.smooth.continuous_deriv (by norm_num)))),hval⟩
  · have ha : Tendsto (fun t : ℝ => t) u (𝓝 L) :=
      tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
    refine tendsto_nhds_unique (hv.pt 0) (ha.congr' ?_)
    filter_upwards [hu self_mem_nhdsWithin] with a ha'
    exact (h.start a ha').symm


/-- Both derivatives of the normalized fields converge along the same filter.
Since each derivative in the parameter is one at time zero, the limit cannot vanish identically. -/
theorem endpoint_compactness : CompactnessGap := by
  intro μ T c V H W L b hr h hb
  obtain ⟨v,hl,hu⟩ := h.limits hr hb
  let u := Ultrafilter.of (𝓝[<] L)
  have hsub : (u : Filter ℝ) ≤ 𝓝[<] L := Ultrafilter.of_le _
  have hL : ∀ᶠ a in (u : Filter ℝ), a < L := hsub self_mem_nhdsWithin
  obtain ⟨hv,hd⟩ := hu u hsub
  have hbd := h.bound hr.period hb
  obtain ⟨he,hv0⟩ := h.limit_extremal hr hbd hsub hv hd
  obtain ⟨hj,hj',hj''⟩ := variation_bounds h hr hbd
  obtain ⟨j,hjc⟩ := extract u (hj.restrict hsub) (hj'.restrict hsub)
    (hL.mono fun _ ha t => ((h.linearization hr ha).diff t).hasDerivAt)
  obtain ⟨p,hpc⟩ := extract u (hj'.restrict hsub) (hj''.restrict hsub)
    (hL.mono fun _ ha => (h.linearization hr ha).ode)
  have hdj := hjc.deriv hpc
    (hL.mono fun _ ha t => ((h.linearization hr ha).diff t).hasDerivAt)
  have ha := hv.comp hr.coeff_cont
  have hdj' := hpc.deriv (ha.mul hjc)
    (hL.mono fun _ hh => (h.linearization hr hh).ode)
  have heq : deriv j = p := funext fun x => (hdj x).deriv
  refine ⟨v,j,he,hv0,hl,ha.cont,hr.jac_per he.loop.1,⟨fun t => (hdj t).differentiableAt,
    fun t => by rw [heq]; exact hdj' t⟩,hjc.periodic
      (hL.mono fun _ hh => variation_periodic h.solves hh),?_,0,?_⟩
  · exact fun t => ge_of_tendsto (hjc.pt t) (hL.mono fun a hh => (h.positive a hh t).le)
  · refine tendsto_nhds_unique (hjc.pt 0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hL] with a ha'
    have he' : (fun t => b t 0) =ᶠ[𝓝 a] (fun t => t) :=
      (gt_mem_nhds ha' : ∀ᶠ t in 𝓝 a, t < L).mono fun t ht => h.start t ht
    exact (hasDerivAt_id' a).deriv.symm.trans he'.deriv_eq.symm

theorem ordered_continuation (hi : LocalShootingGap) : ContinuationGap :=
  continuation endpoint_compactness hi

end PrimePeriod.Rigidity

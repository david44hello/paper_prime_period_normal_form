-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityEndpoint

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology

/-- Analytic implicit function with a single scalar shooting variable.
Both inverse identities are needed to identify the incoming branch. -/
theorem implicit_slope {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    (g : A × ℝ → ℝ) (a : A) (p : ℝ)
    (hg : AnalyticAt ℝ g (a,p)) (hz : g (a,p) = 0)
    (hn : fderiv ℝ g (a,p) (0,1) ≠ 0) :
    ∃ s : A → ℝ, AnalyticAt ℝ s a ∧ s a = p ∧
      (∀ᶠ x in 𝓝 a, g (x,s x) = 0) ∧
      ∀ᶠ z in 𝓝 (a,p), g z = 0 → s z.1 = z.2 := by
  let F := fun z : A × ℝ => (z.1,g z)
  let D := fderiv ℝ g (a,p)
  let d := (ContinuousLinearMap.fst ℝ A ℝ).prod D
  have hinj : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    rintro ⟨u,v⟩ hv
    change (u,D (u,v)) = (0,0) at hv
    obtain ⟨rfl,he⟩ := Prod.mk.inj hv
    have hi : D ((0:A),v) = v * D (0,1) := by
      have h : ((0:A),v) = v • ((0:A),(1:ℝ)) := by simp
      rw [h,map_smul,smul_eq_mul]
    rw [hi] at he
    rw [(mul_eq_zero.mp he).resolve_right hn]
    rfl
  let i := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := d.toLinearMap) hinj))
  have ha : AnalyticAt ℝ F (a,p) := analyticAt_fst.prod hg
  have he : fderiv ℝ F (a,p) = (i : (A × ℝ) →L[ℝ] A × ℝ) := by
    have hf : HasFDerivAt F d (a,p) :=
      (hasFDerivAt_fst).prodMk hg.differentiableAt.hasFDerivAt
    exact hf.fderiv
  have hd : HasStrictFDerivAt F (i : (A × ℝ) →L[ℝ] A × ℝ) (a,p) := he ▸ ha.hasStrictFDerivAt
  let G := hd.localInverse F i (a,p)
  have hG : AnalyticAt ℝ G (F (a,p)) := by
    let R := hd.toOpenPartialHomeomorph F
    have hx : (a,p) ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
    obtain ⟨q,hq⟩ := ha
    have h1 := hq.fderiv_eq.symm.trans he
    have hh : q 1 = (continuousMultilinearCurryFin1 ℝ (A × ℝ) (A × ℝ)).symm i :=
      (continuousMultilinearCurryFin1 ℝ (A × ℝ) (A × ℝ)).eq_symm_apply.mpr h1
    exact (R.hasFPowerSeriesAt_symm hx hq hh).analyticAt
  have hF : F (a,p) = (a,0) := Prod.ext rfl hz
  have hright : ∀ᶠ z in 𝓝 (a,(0:ℝ)), F (G z) = z := hF ▸ hd.eventually_right_inverse
  have hbase : G (a,0) = (a,p) := hF ▸ hd.localInverse_apply_image
  rw [hF] at hG
  let s := fun x => (G (x,0)).2
  refine ⟨s,analyticAt_snd.comp (hG.comp (f := fun t => (t,0)) (by fun_prop)),
    congrArg Prod.snd hbase,?_,?_⟩
  · have ht : Tendsto (fun x => (x,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hright] with x hx
    have h₁ : (G (x,0)).1 = x := congrArg Prod.fst hx
    have h₂ : g (G (x,0)) = 0 := congrArg Prod.snd hx
    change g (x,(G (x,0)).2) = 0
    have hs' : (x,(G (x,0)).2) = G (x,0) := Prod.ext h₁.symm rfl
    exact (congrArg g hs').trans h₂
  · filter_upwards [hd.eventually_left_inverse] with z h
    intro hzero
    have h' : G (F z) = z := h
    rw [show F z = (z.1,0) from Prod.ext rfl hzero] at h'
    exact congrArg Prod.snd h'

variable {μ T c L : ℝ} {V H W v : ℝ → ℝ} {b : ℝ → ℝ → ℝ}

/-- Analytic return data near the initial position and velocity of one
periodic orbit. The two displacements are in position and velocity.
The solution function is used on closed data only. A local representative
there can be obtained by flowing for any fixed finite time. -/
structure ReturnMap (μ T : ℝ) (V H W v : ℝ → ℝ) where
  domain : Set (ℝ × ℝ)
  opened : IsOpen domain
  base : (v 0,deriv v 0) ∈ domain
  shift : ℝ × ℝ → ℝ
  mismatch : ℝ × ℝ → ℝ
  integral : ℝ × ℝ → ℝ
  curve : ℝ × ℝ → ℝ → ℝ
  posAnalytic : AnalyticOnNhd ℝ shift domain
  velAnalytic : AnalyticOnNhd ℝ mismatch domain
  actAnalytic : AnalyticOnNhd ℝ integral domain
  tangent : ∃ k, Jacobi (jacCoeff μ V H W v) k ∧ k 0 = 0 ∧ deriv k 0 = 1 ∧
    fderiv ℝ shift (v 0,deriv v 0) (0,1) = k T
  test : ∀ w c, Extremal μ T c V H W w → ∀ z ∈ domain, z = (w 0,deriv w 0) →
    shift z = 0 ∧ mismatch z = 0 ∧ integral z = c ∧ curve z = w
  solve : ∀ z ∈ domain, shift z = 0 → mismatch z = 0 →
    curve z 0 = z.1 ∧ Extremal μ T (integral z) V H W (curve z)
  flow : ∀ z ∈ domain, shift z = 0 → mismatch z = 0 → ∀ x : ℝ,
    ∃ f : (ℝ × ℝ) × ℝ → ℝ, AnalyticAt ℝ f (z,x) ∧
      ∀ᶠ y in 𝓝 (z,x), shift y.1 = 0 → mismatch y.1 = 0 → f y = curve y.1 y.2

/-- Initial value problem for §2.2. No shooting branch or vanishing
assumptions are required of this return map. -/
def ReturnMapGap : Prop :=
  ∀ (μ T c : ℝ) (V H W v : ℝ → ℝ), Regular μ T V H W →
    Extremal μ T c V H W v → Nonempty (ReturnMap μ T V H W v)


theorem LeftLimit.initial (hl : LeftLimit b L T v) (hT : 0 < T) :
    Tendsto (fun t => deriv (b t) 0) (𝓝[<] L) (𝓝 (deriv v 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl ε hε] with a ha
  rw [Real.dist_eq]
  linarith [ha 0 ⟨le_rfl,hT.le⟩,abs_nonneg (b a 0 - v 0)]

theorem analytic_persistence {f : ℝ → ℝ} (hf : AnalyticAt ℝ f L)
    (hl : ∀ᶠ t in 𝓝[<] L, f t = c) : ∀ᶠ t in 𝓝 L, f t = c := by
  apply (hf.frequently_eq_iff_eventually_eq (analyticAt_const (v := c))).mp
  exact hl.frequently.filter_mono (nhdsWithin_mono L (fun _ hx => ne_of_lt hx))

theorem ReturnMap.solve_local (f : ReturnMap μ T V H W v) (hr : Regular μ T V H W)
    (h : Branch μ T c V H W (Iio L) b) (hv : Extremal μ T c V H W v) (hv0 : v 0 = L)
    (hl : LeftLimit b L T v)
    (hn : ∀ k, Jacobi (jacCoeff μ V H W v) k → k 0 = 0 → deriv k 0 = 1 → 0 < k T) :
    ∃ Z : ℝ → ℝ × ℝ, Z L = (L,deriv v 0) ∧
      (∀ᶠ t in 𝓝 L, AnalyticAt ℝ Z t ∧ (Z t).1 = t ∧ Z t ∈ f.domain ∧
        f.shift (Z t) = 0 ∧ f.mismatch (Z t) = 0 ∧ f.integral (Z t) = c) ∧
      ∀ᶠ t in 𝓝[<] L, f.curve (Z t) = b t := by
  let p := deriv v 0
  have hbase : (L,p) ∈ f.domain := hv0 ▸ f.base
  obtain ⟨k,hk,hk0,hk1,ht⟩ := f.tangent
  have ht' : fderiv ℝ f.shift (L,p) (0,1) ≠ 0 := by
    rw [hv0] at ht
    exact ht.trans_ne (hn k hk hk0 hk1).ne'
  have htest := f.test v c hv (L,p) hbase (Prod.ext hv0.symm rfl)
  obtain ⟨s,ha,hsp,hpos,huniq⟩ :=
    implicit_slope f.shift L p (f.posAnalytic _ hbase) htest.1 ht'
  let Z := fun a => (a,s a)
  have han : AnalyticAt ℝ Z L := analyticAt_id.prod ha
  have hz : Z L = (L,p) := Prod.ext rfl hsp
  have hd := f.opened.mem_nhds hbase
  have hzd : Z L ∈ f.domain := hz.symm ▸ hbase
  have hm : ∀ᶠ t in 𝓝[<] L, f.mismatch (Z t) = 0 ∧ f.integral (Z t) = c ∧
      f.curve (Z t) = b t := by
    have ht : Tendsto (fun t => (t,deriv (b t) 0)) (𝓝[<] L) (𝓝 (L,p)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hl.initial hr.period)
    filter_upwards [self_mem_nhdsWithin, ht.eventually huniq,
      ht.eventually (eventually_mem_set.mpr hd)] with t ht' hu hd'
    have he := f.test _ _ (h.solves t ht') _ hd' (Prod.ext (h.start t ht').symm rfl)
    have hZ : Z t = (t,deriv (b t) 0) := Prod.ext rfl (hu he.1)
    rw [hZ]
    exact he.2
  have hp := analytic_persistence ((f.velAnalytic _ hzd).comp han)
    (hm.mono fun _ h => h.1)
  have hi := analytic_persistence ((f.actAnalytic _ hzd).comp han)
    (hm.mono fun _ h => h.2.1)
  refine ⟨Z,hz,?_,hm.mono fun _ h => h.2.2⟩
  filter_upwards [han.eventually_analyticAt,hpos,hp,hi,han.continuousAt.eventually
    (eventually_mem_set.mpr (f.opened.mem_nhds hzd))] with t ha' hs' hp' hi' hd'
  exact ⟨ha',rfl,hd',hs',hp',hi'⟩

/-- The analytic return map suffices to extend the branch. Strict order on
the new portion is proved separately by the Dirichlet Jacobi argument. -/
theorem local_shooting (hflow : ReturnMapGap) : LocalShootingGap := by
  intro μ T c V H W L b v hr h hv hv0 hl hn
  obtain ⟨f⟩ := hflow μ T c V H W v hr hv
  obtain ⟨Z,hz,hz',hb⟩ := f.solve_local hr h hv hv0 hl hn
  have hloc := hz'.and (eventually_nhdsWithin_iff.mp hb)
  obtain ⟨l,R,hLR,hI⟩ := hloc.exists_Ioo_subset
  let w : ℝ → ℝ → ℝ := fun t => if t < L then b t else f.curve (Z t)
  have hleft (t : ℝ) (ht : t < L) : w t = b t := by simp [w,ht]
  have heq (t : ℝ) (ht : t ∈ Ioo l R) : w t = f.curve (Z t) := by
    unfold w
    split
    · exact ((hI ht).2 ‹t < L›).symm
    · rfl
  have hval : w L = v := by
    rw [heq L hLR,hz]
    rw [← hv0]
    exact (f.test v c hv _ f.base rfl).2.2.2
  have hsol (t : ℝ) (ht : t < R) : w t 0 = t ∧ Extremal μ T c V H W (w t) := by
    rcases lt_or_ge t L with h₁ | h₁
    · rw [hleft t h₁]
      exact ⟨h.start t h₁,h.solves t h₁⟩
    have hm : t ∈ Ioo l R := ⟨hLR.1.trans_le h₁,ht⟩
    obtain ⟨_,hfst,hd,hsh,hmi,hi⟩ := (hI hm).1
    rw [heq _ hm]
    have hs := f.solve _ hd hsh hmi
    rw [hfst,hi] at hs
    exact hs
  have hreg (t : ℝ) (ht : t < R) (x : ℝ) : AnalyticAt ℝ (Function.uncurry w) (t,x) := by
    rcases lt_or_ge t L with h₁ | h₁
    · apply (h.reg t h₁ x).congr
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h₁)] with y hy
      exact congrFun (hleft y.1 hy).symm _
    have hm : t ∈ Ioo l R := ⟨hLR.1.trans_le h₁,ht⟩
    obtain ⟨ha,_,hd,hsh,hmi,_⟩ := (hI hm).1
    obtain ⟨g,hg,hg'⟩ := f.flow _ hd hsh hmi x
    have han : AnalyticAt ℝ (fun z : ℝ × ℝ => (Z z.1,z.2)) (t,x) :=
      (ha.comp analyticAt_fst).prod analyticAt_snd
    apply (hg.comp (f := fun z : ℝ × ℝ => (Z z.1,z.2)) (x := (t,x)) han).congr
    filter_upwards [han.continuousAt.eventually hg',
      continuous_fst.continuousAt.eventually (eventually_mem_set.mpr
        (isOpen_Ioo.mem_nhds hm))] with y hgy hy
    have hx := (hI (show y.1 ∈ Ioo l R from hy)).1
    exact (hgy hx.2.2.2.1 hx.2.2.2.2.1).trans (congrFun (heq y.1 hy).symm y.2)
  refine ⟨R,hLR.2,w,hleft,hval,hreg,fun t ht => (hsol t ht).1,fun t ht => (hsol t ht).2,?_,?_⟩
  · have he := family_linearization (b := w) hreg (fun t ht => (hsol t ht).2) hr hLR.2
    rwa [hval] at he
  · exact fun x => (analytic_variation (hreg L hLR.2 x)).continuousAt

theorem continuation_of_return_map (hflow : ReturnMapGap) : ContinuationGap :=
  ordered_continuation (local_shooting hflow)

end PrimePeriod.Rigidity

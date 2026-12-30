-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.RigidityHeight
public import PrimePeriod.Implicit
public import PrimePeriod.Integral
@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Rigidity
open PrimePeriod.Crossing

variable {μ T a : ℝ} {H J : ℝ → ℝ}

private lemma corner_analytic_fst (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := by
  first
  | apply (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt
  | apply analyticAt_fst
  | fun_prop

private lemma corner_analytic_snd (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p := by
  first
  | apply (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt
  | apply analyticAt_snd
  | fun_prop

private lemma corner_analytic_sqrt {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g a) (hp : 0 < g a) :
    AnalyticAt ℝ (fun x => √(g x)) a := by
  let b := √(g a)
  let F : ℝ × ℝ → ℝ := fun p => p.2 * p.2 - g p.1
  have hb : 0 < b := Real.sqrt_pos.mpr hp
  have h₁ := corner_analytic_fst (a, b)
  have h₂ := corner_analytic_snd (a, b)
  have hf : AnalyticAt ℝ F (a, b) := by
    exact (h₂.mul h₂).sub (hg.comp h₁)
  have hf0 : F (a, b) = 0 := by
    exact sub_eq_zero.mpr (Real.mul_self_sqrt hp.le)
  have hd : deriv (fun y => F (a, y)) b ≠ 0 := by
    have hder : HasDerivAt (fun y : ℝ => y * y - g a) (1 * b + b * 1) b :=
      ((hasDerivAt_id' b).mul (hasDerivAt_id' b)).sub_const (g a)
    change deriv (fun y : ℝ => y * y - g a) b ≠ 0
    rw [hder.deriv]
    positivity
  obtain ⟨U, V, f, hU, haU, hV, hbV, _, hfa, _, hiff⟩ :=
    hf.exists_analyticOnNhd_implicit_scalar hf0 hd
  have hc : ContinuousAt (fun x => √(g x)) a := hg.continuousAt.sqrt
  have hnear : ∀ᶠ x in 𝓝 a, √(g x) ∈ V :=
    hc (hV.mem_nhds hbV)
  have hpos : ∀ᶠ x in 𝓝 a, 0 < g x :=
    hg.continuousAt (Ioi_mem_nhds hp)
  have he : f =ᶠ[𝓝 a] fun x => √(g x) := by
    filter_upwards [hU.mem_nhds haU, hnear, hpos] with x hx hxV hxpos
    exact ((hiff x hx (√(g x)) hxV).mp
      (sub_eq_zero.mpr (Real.mul_self_sqrt hxpos.le))).symm
  exact (hfa a haU).congr he

private lemma corner_power {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) (n : ℕ) :
    AnalyticAt ℝ (fun x => f x ^ n) a := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact analyticAt_const
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

private lemma corner_factor (hs : Shape μ T H) (ha : H a = 0) :
    ∃ (d : ℕ) (g : ℝ → ℝ), AnalyticAt ℝ g a ∧ 0 < g a ∧
      ∀ᶠ x in 𝓝 a, H x = (x - a) ^ (2 * d) * g x := by
  obtain ⟨d, _, hi⟩ := hs.even ha
  have hH := hs.analytic a
  have ho : analyticOrderAt H a = ((2 * d : ℕ) : ℕ∞) := hi.2
  have hfac : ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      H =ᶠ[𝓝 a] fun x => (x - a) ^ (2 * d) • g x := by
    first
    | exact hH.analyticOrderAt_eq_natCast.mp ho
    | exact hH.analyticOrderAt_eq_natCast_iff.mp ho
    | exact (hH.analyticOrderAt_eq_natCast (2 * d)).mp ho
    | exact (hH.analyticOrderAt_eq_natCast_iff (2 * d)).mp ho
    | exact (analyticOrderAt_eq_natCast hH).mp ho
    | exact (analyticOrderAt_eq_natCast_iff hH).mp ho
  obtain ⟨g, hg, hg0, he⟩ := hfac
  have he' : ∀ᶠ x in 𝓝 a, H x = (x - a) ^ (2 * d) * g x := by
    filter_upwards [he] with x hx
    simpa only [smul_eq_mul] using hx
  refine ⟨d, g, hg, ?_, he'⟩
  by_contra! hle
  have hneg : ∀ᶠ x in 𝓝 a, g x < 0 :=
    hg.continuousAt (Iio_mem_nhds (lt_of_le_of_ne hle hg0))
  have hr : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hex, hnx⟩ :=
    (hr.and ((he'.and hneg).filter_mono nhdsWithin_le_nhds)).exists
  have hn := hs.nonneg x
  rw [hex] at hn
  exact (not_lt.mpr hn)
    (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx) _) hnx)

private lemma corner_sqrt_sides (hs : Shape μ T H) (ha : H a = 0) :
    (∃ f : ℝ → ℝ, AnalyticAt ℝ f a ∧
      (fun x => √(H x)) =ᶠ[𝓝[≤] a] f) ∧
    (∃ f : ℝ → ℝ, AnalyticAt ℝ f a ∧
      (fun x => √(H x)) =ᶠ[𝓝[≥] a] f) := by
  obtain ⟨d, g, hg, hp, he⟩ := corner_factor hs ha
  have hroot := corner_analytic_sqrt hg hp
  have habs : ∀ᶠ x in 𝓝 a, √(H x) = |x - a| ^ d * √(g x) := by
    filter_upwards [he] with x hx
    rw [hx, Nat.mul_comm 2 d, pow_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_pow]
  have hlin : AnalyticAt ℝ (fun x : ℝ => x - a) a :=
    analyticAt_id.sub analyticAt_const
  constructor
  · refine ⟨fun x => (-(x - a)) ^ d * √(g x),
      (corner_power hlin.neg d).mul hroot, ?_⟩
    have hle : ∀ᶠ x in 𝓝[≤] a, x ≤ a := self_mem_nhdsWithin
    filter_upwards [habs.filter_mono nhdsWithin_le_nhds, hle] with x hx hxa
    change √(H x) = (-(x - a)) ^ d * √(g x)
    rw [hx, abs_of_nonpos (sub_nonpos.mpr hxa)]
  · refine ⟨fun x => (x - a) ^ d * √(g x),
      (corner_power hlin d).mul hroot, ?_⟩
    have hge : ∀ᶠ x in 𝓝[≥] a, a ≤ x := self_mem_nhdsWithin
    filter_upwards [habs.filter_mono nhdsWithin_le_nhds, hge] with x hx hax
    change √(H x) = (x - a) ^ d * √(g x)
    rw [hx, abs_of_nonneg (sub_nonneg.mpr hax)]

private lemma corner_analytic_exp (μ a : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => Real.exp (μ * x)) a := by
  have hlin : AnalyticAt ℝ (fun x : ℝ => μ * x) a :=
    analyticAt_const.mul analyticAt_id
  have he : AnalyticAt ℝ Real.exp (μ * a) := by
    first
    | apply Real.analyticAt_exp
    | apply analyticAt_rexp
    | fun_prop
  exact he.comp hlin

private def cornerInt (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - a) * ∫ t in (0 : ℝ)..1, f (a + (x - a) * t)

private lemma cornerInt_analytic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) :
    AnalyticAt ℝ (cornerInt a f) a := by
  have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => f p.2) (a, a) :=
    hf.comp (corner_analytic_snd (a, a))
  have hdiag : AnalyticAt ℝ (fun x : ℝ => (x, x)) a := by
    first
    | apply ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.id ℝ ℝ)).analyticAt
    | exact analyticAt_id.prodMk analyticAt_id
    | exact analyticAt_id.prod analyticAt_id
    | fun_prop
  exact AnalyticAt.comp (f := fun x : ℝ => (x, x)) (x := a)
    (PrimePeriod.analyticAt_integral_snd hg) hdiag

private lemma corner_weighted_deriv (hj : Smoothing μ T H J) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (μ * y) * J y)
      (Real.exp (μ * x) * √(H x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => μ * y) (μ * 1) x :=
    (hasDerivAt_id' x).const_mul μ
  convert hlin.exp.mul (hj.ode x) using 1 <;> ring

private lemma corner_increment (hs : Shape μ T H) (hj : Smoothing μ T H J)
    (a x : ℝ) :
    cornerInt a (fun y => Real.exp (μ * y) * √(H y)) x =
      Real.exp (μ * x) * J x - Real.exp (μ * a) * J a := by
  let z : ℝ → ℝ := fun t => a + (x - a) * t
  let F : ℝ → ℝ := fun y => Real.exp (μ * y) * J y
  let f : ℝ → ℝ := fun t => Real.exp (μ * z t) * √(H (z t))
  have hz : Continuous z := by
    unfold z
    fun_prop
  have hc : Continuous (fun t => (x - a) * f t) := by
    exact continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul hz)).mul
        (hs.cont.comp hz).sqrt)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => F (z t)) ((x - a) * f t) t := by
    intro t _
    have hzt : HasDerivAt z (x - a) t := by
      simpa only [z, mul_one] using
        (((hasDerivAt_id' t).const_mul (x - a)).const_add a)
    rw [mul_comm (x - a) (f t)]
    exact (corner_weighted_deriv hj (z t)).comp t hzt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable 0 1)
  have h0 : z 0 = a := by
    simp [z]
  have h1 : z 1 = x := by
    dsimp [z]
    ring
  change (∫ t in (0 : ℝ)..1, (x - a) * f t) = F (z 1) - F (z 0) at hi
  rw [intervalIntegral.integral_const_mul, h1, h0] at hi
  exact hi

private lemma cornerInt_congr {s : Set ℝ} (hc : Convex ℝ s) (ha : a ∈ s)
    {f g : ℝ → ℝ} (he : f =ᶠ[𝓝[s] a] g) :
    cornerInt a f =ᶠ[𝓝[s] a] cornerInt a g := by
  have hmem : {y : ℝ | y ∈ s → f y = g y} ∈ 𝓝 a :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hball : ∀ᶠ x in 𝓝[s] a, x ∈ Metric.ball a r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr)
  have hset : ∀ᶠ x in 𝓝[s] a, x ∈ s := self_mem_nhdsWithin
  filter_upwards [hball, hset] with x hx hxs
  unfold cornerInt
  apply congrArg (fun u : ℝ => (x - a) * u)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hseg {u : Set ℝ} (hu : Convex ℝ u) (hau : a ∈ u) (hxu : x ∈ u) :
      a + (x - a) * t ∈ u := by
    rw [show a + (x - a) * t = (1 - t) • a + t • x by
      simp only [smul_eq_mul]
      ring]
    exact hu hau hxu (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hb := hseg (convex_ball a r) (Metric.mem_ball_self hr) hx
  have heq : a + (x - a) * t ∈ s →
      f (a + (x - a) * t) = g (a + (x - a) * t) := hsub hb
  exact heq (hseg hc ha hxs)

private lemma corner_extend (hs : Shape μ T H) (hj : Smoothing μ T H J)
    {s : Set ℝ} (hc : Convex ℝ s) (ha : a ∈ s)
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g a)
    (he : (fun x => √(H x)) =ᶠ[𝓝[s] a] g) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f a ∧ J =ᶠ[𝓝[s] a] f := by
  let E : ℝ → ℝ := fun x => Real.exp (μ * x)
  let q : ℝ → ℝ := fun x => E x * g x
  let q₀ : ℝ → ℝ := fun x => E x * √(H x)
  have hE : AnalyticAt ℝ E a := corner_analytic_exp μ a
  have hq : AnalyticAt ℝ q a := hE.mul hg
  have hI := cornerInt_analytic hq
  have hC : AnalyticAt ℝ (fun _ : ℝ => E a * J a) a := analyticAt_const
  have hne (x : ℝ) : E x ≠ 0 := Real.exp_ne_zero _
  refine ⟨fun x => (E a * J a + cornerInt a q x) / E x,
    (hC.add hI).div hE (hne a), ?_⟩
  have heq : q₀ =ᶠ[𝓝[s] a] q := by
    filter_upwards [he] with x hx
    exact congrArg (fun u : ℝ => E x * u) hx
  have hi := cornerInt_congr hc ha heq
  filter_upwards [hi] with x hx
  have hinc : cornerInt a q₀ x = E x * J x - E a * J a :=
    corner_increment hs hj a x
  change J x = (E a * J a + cornerInt a q x) / E x
  rw [← hx, hinc]
  apply (eq_div_iff (hne x)).mpr
  ring

theorem proveCornerGap : CornerGap := by
  intro μ T H J hs hj
  refine ⟨hj.smooth.continuous, hj.per, ?_, ?_, ?_⟩
  · intro a ha
    have hp : 0 < H a := lt_of_le_of_ne (hs.nonneg a) (Ne.symm ha)
    have hg := corner_analytic_sqrt (hs.analytic a) hp
    obtain ⟨f, hf, he⟩ := corner_extend hs hj
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ a)
      hg (Filter.EventuallyEq.refl _ _)
    rw [nhdsWithin_univ] at he
    exact hf.congr he.symm
  · intro a ha
    obtain ⟨g, hg, he⟩ := (corner_sqrt_sides hs ha).1
    exact corner_extend hs hj (convex_Iic a) (Set.mem_Iic.mpr le_rfl) hg he
  · intro a ha
    obtain ⟨g, hg, he⟩ := (corner_sqrt_sides hs ha).2
    exact corner_extend hs hj (convex_Ici a) (Set.mem_Ici.mpr le_rfl) hg he

end PrimePeriod.Rigidity

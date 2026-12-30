-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.Divide
public import PrimePeriod.Quotient
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod
open Filter Topology

def stripZ {E : Type} (f : ℝ × E → ℝ) : ℕ → (ℝ × E → ℝ)
  | 0 => f
  | n+1 => quotient (stripZ f n)

private theorem stripZ_nearby {X : Type*} [TopologicalSpace X]
    {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p z := by
  first
  | exact eventually_eventually_nhds.mpr h
  | exact eventually_eventually_nhds h

private theorem stripZ_iteratedDeriv_eq {u v : ℝ → ℝ} {x : ℝ}
    (h : u =ᶠ[𝓝 x] v) (n : ℕ) :
    iteratedDeriv n u x = iteratedDeriv n v x := by
  induction n generalizing x with
  | zero =>
      simpa only [iteratedDeriv_zero] using h.eq_of_nhds
  | succ n ih =>
      have hn : ∀ᶠ y in 𝓝 x, u =ᶠ[𝓝 y] v :=
        stripZ_nearby (p := fun t ↦ u t = v t) h
      have he : iteratedDeriv n u =ᶠ[𝓝 x] iteratedDeriv n v := by
        filter_upwards [hn] with y hy
        exact ih hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact he.deriv_eq

private theorem stripZ_hasDerivAt_iterated {u : ℝ → ℝ} {x : ℝ}
    (hu : AnalyticAt ℝ u x) (n : ℕ) :
    HasDerivAt (iteratedDeriv n u) (iteratedDeriv (n + 1) u x) x := by
  have hn : AnalyticAt ℝ (iteratedDeriv n u) x := by
    induction n with
    | zero =>
        simpa only [iteratedDeriv_zero] using hu
    | succ n ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  rw [iteratedDeriv_succ]
  exact hn.differentiableAt.hasDerivAt

private theorem stripZ_iteratedDeriv_coord_mul (n : ℕ)
    {u : ℝ → ℝ} {x : ℝ} (hu : AnalyticAt ℝ u x) :
    iteratedDeriv (n + 1) (fun z ↦ z * u z) x =
      x * iteratedDeriv (n + 1) u x +
        ((n : ℝ) + 1) * iteratedDeriv n u x := by
  induction n generalizing x with
  | zero =>
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      refine ((hasDerivAt_id x).mul hu.differentiableAt.hasDerivAt).deriv.trans ?_
      simp only [id_eq, Nat.cast_zero]
      ring
  | succ n ih =>
      have he :
          iteratedDeriv (n + 1) (fun z ↦ z * u z) =ᶠ[𝓝 x]
            (fun t ↦ t * iteratedDeriv (n + 1) u t +
              ((n : ℝ) + 1) * iteratedDeriv n u t) := by
        filter_upwards [hu.eventually_analyticAt] with t ht
        exact ih ht
      have hd :=
        ((hasDerivAt_id x).mul (stripZ_hasDerivAt_iterated hu (n + 1))).add
          ((stripZ_hasDerivAt_iterated hu n).const_mul ((n : ℝ) + 1))
      rw [iteratedDeriv_succ, he.deriv_eq]
      refine hd.deriv.trans ?_
      simp only [id_eq, Nat.cast_succ]
      ring

private theorem stripZ_iteratedDeriv_pow_mul_zero (n : ℕ)
    {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) :
    AnalyticAt ℝ (fun z : ℝ ↦ z ^ n * u z) 0 ∧
    iteratedDeriv n (fun z : ℝ ↦ z ^ n * u z) 0 =
      (n.factorial : ℝ) * u 0 := by
  induction n with
  | zero =>
      simpa [iteratedDeriv_zero] using hu
  | succ n ih =>
      have he : (fun z : ℝ ↦ z ^ (n + 1) * u z) =
          (fun z : ℝ ↦ z * (z ^ n * u z)) := by
        funext z
        rw [pow_succ]
        ring
      rw [he]
      constructor
      · have hid : AnalyticAt ℝ (fun z : ℝ ↦ z) 0 := analyticAt_id
        exact hid.mul ih.1
      · rw [stripZ_iteratedDeriv_coord_mul n ih.1, ih.2,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring

private theorem stripZ_analyticAt_pair {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    AnalyticAt ℝ (fun z : ℝ ↦ (z,x)) 0 := by
  have h₁ : AnalyticAt ℝ (fun z : ℝ ↦ z) 0 := analyticAt_id
  have h₂ : AnalyticAt ℝ (fun _ : ℝ ↦ x) 0 := analyticAt_const
  first
  | exact h₁.prodMk h₂
  | exact h₁.prod h₂
  | have hinl : AnalyticAt ℝ (fun z : ℝ ↦ (z, (0 : E))) 0 := by
      change AnalyticAt ℝ (ContinuousLinearMap.inl ℝ ℝ E) 0
      apply ContinuousLinearMap.analyticAt
    have hc : AnalyticAt ℝ (fun _ : ℝ ↦ ((0 : ℝ), x)) 0 :=
      analyticAt_const
    have he : (fun z : ℝ ↦ (z,x)) =
        (fun z : ℝ ↦ (z, (0 : E)) + ((0 : ℝ), x)) := by
      funext z
      apply Prod.ext <;> simp
    rw [he]
    exact hinl.add hc

private theorem stripZ_value_of_factor {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × E → ℝ} {x : E} (n : ℕ)
    (hg : AnalyticAt ℝ g (0,x))
    (he : ∀ᶠ p : ℝ × E in 𝓝 (0,x), f p = p.1 ^ n * g p) :
    g (0,x) = iteratedDeriv n (fun z ↦ f (z,x)) 0 /
      (n.factorial : ℝ) := by
  have hp := stripZ_analyticAt_pair x
  have hu : AnalyticAt ℝ (fun z : ℝ ↦ g (z,x)) 0 := by
    change AnalyticAt ℝ (g ∘ (fun z : ℝ ↦ (z,x))) 0
    apply AnalyticAt.comp <;> assumption
  have ht : Tendsto (fun z : ℝ ↦ (z,x)) (𝓝 0) (𝓝 ((0 : ℝ),x)) :=
    hp.continuousAt
  have hloc : (fun z : ℝ ↦ f (z,x)) =ᶠ[𝓝 0]
      (fun z : ℝ ↦ z ^ n * g (z,x)) := by
    filter_upwards [ht.eventually he] with z hz
    exact hz
  have hfac : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  apply (eq_div_iff hfac).2
  rw [stripZ_iteratedDeriv_eq hloc n,
      (stripZ_iteratedDeriv_pow_mul_zero n hu).2, mul_comm]

theorem divide_powers {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {x : E} (n : ℕ)
    (ha : AnalyticAt ℝ f (0,x))
    (hv : ∀ j < n, ∀ᶠ y in 𝓝 x, iteratedDeriv j (fun z ↦ f (z,y)) 0 = 0) :
    AnalyticAt ℝ (stripZ f n) (0,x) ∧
    (∀ᶠ p : ℝ × E in 𝓝 (0,x), f p = p.1^n * stripZ f n p) ∧
    stripZ f n (0,x) = iteratedDeriv n (fun z ↦ f (z,x)) 0 / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
      refine ⟨ha, ?_, ?_⟩
      · simp [stripZ]
      · simp [stripZ, iteratedDeriv_zero]
  | succ n ih =>
      have hvn : ∀ j < n, ∀ᶠ y in 𝓝 x,
          iteratedDeriv j (fun z ↦ f (z,y)) 0 = 0 :=
        fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)
      obtain ⟨han, hfn, _⟩ := ih ha hvn
      have hcont : Continuous (fun y : E ↦ ((0 : ℝ),y)) := by
        fun_prop
      have ht : Tendsto (fun y : E ↦ ((0 : ℝ),y)) (𝓝 x)
          (𝓝 ((0 : ℝ),x)) := hcont.continuousAt
      have hnear : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ∀ᶠ w in 𝓝 y,
          iteratedDeriv (j : ℕ) (fun z ↦ f (z,w)) 0 = 0 := by
        rw [Filter.eventually_all]
        intro j
        exact stripZ_nearby (hvn j.val j.isLt)
      have hz : ∀ᶠ y in 𝓝 x, stripZ f n (0,y) = 0 := by
        filter_upwards [ht.eventually ha.eventually_analyticAt, hnear,
          hv n (Nat.lt_succ_self n)] with y hay hny hzero
        have hvy : ∀ j < n, ∀ᶠ w in 𝓝 y,
            iteratedDeriv j (fun z ↦ f (z,w)) 0 = 0 :=
          fun j hj ↦ hny ⟨j,hj⟩
        have hval := (ih (x := y) hay hvy).2.2
        rw [hval, hzero, zero_div]
      have hq : AnalyticAt ℝ (stripZ f (n + 1)) (0,x) :=
        quotient_analytic han hz
      have hpr : Tendsto (fun p : ℝ × E ↦ p.2)
          (𝓝 ((0 : ℝ),x)) (𝓝 x) :=
        continuous_snd.continuousAt
      have hfactor : ∀ᶠ p : ℝ × E in 𝓝 (0,x),
          f p = p.1 ^ (n + 1) * stripZ f (n + 1) p := by
        filter_upwards [hfn, hpr.eventually hz] with p hp hzp
        calc
          f p = p.1 ^ n * stripZ f n p := hp
          _ = p.1 ^ (n + 1) * quotient (stripZ f n) p := by
            rw [pow_succ, mul_assoc, quotient_mul (f := stripZ f n) p hzp]
      exact ⟨hq, hfactor, stripZ_value_of_factor (n + 1) hq hfactor⟩

end PrimePeriod

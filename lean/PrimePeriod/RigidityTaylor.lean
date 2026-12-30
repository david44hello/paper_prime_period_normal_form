-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Rigidity
public import PrimePeriod.Passage
public import PrimePeriod.IntervalMean

/-!
# Taylor expansion of real shooting solutions

The theorem `PrimePeriod.Rigidity.taylor_gap` proves the original `TaylorGap`.

* `Taylor.exp_comp` identifies actual Taylor substitution with the finite sum
  used by `Rigidity.jet`. The remainder vanishes to the required order.
* `Taylor.commute` and `Taylor.integral_iter` move amplitude derivatives past
  a spatial derivative and a parameter integral, respectively.
* `Taylor.global_solution` integrates the triangular coefficient equations
  on the whole line. `Taylor.extend` identifies their solution on the entire
  closed period with the Taylor series of the given boundary data.
* `Taylor.trace_action` translates the moving interval to prove joint
  analyticity. `Taylor.action_coeff` computes its coefficients at fixed phase.
-/

@[expose] public section
noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set PowerSeries intervalIntegral
open scoped Topology Interval

namespace Taylor

abbrev expand (f : ℝ → ℝ) : Series := Passage.Taylor.jet f

variable {f g : ℝ → ℝ} {n : ℕ}

theorem coef (f : ℝ → ℝ) (n : ℕ) :
    coeff n (expand f) = iteratedDeriv n f 0 / (n.factorial : ℝ) := by
  simp only [expand,Passage.Taylor.jet,Passage.tcoef,coeff_mk]

theorem deriv_eq (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℝ) * coeff n (expand f) := by
  rw [coef, mul_div_cancel₀ _ (by positivity)]

theorem exp_congr (he : f =ᶠ[𝓝 0] g) : expand f = expand g := by
  apply PowerSeries.ext
  intro n
  rw [coef,coef,he.iteratedDeriv_eq]

theorem exp_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    expand (fun t => f t + g t) = expand f + expand g := by
  apply PowerSeries.ext
  intro n
  rw [map_add,coef,coef,coef,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem exp_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    expand (fun t => f t - g t) = expand f - expand g := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,coef,coef,coef,iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem exp_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    expand (fun t => f t * g t) = expand f * expand g := Passage.Taylor.jet_mul hf hg

theorem exp_pow (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    expand (fun t => f t ^ k) = expand f ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using Passage.Taylor.jet_one
  | succ k ih =>
    simp only [pow_succ]
    rw [exp_mul (f := fun t => f t ^ k) (hf.pow k) hf, ih]

theorem exp_const (c : ℝ) : expand (fun _ => c) = C c := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coef, iteratedDeriv_const, coeff_C]

theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) :
    expand (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, expand (f i) := by
  apply PowerSeries.ext
  intro n
  simp only [map_sum,coef]
  rw [iteratedDeriv_fun_sum (fun i hi => (hf i hi).contDiffAt), Finset.sum_div]

theorem exp_id : expand (fun r => r) = X := by
  apply PowerSeries.ext
  intro n
  rw [coef, coeff_X]
  have h := iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := n) (m := 1)
  rw [show (fun x : ℝ => x ^ 1) = (fun x => x) by simp] at h
  rw [h]
  by_cases hn : n = 1 <;> simp [hn]

/-- Taylor substitution only needs the degree n polynomial. The discarded
analytic remainder is divisible by X^(n+1) in the series ring. -/
theorem exp_comp (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (h0 : g 0 = 0) :
    expand (fun r => f (g r)) = jet f (expand g) := by
  apply PowerSeries.ext
  intro n
  obtain ⟨R,hR,hE⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (n+1)
  let P := fun k : ℕ => fun r => (iteratedDeriv k f 0 / (k.factorial : ℝ)) * (g r)^k
  have ha (k : ℕ) : AnalyticAt ℝ (P k) 0 := analyticAt_const.mul (hg.pow k)
  have hb : AnalyticAt ℝ (fun r => R (g r)) 0 := hR.comp_of_eq hg h0
  have he : (fun r => f (g r)) =ᶠ[𝓝 0] (fun r =>
      (∑ k ∈ Finset.range (n+1), P k r) + (g r)^(n+1) * R (g r)) := by
    have hlim := hg.continuousAt.tendsto
    rw [h0] at hlim
    filter_upwards [hlim.eventually hE] with r hr
    rw [hr,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_eq_mul]
    unfold P
    ring
  have hx : X ∣ expand g := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply,coef]
    simp [h0]
  have hrem : X^(n+1) ∣ expand g ^ (n+1) * expand (fun r => R (g r)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _
  have hsum : AnalyticAt ℝ (fun r => ∑ k ∈ Finset.range (n+1), P k r) 0 :=
    Finset.analyticAt_fun_sum _ (fun i _ => ha i)
  rw [exp_congr he, exp_add hsum (show AnalyticAt ℝ (fun r => g r^(n+1)*R (g r)) 0 from
    (hg.pow _).mul hb), exp_mul (f := fun r => g r^(n+1)) (hg.pow _) hb, exp_pow hg,
    map_add, X_pow_dvd_iff.mp hrem n (by omega), add_zero, exp_sum _ P (fun i _ => ha i)]
  simp only [jet, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold P
  rw [exp_mul (f := fun _ => _) (g := fun t => g t ^ k) analyticAt_const (hg.pow k),
    exp_const,exp_pow hg,coeff_C_mul]


variable {b : ℝ → ℝ → ℝ} {r x : ℝ}

/-- Differentiating n times in amplitude commutes with one spatial derivative.
This applies at both ends of the closed period. -/
theorem commute (n : ℕ) (hb : AnalyticAt ℝ (Function.uncurry b) (r,x)) :
    HasDerivAt (fun t => iteratedDeriv n (fun s => b s t) r)
      (iteratedDeriv n (fun s => deriv (b s) x) r) x := by
  induction n generalizing b with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hb.curry_right.differentiableAt.hasDerivAt
  | succ n ih =>
    have h := ih (analytic_variation hb)
    have he : (fun s => deriv (variation b s) x) =ᶠ[𝓝 r]
        deriv (fun s => deriv (b s) x) := by
      filter_upwards [(continuous_id'.prodMk continuous_const).continuousAt.eventually
        hb.eventually_analyticAt] with t ht
      exact (mixed (b := b) (x := t) (y := x) ht).deriv
    rw [he.iteratedDeriv_eq n] at h
    simp only [iteratedDeriv_succ']
    exact h

theorem coef_deriv (hb : AnalyticAt ℝ (Function.uncurry b) (r,x)) (hr : r = 0)
    (n : ℕ) (g : ℝ → ℝ) (he : (fun s => deriv (b s) x) =ᶠ[𝓝 0] g) :
    HasDerivAt (fun t => coeff n (expand (fun s => b s t))) (coeff n (expand g)) x := by
  subst r
  have h := (commute n hb).div_const (n.factorial : ℝ)
  rw [he.iteratedDeriv_eq n] at h
  simp only [coef]
  exact h

theorem near_segment {a d : ℝ}
    (hb : ∀ t ∈ uIcc a d, AnalyticAt ℝ (Function.uncurry b) (r,t)) :
    ∀ᶠ s in 𝓝 r, ∀ t ∈ uIcc a d, AnalyticAt ℝ (Function.uncurry b) (s,t) :=
  isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
    (hb t ht).eventually_analyticAt

/-- The derivative of the parameter integral is locally the integral of the
partial derivative. Compactness of a closed rectangle supplies the majorant. -/
theorem integral_partial {a d : ℝ}
    (hb : ∀ t ∈ uIcc a d, AnalyticAt ℝ (Function.uncurry b) (r,t)) :
    HasDerivAt (fun s => ∫ t in a..d, b s t)
      (∫ t in a..d, variation b r t) r := by
  obtain ⟨l,u,hl,hu⟩ := (near_segment hb).exists_Ioo_subset
  obtain ⟨l',hl₁,hl₂⟩ := exists_between hl.1
  obtain ⟨u',hu₁,hu₂⟩ := exists_between hl.2
  have ha (s : ℝ) (hs : s ∈ Icc l' u') (t : ℝ) (ht : t ∈ uIcc a d) :
      AnalyticAt ℝ (Function.uncurry b) (s,t) :=
    hu (show s ∈ Ioo l u from ⟨hl₁.trans_le hs.1,hs.2.trans_lt hu₂⟩) t ht
  have hc : ContinuousOn (Function.uncurry (variation b)) (Icc l' u' ×ˢ uIcc a d) :=
    fun z hz => (analytic_variation (ha z.1 hz.1 z.2 hz.2)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have hr : Icc l' u' ∈ 𝓝 r := Icc_mem_nhds hl₂ hu₁
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := a) (b := d) (F := b) (F' := variation b)
    (bound := fun _ => K) hr
  refine (H ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hr] with s hs
    have hcon : ContinuousOn (b s) (uIcc a d) :=
      fun t ht => (ha s hs t ht).curry_right.continuousAt.continuousWithinAt
    exact (hcon.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · have hcon : ContinuousOn (b r) (uIcc a d) :=
      fun t ht => (hb t ht).curry_right.continuousAt.continuousWithinAt
    exact hcon.intervalIntegrable
  · have hcon : ContinuousOn (variation b r) (uIcc a d) :=
      fun t ht => (analytic_variation (hb t ht)).curry_right.continuousAt.continuousWithinAt
    exact (hcon.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht s hs => hK (s,t) ⟨hs,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t ht s hs =>
      (ha s hs t (uIoc_subset_uIcc ht)).curry_left.differentiableAt.hasDerivAt

theorem integral_iter {a d : ℝ}
    (hb : ∀ t ∈ uIcc a d, AnalyticAt ℝ (Function.uncurry b) (r,t)) (n : ℕ) :
    iteratedDeriv n (fun s => ∫ t in a..d, b s t) r =
      ∫ t in a..d, iteratedDeriv n (fun s => b s t) r := by
  induction n generalizing b with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have he : deriv (fun s => ∫ t in a..d, b s t) =ᶠ[𝓝 r]
        (fun s => ∫ t in a..d, variation b s t) :=
      (near_segment hb).mono fun _ ht => (integral_partial ht).deriv
    simp only [iteratedDeriv_succ']
    rw [he.iteratedDeriv_eq]
    exact ih (b := variation b) (fun t ht => analytic_variation (hb t ht))


section Coefficients

variable {A B C : ℝ → ℝ} {T μ : ℝ}

def Joint (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, AnalyticAt ℝ (Function.uncurry f) (x,0)

theorem Joint.fiber {F : ℝ → ℝ → ℝ} (h : Joint F) (x : ℝ) : AnalyticAt ℝ (F x) 0 :=
  (h x).curry_right

theorem mass (h : Data A C B T μ) : Joint (invMass A) := by
  intro x
  have hp : AnalyticAt ℝ (fun z : ℝ × ℝ => A (z.1 + z.2)) (x,0) :=
    (h.regA _ trivial).comp (analyticAt_fst.add analyticAt_snd)
  exact hp.inv (h.positive _).ne'

theorem driftA (h : Data A C B T μ) : Joint (drift C μ) := by
  intro x
  have hc : AnalyticAt ℝ (fun z : ℝ × ℝ => C (z.1 + z.2)) (x,0) :=
    (h.regC _ trivial).comp (analyticAt_fst.add analyticAt_snd)
  exact (analyticAt_const.mul analyticAt_snd).rexp.mul hc

theorem quadA (h : Data A C B T μ) : Joint (quad A) := by
  intro x
  have ha : AnalyticAt ℝ (fun z : ℝ × ℝ => A (z.1 + z.2)) (x,0) :=
    (h.regA _ trivial).comp (analyticAt_fst.add analyticAt_snd)
  have ha' : AnalyticAt ℝ (fun z : ℝ × ℝ => deriv A (z.1 + z.2)) (x,0) :=
    (h.regA _ trivial).deriv.comp (analyticAt_fst.add analyticAt_snd)
  exact ha'.div (analyticAt_const.mul (ha.pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (h.positive _).ne'))

theorem linearA (h : Data A C B T μ) : Joint (linear C μ) := by
  intro x
  have hc : AnalyticAt ℝ (fun z : ℝ × ℝ => C (z.1 + z.2)) (x,0) :=
    (h.regC _ trivial).comp (analyticAt_fst.add analyticAt_snd)
  have hc' : AnalyticAt ℝ (fun z : ℝ × ℝ => deriv C (z.1 + z.2)) (x,0) :=
    (h.regC _ trivial).deriv.comp (analyticAt_fst.add analyticAt_snd)
  exact (analyticAt_const.mul analyticAt_snd).rexp.mul (hc'.add (analyticAt_const.mul hc))

theorem sourceA (h : Data A C B T μ) : Joint (source B μ) := by
  intro x
  have hb : AnalyticAt ℝ (fun z : ℝ × ℝ => B (z.1 + z.2)) (x,0) :=
    (h.regB _ trivial).comp (analyticAt_fst.add analyticAt_snd)
  have hb' : AnalyticAt ℝ (fun z : ℝ × ℝ => deriv B (z.1 + z.2)) (x,0) :=
    (h.regB _ trivial).deriv.comp (analyticAt_fst.add analyticAt_snd)
  exact ((analyticAt_const.mul analyticAt_snd).rexp.mul
    (hb'.add (analyticAt_const.mul hb))).div analyticAt_const (by norm_num)

theorem potA (h : Data A C B T μ) (x : ℝ) : AnalyticAt ℝ (pot B μ x) 0 := by
  have hb : AnalyticAt ℝ (fun z : ℝ => B (x+z)) 0 :=
    (h.regB _ trivial).comp (analyticAt_const.add analyticAt_id)
  exact (analyticAt_const.mul analyticAt_id).rexp.mul hb

variable {u z : ℝ → ℝ}

theorem exp_speed (h : Data A C B T μ) (x : ℝ) (hu : AnalyticAt ℝ u 0)
    (hz : AnalyticAt ℝ z 0) (h0 : u 0 = 0) :
    expand (fun r => r * (invMass A x (u r) * z r + drift C μ x (u r))) =
      X * speed A C μ x (expand u) (expand z) := by
  have ha := (mass h).fiber x
  have hc := (driftA h).fiber x
  have ha' : AnalyticAt ℝ (fun r => invMass A x (u r)) 0 := ha.comp_of_eq hu h0
  have hc' : AnalyticAt ℝ (fun r => drift C μ x (u r)) 0 := hc.comp_of_eq hu h0
  have hp : AnalyticAt ℝ (fun r => invMass A x (u r) * z r) 0 := ha'.mul hz
  rw [exp_mul (f := fun r => r) (g := fun r => invMass A x (u r) * z r + drift C μ x (u r))
    analyticAt_id (hp.add hc'),exp_id,exp_add hp hc',exp_mul ha' hz,exp_comp ha hu h0,
    exp_comp hc hu h0]
  rfl

theorem exp_force (h : Data A C B T μ) (x : ℝ) (hu : AnalyticAt ℝ u 0)
    (hz : AnalyticAt ℝ z 0) (h0 : u 0 = 0) :
    expand (fun r => r * (quad A x (u r) * z r ^ 2 - linear C μ x (u r) * z r -
      source B μ x (u r))) = X * force A C B μ x (expand u) (expand z) := by
  have ha := (quadA h).fiber x
  have hc := (linearA h).fiber x
  have hb := (sourceA h).fiber x
  have ha' : AnalyticAt ℝ (fun r => quad A x (u r)) 0 := ha.comp_of_eq hu h0
  have hc' : AnalyticAt ℝ (fun r => linear C μ x (u r)) 0 := hc.comp_of_eq hu h0
  have hb' : AnalyticAt ℝ (fun r => source B μ x (u r)) 0 := hb.comp_of_eq hu h0
  have hz' : AnalyticAt ℝ (fun r => z r ^ 2) 0 := hz.pow 2
  have hp : AnalyticAt ℝ (fun r => quad A x (u r) * z r ^ 2) 0 := ha'.mul hz'
  have hq : AnalyticAt ℝ (fun r => linear C μ x (u r) * z r) 0 := hc'.mul hz
  have ht : AnalyticAt ℝ (fun r => quad A x (u r) * z r ^ 2 - linear C μ x (u r) * z r) 0 :=
    hp.sub hq
  rw [exp_mul (f := fun r => r) (g := fun r =>
    quad A x (u r) * z r ^ 2 - linear C μ x (u r) * z r - source B μ x (u r))
    analyticAt_id (ht.sub hb'),exp_id,exp_sub ht hb',exp_sub hp hq,exp_mul ha' hz',
    exp_mul hc' hz,exp_pow hz,exp_comp ha hu h0,exp_comp hc hu h0,exp_comp hb hu h0]
  rfl

theorem exp_value (h : Data A C B T μ) (x : ℝ) (hu : AnalyticAt ℝ u 0)
    (hz : AnalyticAt ℝ z 0) (h0 : u 0 = 0) :
    expand (fun r => pot B μ x (u r) - invMass A x (u r) * z r ^ 2) =
      value A B μ x (expand u) (expand z) := by
  have ha := (mass h).fiber x
  have hb := potA h x
  have ha' : AnalyticAt ℝ (fun r => invMass A x (u r)) 0 := ha.comp_of_eq hu h0
  have hb' : AnalyticAt ℝ (fun r => pot B μ x (u r)) 0 := hb.comp_of_eq hu h0
  have hz' : AnalyticAt ℝ (fun r => z r ^ 2) 0 := hz.pow 2
  have hp : AnalyticAt ℝ (fun r => invMass A x (u r) * z r ^ 2) 0 := ha'.mul hz'
  rw [exp_sub hb' hp,exp_mul ha' hz',exp_pow hz,exp_comp ha hu h0,exp_comp hb hu h0]
  rfl

end Coefficients


section Continuation

/-- Continuous coefficient functions, with no convergence assumption in r. -/
def RegularSeries (u : ℝ → Series) := ∀ n, Continuous (fun x => coeff n (u x))

variable {u v : ℝ → Series}

theorem RegularSeries.add (hu : RegularSeries u) (hv : RegularSeries v) :
    RegularSeries (fun x => u x + v x) := by
  intro n
  simp only [map_add]
  exact (hu n).add (hv n)

theorem RegularSeries.sub (hu : RegularSeries u) (hv : RegularSeries v) :
    RegularSeries (fun x => u x - v x) := by
  intro n
  simp only [map_sub]
  exact (hu n).sub (hv n)

theorem RegularSeries.mul (hu : RegularSeries u) (hv : RegularSeries v) :
    RegularSeries (fun x => u x * v x) := by
  intro n
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun p _ => (hu p.1).mul (hv p.2)

theorem RegularSeries.pow (hu : RegularSeries u) (k : ℕ) :
    RegularSeries (fun x => u x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact fun _ => continuous_const
  | succ k ih => simp only [pow_succ]; exact ih.mul hu

theorem RegularSeries.substitute (hu : RegularSeries u) {F : ℝ → ℝ → ℝ} (hf : Joint F) :
    RegularSeries (fun x => jet (F x) (u x)) := by
  intro n
  simp only [jet,coeff_mk]
  apply continuous_finsetSum
  intro k _
  have ht : Continuous (fun x => iteratedDeriv k (F x) 0 / (k.factorial : ℝ)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Passage.Taylor.analytic_coef (hf x) k).continuousAt
  exact ht.mul (hu.pow k n)

variable {A C B : ℝ → ℝ} {T μ y : ℝ}

theorem regSpeed (h : Data A C B T μ) (hu : RegularSeries u) (hv : RegularSeries v) :
    RegularSeries (fun x => X * speed A C μ x (u x) (v x)) :=
  RegularSeries.mul (u := fun _ => X) (fun _ => continuous_const)
    (((hu.substitute (mass h)).mul hv).add (hu.substitute (driftA h)))

theorem regForce (h : Data A C B T μ) (hu : RegularSeries u) (hv : RegularSeries v) :
    RegularSeries (fun x => X * force A C B μ x (u x) (v x)) :=
  RegularSeries.mul (u := fun _ => X) (fun _ => continuous_const)
    ((((hu.substitute (quadA h)).mul (hv.pow 2)).sub
      ((hu.substitute (linearA h)).mul hv)).sub (hu.substitute (sourceA h)))

/-- On each right side of the scaled system, the n-th coefficient depends
only on coefficients of order strictly less than n. -/
theorem rhs_congr {a b c d : Series} (n : ℕ) (ha : ∀ k < n, coeff k a = coeff k b)
    (hc : ∀ k < n, coeff k c = coeff k d) (A C B : ℝ → ℝ) (μ x : ℝ) :
    coeff n (X * speed A C μ x a c) = coeff n (X * speed A C μ x b d) ∧
    coeff n (X * force A C B μ x a c) = coeff n (X * force A C B μ x b d) := by
  cases n with
  | zero => simp only [coeff_zero_X_mul,and_self]
  | succ n =>
    have hu : Agree n a b := fun k hk => ha k (by omega)
    have hz : Agree n c d := fun k hk => hc k (by omega)
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul]
    refine ⟨?_,force_eq hu hz A C B μ x⟩
    exact sub_eq_zero.mp (by rw [speed_diff hu (fun k hk => hc k (by omega)),
      hz n le_rfl,sub_self,mul_zero])

/-- A triangular recurrence has a simultaneous fixed point. -/
def recur {E : Type} [Inhabited E] (F : (ℕ → E) → ℕ → E) (n : ℕ) : E :=
  F (fun k => if _h : k < n then recur F k else default) n
termination_by n

theorem recur_eq {E : Type} [Inhabited E] (F : (ℕ → E) → ℕ → E)
    (h : ∀ n u v, (∀ k < n, u k = v k) → F u n = F v n) (n : ℕ) :
    recur F n = F (recur F) n := by
  rw [recur]
  exact h _ _ _ fun k hk => dite_eq_left hk

abbrev Entry := ContinuousMap ℝ ℝ × ContinuousMap ℝ ℝ
abbrev Table := ℕ → Entry

def positions (s : Table) (x : ℝ) : Series := PowerSeries.mk fun n => (s n).1 x
def momenta (s : Table) (x : ℝ) : Series := PowerSeries.mk fun n => (s n).2 x

theorem regU (s : Table) : RegularSeries (positions s) := by
  intro n
  simp only [positions,coeff_mk]
  exact (s n).1.continuous

theorem regZ (s : Table) : RegularSeries (momenta s) := by
  intro n
  simp only [momenta,coeff_mk]
  exact (s n).2.continuous

def primitive (y c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : ContinuousMap ℝ ℝ :=
  ⟨fun x => c + ∫ t in y..x, g t, continuous_iff_continuousAt.mpr fun _ =>
    ((integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _).continuousAt⟩

theorem primD (y c : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
    HasDerivAt (primitive y c g hg) (g x) x :=
  (integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _)
    hg.continuousAt).const_add c

def next (h : Data A C B T μ) (y : ℝ) (p : Series) (s : Table) (n : ℕ) : Entry :=
  (primitive y 0 _ (regSpeed h (regU s) (regZ s) n),
   primitive y (coeff n p) _ (regForce h (regU s) (regZ s) n))

theorem next_lower (h : Data A C B T μ) (y : ℝ) (p : Series) (n : ℕ) (s t : Table)
    (he : ∀ k < n, s k = t k) : next h y p s n = next h y p t n := by
  have eq (x : ℝ) := rhs_congr (a := positions s x) (b := positions t x)
    (c := momenta s x) (d := momenta t x) n
    (fun k hk => by simp only [positions,coeff_mk,he k hk])
    (fun k hk => by simp only [momenta,coeff_mk,he k hk]) A C B μ x
  have hu := funext fun x => (eq x).1
  have hz := funext fun x => (eq x).2
  ext x <;> simp only [next,primitive,ContinuousMap.coe_mk,hu,hz]

/-- The full-line system, initially without a second endpoint condition. -/
structure System (A C B : ℝ → ℝ) (μ : ℝ) (u z : ℝ → Series) : Prop where
  du : ∀ n x, HasDerivAt (fun t => coeff n (u t))
    (coeff n (X * speed A C μ x (u x) (z x))) x
  dz : ∀ n x, HasDerivAt (fun t => coeff n (z t))
    (coeff n (X * force A C B μ x (u x) (z x))) x

/-- Global continuation of formal initial data by integration order by order. -/
theorem global_solution (h : Data A C B T μ) (y : ℝ) (p : Series) :
    ∃ u z : ℝ → Series, System A C B μ u z ∧ u y = 0 ∧ z y = p ∧
      ∀ t, coeff 0 (u t) = 0 := by
  let s := recur (next h y p)
  have he (n : ℕ) : s n = next h y p s n :=
    recur_eq _ (next_lower h y p) n
  have hu (n : ℕ) : (fun x => coeff n (positions s x)) =
      primitive y 0 _ (regSpeed h (regU s) (regZ s) n) := by
    simp only [positions,coeff_mk]
    exact congrArg (fun e : Entry => ⇑e.1) (he n)
  have hz (n : ℕ) : (fun x => coeff n (momenta s x)) =
      primitive y (coeff n p) _ (regForce h (regU s) (regZ s) n) := by
    simp only [momenta,coeff_mk]
    exact congrArg (fun e : Entry => ⇑e.2) (he n)
  refine ⟨positions s,momenta s,⟨?_,?_⟩,?_,?_,?_⟩
  · intro n x
    rw [hu]
    exact primD _ _ _ _ _
  · intro n x
    rw [hz]
    exact primD _ _ _ _ _
  · apply PowerSeries.ext
    intro n
    simpa only [primitive,ContinuousMap.coe_mk,integral_same,add_zero,map_zero] using congrFun (hu n) y
  · apply PowerSeries.ext
    intro n
    simpa only [primitive,ContinuousMap.coe_mk,integral_same,add_zero] using congrFun (hz n) y
  · intro t
    simpa only [primitive,ContinuousMap.coe_mk,coeff_zero_X_mul,integral_zero,add_zero]
      using congrFun (hu 0) t

end Continuation


section Matching

variable {A C B : ℝ → ℝ} {T μ y : ℝ}

theorem eq_on {f g d : ℝ → ℝ} (he : f y = g y)
    (hf : ∀ t ∈ Icc y (y+T), HasDerivAt f (d t) t)
    (hg : ∀ t ∈ Icc y (y+T), HasDerivAt g (d t) t) (x : ℝ) (hx : x ∈ Icc y (y+T)) :
    f x = g x := by
  have hd (t : ℝ) (ht : t ∈ uIcc y x) : HasDerivAt (fun r => f r - g r) 0 t := by
    rw [uIcc_of_le hx.1] at ht
    have ht' : t ∈ Icc y (y+T) := ⟨ht.1,ht.2.trans hx.2⟩
    exact ((hf t ht').fun_sub (hg t ht')).congr_deriv (sub_self _)
  have hi := integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
  simpa [he,sub_eq_zero] using hi.symm

/-- Local coefficient equations suffice for agreement on the full segment. -/
theorem System.agreesOn {u z U Z : ℝ → Series} (h : System A C B μ u z)
    (hu : u y = U y) (hz : z y = Z y)
    (du : ∀ n t, t ∈ Icc y (y+T) → HasDerivAt (fun s => coeff n (U s))
      (coeff n (X * speed A C μ t (U t) (Z t))) t)
    (dz : ∀ n t, t ∈ Icc y (y+T) → HasDerivAt (fun s => coeff n (Z s))
      (coeff n (X * force A C B μ t (U t) (Z t))) t) :
    ∀ x ∈ Icc y (y+T), u x = U x ∧ z x = Z x := by
  have he (n : ℕ) : ∀ x ∈ Icc y (y+T),
      coeff n (u x) = coeff n (U x) ∧ coeff n (z x) = coeff n (Z x) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      have hd (t : ℝ) (ht : t ∈ Icc y (y+T)) :=
        rhs_congr n (fun k hk => (ih k hk t ht).1) (fun k hk => (ih k hk t ht).2) A C B μ t
      constructor
      · exact eq_on (congrArg (coeff n) hu) (fun t _ => h.du n t)
          (fun t ht => (du n t ht).congr_deriv (hd t ht).1.symm) x hx
      · exact eq_on (congrArg (coeff n) hz) (fun t _ => h.dz n t)
          (fun t ht => (dz n t ht).congr_deriv (hd t ht).2.symm) x hx
  exact fun x hx => ⟨PowerSeries.ext fun n => (he n x hx).1,PowerSeries.ext fun n => (he n x hx).2⟩

variable (s : Boundary A C B T μ)

def U (y x : ℝ) := expand (fun r => s.u y r x)
def Z (y x : ℝ) := expand (fun r => s.z y r x)

theorem small : (0:ℝ) ∈ Ioo (-s.δ) s.δ := ⟨neg_neg_of_pos s.pos,s.pos⟩

theorem augU (y x : ℝ) (hx : x ∈ Icc y (y+T)) :
    AnalyticAt ℝ (Function.uncurry (s.u y)) (0,x) :=
  (s.regU y 0 x (small s) hx).curry_right

theorem augZ (y x : ℝ) (hx : x ∈ Icc y (y+T)) :
    AnalyticAt ℝ (Function.uncurry (s.z y)) (0,x) :=
  (s.regZ y 0 x (small s) hx).curry_right

theorem du_local (h : Data A C B T μ) (y : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc y (y+T)) :
    HasDerivAt (fun x => coeff n (U s y x))
      (coeff n (X * speed A C μ t (U s y t) (Z s y t))) t := by
  have hu : AnalyticAt ℝ (fun r => s.u y r t) 0 := (augU s y t ht).curry_left
  have hz : AnalyticAt ℝ (fun r => s.z y r t) 0 := (augZ s y t ht).curry_left
  unfold U Z
  rw [← exp_speed h t hu hz (s.base y t)]
  apply coef_deriv (augU s y t ht) rfl
  filter_upwards [isOpen_Ioo.mem_nhds (small s)] with r hr
  exact (s.du y r t hr ht).deriv

theorem dz_local (h : Data A C B T μ) (y : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc y (y+T)) :
    HasDerivAt (fun x => coeff n (Z s y x))
      (coeff n (X * force A C B μ t (U s y t) (Z s y t))) t := by
  have hu : AnalyticAt ℝ (fun r => s.u y r t) 0 := (augU s y t ht).curry_left
  have hz : AnalyticAt ℝ (fun r => s.z y r t) 0 := (augZ s y t ht).curry_left
  unfold U Z
  rw [← exp_force h t hu hz (s.base y t)]
  apply coef_deriv (augZ s y t ht) rfl
  filter_upwards [isOpen_Ioo.mem_nhds (small s)] with r hr
  exact (s.dz y r t hr ht).deriv

theorem anchors (y : ℝ) : U s y y = 0 ∧ U s y (y+T) = 0 := by
  have he : ∀ᶠ r in 𝓝 (0:ℝ), s.u y r y = 0 ∧ s.u y r (y+T) = 0 :=
    by filter_upwards [isOpen_Ioo.mem_nhds (small s)] with r hr; exact s.ends y r hr
  have h0 : expand (fun _ => 0) = 0 := (exp_const 0).trans (map_zero _)
  exact ⟨(exp_congr (he.mono fun _ hr => hr.1)).trans h0,
    (exp_congr (he.mono fun _ hr => hr.2)).trans h0⟩

/-- The two endpoints of the actual shooting solution anchor the full-line
formal solution. No series convergence outside the segment is needed. -/
theorem extend (h : Data A C B T μ) (y : ℝ) :
    ∃ p : Shot A C B T μ y, ∀ x ∈ Icc y (y+T), p.u x = U s y x ∧ p.z x = Z s y x := by
  obtain ⟨u,z,hs,hu,hz,h0⟩ := global_solution h y (Z s y y)
  obtain ⟨hl,hr⟩ := anchors s y
  have hm := hs.agreesOn (hu.trans hl.symm) hz (du_local s h y) (dz_local s h y)
  have hx := hm (y+T) ⟨le_add_of_nonneg_right h.period.le,le_rfl⟩
  exact ⟨⟨u,z,h0,hu,hx.1.trans hr,hs.du,hs.dz⟩,hm⟩

end Matching


section Observables

variable {A C B : ℝ → ℝ} {T μ : ℝ} (s : Boundary A C B T μ)

/-- The density of the rescaled action. -/
def cost (y r t : ℝ) := pot B μ t (s.u y r t) - invMass A t (s.u y r t) * s.z y r t ^ 2

theorem cost_analytic (h : Data A C B T μ) (y r t : ℝ)
    (hr : r ∈ Ioo (-s.δ) s.δ) (ht : t ∈ Icc y (y+T)) :
    AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => cost s w.1 w.2.1 w.2.2) (y,r,t) := by
  have hu := s.regU y r t hr ht
  have hz := s.regZ y r t hr ht
  have hx : AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.2) (y,r,t) :=
    analyticAt_snd.comp analyticAt_snd
  have hg := hx.add hu
  have ha := (h.regA _ trivial).comp hg
  have hb := (h.regB _ trivial).comp hg
  have hw := ((analyticAt_const (v := 2*μ)).mul hu).rexp
  exact (hw.mul hb).sub ((ha.inv (h.positive _).ne').mul (hz.pow 2))

theorem trace_of_joint {F : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf : ∀ y r, r ∈ Ioo (-δ) δ → AnalyticAt ℝ (Function.uncurry F) (y,r)) :
    Trace δ F :=
  ⟨fun y r hr => (hf y r hr).curry_right,fun r hr =>
    continuous_iff_continuousAt.mpr fun y => (hf y r hr).curry_left.continuousAt⟩

theorem trace_residual (h : Data A C B T μ) : Trace s.δ (residual s.z T) := by
  apply trace_of_joint
  intro y r hr
  have hy := le_add_of_nonneg_right (a := y) h.period.le
  have h₁ := s.regZ y r (y+T) hr ⟨hy,le_rfl⟩
  have h₂ := s.regZ y r y hr ⟨le_rfl,hy⟩
  have h₃ : AnalyticAt ℝ (fun t : ℝ × ℝ => (t.1,t.2,t.1+T)) (y,r) :=
    analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_fst.add analyticAt_const))
  have h₄ : AnalyticAt ℝ (fun t : ℝ × ℝ => (t.1,t.2,t.1)) (y,r) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_fst)
  exact (h₁.comp (f := fun t : ℝ × ℝ => (t.1,t.2,t.1+T)) (x := (y,r)) h₃).sub
    (h₂.comp (f := fun t : ℝ × ℝ => (t.1,t.2,t.1)) (x := (y,r)) h₄)

/-- Translate the interval before taking joint analytic dependence on phase
and amplitude. No identification across the ends of two different shots is used. -/
theorem trace_action (h : Data A C B T μ) :
    Trace s.δ (realValue A B μ T s.u s.z) := by
  apply trace_of_joint
  intro y r hr
  let g := fun w : (ℝ × ℝ) × ℝ => cost s w.1.1 w.1.2 (w.2+w.1.1)
  have hg (t : ℝ) (ht : t ∈ uIcc 0 T) : AnalyticAt ℝ g ((y,r),t) := by
    rw [uIcc_of_le h.period.le] at ht
    have hcost := cost_analytic s h y r (t+y) hr
      (show t+y ∈ Icc y (y+T) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let j := fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.1.2,w.2+w.1.1)
    have hj : AnalyticAt ℝ j ((y,r),t) :=
      (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod
          (analyticAt_snd.add (analyticAt_fst.comp analyticAt_fst)))
    exact hcost.comp (f := j) (x := ((y,r),t)) hj
  apply (PrimePeriod.analyticAt_integral_fixed hg).congr
  filter_upwards with w
  change (∫ t in (0:ℝ)..T, cost s w.1 w.2 (t+w.1)) =
    ∫ t in w.1..w.1+T, cost s w.1 w.2 t
  rw [integral_comp_add_right,zero_add,add_comm T]

theorem mismatch_coeff (h : Data A C B T μ) (y : ℝ) (p : Shot A C B T μ y)
    (hp : ∀ t ∈ Icc y (y+T), p.u t = U s y t ∧ p.z t = Z s y t) (n : ℕ) :
    iteratedDeriv n (residual s.z T y) 0 = (n.factorial : ℝ) *
      (coeff n (p.z (y+T)) - coeff n (p.z y)) := by
  have hy := le_add_of_nonneg_right (a := y) h.period.le
  have h₁ : AnalyticAt ℝ (fun r => s.z y r (y+T)) 0 := (augZ s y _ ⟨hy,le_rfl⟩).curry_left
  have h₂ : AnalyticAt ℝ (fun r => s.z y r y) 0 := (augZ s y _ ⟨le_rfl,hy⟩).curry_left
  rw [(hp _ ⟨hy,le_rfl⟩).2,(hp _ ⟨le_rfl,hy⟩).2,deriv_eq]
  unfold Z residual
  rw [exp_sub h₁ h₂,map_sub]

theorem action_coeff (h : Data A C B T μ) (y : ℝ) (p : Shot A C B T μ y)
    (hp : ∀ t ∈ Icc y (y+T), p.u t = U s y t ∧ p.z t = Z s y t) (n : ℕ) :
    iteratedDeriv n (realValue A B μ T s.u s.z y) 0 = (n.factorial : ℝ) *
      ∫ t in y..y+T, coeff n (value A B μ t (p.u t) (p.z t)) := by
  have hr : uIcc y (y+T) = Icc y (y+T) := uIcc_of_le (le_add_of_nonneg_right h.period.le)
  have hd (t : ℝ) (ht : t ∈ uIcc y (y+T)) :
      AnalyticAt ℝ (Function.uncurry (cost s y)) (0,t) :=
    (cost_analytic s h y 0 t (small s) (hr ▸ ht)).curry_right
  change iteratedDeriv n (fun r => ∫ t in y..y+T, cost s y r t) 0 = _
  rw [integral_iter hd, ← integral_const_mul]
  apply integral_congr
  intro t ht
  rw [hr] at ht
  obtain ⟨hu,hz⟩ := hp t ht
  have h₁ : AnalyticAt ℝ (fun r => s.u y r t) 0 := (augU s y t ht).curry_left
  have h₂ : AnalyticAt ℝ (fun r => s.z y r t) 0 := (augZ s y t ht).curry_left
  dsimp only
  rw [hu,hz,deriv_eq]
  unfold U Z cost
  rw [exp_value h t h₁ h₂ (s.base y t)]

end Observables

end Taylor


/-- The analytic boundary solution supplies a single global formal shot at
every phase, with all four Taylor identities and both analytic traces. -/
theorem taylor_gap : TaylorGap := by
  intro A C B T μ h s
  choose p hp using Taylor.extend s h
  refine ⟨⟨s.δ,s.pos,s.u,s.z,s.regU,s.regZ,s.shiftU,s.shiftZ,s.ends,s.du,s.dz,p,
    ?_,?_,Taylor.trace_residual s h,Taylor.trace_action s h,
    fun y => Taylor.mismatch_coeff s h y (p y) (hp y),
    fun y => Taylor.action_coeff s h y (p y) (hp y)⟩,rfl,rfl,rfl⟩
  · intro y x hx n
    rw [(hp y x hx).1]
    exact Taylor.deriv_eq _ _
  · intro y x hx n
    rw [(hp y x hx).2]
    exact Taylor.deriv_eq _ _

theorem shooting_of_initial_flow (hi : InitialFlowGap) : ShootingGap :=
  shooting hi taylor_gap

theorem proposition21_of_initial_flow (cross : PrimePeriod.Crossing.Lemma31)
    (hi : InitialFlowGap) (hb : StraighteningGap) (hc : ReturnMapGap)
    (hf : FieldGap) (hj : CornerGap) (hr : RiseGap) (hs : SideGap) (hq : StrictGap) :
    Proposition21 :=
  proposition21_of_return_map cross (shooting_of_initial_flow hi) hb hc hf hj hr hs hq

end PrimePeriod.Rigidity

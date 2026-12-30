-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityVariation

@[expose] public section

noncomputable section
namespace PrimePeriod.Rigidity

open Filter Set Real PrimePeriod.Crossing
open scoped Topology NNReal

variable {μ T : ℝ} {H D : ℝ → ℝ} {N d j : ℕ}

/-- Logarithmic height t = log R. The paper's W(R) is size N t. -/
def rate (N : ℕ) : ℝ := ((N:ℝ)-1)/(2*N)
def size (N : ℕ) (t : ℝ) := if N = 1 then t else exp (rate N * t)

theorem rate_pos (hN : 1 < N) : 0 < rate N := by
  have h : (1:ℝ) < N := by exact_mod_cast hN
  exact div_pos (sub_pos.mpr h) (by positivity)

theorem rate_lt (hN : 0 < N) : rate N < 1 := by
  have h : (0:ℝ) < N := by exact_mod_cast hN
  rw [rate, div_lt_iff₀ (by positivity)]
  linarith

theorem size_top (hN : 0 < N) : Tendsto (size N) atTop atTop := by
  by_cases he : N = 1
  · subst N
    exact tendsto_id
  · unfold size
    simp only [ite_eq_right he]
    exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (rate_pos (by omega)))

theorem size_small (hN : 0 < N) :
    Tendsto (fun t => size N t / exp t) atTop (nhds 0) := by
  by_cases he : N = 1
  · simpa [size, he, Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  · have hn := (sub_neg.mpr (rate_lt hN))
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
    simpa [size, he, Function.comp_def, sub_mul, Real.exp_sub] using h

/-- The upper bound obtained by a short rise and a stay at a. -/
def RiseEstimate (μ T : ℝ) (H D : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ a, D a < 0 →
    ∃ v, Loop T v ∧ action μ T H D v ≤
      K * (exp t ^ 2 * H a + size N t) + c * exp t * D a

theorem offset_estimate (hN : 0 < N) (hb : LowerBound μ T H D)
    (hr : RiseEstimate μ T H D N) (hn : ∀ x, 0 ≤ H x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ a,
      exp t * (-D a) ≤ K * (exp t ^ 2 * H a + size N t) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨K,c,hK,hc,hr⟩ := hr
  refine ⟨(K+1)/c, by positivity, ?_⟩
  filter_upwards [hr, (size_top hN).eventually (eventually_ge_atTop |b|)] with t ht hs a
  have ha := mul_nonneg (sq_nonneg (exp t)) (hn a)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  by_cases hd : D a < 0
  · obtain ⟨v,hv,hl⟩ := ht a hd
    linarith [hb v hv, neg_le_abs b]
  · have hsz : 0 ≤ size N t := (abs_nonneg _).trans hs
    have hl := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos t).le (neg_nonpos.mpr (not_lt.mp hd))) hc.le
    exact hl.trans (mul_nonneg (by positivity) (add_nonneg ha hsz))

theorem offset_nonneg (hN : 0 < N) (hb : LowerBound μ T H D)
    (hr : RiseEstimate μ T H D N) (hn : ∀ x, 0 ≤ H x) (a : ℝ) (ha : H a = 0) :
    0 ≤ D a := by
  obtain ⟨K,_,hk⟩ := offset_estimate hN hb hr hn
  have hlim := (size_small hN).const_mul K
  have he : -D a ≤ K * 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hk] with t ht
    rw [← mul_div_assoc, le_div_iff₀ (exp_pos t), mul_comm]
    simpa only [ha, mul_zero, zero_add] using ht a
  linarith

/-- The comparison on a side where D is negative. The variable s is minus
the logarithm of distance to the zero, up to an additive constant. -/
def Side (H D : ℝ → ℝ) (d j : ℕ) : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ s : ℝ in atTop, ∃ y,
    H y ≤ K * exp (-2*d*s) ∧ c * exp (-(j:ℝ)*s) ≤ -D y

/-- A finite collection of negative sides with j < d. Outside their
neighborhoods D⁻/√H is bounded. -/
def SideCover (H D : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ (S : Finset (ℕ × ℕ)) (K : ℝ), 0 < K ∧
    (∀ p ∈ S, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ N ∧ Side H D p.1 p.2) ∧
    ∀ y, -D y ≤ K * Real.sqrt (H y) ∨
      ∃ p ∈ S, ∃ s : ℝ, -D y ≤ K * exp (-(p.2:ℝ)*s) ∧
        exp (-(p.1:ℝ)*s) ≤ K * Real.sqrt (H y)

def cut (N d : ℕ) := (1-rate N/2) / (d:ℝ)

theorem cut_pos (hN : 0 < N) (hd : 0 < d) : 0 < cut N d :=
  div_pos (by linarith [rate_lt hN]) (by exact_mod_cast hd)

theorem cut_mul (hd : 0 < d) : (d:ℝ) * cut N d = 1-rate N/2 := by
  unfold cut
  field_simp

/-- Evaluate the rise estimate at s = cut N d * t. Both terms on the right
have exactly the same exponential growth. -/
theorem match_lower (hN : 1 < N) (hb : LowerBound μ T H D)
    (hr : RiseEstimate μ T H D N) (hn : ∀ x, 0 ≤ H x)
    (hd : 0 < d) (hs : Side H D d j) :
    1 - rate N ≤ (j:ℝ) * cut N d := by
  obtain ⟨K,hK,hk⟩ := offset_estimate (by omega) hb hr hn
  obtain ⟨B,c,hB,hc,hs⟩ := hs
  have hlim : Tendsto (fun t : ℝ => cut N d * t) atTop atTop :=
    tendsto_id.const_mul_atTop (cut_pos (by omega) hd)
  by_contra! h
  have hdiv : Tendsto (fun t : ℝ => c * exp ((1 - rate N - j * cut N d) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))).const_mul_atTop hc
  obtain ⟨t,ht,hst,hl⟩ := (hk.and
    ((hlim.eventually hs).and (hdiv.eventually (eventually_gt_atTop (K * (B+1)))))).exists
  obtain ⟨y,hHy,hDy⟩ := hst
  have hu := (mul_le_mul_of_nonneg_left hDy (exp_pos t).le).trans (ht y)
  have he : exp t ^ 2 * exp (-2*d*(cut N d*t)) = exp (rate N * t) := by
    rw [pow_two, ← exp_add, ← exp_add]
    congr 1
    linear_combination -2*t * cut_mul (N := N) hd
  have hv := mul_le_mul_of_nonneg_left hHy (sq_nonneg (exp t))
  rw [mul_left_comm (exp t ^ 2) B, he] at hv
  have he' : exp t * (c * exp (-(j:ℝ)*(cut N d*t))) =
      (c * exp ((1 - rate N - j * cut N d) * t)) * exp (rate N*t) := by
    rw [mul_left_comm, mul_assoc c, ← exp_add, ← exp_add]
    congr 2
    ring
  rw [he', size, ite_eq_right (by omega : N ≠ 1)] at hu
  linarith [mul_lt_mul_of_pos_right hl (exp_pos (rate N*t)), mul_le_mul_of_nonneg_left hv hK.le]

/-- At resonance, 4d is a positive multiple of 3N+1 smaller than twice it. -/
theorem match_large (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N)
    (he : 1 - rate N = (j:ℝ) * cut N d) :
    4*d = 3*N+1 ∧ N % 4 = 1 ∧ 5 ≤ N := by
  have hm : j*(3*N+1) = 2*d*(N+1) := by
    have hr : (j:ℝ)*(3*N+1) = 2*d*(N+1) := by
      unfold cut rate at he
      field_simp at he
      linarith
    exact_mod_cast hr
  have hh : 4*d = (3*j-2*d)*(3*N+1) := by
    rw [Nat.sub_mul]
    have h1 : 3*j*(3*N+1) = 2*d*(3*N+1)+4*d := by
      rw [mul_assoc, hm]
      ring
    omega
  have hh' : 3*j-2*d = 1 := by
    have hn : 1 ≤ 3*j-2*d := by
      by_contra! h
      rw [show 3*j-2*d = 0 by omega, zero_mul] at hh
      omega
    by_contra! h
    have hc := Nat.mul_le_mul_right (3*N+1) (show 2 ≤ 3*j-2*d by omega)
    omega
  rw [hh', one_mul] at hh
  omega


theorem negligible_side (hN : 1 < N) (hd : j < d) (hstrict : 1-rate N < j*cut N d)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s m h : ℝ, 0 ≤ m → m ≤ exp t → 0 ≤ h →
      exp (-(d:ℝ)*s) ≤ K*h →
      m * (K * exp (-(j:ℝ)*s)) ≤ ε*size N t + ε*√(size N t)*(m*h) := by
  let δ := 1 - rate N - j*cut N d
  have hδ : δ < 0 := sub_neg.mpr hstrict
  have hf : Tendsto (fun t : ℝ => exp (δ*t)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hδ)
  have h₁ := (hf.const_mul K).eventually (gt_mem_nhds (by simpa using hε : K*0 < ε))
  have h₂ := (hf.const_mul (K*K)).eventually
    (gt_mem_nhds (by simpa using hε : K*K*0 < ε))
  filter_upwards [h₁,h₂] with t ht ht' s m h hm hmt hh hdh
  rw [size, ite_eq_right (by omega : N ≠ 1), ← exp_half]
  by_cases hs : cut N d * t ≤ s
  · have he : exp t * exp (-(j:ℝ)*s) ≤ exp (δ*t) * exp (rate N*t) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      unfold δ
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) j)]
    calc
      _ = K * (m * exp (-(j:ℝ)*s)) := by ring
      _ ≤ K * (exp (δ*t) * exp (rate N*t)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmt (exp_pos _).le).trans he) hK.le
      _ ≤ ε * exp (rate N*t) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le (exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have he : exp (-(j:ℝ)*s) ≤ exp (δ*t)*exp (rate N*t/2)*exp (-(d:ℝ)*s) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      unfold δ
      have hle : (0:ℝ) ≤ d - (j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hd.le)
      have hi := mul_le_mul_of_nonneg_left (le_of_not_ge hs) hle
      have hx := congrArg (fun x : ℝ => x*t) (cut_mul (N := N) (d := d) (by omega))
      linarith
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ m * (K * (exp (δ*t)*exp (rate N*t/2)*(K*h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (he.trans (mul_le_mul_of_nonneg_left hdh (by positivity))) hK.le) hm
      _ = (K*K*exp (δ*t)) * exp (rate N*t/2) * (m*h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht'.le (exp_pos _).le)
        (by positivity)

/-- A uniform replacement for the discarded intervals in Section 2.5.
The estimate uses only positive weights, so it also covers backtracking. -/
theorem negligible_negative (hN : 0 < N) (hsmall : N < 5)
    (hb : LowerBound μ T H D) (hr : RiseEstimate μ T H D N) (hn : ∀ x, 0 ≤ H x)
    (hs : SideCover H D N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ y m : ℝ, 0 ≤ m → m ≤ exp t →
      m * (-D y) ≤ ε*size N t + ε*√(size N t)*(m*√(H y)) := by
  obtain ⟨S,K,hK,hside,hcover⟩ := hs
  have hall : ∀ᶠ t : ℝ in atTop, ∀ p ∈ S, ∀ s m h : ℝ, 0 ≤ m → m ≤ exp t → 0 ≤ h →
      exp (-(p.1:ℝ)*s) ≤ K*h →
      m * (K * exp (-(p.2:ℝ)*s)) ≤ ε*size N t + ε*√(size N t)*(m*h) := by
    rw [eventually_all_finset]
    intro p hp
    obtain ⟨hj,hd,hle,hp'⟩ := hside p hp
    have hl := match_lower (by omega : 1 < N) hb hr hn (by omega : 0 < p.1) hp'
    have hne : 1 - rate N ≠ p.2 * cut N p.1 := fun he =>
      (not_le_of_gt hsmall) (match_large (by omega) (by omega) hle he).2.2
    exact negligible_side (by omega) hd (lt_of_le_of_ne hl hne) hK hε
  have htop := (Real.tendsto_sqrt_atTop.comp (size_top hN)).const_mul_atTop hε
  filter_upwards [hall, htop.eventually (eventually_ge_atTop K),
    (size_top hN).eventually (eventually_ge_atTop 0)] with t ht hKt hsz y m hm hmt
  rcases hcover y with h | ⟨p,hp,s,hj,hd⟩
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ m * (K * √(H y)) := mul_le_mul_of_nonneg_left h hm
      _ = K * (m*√(H y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKt (by positivity)
  · exact (mul_le_mul_of_nonneg_left hj hm).trans (ht p hp s m _ hm hmt (sqrt_nonneg _) hd)


/-- Control the positive part of the cost by the full cost and the winding.
This is Young's inequality applied to p - mh. -/
theorem absorb {m p h b u g : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hg : 0 ≤ g) (hb : m*(-b) ≤ u + g*(m*h)) :
    L p m h (max b 0) / 2 ≤ L p m h b + g*p + (u+g^2) := by
  have he : m * max b 0 - m * b ≤ u + g*(m*h) := by
    rcases le_total 0 b with hp | hp
    · rw [max_eq_left hp, sub_self]
      positivity
    · rw [max_eq_right hp, mul_zero]
      linarith
  have ha := mul_nonneg hm (le_max_right b 0)
  unfold L
  linarith [sq_nonneg (p-m*h+2*g)]

def plusPart (D : ℝ → ℝ) := fun y => max (D y) 0

theorem absorb_integral (hT : 0 < T) (hH : Continuous H) (hD : Continuous D)
    {v : ℝ → ℝ} (hv : Loop T v) {u g : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hb : ∀ x ∈ Icc 0 T, M μ v x * (-D (Y v x)) ≤ u + g*(M μ v x * √(H (Y v x)))) :
    action μ T H (plusPart D) v / 2 ≤ action μ T H D v + g*T + T*(u+g^2) := by
  obtain ⟨k,hk⟩ := lipY hv
  have hac : AbsolutelyContinuousOnInterval (Y v) 0 T :=
    hk.lipschitzOnWith.absolutelyContinuousOnInterval
  have hw : (∫ x in (0:ℝ)..T, deriv (Y v) x) = T := by
    rw [hac.integral_deriv_eq_sub, Y, Y, show v T = v 0 by simpa using hv.1 0]
    ring
  have hl := action_integrable (μ := μ) hv hH
    (show Continuous (plusPart D) from hD.max continuous_const)
  have hr := action_integrable (μ := μ) hv hH hD
  have hp := hac.intervalIntegrable_deriv.const_mul g
  have hc : IntervalIntegrable (fun _ : ℝ => u+g^2) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have he := intervalIntegral.integral_mono_on hT.le (hl.div_const 2) ((hr.add hp).add hc)
    (fun x hx => absorb (exp_pos _).le (sqrt_nonneg _) hu hg (hb x hx))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hr.add hp) hc,
    intervalIntegral.integral_add hr hp, intervalIntegral.integral_const_mul, hw,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  exact he

/-- The geometric lower estimate near a strict zero of largest order. -/
def StrictCost (μ T : ℝ) (H D : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ v, Loop T v →
    (∀ x ∈ Icc 0 T, η * exp t ≤ M μ v x ∧ M μ v x ≤ exp t) →
    c * size N t ≤ action μ T H (plusPart D) v


theorem ComparableSequence.high (h : ComparableSequence μ T H D) :
    HighSequence μ T H D := by
  obtain ⟨η,C,v,r,hη,hr,hv,hm,hu⟩ := h
  refine ⟨v,C,hv,fun A => ?_,hu⟩
  filter_upwards [((tendsto_exp_atTop.comp hr).const_mul_atTop hη).eventually
    (eventually_ge_atTop A)] with k hk x hx
  exact hk.trans (hm k x hx).1

/-- §2.5. Strictness at a highest zero forces N ≥ 5. The order-one
case uses the bounded-ratio part of SideCover alone. -/
theorem large_index (hT : 0 < T) (hN : 0 < N) (hH : Continuous H) (hD : Continuous D)
    (hn : ∀ x, 0 ≤ H x) (hb : LowerBound μ T H D) (hs : ComparableSequence μ T H D)
    (hr : RiseEstimate μ T H D N) (hcov : SideCover H D N) (hl : StrictCost μ T H D N) :
    5 ≤ N := by
  obtain ⟨η,C,v,r,hη,hr',hv,hm,hu⟩ := hs
  obtain ⟨c,hc,hlo⟩ := hl η hη
  by_contra! hsmall
  let ε := min (c/(12*T)) 1
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε2 : ε*(12*T) ≤ c := (le_div_iff₀ (by positivity : 0 < 12*T)).mp (min_le_left _ _)
  have hne := negligible_negative hN hsmall hb hr hn hcov hε
  have ht := (size_top hN).comp hr'
  obtain ⟨k,hlk,hneg,h1,h2⟩ := ((hr'.eventually hlo).and ((hr'.eventually hne).and
    ((ht.eventually (eventually_ge_atTop 1)).and ((ht.const_mul_atTop hc).eventually
      (eventually_gt_atTop (4*C)))))).exists
  let W := size N (r k)
  change 1 ≤ W at h1
  change 4*C < c*W at h2
  have hp : 0 ≤ W := by linarith
  have hq := absorb_integral (μ := μ) hT hH hD (hv k)
    (mul_nonneg hε.le hp) (mul_nonneg hε.le (sqrt_nonneg W))
    (fun x hx => hneg _ _ (exp_pos _).le (hm k x hx).2)
  rw [mul_pow, Real.sq_sqrt hp] at hq
  have hw : √W ≤ W := by nlinarith [Real.sq_sqrt hp, sqrt_nonneg W]
  have hp' : ε^2 ≤ ε := by nlinarith
  have hi : ε * √W * T ≤ ε * W * T := by gcongr
  have hj : T * (ε^2 * W) ≤ T * (ε * W) := by gcongr
  have hrise := hlk _ (hv k) (hm k)
  change c*W ≤ _ at hrise
  linarith [hu k, mul_le_mul_of_nonneg_right hε2 hp]

end PrimePeriod.Rigidity

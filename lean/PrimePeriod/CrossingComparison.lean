-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.CrossingPeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

def alpha (d j : ℕ) : ℝ := 2*((d:ℝ)-j)/(2*d-j)
def gain (d j : ℕ) (A c t : ℝ) := c*t^j - A^2*t^(2*d)/2
def timeFactor (μ T b : ℝ) := (1-Real.exp (-(μ*b*T)))/(μ*b)

/-- Negative one-sided leading term, with distance measured in the indicated direction. -/
structure Side (H D : ℝ → ℝ) (a : ℝ) (d j : ℕ) (A c : ℝ) : Prop where
  index : AtIndex H a d
  saturated : D a = 0
  positive : 0 < j
  root : 0 < A
  depth : 0 < c
  expansion : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    Tendsto (fun s : ℝ => Real.sqrt (H (a+e*s)) / s^d) (𝓝[>] 0) (𝓝 A) ∧
    Tendsto (fun s : ℝ => -D (a+e*s) / s^j) (𝓝[>] 0) (𝓝 c)

def Match (H D : ℝ → ℝ) (n : ℕ) (a : ℝ) (d j : ℕ) (A c : ℝ) : Prop :=
  Side H D a d j A c ∧ j*(3*n+1) = 2*d*(n+1)

def Gains (H D P : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ a d j A c, Side H D a d j A c →
    2*d*(n+1) ≤ j*(3*n+1) ∧
    (j*(3*n+1) = 2*d*(n+1) → ∀ t, 0 ≤ t → gain d j A c t ≤ P a)

/-- The remaining rise/slow-arc construction estimate, prior to using any
    lower bound. The same error majorizes the two normalized remainders. -/
def Comparison (μ T : ℝ) (H D P : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ a d j A c, Side H D a d j A c → j < d → ∀ t, 0 ≤ t →
    ∃ (R err : ℕ → ℝ) (v : ℕ → ℝ → ℝ), Tendsto R atTop atTop ∧
      Tendsto err atTop (𝓝 0) ∧ (∀ k, Loop T (v k)) ∧
      ∀ᶠ k in atTop, action μ T H D (v k) ≤
        (P a * timeFactor μ T (beta n) + err k) * R k ^ beta n -
        (gain d j A c t * timeFactor μ T (alpha d j) - err k) * R k ^ alpha d j

variable {μ T a A c : ℝ} {H D P : ℝ → ℝ} {N n d j : ℕ}

theorem beta_pos (hn : 1 < n) : 0 < beta n := by
  have : 1 < (n:ℝ) := by exact_mod_cast hn
  unfold beta
  exact div_pos (by linarith) (by linarith)

theorem timeFactor_pos (hμ : 0 < μ) (hT : 0 < T) {b : ℝ} (hb : 0 < b) :
    0 < timeFactor μ T b := by
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))))
    (by positivity)

theorem exists_gain_pos (hj : j < d) (hA : 0 < A) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ 0 < gain d j A c t := by
  let t := min (1:ℝ) (c/A^2)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := min_le_left _ _
  have hv : t * A^2 ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hx : t^(2*d) ≤ t^(j+1) := pow_le_pow_of_le_one ht.le hu (by omega)
  rw [pow_succ] at hx
  refine ⟨t, ht.le, ?_⟩
  unfold gain
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg A),
    mul_le_mul_of_nonneg_right hv (pow_nonneg ht.le j), mul_pos hc (pow_pos ht j)]

theorem compare_powers {R err : ℕ → ℝ} {b r K B C l : ℝ}
    (hR : Tendsto R atTop atTop) (he : Tendsto err atTop (𝓝 0)) (hr : 0 < r)
    (hl : Tendsto (fun k => R k ^ b / R k ^ r) atTop (𝓝 l))
    (h : ∀ᶠ k in atTop, C ≤ (K+err k)*R k ^ b - (B-err k)*R k ^ r) :
    B ≤ K*l := by
  have hx := ((tendsto_rpow_atTop hr).comp hR).const_div_atTop C
  have hy := (((tendsto_const_nhds (x := K)).add he).mul hl).sub
    ((tendsto_const_nhds (x := B)).sub he)
  have hz : 0 ≤ (K+0)*l - (B-0) := by
    apply le_of_tendsto_of_tendsto hx hy
    filter_upwards [h, hR.eventually (eventually_gt_atTop 0)] with k hk hk'
    change C / R k ^ r ≤ (K+err k)*(R k ^ b / R k ^ r) - (B-err k)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    exact hk
  linarith

theorem alpha_compare (hj : j < d) (hn : 1 < n) :
    (alpha d j ≤ beta n ↔ 2*d*(n+1) ≤ j*(3*n+1)) ∧
    (alpha d j = beta n ↔ j*(3*n+1) = 2*d*(n+1)) := by
  have h1 : (j:ℝ) < d := by exact_mod_cast hj
  have h2 : 1 < (n:ℝ) := by exact_mod_cast hn
  have h3 : 0 < 2*(d:ℝ)-j := by linarith
  have h4 : 0 < 2*(n:ℝ) := by linarith
  unfold alpha beta
  rw [div_le_div_iff₀ h3 h4, div_eq_div_iff h3.ne' h4.ne']
  suffices (2*((d:ℝ)-j)*(2*n) ≤ (n-1)*(2*d-j) ↔ 2*(d:ℝ)*(n+1) ≤ j*(3*(n:ℝ)+1)) ∧
      (2*((d:ℝ)-j)*(2*n) = (n-1)*(2*d-j) ↔ (j:ℝ)*(3*n+1) = 2*d*(n+1)) by
    exact_mod_cast this
  constructor <;> constructor <;> intro h <;> linarith

theorem comparison_gains (hμ : 0 < μ) (hT : 0 < T) (hn : 1 < n)
    (hl : LowerBound μ T H D) (hcmp : Comparison μ T H D P n) : Gains H D P n := by
  obtain ⟨C,hC⟩ := hl
  intro a d j A c hs
  by_cases hj : j < d
  · have hbound : ∀ t, 0 ≤ t → ∀ l : ℝ, Tendsto
        (fun x : ℝ => x ^ beta n / x ^ alpha d j) atTop (𝓝 l) →
        gain d j A c t * timeFactor μ T (alpha d j) ≤ P a * timeFactor μ T (beta n) * l := by
      intro t ht l hl
      obtain ⟨R,err,v,hR,he,hv,hu⟩ := hcmp a d j A c hs hj t ht
      have h1 : (j:ℝ) < d := by exact_mod_cast hj
      have hr : 0 < alpha d j := div_pos (by linarith) (by linarith)
      exact compare_powers hR he hr (hl.comp hR)
        (hu.mono fun k hk => (hC _ (hv k)).trans hk)
    have ha : alpha d j ≤ beta n := by
      by_contra! h
      obtain ⟨t,ht,hg⟩ := exists_gain_pos hj hs.root hs.depth
      have hz : Tendsto (fun x : ℝ => x ^ beta n / x ^ alpha d j) atTop (𝓝 0) := by
        apply (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr'
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [neg_sub, Real.rpow_sub hx]
      have hb := hbound t ht 0 hz
      rw [mul_zero] at hb
      exact (mul_pos hg (timeFactor_pos hμ hT ((beta_pos hn).trans h))).not_ge hb
    refine ⟨(alpha_compare hj hn).1.mp ha, ?_⟩
    intro heq t ht
    have he := (alpha_compare hj hn).2.mpr heq
    have hz : Tendsto (fun x : ℝ => x ^ beta n / x ^ alpha d j) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [he, div_self (by positivity)]
    have hb := hbound t ht 1 hz
    rw [mul_one, he] at hb
    exact le_of_mul_le_mul_right hb (timeFactor_pos hμ hT (beta_pos hn))
  · have ht : 2*d*(n+1) < j*(3*n+1) := by
      have hp := hs.positive
      nlinarith [Nat.mul_le_mul_right (3*n+1) (show d ≤ j by omega),
        Nat.mul_lt_mul_of_pos_left hn hp, Nat.mul_le_mul_right (n+1) (show d ≤ j by omega)]
    exact ⟨ht.le, fun h => (ht.ne h.symm).elim⟩

/-- The equality case can be classified without computing a gcd. The order
    equation gives 4d = (3n+1)(3j-2d), and the second factor lies in (0,2). -/
theorem match_indices (hn : 3*N+1 ≤ 4*n) (hd : d ≤ N) (hj : 0 < j)
    (he : j*(3*n+1) = 2*d*(n+1)) :
    4*d = 3*n+1 ∧ 2*j = n+1 ∧ n % 4 = 1 ∧ 2*d-j = n := by
  have hp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this, hj.ne'] at he
  have hr : (3*n+1)*(3*j) = (3*n+1)*(2*d) + 4*d := by
    nlinarith
  have h1 : 2*d < 3*j := by
    by_contra! h
    have := Nat.mul_le_mul_left (3*n+1) h
    omega
  have h2 : 3*j < 2*d+2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (3*n+1) h
    rw [Nat.mul_add (3*n+1) (2*d)] at hh
    omega
  rw [show 3*j = 2*d+1 by omega, Nat.mul_add, Nat.mul_one] at hr
  omega


theorem timeFactor_integral (hμ : 0 < μ) (T : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in (0:ℝ)..T, Real.exp (-(μ*b*x))) = timeFactor μ T b := by
  simp_rw [← neg_mul (μ*b)]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (show -(μ*b) ≠ 0 by
        exact neg_ne_zero.mpr (mul_pos hμ hb).ne'), mul_zero, integral_exp, Real.exp_zero,
      smul_eq_mul, neg_mul, inv_neg]
  unfold timeFactor
  ring

end PrimePeriod.Crossing
end

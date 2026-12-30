-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.SideEstimates
public import PrimePeriod.RigidityProfile
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace PrimePeriod.Crossing

private theorem low_match_scaled {n d j : ℕ} {A c K s h D u t : ℝ}
    (hd : 0 < d) (hz : slack n d j = 0)
    (hm : LocalModel d j A c K s h D)
    (ht : t = distanceScale n d s u) :
    (-gain d j A c t - K*s*(t^j + t^(2*d)/2)) * exp (beta n*u) ≤
      exp u * D + exp u ^ 2 * h ^ 2 / 2 := by
  have hj : t^j = exp ((1-beta n)*u) * s^j := by
    have he := rescale_d n d j s u
    rw [hz, zero_mul, exp_zero, one_mul] at he
    rw [ht]
    exact he
  have htd : t^d = exp ((1-beta n/2)*u) * s^d := by
    rw [ht]
    exact rescale_h hd n s u
  have hpow : t^(2*d) = exp ((1-beta n/2)*u)^2 * s^(2*d) := by
    rw [Nat.mul_comm 2 d, pow_mul t, pow_mul s, htd, mul_pow]
  have hf : exp ((1-beta n)*u) * (-D) ≤ (c + K*s)*t^j := by
    rw [hj, mul_left_comm (c + K*s)]
    exact mul_le_mul_of_nonneg_left hm.first (exp_pos _).le
  have hs : (A^2 - K*s)*t^(2*d) ≤ exp ((1-beta n/2)*u)^2 * h^2 := by
    rw [hpow, mul_left_comm (A^2 - K*s)]
    exact mul_le_mul_of_nonneg_left hm.square (sq_nonneg _)
  have hc : -gain d j A c t - K*s*(t^j + t^(2*d)/2) ≤
      exp ((1-beta n)*u) * D + exp ((1-beta n/2)*u)^2 * h^2 / 2 := by
    calc
      _ = -((c + K*s)*t^j) + (A^2 - K*s)*t^(2*d)/2 := by
        unfold gain
        ring
      _ ≤ -(exp ((1-beta n)*u) * (-D)) +
          exp ((1-beta n/2)*u)^2 * h^2 / 2 :=
        add_le_add (neg_le_neg hf)
          (div_le_div_of_nonneg_right hs (by norm_num))
      _ = _ := by ring
  have he₁ : exp ((1-beta n)*u) * exp (beta n*u) = exp u := by
    rw [← exp_add]
    congr 1
    ring
  have he₂ : exp ((1-beta n/2)*u)^2 * exp (beta n*u) = exp u ^ 2 := by
    simp only [pow_two, ← exp_add]
    congr 1
    ring
  calc
    _ ≤ (exp ((1-beta n)*u) * D +
        exp ((1-beta n/2)*u)^2 * h^2 / 2) * exp (beta n*u) :=
      mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = (exp ((1-beta n)*u) * exp (beta n*u)) * D +
        (exp ((1-beta n/2)*u)^2 * exp (beta n*u)) * h^2 / 2 := by ring
    _ = _ := by rw [he₁, he₂]

theorem low_match {H D : ℝ → ℝ} {n d j : ℕ} {A c K B a : ℝ} (hn : 4 ≤ n)
    (hma : Match H D n a d j A c) (hd : 4*d = 3*n+1) (hK : 0 < K) (hB : 0 < B) :
    ∃ C > 0, ∀ ε > 0, ∀ u ≥ (0:ℝ), ∀ y,
      LocalModel d j A c K |y-a| (sqrt (H y)) (D y) → SmallCost H D n B C ε u y := by
  have hd0 : 0 < d := by omega
  have hg : gamma n d = 1 / (n:ℝ) := gamma_match hn hd
  have hz : slack n d j = 0 :=
    (sign_slack (j := j) hn hd0).2.mpr hma.2.symm
  let R : ℝ := max 1 (K*B)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRB : K*B ≤ R := le_max_right _ _
  have hR : 0 < R := (mul_pos hK hB).trans_le hRB
  let C : ℝ := max R (K*R*(R^j + R^(2*d)/2))
  have hRC : R ≤ C := le_max_left _ _
  have hC : K*R*(R^j + R^(2*d)/2) ≤ C := le_max_right _ _
  refine ⟨C, hR.trans_le hRC, ?_⟩
  intro ε _hε u _hu y hm
  unfold SmallCost
  intro hl
  let s := |y-a|
  let t := distanceScale n d s u
  have hs : 0 ≤ s := abs_nonneg _
  have ht : 0 ≤ t := mul_nonneg (exp_pos _).le hs
  have htd : t^d ≤ K*B := by
    calc
      t^d = exp ((1-beta n/2)*u) * s^d := rescale_h hd0 n s u
      _ ≤ exp ((1-beta n/2)*u) * (K * sqrt (H y)) :=
        mul_le_mul_of_nonneg_left hm.lower (exp_pos _).le
      _ = K * level (beta n) (sqrt (H y)) u := by
        unfold level
        ring
      _ ≤ K*B := mul_le_mul_of_nonneg_left hl hK.le
  have htR : t ≤ R := by
    rcases le_total t 1 with ht1 | ht1
    · exact ht1.trans hR1
    · calc
        t = t^1 := (pow_one t).symm
        _ ≤ t^d := pow_le_pow_right₀ ht1 (by omega)
        _ ≤ K*B := htd
        _ ≤ R := hRB
  have he : t = exp ((1/(n:ℝ))*u) * s := by
    change exp (gamma n d * u) * s = _
    rw [hg]
  have hsR : s ≤ R * exp (-(1/(n:ℝ))*u) := by
    calc
      s = t * exp (-(1/(n:ℝ))*u) := by
        rw [he, mul_right_comm, ← exp_add, neg_mul, add_neg_cancel,
          exp_zero, one_mul]
      _ ≤ R * exp (-(1/(n:ℝ))*u) :=
        mul_le_mul_of_nonneg_right htR (exp_pos _).le
  have hp : t^j + t^(2*d)/2 ≤ R^j + R^(2*d)/2 := by
    exact add_le_add (pow_le_pow_left₀ ht htR j)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht htR (2*d)) (by norm_num))
  have herr : K*s*(t^j + t^(2*d)/2) ≤ C * exp (-(1/(n:ℝ))*u) := by
    calc
      _ ≤ K * (R * exp (-(1/(n:ℝ))*u)) * (R^j + R^(2*d)/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsR hK.le) hp
          (by positivity) (by positivity)
      _ = K*R*(R^j + R^(2*d)/2) * exp (-(1/(n:ℝ))*u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (exp_pos _).le
  have hdist : |y-a| ≤ C * exp (-(1/(n:ℝ))*u) :=
    hsR.trans (mul_le_mul_of_nonneg_right hRC (exp_pos _).le)
  refine Or.inr ⟨a, d, j, A, c, t, hma, ht, hdist, ?_⟩
  have hexp : exp ((beta n-1/(n:ℝ))*u) =
      exp (-(1/(n:ℝ))*u) * exp (beta n*u) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = (-gain d j A c t - C * exp (-(1/(n:ℝ))*u)) *
        exp (beta n*u) := by
      rw [hexp]
      ring
    _ ≤ (-gain d j A c t - K*s*(t^j + t^(2*d)/2)) *
        exp (beta n*u) :=
      mul_le_mul_of_nonneg_right (sub_le_sub le_rfl herr) (exp_pos _).le
    _ ≤ _ := low_match_scaled (s := s) (u := u) (t := t) hd0 hz hm rfl

end PrimePeriod.Crossing

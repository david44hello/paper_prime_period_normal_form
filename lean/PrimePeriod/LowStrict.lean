-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.SideEstimates
public import PrimePeriod.RigidityProfile
@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace PrimePeriod.Crossing

private theorem side_pow_bound {x : ℝ} {i k : ℕ} (hx : 0 ≤ x) (hik : i ≤ k) :
    x^i ≤ max 1 (x^k) := by
  rcases le_total x 1 with h | h
  · have hp : x^i ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hx h i
    exact hp.trans (le_max_left _ _)
  · exact (pow_le_pow_right₀ h hik).trans (le_max_right _ _)

private theorem scaled_lower {d j : ℕ} {A c K s h D : ℝ}
    (hd : 0 < d) (hm : LocalModel d j A c K s h D) (n : ℕ) (u : ℝ) :
    (distanceScale n d s u)^d ≤ K * level (beta n) h u := by
  rw [rescale_h hd, level, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hm.lower (exp_pos _).le

private theorem scaled_depth {d j : ℕ} {A c K s h D : ℝ}
    (hm : LocalModel d j A c K s h D) (n : ℕ) (u : ℝ) :
    exp ((1-beta n)*u) * (-D) ≤ K * (exp ((1-beta n)*u) * s^j) := by
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hm.depth (exp_pos _).le

theorem low_strict {H D : ℝ → ℝ} {n d j : ℕ} {A c K B a : ℝ}
    (hd : 0 < d) (hs : slack n d j < 0) (hK : 0 < K) (hB : 0 < B) :
    ∀ ε > 0, ∀ᶠ u : ℝ in atTop, ∀ y,
      LocalModel d j A c K |y-a| (sqrt (H y)) (D y) → SmallCost H D n B 1 ε u y := by
  intro ε hε
  let C := max 1 (K*B)
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hK hB) (le_max_right _ _)
  have hfac : 0 < K * C^j := mul_pos hK (pow_pos hC j)
  have hbot : Tendsto (fun u : ℝ => slack n d j * u) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b / slack n d j)] with u hu
    calc
      slack n d j * u = u * slack n d j := mul_comm _ _
      _ ≤ (b / slack n d j) * slack n d j :=
        mul_le_mul_of_nonpos_right hu hs.le
      _ = b := div_mul_cancel₀ _ hs.ne
  have hexp : Tendsto (fun u : ℝ => exp (slack n d j * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  filter_upwards [hexp.eventually (gt_mem_nhds (div_pos hε hfac))] with u hu
  have hu' : exp (slack n d j * u) < ε / (K * C^j) := hu
  intro y hm
  unfold SmallCost
  intro hl
  refine Or.inl ?_
  have ht : 0 ≤ distanceScale n d |y-a| u :=
    mul_nonneg (exp_pos _).le (abs_nonneg _)
  have htd : (distanceScale n d |y-a| u)^d ≤ K*B :=
    (scaled_lower hd hm n u).trans (mul_le_mul_of_nonneg_left hl hK.le)
  have htC : distanceScale n d |y-a| u ≤ C := by
    have h1 := side_pow_bound ht (show 1 ≤ d from hd)
    rw [pow_one] at h1
    exact h1.trans (max_le_max le_rfl htd)
  have hdepth := scaled_depth hm n u
  rw [← rescale_d n d j |y-a| u] at hdepth
  have hbound : exp ((1-beta n)*u) * (-D y) ≤ ε := by
    calc
      _ ≤ K * (exp (slack n d j * u) * (distanceScale n d |y-a| u)^j) :=
        hdepth
      _ ≤ K * (exp (slack n d j * u) * C^j) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htC j)
            (exp_pos _).le) hK.le
      _ = exp (slack n d j * u) * (K * C^j) := mul_left_comm _ _ _
      _ ≤ ε := ((lt_div_iff₀ hfac).mp hu').le
  have he : exp ((1-beta n)*u) * exp (beta n*u) = exp u := by
    rw [← exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hbound (exp_pos (beta n*u)).le
  rw [mul_right_comm, he, mul_neg] at hmul
  have hbase : (-ε) * exp (beta n*u) ≤ exp u * D y := by
    linarith only [hmul]
  exact le_add_of_le_of_nonneg hbase (by positivity)

theorem high_side {n d j : ℕ} {A c K s h D : ℝ}
    (hn : 4 ≤ n) (hd : 0 < d) (hs : slack n d j ≤ 0) (hK : 0 < K)
    (hh : 0 ≤ h) (hm : LocalModel d j A c K s h D) :
    Dominated n (K+K^2) h D := by
  intro u hu
  have hlev : 0 ≤ level (beta n) h u :=
    mul_nonneg (exp_pos _).le hh
  have ht : 0 ≤ distanceScale n d s u :=
    mul_nonneg (exp_pos _).le hm.pos.le
  have htd : (distanceScale n d s u)^d ≤ 1 + K * level (beta n) h u :=
    (scaled_lower hd hm n u).trans (le_add_of_nonneg_left zero_le_one)
  have hbound :
      exp ((1-beta n)*u) * s^j ≤ 1 + K * level (beta n) h u := by
    rcases le_total d j with hj | hj
    · refine le_trans ?_ htd
      rw [rescale_h hd]
      have hex : exp ((1-beta n)*u) ≤ exp ((1-beta n/2)*u) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by linarith [(beta_range hn).1]) hu
      have hp : s^j ≤ s^d := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
        rw [hk, pow_add]
        simpa only [one_pow, mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.pos.le hm.small k)
            (pow_nonneg hm.pos.le d)
      exact mul_le_mul hex hp (pow_nonneg hm.pos.le j) (exp_pos _).le
    · have he : exp (slack n d j * u) ≤ 1 := by
        simpa only [Real.exp_zero] using
          Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hs hu)
      rw [← rescale_d n d j s u]
      calc
        _ ≤ (distanceScale n d s u)^j := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right he (pow_nonneg ht j)
        _ ≤ max 1 ((distanceScale n d s u)^d) := side_pow_bound ht hj
        _ ≤ 1 + K * level (beta n) h u :=
          max_le (le_add_of_nonneg_right (mul_nonneg hK.le hlev)) htd
  calc
    exp ((1-beta n)*u) * (-D) ≤ K * (exp ((1-beta n)*u) * s^j) :=
      scaled_depth hm n u
    _ ≤ K * (1 + K * level (beta n) h u) :=
      mul_le_mul_of_nonneg_left hbound hK.le
    _ ≤ (K+K^2) * (1 + level (beta n) h u) := by
      nlinarith only [sq_nonneg K, mul_nonneg hK.le hlev]

end PrimePeriod.Crossing

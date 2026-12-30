/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/LICENSE-PaperLib.
Authors: The Formal Papers contributors
-/
module
-- Modified from formal-papers-2024, commit 386f845dce130a8604f86e8df99303918c544a9f,
-- arxiv/2401.14108/Papers/arxiv_2401_14108/ResonanceBranches.lean, lines 224-385.
-- Only coordinate division is retained. Its API is public here. See licenses/LICENSE-PaperLib.
public import Mathlib
@[expose] public section
noncomputable section
open Filter Set Topology
namespace PrimePeriod
private def divFstTerm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) : (ℝ × E) [×n]→L[ℝ] G :=
  ∑ i : Fin (n + 1),
    (M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap fun j : Fin n ↦
      if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)

private theorem norm_divFstTerm_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) :
    ‖divFstTerm M‖ ≤ (n + 1 : ℝ) * ‖M‖ := by
  have hproj : ‖(0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simp [Prod.norm_def, norm_nonneg]
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ × E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have he1 : ‖((1 : ℝ), (0 : E))‖ ≤ 1 := by simp [Prod.norm_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin (n + 1),
      ‖(M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap (fun j : Fin n ↦
        if i.succAbove j < i then
          (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
        else ContinuousLinearMap.id ℝ (ℝ × E))‖ ≤ ‖M‖ := fun i ↦ by
    have hprod : (∏ j : Fin n, ‖if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun _ _ ↦ by split_ifs <;> assumption
    have hcm : ‖M.curryMid i ((1 : ℝ), (0 : E))‖ ≤ ‖M‖ := by
      calc ‖M.curryMid i ((1 : ℝ), (0 : E))‖
          ≤ ‖M.curryMid i‖ * ‖((1 : ℝ), (0 : E))‖ := (M.curryMid i).le_opNorm _
        _ = ‖M‖ * ‖((1 : ℝ), (0 : E))‖ := by rw [M.norm_curryMid i]
        _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
        _ = ‖M‖ := mul_one _
    exact ((M.curryMid i _).norm_compContinuousLinearMap_le _).trans
      ((mul_le_mul hcm hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _))
  calc (∑ i : Fin (n + 1), _) ≤ ∑ _i : Fin (n + 1), ‖M‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n + 1 : ℝ) * ‖M‖ := by simp [Nat.cast_add, Nat.cast_one]

private theorem smul_divFstTerm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (M : (ℝ × E) [×(n + 1)]→L[ℝ] G) (s : ℝ) (u : E) :
    s • divFstTerm M (fun _ ↦ (s, u)) =
      M (fun _ ↦ (s, u)) - M (fun _ ↦ (0, u)) := by
  let x : ℝ × E := (s, u)
  let y : ℝ × E := (0, u)
  let tup : ℕ → Fin (n + 1) → ℝ × E := fun k r ↦ if r.1 < k then y else x
  have ht0 : tup 0 = fun _ ↦ x := funext fun r ↦ by simp [tup]
  have htn : tup (n + 1) = fun _ ↦ y := funext fun r ↦ by simp [tup, r.2]
  have hstep : ∀ i : Fin (n + 1),
      s • ((M.curryMid i ((1 : ℝ), (0 : E))).compContinuousLinearMap (fun j : Fin n ↦
        if i.succAbove j < i then
          (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
        else ContinuousLinearMap.id ℝ (ℝ × E))) (fun _ ↦ x) =
      M (tup i.1) - M (tup (i.1 + 1)) := fun i ↦ by
    let m : Fin n → ℝ × E := fun j ↦ if i.succAbove j < i then y else x
    have hm_eq : (fun j : Fin n ↦ (if i.succAbove j < i then
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
      else ContinuousLinearMap.id ℝ (ℝ × E)) x) = m := funext fun j ↦ by
      dsimp only [m]; split_ifs <;> simp [x, y]
    have hins_x : i.insertNth x m = tup i.1 := funext fun r ↦ by
      by_cases hr : r = i
      · subst hr; simp [tup]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        simp [m, tup]
    have hins_y : i.insertNth y m = tup (i.1 + 1) := funext fun r ↦ by
      by_cases hr : r = i
      · subst hr; simp [tup]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        have hne : (i.succAbove j).1 ≠ i.1 := Fin.val_ne_of_ne (Fin.succAbove_ne i j)
        have hiff : (i.succAbove j).1 < i.1 + 1 ↔ (i.succAbove j).1 < i.1 := by omega
        simp [m, tup, hiff]
    have hxy : x - y = s • ((1 : ℝ), (0 : E)) := by ext <;> simp [x, y]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hm_eq,
      ← smul_apply, ← (M.curryMid i).map_smul, ← hxy,
      (M.curryMid i).map_sub, sub_apply,
      M.curryMid_apply, M.curryMid_apply, hins_x, hins_y]
  rw [divFstTerm, sum_apply, Finset.smul_sum]
  calc (∑ i : Fin (n + 1), _)
      = ∑ i : Fin (n + 1), (M (tup i.1) - M (tup (i.1 + 1))) :=
        Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ k ∈ Finset.range (n + 1), (M (tup k) - M (tup (k + 1))) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ M (tup k) - M (tup (k + 1))) (n + 1)
    _ = M (tup 0) - M (tup (n + 1)) := Finset.sum_range_sub' (fun k ↦ M (tup k)) (n + 1)
    _ = M (fun _ ↦ x) - M (fun _ ↦ y) := by rw [ht0, htn]

theorem analyticAt_div_fst {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : ℝ × E → G} {w₀ : E}
    (hf : AnalyticAt ℝ f (0, w₀)) (hf0 : ∀ᶠ v in 𝓝 w₀, f (0, v) = 0) :
    ∃ g : ℝ × E → G, AnalyticAt ℝ g (0, w₀) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (0, w₀), f z = z.1 • g z := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℝ (ℝ × E) G := fun n ↦ divFstTerm (p (n + 1))
  have hrad : p.radius ≤ q.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun ρ hρ0 hρ ↦ ?_
    obtain ⟨a, ⟨ha0, ha1⟩, C, _, hp_bd⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius hρ
    have hρ_pos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ0
    have ha_norm : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0.le]
    have hsum : Summable fun n : ℕ ↦
        (C * a / (ρ : ℝ)) * ((n : ℝ) ^ 1 * a ^ n + (n : ℝ) ^ 0 * a ^ n) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 ha_norm).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 ha_norm)).mul_left _
    refine q.le_radius_of_summable_norm (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ ?_) hsum)
    have hqn : ‖q n‖ ≤ (n + 1 : ℝ) * ‖p (n + 1)‖ := norm_divFstTerm_le (p (n + 1))
    have hpn : ‖p (n + 1)‖ * (ρ : ℝ) ^ n ≤ (C * a / (ρ : ℝ)) * a ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
      calc ‖p (n + 1)‖ * (ρ : ℝ) ^ n * (ρ : ℝ)
          = ‖p (n + 1)‖ * (ρ : ℝ) ^ (n + 1) := by ring
        _ ≤ C * a ^ (n + 1) := hp_bd (n + 1)
        _ = C * a * a ^ n := by ring
    calc ‖q n‖ * (ρ : ℝ) ^ n ≤ ((n + 1 : ℝ) * ‖p (n + 1)‖) * (ρ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hqn (by positivity)
      _ = (n + 1 : ℝ) * (‖p (n + 1)‖ * (ρ : ℝ) ^ n) := by ring
      _ ≤ (n + 1 : ℝ) * ((C * a / (ρ : ℝ)) * a ^ n) :=
          mul_le_mul_of_nonneg_left hpn (by positivity)
      _ = (C * a / (ρ : ℝ)) * ((n : ℝ) ^ 1 * a ^ n + (n : ℝ) ^ 0 * a ^ n) := by ring
  have hq_pos : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans hrad)
  have hq_ball : HasFPowerSeriesOnBall q.sum q 0 q.radius := q.hasFPowerSeriesOnBall hq_pos
  let subMap : ℝ × E → ℝ × E := fun z ↦ z - (0, w₀)
  let g : ℝ × E → G := q.sum ∘ subMap
  have hg_an : AnalyticAt ℝ g (0, w₀) := by
    have h0 : AnalyticAt ℝ q.sum (subMap (0, w₀)) := by simpa [subMap] using hq_ball.analyticAt
    exact h0.comp (analyticAt_id.sub analyticAt_const)
  refine ⟨g, hg_an, ?_⟩
  have hsub_tend : Tendsto subMap (𝓝 (0, w₀)) (𝓝 (0 : ℝ × E)) := by
    have hcont : Continuous subMap := by dsimp [subMap]; fun_prop
    simpa [subMap] using (hcont.continuousAt (x := ((0 : ℝ), w₀))).tendsto
  have heball : ∀ᶠ z : ℝ × E in 𝓝 (0, w₀), subMap z ∈ Metric.eball (0 : ℝ × E) r :=
    hsub_tend.eventually (Metric.eball_mem_nhds 0 hp.r_pos)
  filter_upwards [heball, continuous_snd.continuousAt.eventually hf0] with ⟨s, v⟩ hball hfv
  let x : ℝ × E := (s, v - w₀)
  let y : ℝ × E := (0, v - w₀)
  have hx_eq : subMap (s, v) = x := by ext <;> simp [subMap, x]
  have hx_r : x ∈ Metric.eball (0 : ℝ × E) r := hx_eq ▸ hball
  have hy_r : y ∈ Metric.eball (0 : ℝ × E) r := by
    rw [Metric.mem_eball, edist_zero_right] at hx_r ⊢
    refine lt_of_le_of_lt ?_ hx_r
    rw [eNorm_le_iff_norm_le]
    simp [x, y, Prod.norm_def]
  have hx_q : x ∈ Metric.eball (0 : ℝ × E) q.radius :=
    Metric.eball_subset_eball (hp.r_le.trans hrad) hx_r
  have hsum_x : HasSum (fun n ↦ p n (fun _ ↦ x)) (f (s, v)) := by
    simpa [x] using hp.hasSum hx_r
  have hsum_y : HasSum (fun n ↦ p n (fun _ ↦ y)) 0 := by
    simpa [y, hfv] using hp.hasSum hy_r
  have hsub := hsum_x.sub hsum_y
  rw [sub_zero] at hsub
  have h0_eq : p 0 (fun _ ↦ x) - p 0 (fun _ ↦ y) = 0 := by
    rw [Subsingleton.elim (fun _ : Fin 0 ↦ x) (fun _ : Fin 0 ↦ y), sub_self]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsub
  rw [Finset.sum_range_one, h0_eq, sub_zero] at hshift
  have hq_sum := (hq_ball.hasSum hx_q).const_smul s
  rw [zero_add] at hq_sum
  have hterm_eq : (fun n ↦ s • q n (fun _ ↦ x)) =
      fun n ↦ p (n + 1) (fun _ ↦ x) - p (n + 1) (fun _ ↦ y) :=
    funext fun n ↦ smul_divFstTerm_apply (p (n + 1)) s (v - w₀)
  have hxg : q.sum x = g (s, v) := congrArg q.sum hx_eq.symm
  rw [hterm_eq, hxg] at hq_sum
  exact hshift.unique hq_sum
end PrimePeriod

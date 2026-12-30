-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {r S R H : ℝ} {F : ℂ → E → E}

/-- Uniform nonlinear estimates before applying the projected inverse. -/
structure Estimates (F : ℂ → E → E) (H R : ℝ) : Prop where
  diff : DifferentiableOn ℂ (Function.uncurry F)
    (closedBall 0 R ×ˢ closedBall 0 R)
  size : ∀ s, ‖s‖ ≤ R → ∀ x, ‖x‖ ≤ R → ‖F s x‖ ≤ H * (‖s‖ + ‖x‖^2)
  lip : ∀ s, ‖s‖ ≤ R → ∀ r, r ≤ R → ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
    dist (F s x) (F s y) ≤ H * (‖s‖ + r) * dist x y

/-- A holomorphic iteration, with uniform ratio 1/2 up to the boundary. -/
structure Contraction (F : ℂ → E → E) (r S : ℝ) : Prop where
  diff : DifferentiableOn ℂ (Function.uncurry F)
    (closedBall 0 S ×ˢ closedBall 0 r)
  maps : ∀ s ∈ closedBall (0 : ℂ) S, MapsTo (F s) (closedBall 0 r) (closedBall 0 r)
  lip : ∀ s ∈ closedBall (0 : ℂ) S, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
    dist (F s x) (F s y) ≤ (1 / 2 : ℝ) * dist x y

theorem choose_radii {C : ℝ} (hC : 0 < C) (hH : 0 < H) (hR : 0 < R) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a ≤ R ∧ c ≤ a ∧ C * H * a ≤ 1/4 ∧ C * H * c ≤ a/4 := by
  let a := min R (1 / (4 * (C * H)))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, min a (a / (4 * (C * H))), ha, by positivity, min_le_left _ _,
    min_le_left _ _, ?_, ?_⟩
  · have h : a ≤ 1 / (4 * (C * H)) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (C * H))).mp h]
  · have h := min_le_right a (a / (4 * (C * H)))
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (C * H))).mp h]

/-- The loss δ⁻² allows a ball of radius aδ² over the amplitude disk cδ⁴. -/
theorem scaled_contraction {C a c d : ℝ} (hC : 0 < C) (hH : 0 < H)
    (ha : 0 < a) (hc : 0 < c) (haR : a ≤ R) (hca : c ≤ a)
    (ha' : C * H * a ≤ 1/4) (hc' : C * H * c ≤ a/4)
    (hd : 0 < d) (hd' : d ≤ 1) (hF : Estimates F H R)
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ C / d^2) :
    Contraction (fun s x => T (F s x)) (a*d^2) (c*d^4) := by
  have hr : a*d^2 ≤ R := (mul_le_of_le_one_right ha.le (pow_le_one₀ hd.le hd')).trans haR
  have hs : c*d^4 ≤ a*d^2 :=
    mul_le_mul hca (pow_le_pow_of_le_one hd.le hd' (by decide)) (by positivity) ha.le
  constructor
  · exact T.differentiable.comp_differentiableOn (hF.diff.mono
      (Set.prod_mono (closedBall_subset_closedBall (hs.trans hr)) (closedBall_subset_closedBall hr)))
  · intro s h₁ x h₂
    rw [mem_closedBall_zero_iff] at h₁ h₂ ⊢
    calc
      _ ≤ ‖T‖ * ‖F s x‖ := T.le_opNorm _
      _ ≤ (C / d^2) * (H * (‖s‖ + ‖x‖^2)) := mul_le_mul hT
        (hF.size s (h₁.trans (hs.trans hr)) x (h₂.trans hr)) (norm_nonneg _) (by positivity)
      _ ≤ (C / d^2) * (H * (c*d^4 + (a*d^2)^2)) := by gcongr
      _ = (C * H * c + C * H * a * a) * d^2 := by field_simp
      _ ≤ a * d^2 := by gcongr; nlinarith
  · intro s h₁ x h₂ y h₃
    rw [mem_closedBall_zero_iff] at h₁ h₂ h₃
    rw [dist_eq_norm_sub, ← map_sub]
    calc
      _ ≤ ‖T‖ * ‖F s x - F s y‖ := T.le_opNorm _
      _ ≤ (C / d^2) * (H * (‖s‖ + a*d^2) * dist x y) := by
        rw [← dist_eq_norm_sub]
        exact mul_le_mul hT (hF.lip s (h₁.trans (hs.trans hr)) _ hr x h₂ y h₃)
          dist_nonneg (by positivity)
      _ ≤ (C / d^2) * (H * (a*d^2 + a*d^2) * dist x y) := by
        gcongr; exact h₁.trans hs
      _ = (2 * (C * H * a)) * dist x y := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma Contraction.unique (h : Contraction F r S) {s : ℂ} (hs : s ∈ closedBall 0 S)
    {x y : E} (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r)
    (fx : F s x = x) (fy : F s y = y) : x = y := by
  have hl := h.lip s hs x hx y hy
  rw [fx, fy] at hl
  exact dist_le_zero.mp (by linarith)

/-- Banach iteration and holomorphic dependence by uniform convergence. -/
theorem Contraction.solution (h : Contraction F r S) (hr : 0 < r) :
    ∃ f : ℂ → E, AnalyticOnNhd ℂ f (ball 0 S) ∧
      (∀ s ∈ closedBall 0 S, f s ∈ closedBall 0 r ∧ F s (f s) = f s) ∧
      TendstoUniformlyOn (fun n s => (F s)^[n] 0) f atTop (closedBall 0 S) := by
  have hzero : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have ex (s : ℂ) : ∃ x : E, s ∈ closedBall 0 S → x ∈ closedBall 0 r ∧ F s x = x := by
    by_cases hs : s ∈ closedBall 0 S
    · have hc : ContractingWith (1/2 : ℝ≥0) ((h.maps s hs).restrict (F s) _ _) := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
        rw [show ((1/2 : ℝ≥0) : ℝ) = 1/2 by norm_num]
        exact h.lip s hs x.val x.property y.val y.property
      obtain ⟨x, hx, hf, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
        (h.maps s hs) hc hzero (edist_ne_top _ _)
      exact ⟨x, fun _ => ⟨hx, hf⟩⟩
    exact ⟨0, fun hs' => (hs hs').elim⟩
  choose f hf using ex
  let P : ℕ → ℂ → E := fun n s => (F s)^[n] 0
  have mem (n : ℕ) (s : ℂ) (hs : s ∈ closedBall 0 S) : P n s ∈ closedBall 0 r :=
    (h.maps s hs).iterate n hzero
  have he (n : ℕ) (s : ℂ) (hs : s ∈ closedBall 0 S) :
      dist (f s) (P n s) ≤ (1/2 : ℝ)^n * r := by
    induction n with
    | zero =>
      simpa [P, mem_closedBall] using (hf s hs).1
    | succ n ih =>
      have hh := h.lip s hs (f s) (hf s hs).1 (P n s) (mem n s hs)
      rw [(hf s hs).2] at hh
      rw [show P (n+1) s = F s (P n s) from Function.iterate_succ_apply' _ _ _,
        pow_succ', mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hu : TendstoUniformlyOn P f atTop (closedBall 0 S) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const r
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn s hs
    exact (he n s hs).trans_lt hn
  have hd (n : ℕ) : DifferentiableOn ℂ (P n) (ball 0 S) := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have hh := h.diff.comp (differentiableOn_id.prodMk ih)
        (fun s hs => ⟨ball_subset_closedBall hs, mem n s (ball_subset_closedBall hs)⟩)
      simpa only [P, Function.iterate_succ_apply', Function.comp_def, Function.uncurry,
        id_eq] using hh
  exact ⟨f, ((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hd) isOpen_ball).analyticOnNhd isOpen_ball, hf, hu⟩

/-- Taylor coefficient in the amplitude variable. -/
def coeff (f : ℂ → E) (j : ℕ) := (j.factorial : ℂ)⁻¹ • iteratedDeriv j f 0

theorem cauchy_bound {f : ℂ → E} (hS : 0 < S)
    (hf : AnalyticOnNhd ℂ f (ball 0 S)) (hb : ∀ s ∈ closedBall 0 S, ‖f s‖ ≤ r) (j : ℕ) :
    ‖coeff f j‖ ≤ r * (2 / S) ^ j := by
  have hi : closedBall (0 : ℂ) (S/2) ⊆ ball 0 S := closedBall_subset_ball (half_lt_self hS)
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (half_pos hS)
    (hf.differentiableOn.diffContOnCl_ball hi)
    (fun z hz => hb z (ball_subset_closedBall (hi (sphere_subset_closedBall hz))))
  rw [coeff, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  have hfac : (0 : ℝ) < j.factorial := by positivity
  exact le_of_eq (by rw [div_pow, div_pow]; field_simp)

theorem solution_hasSum {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (ball 0 S))
    {s : ℂ} (hs : s ∈ ball 0 S) :
    HasSum (fun j => s ^ j • coeff f j) (f s) := by
  simpa only [coeff, sub_zero, smul_comm (s ^ _)] using
    Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hs

end PrimePeriod.Converge

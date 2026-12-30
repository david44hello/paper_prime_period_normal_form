-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Factorial bounds for all derivatives of a real analytic map near a
compact set. Real Taylor expansions suffice, using real coefficients directly. -/
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E}

lemma uniform_change (p : FormalMultilinearSeries ℝ E ℝ) {r s : ℝ≥0}
    (hr : (r : ℝ≥0∞) + s < p.radius) :
    ∃ C : ℝ≥0, ∀ y : E, ‖y‖₊ ≤ r → ∀ n : ℕ, ‖p.changeOrigin y n‖₊ * s^n ≤ C := by
  have ha := NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hr)
  refine ⟨_, fun y hy n => le_trans ?_ (ha.2.le_tsum' n)⟩
  have h₁ := (show (r:ℝ≥0∞) ≤ r + (s : ℝ≥0∞) from le_add_right le_rfl).trans_lt hr
  have h₂ := (ENNReal.coe_le_coe.mpr hy).trans_lt h₁
  dsimp only
  rw [NNReal.tsum_mul_right]
  refine mul_le_mul_of_nonneg_right (le_trans (p.nnNorm_changeOrigin_le n h₂) ?_) (by positivity)
  exact (p.changeOriginSeries_summable_aux₂ h₂ n).tsum_le_tsum
    (fun i => by gcongr) (p.changeOriginSeries_summable_aux₂ h₁ n)

structure Caps (f : E → ℝ) (x : E) (C L R : ℝ) : Prop where
  bound : ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≤ n.factorial * (C * L^n)
  sum : ∀ v : E, ‖v‖ < R → HasSum
    (fun n : ℕ => (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f x (fun _ => v)) (f (x+v))

lemma power_bound {p : FormalMultilinearSeries ℝ E ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p x r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ n.factorial * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (‖p n‖ * ∏ i, ‖v i‖) := by
      apply Finset.sum_le_sum
      intro σ _
      refine ((p n).le_opNorm (fun i => v (σ i))).trans ?_
      rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

lemma analytic_caps (hf : AnalyticAt ℝ f x) :
    ∃ C L R : ℝ, 0 < C ∧ 0 < L ∧ 0 < R ∧ ∀ᶠ z in 𝓝 x, Caps f z C L R := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨a, ha, har⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨b, hb, hab⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp har
  obtain ⟨C, hC⟩ := uniform_change p (hab.trans_le hp.r_le)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by exact_mod_cast ha)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(C:ℝ)+1, (b:ℝ)⁻¹, b, by positivity, by positivity, hb', ?_⟩
  filter_upwards [ball_mem_nhds x ha'] with z hz
  have hz' : ‖z-x‖₊ ≤ a := by exact_mod_cast (mem_ball_iff_norm.mp hz).le
  have hsub := (ENNReal.coe_le_coe.mpr hz').trans_lt har
  have hs : (b:ℝ≥0∞) ≤ r - ‖z-x‖₊ := by
    apply ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top
    exact (add_le_add_left (ENNReal.coe_le_coe.mpr hz') _).trans hab.le
  have he := (hp.changeOrigin hsub).mono (by positivity : (0:ℝ≥0∞) < b) hs
  rw [add_sub_cancel] at he
  constructor
  · intro n
    refine (power_bound he n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hq : ‖p.changeOrigin (z-x) n‖ * (b:ℝ)^n ≤ (C:ℝ) := by
      exact_mod_cast hC (z-x) hz' n
    exact hq.trans (by linarith)
  · intro v hv
    exact he.hasSum_iteratedFDeriv (by rwa [Metric.eball_coe, mem_ball_zero_iff])

lemma Caps.mono {C L R c l r : ℝ} (h : Caps f x C L R) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : C ≤ c) (hl : L ≤ l) (hr : r ≤ R) : Caps f x c l r :=
  ⟨fun n => (h.bound n).trans (by gcongr; exact hC.trans hc), fun v hv => h.sum v (hv.trans_le hr)⟩

theorem compact_caps {K : Set E} (hk : IsCompact K) (h : AnalyticOnNhd ℝ f K) :
    ∃ C L R : ℝ, 0 < C ∧ 0 < L ∧ 0 < R ∧ ∀ x ∈ K, Caps f x C L R := by
  refine hk.induction_on (p := fun W => ∃ C L R : ℝ, 0 < C ∧ 0 < L ∧ 0 < R ∧
    ∀ x ∈ W, Caps f x C L R) ?_ ?_ ?_ ?_
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,by simp⟩
  · rintro s t hs ⟨C,L,R,hC,hL,hR,ht⟩
    exact ⟨C,L,R,hC,hL,hR,fun x hx => ht x (hs hx)⟩
  · rintro s t ⟨C,L,R,hC,hL,hR,hs⟩ ⟨c,l,r,hc,hl,hr,ht⟩
    refine ⟨max C c, max L l, min R r, by positivity, by positivity, by positivity, ?_⟩
    rintro x (hx|hx)
    · exact (hs x hx).mono hC.le hL.le (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
    exact (ht x hx).mono hc.le hl.le (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
  intro x hx
  obtain ⟨C,L,R,hC,hL,hR,hh⟩ := analytic_caps (h x hx)
  exact ⟨{z | Caps f z C L R}, mem_nhdsWithin_of_mem_nhds hh, C,L,R,hC,hL,hR,fun _ hz => hz⟩

end PrimePeriod.Converge

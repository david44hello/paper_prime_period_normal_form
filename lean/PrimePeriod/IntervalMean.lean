module
-- Excerpt adapted from Google DeepMind formal-papers, commit 829bf655c57354b315b04986a4be2a6d4e7388a4,
-- PaperLib/Analysis/ODE/Disconjugacy/Basic.lean. The fixed interval lemma is public here.
-- Apache 2.0. See licenses/LICENSE-PaperLib.
public import PrimePeriod.Integral
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
namespace PrimePeriod
private lemma integral_eq_sub_mul_unit {f : ℝ → ℝ} (d y : ℝ) :
    ∫ t in d..y, f t = (y - d) * ∫ s in (0 : ℝ)..1, f (d + (y - d) * s) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (y - d) d
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at h; exact h.symm

private theorem analyticAt_integral_fixed_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {a b : ℝ} (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, AnalyticAt ℝ g (w₀, t)) :
    AnalyticAt ℝ (fun w : E ↦ ∫ t in a..b, g (w, t)) w₀ := by
  choose δ₀ hδ₀p hδ₀ using fun t₀ : Icc a b ↦
    Metric.isOpen_iff.1 (isOpen_analyticAt ℝ g) (w₀, t₀.val) (hg t₀.val t₀.property)
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t₀ : Icc a b ↦ Metric.ball t₀.val
    (δ₀ t₀)) (fun _ ↦ Metric.isOpen_ball) fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩,
      Metric.mem_ball_self (hδ₀p ⟨t, ht⟩)⟩
  have hW₀ : (⋂ t₀ ∈ F, Metric.ball w₀ (δ₀ t₀)) ∈ 𝓝 w₀ := (isOpen_biInter_finset fun _ _ ↦
    Metric.isOpen_ball).mem_nhds (mem_iInter₂.mpr fun t₀ _ ↦ Metric.mem_ball_self (hδ₀p t₀))
  have hWc : ∀ w ∈ ⋂ t₀ ∈ F, Metric.ball w₀ (δ₀ t₀), ContinuousOn (fun t ↦ g (w, t)) (Icc a b) :=
    fun w hw t ht ↦ by
      obtain ⟨t₀, ht₀F, htt₀⟩ := mem_iUnion₂.mp (hF ht)
      have hball : (w, t) ∈ Metric.ball (w₀, t₀.val) (δ₀ t₀) := Metric.mem_ball.mpr (by
        rw [Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp (mem_iInter₂.mp hw t₀ ht₀F)) (Metric.mem_ball.mp htt₀))
      exact (hδ₀ t₀ hball).continuousAt.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id).continuousWithinAt
  let S : Set ℝ := {x ∈ Icc a b | AnalyticAt ℝ (fun w : E ↦ ∫ t in a..x, g (w, t)) w₀}
  have ha : a ∈ S := ⟨⟨le_rfl, hab⟩, by simpa using analyticAt_const⟩
  have hstep : ∀ y ∈ Icc a b, ∃ δ > 0, ∀ x ∈ S, |x - y| < δ → ∀ z ∈ Icc a b, |z - y| < δ →
      z ∈ S := fun y hy ↦ by
    obtain ⟨r₁, hr₁, hG₁⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℝ _) (w₀, y)
      (analyticAt_integral_snd (hg y hy))
    refine ⟨r₁, hr₁, fun x hxS hxy z hz hzy ↦ ⟨hz, ?_⟩⟩
    have hG : ∀ t, |t - y| < r₁ → AnalyticAt ℝ (fun w ↦ (t - y) * ∫ s in (0 : ℝ)..1,
        g (w, y + (t - y) * s)) w₀ := fun t ht ↦ (hG₁ (a := (w₀, t)) (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]; exact max_lt (by simpa using hr₁) (by simpa [Real.dist_eq] using ht))))
      |>.curry_left
    refine ((hxS.2.add (hG z hzy)).sub (hG x hxy)).congr (eventuallyEq_of_mem hW₀ fun w hw ↦ ?_)
    have hint : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, IntervalIntegrable (fun t ↦ g (w, t)) volume u v :=
      fun u hu v hv ↦ ((hWc w hw).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
    dsimp; rw [← intervalIntegral.integral_add_adjacent_intervals (hint a ⟨le_rfl, hab⟩ x hxS.1)
        (hint x hxS.1 z hz), ← intervalIntegral.integral_add_adjacent_intervals (hint x hxS.1 y hy)
        (hint y hy z hz), intervalIntegral.integral_symm y x,
      integral_eq_sub_mul_unit (f := fun t ↦ g (w, t)) y x,
      integral_eq_sub_mul_unit (f := fun t ↦ g (w, t)) y z]; ring
  let c := sSup S; have hSbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hc_mem : c ∈ Icc a b := ⟨le_csSup hSbdd ha, csSup_le ⟨a, ha⟩ fun _ hx ↦ hx.1.2⟩
  obtain ⟨δ, hδ, hδs⟩ := hstep c hc_mem
  obtain ⟨x₀, hx₀S, hxc⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (sub_lt_self c hδ)
  have hxa : |x₀ - c| < δ := abs_lt.mpr ⟨by linarith, by linarith [le_csSup hSbdd hx₀S]⟩
  have hcb : c = b := by
    by_contra hne; have hlt : c < b := lt_of_le_of_ne hc_mem.2 hne
    exact not_lt_of_ge (le_csSup hSbdd (hδs x₀ hx₀S hxa (min b (c + δ / 2))
      ⟨hc_mem.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩ (abs_lt.mpr
        ⟨by linarith [le_min hlt.le (by linarith : c ≤ c + δ / 2)],
          by linarith [min_le_right b (c + δ / 2)]⟩))) (lt_min hlt (by linarith))
  exact (hδs x₀ hx₀S hxa b ⟨hab, le_rfl⟩ (by rw [hcb, sub_self, abs_zero]; exact hδ)).2

theorem analyticAt_integral_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {a b : ℝ} (hg : ∀ t ∈ uIcc a b, AnalyticAt ℝ g (w₀, t)) :
    AnalyticAt ℝ (fun w : E ↦ ∫ t in a..b, g (w, t)) w₀ := by
  rcases le_total a b with hab | hba
  · exact analyticAt_integral_fixed_of_le hab fun t ht ↦ hg t (by rwa [uIcc_of_le hab])
  · exact (analyticAt_integral_fixed_of_le hba fun t ht ↦ hg t (by rwa [uIcc_of_ge hba])).neg.congr
      (.of_forall fun w ↦ by dsimp; rw [← intervalIntegral.integral_symm b a])
end PrimePeriod

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeDisk
public import PrimePeriod.ConvergeContract

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Analytic division on one common complex domain. A local majorant for the
Fourier coefficients comes from expanding in the step variable in the Banach norm.
The polynomial disk estimate then controls all divided modes simultaneously. -/

variable {U : Set ℂ} {t : ℂ}

def mode (l : ℤ) : B →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 l

lemma sum_modes (y : B) : HasSum (fun l => ‖y l‖) ‖y‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) y

theorem local_majorant (hU : IsOpen U) {x : ℂ → B} (hx : DifferentiableOn ℂ x U)
    (ht : t ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ closedBall t r ⊆ U ∧
      ∃ b : ℤ → ℝ, Summable b ∧ ∀ l z, z ∈ closedBall t r → ‖x z l‖ ≤ b l := by
  obtain ⟨S, hS, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht)
  let f := fun z => x (t + z)
  have hf : DifferentiableOn ℂ f (closedBall 0 S) := by
    refine hx.comp (differentiableOn_const _ |>.add differentiableOn_id) ?_
    intro z hz
    apply hsub
    simpa [mem_closedBall, dist_eq_norm] using hz
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) S).exists_bound_of_continuousOn hf.continuousOn
  have ha := (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let r := min 1 (S/4)
  have hr : 0 < r := by unfold r; positivity
  have hrS : r ≤ S/4 := min_le_right _ _
  let a : ℕ × ℤ → ℝ := fun p => r ^ p.1 * ‖coeff f p.1 p.2‖
  have has : Summable a := by
    refine (summable_prod_of_nonneg (fun p => by dsimp [a]; positivity)).mpr ⟨fun j =>
      ((sum_modes (coeff f j)).mul_left (r ^ j)).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun l => by dsimp [a]; positivity) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C)
    intro j
    change (∑' l, r ^ j * ‖coeff f j l‖) ≤ _
    rw [tsum_mul_left, (sum_modes _).tsum_eq]
    calc
      _ ≤ (S/4)^j * (C * (2/S)^j) :=
        mul_le_mul (pow_le_pow_left₀ hr.le hrS _) (cauchy_bound hS ha hC j)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_left_comm, ← mul_pow, show S/4 * (2/S) = 1/2 by field_simp; norm_num]
  have hb := (summable_prod_of_nonneg (f := a ∘ Prod.swap)
    (fun p => by dsimp [a]; positivity)).mp has.prod_symm
  refine ⟨r, hr, min_le_left _ _, (closedBall_subset_closedBall (by linarith : r ≤ S)).trans hsub,
    _, hb.2, ?_⟩
  intro l z hz
  have hz' : ‖z-t‖ ≤ r := mem_closedBall_iff_norm.mp hz
  have hsum := (mode l).hasSum (solution_hasSum ha
    (mem_ball_zero_iff.mpr (show ‖z-t‖ < S by linarith)))
  have eq : f (z-t) = x z := by simp [f]
  rw [eq] at hsum
  refine hsum.norm_le_of_bounded (hb.1 l).hasSum ?_
  intro j
  rw [map_smul, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' _) (norm_nonneg _)

/-- The value at each simple zero is fixed by continuity. -/
def removePole (a d : ℂ → ℂ) (z : ℂ) :=
  if d z = 0 then deriv a z / deriv d z else a z / d z

lemma analytic_removePole {a d : ℂ → ℂ} (ha : AnalyticAt ℂ a t) (hd : AnalyticAt ℂ d t)
    (hz : d t = 0 → a t = 0 ∧ deriv d t ≠ 0) : AnalyticAt ℂ (removePole a d) t := by
  by_cases h : d t = 0
  · obtain ⟨ha₀, hd₀⟩ := hz h
    have he : dslope d t t ≠ 0 := by rwa [dslope_same]
    refine (analyticAt_congr (f := fun z => dslope a t z / dslope d t z) ?_).mp
      ((ha.dslope t).div (hd.dslope t) he)
    filter_upwards [(hd.dslope t).continuousAt.eventually_ne he] with z hz'
    by_cases ht : z = t
    · simp [ht, removePole, h]
    rw [dslope_of_ne _ ht, slope_def_field, h, sub_zero] at hz'
    have hne : d z ≠ 0 := fun he' => hz' (by rw [he', zero_div])
    simp only [removePole, ite_eq_right hne, dslope_of_ne _ ht, slope_def_field, ha₀,
      h, sub_zero]
    field_simp
  refine (analyticAt_congr (f := fun z => a z / d z) ?_).mp (ha.div hd h)
  filter_upwards [hd.continuousAt.eventually_ne h] with z hz'
  simp [removePole, hz']


structure Divisor (d : ℂ → ℤ → ℂ) : Prop where
  sep : ∀ t, Separated (d t) (delta t / 2)
  diff : ∀ l, Differentiable ℂ (fun z => d z l)
  simple : ∀ l, l ≠ 0 → ∀ t, deriv (fun z => d z l) t ≠ 0
  zero : ∀ t, d t 0 = 0

lemma forward_divisor : Divisor forward := by
  refine ⟨forward_bound, ?_, ?_, by simp [forward]⟩
  · intro l; unfold forward; fun_prop
  intro l hl t
  have hd := (((hasDerivAt_id' t).const_mul (l : ℂ)).mul_const Complex.I).cexp.sub_const 1
  rw [show deriv (fun z => forward z l) t = _ from hd.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr hl) one_ne_zero) Complex.I_ne_zero)

lemma backward_divisor : Divisor backward := by
  refine ⟨backward_bound, ?_, ?_, by simp [backward]⟩
  · intro l; unfold backward; fun_prop
  intro l hl t
  have hd := (((hasDerivAt_id' t).const_mul ((-l : ℤ) : ℂ)).mul_const Complex.I).cexp.const_sub 1
  rw [show deriv (fun z => backward z l) t = _ from hd.deriv]
  exact neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hl)) one_ne_zero) Complex.I_ne_zero))

def putMode (l : ℤ) : ℂ →L[ℂ] B := lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 l

/-- Lift scalar analytic quotients to a single Banach-valued analytic function,
without reducing the domain. -/
theorem lift_modes (hU : IsOpen U) {x : ℂ → B} (hx : DifferentiableOn ℂ x U)
    {q : ℤ → ℂ → ℂ} (hq : ∀ l, DifferentiableOn ℂ (q l) U)
    (hb : ∀ l z, z ∈ U → z.im ≠ 0 → delta z * ‖q l z‖ ≤ 2 * ‖x z l‖) :
    ∃ y : ℂ → B, DifferentiableOn ℂ y U ∧ ∀ t ∈ U, ∀ l, y t l = q l t := by
  let v := fun l t => putMode l (q l t)
  let y := fun t => ∑' l, v l t
  have local_sum (t : ℂ) (ht : t ∈ U) :
      DifferentiableAt ℂ y t ∧ HasSum (fun l => v l t) (y t) := by
    obtain ⟨r, hr, hr', hu, b, hs, h⟩ := local_majorant hU hx ht
    have hb' (l : ℤ) (z : ℂ) (hz : z ∈ ball t (r/2)) :
        ‖v l z‖ ≤ (4 / (r/2)) * (2 * b l) := by
      have hi : closedBall z (r/2) ⊆ closedBall t r := by
        intro w hw
        rw [mem_closedBall] at hw ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle w z t]
      have hn : 0 ≤ b l := (norm_nonneg _).trans (h l t (mem_closedBall_self hr.le))
      dsimp only [v, putMode]
      rw [lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num)]
      have hh (w : ℂ) (hw : w ∈ closedBall t r) (hne : w.im ≠ 0) :
          delta w ^ 1 * ‖q l w‖ ≤ 2 * b l := by
        rw [pow_one]
        exact (hb l w (hu hw) hne).trans (mul_le_mul_of_nonneg_left (h l w hw) (by norm_num))
      simpa only [pow_one] using remove_loss (half_pos hr) (by linarith) hi
        (by positivity) one_ne_zero ((hq l).mono hu) hh
    have hv (l : ℤ) : DifferentiableOn ℂ (v l) (ball t (r/2)) :=
      (putMode l).differentiable.comp_differentiableOn
        ((hq l).mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall
          (half_le_self hr.le))).trans hu))
    have hg := (hs.mul_left 2).mul_left (4 / (r/2))
    exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hg hv isOpen_ball hb').differentiableAt
      (ball_mem_nhds t (half_pos hr)), (Summable.of_norm_bounded hg (fun l =>
      hb' l t (mem_ball_self (half_pos hr)))).hasSum⟩
  refine ⟨y, fun t ht => (local_sum t ht).1.differentiableWithinAt, ?_⟩
  intro t ht l
  change mode l (y t) = _
  refine ((mode l).hasSum (local_sum t ht).2).unique ?_
  have he : mode l (v l t) = q l t := lp.single_apply_self 1 l _
  rw [← he]
  refine hasSum_single l (fun i hi => ?_)
  exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) 1 i _ (Ne.symm hi)

theorem analytic_division {d : ℂ → ℤ → ℂ} (hd : Divisor d) (hU : IsOpen U)
    {x : ℂ → B} (hx : DifferentiableOn ℂ x U)
    (hz : ∀ t ∈ U, t.im = 0 → ∀ l, l ≠ 0 → d t l = 0 → x t l = 0) :
    ∃ y : ℂ → B, DifferentiableOn ℂ y U ∧ ∀ t ∈ U,
      y t 0 = 0 ∧ ∀ l, d t l * y t l = x t l - x t 0 * unitMode l := by
  let q := fun l : ℤ => if l = 0 then fun _ : ℂ => (0 : ℂ)
    else removePole (fun z => x z l) (fun z => d z l)
  have hn (t : ℂ) (ht : t ∈ U) (l : ℤ) (hl : l ≠ 0) (h : d t l = 0) : x t l = 0 := by
    apply hz t ht _ l hl h
    by_contra hne
    exact (norm_pos_iff.mp ((half_pos (delta_pos hne)).trans_le (hd.sep t l hl))) h
  have ha (l : ℤ) : DifferentiableOn ℂ (q l) U := by
    by_cases hl : l = 0
    · simp only [q, ite_eq_left hl]; exact differentiableOn_const _
    simp only [q, ite_eq_right hl]
    intro t ht
    exact (analytic_removePole (((mode l).differentiable.comp_differentiableOn hx).analyticAt
      (hU.mem_nhds ht)) ((hd.diff l).analyticAt t)
      (fun h => ⟨hn t ht l hl h, hd.simple l hl t⟩)).differentiableAt.differentiableWithinAt
  have eq (t : ℂ) (ht : t ∈ U) (l : ℤ) (hl : l ≠ 0) : d t l * q l t = x t l := by
    by_cases h : d t l = 0
    · rw [h, zero_mul, hn t ht l hl h]
    simp only [q, ite_eq_right hl, removePole, ite_eq_right h, mul_div_cancel₀ _ h]
  have hb (l : ℤ) (z : ℂ) (hz' : z ∈ U) (_ : z.im ≠ 0) :
      delta z * ‖q l z‖ ≤ 2 * ‖x z l‖ := by
    by_cases hl : l = 0
    · simp [q, hl]
    rw [← eq z hz' l hl, norm_mul]
    linarith [mul_le_mul_of_nonneg_right (hd.sep z l hl) (norm_nonneg (q l z))]
  obtain ⟨y, hy, hq⟩ := lift_modes hU hx ha hb
  refine ⟨y, hy, fun t ht => ⟨by rw [hq t ht]; simp [q], ?_⟩⟩
  intro l
  rw [hq t ht]
  by_cases hl : l = 0
  · simp [hl, q]
  rw [eq t ht l hl, unitMode_ne hl, mul_zero, sub_zero]

/-- At real resonances, continuity determines the missing value one mode at a
time. The real data need not belong to the chosen weighted Banach space. -/
lemma real_match {d : ℂ → ℤ → ℂ} (hd : Divisor d) {l : ℤ} (hl : l ≠ 0)
    {r : ℝ} {a b : ℝ → ℂ} (ha : ContinuousAt a r) (hb : ContinuousAt b r)
    (he : ∀ᶠ s : ℝ in 𝓝 r, d s l * a s = d s l * b s) : a r = b r := by
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] r) (𝓝 (r : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] r, d s l ≠ 0 := by
    by_cases h : d r l = 0
    · have h' : dslope (fun z => d z l) (r : ℂ) r ≠ 0 := by
        rw [dslope_same]; exact hd.simple l hl r
      have hc := (((hd.diff l).analyticAt (r : ℂ)).dslope r).continuousAt
      filter_upwards [hlim.eventually (hc.eventually_ne h'), self_mem_nhdsWithin] with s hs hs'
      have hsr : (s : ℂ) ≠ r := fun h => hs' (Complex.ofReal_injective h)
      intro hzero
      exact hs (by simp [dslope_of_ne _ hsr, slope_def_field, hzero, h])
    exact hlim.eventually ((hd.diff l).continuous.continuousAt.eventually_ne h)
  have eq : a =ᶠ[𝓝[≠] r] b := by
    filter_upwards [hn, he.filter_mono nhdsWithin_le_nhds] with s hs hs'
    exact mul_left_cancel₀ hs hs'
  exact tendsto_nhds_unique (ha.continuousWithinAt.tendsto.congr' eq)
    hb.continuousWithinAt.tendsto

theorem real_division {d : ℂ → ℤ → ℂ} (hd : Divisor d) (hU : IsOpen U)
    {x : ℂ → B} (hx : DifferentiableOn ℂ x U) (a : ℝ → ℤ → ℂ)
    (ha : ∀ r : ℝ, (r : ℂ) ∈ U → ∀ l, ContinuousAt (fun s => a s l) r)
    (he : ∀ r : ℝ, (r : ℂ) ∈ U → ∀ l, l ≠ 0 → d r l * a r l = x r l) :
    ∃ y : ℂ → B, DifferentiableOn ℂ y U ∧
      (∀ t ∈ U, y t 0 = 0 ∧ ∀ l, d t l * y t l = x t l - x t 0 * unitMode l) ∧
      ∀ r : ℝ, (r : ℂ) ∈ U → ∀ l, l ≠ 0 → y r l = a r l := by
  have hzero (t : ℂ) (ht : t ∈ U) (ht' : t.im = 0) (l : ℤ) (hl : l ≠ 0)
      (h : d t l = 0) : x t l = 0 := by
    have ht₀ : (t.re : ℂ) = t := by apply Complex.ext <;> simp [ht']
    have hh := he t.re (ht₀.symm ▸ ht) l hl
    rw [ht₀, h, zero_mul] at hh
    exact hh.symm
  obtain ⟨y, hy, h⟩ := analytic_division hd hU hx hzero
  refine ⟨y, hy, h, ?_⟩
  intro r hr l hl
  have hc : ContinuousAt (fun s : ℝ => y s l) r :=
    (mode l).continuous.continuousAt.comp
      ((hy.continuousOn.continuousAt (hU.mem_nhds hr)).comp Complex.continuous_ofReal.continuousAt)
  refine real_match hd hl hc (ha r hr l) ?_
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
    (hU.mem_nhds hr)] with s hs
  exact ((h s hs).2 l).trans (by rw [unitMode_ne hl, mul_zero, sub_zero, he s hs l hl])

abbrev Raw := (ℤ → ℂ) × (ℤ → ℂ)
def tracePair (w : B × B) : Raw := (w.1, w.2)

/-- The second clause is tested on any representative of the prescribed
momentum. Existence of that representative is proved by the first division. -/
structure RealEquations (r : ℝ) (M : B →L[ℂ] B) (x : B × B) (w : Raw) : Prop where
  zero : w.1 0 = 0
  second : ∀ l, l ≠ 0 → backward r l * w.2 l = x.2 l
  first : ∀ p : B, (∀ l, p l = w.2 l) → ∀ l, forward r l * w.1 l = (M p + x.1) l

def ContinuousModes (U : Set ℂ) (w : ℝ → Raw) : Prop :=
  ∀ r : ℝ, (r : ℂ) ∈ U → ∀ l, ContinuousAt (fun s => (w s).1 l) r ∧
    ContinuousAt (fun s => (w s).2 l) r

theorem extend_projected (hU : IsOpen U) {M : ℂ → B →L[ℂ] B}
    (hd : DifferentiableOn ℂ M U) (hm : ∀ t ∈ U, M t unitMode 0 ≠ 0)
    {x : ℂ → B × B} (hx : DifferentiableOn ℂ x U)
    {w : ℝ → Raw} (hw : ContinuousModes U w)
    (he : ∀ r : ℝ, (r : ℂ) ∈ U → RealEquations r (M r) (x r) (w r)) :
    ∃ v : ℂ → B × B, DifferentiableOn ℂ v U ∧ (∀ t ∈ U, Projected t (M t) (x t) (v t)) ∧
      ∀ r : ℝ, (r : ℂ) ∈ U → tracePair (v r) = w r := by
  obtain ⟨p, hp, hpe, hpr⟩ := real_division backward_divisor hU hx.snd
    (fun r => (w r).2) (fun r hr l => (hw r hr l).2) (fun r hr => (he r hr).second)
  let c := fun t => (M t (p t) + (x t).1) 0 / M t unitMode 0
  let P := fun t => p t - c t • unitMode
  have hc : DifferentiableOn ℂ c U :=
    (avg.differentiable.comp_differentiableOn ((hd.clm_apply hp).add hx.fst)).div
      (avg.differentiable.comp_differentiableOn (hd.clm_apply (differentiableOn_const _))) hm
  have hP : DifferentiableOn ℂ P U := hp.sub (hc.smul (differentiableOn_const _))
  let y := fun t => M t (P t) + (x t).1
  have hy : DifferentiableOn ℂ y U := (hd.clm_apply hP).add hx.fst
  have hy0 (t : ℂ) (ht : t ∈ U) : y t 0 = 0 := by
    dsimp only [y, P]
    rw [map_sub, map_smul]
    change M t (p t) 0 - c t * M t unitMode 0 + (x t).1 0 = 0
    rw [show c t * M t unitMode 0 = M t (p t) 0 + (x t).1 0 from div_mul_cancel₀ _ (hm t ht)]
    ring
  have hPr (r : ℝ) (hr : (r : ℂ) ∈ U) (l : ℤ) : P r l = (w r).2 l := by
    let b := (w r).2 0
    have hrep (i : ℤ) : (p r + b • unitMode : B) i = (w r).2 i := by
      change p r i + b * unitMode i = _
      by_cases hi : i = 0
      · simp [hi, (hpe r hr).1, b]
      rw [unitMode_ne hi, mul_zero, add_zero, hpr r hr i hi]
    have hz := (he r hr).first _ hrep 0
    rw [map_add, map_smul, forward_divisor.zero, zero_mul] at hz
    change 0 = M r (p r) 0 + b * M r unitMode 0 + (x r).1 0 at hz
    have hcr : c r = -b := by
      apply (div_eq_iff (hm r hr)).mpr
      change M r (p r) 0 + (x r).1 0 = _
      linear_combination -hz
    rw [show P r = p r + b • unitMode by simp [P, hcr]]
    exact hrep l
  obtain ⟨u, hu, hue, hur⟩ := real_division forward_divisor hU hy
    (fun r => (w r).1) (fun r hr l => (hw r hr l).1)
    (fun r hr l _ => (he r hr).first _ (hPr r hr) l)
  refine ⟨fun t => (u t, P t), hu.prodMk hP, ?_, ?_⟩
  · intro t ht
    refine ⟨(hue t ht).1, fun l => ((hue t ht).2 l).trans ?_, ?_⟩
    · rw [hy0 t ht, zero_mul, sub_zero]
    intro l
    change backward t l * (p t l - c t * unitMode l) = _
    by_cases hl : l = 0
    · simp [hl, backward]
    rw [unitMode_ne hl, mul_zero, sub_zero, mul_zero, sub_zero]
    simpa only [unitMode_ne hl, mul_zero, sub_zero] using (hpe t ht).2 l
  · intro r hr
    refine Prod.ext (funext fun l => ?_) (funext (hPr r hr))
    by_cases hl : l = 0
    · change u r l = _
      rw [hl, (hue r hr).1, (he r hr).zero]
    exact hur r hr l hl

end PrimePeriod.Converge

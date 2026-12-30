-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeDivision
public import PrimePeriod.ConvergeJoint
public import PrimePeriod.ConvergePhase

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Theorem 1.1, joint convergence. The input from the edge and the previous
formal construction is isolated below. The real series is supplied mode by mode,
with no uniform strip or common step neighborhood assumed for its coefficients.
All analytic estimates in the amplitude and step variables are conclusions. -/

abbrev State := B × B
abbrev Multiplier := ℂ → B →L[ℂ] B
abbrev Nonlinearity := ℂ → ℂ → State → State
abbrev Jet := (j : ℕ) → ℂ → (Fin j → State) → State
abbrev FormalData := ℕ → ℝ → Raw

/-- (edge analysis). Give the Banach realizations of multiplication
by 1/k and of (F,G) on the fixed strip and verify these uniform local estimates.
No division or estimate for an inverse at real steps is part of this input. -/
structure EdgeBounds (U : Set ℂ) (M : Multiplier) (F : Nonlinearity)
    (m μ H R : ℝ) : Prop where
  mpos : 0 < m
  μpos : 0 < μ
  Hpos : 0 < H
  Rpos : 0 < R
  hol : DifferentiableOn ℂ M U
  nonzero : ∀ t ∈ U, M t unitMode 0 ≠ 0
  mult : ∀ t ∈ U, ‖M t‖ ≤ m
  mean : ∀ t ∈ U, ‖M t unitMode 0‖⁻¹ ≤ μ
  estimates : ∀ t ∈ U, Estimates (F t) H R

/-- (finite Taylor substitution). J is the order j coefficient
of the two undivided nonlinearities. Its arguments stop at j-1. -/
structure TaylorRule (U : Set ℂ) (F : Nonlinearity) (J : Jet) : Prop where
  hol : ∀ j (v : Fin j → ℂ → State), (∀ i, DifferentiableOn ℂ (v i) U) →
    DifferentiableOn ℂ (fun t => J j t (fun i => v i t)) U
  subst : ∀ t ∈ U, ∀ f : ℂ → State, AnalyticAt ℂ f 0 → f 0 = 0 → ∀ j,
    coeff (fun s => F t s (f s)) j = J j t (fun i => coeff f i.val)

/-- (formal stationarity after mean normalization). Each equation
is required only when lower coefficients have representatives in B. The mean
of G is included, for later recovery of the unprojected equation. -/
structure FormalSolution (U : Set ℂ) (M : Multiplier) (J : Jet) (a : FormalData) : Prop where
  cont : ∀ j, ContinuousModes U (a j)
  init : ∀ r : ℝ, (r : ℂ) ∈ U → a 0 r = 0
  eqns : ∀ j (r : ℝ), (r : ℂ) ∈ U → ∀ v : Fin j → State,
    (∀ i, tracePair (v i) = a i.val r) →
    RealEquations r (M r) (J j r v) (a j r) ∧ (J j r v).2 0 = 0

variable {U : Set ℂ} {M : Multiplier} {F : Nonlinearity} {J : Jet} {a : FormalData}
variable {m μ H R : ℝ}

lemma coeff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    coeff (L ∘ f) j = L (coeff f j) := by
  rw [coeff, coeff, map_smul, iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left
      (hf.contDiffAt (n := j)) le_rfl]
  rfl

/-- The equations needed when comparing the fixed point to the real series.
Here the fixed point is an arbitrary local germ, with no coefficient estimate. -/
structure Germ (T : State →L[ℂ] State) (N : ℂ → State → State) (f : ℂ → State) : Prop where
  hol : AnalyticAt ℂ f 0
  init : f 0 = 0
  rhs : AnalyticAt ℂ (fun s => N s (f s)) 0
  eqn : ∀ᶠ s in 𝓝 (0 : ℂ), f s = T (N s (f s))

lemma Germ.recursion {t : ℂ} (ht : t ∈ U) (hJ : TaylorRule U F J)
    {T : State →L[ℂ] State} {f : ℂ → State} (hg : Germ T (F t) f) (j : ℕ) :
    coeff f j = T (J j t (fun i => coeff f i.val)) := by
  rw [← hJ.subst t ht f hg.hol hg.init j, ← coeff_comp _ hg.rhs]
  have he : f =ᶠ[𝓝 0] T ∘ (fun s => F t s (f s)) := hg.eqn
  rw [coeff, coeff, he.iteratedDeriv_eq j]

/-- Induction without loss of domain. The comparison at nonreal steps uses
only finite jets, and real resonances are handled by analytic division. -/
theorem extend_series (hU : IsOpen U) (hM : DifferentiableOn ℂ M U)
    (hm : ∀ t ∈ U, M t unitMode 0 ≠ 0) (hJ : TaylorRule U F J)
    (ha : FormalSolution U M J a) (j : ℕ) :
    ∃ w : ℂ → State, DifferentiableOn ℂ w U ∧
      (∀ r : ℝ, (r : ℂ) ∈ U → tracePair (w r) = a j r) ∧
      ∀ t ∈ U, ∀ ht : t.im ≠ 0, ∀ f, Germ (inverse ht (M t)) (F t) f → w t = coeff f j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    choose v hv hr hc using fun i : Fin j => ih i.val i.isLt
    have hx := hJ.hol j v hv
    obtain ⟨w, hw, he, hreal⟩ := extend_projected hU hM hm hx (ha.cont j)
      (fun r hr' => (ha.eqns j r hr' (fun i => v i r) (fun i => hr i r hr')).1)
    refine ⟨w, hw, hreal, ?_⟩
    intro t ht hn f hf
    have hv' : (fun i => v i t) = (fun i : Fin j => coeff f i.val) :=
      funext fun i => hc i t ht hn f hf
    rw [hf.recursion ht hJ j, ← hv']
    exact (he t ht).unique (inverse_spec hn (hm t ht) _) (nonreal_nonresonant hn) (hm t ht)

theorem off_axis (h : EdgeBounds U M F m μ H R) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ t ∈ U, ∀ ht : t.im ≠ 0, ∃ f, Germ (inverse ht (M t)) (F t) f ∧
      ∀ j, ‖coeff f j‖ ≤ A * (D / delta t ^ 4)^j := by
  have hm := h.mpos
  have hμ := h.μpos
  have hC : 0 < inverseConstant m μ := by unfold inverseConstant momentumConstant; positivity
  obtain ⟨A, c, hA, hc, hR, hcA, hA', hc'⟩ := choose_radii hC h.Hpos h.Rpos
  refine ⟨A, 2/c, hA, by positivity, ?_⟩
  intro t ht hn
  have hd := delta_pos hn
  have hd' := delta_le t
  have hF := h.estimates t ht
  have hT := inverse_bound hn (h.mult t ht) (h.mean t ht)
  have hcon := scaled_contraction hC h.Hpos hA hc hR hcA hA' hc' hd hd' hF hT
  let r := A * delta t ^ 2
  let S := c * delta t ^ 4
  have hr : 0 < r := by unfold r; positivity
  have hS : 0 < S := by unfold S; positivity
  have hra : r ≤ A := mul_le_of_le_one_right hA.le (pow_le_one₀ hd.le hd')
  have hsr : S ≤ R := (mul_le_of_le_one_right hc.le (pow_le_one₀ hd.le hd')).trans
    (hcA.trans hR)
  obtain ⟨f, hf, hb, _⟩ := hcon.solution hr
  have h0 : (0 : ℂ) ∈ closedBall 0 S := mem_closedBall_self hS.le
  have hF0 : F t 0 0 = 0 := by
    have h0' := hF.size 0 (by simpa using h.Rpos.le) 0 (by simpa using h.Rpos.le)
    simpa using h0'
  have hf0 : f 0 = 0 := hcon.unique h0 (hb _ h0).1 (mem_closedBall_self hr.le)
    (hb _ h0).2 (by simp [hF0])
  have hdif : DifferentiableOn ℂ (fun s => F t s (f s)) (ball 0 S) := by
    refine hF.diff.comp (differentiableOn_id.prodMk hf.differentiableOn) ?_
    intro s hs
    exact ⟨closedBall_subset_closedBall hsr (ball_subset_closedBall hs),
      closedBall_subset_closedBall (hra.trans hR) (hb _ (ball_subset_closedBall hs)).1⟩
  refine ⟨f, ⟨hf _ (mem_ball_self hS), hf0, hdif.analyticAt (ball_mem_nhds _ hS), ?_⟩, ?_⟩
  · filter_upwards [closedBall_mem_nhds (0 : ℂ) hS] with s hs
    exact (hb _ hs).2.symm
  intro j
  refine (cauchy_bound hS hf (fun s hs => mem_closedBall_zero_iff.mp (hb _ hs).1) j).trans ?_
  rw [show 2 / S = 2 / c / delta t ^ 4 by unfold S; field_simp]
  exact mul_le_mul_of_nonneg_right hra (by positivity)

/-- The series of both unknowns converges jointly on a product neighborhood
of any compact K. Its coefficients give exactly the prescribed real modes. -/
theorem joint_convergence (hU : IsOpen U) (h : EdgeBounds U M F m μ H R)
    (hJ : TaylorRule U F J) (ha : FormalSolution U M J a)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set ℂ) (A D S : ℝ) (w : ℕ → ℂ → State) (f : ℂ × ℂ → State),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < A ∧ 0 < D ∧ 0 < S ∧
      (∀ j, DifferentiableOn ℂ (w j) U) ∧
      (∀ j (r : ℝ), (r : ℂ) ∈ U → tracePair (w j r) = a j r) ∧
      (∀ j t, t ∈ V → ‖w j t‖ ≤ A * D ^ j) ∧
      AnalyticOnNhd ℂ f (V ×ˢ ball 0 S) ∧
      ∀ t ∈ V, ∀ s ∈ ball (0 : ℂ) S, HasSum (fun j => s ^ j • w j t) (f (t,s)) := by
  choose w hw hr hc using extend_series hU h.hol h.nonzero hJ ha
  obtain ⟨A, D, hA, hD, off⟩ := off_axis h
  have hb (j : ℕ) (t : ℂ) (ht : t ∈ U) (hn : t.im ≠ 0) :
      ‖w j t‖ ≤ A * (D / delta t ^ 4)^j := by
    obtain ⟨f, hf, hbound⟩ := off t ht hn
    rw [hc j t ht hn f hf]
    exact hbound j
  obtain ⟨r, hpos, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, L, hC, hL, hcpt⟩ :=
    compact_bounds hU (hK.cthickening (r := r)) hsub hw hA hD hb
  have hi : thickening r K ⊆ cthickening r K := thickening_subset_cthickening _ _
  obtain ⟨f, hf, hs⟩ := joint_series isOpen_thickening
    (fun j => (hw j).mono (hi.trans hsub)) hC hL (fun j t ht => hcpt j t (hi ht))
  exact ⟨thickening r K, C, L, 1/(4*L), w, f, isOpen_thickening, self_subset_thickening hpos K,
    hi.trans hsub, hC, hL, by positivity, hw, hr, fun j t ht => hcpt j t (hi ht), hf, hs⟩

/-- Recover actual Taylor coefficients from the convergent series, using only
the convergence on the open disk. -/
lemma coeff_of_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {w : ℕ → E} {S : ℝ} (hS : 0 < S)
    (hs : ∀ s ∈ ball (0 : ℂ) S, HasSum (fun j => s ^ j • w j) (f s)) (j : ℕ) :
    coeff f j = w j := by
  let p : FormalMultilinearSeries ℂ ℂ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (w n)
  let r : ℝ≥0 := ⟨S / 2, (half_pos hS).le⟩
  have hr : 0 < r := half_pos hS
  have hrS : (r : ℝ) < S := half_lt_self hS
  have hp : HasFPowerSeriesOnBall f p 0 r := by
    refine ⟨p.le_radius_of_tendsto (l := 0) ?_, by positivity, ?_⟩
    · have hz : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) S := by
        simpa [mem_ball_zero_iff, Complex.norm_real] using hrS
      have hm := (hs _ hz).summable.tendsto_atTop_zero.norm
      simpa [p, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow,
        Complex.norm_real, mul_comm] using hm
    · intro z hz
      rw [Metric.eball_coe] at hz
      simpa [p, ContinuousMultilinearMap.mkPiRing_apply] using hs z (ball_subset_ball hrS.le hz)
  rw [coeff, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 j, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (by exact_mod_cast j.factorial_ne_zero : (j.factorial : ℂ) ≠ 0)]
  simp [p, ContinuousMultilinearMap.mkPiRing_apply]

/-- The unprojected equations include the zero frequency of the second line. -/
def Full (t : ℂ) (M : B →L[ℂ] B) (x w : State) : Prop :=
  w.1 0 = 0 ∧
  (∀ l, forward t l * w.1 l = (M w.2 + x.1) l) ∧
  (∀ l, backward t l * w.2 l = x.2 l)

lemma sum_full {w x : ℕ → State} {s t : ℂ} {N : B →L[ℂ] B} {W X : State}
    (hw : HasSum (fun j => s^j • w j) W) (hx : HasSum (fun j => s^j • x j) X)
    (he : ∀ j, Full t N (x j) (w j)) : Full t N X W := by
  let fst := ContinuousLinearMap.fst ℂ B B
  let snd := ContinuousLinearMap.snd ℂ B B
  refine ⟨?_, ?_, ?_⟩
  · refine ((avg.comp fst).hasSum hw).unique ?_
    simp only [map_smul, ContinuousLinearMap.comp_apply]
    change HasSum (fun j => s ^ j • (w j).1 0) 0
    simp [fun j => (he j).1]
  · intro l
    let L := (forward t l) • (mode l).comp fst - (mode l).comp (N.comp snd)
    let G := (mode l).comp fst
    have he' (j : ℕ) : L (w j) = G (x j) := by
      change forward t l * (w j).1 l - N (w j).2 l = (x j).1 l
      rw [(he j).2.1 l]
      exact add_sub_cancel_left _ _
    have h : L W = G X := (L.hasSum hw).unique (by
      simpa only [map_smul, he'] using (G.hasSum hx))
    change forward t l * W.1 l - N W.2 l = X.1 l at h
    change _ = N W.2 l + X.1 l
    linear_combination h
  intro l
  let L := (backward t l) • (mode l).comp snd
  let G := (mode l).comp snd
  have he' (j : ℕ) : L (w j) = G (x j) := (he j).2.2 l
  have h : L W = G X := (L.hasSum hw).unique (by
    simpa only [map_smul, he'] using (G.hasSum hx))
  exact h

lemma tracePair_injective : Function.Injective tracePair := by
  intro x y h
  exact Prod.ext (lp.ext (congrArg Prod.fst h)) (lp.ext (congrArg Prod.snd h))

/-- Recovery of the discarded mean at real steps. -/
theorem full_real (h : EdgeBounds U M F m μ H R) (hJ : TaylorRule U F J)
    (ha : FormalSolution U M J a) {r : ℝ} (hr : (r : ℂ) ∈ U)
    {w : ℕ → State} (hw : ∀ j, tracePair (w j) = a j r)
    {f : ℂ → State} {S : ℝ} (hS : 0 < S) (hSR : S ≤ R)
    (hf : AnalyticOnNhd ℂ f (ball 0 S))
    (hs : ∀ s ∈ ball (0 : ℂ) S, HasSum (fun j => s^j • w j) (f s))
    (hb : ∀ s ∈ ball (0 : ℂ) S, ‖f s‖ ≤ R)
    (s : ℂ) (hmem : s ∈ ball (0 : ℂ) S) :
    Full r (M r) (F r s (f s)) (f s) := by
  have h0 : f 0 = 0 := by
    have hh := coeff_of_sum hS hs 0
    have hw0 : w 0 = 0 := tracePair_injective ((hw 0).trans (ha.init r hr))
    simpa [coeff, hw0] using hh
  let g := fun z => F r z (f z)
  have hg : DifferentiableOn ℂ g (ball 0 S) := by
    refine (h.estimates r hr).diff.comp (differentiableOn_id.prodMk hf.differentiableOn) ?_
    intro z hz
    exact ⟨closedBall_subset_closedBall hSR (ball_subset_closedBall hz),
      mem_closedBall_zero_iff.mpr (hb z hz)⟩
  refine sum_full (hs s hmem) (solution_hasSum (hg.analyticOnNhd isOpen_ball) hmem) ?_
  intro j
  have eq : coeff g j = J j r (fun i => w i.val) := by
    rw [show coeff g j = _ from hJ.subst _ hr f (hf 0 (mem_ball_self hS)) h0 j]
    simp only [coeff_of_sum hS hs]
  rw [eq]
  obtain ⟨he, hmean⟩ := ha.eqns j r hr (fun i => w i.val) (fun i => hw i.val)
  rw [← hw j] at he
  refine ⟨he.zero, he.first _ (fun _ => rfl), ?_⟩
  intro l
  by_cases hl : l = 0
  · rw [hl, backward_divisor.zero, zero_mul, hmean]
  exact he.second l hl

/-- Joint solution on a product neighborhood of a compact set of real steps.
It realizes the formal coefficients and solves the *full* equations (convsys)
simultaneously at all nearby real steps on a single amplitude disk. -/
theorem joint_solution (hU : IsOpen U) (h : EdgeBounds U M F m μ H R)
    (hJ : TaylorRule U F J) (ha : FormalSolution U M J a)
    {K : Set ℝ} (hK : IsCompact K) (hKU : ∀ r ∈ K, (r : ℂ) ∈ U) :
    ∃ (V : Set ℂ) (S : ℝ) (f : ℂ × ℂ → State),
      IsOpen V ∧ (∀ r ∈ K, (r : ℂ) ∈ V) ∧ V ⊆ U ∧ 0 < S ∧ S ≤ R ∧
      (∀ t ∈ V, ∀ s ∈ ball (0 : ℂ) S, ‖f (t,s)‖ ≤ R) ∧
      AnalyticOnNhd ℂ f (V ×ˢ ball 0 S) ∧
      ∀ r : ℝ, (r : ℂ) ∈ V →
        f (r,0) = 0 ∧ (∀ j, tracePair (coeff (fun z => f (r,z)) j) = a j r) ∧
        ∀ s ∈ ball (0 : ℂ) S, Full r (M r) (F r s (f (r,s))) (f (r,s)) := by
  have hK' := hK.image Complex.continuous_ofReal
  obtain ⟨V, _, _, S, w, f, ho, hv, hu, _, _, hS, _, hw, _, hf, hsum⟩ :=
    joint_convergence hU h hJ ha hK' (Set.image_subset_iff.mpr hKU)
  have h0 (r : ℝ) (hr : (r : ℂ) ∈ V) : f (r,0) = 0 := by
    have hw0 : w 0 r = 0 := tracePair_injective
      ((hw 0 r (hu hr)).trans (ha.init r (hu hr)))
    have hh := coeff_of_sum (f := fun z => f (r,z)) hS (hsum _ hr) 0
    simpa [coeff, hw0] using hh
  have hopen := hf.continuousOn.isOpen_inter_preimage (ho.prod isOpen_ball)
    (isOpen_ball (x := (0 : State)) (ε := R))
  have hsub : (Complex.ofReal '' K) ×ˢ ({0} : Set ℂ) ⊆
      (V ×ˢ ball 0 S) ∩ f ⁻¹' ball 0 R := by
    rintro ⟨z,s⟩ ⟨⟨r, hr, rfl⟩, hs⟩
    change s = 0 at hs
    have hr' := hv (mem_image_of_mem _ hr)
    subst s
    exact ⟨⟨hr', mem_ball_self hS⟩, by
      change f (r,0) ∈ ball 0 R
      rw [h0 r hr']; exact mem_ball_self h.Rpos⟩
  obtain ⟨W, T, hW, hT, hKW, ht, hwt⟩ :=
    generalized_tube_lemma hK' isCompact_singleton hopen hsub
  obtain ⟨d, hd, hdT⟩ := Metric.isOpen_iff.mp hT 0 (ht (mem_singleton _))
  let e := min R (min d S)
  have he : 0 < e := lt_min h.Rpos (lt_min hd hS)
  have hde : ball (0 : ℂ) e ⊆ T := (ball_subset_ball (show e ≤ d from
    (min_le_right _ _).trans (min_le_left _ _))).trans hdT
  have hse : ball (0 : ℂ) e ⊆ ball 0 S := ball_subset_ball
    ((min_le_right _ _).trans (min_le_right _ _))
  have hb (t : ℂ) (ht' : t ∈ W ∩ V) (s : ℂ) (hs' : s ∈ ball 0 e) :
      ‖f (t,s)‖ ≤ R :=
    (mem_ball_zero_iff.mp (show f (t,s) ∈ ball 0 R from
      (hwt (show (t,s) ∈ W ×ˢ T from ⟨ht'.1, hde hs'⟩)).2)).le
  refine ⟨W ∩ V, e, f, hW.inter ho, fun r hr => ⟨hKW (mem_image_of_mem _ hr),
    hv (mem_image_of_mem _ hr)⟩, inter_subset_right.trans hu, he, min_le_left _ _, hb,
    hf.mono (Set.prod_mono inter_subset_right hse), ?_⟩
  intro r hr
  have hs (s : ℂ) (hs' : s ∈ ball 0 e) := hsum _ hr.2 s (hse hs')
  have ha' : AnalyticOnNhd ℂ (fun z : ℂ => f (r,z)) (ball 0 e) := by
    intro s hs'
    exact (hf (r,s) ⟨hr.2, hse hs'⟩).comp₂ analyticAt_const analyticAt_id
  refine ⟨h0 _ hr.2, fun j => ?_, full_real h hJ ha (hu hr.2)
    (fun j => hw j r (hu hr.2)) he (min_le_left _ _) ha' hs (hb _ hr)⟩
  · rw [coeff_of_sum (f := fun z => f (r,z)) he hs j]
    exact hw j r (hu hr.2)

/-! ## Equations in the original edge coordinates

These definitions express the equations in the original coordinates. The theorems
below transfer the Banach results to phase variables given these inputs.
The interval I and amplitude radius S below refer to a local product
on which the relevant edge operations are defined. -/

namespace Evaluation

abbrev Edge := ℝ → ℝ → ℝ → ℝ → ℝ
abbrev Field := ℝ → ℝ → ℝ → ℝ

def realPhase (ρ : ℝ) (v : B) : Prop := ∀ y, (phase ρ v y).im = 0

def readPhase (ρ : ℝ) (v : B) (y : ℝ) := (phase ρ v y).re

/-- Realize the multiplier and lifted nonlinearities of EdgeBounds
from the actual L. The argument order of L is y,d,z,t. -/
def EdgeRealization (L : Edge) (k : ℝ → ℝ → ℝ) (lam ρ R : ℝ)
    (I : Set ℝ) (M : Multiplier) (F : Nonlinearity) : Prop :=
  0 < ρ ∧ ∀ t ∈ I,
    (∀ (v : B) (y : ℝ), (k y t : ℂ) * phase ρ (M t v) y = phase ρ v y) ∧
    ∀ s : ℝ, |s| ≤ R → ∀ w : State, ‖w‖ ≤ R →
      realPhase ρ w.1 → realPhase ρ w.2 →
      let x := F t s w
      realPhase ρ x.1 ∧ realPhase ρ x.2 ∧
      ∀ y : ℝ,
        let u := readPhase ρ w.1 y
        let p := readPhase ρ w.2 y
        let d := readPhase ρ (M t w.2 + x.1) y
        let edge := fun u' d' => L (y+u') d' (s * Real.exp (lam*u')) t
        p = -deriv (edge u) d ∧ readPhase ρ x.2 y = -deriv (fun a => edge a d) u

/-- Evaluate the jointly analytic Banach solutions (displacement,
momentum and primitive) as real analytic periodic fields. -/
def PhaseRealization (ρ S : ℝ) (I : Set ℝ) (v : ℂ × ℂ → B) (a : Field) : Prop :=
  ∀ y z t : ℝ, t ∈ I → |z| < S →
    phase ρ (v (t,z)) y = (a y z t : ℂ) ∧
    a (y + 2*Real.pi) z t = a y z t ∧
    AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => a q.1 q.2.1 q.2.2) (y,z,t)

/-- Check the reality of the formal data and its preservation by the
series reconstruction on real steps. -/
def Reality (ρ S : ℝ) (I : Set ℝ) (v : ℂ × ℂ → B) : Prop :=
  ∀ t ∈ I, ∀ z : ℝ, |z| < S → realPhase ρ (v (t,z))

/-- With reality checked, the Fourier evaluation produces all three real
variables jointly, and preserves the exact phase period. -/
theorem reconstruct {ρ S : ℝ} {I : Set ℝ} {v : ℂ × ℂ → B} {V : Set (ℂ × ℂ)}
    (hρ : 0 < ρ) (hv : AnalyticOnNhd ℂ v V)
    (hV : ∀ t ∈ I, ∀ z : ℝ, |z| < S → ((t : ℂ),(z : ℂ)) ∈ V)
    (hr : Reality ρ S I v) :
    PhaseRealization ρ S I v (fun y z t => readPhase ρ (v (t,z)) y) := by
  intro y z t ht hz
  constructor
  · apply Complex.ext
    · simp [readPhase]
    · simp [hr t ht z hz y]
  constructor
  · exact congrArg Complex.re (phase_periodic (ρ := ρ) (v (t,z)) y)
  let g : ℝ × ℝ × ℝ → ℂ × ℂ × ℂ :=
    fun q => ((q.1 : ℂ), (q.2.2 : ℂ), (q.2.1 : ℂ))
  have hg : AnalyticAt ℝ g (y,z,t) := by
    have h₁ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => (q.1 : ℂ)) (y,z,t) :=
      (Complex.ofRealCLM.analyticAt _).comp analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ)) (y,z,t) :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
    have h₃ : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ)) (y,z,t) :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
    exact h₁.prod (h₂.prod h₃)
  have hy : (y : ℂ) ∈ strip ρ := by simpa [strip] using half_pos hρ
  have ha := phase_analytic hρ hv (g (y,z,t)) ⟨hy, hV t ht z hz⟩
  simp only [readPhase, phase_eq hρ]
  exact (Complex.reCLM.analyticAt _).comp (ha.restrictScalars.comp hg)

/-- Transfer the full Fourier equations back to the two physical momentum
identities, using the specific edge realization. -/
theorem physical_equations {L : Edge} {k : ℝ → ℝ → ℝ} {lam ρ R : ℝ}
    {I : Set ℝ} {M : Multiplier} {F : Nonlinearity}
    (hL : EdgeRealization L k lam ρ R I M F)
    {t s : ℝ} (ht : t ∈ I) (hs : |s| ≤ R)
    {w : State} (hw : ‖w‖ ≤ R) (hu : realPhase ρ w.1) (hp : realPhase ρ w.2)
    (he : Full t (M t) (F t s w) w) (y : ℝ) :
    let u := readPhase ρ w.1
    let p := readPhase ρ w.2
    let d := u (y+t) - u y
    let edge := fun u' d' => L (y+u') d' (s * Real.exp (lam*u')) t
    p y = -deriv (edge (u y)) d ∧
      p y - p (y-t) = -deriv (fun a => edge a d) (u y) := by
  have h := ((hL.2 t ht).2 s hs w hw hu hp).2.2 y
  have h₁ := congrArg Complex.re (phase_difference hL.1 he.2.1 y)
  have hb (l : ℤ) : forward ((-t : ℝ) : ℂ) l * w.2 l = (-(F t s w).2 : B) l := by
    change _ = -((F t s w).2 l)
    rw [← he.2.2, forward, backward, Complex.ofReal_neg, Int.cast_neg]
    rw [show (l : ℂ) * -(t : ℂ) = -(l : ℂ) * t by ring]
    ring
  have h₂ := phase_difference hL.1 hb y
  rw [← sub_eq_add_neg, phase_eq hL.1 (-(F t s w).2), map_neg,
    ← phase_eq hL.1] at h₂
  have h₂' := congrArg Complex.re (show phase ρ w.2 y - phase ρ w.2 (y-t) =
      phase ρ (F t s w).2 y by linear_combination -h₂)
  dsimp only [readPhase] at h ⊢
  rw [Complex.sub_re] at h₁ h₂'
  rw [h₁, h₂']
  exact h


/-- Real coefficients suffice for reality of the solution. This test requires
no conjugation identity at nonreal values of the amplitude. -/
theorem reality_of_coefficients {ρ S : ℝ} {I : Set ℝ} {v : ℂ × ℂ → B}
    (hρ : 0 < ρ)
    (hv : ∀ t ∈ I, AnalyticOnNhd ℂ (fun z => v (t,z)) (ball 0 S))
    (hc : ∀ t ∈ I, ∀ j, realPhase ρ (coeff (fun z => v (t,z)) j)) :
    Reality ρ S I v := by
  intro t ht z hz y
  have hmem : (z : ℂ) ∈ ball 0 S := by simpa [mem_ball_zero_iff] using hz
  have hs := (evaluator ρ y).hasSum (solution_hasSum (hv t ht) hmem)
  rw [phase_eq hρ]
  apply (Complex.imCLM.hasSum hs).unique
  have he (j : ℕ) : (evaluator ρ y (coeff (fun z => v (t,z)) j)).im = 0 := by
    rw [← phase_eq hρ]
    exact hc t ht j y
  have term (j : ℕ) :
      Complex.imCLM (evaluator ρ y ((z : ℂ) ^ j • coeff (fun z => v (t,z)) j)) = 0 := by
    rw [map_smul]
    simp [Complex.mul_im, he, ← Complex.ofReal_pow]
  simp only [term]
  exact hasSum_zero

end Evaluation

end PrimePeriod.Converge

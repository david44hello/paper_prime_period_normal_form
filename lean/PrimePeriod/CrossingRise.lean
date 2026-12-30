-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.Crossing

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Crossing

/-!
# Sharp rising competitors

The theorem `PrimePeriod.Crossing.comparisonGap` proves the comparison
estimate in Section 3 of .

* `Rise.clock_arc` inverts the clock and meets the moving slow arc.
  `Rise.splice_cost` passes the two arc bounds to a periodic Lipschitz test.
* `Rise.speed_bound` uses q(Z,h,|D|) + R^(1/3) on the whole rise. The
  inverse clock is continuously differentiable. The extra cost is negligible
  since 1/3 < beta n. `Rise.slow_limit` gives the slow cost at the side scale.
* `Rise.comparison_of_total` assembles the loops given a bound for the
  frozen integral. `Rise.total` proves that bound using a finite cover.
  `Rise.charge_sum` counts the largest strict peaks once per period and
  `Rise.saturated_cost` bounds each saturated interval at its own order.
-/

open Asymptotics
namespace Rise

variable {μ T a b u v τ : ℝ} {H D : ℝ → ℝ} {N n d j : ℕ}

/-- Repeat an arc whose endpoint values agree, preserving the Lipschitz constant. -/
theorem repeat_arc (hT : 0 < T) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc 0 T)) (he : w T = w 0) :
    ∃ f, Loop T f ∧ EqOn f w (Icc 0 T) := by
  let m := toIcoMod hT 0
  have hm : ∀ x, m x ∈ Ico 0 T := toIcoMod_mem_Ico' hT
  have hm' : ∀ x, m x ∈ Icc 0 T := fun x => Ico_subset_Icc_self (hm x)
  have hp : Function.Periodic m T := toIcoMod_periodic hT 0
  have hfix : ∀ x ∈ Ico 0 T, m x = x :=
    fun x hx => (toIcoMod_eq_self hT).2 (by simpa using hx)
  have bound : ∀ x y, x ≤ y → dist (w (m x)) (w (m y)) ≤ K * dist x y := by
    intro x y hxy
    let z := m x + (y-x)
    have hz : 0 ≤ z := add_nonneg (hm x).1 (sub_nonneg.mpr hxy)
    have hzy : m z = m y := by
      apply (toIcoMod_eq_toIcoMod hT).mpr
      use toIcoDiv hT 0 x
      unfold z m
      rw [show y - (toIcoMod hT 0 x + (y-x)) = x - toIcoMod hT 0 x by ring,
          self_sub_toIcoMod]
    have hx := hm' x
    have hy := hm' y
    have hxy' := hw.dist_le_mul _ hx _ hy
    rw [Real.dist_eq x y, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [Real.dist_eq (m x)] at hxy'
    by_cases hlong : T ≤ y-x
    · exact hxy'.trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1,hx.2]⟩) K.coe_nonneg)
    by_cases hlt : z < T
    · have e : m y = z := hzy.symm.trans (hfix z ⟨hz,hlt⟩)
      rw [e] at hxy' ⊢
      rw [show m x - z = -(y-x) by unfold z; ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hxy)] at hxy'
      exact hxy'
    have ht : z-T ∈ Ico 0 T := ⟨by linarith,by unfold z; linarith [hx.2]⟩
    have hz' : m y = z-T := hzy.symm.trans ((hp.sub_eq z).symm.trans (hfix _ ht))
    have h1 := hw.dist_le_mul _ hx T ⟨hT.le,le_rfl⟩
    have h2 := hw.dist_le_mul 0 ⟨le_rfl,hT.le⟩ _ hy
    rw [he, Real.dist_eq (m x), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)] at h1
    rw [Real.dist_eq (0:ℝ), zero_sub, abs_neg, abs_of_nonneg hy.1] at h2
    apply (dist_triangle _ (w 0) _).trans
    apply (add_le_add h1 h2).trans
    rw [hz']
    unfold z
    exact le_of_eq (by ring)
  refine ⟨fun x => w (m x), ⟨fun x => congrArg w (hp x), K, LipschitzWith.of_dist_le_mul ?_⟩, ?_⟩
  · intro x y
    rcases le_total x y with h | h
    · exact bound x y h
    · rw [dist_comm, dist_comm x y]
      exact bound y x h
  · intro x hx
    change w (m x) = w x
    rcases hx.2.eq_or_lt with h | h
    · subst x
      simpa [hfix 0 ⟨le_rfl,hT⟩, he] using congrArg w (hp 0)
    · rw [hfix x ⟨hx.1,h⟩]

def clock (w : ℝ → ℝ) (u y : ℝ) := ∫ z in u..y, (w z)⁻¹

theorem clock_deriv {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ y, 0 < w y) (u y : ℝ) :
    HasStrictDerivAt (clock w u) (w y)⁻¹ y :=
  (hc.inv₀ (fun x => (hw x).ne')).integral_hasStrictDerivAt u y

theorem clock_mono {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ y, 0 < w y) (u : ℝ) :
    StrictMono (clock w u) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(clock_deriv hc hw u y).hasDerivAt.deriv]
  exact inv_pos.mpr (hw y)

theorem clock_inv {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ y, 0 < w y)
    (u y : ℝ) :
    HasDerivAt (Function.invFun (clock w u)) (w y) (clock w u y) := by
  have hd := clock_deriv hc hw u y
  have hi := Function.leftInverse_invFun (clock_mono hc hw u).injective
  have hm := hd.map_nhds_eq (inv_ne_zero (hw y).ne')
  have hg : ContinuousAt (Function.invFun (clock w u)) (clock w u y) := by
    rw [ContinuousAt, hi y, ← hm, tendsto_map'_iff]
    rw [hi.comp_eq_id]
    exact tendsto_id
  have he : ∀ᶠ t in 𝓝 (clock w u y), clock w u (Function.invFun (clock w u) t) = t := by
    rw [← hm, eventually_map]
    exact Eventually.of_forall fun x => congrArg (clock w u) (hi x)
  have h' := HasDerivAt.of_local_left_inverse hg (by rw [hi y]; exact hd.hasDerivAt)
    (inv_ne_zero (hw y).ne') he
  rwa [inv_inv] at h'

/-- Choosing the first arc by its clock avoids existence assumptions for ODEs. -/
structure Arc (T : ℝ) (w s : ℝ → ℝ) (τ : ℝ) (r : ℝ → ℝ) : Prop where
  time : τ ∈ Icc 0 T
  start : r 0 = s T - T
  finish : r τ = s τ
  range : ∀ x ∈ Icc 0 τ, r x ∈ Icc (s T - T) (s τ)
  deriv : ∀ x ∈ Icc 0 τ, HasDerivAt r (w (r x)) x

theorem clock_arc {w s : ℝ → ℝ} {l : ℝ} (hT : 0 < T) (hc : Continuous w)
    (hl : 1 ≤ l) (hw : ∀ y, l ≤ w y) (hs : Continuous s)
    (hs' : ∀ x ∈ Icc 0 T, s T - T ≤ s x ∧ s x ≤ s T + T) :
    ∃ τ r, Arc T w s τ r ∧ τ ≤ 2*T/l := by
  let u := s T - T
  have hl' : 0 < l := by linarith
  have hw' := fun y => hl'.trans_le (hw y)
  have hmono := clock_mono hc hw' u
  have hu : clock w u u = 0 := by simp [clock]
  have hcont : Continuous (clock w u) := continuous_iff_continuousAt.mpr
    fun y => (clock_deriv hc hw' u y).hasDerivAt.continuousAt
  have hub : ∀ z, u ≤ z → clock w u z ≤ (z-u)/l := by
    intro z hz
    have h := intervalIntegral.integral_mono_on hz
      ((hc.inv₀ (fun x => (hw' x).ne')).intervalIntegrable u z (μ := volume))
      (intervalIntegrable_const (c := l⁻¹)) (fun y _ => inv_anti₀ hl' (hw y))
    simpa [clock,intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using h
  have hzero : 0 ≤ clock w u (s 0) := hu.symm.le.trans (hmono.monotone (hs' 0 ⟨le_rfl,hT.le⟩).1)
  have hfinal : clock w u (s T) ≤ T := by
    apply (hub _ (show u ≤ s T by unfold u; linarith)).trans
    rw [div_le_iff₀ hl']
    unfold u
    nlinarith
  obtain ⟨τ,hτ,he⟩ := intermediate_value_Icc' hT.le
    ((hcont.comp hs).sub continuous_id).continuousOn
    (show (0:ℝ) ∈ Icc (clock w u (s T) - T) (clock w u (s 0) - 0) from
      ⟨sub_nonpos.mpr hfinal, sub_nonneg.mpr hzero⟩)
  have hτ' : clock w u (s τ) = τ := sub_eq_zero.mp he
  let r := Function.invFun (clock w u)
  have hi : Function.LeftInverse r (clock w u) := Function.leftInverse_invFun hmono.injective
  have hex : ∀ x ∈ Icc 0 τ, ∃ y ∈ Icc u (s τ), clock w u y = x := by
    intro x hx
    apply intermediate_value_Icc (hs' τ hτ).1 hcont.continuousOn
    rwa [hu,hτ']
  refine ⟨τ,r,⟨hτ,hu ▸ hi u,?_,?_,?_⟩,?_⟩
  · exact (congrArg r hτ'.symm).trans (hi (s τ))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hex x hx
    rwa [hi]
  · intro x hx
    obtain ⟨y,_,rfl⟩ := hex x hx
    rw [hi]
    exact clock_inv hc hw' u y
  · calc
      τ = clock w u (s τ) := hτ'.symm
      _ ≤ (s τ-u)/l := hub _ (hs' τ hτ).1
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold u; linarith [(hs' τ hτ).2]) hl'.le

theorem arc_lip {f f' : ℝ → ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Icc a b)) : ∃ K, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) ?_⟩
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC x hx).trans (Real.le_coe_toNNReal C)

theorem splice {w r s s' : ℝ → ℝ} (hT : 0 < T) (hw : Continuous w)
    (ha : Arc T w s τ r) (hs : ∀ x, HasDerivAt s (s' x) x) (hc : Continuous s')
    (z : ℝ) :
    ∃ f, Loop T f ∧ EqOn (Y f) (fun x => r x + z) (Icc 0 τ) ∧
      EqOn (Y f) (fun x => s x + z) (Icc τ T) := by
  have hτ := ha.time
  have hr : ContinuousOn r (Icc 0 τ) :=
    fun x hx => (ha.deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨Kr,hKr⟩ := arc_lip ha.deriv (hw.comp_continuousOn hr)
  obtain ⟨Ks,hKs⟩ := arc_lip (a := τ) (b := T) (fun x _ => hs x) hc.continuousOn
  have lr := (LipschitzWith.id (α := ℝ)).min (LipschitzWith.const τ)
  have ls := (LipschitzWith.id (α := ℝ)).max (LipschitzWith.const τ)
  have lr' := hKr.comp (lr.lipschitzOnWith (s := Icc 0 T))
    (fun x hx => ⟨le_min hx.1 hτ.1,min_le_right _ _⟩)
  have ls' := hKs.comp (ls.lipschitzOnWith (s := Icc 0 T))
    (fun x hx => ⟨le_max_right _ _,max_le hx.2 hτ.2⟩)
  let g := fun x => r (min x τ) + s (max x τ) + (z-s τ) - x
  have he : g T = g 0 := by
    simp only [g,min_eq_right hτ.2,max_eq_left hτ.2,min_eq_left hτ.1,max_eq_right hτ.1,
      ha.finish,ha.start]
    ring
  obtain ⟨f,hf,heq⟩ := repeat_arc hT
    (((lr'.add ls').add (LipschitzWith.const (z-s τ)).lipschitzOnWith).sub
      LipschitzWith.id.lipschitzOnWith) he
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    have hx' : f x = g x := heq ⟨hx.1,hx.2.trans hτ.2⟩
    simp only [Y,hx',g,min_eq_left hx.2,max_eq_right hx.2]
    ring
  · intro x hx
    have hx' : f x = g x := heq ⟨hτ.1.trans hx.1,hx.2⟩
    simp only [Y,hx',g,min_eq_right hx.1,max_eq_left hx.1,ha.finish]
    ring

def Z (μ c R y : ℝ) := R * Real.exp (μ*(y-c))

def scaled (μ c : ℝ) (H D : ℝ → ℝ) (R x y p : ℝ) :=
  L p (Z μ c R y * Real.exp (-(μ*x))) (Real.sqrt (H y)) (D y)

variable {R c : ℝ}

theorem density_on {f r : ℝ → ℝ} {x p : ℝ} (hp : Profile μ T H N)
    (ho : Offset T H D) {k : ℕ} (hR : R = Real.exp (μ*(c+k*T)))
    (he : EqOn (Y f) (fun x => r x + k*T) (Icc a b)) (hx : x ∈ Ioo a b)
    (hr : HasDerivAt r p x) :
    density μ H D f x = scaled μ c H D R x (r x) p := by
  have he' : Y f =ᶠ[𝓝 x] (fun x => r x + k*T) :=
    he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)
  have hy := ((hr.add_const ((k:ℝ)*T)).congr_of_eventuallyEq he').deriv
  have hy' : Y f x = r x + k*T := he'.eq_of_nhds
  have hm : M μ f x = Z μ c R (r x) * Real.exp (-(μ*x)) := by
    unfold M Z
    rw [hR, ← Real.exp_add, ← Real.exp_add]
    unfold Y at hy'
    congr 1
    nlinarith [congrArg (fun z => μ*z) hy']
  unfold density scaled
  rw [hy, hm, hy', hp.periodic.nat_mul k, ho.periodic.nat_mul k]

/-- An upper bound per unit distance on the rise and per unit time on the
slow arc combines into an upper bound on the actual periodic action. -/
theorem splice_cost (hp : Profile μ T H N) (ho : Offset T H D)
    {k : ℕ} (hR : R = Real.exp (μ*(c+k*T))) {w r s s' G J : ℝ → ℝ}
    (hw : Continuous w) (ha : Arc T w s τ r) (hs : ∀ x, HasDerivAt s (s' x) x)
    (hc : Continuous s') (hG : Continuous G) (hJ : Continuous J)
    (hrise : ∀ x ∈ Ioo 0 τ, scaled μ c H D R x (r x) (w (r x)) ≤ G (r x) * w (r x))
    (hslow : ∀ x ∈ Ioo τ T, scaled μ c H D R x (s x) (s' x) ≤ J x) :
    ∃ f, Loop T f ∧ action μ T H D f ≤
      (∫ y in (s T - T)..s τ, G y) + ∫ x in τ..T, J x := by
  obtain ⟨f,hf,hr,hsf⟩ := splice hp.period_pos hw ha hs hc (k*T)
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hp.analytic x).continuousAt
  have hi := density_integrable hH ho.continuous hf μ
  have hi₁ := hi.mono_set (show uIcc 0 τ ⊆ uIcc 0 T by
    rw [uIcc_of_le ha.time.1,uIcc_of_le hp.period_pos.le]
    exact Icc_subset_Icc_right ha.time.2)
  have hi₂ := hi.mono_set (show uIcc τ T ⊆ uIcc 0 T by
    rw [uIcc_of_le ha.time.2,uIcc_of_le hp.period_pos.le]
    exact Icc_subset_Icc_left ha.time.1)
  have hdr : ∀ x ∈ uIcc 0 τ, HasDerivAt r ((w ∘ r) x) x := by
    rw [uIcc_of_le ha.time.1]
    exact ha.deriv
  have hrc : ContinuousOn r (uIcc 0 τ) :=
    fun x hx => (hdr x hx).continuousAt.continuousWithinAt
  have hwr := hw.comp_continuousOn hrc
  have hgr := hG.comp_continuousOn hrc
  refine ⟨f,hf,?_⟩
  unfold action
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  apply add_le_add
  · rw [← ha.start, ← ha.finish, ← intervalIntegral.integral_comp_mul_deriv hdr hwr hG]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha.time.1 hi₁ (hgr.mul hwr).intervalIntegrable
    intro x hx
    rw [density_on hp ho hR hr hx (ha.deriv x (Ioo_subset_Icc_self hx))]
    exact hrise x hx
  · apply intervalIntegral.integral_mono_on_of_le_Ioo ha.time.2 hi₂ (hJ.intervalIntegrable _ _)
    intro x hx
    rw [density_on hp ho hR hsf hx (hs x)]
    exact hslow x hx

/-! ### A single velocity for the entire rise -/

def third : ℝ := 1 / 3
def toll (μ c : ℝ) (H D : ℝ → ℝ) (R y : ℝ) :=
  peak (Z μ c R y) (Real.sqrt (H y)) |D y|

def speed (μ c : ℝ) (H D : ℝ → ℝ) (R y : ℝ) :=
  q (Z μ c R y) (Real.sqrt (H y)) |D y| + R^third

theorem Z_pos (hR : 0 < R) (μ c y : ℝ) : 0 < Z μ c R y := by unfold Z; positivity

theorem toll_cont (hH : Continuous H) (hD : Continuous D) (μ c R : ℝ) :
    Continuous (toll μ c H D R) := by unfold toll peak q Z; fun_prop

theorem speed_cont (hH : Continuous H) (hD : Continuous D) (μ c R : ℝ) :
    Continuous (speed μ c H D R) := by unfold speed q Z; fun_prop

theorem speed_ge (μ c : ℝ) (H D : ℝ → ℝ) (R y : ℝ) :
    R^third ≤ speed μ c H D R y := le_add_of_nonneg_left (Real.sqrt_nonneg _)

theorem abs_peak {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (d : ℝ) :
    0 ≤ peak m h |d| ∧ peak m h |d| ^ 2 ≤ 2*m*|d| ∧ peak m h |d| * h ≤ |d| := by
  have hs : q m h |d| ^ 2 = (m*h)^2 + 2*m*|d| := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ peak m h |d| := by
    unfold peak
    exact sub_nonneg.mpr (le_of_sq_le_sq (by rw [hs]; exact le_add_of_nonneg_right (by positivity))
      (Real.sqrt_nonneg _))
  have he : peak m h |d| ^ 2 + 2*m*(peak m h |d| * h) = 2*m*|d| := by
    unfold peak
    nlinarith
  refine ⟨hp, ?_, le_of_mul_le_mul_left ?_ (show 0 < 2*m by positivity)⟩
  · nlinarith [mul_nonneg (show 0 ≤ 2*m by positivity) (mul_nonneg hp hh)]
  · nlinarith [sq_nonneg (peak m h |d|)]

theorem toll_nonneg (hR : 0 < R) (μ c : ℝ) (H D : ℝ → ℝ) (y : ℝ) :
    0 ≤ toll μ c H D R y :=
  (abs_peak (Z_pos hR μ c y) (Real.sqrt_nonneg (H y)) (D y)).1

/-- The frozen excess for adding l to q is exactly l²/2. In the
    perturbation, δ = (Z-M)h is at most e times both Zh and the speed. -/
theorem speed_bound {m h d l e t : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hl : 0 < l) (he : 0 ≤ e) (ht : 0 ≤ t) (ht' : t ≤ 1) (het : 1-t ≤ e) :
    L (q m h |d|+l) (m*t) h d ≤
      ((1+e)*(peak m h |d|+l) + e^2*(m*h)) * (q m h |d|+l) := by
  let w := q m h |d| + l
  let δ := (1-t)*(m*h)
  let g := peak m h |d|
  have hg : 0 ≤ g := (abs_peak hm hh d).1
  have hw : w = m*h+g+l := by unfold w g peak; ring
  have hx : m*h ≤ w := by linarith
  have h0 := mul_nonneg hm.le hh
  have h1 : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr ht') h0
  have h2 : δ ≤ e*(m*h) := mul_le_mul_of_nonneg_right het h0
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hx he)
  have h4 : δ^2 ≤ e^2*(m*h)*w := by
    nlinarith [mul_le_mul h2 h3 h1 (mul_nonneg he h0)]
  have h5 := mul_le_mul_of_nonneg_left h3 (add_nonneg hg hl.le)
  have h6 : l^2 ≤ l*w := by nlinarith
  have h7 : m*t*d ≤ m*|d| := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact (mul_le_mul_of_nonneg_left (le_abs_self d) ht).trans
      (mul_le_of_le_one_left (abs_nonneg d) ht')
  have heq : (g+l)^2/2 + m*|d| = w*g + l^2/2 := by
    have hs : q m h |d| ^ 2 = (m*h)^2 + 2*m*|d| := Real.sq_sqrt (by positivity)
    unfold g w peak
    nlinarith
  change L w (m*t) h d ≤ ((1+e)*(g+l)+e^2*(m*h))*w
  unfold L
  rw [show w-m*t*h = g+l+δ by rw [hw]; unfold δ; ring]
  nlinarith [sq_nonneg δ, sq_nonneg l]

def extra (μ T c : ℝ) (H : ℝ → ℝ) (y : ℝ) :=
  1 + μ*(2*T) + (μ*(2*T))^2 * (Real.exp (μ*(y-c)) * Real.sqrt (H y))

def riseBound (μ T c : ℝ) (H D : ℝ → ℝ) (R y : ℝ) :=
  (1 + μ*(2*T) / R^third)*toll μ c H D R y + R^third * extra μ T c H y

theorem rise_bound_cont (hH : Continuous H) (hD : Continuous D) (μ T c R : ℝ) :
    Continuous (riseBound μ T c H D R) := by
  unfold riseBound extra
  have := toll_cont hH hD μ c R
  fun_prop

theorem rise_bound_nonneg (hμ : 0 < μ) (hT : 0 < T) (hR : 0 < R)
    (c : ℝ) (H D : ℝ → ℝ) (y : ℝ) : 0 ≤ riseBound μ T c H D R y := by
  unfold riseBound extra
  have := toll_nonneg hR μ c H D y
  positivity

theorem rise_bound (hμ : 0 < μ) (hT : 0 < T) (hR : 1 ≤ R)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2*T/R^third) (y : ℝ) :
    scaled μ c H D R x y (speed μ c H D R y) ≤
      riseBound μ T c H D R y * speed μ c H D R y := by
  have hR' : 0 < R := by linarith
  let l := R^third
  have hl : 1 ≤ l := Real.one_le_rpow hR (by unfold third; norm_num)
  have hl' : 0 < l := by linarith
  have hc : l^3 = R := by
    unfold l third
    rw [← Real.rpow_mul_natCast hR'.le]
    norm_num
  have ht : Real.exp (-(μ*x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he : 1-Real.exp (-(μ*x)) ≤ μ*(2*T)/l := by
    rw [mul_div_assoc]
    change x ≤ 2*T/l at hx'
    linarith [mul_le_mul_of_nonneg_left hx' hμ.le, Real.add_one_le_exp (-(μ*x))]
  refine (speed_bound (Z_pos hR' μ c y) (Real.sqrt_nonneg (H y)) hl'
    (by positivity) (Real.exp_pos _).le ht he).trans ?_
  apply mul_le_mul_of_nonneg_right _ ((hl'.le).trans (speed_ge μ c H D R y))
  change (1+μ*(2*T)/l)*(toll μ c H D R y+l) + (μ*(2*T)/l)^2*(Z μ c R y * _) ≤
    (1+μ*(2*T)/l)*toll μ c H D R y + l*extra μ T c H y
  have hterm : (μ*(2*T)/l)^2*(Z μ c R y * Real.sqrt (H y)) =
      l*((μ*(2*T))^2 * (Real.exp (μ*(y-c))*Real.sqrt (H y))) := by
    unfold Z
    rw [← hc]
    field_simp
  rw [hterm]
  unfold extra
  have hlc : μ*(2*T)/l*l = μ*(2*T) := div_mul_cancel₀ _ hl'.ne'
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ μ*(2*T) by positivity)]

/-! ### The slow arc -/

def gamma (d j : ℕ) : ℝ := 1 / (2*(d:ℝ)-j)

def shift (μ R : ℝ) (d j : ℕ) (x : ℝ) :=
  (R * Real.exp (-(μ*x))) ^ (-gamma d j)

def slow (μ c e t R : ℝ) (d j : ℕ) (x : ℝ) :=
  c + e*(t*shift μ R d j x)

def slope (μ e t R : ℝ) (d j : ℕ) (x : ℝ) :=
  e*(t*shift μ R d j x)*(μ*gamma d j)

theorem gamma_pos (hj : j < d) : 0 < gamma d j := by
  have : (j:ℝ) < d := by exact_mod_cast hj
  exact div_pos one_pos (by linarith)

theorem alpha_pos (hj : j < d) : 0 < alpha d j := by
  have : (j:ℝ) < d := by exact_mod_cast hj
  exact div_pos (by linarith) (by linarith)

theorem shift_factor (hR : 0 < R) (μ x : ℝ) (d j : ℕ) :
    shift μ R d j x = R ^ (-gamma d j) * Real.exp ((μ*gamma d j)*x) := by
  unfold shift
  rw [Real.mul_rpow hR.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

theorem slow_deriv (hR : 0 < R) (μ c e t : ℝ) (d j : ℕ) (x : ℝ) :
    HasDerivAt (slow μ c e t R d j) (slope μ e t R d j x) x := by
  unfold slow slope
  simp_rw [shift_factor hR]
  convert ((((((hasDerivAt_id' x).const_mul (μ*gamma d j)).exp).const_mul
    (R ^ (-gamma d j))).const_mul t).const_mul e).const_add c using 1
  ring

theorem slow_cont (hR : 0 < R) (μ c e t : ℝ) (d j : ℕ) :
    Continuous (slow μ c e t R d j) :=
  continuous_iff_continuousAt.mpr fun x => (slow_deriv hR μ c e t d j x).continuousAt

theorem slope_cont (hR : 0 < R) (μ e t : ℝ) (d j : ℕ) :
    Continuous (slope μ e t R d j) := by
  unfold slope
  simp_rw [shift_factor hR]
  fun_prop

theorem slow_powers (hj : j < d) {B : ℝ} (hB : 0 < B) :
    let z := B ^ (-gamma d j)
    B * z^j = B ^ alpha d j ∧ B * z^d = B ^ (alpha d j/2) := by
  have hj' : (j:ℝ) < d := by exact_mod_cast hj
  have hn : 0 < 2*(d:ℝ)-j := by linarith
  have h1 : alpha d j = 1 + (-gamma d j)*(j:ℝ) := by
    unfold alpha gamma
    field_simp
    ring
  have h2 : alpha d j/2 = 1 + (-gamma d j)*(d:ℝ) := by
    unfold alpha gamma
    field_simp
    ring
  constructor
  · rw [h1,Real.rpow_add hB,Real.rpow_one,Real.rpow_mul_natCast hB.le]
  · rw [h2,Real.rpow_add hB,Real.rpow_one,Real.rpow_mul_natCast hB.le]

def slowL (μ a e t : ℝ) (d j : ℕ) (H D : ℝ → ℝ) (B : ℝ) :=
  let s := t * B ^ (-gamma d j)
  L (e*s*(μ*gamma d j)) (B*Real.exp (μ*(e*s)))
    (Real.sqrt (H (a+e*s))) (D (a+e*s))

theorem normalize_L {B z t : ℝ} (hj : j < d) (hB : 0 < B) (ht : 0 < t)
    (hz : z = B^(-gamma d j)) (p E h d₀ : ℝ) :
    L p (B*E) h d₀ / B^alpha d j =
      (p / B^(alpha d j/2) - E*(h/(t*z)^d)*t^d)^2/2 -
      E*(-d₀/(t*z)^j)*t^j := by
  have hz' : 0 < z := hz.symm ▸ Real.rpow_pos_of_pos hB _
  have h1 : B*z^j = B^alpha d j := hz.symm ▸ (slow_powers hj hB).1
  have h2 : B*z^d = B^(alpha d j/2) := hz.symm ▸ (slow_powers hj hB).2
  have h3 : (B^(alpha d j/2))^2 = B^alpha d j := by
    rw [← Real.rpow_mul_natCast hB.le]
    norm_num
  have hk : p / B^(alpha d j/2) - E*(h/(t*z)^d)*t^d =
      (p-B*E*h) / B^(alpha d j/2) := by
    rw [← h2, mul_pow]
    field_simp
  have hp : E*(-d₀/(t*z)^j)*t^j = -(B*E*d₀/B^alpha d j) := by
    rw [← h1,mul_pow]
    field_simp
  rw [hk, hp, div_pow, h3]
  unfold L
  ring

variable {A e t : ℝ}

theorem slow_limit (hs : Side H D a d j A c) (hj : j < d)
    (ht : 0 ≤ t)
    (hH : Tendsto (fun s : ℝ => Real.sqrt (H (a+e*s)) / s^d) (𝓝[>] 0) (𝓝 A))
    (hD : Tendsto (fun s : ℝ => -D (a+e*s) / s^j) (𝓝[>] 0) (𝓝 c)) (μ : ℝ) :
    Tendsto (fun B => slowL μ a e t d j H D B / B ^ alpha d j)
      atTop (𝓝 (-gain d j A c t)) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hj' := hs.positive
    simp [slowL, gain, L, hs.index.1, hs.saturated, zero_pow hj'.ne',
      zero_pow (show 2*d ≠ 0 by omega)]
  let s := fun B : ℝ => t*B^(-gamma d j)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_rpow_neg_atTop (gamma_pos hj)).const_mul t
  have hs1 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs0,?_⟩
    filter_upwards [eventually_gt_atTop 0] with B hB
    exact mul_pos ht (Real.rpow_pos_of_pos hB _)
  have hE : Tendsto (fun B => Real.exp (μ*(e*s B))) atTop (𝓝 1) := by
    simpa using ((hs0.const_mul e).const_mul μ).rexp
  have hP : Tendsto (fun B => e*s B*(μ*gamma d j) / B^(alpha d j/2)) atTop (𝓝 0) :=
    ((hs0.const_mul e).mul_const _).div_atTop
      (tendsto_rpow_atTop (half_pos (alpha_pos hj)))
  have hk := ((hP.sub ((hE.mul (hH.comp hs1)).mul_const (t^d))).pow 2).div_const 2
  have hm := hk.sub ((hE.mul (hD.comp hs1)).mul_const (t^j))
  rw [show (0-1*A*t^d)^2/2-1*c*t^j = -gain d j A c t by
    unfold gain; rw [pow_mul]; ring] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  exact (normalize_L hj hB ht rfl _ _ _ _).symm

theorem slow_scaled (hp : Profile μ T H N) (ho : Offset T H D) (R e t x : ℝ) :
    scaled μ (a+T) H D R x (slow μ (a+T) e t R d j x) (slope μ e t R d j x) =
    slowL μ a e t d j H D (R*Real.exp (-(μ*x))) := by
  let z := e*(t*shift μ R d j x)
  have hx : slow μ (a+T) e t R d j x = a+z+T := by unfold slow z; ring
  unfold scaled
  rw [hx, hp.periodic, ho.periodic]
  have hm : Z μ (a+T) R (a+z+T) * Real.exp (-(μ*x)) =
      R*Real.exp (-(μ*x)) * Real.exp (μ*z) := by
    unfold Z
    rw [show a+z+T-(a+T) = z by ring]
    ring
  rw [hm]
  rfl

def weight (μ b x : ℝ) := Real.exp (-(μ*b*x))

theorem slow_bound (hp : Profile μ T H N) (ho : Offset T H D)
    {G ε : ℝ} (hε : 0 < ε)
    (hlim : Tendsto (fun B => slowL μ a e t d j H D B / B ^ alpha d j)
      atTop (𝓝 (-G))) :
    ∀ᶠ R in atTop, ∀ x ∈ Icc 0 T,
      scaled μ (a+T) H D R x (slow μ (a+T) e t R d j x) (slope μ e t R d j x) ≤
        ((-G+ε)*R^alpha d j) * weight μ (alpha d j) x := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually
    (ge_mem_nhds (show -G < -G+ε by linarith)))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (B / Real.exp (-(μ*T)))]
    with R hR hr
  intro x hx
  have hle := hB (R*Real.exp (-(μ*x))) (((div_le_iff₀ (Real.exp_pos _)).mp hr).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hx.2 hp.mu_pos.le))) hR.le))
  have h' := (div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hR (Real.exp_pos _)) (alpha d j))).mp hle
  rw [slow_scaled hp ho]
  rw [Real.mul_rpow hR.le (Real.exp_pos _).le, ← Real.exp_mul,
      show -(μ*x)*alpha d j = -(μ*alpha d j*x) by ring, ← mul_assoc] at h'
  exact h'

/-! ### From the frozen rising integral to the sharp comparison inequality -/

/-- A majorant with the specified leading coefficient. -/
def Upper (b C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 C) ∧ ∀ᶠ R in atTop, f R ≤ g R * R^b

theorem Upper.of_limit {C : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto (fun R => f R / R^b) atTop (𝓝 C)) : Upper b C f := by
  refine ⟨_,hf,?_⟩
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [div_mul_cancel₀ _ (by positivity)]

theorem Upper.bound {C ε : ℝ} {f : ℝ → ℝ} (hf : Upper b C f) (hε : 0 < ε) :
    ∀ᶠ R in atTop, f R ≤ (C+ε)*R^b := by
  obtain ⟨g,hg,he⟩ := hf
  filter_upwards [he,hg.eventually (ge_mem_nhds (show C < C+ε by linarith)),
    eventually_gt_atTop 0] with R h1 h2 hR
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem Upper.add {C C' : ℝ} {f f' : ℝ → ℝ} (hf : Upper b C f) (hf' : Upper b C' f') :
    Upper b (C+C') (fun R => f R + f' R) := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨g',hg',he'⟩ := hf'
  refine ⟨_,hg.add hg',?_⟩
  filter_upwards [he,he'] with R h1 h2
  rw [add_mul]
  exact add_le_add h1 h2

theorem Upper.mono {C C' : ℝ} {f f' : ℝ → ℝ} (hf : Upper b C f)
    (h : ∀ᶠ R in atTop, f' R ≤ f R) (hle : C ≤ C') : Upper b C' f' := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨fun R => g R + (C'-C), ?_,?_⟩
  · simpa using hg.add_const (C'-C)
  · filter_upwards [he,h,eventually_gt_atTop 0] with R h1 h2 hR
    exact (h2.trans h1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (sub_nonneg.mpr hle)) (by positivity))

theorem ratio_zero {p q : ℝ} (hp : p < q) :
    Tendsto (fun R : ℝ => R^p / R^q) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [neg_sub,Real.rpow_sub hR]

theorem third_lt (hn : 4 ≤ n) : third < beta n := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold third beta
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

theorem rise_integral {C l u : ℝ} (hH : Continuous H) (hD : Continuous D)
    (hμ : 0 < μ) (hT : 0 < T) (hb : third < b)
    (h : Upper b C (fun R => ∫ y in l..u, toll μ c H D R y)) :
    Upper b C (fun R => ∫ y in l..u, riseBound μ T c H D R y) := by
  obtain ⟨g,hg,he⟩ := h
  let I := ∫ y in l..u, extra μ T c H y
  have h0 := (tendsto_rpow_atTop (show 0 < third by unfold third; norm_num)).const_div_atTop (μ*(2*T))
  have h1 := ((h0.const_add 1).mul hg).add ((ratio_zero hb).mul_const I)
  rw [add_zero, one_mul, zero_mul, add_zero] at h1
  refine ⟨_,h1,?_⟩
  have hc : Continuous (extra μ T c H) := by unfold extra; fun_prop
  filter_upwards [he,eventually_gt_atTop 0] with R hle hR
  have ht := toll_cont hH hD μ c R
  have hB := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1+μ*(2*T)/R^third by positivity)
  unfold riseBound
  rw [intervalIntegral.integral_add (f := fun y => (1+μ*(2*T)/R^third)*toll μ c H D R y)
    (g := fun y => R^third*extra μ T c H y)
    ((continuous_const.mul ht).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [add_mul _ _ (R^b), mul_right_comm (R^third/R^b), div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (by simpa only [mul_assoc] using hB) le_rfl

theorem slow_near (hμ : 0 < μ) (hj : j < d)
    (a e t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ x ∈ Icc 0 T, |slow μ (a+T) e t R d j x - (a+T)| ≤ δ := by
  have hl := (tendsto_rpow_neg_atTop (gamma_pos hj)).const_mul
    (|e*t| * Real.exp ((μ*gamma d j)*T))
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (ge_mem_nhds hδ), eventually_gt_atTop 0] with R hR h
  intro x hx
  unfold slow
  rw [add_sub_cancel_left,← mul_assoc,abs_mul,shift_factor h,abs_of_pos (by positivity :
    0 < R ^ (-gamma d j) * Real.exp ((μ * gamma d j) * x))]
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2
    (mul_pos hμ (gamma_pos hj)).le)
  apply le_trans _ hR
  rw [mul_assoc |e*t| (Real.exp _) _, mul_comm (Real.exp _) (R ^ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (by positivity)) (abs_nonneg _)

theorem slow_integral {G ε : ℝ} (hμ : 0 < μ) (hT : 0 < T) (hb : 0 < b)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R : ℝ in atTop, ∀ τ ∈ Icc 0 T, τ ≤ 2*T/R^third →
      (∫ x in τ..T, ((-G+η)*R^b)*weight μ b x) ≤ (-G*timeFactor μ T b + ε) * R^b := by
  let I := timeFactor μ T b
  have hi : 0 < I := timeFactor_pos hμ hT hb
  let η := ε/2/I
  have hη : 0 < η := by unfold η; positivity
  have hlim := ((tendsto_rpow_atTop (show 0 < third by unfold third; norm_num)).const_div_atTop
    (2*T)).const_mul |-G+η|
  rw [mul_zero] at hlim
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds (half_pos hε))] with R hR hr
  intro τ hτ hτ'
  have hw : Continuous (weight μ b) := by unfold weight; fun_prop
  have hw' : (∫ x in (0:ℝ)..τ, weight μ b x) ≤ τ := by
    have h := intervalIntegral.integral_mono_on hτ.1 (hw.intervalIntegrable 0 τ (μ := volume))
      (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_pos hμ hb).le hx.1)))
    simpa using h
  have hw0 : 0 ≤ ∫ x in (0:ℝ)..τ, weight μ b x :=
    intervalIntegral.integral_nonneg hτ.1 (fun x _ => (Real.exp_pos _).le)
  have he : (∫ x in (0:ℝ)..τ, weight μ b x) + (∫ x in τ..T, weight μ b x) = I :=
    (intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)).trans (timeFactor_integral hμ T hb)
  have hu := (mul_le_mul_of_nonneg_left (hw'.trans hτ') (abs_nonneg (-G+η))).trans hr
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs (-G+η)) hw0
  have hI : η*I = ε/2 := div_mul_cancel₀ _ hi.ne'
  rw [intervalIntegral.integral_const_mul,mul_right_comm _ (R^b)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change _ ≤ -G*I + ε
  nlinarith [congrArg (fun z => (-G+η)*z) he]

def Total (μ T : ℝ) (H D : ℝ → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Upper (beta n) (past μ T H D n a * timeFactor μ T (beta n))
    (fun R => ∫ y in (a-δ)..(a+T+δ), toll μ (a+T) H D R y)

theorem candidate (hp : Profile μ T H N) (ho : Offset T H D) (hn : 4 ≤ n)
    (hj : j < d) (hall : Total μ T H D n a)
    {G : ℝ} (hlim : Tendsto (fun B => slowL μ a e t d j H D B / B ^ alpha d j)
      atTop (𝓝 (-G))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, R = Real.exp (μ*(a+T+k*T)) →
      ∃ f, Loop T f ∧ action μ T H D f ≤
        (past μ T H D n a * timeFactor μ T (beta n) + ε)*R^beta n -
        (G*timeFactor μ T (alpha d j) - ε)*R^alpha d j := by
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hp.analytic x).continuousAt
  have hμ := hp.mu_pos
  have hT := hp.period_pos
  obtain ⟨δ,hδ,htot⟩ := hall
  have hmain := rise_integral hH ho.continuous hμ hT (third_lt hn) htot
  obtain ⟨η,hη,hint⟩ := slow_integral (G := G) hμ hT (alpha_pos hj) hε
  filter_upwards [eventually_ge_atTop 1, hmain.bound hε, hint,
    slow_bound hp ho hη hlim, slow_near hμ hj a e t (show 0 < min δ (T/2) by positivity)]
      with R hR hrise hslow hs hnear
  intro k hk
  have hR' : 0 < R := by linarith
  let s := slow μ (a+T) e t R d j
  let w := speed μ (a+T) H D R
  let G₁ := riseBound μ T (a+T) H D R
  have hw : Continuous w := speed_cont hH ho.continuous _ _ _
  have hne : ∀ x ∈ Icc 0 T, |s x-(a+T)| ≤ δ ∧ |s x-(a+T)| ≤ T/2 :=
    fun x hx => le_min_iff.mp (hnear x hx)
  have hneT := hne T ⟨hT.le,le_rfl⟩
  have hc : ∀ x ∈ Icc 0 T, s T-T ≤ s x ∧ s x ≤ s T+T := by
    intro x hx
    constructor <;> linarith [(abs_le.mp (hne x hx).2).1,(abs_le.mp (hne x hx).2).2,
      (abs_le.mp hneT.2).1,(abs_le.mp hneT.2).2]
  obtain ⟨τ,r,harc,hτ⟩ := clock_arc hT hw
    (Real.one_le_rpow hR (show 0 ≤ third by unfold third; norm_num))
    (speed_ge μ (a+T) H D R) (slow_cont hR' _ _ _ _ _ _) hc
  have hG : Continuous G₁ := rise_bound_cont hH ho.continuous _ _ _ _
  have hJ : Continuous (fun x => ((-G+η)*R^alpha d j) * weight μ (alpha d j) x) := by
    unfold weight
    fun_prop
  obtain ⟨f,hf,hact⟩ := splice_cost hp ho hk hw harc (slow_deriv hR' _ _ _ _ _ _)
    (slope_cont hR' _ _ _ _ _) hG hJ
    (fun x hx => rise_bound hμ hT hR hx.1.le (hx.2.le.trans hτ) _)
    (fun x hx => hs x ⟨harc.time.1.trans hx.1.le,hx.2.le⟩)
  have hsmall : (∫ y in (s T-T)..s τ, G₁ y) ≤ ∫ y in (a-δ)..(a+T+δ), G₁ y := by
    apply intervalIntegral.integral_mono_interval
      (by linarith [(abs_le.mp hneT.1).1]) (hc τ harc.time).1
      (by linarith [(abs_le.mp (hne τ harc.time).1).2]) _ (hG.intervalIntegrable _ _)
    exact ae_of_all _ (fun y => rise_bound_nonneg hμ hT hR' _ _ _ y)
  refine ⟨f,hf,hact.trans ?_⟩
  rw [show ∀ x y : ℝ, x - (G*timeFactor μ T (alpha d j)-ε)*y =
      x + (-G*timeFactor μ T (alpha d j)+ε)*y by intros; ring]
  exact add_le_add (hsmall.trans hrise) (hslow τ harc.time hτ)

theorem comparison_of_total (hp : Profile μ T H N) (ho : Offset T H D) (hn : 4 ≤ n)
    (hall : ∀ a, H a = 0 → D a = 0 → Total μ T H D n a) :
    Comparison μ T H D (past μ T H D n) n := by
  intro a d j A c hs hj t ht
  obtain ⟨e,_,hh,hd⟩ := hs.expansion
  have hlim := slow_limit hs hj ht hh hd μ
  let B := fun k : ℕ => Real.exp (μ*(a+T+k*T))
  have hB : Tendsto B atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    apply Tendsto.const_mul_atTop hp.mu_pos
    apply tendsto_atTop.2
    intro M
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((M-(a+T))/T))] with k hk
    linarith [(div_le_iff₀ hp.period_pos).mp hk]
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have hex : ∀ i : ℕ, ∃ (R : ℝ) (f : ℝ → ℝ), (i:ℝ) ≤ R ∧ Loop T f ∧ action μ T H D f ≤
      (past μ T H D n a * timeFactor μ T (beta n) + ε i)*R^beta n -
      (gain d j A c t*timeFactor μ T (alpha d j)-ε i)*R^alpha d j := by
    intro i
    have hx := candidate hp ho hn hj (hall a hs.index.1 hs.saturated) hlim
      (show 0 < ε i by unfold ε; positivity)
    obtain ⟨k,hk,hk'⟩ := ((hB.eventually (eventually_ge_atTop (i:ℝ))).and
      (hB.eventually hx)).exists
    obtain ⟨f,hf,hc⟩ := hk' k rfl
    exact ⟨_,f,hk,hf,hc⟩
  choose R f h using hex
  exact ⟨R,ε,f,tendsto_atTop_mono (fun i => (h i).1) tendsto_natCast_atTop_atTop,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun i => (h i).2.1, Eventually.of_forall fun i => (h i).2.2⟩

/-! ### Zeros and their representatives -/

theorem finite_order (hp : Profile μ T H N) {x : ℝ} (hx : H x = 0) :
    analyticOrderAt H x ≠ ⊤ :=
  (lt_of_le_of_lt (hp.maximal x hx) (ENat.natCast_lt_top _)).ne

theorem zero_index (hp : Profile μ T H N) {x : ℝ} (hx : H x = 0) :
    ∃ d : ℕ, 0 < d ∧ AtIndex H x d := by
  let k := analyticOrderNatAt H x
  have hk : analyticOrderAt H x = (k : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (finite_order hp hx)).symm
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hk
    exact ((hp.analytic x).analyticOrderAt_ne_zero.mpr hx) hk
  obtain ⟨f,hf,hf0,he⟩ := (hp.analytic x).analyticOrderAt_eq_natCast.mp hk
  have hfpos : 0 < f x := by
    apply lt_of_le_of_ne _ hf0.symm
    apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi x)))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hxy
    have hu := hp.nonneg y
    rw [hy, smul_eq_mul] at hu
    exact nonneg_of_mul_nonneg_right hu (pow_pos (sub_pos.mpr hxy) _)
  rcases Nat.even_or_odd k with ⟨d,hd⟩ | ho
  · exact ⟨d,by omega,hx,by rw [hk,hd,two_mul]⟩
  · have hm : ∀ᶠ y in 𝓝[<] x, f y > 0 ∧ H y = (y-x)^k • f y :=
      ((hf.continuousAt.eventually (lt_mem_nhds hfpos)).and he).filter_mono nhdsWithin_le_nhds
    obtain ⟨y,⟨hy,he'⟩,hyx⟩ := (hm.and self_mem_nhdsWithin).exists
    have hu := hp.nonneg y
    rw [he',smul_eq_mul] at hu
    exact ((mul_neg_of_neg_of_pos (ho.pow_neg (sub_neg.mpr hyx)) hy).not_ge hu).elim

theorem finite_zeros (hp : Profile μ T H N) :
    {x | x ∈ Icc (0:ℝ) T ∧ H x = 0}.Finite := by
  have h : {x | H x ≠ 0} ∈ codiscreteWithin (Icc (0:ℝ) T) := by
    rw [mem_codiscreteWithin]
    intro x _
    have hn := (hp.analytic x).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => finite_order hp he.self_of_nhds (analyticOrderAt_eq_top.mpr he))
    rw [disjoint_principal_right]
    filter_upwards [hn] with y hy
    exact fun h => h.2 hy
  simpa [sdiff_eq, inter_def] using isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h

open scoped Classical in
def token (μ T : ℝ) (H D : ℝ → ℝ) (n : ℕ) (a x : ℝ) :=
  if x ∈ Ico 0 T ∧ AtIndex H x n ∧ 0 < D x then
    coeff n (rootCoeff H x n) (D x) *
      Real.exp (-(μ * beta n * (T * Int.fract ((a-x)/T)))) else 0

theorem token_nonneg (hp : Profile μ T H N) (D : ℝ → ℝ) (hn : 2 ≤ n) (a x : ℝ) :
    0 ≤ token μ T H D n a x := by
  unfold token
  split
  · rename_i h
    obtain ⟨A,K,hA,_,hl,_⟩ := root_relative hp h.2.1
    rw [rootCoeff_eq hl]
    exact (mul_pos (coeff_pos hn hA h.2.2) (Real.exp_pos _)).le
  · exact le_rfl

open scoped Classical in
def charge (μ : ℝ) {T : ℝ} (hT : 0 < T) (H D : ℝ → ℝ) (n : ℕ) (a x : ℝ) :=
  if x ∈ Ico a (a+T) then token μ T H D n a (toIcoMod hT 0 x) else 0

theorem charge_nonneg (hp : Profile μ T H N) (D : ℝ → ℝ) (hn : 2 ≤ n) (a x : ℝ) :
    0 ≤ charge μ hp.period_pos H D n a x := by
  unfold charge
  split
  · exact token_nonneg hp D hn a _
  · exact le_rfl

theorem charge_sum (hp : Profile μ T H N) (D : ℝ → ℝ) (hn : 2 ≤ n) (a : ℝ)
    (s : Finset ℝ) :
    ∑ x ∈ s, charge μ hp.period_pos H D n a x ≤
      past μ T H D n a * timeFactor μ T (beta n) := by
  classical
  let t := s.filter fun x => x ∈ Ico a (a+T)
  let m := toIcoMod hp.period_pos 0
  have ht : InjOn m (↑t : Set ℝ) := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have he' := (toIcoMod_eq_toIcoMod hp.period_pos (a := a)).mpr
      ((toIcoMod_eq_toIcoMod hp.period_pos).mp he)
    rwa [(toIcoMod_eq_self hp.period_pos).mpr hx',
      (toIcoMod_eq_self hp.period_pos).mpr hy'] at he'
  let z := (finite_zeros hp).toFinset ∪ t.image m
  have hs : Function.support (token μ T H D n a) ⊆ (z : Set ℝ) := by
    intro x hx
    have h : x ∈ Ico 0 T ∧ AtIndex H x n ∧ 0 < D x := by
      by_contra h
      exact hx (ite_eq_right h)
    exact Finset.mem_union.mpr (.inl ((finite_zeros hp).mem_toFinset.mpr
      ⟨Ico_subset_Icc_self h.1,h.2.1.1⟩))
  have hpos := timeFactor_pos hp.mu_pos hp.period_pos (beta_pos hn)
  change _ ≤ ((timeFactor μ T (beta n))⁻¹ * ∑ᶠ x : ℝ, token μ T H D n a x) *
    timeFactor μ T (beta n)
  rw [mul_comm _ (timeFactor _ _ _), mul_inv_cancel_left₀ hpos.ne',
    finsum_eq_sum_of_support_subset _ hs]
  have he : ∑ x ∈ s, charge μ hp.period_pos H D n a x =
      ∑ x ∈ t.image m, token μ T H D n a x := by
    rw [Finset.sum_image ht]
    unfold t
    rw [Finset.sum_filter]
    rfl
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun x _ _ => token_nonneg hp D hn a x)

theorem top_charge (hp : Profile μ T H N) (ho : Offset T H D)
    {x : ℝ} (hx : x ∈ Ioo a (a+T)) (hi : AtIndex H x n) (hd : 0 < D x)
    (hl : Tendsto (fun y => Real.sqrt (H y) / |y-x|^n) (𝓝[≠] x) (𝓝 A)) :
    charge μ hp.period_pos H D n a x = coeff n A (D x) *
      (Real.exp (μ*(x-(a+T)))) ^ beta n := by
  have hT := hp.period_pos
  let y := toIcoMod hT 0 x
  have hy : y ∈ Ico 0 T := toIcoMod_mem_Ico' hT _
  obtain ⟨k,hk⟩ := ((toIcoMod_eq_iff hT (a := 0) (b := x) (c := y)).mp rfl).2
  have hper : H ∘ (fun z => z + k • T) = H := funext (hp.periodic.zsmul k)
  have hy' : AtIndex H y n := by
    have he := analyticOrderAt_comp_of_deriv_ne_zero (f := H) (g := fun z => z + k • T)
      (z₀ := y) (by fun_prop) (by simp)
    rw [hper,← hk] at he
    exact ⟨by simpa only [hk, hp.periodic.zsmul k y] using hi.1,he.trans hi.2⟩
  have hl' : rootCoeff H y n = A := by
    have htr : Tendsto (fun z => z + k • T) (𝓝[≠] y) (𝓝[≠] x) := by
      rw [hk]
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add_const _).tendsto.mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun he => hz (add_right_cancel he)
    apply rootCoeff_eq
    apply (hl.comp htr).congr'
    filter_upwards with z
    simp only [Function.comp_apply,hp.periodic.zsmul k z,hk,add_sub_add_right_eq_sub]
  have hd' : D y = D x := by rw [hk,ho.periodic.zsmul k]
  have hf : T * Int.fract ((a-y)/T) = a+T-x := by
    have h1 : (a-y)/T = (a+T-x)/T + ((k-1 : ℤ):ℝ) := by
      rw [hk,zsmul_eq_mul]
      push_cast
      field_simp
      ring
    have h2 : (a+T-x)/T ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (by linarith [hx.2]) hT.le,
      (div_lt_iff₀ hT).mpr (by linarith [hx.1])⟩
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr h2, mul_div_cancel₀ _ hT.ne']
  unfold charge
  rw [ite_eq_left (Ioo_subset_Ico_self hx)]
  change token μ T H D n a y = _
  unfold token
  rw [ite_eq_left ⟨hy,hy',by rwa [hd']⟩, hl',hd',hf,← Real.exp_mul]
  congr 2
  ring

/-! ### Local control at strict zeros -/

theorem log_ratio {p q : ℝ} (hp : p < q) :
    Tendsto (fun R : ℝ => R^p * Real.log (2*R) / R^q) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hp)).tendsto_div_nhds_zero
  have hc := (tendsto_rpow_atTop (sub_pos.mpr hp)).const_div_atTop (Real.log 2)
  rw [← zero_add (0:ℝ)]
  apply (hc.add ht).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.log_mul (by norm_num) hR.ne', Real.rpow_sub hR]
  field_simp

theorem beta_lt {d n : ℕ} (hd : 0 < d) (hn : d < n) : beta d < beta n := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : (d:ℝ) < n := by exact_mod_cast hn
  unfold beta
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem log_small {p q : ℝ} (hp : p < q) :
    (fun R : ℝ => R ^ p * Real.log (2*R)) =o[atTop] fun R => R^q := by
  refine isLittleO_of_tendsto' ?_ (log_ratio hp)
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact fun h => ((Real.rpow_pos_of_pos hR _).ne' h).elim

theorem dilate {f : ℝ → ℝ} {C k : ℝ} (hk : 0 < k)
    (hf : Tendsto (fun R => f R / R^b) atTop (𝓝 C)) :
    Upper b (C*k^b) (fun R => f (R*k)) := by
  apply Upper.of_limit
  apply ((hf.comp (tendsto_id.atTop_mul_const hk)).mul_const (k^b)).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  change f (R*k) / (R*k)^b * k^b = _
  rw [Real.mul_rpow hR.le hk.le]
  field_simp

def basicCost (μ x δ : ℝ) (H D : ℝ → ℝ) (R : ℝ) :=
  ∫ s in -δ..δ, localPeak peak μ x H D (fun _ => 1) R s

def localCost (μ c x δ : ℝ) (H D : ℝ → ℝ) (R : ℝ) :=
  ∫ y in (x-δ)..(x+δ), toll μ c H D R y

theorem cost_shift {x δ : ℝ} (hδ : 0 < δ) (hd : ∀ s : ℝ, |s| ≤ δ → 0 < D (x+s))
    (μ c R : ℝ) : localCost μ c x δ H D R =
      basicCost μ x δ H D (R*Real.exp (μ*(x-c))) := by
  unfold localCost basicCost
  rw [sub_eq_add_neg x δ, ← intervalIntegral.integral_comp_add_left]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp only [localPeak, toll, Z]
  rw [abs_of_pos (hd s (abs_le.mpr hs)), one_mul, mul_assoc R, ← Real.exp_add,
    show μ*(x-c)+μ*s = μ*(x+s-c) by ring]

theorem strict_limit (hp : Profile μ T H N) (ho : Offset T H D)
    {x : ℝ} (hi : AtIndex H x d) (hd : 0 < D x) (hd' : 2 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
    Tendsto (fun R => basicCost μ x δ H D R / R^beta d) atTop
      (𝓝 (coeff d (rootCoeff H x d) (D x))) := by
  obtain ⟨A,ρ,_,hρ,_,hl,hc⟩ := peakcost hp ho hi hd hd'
  rw [rootCoeff_eq hl]
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδ'
  have h := (hc δ hδ hδ' (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
    (Eventually.of_forall (fun _ => rfl))).1
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hloss : loss d < beta d := sub_lt_self _ (by positivity)
  have ht := (h.trans_isLittleO (log_small hloss)).tendsto_div_nhds_zero
  rw [← zero_add (coeff _ _ _)]
  apply (ht.add_const _).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  unfold basicCost
  rw [sub_div,mul_div_cancel_right₀ _ (by positivity),sub_add_cancel]

theorem strict_small (hp : Profile μ T H N) (ho : Offset T H D)
    {x : ℝ} (hi : AtIndex H x d) (hd : 0 < D x) (hd' : 0 < d) (hlt : d < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
    Tendsto (fun R => basicCost μ x δ H D R / R^beta n) atTop (𝓝 0) := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨ρ,hρ,hc⟩ := strict_limit hp ho hi hd hd2
    refine ⟨ρ,hρ,?_⟩
    intro δ hδ hδ'
    have ht := (hc δ hδ hδ').mul (ratio_zero (beta_lt hd' hlt))
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  · have : d = 1 := by omega
    subst d
    obtain ⟨ρ,hρ,hc⟩ := peakcost_one hp ho hi hd
    refine ⟨ρ,hρ,?_⟩
    intro δ hδ hδ'
    have h := (hc δ hδ hδ' (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
      (Eventually.of_forall (fun _ => rfl))).1
    have hs : (fun R : ℝ => Real.log (2*R)) =o[atTop] (fun R => R^beta n) := by
      simpa using log_small (beta_pos (show 1 < n by omega))
    exact (h.trans_isLittleO hs).tendsto_div_nhds_zero

def Local (μ : ℝ) {T : ℝ} (hT : 0 < T) (H D : ℝ → ℝ) (n : ℕ) (a x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Upper (beta n) (charge μ hT H D n a x)
    (localCost μ (a+T) x δ H D)

theorem radius {x : ℝ} {p : ℝ → Prop} (he : ∀ᶠ y in 𝓝 x, p y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s : ℝ, |s| ≤ δ → p (x+s) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (r/2),by positivity,min_le_left _ _,fun s hs => h ?_⟩
  rw [Real.dist_eq, add_sub_cancel_left]
  linarith [(le_min_iff.mp hs).2]

theorem strict_local (hp : Profile μ T H N) (ho : Offset T H D) (hn : 4 ≤ n)
    (hmax : LargestStrict H D n) (ha : D a = 0)
    {x : ℝ} (hx : x ∈ Icc a (a+T)) (hi : AtIndex H x d) (hd : 0 < D x) (hd' : 0 < d) :
    Local μ hp.period_pos H D n a x := by
  obtain ⟨r,hr,_,hD⟩ := radius (ho.continuous.continuousAt.eventually (lt_mem_nhds hd))
  have hl := hmax.2 d ⟨x,hi,hd⟩
  have hh : x ∈ Ioo a (a+T) := by
    constructor
    · exact hx.1.lt_of_ne (fun he => hd.ne' (he ▸ ha))
    · exact hx.2.lt_of_ne (fun he => hd.ne' (by rw [he,ho.periodic,ha]))
  rcases hl.eq_or_lt with hr' | hr'
  · subst d
    obtain ⟨ρ,hρ,hc⟩ := strict_limit hp ho hi hd (by omega)
    let δ := min r ρ
    have hδ : 0 < δ := lt_min hr hρ
    obtain ⟨A,_,_,_,hlim,_⟩ := root_relative hp hi
    refine ⟨δ,hδ,?_⟩
    rw [top_charge hp ho hh hi hd hlim, ← rootCoeff_eq hlim]
    have h := dilate (Real.exp_pos (μ*(x-(a+T)))) (hc δ hδ (min_le_right _ _))
    apply h.mono _ le_rfl
    exact Eventually.of_forall fun R => le_of_eq (cost_shift hδ
      (fun s hs => hD s (hs.trans (min_le_left _ _))) μ (a+T) R)
  · obtain ⟨ρ,hρ,hc⟩ := strict_small hp ho hi hd hd' hr'
    let δ := min r ρ
    have hδ : 0 < δ := lt_min hr hρ
    refine ⟨δ,hδ,?_⟩
    have h := dilate (Real.exp_pos (μ*(x-(a+T)))) (hc δ hδ (min_le_right _ _))
    rw [zero_mul] at h
    apply h.mono _ (charge_nonneg hp D (by omega) _ _)
    exact Eventually.of_forall fun R => le_of_eq (cost_shift hδ
      (fun s hs => hD s (hs.trans (min_le_left _ _))) μ (a+T) R)

/-! ### Saturated zeros -/

/-- The local saturating exponent for k = d-2. -/
def satExp (k : ℕ) : ℝ := (k:ℝ) / (2*k+3)

theorem sat_lt (hn : 3*N+1 ≤ 4*n) (hd : 2 ≤ d) (hd' : d ≤ N) :
    satExp (d-2) < beta n := by
  have h1 : 3*(N:ℝ)+1 ≤ 4*n := by exact_mod_cast hn
  have h2 : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h3 : (d:ℝ) ≤ N := by exact_mod_cast hd'
  unfold satExp beta
  rw [Nat.cast_sub hd]
  push_cast
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem log_bound_point {s C g : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hC : 0 < C) (hR : 1 ≤ R)
    (h1 : g^2 ≤ C^2*R*s) (h2 : g*s^2 ≤ C*s) :
    g ≤ (2*C) * (R⁻¹+s)⁻¹ := by
  have hR' : 0 < R := by linarith
  have h3 : g ≤ C*R := by
    apply le_of_sq_le_sq _ (by positivity)
    apply h1.trans
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h4 : g*R⁻¹ ≤ C := by rw [← div_eq_mul_inv, div_le_iff₀ hR']; exact h3
  have h5 : g*s ≤ C := by
    rcases hs.eq_or_lt with he | hs0
    · rw [← he, mul_zero]; exact hC.le
    apply le_of_mul_le_mul_right _ hs0
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- For d ≥ 3 the two pointwise bounds give an integrable Cauchy kernel
    after scaling by u = R^(1/(2d-1)). -/
theorem sat_kernel {s C g u : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg : 0 ≤ g) (hs : 0 ≤ s) (hC : 0 < C) (hu : 0 < u)
    (h1 : g^2 ≤ C^2*u^(2*k+3)*s) (h2 : g*s^(k+2) ≤ C*s) :
    g ≤ (2*(C*u^(k+1))) * (1 + (u*s)^2)⁻¹ := by
  let B := C*u^(k+1)
  have hB : 0 < B := by unfold B; positivity
  have h3 : g^2 ≤ B^2*(u*s) := by
    unfold B
    rw [mul_pow, ← pow_mul]
    rw [show 2*k+3 = (k+1)*2+1 by omega,pow_succ u ((k+1)*2)] at h1
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (u*s) 1 with h | h
  · have h4 := le_of_sq_le_sq (h3.trans (mul_le_of_le_one_right (sq_nonneg _) h)) hB.le
    have h5 : (u*s)^2 ≤ 1 := pow_le_one₀ (by positivity) h
    change _ ≤ 2*B
    nlinarith [mul_le_of_le_one_right hg h5]
  · have hs0 : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le h) hu.le
    have h4 : g*s^(k+1) ≤ C := by
      apply le_of_mul_le_mul_right _ hs0
      rw [mul_assoc, ← pow_succ]
      exact h2
    have h5 : g*(u*s)^2 ≤ B := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (show 2 ≤ k+1 by omega)) hg).trans
      rw [mul_pow, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (mul_comm _ _)
    have h6 : g ≤ g*(u*s)^2 := le_mul_of_one_le_right hg (one_le_pow₀ h)
    change _ ≤ 2*B
    linarith

theorem sat_kernel_integral {f : ℝ → ℝ} {C δ u : ℝ} {k : ℕ}
    (hu : 0 < u) (hδ : 0 < δ) (hC : 0 < C)
    (hf : ∀ s ∈ Ioc (-δ) δ, |f s| ≤ (2*(C*u^(k+1))) * (1+(u*s)^2)⁻¹) :
    (∫ s in -δ..δ, f s) ≤ 2*C*Real.pi*u^k := by
  let K := fun x : ℝ => (1+x^2)⁻¹
  have hc : Continuous (fun x => (2*(C*u^(k+1))) * K (u*x)) := by
    unfold K
    fun_prop (disch := intros; positivity)
  have he := intervalIntegral.norm_integral_le_of_norm_le (f := f)
    (show -δ ≤ δ by linarith)
    (ae_of_all _ fun s hs => by rw [Real.norm_eq_abs]; exact hf s hs)
    (hc.intervalIntegrable (-δ) δ (μ := volume))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left K hu.ne', smul_eq_mul] at he
  have hb : (∫ y in u*(-δ)..u*δ, K y) ≤ Real.pi := by
    rw [intervalIntegral.integral_of_le (by nlinarith), ← integral_univ_inv_one_add_sq]
    exact setIntegral_le_integral integrable_inv_one_add_sq (ae_of_all _ fun y => by positivity)
  apply ((le_abs_self _).trans he).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem offset_linear (ho : Offset T H D) {x : ℝ} (hx : H x = 0) (hz : D x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, |D y| ≤ C*|y-x| := by
  have step : ∀ s : Set ℝ, x ∈ s → ∀ f, AnalyticAt ℝ f x → D =ᶠ[𝓝[s] x] f →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[s] x, |D y| ≤ C*|y-x| := by
    intro s hs f hf he
    have hz' := (he.eq_of_nhdsWithin hs).symm.trans hz
    obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hf.differentiableAt.isBigO_sub
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hb.filter_mono nhdsWithin_le_nhds] with y hy hy'
    simpa [hy,hz',Real.norm_eq_abs] using hy'
  obtain ⟨f,hf,he⟩ := ho.left x hx
  obtain ⟨g,hg,he'⟩ := ho.right x hx
  obtain ⟨C,hC,hb⟩ := step (Iic x) le_rfl f hf he
  obtain ⟨B,hB,hb'⟩ := step (Ici x) le_rfl g hg he'
  refine ⟨max B C, by positivity, ?_⟩
  rw [← nhdsLE_sup_nhdsGE, eventually_sup]
  exact ⟨hb.mono fun y hy => hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (abs_nonneg _)), hb'.mono fun y hy => hy.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩

theorem root_floor (hp : Profile μ T H N) {x : ℝ} (hi : AtIndex H x d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, |y-x|^(max d 2) ≤ B * Real.sqrt (H y) := by
  obtain ⟨A,K,hA,_,_,hr⟩ := root_relative hp hi
  have hc : Continuous (fun y => (1+K*|y-x|)*Real.exp (μ*(y-x))) := by fun_prop
  have hh : ∀ᶠ y in 𝓝 x, (1+K*|y-x|) * Real.exp (μ*(y-x)) < 2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have hu : ∀ᶠ y in 𝓝 x, |y-x| < 1 :=
    (show Continuous (fun y => |y-x|) by fun_prop).continuousAt.eventually (gt_mem_nhds (by simp))
  refine ⟨2/A,by positivity,?_⟩
  filter_upwards [hr,hh,hu] with y hy hy' hy''
  apply (pow_le_pow_of_le_one (abs_nonneg _) hy''.le (le_max_left d 2)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith [hy.2,mul_le_mul_of_nonneg_right hy'.le (Real.sqrt_nonneg (H y))]

theorem sat_near (hp : Profile μ T H N) (ho : Offset T H D)
    {x : ℝ} (hi : AtIndex H x d) (hz : D x = 0) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ R : ℝ, 1 ≤ R →
      toll μ c H D R y ^ 2 ≤ C^2*R*|y-x| ∧
      toll μ c H D R y * |y-x|^(max d 2) ≤ C*|y-x| := by
  obtain ⟨E,hE,he⟩ := offset_linear ho hi.1 hz
  obtain ⟨B,hB,hb⟩ := root_floor hp hi
  let U := Real.exp (μ*(x-c)) + 1
  have hu : 0 < U := by unfold U; positivity
  have hw : ∀ᶠ y in 𝓝 x, Real.exp (μ*(y-c)) < U :=
    (show Continuous (fun y => Real.exp (μ*(y-c))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by unfold U; simp))
  let C := 1+2*U*E+B*E
  have hC : 0 < C := by unfold C; positivity
  have hC' : 2*U*E ≤ C^2 := by
    have : 1 ≤ C := by unfold C; nlinarith [mul_pos hu hE,mul_pos hB hE]
    have : 2*U*E ≤ C := by unfold C; nlinarith [mul_pos hB hE]
    nlinarith
  have hC'' : B*E ≤ C := by unfold C; nlinarith [mul_pos hu hE]
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hb,hw] with y hD hh hU
  intro R hR
  have hr : 0 < R := by linarith
  obtain ⟨hg,hg₁,hg₂⟩ := abs_peak (Z_pos hr μ c y) (Real.sqrt_nonneg (H y)) (D y)
  unfold toll
  constructor
  · apply hg₁.trans
    calc
      _ ≤ 2*(R*U)*(E*|y-x|) := by unfold Z; gcongr
      _ = (2*U*E)*R*|y-x| := by ring
      _ ≤ _ := by gcongr
  · apply (mul_le_mul_of_nonneg_left hh hg).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hg₂.trans hD) hB.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC'' (abs_nonneg _)

/-- Bounds on one saturated interval with the paper's local exponent.
    Constants and radius are independent of the scale R. -/
theorem saturated_cost (hp : Profile μ T H N) (ho : Offset T H D)
    {x : ℝ} (hi : AtIndex H x d) (hz : D x = 0) (c : ℝ) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 < B ∧ ∀ δ, 0 < δ → δ ≤ ρ → ∀ R : ℝ, 1 ≤ R →
      localCost μ c x δ H D R ≤
        B * (if d ≤ 2 then Real.log (2*R) else R ^ satExp (d-2)) := by
  obtain ⟨C,hC,h⟩ := sat_near hp ho hi hz c
  obtain ⟨ρ,hρ,hρ',hl⟩ := radius h
  refine ⟨ρ,if d ≤ 2 then 4*C else 2*C*Real.pi,hρ,by split <;> positivity,?_⟩
  intro δ hδ hδ' R hR
  have hr : 0 < R := by linarith
  have hb : ∀ s ∈ Ioc (-δ) δ,
      toll μ c H D R (x+s)^2 ≤ C^2*R*|s| ∧
      toll μ c H D R (x+s)*|s|^(max d 2) ≤ C*|s| := by
    intro s hs
    have hs' := abs_le.mpr (show -δ ≤ s ∧ s ≤ δ from ⟨hs.1.le, hs.2⟩)
    simpa only [add_sub_cancel_left] using hl s (hs'.trans hδ') R hR
  unfold localCost
  rw [sub_eq_add_neg x δ, ← intervalIntegral.integral_comp_add_left]
  by_cases hd : d ≤ 2
  · rw [ite_eq_left hd,ite_eq_left hd,show 4*C*Real.log (2*R) = (2*C)*(2*Real.log (2*R)) by ring]
    apply (le_abs_self _).trans
    apply log_kernel_bound hδ (hδ'.trans hρ') (inv_pos.mpr hr) hR (by rw [inv_inv]) (by positivity)
    intro s hs
    have hs' := abs_le.mpr (show -δ ≤ s ∧ s ≤ δ from ⟨hs.1.le, hs.2⟩)
    have hx := hb s hs
    rw [max_eq_right hd] at hx
    rw [abs_of_nonneg (toll_nonneg hr _ _ _ _ _)]
    exact log_bound_point (abs_nonneg _) (hs'.trans (hδ'.trans hρ')) hC hR hx.1 hx.2
  · let k := d-2
    let u := R ^ (1/(2*(k:ℝ)+3))
    have hu : 0 < u := by unfold u; positivity
    have hu' : u^(2*k+3) = R := by
      unfold u
      rw [← Real.rpow_mul_natCast hr.le]
      push_cast
      rw [one_div, inv_mul_cancel₀ (by positivity),Real.rpow_one]
    have hu'' : R ^ satExp (d-2) = u^k := by
      unfold u
      rw [← Real.rpow_mul_natCast hr.le]
      change R^satExp k = _
      unfold satExp
      congr 1
      ring
    rw [ite_eq_right hd,ite_eq_right hd,hu'']
    apply sat_kernel_integral hu hδ hC
    intro s hs
    have hx := hb s hs
    have hg := toll_nonneg hr μ c H D (x+s)
    rw [abs_of_nonneg hg,← sq_abs (u*s),abs_mul,abs_of_pos hu]
    apply sat_kernel (by unfold k; omega) hg (abs_nonneg _) hC hu
    · rw [hu']
      exact hx.1
    · rw [show k+2 = max d 2 by unfold k; omega]
      exact hx.2

theorem saturated_local (hp : Profile μ T H N) (ho : Offset T H D) (hn : 3*N+1 ≤ 4*n)
    {x : ℝ} (hi : AtIndex H x d) (hz : D x = 0) (a : ℝ) :
    Local μ hp.period_pos H D n a x := by
  obtain ⟨δ,C,hδ,_,hl⟩ := saturated_cost hp ho hi hz (a+T)
  let f := fun R : ℝ => if d ≤ 2 then Real.log (2*R) else R ^ satExp (d-2)
  have hn' : 2 ≤ n := by have := hp.large; omega
  have ht : Tendsto (fun R : ℝ => f R / R^beta n) atTop (𝓝 0) := by
    by_cases hd : d ≤ 2
    · simpa [f,hd] using log_ratio (beta_pos hn')
    · simpa [f,hd] using ratio_zero (sat_lt hn (show 2 ≤ d by omega) (hp.index_le hi))
  have hu : Upper (beta n) 0 (fun R => C*f R) := by
    apply Upper.of_limit
    simpa only [mul_zero,mul_div_assoc] using ht.const_mul C
  refine ⟨δ,hδ,hu.mono ?_ (charge_nonneg hp D hn' _ _)⟩
  exact (eventually_ge_atTop 1).mono fun R hR => hl δ hδ le_rfl R hR

theorem regular_local (hp : Profile μ T H N) (ho : Offset T H D) (hn : 4 ≤ n)
    {x : ℝ} (hx : H x ≠ 0) (a : ℝ) : Local μ hp.period_pos H D n a x := by
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun z => (hp.analytic z).continuousAt
  have hx' := Real.sqrt_pos_of_pos ((hp.nonneg x).lt_of_ne hx.symm)
  let C := |D x| / Real.sqrt (H x) + 1
  have hne : ∀ᶠ y in 𝓝 x, 0 < Real.sqrt (H y) :=
    hH.sqrt.continuousAt.eventually (lt_mem_nhds hx')
  have hbd : ∀ᶠ y in 𝓝 x, |D y| / Real.sqrt (H y) < C :=
    (ho.continuous.abs.continuousAt.div hH.sqrt.continuousAt hx'.ne').eventually
      (gt_mem_nhds (by unfold C; simp))
  obtain ⟨δ,hδ,_,h⟩ := radius (hne.and hbd)
  let W := (x+δ-(x-δ))*C
  have hsmall : Upper (beta n) 0 (fun _ => W) :=
    Upper.of_limit ((tendsto_rpow_atTop (beta_pos (by omega : 1 < n))).const_div_atTop W)
  refine ⟨δ,hδ,hsmall.mono ?_ (charge_nonneg hp D (by omega) _ _)⟩
  filter_upwards [eventually_gt_atTop 0] with R hR
  have ht := toll_cont hH ho.continuous μ (a+T) R
  have hle : ∀ y ∈ Icc (x-δ) (x+δ), toll μ (a+T) H D R y ≤ C := by
    intro y hy
    have hs := h (y-x) (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    rw [add_sub_cancel] at hs
    exact ((le_div_iff₀ hs.1).mpr
      (abs_peak (Z_pos hR μ (a+T) y) (Real.sqrt_nonneg (H y)) (D y)).2.2).trans hs.2.le
  have hbound := intervalIntegral.integral_mono_on (show x-δ ≤ x+δ by linarith)
    (ht.intervalIntegrable _ _ (μ := volume)) (intervalIntegrable_const (c := C)) hle
  simpa [W,localCost,smul_eq_mul] using hbound

theorem local_all (hp : Profile μ T H N) (ho : Offset T H D)
    (hmax : LargestStrict H D n) (hn : 3*N+1 ≤ 4*n) (ha : D a = 0) :
    ∀ x ∈ Icc a (a+T), Local μ hp.period_pos H D n a x := by
  intro x hx
  have hn' : 4 ≤ n := by have := hp.large; omega
  by_cases hz : H x = 0
  · obtain ⟨d,hd,hi⟩ := zero_index hp hz
    rcases (ho.nonneg x hz).eq_or_lt with he | he
    · exact saturated_local hp ho hn hi he.symm a
    · exact strict_local hp ho hn' hmax ha hx hi he hd
  · exact regular_local hp ho hn' hz a

/-! ### Assembly over one period -/

theorem cover_integral (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (hab : a ≤ b) (s : Finset ℝ) (ρ : ℝ → ℝ) (hρ : ∀ x ∈ s, 0 < ρ x)
    (hcov : Icc a b ⊆ ⋃ x ∈ s, Ioo (x-ρ x) (x+ρ x)) :
    (∫ y in a..b, f y) ≤ ∑ x ∈ s, ∫ y in (x-ρ x)..(x+ρ x), f y := by
  let F := fun x => (Ioc (x-ρ x) (x+ρ x)).indicator f
  have hi : ∀ x ∈ s, Integrable (F x) := fun x _ =>
    hc.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have hnn : ∀ x y, 0 ≤ F x y := fun x y => Set.indicator_nonneg (fun z _ => hf z) y
  calc
    _ = ∫ y, (Ioc a b).indicator f y := by
      rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hab]
    _ ≤ ∫ y, ∑ x ∈ s, F x y := by
      apply integral_mono (hc.integrableOn_Ioc.integrable_indicator
        measurableSet_Ioc) (integrable_finsetSum s hi)
      intro y
      by_cases hy : y ∈ Ioc a b
      · obtain ⟨x,hx⟩ := mem_iUnion.mp (hcov (Ioc_subset_Icc_self hy))
        obtain ⟨hx',hxy⟩ := mem_iUnion.mp hx
        have hxF : F x y = f y := Set.indicator_of_mem (Ioo_subset_Ioc_self hxy) f
        rw [Set.indicator_of_mem hy,← hxF]
        exact Finset.single_le_sum (fun z _ => hnn z y) hx'
      · rw [Set.indicator_of_notMem hy]
        exact Finset.sum_nonneg fun x _ => hnn x y
    _ = _ := by
      rw [integral_finsetSum s hi]
      apply Finset.sum_congr rfl
      intro x hx
      unfold F
      rw [integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith [hρ x hx])]

theorem Upper.sum {C : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (s : Finset ℝ)
    (h : ∀ x ∈ s, Upper b (C x) (f x)) :
    Upper b (∑ x ∈ s, C x) (fun R => ∑ x ∈ s, f x R) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun _ => by simp⟩
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih
      (fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem enlarge {S : Set ℝ} (hab : a ≤ b) (hS : IsOpen S) (hc : Icc a b ⊆ S) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (a-δ) (b+δ) ⊆ S := by
  obtain ⟨r,hr,_,hl⟩ := radius (p := fun x => x ∈ S)
    (hS.mem_nhds (hc (left_mem_Icc.mpr hab)))
  obtain ⟨t,ht,_,hu⟩ := radius (p := fun x => x ∈ S)
    (hS.mem_nhds (hc (right_mem_Icc.mpr hab)))
  refine ⟨min r t,lt_min hr ht,?_⟩
  intro y hy
  rcases lt_or_ge y a with h | h
  · have he := hl (y-a) (abs_le.mpr
      ⟨by linarith [hy.1,min_le_left r t],by linarith⟩)
    rwa [add_sub_cancel] at he
  rcases le_or_gt y b with h' | h'
  · exact hc ⟨h,h'⟩
  · have he := hu (y-b) (abs_le.mpr
      ⟨by linarith,by linarith [hy.2,min_le_right r t]⟩)
    rwa [add_sub_cancel] at he

theorem total (hp : Profile μ T H N) (ho : Offset T H D)
    (hmax : LargestStrict H D n) (hn : 3*N+1 ≤ 4*n) (ha : D a = 0) :
    Total μ T H D n a := by
  classical
  have hx := local_all hp ho hmax hn ha
  unfold Local at hx
  choose! ρ hρ hc using hx
  let I := fun x => Ioo (x-ρ x) (x+ρ x)
  have hI : ∀ x ∈ Icc a (a+T), I x ∈ 𝓝 x := by
    intro x h
    exact Ioo_mem_nhds (sub_lt_self x (hρ x h)) (lt_add_of_pos_right x (hρ x h))
  obtain ⟨s,hs,hcov⟩ := isCompact_Icc.elim_nhds_subcover I hI
  have ho' : IsOpen (⋃ x ∈ s, I x) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  obtain ⟨δ,hδ,hcov'⟩ := enlarge (le_add_of_nonneg_right hp.period_pos.le) ho' hcov
  have hn' : 2 ≤ n := by have := hp.large; omega
  have hsum := Upper.sum (C := charge μ hp.period_pos H D n a)
    (f := fun x => localCost μ (a+T) x (ρ x) H D) s (fun x hx => hc x (hs x hx))
  refine ⟨δ,hδ,hsum.mono ?_ (charge_sum hp D hn' a s)⟩
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun z => (hp.analytic z).continuousAt
  exact cover_integral _ (toll_cont hH ho.continuous μ (a+T) R) (toll_nonneg hR _ _ _ _)
    (by linarith [hp.period_pos]) s ρ (fun x hx => hρ x (hs x hx)) hcov'

end Rise

/-- Sharp comparison including both moving endpoints and the prescribed
    coefficient for arbitrary nonnegative t on either negative side. -/
theorem comparisonGap : ComparisonGap := by
  intro μ T H D N n hp ho hmax hn
  have hn' : 4 ≤ n := by have := hp.large; omega
  exact Rise.comparison_of_total hp ho hn' (fun _ _ ha => Rise.total hp ho hmax hn ha)

/-- After the rising comparison, only the independent transport estimates remain. -/
theorem lemma31_of_transport (ht : TransportGap) : Lemma31 :=
  lemma31_of_estimates comparisonGap ht

end PrimePeriod.Crossing
end

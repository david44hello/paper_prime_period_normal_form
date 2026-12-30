-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.Division

@[expose] public section
/-!
# Analytic consecutive differences with amplitude

`paramDivision` is the result for the diagonal of the transformed edge in
The amplitude is the middle argument. The solution uses the same
mean-zero primitive as `PrimePeriod.Division` on every fixed-amplitude slice.

* `input_disc` expands the Fourier integrals about any real amplitude.
  The two phase shears control every Taylor coefficient on one step disk.
* `mode_disc` uses the primitive-step hypotheses and power series uniqueness
  to divide each coefficient on a smaller disk. The fixed-amplitude modes
  are recovered even at resonant steps by differentiating the product.
* `joint` sums in the phase, amplitude and step variables using two analytic
  evaluations of continuous linear maps.
-/

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology
namespace PrimePeriod.ParamDivision
open PrimePeriod.Division

abbrev Data := ℝ → ℝ → ℝ → ℝ
abbrev Triple := ℝ × ℝ × ℝ
def asMap (F : Data) (x : Triple) := F x.1 x.2.1 x.2.2
def atAmp (F : Data) (z : ℝ) (y t : ℝ) := F y z t

structure Regular (U : Set ℝ) (r : ℝ) (F : Data) : Prop where
  periodic : ∀ t ∈ U, ∀ z : ℝ, |z| < r → Function.Periodic (fun y => F y z t) τ
  analytic : ∀ t ∈ U, ∀ y z : ℝ, |z| < r → AnalyticAt ℝ (asMap F) (y,z,t)

def CyclicZero (U : Set ℝ) (r : ℝ) (F : Data) : Prop :=
  ∀ z : ℝ, |z| < r → Division.CyclicZero U (atAmp F z)

variable {U : Set ℝ} {r z t : ℝ} {F : Data}

lemma Regular.slice (h : Regular U r F) (hz : |z| < r) :
    Division.Regular U (atAmp F z) := by
  refine ⟨fun t ht => h.periodic t ht z hz, ?_⟩
  intro t ht y
  exact (h.analytic t ht y z hz).comp_of_eq (f := fun x : ℝ × ℝ => (x.1,z,x.2))
    (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl

def primitive (F : Data) (y z t : ℝ) : ℝ := solution (atAmp F z) y t

theorem fixed_amplitude (ho : IsOpen U) (h : Regular U r F)
    (hc : CyclicZero U r F) (hz : |z| < r) :
    Division.Regular U (atAmp (primitive F) z) ∧
      (∀ t ∈ U, ∫ y in (0:ℝ)..τ, primitive F y z t = 0) ∧
      ∀ t ∈ U, ∀ y, primitive F (y+t) z t - primitive F y z t = F y z t :=
  solve_of_expFamily ho (h.slice hz) (hc z hz) (fun _ => input_decay ho (h.slice hz))

theorem anchored (ho : IsOpen U) (h0 : ∀ t ∈ U, ∀ y, F y 0 t = 0)
    (ht : t ∈ U) (y : ℝ) : primitive F y 0 t = 0 := by
  have he (n : ℤ) : coeff (atAmp F 0) n =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [ho.mem_nhds ht] with s hs
    simp [coeff, atAmp, h0 s hs]
  have hm (n : ℤ) : mode (atAmp F 0) n t = 0 := by
    simp [mode, (he n).eq_of_nhds, (he n).deriv_eq]
  simp [primitive, solution, series, hm]

/-! ### Local Taylor coefficients on a phase segment

The integer d denotes total degree. Each assignment of the d slots of
the multilinear map to the three coordinate axes gives one monomial.
Group the terms with exactly k amplitude slots before summing over d. -/
abbrev Jet := FormalMultilinearSeries ℝ Triple ℝ
abbrev Slots (d : ℕ) := Fin d → Fin 3
variable {d : ℕ}

def basis (i : Fin 3) : Triple := ![(1,0,0), (0,1,0), (0,0,1)] i

def degree (σ : Slots d) (j : Fin 3) := (Finset.univ.filter (fun i => σ i = j)).card

def scalar (x u w : ℂ) (i : Fin 3) : ℂ := ![x,u,w] i

lemma prod_scalar (σ : Slots d) (x u w : ℂ) :
    (∏ i, scalar x u w (σ i)) =
      x ^ degree σ 0 * w ^ degree σ 2 * u ^ degree σ 1 := by
  unfold degree
  simp_rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  generalize σ i = j
  fin_cases j <;> simp [scalar]

def constantTerm (p : Jet) (σ : Slots d) : ℂ := ↑(p d (fun i => basis (σ i)))

def term (p : Jet) (σ : Slots d) (x w : ℂ) : ℂ :=
  x ^ degree σ 0 * w ^ degree σ 2 * constantTerm p σ

def block (p : Jet) (d k : ℕ) (x w : ℂ) : ℂ :=
  ∑ σ : Slots d, if degree σ 1 = k then term p σ x w else 0

lemma real_polynomial (p : Jet) (d : ℕ) (x u s : ℝ) :
    (p d (fun _ => (x,u,s)) : ℂ) =
      ∑ σ : Slots d, term p σ x s * (u:ℂ)^degree σ 1 := by
  let v : Fin 3 → ℝ := ![x,u,s]
  have he : (x,u,s) = ∑ b : Fin 3, v b • basis b := by
    ext <;> simp [Fin.sum_univ_three,v,basis]
  rw [he, (p d).map_sum (fun (_ : Fin d) b => v b • basis b), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [(p d).map_smul_univ (fun i => v (σ i)) (fun i => basis (σ i)), smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_prod]
  have hv (i : Fin 3) : (v i : ℂ) = scalar x u s i := by fin_cases i <;> rfl
  simp_rw [hv, prod_scalar]
  unfold term constantTerm
  ring

lemma term_bound (p : Jet) (σ : Slots d) {x w : ℂ} {D : ℝ} (hD : 0 < D)
    (hx : ‖x‖ ≤ D) (hw : ‖w‖ ≤ D) :
    ‖term p σ x w‖ * D ^ degree σ 1 ≤ D^d * ‖p d‖ := by
  have hs (i : Fin 3) : ‖scalar x D w i‖ ≤ D := by
    fin_cases i <;> simp [scalar,hx,hw,abs_of_pos hD]
  have ha (i : Fin 3) : ‖basis i‖ = 1 := by
    fin_cases i <;> simp [basis, Prod.norm_def]
  have hc : ‖constantTerm p σ‖ ≤ ‖p d‖ := by
    rw [constantTerm, Complex.norm_real]
    exact ((p d).le_opNorm _).trans (by simp [ha])
  have hprod : ‖∏ i, scalar x D w (σ i)‖ ≤ D^d := by
    rw [norm_prod]
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖scalar x D w (σ i)‖)
      (g := fun _ => D) (fun _ _ => norm_nonneg _) (fun i _ => hs (σ i))
    simpa using this
  rw [prod_scalar, norm_mul, norm_pow (D:ℂ), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hD] at hprod
  rw [term, norm_mul, mul_right_comm]
  exact mul_le_mul hprod hc (norm_nonneg _) (by positivity)

lemma block_bound (p : Jet) (d k : ℕ) {x w : ℂ} {D : ℝ} (hD : 0 < D)
    (hx : ‖x‖ ≤ D) (hw : ‖w‖ ≤ D) :
    ‖block p d k x w‖ ≤ ‖p d‖ * (3*D)^d / D^k := by
  rw [le_div_iff₀ (by positivity)]
  unfold block
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _σ : Slots d, D^d * ‖p d‖ := by
      apply Finset.sum_le_sum
      intro σ _
      split
      · rename_i he
        rw [← he]
        exact term_bound p σ hD hx hw
      · simp; positivity
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Slots, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

def integrated (p : Jet) (a b : ℝ) (n : ℤ) (d k : ℕ) (w : ℂ) :=
  ∫ x in a..b, wave (-n) x * block p d k (↑(x-a)) w

def moment (p : Jet) (a b : ℝ) (n : ℤ) (σ : Slots d) : ℂ :=
  ∫ x in a..b, wave (-n) x * (↑(x-a) : ℂ)^degree σ 0 * constantTerm p σ

lemma integrated_eq (p : Jet) (a b : ℝ) (n : ℤ) (d k : ℕ) (w : ℂ) :
    integrated p a b n d k w =
      ∑ σ : Slots d, if degree σ 1 = k then moment p a b n σ * w ^ degree σ 2 else 0 := by
  let g := fun (σ : Slots d) (x : ℝ) =>
    wave (-n) x * (if degree σ 1 = k then term p σ (↑(x-a)) w else 0)
  have hg (σ : Slots d) : Continuous (g σ) := by
    unfold g wave term
    by_cases he : degree σ 1 = k <;> simp only [he, ite_true, ite_false] <;> fun_prop
  unfold integrated block
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := g) (fun σ _ => (hg σ).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : degree σ 1 = k
  · rw [ite_eq_left he, moment, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, ite_eq_left he, term]
    ring
  · simp [g, he]

lemma integrated_diff (p : Jet) (a b : ℝ) (n : ℤ) (d k : ℕ) :
    Differentiable ℂ (integrated p a b n d k) := by
  rw [show integrated p a b n d k = _ from funext (integrated_eq p a b n d k)]
  apply Differentiable.fun_sum
  intro σ _
  by_cases he : degree σ 1 = k <;> simp only [he, ite_true, ite_false] <;> fun_prop

lemma integrated_sum (p : Jet) (a b : ℝ) (n : ℤ) (d : ℕ) (u s : ℝ) :
    ∑' k, integrated p a b n d k s * (u:ℂ)^k =
      ∫ x in a..b, wave (-n) x * (p d (fun _ => (x-a,u,s)) : ℂ) := by
  let g := fun (σ : Slots d) (k : ℕ) =>
    (if degree σ 1 = k then moment p a b n σ * (s:ℂ)^degree σ 2 else 0) * (u:ℂ)^k
  have hg (σ : Slots d) : HasSum (g σ)
      (moment p a b n σ * (s:ℂ)^degree σ 2 * (u:ℂ)^degree σ 1) := by
    convert hasSum_single (f := g σ) (degree σ 1)
      (fun k hk => by simp [g,Ne.symm hk]) using 1
    simp [g]
  simp_rw [integrated_eq, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (f := g) (fun σ _ => (hg σ).summable)]
  simp_rw [(fun σ => (hg σ).tsum_eq), real_polynomial, Finset.mul_sum]
  let m := fun (σ : Slots d) (x : ℝ) =>
    wave (-n) x * (term p σ (↑(x-a)) s * (u:ℂ)^degree σ 1)
  have hm (σ : Slots d) : Continuous (m σ) := by unfold m term wave; fun_prop
  rw [intervalIntegral.integral_finsetSum (f := m) (fun σ _ => (hm σ).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [moment, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [m,term]
  ring

lemma power_bound {M R : ℝ} (_hR : 0 < R) {C : ℕ → ℂ} (hC : ∀ k, ‖C k‖ ≤ M / R ^ k)
    (u : ℂ) (k : ℕ) : ‖C k * u^k‖ ≤ M * (‖u‖/R)^k := by
  rw [norm_mul,norm_pow,div_pow,← mul_div_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hC k) (by positivity)

lemma power_summable {M R : ℝ} (hR : 0 < R) {C : ℕ → ℂ} (hC : ∀ k, ‖C k‖ ≤ M / R ^ k)
    {u : ℂ} (hu : ‖u‖ < R) : Summable (fun k => C k * u^k) := by
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖u‖ / R)
    ((div_lt_one hR).mpr hu)
  exact Summable.of_norm_bounded (hs.mul_left M) (power_bound hR hC u)

lemma power_unique {M R : ℝ} (hR : 0 < R) {C : ℕ → ℂ} (hC : ∀ k, ‖C k‖ ≤ M / R ^ k)
    (he : ∀ u : ℝ, |u| < R → ∑' k, C k * (u:ℂ)^k = 0) : ∀ k, C k = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ C
  let ρ : NNReal := ⟨R,hR.le⟩
  have hp : (ρ : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound M
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (le_div_iff₀ (pow_pos hR k)).mp (hC k)
  have hr : 0 < p.radius := (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hR : 0 < ρ)).trans_le hp
  have hps := (p.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have hh : AnalyticOnNhd ℂ p.sum (ball 0 R) := by
    intro w hw
    apply (p.hasFPowerSeriesOnBall hr).analyticAt_of_mem
    rw [mem_eball, edist_dist]
    apply lt_of_lt_of_le _ hp
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hw
  have hzero : EqOn p.sum 0 (ball 0 R) := by
    refine diameter_unique hR hh (fun _ _ => analyticAt_const) ?_
    intro u hu
    simpa only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Pi.zero_apply] using he u hu
  have h0 : p = 0 := hps.eq_zero_of_eventually (hzero.eventuallyEq_of_mem (ball_mem_nhds _ hR))
  intro k
  have hc : (p k) (fun _ => (1:ℂ)) = 0 := by rw [h0]; rfl
  simpa [p,FormalMultilinearSeries.ofScalars_apply_eq] using hc

/-- Local power expansion in the real amplitude, with all coefficients
holomorphic in a common complex step disk and bounds uniform in n. -/
def Expansion (g : ℤ → ℝ → ℝ → ℂ) : Prop :=
  ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∃ G : ℤ → ℕ → ℂ → ℂ,
    (∀ n k, ∀ w ∈ ball (0:ℂ) R, AnalyticAt ℂ (G n k) w ∧ ‖G n k w‖ ≤ M / R^k) ∧
    (∀ n, ∀ u s : ℝ, |u| < R → |s| < R →
      HasSum (fun k => G n k s * (u:ℂ)^k) (g n u s))

def seg (F : Data) (a b : ℝ) (n : ℤ) (u s : ℝ) :=
  ∫ x in a..b, wave (-n) x * ↑(F x u s)

lemma segment_local {a : ℝ} (ha : AnalyticAt ℝ (asMap F) (a,0,0)) :
    ∀ᶠ b in 𝓝 a, Expansion (seg F a b) := by
  obtain ⟨p,R,hp⟩ := ha
  obtain ⟨ρ,hρ,hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ' : 0 < (ρ:ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ)
  let D := (ρ:ℝ)/3
  have hD : 0 < D := by unfold D; positivity
  have h3 : 3 * D = ρ := by unfold D; ring
  have hlt : D < ρ := by unfold D; linarith
  have hsum := p.summable_norm_mul_pow (hρR.trans_le hp.r_le)
  filter_upwards [ball_mem_nhds a hD] with b hb
  have hxb (x : ℝ) (hx : x ∈ uIcc a b) : ‖x-a‖ < D := by
    rw [← dist_eq_norm]
    exact (convex_ball a _).ordConnected.uIcc_subset (mem_ball_self hD) hb hx
  let B (d : ℕ) := ‖p d‖ * (ρ:ℝ)^d * |b-a|
  have hB : Summable B := hsum.mul_right |b-a|
  let M := (∑' d, B d) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (tsum_nonneg (fun i => by unfold B; positivity)) zero_lt_one
  have hi (n : ℤ) (d k : ℕ) (w : ℂ) (hw : w ∈ ball 0 D) :
      ‖integrated p a b n d k w‖ ≤ B d / D^k := by
    unfold B
    rw [mul_div_right_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, wave_real_norm, one_mul, ← h3]
    exact block_bound p d k hD
      (by rw [Complex.norm_real]; exact (hxb x (uIoc_subset_uIcc hx)).le)
      (le_of_lt (by simpa [mem_ball] using hw))
  let G := fun n k w => ∑' d, integrated p a b n d k w
  have hG (n : ℤ) (k : ℕ) (w : ℂ) (hw : w ∈ ball 0 D) :
      AnalyticAt ℂ (G n k) w ∧ ‖G n k w‖ ≤ M / D^k := by
    have hu : Summable (fun d => B d / D^k) := by
      simp_rw [div_eq_mul_inv]
      exact hB.mul_right _
    constructor
    · exact (Complex.differentiableOn_tsum_of_summable_norm hu
        (fun d => (integrated_diff p a b n d k).differentiableOn) isOpen_ball
        (fun d v hv => hi n d k v hv)).analyticAt (isOpen_ball.mem_nhds hw)
    · have hs := Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => hi n d k w hw) hu
      refine (norm_tsum_le_tsum_norm hs).trans
        ((hs.tsum_le_tsum (fun d => hi n d k w hw) hu).trans ?_)
      rw [tsum_div_const]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨D,M,hD,hM,G,hG,?_⟩
  intro n u s hu hs
  have hs' : (s:ℂ) ∈ ball 0 D := by simpa [mem_ball] using hs
  have hu' : ‖(u:ℂ)‖ < D := by simpa using hu
  have hgs := power_summable hD (C := fun k => G n k s) (fun k => (hG n k s hs').2) hu'
  apply hgs.hasSum_iff.mpr
  let A := fun d k => integrated p a b n d k s * (u:ℂ)^k
  have hA : Summable (Function.uncurry A) := by
    have hsumm := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖(u:ℂ)‖ / D)
      ((div_lt_one hD).mpr hu')
    refine Summable.of_norm_bounded (summable_mul_of_summable_norm hB.norm hsumm.norm) ?_
    rintro ⟨d,k⟩
    exact power_bound hD (C := fun j => integrated p a b n d j s)
      (fun j => hi n d j s hs') u k
  dsimp only [G]
  simp_rw [← tsum_mul_right]
  rw [hA.tsum_comm]
  dsimp only [A]
  simp_rw [integrated_sum]
  let g := fun (d : ℕ) (x : ℝ) => wave (-n) x * (p d (fun _ => (x-a,u,s)) : ℂ)
  have hc (d : ℕ) : Continuous (g d) := by
    unfold g wave
    fun_prop
  have hm (x : ℝ) (hx : x ∈ uIcc a b) : ‖(x-a,u,s)‖ < (ρ:ℝ) := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs u,Real.norm_eq_abs s]
    exact max_lt ((hxb x hx).trans hlt) (max_lt (hu.trans hlt) (hs.trans hlt))
  have hg (d : ℕ) (x : ℝ) (hx : x ∈ uIcc a b) : ‖g d x‖ ≤ ‖p d‖ * (ρ:ℝ)^d := by
    unfold g
    rw [norm_mul, wave_real_norm, one_mul, Complex.norm_real]
    refine ((p d).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm x hx).le d) (norm_nonneg _)
  rw [interval_tsum_bounded hsum hc hg]
  apply intervalIntegral.integral_congr
  intro x hx
  have hev : (x-a,u,s) ∈ eball (0 : Triple) R := by
    rw [mem_eball,edist_dist,dist_zero_right]
    refine lt_trans ?_ hρR
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hρ']
    exact hm x hx
  have hh := (Complex.hasSum_ofReal.mpr (hp.hasSum hev)).mul_left (wave (-n) x)
  simpa only [Prod.mk_add_mk, add_sub_cancel, zero_add, asMap, g] using hh.tsum_eq

lemma segment_global (ho : IsOpen U) (h : Regular U r F) (ht : (0:ℝ) ∈ U) (hr : 0 < r)
    (a b : ℝ) : Expansion (seg F a b) := by
  refine isPreconnected_univ.induction₂ (fun x y => Expansion (seg F x y))
    ?_ ?_ ?_ (mem_univ a) (mem_univ b)
  · intro x _
    simpa only [nhdsWithin_univ] using segment_local (h.analytic 0 ht x 0 (by simpa using hr))
  · intro x y z _ _ _ hxy hyz
    obtain ⟨R,M,hR,hM,P,hP,hPr⟩ := hxy
    obtain ⟨D,N,hD,hN,Q,hQ,hQr⟩ := hyz
    obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp ho 0 ht
    let L := min (min R D) (min e r)
    have hL : 0 < L := by unfold L; positivity
    have hLR : L ≤ R := (min_le_left _ _).trans (min_le_left _ _)
    have hLD : L ≤ D := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨L,M+N,hL,by positivity, fun n k w => P n k w + Q n k w, ?_, ?_⟩
    · intro n k w hw
      have hp := hP n k w (ball_subset_ball hLR hw)
      have hq := hQ n k w (ball_subset_ball hLD hw)
      constructor
      · exact hp.1.add hq.1
      · dsimp only
        rw [add_div]
        refine (norm_add_le _ _).trans (add_le_add (hp.2.trans ?_) (hq.2.trans ?_))
        · gcongr
        · gcongr
    · intro n u s hu hs
      have hs' : s ∈ U := heU (by
        have hv := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _) : L ≤ e)
        simpa [mem_ball] using hv)
      have hu' := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _) : L ≤ r)
      have hh : Continuous (fun w : ℝ => wave (-n) w * ↑(F w u s)) :=
        (show Continuous (fun w : ℝ => wave (-n) w) by unfold wave; fun_prop).mul
          (Complex.continuous_ofReal.comp ((h.slice hu').cont hs'))
      have ha := (hPr n u s (hu.trans_le hLR) (hs.trans_le hLR)).add
        (hQr n u s (hu.trans_le hLD) (hs.trans_le hLD))
      have heq : seg F x y n u s + seg F y z n u s = seg F x z n u s :=
        intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
      rw [heq] at ha
      simpa only [add_mul] using ha
  · intro x y _ _ hxy
    obtain ⟨R,M,hR,hM,P,hP,hPr⟩ := hxy
    refine ⟨R,M,hR,hM,fun n k w => -P n k w, ?_, ?_⟩
    · intro n k w hw
      exact ⟨(hP n k w hw).1.neg, by rw [norm_neg]; exact (hP n k w hw).2⟩
    · intro n u s hu hs
      have heq : seg F y x n u s = -seg F x y n u s :=
        intervalIntegral.integral_symm _ _
      rw [heq]
      simpa only [neg_mul] using (hPr n u s hu hs).neg

/-! ### Shears, with a common step radius for every amplitude degree -/

def shifted (F : Data) (z t c : ℝ) (y u s : ℝ) := F (y + c*s) (z+u) (t+s)
def raw (F : Data) (z t : ℝ) (n : ℤ) (u s : ℝ) := coeff (atAmp F (z+u)) n (t+s)

lemma shifted_regular (h : Regular U r F) (_hz : |z| < r) (t c : ℝ) :
    Regular {s : ℝ | t+s ∈ U} (r - |z|) (shifted F z t c) := by
  have hu' (u : ℝ) (hu : |u| < r - |z|) : |z+u| < r := by
    linarith [abs_add_le z u]
  constructor
  · intro s hs u hu y
    dsimp only [shifted]
    rw [add_right_comm]
    exact h.periodic _ hs _ (hu' u hu) _
  · intro s hs y u hu
    have hpair : AnalyticAt ℝ (fun x : Triple => x.2) (y,u,s) := analyticAt_snd
    have ha : AnalyticAt ℝ (fun x : Triple => x.2.1) (y,u,s) := analyticAt_fst.comp hpair
    have hb : AnalyticAt ℝ (fun x : Triple => x.2.2) (y,u,s) := analyticAt_snd.comp hpair
    exact (h.analytic _ hs (y+c*s) _ (hu' u hu)).comp_of_eq
      (f := fun x : Triple => (x.1 + c*x.2.2,z+x.2.1,t+x.2.2))
      ((analyticAt_fst.add (analyticAt_const.mul hb)).prod
        ((analyticAt_const.add ha).prod (analyticAt_const.add hb))) rfl

lemma shifted_expansion (ho : IsOpen U) (h : Regular U r F)
    (hz : |z| < r) (ht : t ∈ U) (c : ℝ) :
    Expansion (fun n u s => wave n (↑(c*s : ℝ)) * raw F z t n u s) := by
  let V := {s : ℝ | t+s ∈ U}
  have hv : IsOpen V := ho.preimage (show Continuous (fun s => t+s) by fun_prop)
  have h0 : (0:ℝ) ∈ V := by simpa [V] using ht
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hv 0 h0
  obtain ⟨R,M,hR,hM,G,hG,hGr⟩ := segment_global hv (shifted_regular h hz t c) h0
    (sub_pos.mpr hz) 0 τ
  let D := min R (min d (r-|z|))
  have hD : 0 < D := lt_min hR (lt_min hd (sub_pos.mpr hz))
  have hDR : D ≤ R := min_le_left _ _
  have htau : 0 < τ := by unfold τ; positivity
  refine ⟨D, (1/τ)*M, hD, by positivity, fun n k w => (1/τ) • G n k w, ?_, ?_⟩
  · intro n k w hw
    have hb := hG n k w (ball_subset_ball hDR hw)
    constructor
    · simp only [Complex.real_smul]
      exact analyticAt_const.mul hb.1
    · dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/τ), mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (hb.2.trans ?_) (by positivity)
      gcongr
  · intro n u s hu hs
    have hs' : s ∈ V := hsub (by
      have hx := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _) : D ≤ d)
      simpa [mem_ball] using hx)
    have hu' : |z+u| < r := by
      have hx := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _) : D ≤ r-|z|)
      linarith [abs_add_le z u]
    have he : (1/τ) • seg (shifted F z t c) 0 τ n u s =
        wave n (↑(c*s : ℝ)) * raw F z t n u s :=
      shear_coeff (h.slice hu') hs' n (c*s)
    have hh := (hGr n u s (hu.trans_le hDR) (hs.trans_le hDR)).const_smul (1/τ)
    rw [he] at hh
    simpa only [smul_mul_assoc] using hh

lemma series_unique {D M N : ℝ} (hD : 0 < D) {P Q : ℕ → ℂ}
    (hP : ∀ k, ‖P k‖ ≤ M / D^k) (hQ : ∀ k, ‖Q k‖ ≤ N / D^k)
    {f : ℝ → ℂ}
    (he : ∀ u : ℝ, |u| < D →
      HasSum (fun k => P k * (u:ℂ)^k) (f u) ∧ HasSum (fun k => Q k * (u:ℂ)^k) (f u)) :
    ∀ k, P k = Q k := by
  have hb (k : ℕ) : ‖P k - Q k‖ ≤ (M+N) / D^k := by
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hP k) (hQ k))
  suffices hz : ∀ k, P k - Q k = 0 from fun k => sub_eq_zero.mp (hz k)
  apply power_unique hD (C := fun k => P k - Q k) hb
  intro u hu
  obtain ⟨h1,h2⟩ := he u hu
  simpa only [sub_mul, sub_self] using (h1.sub h2).tsum_eq

theorem vertical (ho : IsOpen U) (h : Regular U r F) (hz : |z| < r) (ht : t ∈ U) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∃ G : ℤ → ℕ → ℂ → ℂ,
      (∀ n k, ∀ w ∈ ball (0:ℂ) R, AnalyticAt ℂ (G n k) w ∧
        ‖G n k w‖ ≤ (M / R^k) * Real.exp (-|(n:ℝ)| * |w.im|)) ∧
      (∀ n, ∀ u s : ℝ, |u| < R → |s| < R →
        HasSum (fun k => G n k s * (u:ℂ)^k) (raw F z t n u s)) := by
  obtain ⟨R,M,hR,hM,P,hP,hPr⟩ := shifted_expansion ho h hz ht 1
  obtain ⟨D,N,hD,hN,Q,hQ,hQr⟩ := shifted_expansion ho h hz ht (-1)
  simp only [one_mul] at hPr
  simp only [neg_one_mul, Complex.ofReal_neg] at hQr
  let L := min R D
  have hL : 0 < L := lt_min hR hD
  have hLR : L ≤ R := min_le_left _ _
  have hLD : L ≤ D := min_le_right _ _
  let A := fun n k w => wave n (-w) * P n k w
  let B := fun n k w => wave n w * Q n k w
  have hA (n : ℤ) (k : ℕ) : AnalyticOnNhd ℂ (A n k) (ball 0 L) :=
    fun w hw => (show AnalyticAt ℂ (fun w => wave n (-w)) w by unfold wave; fun_prop).mul
      (hP n k w (ball_subset_ball hLR hw)).1
  have hB (n : ℤ) (k : ℕ) : AnalyticOnNhd ℂ (B n k) (ball 0 L) :=
    fun w hw => (wave_analytic n w).mul (hQ n k w (ball_subset_ball hLD hw)).1
  have hAr (n : ℤ) (u s : ℝ) (hu : |u| < L) (hs : |s| < L) :
      HasSum (fun k => A n k s * (u:ℂ)^k) (raw F z t n u s) := by
    have hh := (hPr n u s (hu.trans_le hLR) (hs.trans_le hLR)).mul_left (wave n (-s))
    rw [← mul_assoc, mul_comm (wave n _), wave_inv, one_mul] at hh
    simpa only [A, mul_assoc] using hh
  have hBr (n : ℤ) (u s : ℝ) (hu : |u| < L) (hs : |s| < L) :
      HasSum (fun k => B n k s * (u:ℂ)^k) (raw F z t n u s) := by
    have hh := (hQr n u s (hu.trans_le hLD) (hs.trans_le hLD)).mul_left (wave n s)
    rw [← mul_assoc, wave_inv, one_mul] at hh
    simpa only [B, mul_assoc] using hh
  have he (n : ℤ) (k : ℕ) : EqOn (A n k) (B n k) (ball 0 L) := by
    apply diameter_unique hL (hA n k) (hB n k)
    intro s hs
    have hw : (s:ℂ) ∈ ball 0 L := by simpa [mem_ball] using hs
    refine series_unique hL (P := fun k => A n k s) (Q := fun k => B n k s) (M := M) (N := N)
      (f := fun u => raw F z t n u s) ?_ ?_
      (fun u hu => ⟨hAr n u s hu hs, hBr n u s hu hs⟩) k
    · intro j
      dsimp only [A]
      rw [norm_mul, ← Complex.ofReal_neg, wave_real_norm, one_mul]
      exact (hP n j s (ball_subset_ball hLR hw)).2.trans (by gcongr)
    · intro j
      dsimp only [B]
      rw [norm_mul, wave_real_norm, one_mul]
      exact (hQ n j s (ball_subset_ball hLD hw)).2.trans (by gcongr)
  refine ⟨L,max M N,hL,lt_max_of_lt_left hM,A,?_,hAr⟩
  intro n k w hw
  refine ⟨hA n k w hw,?_⟩
  rw [neg_mul, ← abs_mul]
  rcases le_total 0 ((n:ℝ) * w.im) with hpos|hneg
  · rw [he n k hw]
    unfold B
    rw [norm_mul, wave_norm, neg_mul, abs_of_nonneg hpos,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (hQ n k w (ball_subset_ball hLD hw)).2.trans (by gcongr; exact le_max_right _ _)
  · unfold A
    rw [norm_mul, wave_norm, Complex.neg_im, neg_mul_neg, abs_of_nonpos hneg,neg_neg,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (hP n k w (ball_subset_ball hLR hw)).2.trans (by gcongr; exact le_max_left _ _)

/-- Exponential decay in the Fourier mode and a geometric bound in the
amplitude degree, both valid throughout a fixed complex step disk. -/
def Disc (g : ℤ → ℝ → ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ R δ M : ℝ, 0 < R ∧ 0 < δ ∧ 0 < M ∧ ∃ G : ℤ → ℕ → ℂ → ℂ,
    (∀ n k, ∀ w ∈ ball (t:ℂ) R, AnalyticAt ℂ (G n k) w ∧
      ‖G n k w‖ ≤ (M * decay δ n) / R^k) ∧
    (∀ n, ∀ u s : ℝ, |u| < R → (s:ℂ) ∈ ball (t:ℂ) R →
      HasSum (fun k => G n k s * (u:ℂ)^k) (g n u s))

lemma input_disc (ho : IsOpen U) (h : Regular U r F) (hz : |z| < r) (ht : t ∈ U) :
    Disc (fun n u => coeff (atAmp F (z+u)) n) t := by
  obtain ⟨R,M,hR,hM,G,hG,hGr⟩ := vertical ho h hz ht
  let D := R/2
  have hD : 0 < D := half_pos hR
  have hsmall : closedBall (0:ℂ) D ⊆ ball (0:ℂ) R := closedBall_subset_ball (half_lt_self hR)
  have hle : D/2 < R := (half_lt_self hD).trans (half_lt_self hR)
  refine ⟨D/2,D/4,M,half_pos hD,by positivity,hM,fun n k w => G n k (w-t),?_,?_⟩
  · intro n k w hw
    rw [mem_ball,dist_eq_norm] at hw
    have hmem : w - (t:ℂ) ∈ ball (0:ℂ) R := by
      rw [mem_ball,dist_zero_right]
      exact hw.trans hle
    refine ⟨(hG n k _ hmem).1.comp (f := fun x => x-(t:ℂ)) (by fun_prop), ?_⟩
    have hb : ‖G n k (w-t)‖ ≤ (M / R^k) * decay (D/4) n :=
      interior_decay (abs_nonneg _) (by positivity) hD (fun x hx => hG n k x (hsmall hx)) hw
    apply hb.trans
    rw [← mul_div_right_comm]
    unfold decay
    gcongr
  · intro n u s hu hs
    have hs' : |s-t| < D/2 := by
      rwa [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq] at hs
    have he := hGr n u (s-t) (hu.trans hle) (hs'.trans hle)
    simpa only [raw,Complex.ofReal_sub,add_sub_cancel] using he

/-! ### Division of the amplitude coefficients

At a resonance, uniqueness of the amplitude series kills *each* numerator.
After division and summation, differentiate the multiplier identity at a
simple zero to identify the removable value with the original slice mode. -/

lemma identify_mode {f : ℝ → ℝ → ℝ} {n : ℤ} (hn : n ≠ 0)
    {V : ℂ → ℂ} (hv : AnalyticAt ℂ V t)
    (he : (fun s : ℝ => divisor n s * V s) =ᶠ[𝓝 t] coeff f n) :
    V t = mode f n t := by
  rw [mode, ite_eq_right hn]
  by_cases hd : divisor n t = 0
  · rw [ite_eq_left hd]
    have hder := (((divisor_simple hd).comp_ofReal.mul
      hv.differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq he.symm).deriv
    have hi : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    rw [hder, hd, zero_mul, add_zero, mul_comm, mul_div_cancel_right₀ _ hi]
  · rw [ite_eq_right hd, ← he.eq_of_nhds]
    exact (mul_div_cancel_left₀ _ hd).symm

lemma sum_analytic {a : ℂ} {R M : ℝ} (hR : 0 < R) {V : ℕ → ℂ → ℂ}
    (hv : ∀ k, ∀ w ∈ ball a R, AnalyticAt ℂ (V k) w ∧ ‖V k w‖ ≤ M / R^k)
    {u : ℂ} (hu : ‖u‖ < R) {w : ℂ} (hw : w ∈ ball a R) :
    AnalyticAt ℂ (fun w => ∑' k, V k w * u^k) w := by
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖u‖ / R)
    ((div_lt_one hR).mpr hu)
  apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds hw)
  exact Complex.differentiableOn_tsum_of_summable_norm (hs.mul_left M)
    (F := fun k v => V k v * u^k)
    (fun k v hh => ((hv k v hh).1.differentiableAt.mul_const _).differentiableWithinAt)
    isOpen_ball (fun k v hh => power_bound hR (C := fun j => V j v)
      (fun j => (hv j v hh).2) u k)

theorem mode_disc (ho : IsOpen U) (h : Regular U r F) (hc : CyclicZero U r F)
    (hz : |z| < r) (ht : t ∈ U) :
    Disc (fun n u => mode (atAmp F (z+u)) n) t := by
  obtain ⟨R,δ,M,hR,hδ,hM,G,hG,hGr⟩ := input_disc ho h hz ht
  obtain ⟨d,hd,hdU⟩ := Metric.isOpen_iff.mp ho t ht
  let L := min R (min d (r-|z|))
  have hL : 0 < L := lt_min hR (lt_min hd (sub_pos.mpr hz))
  have hLR : L ≤ R := min_le_left _ _
  have hLD : L ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : ball (t:ℂ) (L/2) ⊆ ball (t:ℂ) L := ball_subset_ball (half_lt_self hL).le
  have hsub : ball (t:ℂ) L ⊆ ball (t:ℂ) R := ball_subset_ball hLR
  have hv (n : ℤ) (hn : n ≠ 0) (k : ℕ) (w : ℂ) (hw : w ∈ ball (t:ℂ) L)
      (hdv : divisor n w = 0) : G n k w = 0 := by
    obtain ⟨p,rfl⟩ := divisor_zero hn hdv
    have hs' : τ * (p:ℝ) ∈ U := by
      apply hdU
      simpa only [mem_ball, Complex.isometry_ofReal.dist_eq] using ball_subset_ball hLD hw
    refine power_unique hL (C := fun j => G n j (↑(τ * (p:ℝ)) : ℂ)) (M := M * decay δ n) ?_ ?_ k
    · intro j
      exact (hG n j _ (hsub hw)).2.trans (by unfold decay; gcongr)
    · intro u hu
      have hu' : |z+u| < r := by
        have hx := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _) : L ≤ r-|z|)
        linarith [abs_add_le z u]
      exact (hGr n u _ (hu.trans_le hLR) (hsub hw)).tsum_eq.trans
        (resonant_vanishing (h.slice hu') (hc _ hu') hs' hn hdv)
  obtain ⟨ε,hε,hdiv⟩ := uniform_division (t:ℂ) hL
  let V : ℤ → ℕ → ℂ → ℂ := fun n k =>
    if n = 0 then fun _ => 0 else quotient n (G n k)
  have hV (n : ℤ) (k : ℕ) (w : ℂ) (hw : w ∈ ball (t:ℂ) (L/2)) :
      AnalyticAt ℂ (V n k) w ∧ ‖V n k w‖ ≤ (M/ε * decay δ n) / (L/2)^k := by
    unfold V
    split
    · exact ⟨analyticAt_const, by rw [norm_zero]; unfold decay; positivity⟩
    · rename_i hn
      refine ⟨quotient_analytic hn (hG n k w (hsub (hsmall hw))).1
        (hv n hn k w (hsmall hw)), ?_⟩
      have hb := hdiv n hn (G n k) (M * decay δ n / R^k)
        (fun x hx => ⟨(hG n k x (hsub hx)).1,hv n hn k x hx,(hG n k x (hsub hx)).2⟩) w hw
      refine hb.trans ?_
      rw [div_right_comm, mul_div_right_comm]
      have hhalf := (half_lt_self hL).le.trans hLR
      unfold decay
      gcongr
  refine ⟨L/2,δ,M/ε,half_pos hL,hδ,by positivity,V,hV,?_⟩
  intro n u s hu hs
  by_cases hn : n = 0
  · subst n; simp [V,mode]
  have hu' : ‖(u:ℂ)‖ < L/2 := by simpa using hu
  have hsum := power_summable (half_pos hL) (C := fun k => V n k s)
    (fun k => (hV n k s hs).2) hu'
  apply hsum.hasSum_iff.mpr
  refine identify_mode (V := fun w => ∑' k, V n k w * (u:ℂ)^k) hn
    (sum_analytic (half_pos hL) (hV n) hu' hs) ?_
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hs)]
    with a ha
  dsimp only at hGr
  rw [← tsum_mul_left, ← (hGr n u a (hu.trans_le ((half_lt_self hL).le.trans hLR))
    (hsub (hsmall ha))).tsum_eq]
  apply tsum_congr
  intro k
  rw [← mul_assoc, show V n k = quotient n (G n k) from ite_eq_right hn,
    quotient_mul (hv n hn k a (hsmall ha))]

/-! ### Summation of the two series

Store the weighted Fourier coefficients of each amplitude degree in
`SeqSpace`. The step-dependent operator below takes the sequence of
normalized amplitude powers to the sum of these vectors. Analyticity of
evaluation of a bounded linear map then supplies joint analyticity. -/

def powersTerm (D : ℝ) (k : ℕ) (u : ℂ) : SeqSpace :=
  (u/(D:ℂ))^k • unitVec k

def powers (D : ℝ) (u : ℂ) : SeqSpace := ∑' k, powersTerm D k u

lemma powers_bound {D : ℝ} (hD : 0 < D) (k : ℕ) {u : ℂ} (hu : ‖u‖ < D/2) :
    ‖powersTerm D k u‖ ≤ (1/2:ℝ)^k := by
  rw [powersTerm, norm_smul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  refine (mul_le_of_le_one_right (by positivity) (unitVec_le k)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hD]
  linarith

lemma geometric : Summable (fun k : ℕ => (1/2:ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma powers_analytic {D : ℝ} (hD : 0 < D) : AnalyticAt ℂ (powers D) 0 := by
  apply DifferentiableOn.analyticAt _ (ball_mem_nhds _ (half_pos hD))
  exact Complex.differentiableOn_tsum_of_summable_norm geometric
    (F := powersTerm D) (fun k => by unfold powersTerm; fun_prop)
    isOpen_ball (fun k u hu => powers_bound hD k (by simpa [mem_ball] using hu))

lemma powers_apply {D : ℝ} (hD : 0 < D) {u : ℂ} (hu : ‖u‖ < D/2) (k : ℕ) :
    ev k (powers D u) = (u/(D:ℂ))^k := by
  have hs : Summable (fun j => powersTerm D j u) :=
    Summable.of_norm_bounded geometric (fun j => powers_bound hD j hu)
  rw [powers, ContinuousLinearMap.map_tsum _ hs, tsum_eq_single k]
  · rw [powersTerm,map_smul]
    have he : ev k (unitVec k) = 1 := by
      change (if (k:ℤ) = k then 1 else 0 : ℂ) = 1
      simp
    rw [he,smul_eq_mul,mul_one]
  · intro j hj
    rw [powersTerm,map_smul]
    have he : ev k (unitVec j) = 0 := by
      change (if (k:ℤ) = j then 1 else 0 : ℂ) = 0
      simp [Ne.symm hj]
    rw [he,smul_zero]

abbrev SeqOp := SeqSpace →L[ℂ] SeqSpace

def operatorTerm (D : ℝ) (X : ℕ → ℂ → SeqSpace) (k : ℕ) (w : ℂ) : SeqOp :=
  (ev k).smulRight ((D:ℂ)^k • X k w)

def opSeries (D : ℝ) (X : ℕ → ℂ → SeqSpace) (w : ℂ) : SeqOp :=
  ∑' k, operatorTerm D X k w

lemma op_bound {R M : ℝ} (hR : 0 < R) {X : ℕ → ℂ → SeqSpace} (k : ℕ)
    {w : ℂ} (hx : ‖X k w‖ ≤ M / R^k) :
    ‖operatorTerm (R/2) X k w‖ ≤ M * (1/2:ℝ)^k := by
  rw [operatorTerm, ContinuousLinearMap.norm_smulRight_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ev_le k)).trans ?_
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [div_pow, div_pow, one_pow]
  have hr : R^k ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

lemma op_analytic {R M : ℝ} (hR : 0 < R) {X : ℕ → ℂ → SeqSpace}
    (hx : ∀ k, ∀ w ∈ ball (t:ℂ) R, AnalyticAt ℂ (X k) w ∧ ‖X k w‖ ≤ M / R^k) :
    AnalyticAt ℂ (opSeries (R/2) X) t := by
  apply DifferentiableOn.analyticAt _ (ball_mem_nhds _ hR)
  refine Complex.differentiableOn_tsum_of_summable_norm (geometric.mul_left M)
    (F := operatorTerm (R/2) X) ?_ isOpen_ball
    (fun k w hw => op_bound hR k (hx k w hw).2)
  intro k w hw
  have hf := (hx k w hw).1.differentiableAt
  let T := StrongDual.smulRightL ℂ SeqSpace SeqSpace (ev k)
  exact (T.differentiableAt.comp w (hf.const_smul ((↑(R/2:ℝ):ℂ)^k))).differentiableWithinAt

lemma op_apply {R M : ℝ} (hR : 0 < R) {X : ℕ → ℂ → SeqSpace} {w u : ℂ}
    (hx : ∀ k, ‖X k w‖ ≤ M / R^k) (hu : ‖u‖ < R/2/2) :
    opSeries (R/2) X w (powers (R/2) u) = ∑' k, u^k • X k w := by
  let D := R/2
  have hD : 0 < D := half_pos hR
  have hs : Summable (fun k => operatorTerm D X k w) :=
    Summable.of_norm_bounded (geometric.mul_left M) (fun k => op_bound hR k (hx k))
  unfold opSeries
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℂ) (Fₗ' := SeqSpace),
    ContinuousLinearMap.map_tsum _ hs]
  apply tsum_congr
  intro k
  rw [ContinuousLinearMap.apply_apply,operatorTerm,ContinuousLinearMap.smulRight_apply,
    powers_apply hD hu,smul_smul,← mul_pow, div_mul_cancel₀ _ (by exact_mod_cast hD.ne' : (D:ℂ) ≠ 0)]

abbrev MatrixFamily := ℤ → ℕ → ℂ → ℂ

def column (δ : ℝ) (G : MatrixFamily) (k : ℕ) (w : ℂ) : SeqSpace :=
  ∑' n, stepTerm δ (fun j => G j k) n w

def phases (δ : ℝ) (v : ℂ) := ∑' n, phaseTerm δ n v

lemma phases_analytic {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : AnalyticAt ℂ (phases δ) y := by
  have h4 : 0 < δ/4 := by positivity
  have hopen : IsOpen {z : ℂ | |z.im| < δ/4} := isOpen_lt (by fun_prop) continuous_const
  apply DifferentiableOn.analyticAt _ (hopen.mem_nhds (x := (y:ℂ)) (by simpa using h4))
  exact Complex.differentiableOn_tsum_of_summable_norm (summable_decay h4)
    (F := phaseTerm δ) (fun i => by unfold phaseTerm wave; fun_prop) hopen
    (fun i _ hw => phase_bound i hw)

lemma step_le {R δ M : ℝ} {G : MatrixFamily} (n : ℤ) (k : ℕ) {w : ℂ}
    (hg : ‖G n k w‖ ≤ M * decay δ n / R^k) :
    ‖stepTerm δ (fun j => G j k) n w‖ ≤ M / R^k * decay (δ/2) n :=
  step_bound n (by rw [← mul_div_right_comm]; exact hg)

lemma column_control {R δ M : ℝ} (hδ : 0 < δ) {G : MatrixFamily}
    (hg : ∀ n k, ∀ w ∈ ball (t:ℂ) R, AnalyticAt ℂ (G n k) w ∧
      ‖G n k w‖ ≤ M * decay δ n / R^k) (k : ℕ) (w : ℂ) (hw : w ∈ ball (t:ℂ) R) :
    AnalyticAt ℂ (column δ G k) w ∧
      ‖column δ G k w‖ ≤ (M * ∑' n, decay (δ/2) n) / R^k := by
  have hs := (summable_decay (half_pos hδ)).mul_left (M/R^k)
  constructor
  · apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds hw)
    refine Complex.differentiableOn_tsum_of_summable_norm hs
      (F := stepTerm δ (fun j => G j k)) ?_ isOpen_ball
      (fun n v hv => step_le n k (hg n k v hv).2)
    intro n v hv
    exact (((hg n k v hv).1.differentiableAt.div_const _).smul
      (differentiableAt_const (unitVec n))).differentiableWithinAt
  · have hb (n : ℤ) := step_le (G := G) n k (hg n k w hw).2
    have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hb hs).trans ?_)
    rw [tsum_mul_left,mul_div_right_comm]

lemma vec_summable {R M : ℝ} (hR : 0 < R) {X : ℕ → SeqSpace} (hx : ∀ k, ‖X k‖ ≤ M / R^k)
    {u : ℂ} (hu : ‖u‖ < R) : Summable (fun k => u^k • X k) := by
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖u‖ / R)
    ((div_lt_one hR).mpr hu)
  refine Summable.of_norm_bounded (hs.mul_left M) ?_
  intro k
  rw [norm_smul,norm_pow,mul_comm,div_pow,← mul_div_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hx k) (by positivity)

lemma pair_series {R δ M : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {G : MatrixFamily} {u w : ℂ} (hu : ‖u‖ < R)
    (hb : ∀ n k, ‖G n k w‖ ≤ M * decay δ n / R^k)
    (hs : Summable (fun k => u^k • column δ G k w)) (y : ℝ) :
    phases δ y (∑' k, u^k • column δ G k w) =
      ∑' n, wave n y * (∑' k, G n k w * u^k) := by
  have hp : Summable (fun n => phaseTerm δ n y) :=
    Summable.of_norm_bounded (summable_decay (by positivity : 0 < δ/4))
      (fun n => phase_bound n (by simpa using hδ))
  have hq (k : ℕ) : Summable (fun n => stepTerm δ (fun j => G j k) n w) :=
    Summable.of_norm_bounded ((summable_decay (half_pos hδ)).mul_left (M/R^k))
      (fun n => step_le n k (hb n k))
  let A (n : ℤ) (k : ℕ) := wave n y * (G n k w * u^k)
  have hA : Summable (Function.uncurry A) := by
    have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖u‖ / R)
      ((div_lt_one hR).mpr hu)
    refine Summable.of_norm_bounded
      (summable_mul_of_summable_norm ((summable_decay hδ).mul_left M).norm hgeom.norm) ?_
    rintro ⟨n,k⟩
    dsimp only [Function.uncurry,A]
    rw [norm_mul, wave_real_norm, one_mul]
    exact power_bound hR (C := fun j => G n j w) (hb n) u k
  simp_rw [← tsum_mul_left]
  rw [ContinuousLinearMap.map_tsum _ hs, ← hA.tsum_comm]
  apply tsum_congr
  intro k
  rw [map_smul, show phases δ y (column δ G k w) = _ from eval_series hp (hq k),
    smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold A
  ring

theorem joint (ho : IsOpen U) (h : Regular U r F) (hc : CyclicZero U r F)
    (ht : t ∈ U) (y : ℝ) (hz : |z| < r) :
    AnalyticAt ℝ (asMap (primitive F)) (y,z,t) := by
  obtain ⟨R,δ,M,hR,hδ,_,G,hG,hGr⟩ := mode_disc ho h hc hz ht
  let X := column δ G
  let P := phases δ
  let A := powers (R/2)
  let T := opSeries (R/2) X
  let x₀ : Triple := (y,z,t)
  have hX := column_control hδ hG
  have hT : AnalyticAt ℂ T t := op_analytic hR hX
  have hA : AnalyticAt ℂ A 0 := powers_analytic (half_pos hR)
  have hP : AnalyticAt ℂ P y := phases_analytic hδ y
  have hproj : AnalyticAt ℝ (fun x : Triple => x.2) x₀ := analyticAt_snd
  have hz' : AnalyticAt ℝ (fun x : Triple => x.2.1 - z) x₀ :=
    (analyticAt_fst.comp hproj).sub analyticAt_const
  have ht' : AnalyticAt ℝ (fun x : Triple => x.2.2) x₀ := analyticAt_snd.comp hproj
  have hTA : AnalyticAt ℝ (fun x : Triple => T x.2.2) x₀ :=
    (hT.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((Complex.ofRealCLM.analyticAt t).comp_of_eq ht' rfl) rfl
  have hAA : AnalyticAt ℝ (fun x : Triple => A (↑(x.2.1-z))) x₀ :=
    (hA.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((Complex.ofRealCLM.analyticAt (x₀.2.1-z)).comp_of_eq hz' rfl)
      (by simp [x₀])
  have hPA : AnalyticAt ℝ (fun x : Triple => P x.1) x₀ :=
    (hP.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((Complex.ofRealCLM.analyticAt y).comp_of_eq (analyticAt_fst (p := x₀)) rfl) rfl
  have heval : AnalyticAt ℝ (fun x : Triple => T x.2.2 (A (↑(x.2.1-z)))) x₀ :=
    (((ContinuousLinearMap.id ℂ SeqOp).analyticAt_bilinear _).restrictScalars
      (𝕜 := ℝ)).comp₂ hTA hAA
  have hall : AnalyticAt ℝ (fun x : Triple => P x.1 (T x.2.2 (A (↑(x.2.1-z))))) x₀ :=
    (((ContinuousLinearMap.id ℂ (SeqSpace →L[ℂ] ℂ)).analyticAt_bilinear _).restrictScalars
      (𝕜 := ℝ)).comp₂ hPA heval
  apply ((Complex.reCLM.analyticAt _).comp hall).congr
  have hnear : ∀ᶠ x : Triple in 𝓝 x₀, (x.2.2:ℂ) ∈ ball (t:ℂ) R :=
    (Complex.continuous_ofReal.continuousAt.comp ht'.continuousAt).eventually
      (ball_mem_nhds _ hR)
  have hamp : ∀ᶠ x : Triple in 𝓝 x₀, ‖(↑(x.2.1-z):ℂ)‖ < R/2/2 := by
    have hh : ContinuousAt (fun x : Triple => ‖(↑(x.2.1-z):ℂ)‖) x₀ :=
      (Complex.continuous_ofReal.continuousAt.comp hz'.continuousAt).norm
    exact hh.eventually (gt_mem_nhds (by simpa [x₀] using hR))
  filter_upwards [hnear,hamp] with x hw hu
  let u := (↑(x.2.1-z):ℂ)
  have hu' : ‖u‖ < R := hu.trans (by linarith)
  have hcol (k : ℕ) := (hX k _ hw).2
  have hs := vec_summable hR (X := fun k => X k x.2.2) hcol hu'
  change (phases δ x.1 (opSeries (R/2) X x.2.2 (powers (R/2) u))).re =
    (series (mode (atAmp F x.2.1)) x.1 x.2.2).re
  rw [op_apply hR (X := X) hcol hu,
    pair_series hR hδ hu' (fun n k => (hG n k _ hw).2) hs]
  apply congrArg Complex.re
  apply tsum_congr
  intro n
  have he := hGr n (x.2.1-z) _ (by simpa only [u,Complex.norm_real,Real.norm_eq_abs] using hu') hw
  dsimp only at he
  rw [add_sub_cancel] at he
  exact congrArg (wave n x.1 * ·) he.tsum_eq

/-- The analytic consecutive difference in lines 1265–1278.
The chosen primitive also has phase mean zero for every amplitude. -/
theorem paramDivision (ho : IsOpen U) (hi : U ⊆ Ioo 0 π) (_hr : 0 < r)
    (hp : ∀ t ∈ U, ∀ z : ℝ, |z| < r → Function.Periodic (fun y => F y z t) (2*π))
    (ha : ∀ t ∈ U, ∀ y z : ℝ, |z| < r →
      AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2) (y,z,t))
    (h0 : ∀ t ∈ U, ∀ y, F y 0 t = 0)
    (hz : ∀ p q : ℕ, 0 < q → Nat.Coprime p q → 2*π*p/q ∈ U →
      ∀ y z : ℝ, |z| < r →
        (1 / (q:ℝ)) * ∑ j ∈ Finset.range q, F (y + j * (2*π*p/q)) z (2*π*p/q) = 0) :
    ∃ W : ℝ → ℝ → ℝ → ℝ,
      (∀ t ∈ U, ∀ z : ℝ, |z| < r → Function.Periodic (fun y => W y z t) (2*π)) ∧
      (∀ t ∈ U, ∀ y z : ℝ, |z| < r →
        AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ => W x.1 x.2.1 x.2.2) (y,z,t)) ∧
      (∀ t ∈ U, ∀ y, W y 0 t = 0) ∧
      (∀ t ∈ U, ∀ z : ℝ, |z| < r → (1 / (2*π)) * (∫ y in (0:ℝ)..2*π, W y z t) = 0) ∧
      ∀ t ∈ U, ∀ y z : ℝ, |z| < r → W (y+t) z t - W y z t = F y z t := by
  have h : Regular U r F := ⟨hp,ha⟩
  have hc : CyclicZero U r F := fun z hu => cyclicZero_of_mean hi
    (fun p q hq hcop hstep y => hz p q hq hcop hstep y z hu)
  have hfix := fun z (hu : |z| < r) => fixed_amplitude ho h hc hu
  refine ⟨primitive F, fun t ht z hu => (hfix z hu).1.periodic t ht,
    fun t ht y _ hu => joint ho h hc ht y hu,
    fun t ht y => anchored ho h0 ht y, ?_, ?_⟩
  · intro t ht z hu
    rw [(hfix z hu).2.1 t ht, mul_zero]
  · intro t ht y z hu
    exact (hfix z hu).2.2 t ht y

end PrimePeriod.ParamDivision

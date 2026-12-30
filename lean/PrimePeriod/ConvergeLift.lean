-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeSubstitute
public import PrimePeriod.ConvergeCauchy
public import PrimePeriod.ConvergeFourier

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Lift a periodic scalar real analytic germ on the circle times four
real parameters to a jointly analytic map on the complex Wiener space. -/

abbrev Point := ℝ × Vars
abbrev Scalar := Point → ℝ

structure PeriodicGerm (f : Scalar) : Prop where
  analytic : ∀ y, AnalyticAt ℝ f (y,0)
  per : ∀ q, Function.Periodic (fun y => f (y,q)) period

def basisDir (i : Fin 4) : Point := (0, Pi.single i 1)

def directional (f : Scalar) {n : ℕ} (v : Fin n → Point) (y : ℝ) :=
  iteratedFDeriv ℝ n f (y,0) v

def scalarCoeff (f : Scalar) {n : ℕ} (σ : Word n) (y : ℝ) :=
  (n.factorial : ℝ)⁻¹ * directional f (fun i => basisDir (σ i)) y

variable {n : ℕ} {f : Scalar} {C L R ρ : ℝ}

lemma dir_analytic (h : PeriodicGerm f) (v : Fin n → Point) (y : ℝ) :
    AnalyticAt ℝ (directional f v) y := by
  have ha : AnalyticOnNhd ℝ f {q | AnalyticAt ℝ f q} := fun _ hq => hq
  have hd : AnalyticAt ℝ (iteratedFDeriv ℝ n f) (y,0) :=
    ha.iteratedFDeriv n _ (h.analytic y)
  exact ContinuousMultilinearMap.analyticAt_apply.comp₂
    (hd.comp (f := fun z => (z,0)) (analyticAt_id.prod analyticAt_const)) analyticAt_const

lemma dir_deriv (h : PeriodicGerm f) (v : Fin n → Point) :
    deriv (directional f v) = directional f (Fin.cons (1,0) v) := by
  funext y
  have ha : AnalyticOnNhd ℝ f {q | AnalyticAt ℝ f q} := fun _ hq => hq
  have hd : AnalyticAt ℝ (iteratedFDeriv ℝ n f) (y,0) :=
    ha.iteratedFDeriv n _ (h.analytic y)
  have hm : AnalyticAt ℝ (fun q => iteratedFDeriv ℝ n f q v) (y,0) :=
    ContinuousMultilinearMap.analyticAt_apply.comp₂ hd analyticAt_const
  have hi : HasDerivAt (fun z => (z, (0:Vars))) (1,0) y :=
    (hasDerivAt_id' y).prodMk (hasDerivAt_const y _)
  rw [show deriv (directional f v) y = _ from
    (hm.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,(0:Vars))) y hi).deriv]
  rw [directional, hd.differentiableAt.iteratedFDeriv_succ_apply_left']
  simp

lemma dir_bound (h : PeriodicGerm f) (v : Fin n → Point) (hv : ∀ i, ‖v i‖ ≤ 1)
    (k : ℕ) (y : ℝ) :
    ‖iteratedDeriv k (directional f v) y‖ ≤ ‖iteratedFDeriv ℝ (n+k) f (y,0)‖ := by
  induction k generalizing n with
  | zero =>
    rw [iteratedDeriv_zero, directional]
    exact (iteratedFDeriv ℝ n f (y,0)).unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hv)
  | succ k ih =>
    rw [iteratedDeriv_succ', dir_deriv h, show n + k.succ = n+1+k by omega]
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => simp [Prod.norm_def]
    | succ i => simpa using hv i

lemma scalarCoeff_periodic (h : PeriodicGerm f) (σ : Word n) :
    Function.Periodic (scalarCoeff f σ) period := by
  have hp : (fun z : Point => f (z + (period,0))) = f := by
    funext z
    change f (z.1 + period, z.2 + 0) = f z
    simpa using h.per z.2 z.1
  intro y
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) n (period,0) (y,0)
  rw [hp, show ((y,0) : Point) + (period,0) = (y+period,0) by simp] at he
  simp only [scalarCoeff, directional, ← he]

lemma scalarCoeff_bound (h : PeriodicGerm f) (hC : 0 < C) (hL : 0 < L)
    (hc : ∀ y ∈ Icc 0 period, Caps f (y,0) C L R) (σ : Word n) :
    GevreyOne (scalarCoeff f σ) (C * (2*L)^n) (2*L) := by
  have ha (y : ℝ) : AnalyticAt ℝ (scalarCoeff f σ) y :=
    analyticAt_const.fun_mul (dir_analytic h _ _)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => (ha y).contDiffAt), scalarCoeff_periodic h σ, ?_⟩
  intro k y hy
  have hv (i : Fin n) : ‖basisDir (σ i)‖ ≤ 1 := by
    simp [basisDir, Prod.norm_def]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simp [Pi.single_apply]; split <;> simp
  have hh := (dir_bound h _ hv k y).trans ((hc y hy).bound (n+k))
  unfold scalarCoeff
  rw [iteratedDeriv_const_mul _ (dir_analytic h _ y).contDiffAt,
    norm_mul, norm_inv, Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have hfac : ((n+k).factorial : ℝ) ≤ (2:ℝ)^(n+k) * n.factorial * k.factorial := by
    exact_mod_cast (show (n+k).factorial ≤ 2^(n+k) * n.factorial * k.factorial by
      rw [← Nat.add_choose_mul_factorial_mul_factorial n k]
      gcongr
      exact Nat.choose_le_two_pow _ _)
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (2^(n+k) * n.factorial * k.factorial * (C * L^(n+k))) := by
      gcongr
    _ = _ := by rw [pow_add, pow_add]; field_simp; ring

lemma scalarCoeff_sum {y : ℝ} (hc : Caps f (y,0) C L R) {x : Vars} (hx : ‖x‖ < R) :
    HasSum (fun n => ∑ σ : Word n, (∏ i, x (σ i)) * scalarCoeff f σ y) (f (y,x)) := by
  have he : ∑ i, x i • basisDir i = ((0,x) : Point) := by
    apply Prod.ext
    · simp [Prod.fst_sum, basisDir]
    funext i
    simp [Prod.snd_sum, basisDir, Finset.sum_apply, Pi.single_apply]
  have hs := hc.sum (0,x) (by simpa [Prod.norm_def] using hx)
  rw [show ((y,0) : Point) + (0,x) = (y,x) by simp] at hs
  refine hs.congr_fun ?_
  intro n
  let p := iteratedFDeriv ℝ n f (y,0)
  have hm := p.toMultilinearMap.map_sum (α := fun _ => Fin 4)
    (fun _ i => x i • basisDir i)
  simp only [he, ContinuousMultilinearMap.coe_coe] at hm
  change _ = (n.factorial:ℝ)⁻¹ * p (fun _ => (0,x))
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [p.map_smul_univ]
  dsimp [scalarCoeff, directional, p]
  ring

def table (ρ : ℝ) (f : Scalar) : Table := fun _ σ => encode ρ (scalarCoeff f σ)

def liftScalar (hρ : 0 < ρ) (f : Scalar) := substitute hρ (table ρ f)

/-- Exact relation between the four scalar inputs at a phase and the Banach
arguments of the lifted germ. -/
def AtPhase (ρ y : ℝ) (q : Arguments) (x : Vars) : Prop :=
  ∀ i, evaluator ρ y (slots i q) = (x i : ℂ)

lemma AtPhase.norm_le {y : ℝ} {q : Arguments} {x : Vars}
    (h : AtPhase ρ y q x) (hρ : 0 < ρ) : ‖x‖ ≤ ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  rw [← Complex.norm_real, ← h i]
  exact (eval_bound hρ y _).trans (slot_bound i q)

/-- A local Nemytskii operator. It is analytic on Banach inputs and
pointwise in phase, including for complex-valued arguments. -/
structure Lifted (ρ R : ℝ) (f : Scalar) (N : Arguments → B) : Prop where
  radius : 0 < R
  hol : AnalyticAt ℂ N 0
  real_eval : ∀ q, ‖q‖ < R → ∀ y : ℝ, ∀ x, AtPhase ρ y q x →
    evaluator ρ y (N q) = (f (y,x) : ℂ)
  locality : ∀ q z, ‖q‖ < R → ‖z‖ < R → ∀ y : ℝ,
    (∀ i, evaluator ρ y (slots i q) = evaluator ρ y (slots i z)) →
      evaluator ρ y (N q) = evaluator ρ y (N z)

/-- Every jointly real analytic periodic scalar germ acts analytically on B
for all sufficiently small fixed strip weights. -/
theorem lift_analytic (h : PeriodicGerm f) :
    ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ ≤ b →
      ∃ S, Lifted ρ S f (liftScalar hρ f) := by
  have hk : IsCompact ((fun y : ℝ => (y, (0:Vars))) '' Icc 0 period) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_const)
  obtain ⟨C,L,R,hC,hL,hR,hcaps⟩ := compact_caps (f := f) hk
    (by rintro _ ⟨y,_,rfl⟩; exact h.analytic y)
  have hc (y : ℝ) (hy : y ∈ Icc 0 period) := hcaps _ (mem_image_of_mem _ hy)
  refine ⟨1/(8*L), by positivity, ?_⟩
  intro ρ hρ hsmall
  have hs : 2*ρ*(2*L) ≤ 1/2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 8*L)).mp hsmall]
  have hspec (n : ℕ) (σ : Word n) :=
    (scalarCoeff_bound h hC hL hc σ).encode_control (by positivity) (by positivity) hρ hs
  have hb (n : ℕ) (σ : Word n) : ‖table ρ f n σ‖ ≤ (2*C * decaySum ρ) * (2*L)^n :=
    (hspec n σ).1.trans (le_of_eq (by ring))
  have hev (q : Arguments) (hq : ‖q‖ < min R (1/(4*(2*L)))) (y : ℝ) :=
    substitute_eval hρ (by positivity : 0 < 2*L) hb (lt_min_iff.mp hq).2 y
  refine ⟨min R (1/(4*(2*L))), by positivity,
    (substitute_series hρ (by positivity : 0 < 2*L) hb).analyticAt, ?_, ?_⟩
  · intro q hq y x hx
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico periodPositive.out y 0
    rw [zero_add] at hk
    have ht := scalarCoeff_sum (hc _ (Ico_subset_Icc_self hk))
      ((hx.norm_le hρ).trans_lt (lt_min_iff.mp hq).1)
    have ht' := Complex.ofRealCLM.hasSum ht
    have hper : f (y - k • period,x) = f (y,x) := (h.per x).sub_zsmul_eq k
    rw [hper] at ht'
    refine (hev q hq y).unique (ht'.congr_fun ?_)
    intro n
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : evaluator ρ y (table ρ f n σ) = (scalarCoeff f σ (y-k • period) : ℂ) := by
      rw [(scalarCoeff_periodic h σ).sub_zsmul_eq k]
      exact (hspec n σ).2 y
    simp_rw [show ∀ i, evaluator ρ y (slots i q) = (x i : ℂ) from hx, he]
  · intro q z hq hz y hy
    refine (hev q hq y).unique ((hev z hz y).congr_fun ?_)
    intro n
    simp_rw [hy]

end PrimePeriod.Converge

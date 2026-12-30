-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeUniform
public import PrimePeriod.ConvergeWiener

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Substitution of the four increments (step, amplitude, displacement,
momentum) into a scalar Taylor series with Wiener coefficients. -/

abbrev Vars := Fin 4 → ℝ
abbrev Word (n : ℕ) := Fin n → Fin 4
abbrev Table := (n : ℕ) → Word n → B

def slots : Fin 4 → Arguments →L[ℂ] B :=
  let z := ContinuousLinearMap.fst ℂ ℂ (ℂ × State)
  let q := ContinuousLinearMap.snd ℂ ℂ (ℂ × State)
  let w := (ContinuousLinearMap.snd ℂ ℂ State).comp q
  ![z.smulRight unitMode,
    ((ContinuousLinearMap.fst ℂ ℂ State).comp q).smulRight unitMode,
    (ContinuousLinearMap.fst ℂ B B).comp w, (ContinuousLinearMap.snd ℂ B B).comp w]

lemma slot_bound (i : Fin 4) (x : Arguments) : ‖slots i x‖ ≤ ‖x‖ := by
  fin_cases i
  · change ‖x.1 • unitMode‖ ≤ _
    rw [norm_smul, norm_unitMode, mul_one]
    exact norm_fst_le x
  · change ‖x.2.1 • unitMode‖ ≤ _
    rw [norm_smul, norm_unitMode, mul_one]
    exact (norm_fst_le _).trans (norm_snd_le x)
  · exact (norm_fst_le x.2.2).trans ((norm_snd_le _).trans (norm_snd_le x))
  · exact (norm_snd_le x.2.2).trans ((norm_snd_le _).trans (norm_snd_le x))

variable {ρ : ℝ} {n : ℕ}

def chain (hρ : 0 < ρ) (c : B) : (n : ℕ) → (Fin n → B) → B
  | 0, _ => c
  | n+1, f => product hρ (f 0) (chain hρ c n (fun i => f i.succ))

lemma chain_eval (hρ : 0 < ρ) (c : B) (v : Fin n → B) (y : ℝ) :
    evaluator ρ y (chain hρ c n v) =
      (∏ i, evaluator ρ y (v i)) * evaluator ρ y c := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, eval_product hρ, ih, Fin.prod_univ_succ, mul_assoc]

lemma chain_bound (hρ : 0 < ρ) (c : B) (v : Fin n → B) :
    ‖chain hρ c n v‖ ≤ (∏ i, ‖v i‖) * ‖c‖ := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, Fin.prod_univ_succ, mul_assoc]
    exact (product_bound hρ _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

def monoValue (hρ : 0 < ρ) (c : B) (σ : Word n) (v : Fin n → Arguments) :=
  chain hρ c n (fun i => slots (σ i) (v i))

def scalarTerm (ρ y : ℝ) (c : B) (σ : Word n) : Arguments [×n]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (evaluator ρ y c)).compContinuousLinearMap
    (fun i => (evaluator ρ y).comp (slots (σ i)))

lemma mono_eval (hρ : 0 < ρ) (c : B) (σ : Word n) (v : Fin n → Arguments) (y : ℝ) :
    evaluator ρ y (monoValue hρ c σ v) = scalarTerm ρ y c σ v := by
  rw [monoValue, chain_eval]
  simp [scalarTerm, ContinuousMultilinearMap.mkPiRing_apply]

def monoMap (hρ : 0 < ρ) (c : B) (σ : Word n) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Arguments) B where
  toFun := monoValue hρ c σ
  map_update_add' v i x z := by
    refine eval_ext hρ fun y => ?_
    rw [map_add, mono_eval hρ, mono_eval hρ, mono_eval hρ,
      ContinuousMultilinearMap.map_update_add]
  map_update_smul' v i a x := by
    refine eval_ext hρ fun y => ?_
    rw [map_smul, mono_eval hρ, mono_eval hρ, ContinuousMultilinearMap.map_update_smul]
    rfl

lemma mono_bound (hρ : 0 < ρ) (c : B) (σ : Word n) (v : Fin n → Arguments) :
    ‖monoMap hρ c σ v‖ ≤ ‖c‖ * ∏ i, ‖v i‖ := by
  rw [mul_comm]
  refine (chain_bound hρ c (fun i => slots (σ i) (v i))).trans ?_
  gcongr with i
  exact slot_bound _ _

def term (hρ : 0 < ρ) (c : B) (σ : Word n) : Arguments [×n]→L[ℂ] B :=
  (monoMap hρ c σ).mkContinuous ‖c‖ (mono_bound hρ c σ)

lemma term_bound (hρ : 0 < ρ) (c : B) (σ : Word n) : ‖term hρ c σ‖ ≤ ‖c‖ :=
  (monoMap hρ c σ).mkContinuous_norm_le (norm_nonneg _) (mono_bound hρ c σ)

def expand (hρ : 0 < ρ) (A : Table) : FormalMultilinearSeries ℂ Arguments B :=
  fun n => ∑ σ : Word n, term hρ (A n σ) σ

variable {A : Table} {C L : ℝ}

theorem expand_bound (hρ : 0 < ρ) (hb : ∀ n σ, ‖A n σ‖ ≤ C * L^n) (n : ℕ) :
    ‖expand hρ A n‖ ≤ C * (4*L)^n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun σ _ =>
    (term_bound hρ (A n σ) σ).trans (hb n σ))).trans ?_)
  simp [Word, mul_pow]
  exact le_of_eq (by ring)

theorem expand_radius (hρ : 0 < ρ) (hL : 0 < L) (hb : ∀ n σ, ‖A n σ‖ ≤ C * L^n) :
    (ENNReal.ofReal (1/(4*L))) ≤ (expand hρ A).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
  apply (expand hρ A).le_radius_of_bound C
  intro n
  change ‖expand hρ A n‖ * (1/(4*L))^n ≤ C
  refine (mul_le_mul_of_nonneg_right (expand_bound hρ hb n) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow, mul_one]

lemma expand_eval (hρ : 0 < ρ) (A : Table) (x : Arguments) (y : ℝ) (n : ℕ) :
    evaluator ρ y (expand hρ A n (fun _ => x)) =
      ∑ σ : Word n, (∏ i, evaluator ρ y (slots (σ i) x)) * evaluator ρ y (A n σ) := by
  rw [expand, sum_apply, map_sum]
  exact Finset.sum_congr rfl (fun σ _ => chain_eval hρ (A n σ) (fun i => slots (σ i) x) y)

/-- The series is centered at the reference step, and its arguments are
increments. The smallness bound and the analytic radius are independent of y. -/
def substitute (hρ : 0 < ρ) (A : Table) := (expand hρ A).sum

lemma substitute_series (hρ : 0 < ρ) (hL : 0 < L) (hb : ∀ n σ, ‖A n σ‖ ≤ C * L^n) :
    HasFPowerSeriesOnBall (substitute hρ A) (expand hρ A) 0 (ENNReal.ofReal (1/(4*L))) := by
  have hp : 0 < ENNReal.ofReal (1/(4*L)) := ENNReal.ofReal_pos.mpr (by positivity)
  exact ((expand hρ A).hasFPowerSeriesOnBall (hp.trans_le (expand_radius hρ hL hb))).mono
    hp (expand_radius hρ hL hb)

theorem substitute_eval (hρ : 0 < ρ) (hL : 0 < L) (hb : ∀ n σ, ‖A n σ‖ ≤ C * L^n)
    {x : Arguments} (hx : ‖x‖ < 1/(4*L)) (y : ℝ) :
    HasSum (fun n => ∑ σ : Word n, (∏ i, evaluator ρ y (slots (σ i) x)) *
      evaluator ρ y (A n σ)) (evaluator ρ y (substitute hρ A x)) := by
  have hm : x ∈ eball (0 : Arguments) (ENNReal.ofReal (1/(4*L))) := by
    rwa [eball_ofReal, mem_ball_zero_iff]
  have hs := (substitute_series hρ hL hb).hasSum hm
  rw [zero_add] at hs
  exact ((evaluator ρ y).hasSum hs).congr_fun fun n => (expand_eval hρ A x y n).symm

end PrimePeriod.Converge

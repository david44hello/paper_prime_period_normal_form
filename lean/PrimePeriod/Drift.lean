-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Potential
public import PrimePeriod.IntervalMean
@[expose] public section
noncomputable section
open Filter Set Topology
namespace PrimePeriod.Stages
open JetChanges Passage.ScaledLimits
variable {L : Edge} {I : Set ℝ} {μ t : ℝ} {j l : ℕ}

def Vanish (E : Edge) (I : Set ℝ) (l j : ℕ) :=
  ∀ t ∈ I, (∀ m < l, ∀ y, coef E 0 m y t = 0) ∧
    (∀ m < j, ∀ y, coef E 1 m y t = 0)

theorem Vanish.orders (h : Vanish L I l j) (ho : IsOpen I) (ht : t ∈ I) :
    Orders L t l j :=
  ⟨fun m hm ↦ (eventually_mem_set.mpr (ho.mem_nhds ht)).mono fun _ hh ↦ (h _ hh).1 m hm,
   fun m hm ↦ (eventually_mem_set.mpr (ho.mem_nhds ht)).mono fun _ hh ↦ (h _ hh).2 m hm⟩

theorem start (h : Data L μ I) : Vanish (initial L μ I).edge I (oddOrder 1) 1 := by
  rw [initial_edge]
  intro t ht
  constructor
  · intro m hm y
    have : m = 0 := by unfold oddOrder at hm; omega
    subst m
    simp [coef_diagonal, Passage.tcoef, (h.base t ht y).2.2.1]
  · intro m hm y
    have : m = 0 := by omega
    subst m
    simp [coef_linear, Passage.tcoef, (h.base t ht y).2.2.2.1]

theorem Stage.kill_value (S : Stage L μ I) (h : Data L μ I)
    (hv : Vanish S.edge I l j) (hl : 0 < l) (hj : j ≤ l)
    (hz : ResonantZero I (coef S.edge 0 l)) :
    ∃ A : Coefficient I, Vanish (S.subtract A hl).edge I (l+1) j := by
  obtain ⟨A,hA⟩ := solve_coefficient h.openSet h.inside
    (fun t ht ↦ ((S.data h ht).periodic_coef 0 l).self_of_nhds)
    (fun t ht y ↦ (S.data h ht).analytic_coef 0 l y) hz
  refine ⟨A,?_⟩
  intro t ht
  constructor
  · intro i hi y
    rw [S.sub_value h _ hl ht]
    by_cases he : i = l
    · subst i
      simp [hA _ ht y]
    · simp [he, (hv _ ht).1 i (by omega) y]
  · intro i hi y
    rw [S.sub_slope h _ hl ht]
    have hne : i ≠ l := by omega
    simp [hne,(hv _ ht).2 i hi y]

def adjustment (E : Edge) (μ : ℝ) (j : ℕ) (u : ℝ) :=
  driftFix (D E u j) (k E u) (j*μ)

private theorem neg_twice_swap {f : ℝ → ℝ → ℝ} {x u : ℝ}
    (hf : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x,u)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (-2:ℝ) * f p.2 p.1) (u,x) := by
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.2,p.1)) (u,x) :=
    analyticAt_snd.prod analyticAt_fst
  exact (analyticAt_const (v := (-2:ℝ))).mul (hf.comp_of_eq hs rfl)

set_option maxHeartbeats 800000 in
theorem stiffness {E : Edge} (he : EdgeData E t) (x : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ k E p.1 p.2) (t,x) := by
  unfold k
  exact neg_twice_swap (f := coef E 2 0) (he.analytic_coef 2 0 x)

theorem Stage.adjustment_an (S : Stage L μ I) (h : Data L μ I) (ht : t ∈ I) (hj : 0 < j) :
    AnalyticAt ℝ (adjustment S.edge μ j) t := by
  have hpos := S.positive h ht
  have hreg (x : ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (k S.edge p.1 p.2)⁻¹) (t,x) :=
    (stiffness (S.data h ht) x).inv (hpos x).ne'
  have hnum (x : ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ D S.edge p.1 j p.2) (t,x) :=
    (((S.data h ht).analytic_coef 1 j x).comp_of_eq
      (analyticAt_snd.prod analyticAt_fst) rfl).div (stiffness (S.data h ht) x) (hpos x).ne'
  have hi := mass_pos (regular_k (S.data h ht)).cont hpos
  have h1 := analyticAt_integral_fixed (a := 0) (b := 2*Real.pi)
    (g := fun p : ℝ × ℝ ↦ D S.edge p.1 j p.2) (w₀ := t) (fun x _ ↦ hnum x)
  have h2 := analyticAt_integral_fixed (a := 0) (b := 2*Real.pi)
    (g := fun p : ℝ × ℝ ↦ (k S.edge p.1 p.2)⁻¹) (w₀ := t) (fun x _ ↦ hreg x)
  exact h1.div ((analyticAt_const (v := (j:ℝ)*μ)).mul h2)
    (mul_ne_zero (mul_ne_zero (by positivity) h.exponent) hi.ne')

def Stage.constant (S : Stage L μ I) (h : Data L μ I) (hj : 0 < j) : Coefficient I where
  val _ u := adjustment S.edge μ j u
  analytic u hu _ := (S.adjustment_an h hu hj).comp_of_eq analyticAt_snd rfl
  periodic _ _ _ := rfl

theorem Stage.constant_slope (S : Stage L μ I) (h : Data L μ I) (hj : 0 < j) (y t : ℝ) :
    slopeChange (S.constant h hj) j μ y t = (j*μ) * adjustment S.edge μ j t := by
  let c := adjustment S.edge μ j t
  have he := (((((hasDerivAt_id' (0:ℝ)).const_mul μ).exp.pow j).mul_const c).sub_const c).deriv
  change deriv (fun d ↦ Real.exp (μ*d)^j * c - c) 0 = _
  simp only [mul_zero,Real.exp_zero,one_pow,mul_one,one_mul] at he
  exact he

theorem Stage.fix_drift (S : Stage L μ I) (h : Data L μ I) (hj : 0 < j)
    (hv : Vanish S.edge I (2*j) j) :
    let S' := S.subtract (S.constant h hj) hj
    Vanish S'.edge I (2*j) j ∧ ∀ t ∈ I, (∫ y in (0:ℝ)..2*Real.pi, D S'.edge t j y) = 0 := by
  intro S'
  constructor
  · intro t ht
    constructor
    · intro i hi y
      dsimp only [S']
      rw [S.sub_value h _ hj ht]
      simp [difference,Stage.constant,(hv _ ht).1 i hi y]
    · intro i hi y
      have hne : i ≠ j := hi.ne
      change coef (S.subtract (S.constant h hj) hj).edge 1 i y t = 0
      rw [S.sub_slope h _ hj ht]
      simp [hne,(hv _ ht).2 i hi y]
  intro t ht
  have hp := S.positive h ht
  have hk : k S'.edge t = k S.edge t := by
    funext y
    rw [base_k,base_k,S'.base ht,S.base ht]
  have he : D S'.edge t j = fun y ↦ D S.edge t j y -
      ((j:ℝ)*μ)*adjustment S.edge μ j t*(k S.edge t y)⁻¹ := by
    funext y
    unfold D
    rw [hk]
    dsimp only [S']
    rw [S.sub_slope h _ hj ht,S.constant_slope]
    simp [div_eq_mul_inv,sub_mul]
  rw [he]
  exact drift_zero_mean (regular_D (S.data h ht) hp j).cont (regular_k (S.data h ht)).cont hp
    (mul_ne_zero (by positivity) h.exponent)

end PrimePeriod.Stages

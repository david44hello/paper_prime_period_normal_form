-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Potential
public import PrimePeriod.IntervalMean
public import PrimePeriod.StageChange
public import PrimePeriod.JetRecenter

@[expose] public section
noncomputable section
namespace PrimePeriod.JetLadder
open Set Filter Topology Stages JetChanges JetScaled Passage

variable {μ t : ℝ} {I : Set ℝ} {a : Vertex} {j : ℕ}

def coeff (a : Vertex) (j : ℕ) (y t : ℝ) := tcoef (fun s => a y s t) j

theorem coeff_an (ha : RegularAt a t) (j : ℕ) (y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (coeff a j)) (y,t) := by
  have hb : AnchorAt (fun y t s => a y s t) t := by
    refine ⟨fun x => ?_, ha.zero⟩
    exact (ha.analytic x).comp_of_eq
      (f := fun z : Parameters => (z.1,z.2.2,z.2.1))
      (analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod
        (analyticAt_fst.comp analyticAt_snd))) rfl
  exact hb.coeff y j

theorem coeff_per (ha : RegularAt a t) (j : ℕ) :
    Function.Periodic (fun y => coeff a j y t) (2*Real.pi) := by
  intro y
  exact congrArg (fun f => tcoef f j) (funext fun s => ha.periodic s y)

theorem amp_an (ha : RegularAt a t) (y : ℝ) :
    AnalyticAt ℝ (fun s => a y s t) 0 :=
  (ha.analytic y).comp_of_eq (f := fun s => (y,s,t))
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl

/-- One step of the triangular mean equation. Perturbing the common
displacement at degree j has multiplier one at that degree. -/
theorem perturb (ha : RegularAt a t) {c g : ℝ → ℝ} (hc : AnalyticAt ℝ c 0)
    (h0 : c 0 = 0) (hg : AnalyticAt ℝ g 0) (hj : 0 < j) (μ y : ℝ) :
    let f := fun s => change a μ y t s (c s)
    let f' := fun s => change a μ y t s (c s + s^j * g s)
    (∀ i < j, tcoef f' i = tcoef f i) ∧ tcoef f' j = tcoef f j + g 0 := by
  intro f f'
  let A := fun z : ℝ × ℝ => change a μ y t z.2 (c z.2 + z.1)
  have hA : AnalyticAt ℝ A (0,0) :=
    RegularAt.change_an (Y := fun _ => y) (T := fun _ => t) (S := Prod.snd)
      (U := fun z => c z.2 + z.1) ha μ analyticAt_const analyticAt_const analyticAt_snd
      ((hc.comp_of_eq (x := ((0,0) : ℝ × ℝ)) (f := Prod.snd) analyticAt_snd rfl).add
        analyticAt_fst) rfl
  let x := fun s => (s^j * g s,s)
  have hx : AnalyticAt ℝ x 0 := ((analyticAt_id.pow j).mul hg).prod analyticAt_id
  have hx0 : x 0 = (0,0) := by simp [x, zero_pow hj.ne']
  have hf : AnalyticAt ℝ f 0 := RegularAt.change_an (Y := fun _ => y) (T := fun _ => t)
    (S := id) ha μ analyticAt_const analyticAt_const analyticAt_id hc rfl
  have hf' : AnalyticAt ℝ f' 0 := hA.comp_of_eq hx hx0
  let k := fun s => g s * StageChange.diff A (x s)
  have hk : AnalyticAt ℝ k 0 := hg.mul ((StageChange.diff_analytic hA).comp_of_eq hx hx0)
  have hk0 : k 0 = g 0 := by
    change g 0 * StageChange.diff A (x 0) = g 0
    rw [hx0, StageChange.diff_zero]
    simp [A, ha.change_zero, h0]
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), f' s - f s = s^j * k s := by
    filter_upwards with s
    have hh := StageChange.split_first A (s^j * g s) s
    change f' s = change a μ y t s (c s + 0) + s^j * g s * StageChange.diff A (x s) at hh
    rw [add_zero] at hh
    change f' s = f s + _ at hh
    rw [hh, add_sub_cancel_left, mul_assoc]
  have h := leading_order (f := fun s => f' s - f s) hk he
  constructor
  · intro i hi
    exact sub_eq_zero.mp ((coef_sub hf' hf i).symm.trans (h.1 i hi))
  · have e := (coef_sub hf' hf j).symm.trans (h.2.trans hk0)
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

structure Translation (I : Set ℝ) where
  val : ℝ → ℝ → ℝ
  analytic : ∀ t ∈ I, AnalyticAt ℝ (Function.uncurry val) (0,t)
  zero : ∀ t ∈ I, val 0 t = 0

namespace Translation

def start (I : Set ℝ) : Translation I := ⟨fun _ _ => 0,fun _ _ => analyticAt_const,fun _ _ => rfl⟩
def field (c : Translation I) : Vertex := fun _ s t => c.val s t
def center (c : Translation I) (a : Vertex) (μ : ℝ) : Vertex := c.field + pull c.field a μ

variable (c : Translation I)

theorem regular (ht : t ∈ I) : RegularAt c.field t :=
  ⟨fun _ => (c.analytic t ht).comp_of_eq analyticAt_snd rfl, fun _ => c.zero t ht,
    fun _ _ => rfl⟩

theorem center_regular (ht : t ∈ I) (ha : RegularAt a t) (μ : ℝ) :
    RegularAt (c.center a μ) t :=
  reg_add (c.regular ht) (reg_pull (c.regular ht) ha μ)

theorem center_eq (a : Vertex) (μ y s t : ℝ) :
    c.center a μ y s t = change a μ y t s (c.val s t) := rfl

def correction (c : Translation I) (a : Vertex) (μ : ℝ) (j : ℕ) (t : ℝ) :=
  -(∫ y in (0:ℝ)..2*Real.pi, coeff (c.center a μ) j y t) / (2*Real.pi)

theorem correction_an (ht : t ∈ I) (ha : RegularAt a t) (μ : ℝ) (j : ℕ) :
    AnalyticAt ℝ (c.correction a μ j) t := by
  let F := fun p : ℝ × ℝ => coeff (c.center a μ) j p.2 p.1
  have hi := analyticAt_integral_fixed (a := 0) (b := 2*Real.pi) (g := F) (w₀ := t)
    (fun y _ => (coeff_an (c.center_regular ht ha μ) j y).comp_of_eq
      (analyticAt_snd.prod analyticAt_fst) rfl)
  unfold correction
  simp only [div_eq_mul_inv]
  exact hi.neg.mul analyticAt_const

def refineAt (c : Translation I) (a : Vertex) (ha : ∀ t ∈ I, RegularAt a t) (μ : ℝ)
    {j : ℕ} (hj : 0 < j) : Translation I where
  val s t := c.val s t + s^j * c.correction a μ j t
  analytic t ht := (c.analytic t ht).add ((analyticAt_fst.pow j).mul
    ((c.correction_an ht (ha _ ht) μ j).comp_of_eq analyticAt_snd rfl))
  zero t ht := by simp [c.zero _ ht, zero_pow hj.ne']

theorem refined (ha : ∀ t ∈ I, RegularAt a t) (ht : t ∈ I) (μ : ℝ)
    (hj : 0 < j) (y : ℝ) :
    let u := c.center a μ
    let v := (c.refineAt a ha μ hj).center a μ
    (∀ i < j, coeff v i y t = coeff u i y t) ∧
      coeff v j y t = coeff u j y t + c.correction a μ j t :=
  perturb (ha _ ht) (c := fun s => c.val s t) (g := fun _ => c.correction a μ j t)
    (c.analytic _ ht).curry_left (c.zero _ ht) analyticAt_const hj μ y

theorem centered (ha : ∀ t ∈ I, RegularAt a t) (ht : t ∈ I) (μ : ℝ) (hj : 0 < j) :
    (∫ y in (0:ℝ)..2*Real.pi, coeff ((c.refineAt a ha μ hj).center a μ) j y t) = 0 := by
  have he := fun y => (c.refined ha ht μ hj y).2
  have hc : Continuous (fun y => coeff (c.center a μ) j y t) :=
    continuous_iff_continuousAt.mpr fun y =>
      (coeff_an (c.center_regular ht (ha _ ht) μ) j y).curry_left.continuousAt
  simp_rw [he]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, correction]
  have hπ : 2*Real.pi ≠ 0 := by positivity
  field_simp
  ring

end Translation
end PrimePeriod.JetLadder

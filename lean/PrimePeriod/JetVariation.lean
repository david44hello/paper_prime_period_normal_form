-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.JetFields
public import PrimePeriod.JetChanges

@[expose] public section

/-!
# The cyclic derivative of the divided action

A variation in one coordinate changes both adjacent velocities. We
differentiate the finite sum before extracting Taylor coefficients.
Using the permutation and its inverse keeps the formula valid for a
cycle of length one as well.
-/

noncomputable section
namespace PrimePeriod.JetScaled
open Filter Topology Finset Passage Passage.ScaledLimits AnchorJets JetChanges
open scoped Fin.CommRing

variable {G : Grid} {n : ℕ} {L : Lagrangian} {β μ r : ℝ}

def edge (G : Grid) (L : Lagrangian) (β μ : ℝ) (n : ℕ) (i : G.Site n) : Tri :=
  divided G L β μ n (G.phase n i)

def speed (G : Grid) (n : ℕ) (v : G.Site n → ℝ) (i : G.Site n) :=
  (v (finRotate _ i) - v i) / G.ν n

def cost (G : Grid) (n : ℕ) (F : G.Site n → Tri) (r : ℝ) (v : G.Site n → ℝ) :=
  ∑ i, F i (v i) (speed G n v i) r

def restrictSite (G : Grid) (n : ℕ) (w : ℕ → ℝ) (i : G.Site n) := w i.val

theorem site_next {w : ℕ → ℝ} (hw : w (G.Q n + 1) = w 0) (i : G.Site n) :
    restrictSite G n w (finRotate _ i) = w (i.val+1) := by
  have he : (finRotate _ i).val = (i.val+1) % (G.Q n + 1) := by
    have hc : (Nat.cast (i.val + 1) : Fin (G.Q n + 1)) = finRotate _ i := by
      rw [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self, finRotate_apply]
    rw [← hc]
    rfl
  rw [restrictSite, he]
  rcases (show i.val+1 ≤ G.Q n+1 from i.isLt).eq_or_lt with h | h
  · rw [h, Nat.mod_self, hw]
  · rw [Nat.mod_eq_of_lt h]

theorem cost_eq (G : Grid) (L : Lagrangian) (β μ : ℝ) (n : ℕ) (r : ℝ)
    (hn : 0 < G.ν n) {w : ℕ → ℝ} (hw : w (G.Q n + 1) = w 0) :
    cost G n (edge G L β μ n) r (restrictSite G n w) =
      action L μ (G.Q n + 1) G.y (G.t n) (G.ν n ^ β * r) w / G.ν n ^ 2 := by
  unfold cost action
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold edge divided speed
  rw [site_next hw, mul_div_cancel₀ _ hn.ne']
  rfl

def bump (G : Grid) (n : ℕ) (v : G.Site n → ℝ) (i : G.Site n) (z : ℝ) (k : G.Site n) :=
  if k = i then z else v k

def unitAt (G : Grid) (n : ℕ) (i k : G.Site n) : ℝ := if k = i then 1 else 0

theorem bump_self (v : G.Site n → ℝ) (i : G.Site n) : bump G n v i (v i) = v := by
  funext k
  by_cases h : k = i <;> simp [bump, h]

theorem bump_deriv (v : G.Site n → ℝ) (i k : G.Site n) :
    HasDerivAt (fun z => bump G n v i z k) (unitAt G n i k) (v i) := by
  by_cases h : k = i
  · simp only [bump, unitAt, ite_eq_left h]
    exact hasDerivAt_id' _
  · simp only [bump, unitAt, ite_eq_right h]
    exact hasDerivAt_const _ _

theorem bump_vary (G : Grid) (n : ℕ) (w : ℕ → ℝ) (i : G.Site n) (z : ℝ) :
    restrictSite G n (vary (G.Q n + 1) w i.val z) = bump G n (restrictSite G n w) i z := by
  funext k
  have hk : k.val ≠ G.Q n + 1 := k.isLt.ne
  by_cases h : i.val = 0
  · have he : k = i ↔ k.val = 0 := by rw [← h, Fin.ext_iff]
    simp [restrictSite, vary, moveAnchor, bump, h, hk, he]
  · by_cases he : k = i
    · subst k
      simp [restrictSite, bump, vary, h]
    · have hne : k.val ≠ i.val := fun e => he (Fin.ext e)
      simp [restrictSite, bump, vary, h, he, Function.update_of_ne hne]

theorem cost_deriv (F : G.Site n → Tri) (v : G.Site n → ℝ) (i : G.Site n)
    (ha : ∀ k, AnalyticAt ℝ (tri (F k)) ((v k,r),speed G n v k)) :
    HasDerivAt (fun z => cost G n F r (bump G n v i z))
      ((mom (F i) (v i) (speed G n v i) r -
        mom (F ((finRotate _).symm i)) (v ((finRotate _).symm i))
          (speed G n v ((finRotate _).symm i)) r) / G.ν n -
        force (F i) (v i) (speed G n v i) r) (v i) := by
  let P := fun k => mom (F k) (v k) (speed G n v k) r
  let H := fun k => force (F k) (v k) (speed G n v k) r
  let D := fun k => (if k = i then P k / G.ν n - H k else 0) -
    (if k = (finRotate _).symm i then P k / G.ν n else 0)
  have hd (k : G.Site n) : HasDerivAt
      (fun z => F k (bump G n v i z k) (speed G n (bump G n v i z) k) r) (D k) (v i) := by
    have hv : HasDerivAt (fun z => speed G n (bump G n v i z) k)
        ((unitAt G n i (finRotate _ k) - unitAt G n i k) / G.ν n) (v i) :=
      ((bump_deriv v i (finRotate _ k)).sub (bump_deriv v i k)).div_const _
    have h := along (F := F k) (r := r) (bump_deriv v i k) hv
      (by rw [bump_self]; exact ha k)
    rw [bump_self] at h
    have he : D k = -H k * unitAt G n i k -
        P k * ((unitAt G n i (finRotate _ k) - unitAt G n i k) / G.ν n) := by
      simp only [D, unitAt, Equiv.eq_symm_apply]
      split_ifs <;> ring
    rw [he]
    exact h
  have hs : ∑ k, D k = (P i - P ((finRotate _).symm i)) / G.ν n - H i := by
    simp [D, sum_sub_distrib]
    ring
  change HasDerivAt _ ((P i - P ((finRotate _).symm i)) / G.ν n - H i) _
  rw [← hs]
  exact HasDerivAt.fun_sum (u := univ)
    (A := fun k z => F k (bump G n v i z k) (speed G n (bump G n v i z) k) r)
    (A' := D) (fun k _ => hd k)

theorem cost_variation (G : Grid) (L : Lagrangian) (β μ : ℝ) (n : ℕ) (r : ℝ)
    (hn : 0 < G.ν n) {w : ℕ → ℝ} (hw : w (G.Q n + 1) = w 0) (i : G.Site n) :
    (fun z => cost G n (edge G L β μ n) r (bump G n (restrictSite G n w) i z)) =
      fun z => action L μ (G.Q n + 1) G.y (G.t n) (G.ν n ^ β * r)
        (vary (G.Q n + 1) w i.val z) / G.ν n ^ 2 := by
  funext z
  rw [← bump_vary]
  exact cost_eq G L β μ n r hn (vary_closed hw i.isLt z)

end PrimePeriod.JetScaled

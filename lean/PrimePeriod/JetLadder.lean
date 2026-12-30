-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Induction
public import PrimePeriod.JetBalance

@[expose] public section

noncomputable section
namespace PrimePeriod.JetLadder
open Set Filter Topology Stages JetChanges JetScaled Passage Passage.ScaledLimits

variable {L : Lagrangian} {μ t : ℝ} {I : Set ℝ} {h : Data L μ I}

variable (D : Ladder L μ I h)

/-- The next raw vertex is obtained by a change starting in degree m+1. -/
theorem link (m : ℕ) :
    ∃ B : Coefficient I, (D.stage (m+1)).a =
      B.term (m+1) + pull (B.term (m+1)) (D.stage m).a μ := by
  obtain ⟨A,B,C,he⟩ := D.link m
  rw [he]
  exact ⟨B,rfl⟩

theorem link_center (m : ℕ) (c : Translation I) (ht : t ∈ I) (y : ℝ) (i : ℕ) (hi : i ≤ m) :
    coeff (c.center (D.stage (m+1)).a μ) i y t = coeff (c.center (D.stage m).a μ) i y t := by
  obtain ⟨B,hB⟩ := link D m
  let f := fun s => c.val s t
  let g := fun s => Real.exp (μ * f s) ^ (m+1) * B.val (y+f s) t
  have hf : AnalyticAt ℝ f 0 := (c.analytic _ ht).curry_left
  have hz : f 0 = 0 := c.zero _ ht
  have hg : AnalyticAt ℝ g 0 := ((analyticAt_const.mul hf).rexp.pow _).mul
    ((B.analytic _ ht y).comp_of_eq (f := fun s => (y+f s,t))
      ((analyticAt_const.add hf).prod analyticAt_const) (by simp [hz]))
  have he : (fun s => c.center (D.stage (m+1)).a μ y s t) =
      fun s => change (D.stage m).a μ y t s (f s + s^(m+1)*g s) := by
    funext s
    rw [c.center_eq,hB]
    let w := B.term (m+1) (y+f s) (amp μ s (f s)) t
    have hw : w = s^(m+1)*g s := by simp [w,Coefficient.term,amp,g,mul_pow,mul_assoc]
    rw [← hw]
    change f s + (w + (D.stage m).a (y+f s+w) (amp μ (amp μ s (f s)) w) t) =
      f s + w + (D.stage m).a (y+(f s+w)) (amp μ s (f s+w)) t
    rw [amp_add,add_assoc y,add_assoc (f s)]
  unfold coeff
  rw [he]
  exact (perturb ((D.stage m).change _ ht) hf hz hg (Nat.succ_pos m) μ y).1 i (Nat.lt_succ_of_le hi)

def shift : ℕ → Translation I
  | 0 => Translation.start I
  | m+1 => (shift m).refineAt (D.stage (m+1)).a (D.stage (m+1)).change μ (Nat.succ_pos m)

def disp (m : ℕ) : Vertex := (shift D m).center (D.stage m).a μ

theorem disp_regular (m : ℕ) (ht : t ∈ I) : RegularAt (disp D m) t :=
  (shift D m).center_regular ht ((D.stage m).change _ ht) μ

theorem disp_step (m : ℕ) (ht : t ∈ I) (y : ℝ) (i : ℕ) (hi : i ≤ m) :
    coeff (disp D (m+1)) i y t = coeff (disp D m) i y t := by
  unfold disp
  rw [shift]
  exact (((shift D m).refined (D.stage (m+1)).change ht μ (Nat.succ_pos m) y).1 i
    (Nat.lt_succ_of_le hi)).trans
    (link_center D m _ ht y i hi)

/-- Each coefficient is read at its first stable stage. -/
def U (i : ℕ) (y t : ℝ) := coeff (disp D i) i y t

theorem disp_stable (ht : t ∈ I) (y : ℝ) {i m : ℕ} (hi : i ≤ m) :
    coeff (disp D m) i y t = U D i y t := by
  induction m, hi using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (disp_step D m ht y i hm).trans ih

theorem U_an (ht : t ∈ I) (i : ℕ) (y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (U D i)) (y,t) := coeff_an (disp_regular D i ht) i y

theorem U_per (ht : t ∈ I) (i : ℕ) :
    Function.Periodic (fun y => U D i y t) (2*Real.pi) := coeff_per (disp_regular D i ht) i

theorem U_zero (ht : t ∈ I) (y : ℝ) : U D 0 y t = 0 := by
  simp [U,coeff,tcoef,(disp_regular D 0 ht).zero]

theorem U_mean (ht : t ∈ I) (i : ℕ) :
    (∫ y in (0:ℝ)..2*Real.pi, U D i y t) = 0 := by
  cases i with
  | zero => simp [U_zero D ht]
  | succ m =>
    unfold U disp
    rw [shift]
    exact (shift D m).centered (D.stage (m+1)).change ht μ (Nat.succ_pos m)

/-- Momentum is the negative increment derivative on the same normalized stage. -/
def P (i : ℕ) (y t : ℝ) := coeff (momentum L μ (disp D i)) i y t

theorem P_an (ht : t ∈ I) (i : ℕ) (y : ℝ) :
    AnalyticAt ℝ (Function.uncurry (P D i)) (y,t) :=
  momentum_coeff_an h.base ht (disp_regular D i ht) μ i y

theorem P_per (ht : t ∈ I) (i : ℕ) :
    Function.Periodic (fun y => P D i y t) (2*Real.pi) :=
  momentum_period h ht (disp_regular D i ht) i

theorem P_zero (ht : t ∈ I) (y : ℝ) : P D 0 y t = 0 := by
  simp [P,coeff,tcoef,momentum_zero h.base ht (disp_regular D 0 ht)]

theorem inc_stable (ht : t ∈ I) (y : ℝ) {i m : ℕ} (hi : i ≤ m) :
    coeff (inc (disp D m)) i y t = U D i (y+t) t - U D i y t := by
  have hu := disp_regular D m ht
  unfold coeff inc
  rw [coef_sub (amp_an hu (y+t)) (amp_an hu y)]
  exact congrArg₂ (· - ·) (disp_stable D ht (y+t) hi) (disp_stable D ht y hi)

theorem momentum_stable (ht : t ∈ I) (y : ℝ) {i m : ℕ} (hi : i ≤ m) :
    coeff (momentum L μ (disp D m)) i y t = P D i y t := by
  have h1 := disp_regular D m ht
  have h2 := disp_regular D i ht
  have h3 := inc_regular h1
  have h4 := inc_regular h2
  exact eval_prefix (j := i) (local_regular h.base ht μ y).momentum
    (amp_an h1 y) (h1.zero y) (amp_an h3 y) (h3.zero y)
    (amp_an h2 y) (h2.zero y) (amp_an h4 y) (h4.zero y)
    (fun _ hk => (disp_stable D ht y (hk.trans hi)).trans (disp_stable D ht y hk).symm)
    (fun _ hk => (inc_stable D ht y (hk.trans hi)).trans (inc_stable D ht y hk).symm)

theorem mom_amp_an (m : ℕ) (ht : t ∈ I) (y : ℝ) :
    AnalyticAt ℝ (fun s => momentum L μ (disp D m) y s t) 0 :=
  (momentum_an h.base ht (disp_regular D m ht) μ y).comp_of_eq
    (f := fun s => (y,s,t)) (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl

/-- Unprojected Euler equation through the entire order of any late enough stage. -/
theorem euler (ht : t ∈ I) (y : ℝ) {i m : ℕ} (hi : i ≤ m) :
    P D i y t - P D i (y-t) t = coeff (load L μ (disp D m)) i y t := by
  have he : coeff (balance L μ (disp D m)) i y t = 0 :=
    balance_zero (D.stage m) h.base ((D.stage m).admissible h) ht (shift D m) y (D.order m) i hi
  have ha := mom_amp_an D m ht y
  have hb := mom_amp_an D m ht (y-t)
  have hc : AnalyticAt ℝ (fun s =>
      momentum L μ (disp D m) y s t - momentum L μ (disp D m) (y-t) s t) 0 := ha.sub hb
  unfold coeff balance at he
  rw [coef_sub hc (load_an h.base ht (disp_regular D m ht) μ y), coef_sub ha hb] at he
  rw [← momentum_stable D ht y hi, ← momentum_stable D ht (y-t) hi]
  exact sub_eq_zero.mp he

theorem U_regular (i : ℕ) : Division.Regular I (U D i) :=
  ⟨fun _ ht => U_per D ht i, fun _ ht => U_an D ht i⟩

theorem P_regular (i : ℕ) : Division.Regular I (P D i) :=
  ⟨fun _ ht => P_per D ht i, fun _ ht => P_an D ht i⟩

/-- The same analytic representative works for all phases and all coefficients
through m. This form can be used independently of the complex convergence library. -/
theorem stages (ht : t ∈ I) (m : ℕ) :
    ∃ A : ℝ → ℝ → ℝ, ∀ y, AnalyticAt ℝ (A y) 0 ∧
      (∀ i ≤ m, tcoef (A y) i = U D i y t) ∧
      (∀ i ≤ m, tcoef (fun s => mom (localEdge L μ y t) (A y s) (A (y+t) s - A y s) s) i =
        P D i y t) ∧
      P D m y t - P D m (y-t) t =
        tcoef (fun s => force (localEdge L μ y t) (A y s) (A (y+t) s - A y s) s) m :=
  ⟨fun y s => disp D m y s t, fun y =>
    ⟨amp_an (disp_regular D m ht) y,fun _ hi => disp_stable D ht y hi,
      fun _ hi => momentum_stable D ht y hi,euler D ht y le_rfl⟩⟩

end PrimePeriod.JetLadder

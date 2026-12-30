-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.AnalyticBranch
public import PrimePeriod.JetLadder
public import PrimePeriod.JetMechanics
@[expose] public section
noncomputable section
open Set Filter Topology Finset
namespace PrimePeriod.JetLadder
open Stages JetChanges Passage.ScaledLimits
variable {L : PrimePeriod.Edge} {I : Set ℝ} {t μ : ℝ} {h : Data L μ I} {a : Vertex}

def diagonalValue (L : PrimePeriod.Edge) (a : Vertex) (μ : ℝ) : Vertex :=
  fun y z t ↦ transformed L a μ y 0 z t

theorem diag_eval (L : PrimePeriod.Edge) (a : Vertex) (μ y s t : ℝ) :
    diagonalValue L a μ y s t = localEdge L μ y t (a y s t) (inc a y s t) s := by
  simp [diagonalValue, transformed, localEdge, inc, amp]

theorem diag_center (S : Stage L μ I) (c : Translation I) (y s t : ℝ) :
    diagonalValue L (c.center S.a μ) μ y s t =
      S.edge (y+c.val s t) 0 (amp μ s (c.val s t)) t +
        (pull c.field S.W μ (y+t) s t - pull c.field S.W μ y s t) := by
  have he := congrFun (congrFun (congrFun (congrFun
    (compose_change L μ S.a S.W c.field 0) y) 0) s) t
  simp only [residual,delta,Pi.zero_apply,Pi.add_apply,add_zero,sub_zero,amp,mul_zero,
    Real.exp_zero,mul_one] at he
  change transformed L (c.field + pull c.field S.a μ) μ y 0 s t = _
  rw [← sub_eq_iff_eq_add]
  simpa [Stage.edge,residual,transformed,delta,Translation.field,amp,
    add_right_comm y t (c.val s t)] using he.symm

variable (D : Ladder L μ I h)

theorem shifted_vanish (ht : t ∈ I) (m : ℕ) (y : ℝ) :
    let c := shift D m
    Passage.tcoef (fun z ↦ (D.stage m).edge (y+c.val z t) 0 (amp μ z (c.val z t)) t) m = 0 := by
  intro c
  let F := fun x : ℝ × ℝ ↦ (D.stage m).edge x.1 0 x.2 t
  let g := fun z ↦ (y+c.val z t,amp μ z (c.val z t))
  have hc := (c.analytic t ht).curry_left
  have hg : AnalyticAt ℝ g 0 :=
    (analyticAt_const.add hc).prod (analyticAt_id.mul
      ((analyticAt_const (v := μ)).mul hc).rexp)
  have h0 : g 0 = (y,0) := by simp [g,c.zero t ht,amp]
  have ha : AnalyticAt ℝ F (y,0) := by
    have hs : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ (x.1,(0:ℝ),x.2,t)) (y,0) :=
      analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.prod analyticAt_const))
    exact (((D.stage m).admissible h) _ ht y).1.comp_of_eq hs rfl
  have hj : ∀ᶠ x in 𝓝 y, ∀ i ≤ m, iteratedDeriv i (fun z ↦ F (x,z)) 0 = 0 := by
    filter_upwards with x i hi
    have he := (D.order m t ht).1 i (by unfold oddOrder; omega) x
    rw [coef_diagonal,Passage.tcoef] at he
    exact (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have hz := jet_on_curve ha hg h0 hj m le_rfl
  exact div_eq_zero_iff.mpr (.inl hz)

def cyclePotential (m : ℕ) := pull (shift D m).field (D.stage m).W μ

theorem potential_reg (ht : t ∈ I) (m : ℕ) : RegularAt (cyclePotential D m) t :=
  reg_pull ((shift D m).regular ht) ((D.stage m).potential _ ht) μ

theorem finite_difference (ht : t ∈ I) (m : ℕ) (y : ℝ) :
    coeff (diagonalValue L (disp D m) μ) m y t =
      coeff (cyclePotential D m) m (y+t) t - coeff (cyclePotential D m) m y t := by
  let c := shift D m
  let f := fun z ↦ (D.stage m).edge (y+c.val z t) 0 (amp μ z (c.val z t)) t
  have hc := (c.analytic t ht).curry_left
  have hf : AnalyticAt ℝ f 0 :=
    (((D.stage m).admissible h) _ ht y).1.comp_of_eq
      ((analyticAt_const.add hc).prod (analyticAt_const.prod ((analyticAt_id.mul
        ((analyticAt_const (v := μ)).mul hc).rexp).prod analyticAt_const)))
      (by simp [c.zero _ ht])
  have hp := potential_reg D ht m
  have h1 := amp_an hp (y+t)
  have h2 := amp_an hp y
  have he : (fun z ↦ diagonalValue L (disp D m) μ y z t) =
      (fun z ↦ f z + (cyclePotential D m (y+t) z t - cyclePotential D m y z t)) :=
    funext (fun z ↦ diag_center _ _ y z t)
  have hzero : Passage.tcoef f m = 0 := shifted_vanish D ht m y
  unfold coeff
  rw [he]
  unfold Passage.tcoef at *
  have hdiff : AnalyticAt ℝ (fun z ↦ cyclePotential D m (y+t) z t - cyclePotential D m y z t) 0 := h1.sub h2
  rw [iteratedDeriv_fun_add hf.contDiffAt hdiff.contDiffAt,
    iteratedDeriv_fun_sub h1.contDiffAt h2.contDiffAt,add_div,hzero,zero_add,sub_div]

theorem diag_congr (data : Data L μ I) {b : Vertex} (ht : t ∈ I) (ha : RegularAt a t) (hb : RegularAt b t)
    (m : ℕ) (he : ∀ i ≤ m, ∀ y, coeff a i y t = coeff b i y t) (y : ℝ) :
    coeff (diagonalValue L a μ) m y t = coeff (diagonalValue L b μ) m y t := by
  have hi (i : ℕ) (hii : i ≤ m) : coeff (inc a) i y t = coeff (inc b) i y t := by
    have hsub (u : Vertex) (hu : RegularAt u t) :
        coeff (inc u) i y t = coeff u i (y+t) t - coeff u i y t := by
      unfold coeff inc Passage.tcoef
      rw [iteratedDeriv_fun_sub (amp_an hu (y+t)).contDiffAt (amp_an hu y).contDiffAt,sub_div]
    rw [hsub a ha,hsub b hb,he i hii,he i hii]
  unfold coeff
  simp_rw [diag_eval]
  exact eval_prefix (local_regular data.base ht μ y)
    (amp_an ha y) (ha.zero y) (amp_an (inc_regular ha) y) ((inc_regular ha).zero y)
    (amp_an hb y) (hb.zero y) (amp_an (inc_regular hb) y) ((inc_regular hb).zero y)
    (fun i hii ↦ he i hii y) hi

theorem cyclic_jets {V : Set ℝ} (hv : V ⊆ I)
    (ha : ∀ t ∈ V, RegularAt a t)
    (he : ∀ t ∈ V, ∀ i y, coeff a i y t = U D i y t) :
    CyclicJets L a μ V := by
  intro p q hq _ ht y m
  let t := step p q
  let f := fun i : ℕ ↦ coeff (cyclePotential D m) m (y+i*t) t
  have hcyc : f q = f 0 := by
    simp only [f,Nat.cast_zero,zero_mul,add_zero]
    rw [show (q:ℝ)*t = p*(2*Real.pi) from close_step p hq]
    exact (coeff_per (potential_reg D (hv ht) m) m).nat_mul p y
  have hterm (i : ℕ) : coeff (diagonalValue L a μ) m (y+i*t) t = f (i+1)-f i := by
    rw [diag_congr h (hv ht) (ha _ ht) (disp_regular D m (hv ht)) m
      (fun k hk x ↦ (he t ht k x).trans (disp_stable D (hv ht) x hk).symm)]
    rw [finite_difference D (hv ht)]
    unfold f
    rw [show y+((i+1:ℕ):ℝ)*t = y+i*t+t by push_cast; ring]
  change (∑ i ∈ range q, coeff (diagonalValue L a μ) m (y+i*t) t) = 0
  simp_rw [hterm]
  rw [sum_range_sub,hcyc,sub_self]

end PrimePeriod.JetLadder

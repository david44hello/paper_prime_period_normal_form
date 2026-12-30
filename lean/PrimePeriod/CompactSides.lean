-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.SideEstimates
public import PrimePeriod.RigidityProfile
@[expose] public section
noncomputable section
open Set Filter Real Topology
namespace PrimePeriod.Crossing
variable {H D : ℝ → ℝ} {n N : ℕ} {μ T a c B K C ε u y : ℝ}

theorem Dominated.mono (h : Dominated n K (sqrt (H y)) (D y)) (hk : K ≤ C) :
    Dominated n C (sqrt (H y)) (D y) := by
  intro w hw
  exact (h w hw).trans (mul_le_mul_of_nonneg_right hk (by unfold level; positivity))

theorem SmallCost.mono (h : SmallCost H D n B K ε u y) (hk : K ≤ C) :
    SmallCost H D n B C ε u y := by
  intro hlow
  rcases h hlow with h' | ⟨x,d,j,A,l,t,hm,ht,hx,he⟩
  · exact .inl h'
  · refine .inr ⟨x,d,j,A,l,t,hm,ht,hx.trans (mul_le_mul_of_nonneg_right hk
      (exp_pos _).le),?_⟩
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hk (exp_pos _).le) _) he

/-- The cutoff B is chosen only after the ratio bound becomes uniform.
The error constant C may depend on B but is independent of ε and the height. -/
def Control (H D : ℝ → ℝ) (n : ℕ) (s : Set ℝ) :=
  (∃ K > 0, ∀ y ∈ s, Dominated n K (sqrt (H y)) (D y)) ∧
  ∀ B > 0, ∃ C > 0, ∀ ε > 0, ∀ᶠ u in atTop, ∀ y ∈ s, SmallCost H D n B C ε u y

variable {s s' : Set ℝ}

theorem Control.mono (h : Control H D n s) (hs : s' ⊆ s) : Control H D n s' := by
  obtain ⟨⟨K,hK,hg⟩,hf⟩ := h
  refine ⟨⟨K,hK,fun y hy ↦ hg y (hs hy)⟩,?_⟩
  intro B hB
  obtain ⟨C,hC,hh⟩ := hf B hB
  exact ⟨C,hC,fun ε he ↦ (hh ε he).mono fun _ h' y hy ↦ h' y (hs hy)⟩

theorem Control.union (h : Control H D n s) (h' : Control H D n s') :
    Control H D n (s ∪ s') := by
  obtain ⟨⟨K,hK,hg⟩,hf⟩ := h
  obtain ⟨⟨K',hK',hg'⟩,hf'⟩ := h'
  constructor
  · refine ⟨max K K',hK.trans_le (le_max_left _ _),?_⟩
    rintro y (hy|hy)
    · exact Dominated.mono (hg _ hy) (le_max_left _ _)
    · exact Dominated.mono (hg' _ hy) (le_max_right _ _)
  intro B hB
  obtain ⟨C,hC,hh⟩ := hf B hB
  obtain ⟨C',hC',hh'⟩ := hf' B hB
  refine ⟨max C C',hC.trans_le (le_max_left _ _),?_⟩
  intro ε he
  filter_upwards [hh ε he,hh' ε he] with x hx hx'
  rintro y (hy|hy)
  · exact (hx y hy).mono (le_max_left _ _)
  · exact (hx' y hy).mono (le_max_right _ _)

theorem control_compact (hs : IsCompact s)
    (hh : ∀ a ∈ s, ∃ W ∈ 𝓝 a, Control H D n W) : Control H D n s := by
  refine hs.induction_on ?_ (fun _ _ h h' ↦ h'.mono h) (fun _ _ h h' ↦ h.union h') ?_
  · exact ⟨⟨1,one_pos,by simp⟩,fun _ _ ↦ ⟨1,one_pos,by simp⟩⟩
  · intro a ha
    obtain ⟨W,hW,hw⟩ := hh a ha
    exact ⟨W,nhdsWithin_le_nhds hW,hw⟩

theorem Match.translate {d j : ℕ} {A l t : ℝ} (h : Match H D n a d j A l)
    (hH : Function.Periodic H t) (hD : Function.Periodic D t) :
    Match H D n (a+t) d j A l := by
  obtain ⟨⟨⟨hz,ho⟩,h0,hj,hA,hl,e,he,hf,hg⟩,heq⟩ := h
  have ha : AnalyticAt ℝ (fun x ↦ x+t) a := analyticAt_id.add analyticAt_const
  have hd : deriv (fun x ↦ x+t) a ≠ 0 := by simp
  have horder := analyticOrderAt_comp_of_deriv_ne_zero (f := H) ha hd
  rw [show H ∘ (fun x ↦ x+t) = H from funext hH] at horder
  refine ⟨⟨⟨(hH a).trans hz,horder.symm.trans ho⟩,(hD a).trans h0,hj,hA,hl,
    e,he,?_,?_⟩,heq⟩
  · simp_rw [add_right_comm a t, hH _]; exact hf
  · simp_rw [add_right_comm a t, hD _]; exact hg

theorem SmallCost.translate {t : ℝ} (h : SmallCost H D n B K ε u y)
    (hH : Function.Periodic H t) (hD : Function.Periodic D t) :
    SmallCost H D n B K ε u (y+t) := by
  unfold SmallCost
  rw [hH y,hD y]
  intro hlow
  rcases h hlow with h' | ⟨x,d,j,A,l,t',hm,ht,hx,he⟩
  · exact .inl h'
  · exact .inr ⟨x+t,d,j,A,l,t',hm.translate hH hD,ht,by simpa using hx,he⟩

theorem control_everywhere (hT : 0 < T) (hH : Function.Periodic H T)
    (hD : Function.Periodic D T) (h : Control H D n (Icc 0 T)) : Control H D n univ := by
  have hrep (x : ℝ) : ∃ k : ℤ, x + k • T ∈ Icc (0:ℝ) T := by
    obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico hT x 0
    rw [zero_add] at hk
    exact ⟨k,Ico_subset_Icc_self hk⟩
  obtain ⟨⟨k,hk,hhigh⟩,hlow⟩ := h
  constructor
  · refine ⟨k,hk,?_⟩
    intro x _
    obtain ⟨j,hj⟩ := hrep x
    simpa only [hH.zsmul j x,hD.zsmul j x] using hhigh _ hj
  intro b hb
  obtain ⟨K,hK,he⟩ := hlow b hb
  refine ⟨K,hK,?_⟩
  intro ε hε
  filter_upwards [he ε hε] with u hu x _
  obtain ⟨j,hj⟩ := hrep x
  simpa only [neg_smul,add_neg_cancel_right] using
    (hu _ hj).translate (hH.zsmul (-j)) (hD.zsmul (-j))

theorem control_of_ratio (hn : 4 ≤ n) (hK : 0 < K)
    (hr : ∀ y ∈ s, -D y ≤ K * sqrt (H y)) : Control H D n s := by
  have hd (x : ℝ) (hx : x ∈ s) (u : ℝ) :
      exp ((1-beta n)*u) * (-D x) ≤
        K * exp (-(beta n/2)*u) * level (beta n) (sqrt (H x)) u := by
    refine (mul_le_mul_of_nonneg_left (hr x hx) (exp_pos _).le).trans_eq ?_
    rw [level, mul_assoc K, ← mul_assoc (exp (-(beta n/2)*u)), ← exp_add]
    rw [show -(beta n/2)*u + (1-beta n/2)*u = (1-beta n)*u by ring]
    ring
  constructor
  · refine ⟨K,hK,?_⟩
    intro x hx u hu
    have h0 := (beta_range hn).1
    have h1 : exp (-(beta n/2)*u) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
    have h2 : 0 ≤ level (beta n) (sqrt (H x)) u := by unfold level; positivity
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK.le) h2
    exact (hd x hx u).trans (by nlinarith)
  intro B hB
  refine ⟨1,one_pos,?_⟩
  intro ε he
  have ht : Tendsto (fun u : ℝ ↦ K * exp (-(beta n/2)*u) * B) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (show -(beta n/2) < 0 by linarith [(beta_range hn).1]))
    simpa [Function.comp_def,mul_comm] using ((hh.const_mul K).mul_const B)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with u hu x hx hlow
  left
  have h1 := (hd x hx u).trans (mul_le_mul_of_nonneg_left hlow
    (by positivity : 0 ≤ K * exp (-(beta n/2)*u)))
  have h2 : exp ((1-beta n)*u)*(-D x) < ε := h1.trans_lt hu
  have h3 := mul_lt_mul_of_pos_left h2 (exp_pos (beta n*u))
  rw [← mul_assoc,← exp_add,show beta n*u + (1-beta n)*u = u by ring] at h3
  nlinarith [mul_nonneg (sq_nonneg (exp u)) (sq_nonneg (sqrt (H x)))]

end PrimePeriod.Crossing

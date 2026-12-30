-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.RigidityHeight
public import PrimePeriod.Implicit
public import PrimePeriod.Integral
@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology NNReal
namespace PrimePeriod.Rigidity
open PrimePeriod.Crossing

variable {μ T c : ℝ} {V H W : ℝ → ℝ} {b : ℝ → ℝ → ℝ}

private lemma field_hits
    (hs : ∀ x, Function.Surjective (fun a => b a x)) (x y : ℝ) :
    ∃ a, Y (b a) x = y := by
  obtain ⟨a, ha⟩ := hs x (y - x)
  change b a x = y - x at ha
  refine ⟨a, ?_⟩
  unfold Y
  rw [ha]
  ring

private lemma field_label
    (hb : Branch μ T c V H W univ b)
    (hs : ∀ x, Function.Surjective (fun a => b a x)) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ 1 A ∧
      ∀ a x, A (x, Y (b a) x) = a := by
  have hinj (x : ℝ) : Function.Injective (fun a => b a x) := by
    have hm : StrictMono (fun a => b a x) :=
      strictMono_of_deriv_pos (fun a => hb.positive a (mem_univ a) x)
    exact hm.injective
  have hex (p : ℝ × ℝ) : ∃ a, b a p.1 = p.2 - p.1 :=
    hs p.1 (p.2 - p.1)
  choose A hA using hex
  have han (p : ℝ × ℝ) : AnalyticAt ℝ A p := by
    let pickBase := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
    let pickLabel := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    let pickX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pickBase
    let pickY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pickBase
    let pickPair := pickLabel.prod pickX
    let D := pickY - pickX
    let B : ℝ × ℝ → ℝ := fun z => b z.1 z.2
    let F : (ℝ × ℝ) × ℝ → ℝ := fun q => B (pickPair q) - D q
    have hB : AnalyticAt ℝ B (pickPair (p, A p)) :=
      hb.reg (A p) (mem_univ _) p.1
    have hI : AnalyticAt ℝ pickPair (p, A p) := by
      apply ContinuousLinearMap.analyticAt
    have hD : AnalyticAt ℝ D (p, A p) := by
      apply ContinuousLinearMap.analyticAt
    have hF : AnalyticAt ℝ F (p, A p) :=
      (hB.comp hI).sub hD
    have hF0 : F (p, A p) = 0 := by
      change b (A p) p.1 - (p.2 - p.1) = 0
      exact sub_eq_zero.mpr (hA p)
    have hd : deriv (fun a => F (p, a)) (A p) ≠ 0 := by
      change deriv (fun a => b a p.1 - (p.2 - p.1)) (A p) ≠ 0
      have hn := (hb.positive (A p) (mem_univ _) p.1).ne'
      have hd' := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
      rw [(hd'.sub_const (p.2 - p.1)).deriv]
      exact hn
    obtain ⟨s, t, g, ho, hp, _, _, _, hg, hgt, he⟩ :=
      hF.exists_analyticOnNhd_implicit_scalar hF0 hd
    apply (hg p hp).congr
    filter_upwards [ho.mem_nhds hp] with q hq
    have hz := (he q hq (g q) (hgt q hq)).2 rfl
    change b (g q) q.1 - (q.2 - q.1) = 0 at hz
    exact hinj q.1 ((sub_eq_zero.mp hz).trans (hA q).symm)
  refine ⟨A, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    apply (han p).contDiffAt
  · intro a x
    apply hinj x
    change b (A (x, Y (b a) x)) x = b a x
    exact (hA (x, Y (b a) x)).trans (by simp [Y])

private lemma field_vertical {F : ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun t => F (x, t)) (fderiv ℝ F (x, y) (0, 1)) y := by
  have hx : HasDerivAt (fun _ : ℝ => x) 0 y := by
    apply hasDerivAt_const
  have hpath : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    hx.prodMk (hasDerivAt_id' y)
  exact (hF (x, y)).hasFDerivAt.comp_hasDerivAt y hpath

private lemma field_slope
    (hb : Branch μ T c V H W univ b)
    (hs : ∀ x, Function.Surjective (fun a => b a x)) :
    ∃ P : ℝ × ℝ → ℝ, ContDiff ℝ 1 P ∧
      ∀ a x, deriv (Y (b a)) x = P (x, Y (b a) x) := by
  obtain ⟨A, hA, hlabel⟩ := field_label hb hs
  let B : ℝ × ℝ → ℝ := fun z => Y (b z.1) z.2
  have hc : ContDiff ℝ 2 (fun z : ℝ × ℝ => b z.1 z.2) := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨a, x⟩
    apply (hb.reg a (mem_univ a) x).contDiffAt
  have hB : ContDiff ℝ 2 B := contDiff_snd.add hc
  have hD : ContDiff ℝ 1 (fderiv ℝ B) :=
    hB.fderiv_right (by norm_num)
  have hcomp : ContDiff ℝ 1 (fun z : ℝ × ℝ => (A z, z.1)) :=
    hA.prodMk contDiff_fst
  refine ⟨fun z => fderiv ℝ B (A z, z.1) (0, 1),
    (hD.comp hcomp).clm_apply contDiff_const, ?_⟩
  intro a x
  change deriv (Y (b a)) x =
    fderiv ℝ B (A (x, Y (b a) x), x) (0, 1)
  rw [hlabel a x]
  exact (field_vertical (hB.differentiable (by norm_num)) a x).deriv

private lemma field_y_diff {v : ℝ → ℝ}
    (he : Extremal μ T c V H W v) :
    Differentiable ℝ (Y v) := by
  exact differentiable_id.add (he.smooth.differentiable (by norm_num))

private lemma field_periodic {P : ℝ × ℝ → ℝ}
    (hb : Branch μ T c V H W univ b)
    (hs : ∀ x, Function.Surjective (fun a => b a x))
    (hfit : ∀ a x, deriv (Y (b a)) x = P (x, Y (b a) x)) :
    ∀ x y, P (x + T, y + T) = P (x, y) := by
  intro x y
  obtain ⟨a, rfl⟩ := field_hits hs x y
  have he := hb.solves a (mem_univ a)
  have hd := field_y_diff he
  have hshift (t : ℝ) : Y (b a) (t + T) = Y (b a) t + T := by
    unfold Y
    rw [he.loop.1 t]
    ring
  have hcomp (g : ℝ → ℝ) (hg : HasDerivAt g 1 x) :
      HasDerivAt (Y (b a) ∘ g) (deriv (Y (b a)) (g x) * 1) x := by
    exact (hd (g x)).hasDerivAt.comp x hg
  have hleft := hcomp (fun t => t + T) ((hasDerivAt_id' x).add_const T)
  change HasDerivAt (fun t => Y (b a) (t + T))
    (deriv (Y (b a)) (x + T) * 1) x at hleft
  have heq : (fun t => Y (b a) (t + T)) = (fun t => Y (b a) t + T) :=
    funext hshift
  rw [heq, mul_one] at hleft
  have hder := hleft.unique ((hd x).hasDerivAt.add_const T)
  rw [← hshift x, ← hfit a (x + T), ← hfit a x]
  exact hder

private lemma field_coords (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) = v := by
    ext <;> simp
  simpa only [map_add, map_smul, smul_eq_mul] using congrArg L hv.symm

private lemma field_potential_diff (hr : Regular μ T V H W) :
    Differentiable ℝ (fun z : ℝ × ℝ => U μ V H W z.1 z.2) := by
  have hV : Differentiable ℝ V := fun x => (hr.hV x).differentiableAt
  have hH : Differentiable ℝ H := fun x => (hr.hH x).differentiableAt
  have hW : Differentiable ℝ W := fun x => (hr.hW x).differentiableAt
  unfold U
  fun_prop

private lemma field_pde {P : ℝ × ℝ → ℝ}
    (hb : Branch μ T c V H W univ b)
    (hs : ∀ x, Function.Surjective (fun a => b a x))
    (hp : Differentiable ℝ P)
    (hfit : ∀ a x, deriv (Y (b a)) x = P (x, Y (b a) x))
    (hu : Differentiable ℝ (fun z : ℝ × ℝ => U μ V H W z.1 z.2))
    (z : ℝ × ℝ) :
    fderiv ℝ P z (1, 0) + P z * fderiv ℝ P z (0, 1) =
      fderiv ℝ (fun w : ℝ × ℝ => U μ V H W w.1 w.2) z (0, 1) := by
  rcases z with ⟨x, y⟩
  obtain ⟨a, rfl⟩ := field_hits hs x y
  have he := hb.solves a (mem_univ a)
  have hY := field_y_diff he
  have hpath : HasDerivAt (fun t => (t, Y (b a) t))
      (1, deriv (Y (b a)) x) x :=
    (hasDerivAt_id' x).prodMk (hY x).hasDerivAt
  have hchain : HasDerivAt (fun t => P (t, Y (b a) t))
      (fderiv ℝ P (x, Y (b a) x) (1, deriv (Y (b a)) x)) x :=
    (hp (x, Y (b a) x)).hasFDerivAt.comp_hasDerivAt x hpath
  have heq : (fun t => P (t, Y (b a) t)) = deriv (Y (b a)) :=
    funext fun t => (hfit a t).symm
  rw [heq] at hchain
  have hu' : deriv (U μ V H W x) (Y (b a) x) =
      fderiv ℝ (fun w : ℝ × ℝ => U μ V H W w.1 w.2)
        (x, Y (b a) x) (0, 1) :=
    (field_vertical hu x (Y (b a) x)).deriv
  have hc := (hchain.unique (he.equation x)).trans hu'
  rw [field_coords _ (1, deriv (Y (b a)) x)] at hc
  simpa only [one_mul, hfit a x] using hc

private lemma field_q_diff {u P : ℝ × ℝ → ℝ}
    (hu : Differentiable ℝ u) (hp : Differentiable ℝ P) :
    Differentiable ℝ (fun w => u w - P w * P w / 2) := by
  simp only [div_eq_mul_inv]
  refine hu.sub ((hp.mul hp).mul ?_)
  apply differentiable_const

private lemma field_mixed {u P : ℝ × ℝ → ℝ}
    (hu : Differentiable ℝ u) (hp : Differentiable ℝ P)
    (he : ∀ z, fderiv ℝ P z (1, 0) + P z * fderiv ℝ P z (0, 1) =
      fderiv ℝ u z (0, 1)) :
    ∀ z, fderiv ℝ (fun w => u w - P w * P w / 2) z (0, 1) =
      fderiv ℝ P z (1, 0) := by
  let Q : ℝ × ℝ → ℝ := fun w => u w - P w * P w / 2
  have hq : Differentiable ℝ Q := field_q_diff hu hp
  rintro ⟨x, y⟩
  have hd := field_vertical hp x y
  have hc := (field_vertical hq x y).unique
    ((field_vertical hu x y).sub ((hd.mul hd).div_const (2 : ℝ)))
  change fderiv ℝ Q (x, y) (0, 1) = fderiv ℝ P (x, y) (1, 0)
  rw [hc, ← he (x, y)]
  ring

private lemma field_poincare
    (ω : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (hd : Differentiable ℝ ω)
    (hs : ∀ z v w, fderiv ℝ ω z v w = fderiv ℝ ω z w v) :
    ∃ G : ℝ × ℝ → ℝ, ∀ z, HasFDerivAt G (ω z) z := by
  have hc : Convex ℝ (univ : Set (ℝ × ℝ)) := convex_univ
  suffices h : ∃ G : ℝ × ℝ → ℝ, ∀ z ∈ (univ : Set (ℝ × ℝ)),
      HasFDerivAt G (ω z) z by
    obtain ⟨G, hG⟩ := h
    exact ⟨G, fun z => hG z (mem_univ z)⟩
  apply hc.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
  · first
    | exact hd.differentiableOn
    | exact fun z _ => hd z
  · intros
    apply hs

private lemma field_primitive {Q P : ℝ × ℝ → ℝ}
    (hq : Differentiable ℝ Q) (hp : Differentiable ℝ P)
    (hxy : ∀ z, fderiv ℝ Q z (0, 1) = fderiv ℝ P z (1, 0)) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 1 G ∧
      ∀ z v : ℝ × ℝ, fderiv ℝ G z v = Q z * v.1 + P z * v.2 := by
  let L : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let R : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let ω : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun z => L (Q z) + R (P z)
  have hω (z : ℝ × ℝ) : HasFDerivAt ω
      (L.comp (fderiv ℝ Q z) + R.comp (fderiv ℝ P z)) z :=
    (L.hasFDerivAt.comp z (hq z).hasFDerivAt).add
      (R.hasFDerivAt.comp z (hp z).hasFDerivAt)
  have hd : Differentiable ℝ ω := fun z => (hω z).differentiableAt
  have hval (z v w : ℝ × ℝ) :
      fderiv ℝ ω z v w =
        fderiv ℝ Q z v * w.1 + fderiv ℝ P z v * w.2 := by
    rw [(hω z).fderiv]
    rfl
  have hsym (z v w : ℝ × ℝ) :
      fderiv ℝ ω z v w = fderiv ℝ ω z w v := by
    rw [hval, hval,
      field_coords (fderiv ℝ Q z) v,
      field_coords (fderiv ℝ P z) v,
      field_coords (fderiv ℝ Q z) w,
      field_coords (fderiv ℝ P z) w,
      hxy z]
    ring
  obtain ⟨G, hG⟩ := field_poincare ω hd hsym
  have hG' : fderiv ℝ G = ω := funext fun z => (hG z).fderiv
  refine ⟨G, ?_, ?_⟩
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun z => (hG z).differentiableAt, ?_⟩
    rw [hG']
    exact hd.continuous
  · intro z v
    rw [hG']
    rfl

theorem proveFieldGap : FieldGap := by
  intro μ T c V H W b hr hb hs
  obtain ⟨P, hP, hfit⟩ := field_slope hb hs
  let u : ℝ × ℝ → ℝ := fun z => U μ V H W z.1 z.2
  let Q : ℝ × ℝ → ℝ := fun z => u z - P z * P z / 2
  have hu : Differentiable ℝ u := field_potential_diff hr
  have hp : Differentiable ℝ P := hP.differentiable (by norm_num)
  have hq : Differentiable ℝ Q := field_q_diff hu hp
  have he : ∀ z, fderiv ℝ P z (1, 0) + P z * fderiv ℝ P z (0, 1) =
      fderiv ℝ u z (0, 1) :=
    field_pde hb hs hp hfit hu
  have hxy : ∀ z, fderiv ℝ Q z (0, 1) = fderiv ℝ P z (1, 0) :=
    field_mixed hu hp he
  obtain ⟨G, hG, hgrad⟩ := field_primitive hq hp hxy
  refine ⟨fun x y => P (x, y), G, ⟨hG, ?_, ?_⟩, hfit⟩
  · exact field_periodic hb hs hfit
  · intro x y t p
    simpa only [Q, u, pow_two] using hgrad (x, y) (t, p)

end PrimePeriod.Rigidity

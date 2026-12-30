-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PrimePeriod.Anchor
public import PrimePeriod.Telescope
public import PrimePeriod.Inverse
public import PrimePeriod.Variations
@[expose] public section
noncomputable section
open Set Filter Topology Finset

namespace PrimePeriod
variable {L : Edge} {μ R : ℝ} {U : Set ℝ}

theorem stationary_chain (C : Chart L μ U R) {p q : ℕ} {y t s b : ℝ}
    (hclose : (q : ℝ) * t = p * (2 * Real.pi)) (hg : Good C t s b)
    (ha : change C.a μ y t s b = 0) :
    Anchored L μ q y t s (chain C.a μ y t s (fun _ ↦ b)) := by
  obtain ⟨ht, hr, hne⟩ := hg
  constructor
  · simpa [chain,phase] using ha
  constructor
  · unfold chain phase
    rw [hclose, show change C.a μ (y + (p : ℝ) * (2*Real.pi)) t s = change C.a μ y t s from (change_periodic C ht s).nat_mul p y,ha]
  intro j hj hjq
  let v := fun x : ℝ ↦ Function.update (fun _ : ℕ ↦ b) j x
  have hv (i : ℕ) : DifferentiableAt ℝ (fun x ↦ v x i) b := by
    by_cases h : i = j
    · subst i
      simp only [v, Function.update_self]
      exact differentiableAt_id
    · simp only [v, Function.update_of_ne h]
      exact differentiableAt_const _
  have hvb (i : ℕ) : v b i = b := by simp [v,Function.update_apply]
  let d := fun i x ↦ v x (i+1) - v x i
  let w := fun i x ↦ C.K (phase y t i + v x i) (d i x) (amp μ s (v x i)) t
  let g := change C.a μ (phase y t j) t s
  have hg' : AnalyticAt ℝ g b :=
    change_analytic C (y := fun _ ↦ phase y t j) (t := fun _ ↦ t) (s := fun _ ↦ s)
      (b := id) analyticAt_const analyticAt_const analyticAt_const analyticAt_id ht hr
  let u := chain C.a μ y t s (fun _ ↦ b)
  let f := fun a ↦ action L μ q y t s (Function.update u j a)
  refine stationary_of_square_sum (q := q) (f := f) hg' (hne _) d w ?_ ?_ ?_
  · exact fun i _ ↦ ⟨(hv (i+1)).sub (hv i), by simp [d,hvb]⟩
  · exact fun i _ ↦ weight_regular C ht y hr j i
  have hsmall : ∀ᶠ x in 𝓝 b, ∀ i ∈ range q,
      |v x (i+1) - v x i| < R ∧ |amp μ s (v x i)| < R := by
    apply (range q).eventually_all.mpr
    intro i _
    have hdc := ((hv (i+1)).continuousAt.sub (hv i).continuousAt).abs
    have hac : ContinuousAt (fun x ↦ |amp μ s (v x i)|) b := by
      unfold amp
      exact (continuousAt_const.mul (continuousAt_const.mul (hv i).continuousAt).rexp).abs
    exact (hdc.eventually (gt_mem_nhds (by simpa [hvb] using C.pos))).and
      (hac.eventually (gt_mem_nhds (by simpa [hvb] using hr)))
  filter_upwards [hsmall] with x hx
  have hends : v x q = v x 0 := by
    simp only [v, Function.update_of_ne (ne_of_gt hjq), Function.update_of_ne (ne_of_lt hj)]
  have heq : Function.update u j (g x) = chain C.a μ y t s (v x) := by
    funext i
    by_cases h : i = j
    · subst i; simp [chain,g,v]
    · simp [u,chain,v,Function.update_of_ne h]
  unfold f
  rw [heq]
  exact chart_telescope C ht hclose y s _ hends hx

theorem HasAnchor.vanishes {t y r : ℝ} (h : HasAnchor L μ t y r) {p q : ℕ}
    (hclose : (q : ℝ) * t = p * (2 * Real.pi)) :
    Vanishes L μ q y t r := by
  obtain ⟨V,D,C,b,ht,h0,hb⟩ := h
  refine ⟨fun s ↦ chain C.a μ y t s (fun _ ↦ b s), ⟨?_,?_,?_⟩,?_⟩
  · intro i; simp [chain,change_zero C ht,h0]
  · intro i s hs
    obtain ⟨han,_,hg⟩ := hb s (abs_lt.mpr hs)
    exact change_analytic C (y := fun _ ↦ phase y t i) (t := fun _ ↦ t) (s := id)
      (b := b) analyticAt_const analyticAt_const analyticAt_id han ht hg.2.1
  · intro s hs
    exact stationary_chain C hclose (hb s hs).2.2 (hb s hs).2.1
  · intro s hs
    rw [chart_telescope C ht hclose y s _ rfl
      (fun _ _ ↦ ⟨by simpa only [sub_self,abs_zero] using C.pos, (hb s hs).2.2.2.1⟩)]
    simp

theorem normal_implies_vanishing {I : Set ℝ} (h : NormalForm L μ I) :
    UniformVanishing L μ I := by
  intro J hJI hJ
  have hl : ∀ t ∈ J, ∀ y : ℝ, ∃ r > 0,
      ∀ᶠ z : ℝ × ℝ in 𝓝 (t,y), HasAnchor L μ z.1 z.2 r := by
    intro t ht y
    obtain ⟨V,hV,D,⟨C⟩⟩ := h t (hJI ht)
    exact anchor_local C hV y
  have hm : ∀ t y a b, 0 < a → a ≤ b → HasAnchor L μ t y b → HasAnchor L μ t y a := by
    rintro t y a b _ hab ⟨V,D,C,g,ht,h0,hg⟩
    exact ⟨V,D,C,g,ht,h0,fun s hs ↦ hg s (hs.trans_le hab)⟩
  obtain ⟨r,hr,hu⟩ := phase_uniform hJ (HasAnchor L μ) (hasAnchor_periodic L μ) hm hl
  exact ⟨r,hr,fun t ht y _ _ _ _ hclose ↦ (hu t ht y).vanishes hclose⟩

end PrimePeriod

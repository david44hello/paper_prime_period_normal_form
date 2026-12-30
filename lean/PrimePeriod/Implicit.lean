module
-- Adapted from Google DeepMind formal-papers, commit 829bf655c57354b315b04986a4be2a6d4e7388a4,
-- PaperLib/Analysis/Calculus/AnalyticImplicit.lean. Apache 2.0, see licenses/LICENSE-PaperLib.
-- Modified to retain just the analytic implicit function theorem and its scalar specialization.
public import Mathlib
@[expose] public section
noncomputable section

open Filter Set Topology

/-! ### 1. Banach-Space Analytic Implicit Function Theorem -/

section BanachAnalyticImplicit

/-- Explicit continuous linear equivalence for the derivative of `(x, y) ↦ (x, f (x, y))`
when the partial derivative in the second variable is a continuous linear equivalence
`L : F ≃L[𝕜] G`. -/
private def implicitProdEquiv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : E × F →L[𝕜] G) (L : F ≃L[𝕜] G)
    (hL : D ∘L ContinuousLinearMap.inr 𝕜 E F = (L : F →L[𝕜] G)) :
    (E × F) ≃L[𝕜] (E × G) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst 𝕜 E F).prod D)
    ((ContinuousLinearMap.fst 𝕜 E G).prod
      ((L.symm : G →L[𝕜] F) ∘L
        (ContinuousLinearMap.snd 𝕜 E G -
          D ∘L ContinuousLinearMap.inl 𝕜 E F ∘L ContinuousLinearMap.fst 𝕜 E G)))
    (ContinuousLinearMap.ext fun q ↦ by
      rcases q with ⟨dx, dz⟩
      set w : F := L.symm (dz - D (dx, 0))
      have hsplit : (dx, w) = (dx, (0 : F)) + ((0 : E), w) := by ext <;> simp
      have h2 : D ((0 : E), w) = dz - D (dx, 0) := by
        have hL' := DFunLike.congr_fun hL w
        simpa [ContinuousLinearMap.inr_apply, w] using hL'
      have hD : D (dx, w) = dz := by
        rw [hsplit, map_add, h2, add_sub_cancel]
      ext
      · rfl
      · exact hD)
    (ContinuousLinearMap.ext fun p ↦ by
      rcases p with ⟨dx, dy⟩
      have hsplit : (dx, dy) = (dx, (0 : F)) + ((0 : E), dy) := by ext <;> simp
      have h2 : D ((0 : E), dy) = L dy := by
        simpa [ContinuousLinearMap.inr_apply] using DFunLike.congr_fun hL dy
      have hD : D (dx, dy) = D (dx, 0) + L dy := by
        rw [hsplit, map_add, h2]
      ext
      · rfl
      · simp [hD])

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Analytic Implicit Function Theorem on Banach spaces.**
Let $E, F, G$ be normed spaces over a nontrivially normed field $\mathbb{K}$ with $E$ and $F$
complete, and let $f \colon E \times F \to G$ be analytic at $(x_0, y_0)$ with
$f(x_0, y_0) = z_0$. If the partial Fréchet derivative of $y \mapsto f(x_0, y)$ at $y_0$ is a
continuous linear equivalence $L \colon F \simeq_L G$, then there exist open neighborhoods $U$ of
$x_0$ and $V$ of $y_0$ and a function $g \colon E \to F$ analytic on $U$ such that $g(x_0) = y_0$,
$g(U) \subseteq V$, and for all $(x, y) \in U \times V$, $f(x, y) = z_0 \iff y = g(x)$. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (L : F ≃L[𝕜] G) (hL : HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀) :
    ∃ (U : Set E) (V : Set F) (g : E → F),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  let D : E × F →L[𝕜] G := fderiv 𝕜 f (x₀, y₀)
  have hf_strict : HasStrictFDerivAt f D (x₀, y₀) := hf.hasStrictFDerivAt
  have hinr : HasStrictFDerivAt (fun y : F ↦ (x₀, y)) (ContinuousLinearMap.inr 𝕜 E F) y₀ :=
    (hasStrictFDerivAt_const x₀ y₀).prodMk (hasStrictFDerivAt_id y₀)
  have hcomp : HasFDerivAt (fun y ↦ f (x₀, y)) (D ∘L ContinuousLinearMap.inr 𝕜 E F) y₀ :=
    (hf_strict.comp y₀ hinr).hasFDerivAt
  have hD₂ : D ∘L ContinuousLinearMap.inr 𝕜 E F = (L : F →L[𝕜] G) := hcomp.unique hL
  let M : (E × F) ≃L[𝕜] (E × G) := implicitProdEquiv D L hD₂
  let Φ : E × F → E × G := fun p ↦ (p.1, f p)
  have hΦ_an : AnalyticAt 𝕜 Φ (x₀, y₀) := analyticAt_fst.prod hf
  have hΦ_strict : HasStrictFDerivAt Φ (M : E × F →L[𝕜] E × G) (x₀, y₀) :=
    hasStrictFDerivAt_fst.prodMk hf_strict
  let e : OpenPartialHomeomorph (E × F) (E × G) := hΦ_strict.toOpenPartialHomeomorph Φ
  have he_coe : (e : E × F → E × G) = Φ := hΦ_strict.toOpenPartialHomeomorph_coe
  have hsrc : (x₀, y₀) ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have he_self : e (x₀, y₀) = (x₀, z₀) := by simp [he_coe, Φ, hf0]
  have htgt : (x₀, z₀) ∈ e.target := he_self ▸ e.map_source hsrc
  have he_symm_self : e.symm (x₀, z₀) = (x₀, y₀) := by
    rw [← he_self]
    exact e.left_inv hsrc
  rcases hΦ_an with ⟨pΦ, hpΦ⟩
  have hpΦ1 : pΦ 1 = (continuousMultilinearCurryFin1 𝕜 (E × F) (E × G)).symm M := by
    have hfderiv : fderiv 𝕜 Φ (x₀, y₀) = (M : E × F →L[𝕜] E × G) :=
      hΦ_strict.hasFDerivAt.fderiv
    rw [hpΦ.fderiv_eq] at hfderiv
    exact (continuousMultilinearCurryFin1 𝕜 (E × F) (E × G)).eq_symm_apply.2 hfderiv
  have hsymm_an : AnalyticAt 𝕜 e.symm (x₀, z₀) := by
    rw [← he_self]
    exact (e.hasFPowerSeriesAt_symm hsrc hpΦ hpΦ1).analyticAt
  let W₀ : Set (E × G) := e.target ∩ {q | AnalyticAt 𝕜 e.symm q}
  have hW₀_open : IsOpen W₀ := e.open_target.inter (isOpen_analyticAt 𝕜 e.symm)
  have hx₀z₀_W₀ : (x₀, z₀) ∈ W₀ := ⟨htgt, hsymm_an⟩
  let U₁ : Set E := (fun x ↦ (x, z₀)) ⁻¹' W₀
  have hU₁_open : IsOpen U₁ := hW₀_open.preimage (continuous_id.prodMk continuous_const)
  have hx₀U₁ : x₀ ∈ U₁ := hx₀z₀_W₀
  obtain ⟨U₀, V, hU₀_open, hV_open, hx₀U₀, hy₀V, hUV_src⟩ :=
    isOpen_prod_iff.1 e.open_source x₀ y₀ hsrc
  let g : E → F := fun x ↦ (e.symm (x, z₀)).2
  have hg_an_pre : AnalyticOnNhd 𝕜 g (U₀ ∩ U₁) := by
    intro x hx
    have hsymm_x : AnalyticAt 𝕜 e.symm (x, z₀) := hx.2.2
    exact analyticAt_snd.comp (hsymm_x.comp₂ analyticAt_id analyticAt_const)
  have hg_x₀ : g x₀ = y₀ := by simp [g, he_symm_self]
  let U : Set E := (U₀ ∩ U₁) ∩ (g ⁻¹' V)
  have hU_open : IsOpen U :=
    hg_an_pre.continuousOn.isOpen_inter_preimage (hU₀_open.inter hU₁_open) hV_open
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀U₀, hx₀U₁⟩, by simpa [hg_x₀] using hy₀V⟩
  refine ⟨U, V, g, hU_open, hx₀U, hV_open, hy₀V, hg_x₀, hg_an_pre.mono inter_subset_left,
    fun x hx ↦ hx.2, fun x hx y hy ↦ ?_⟩
  have hxU₀ : x ∈ U₀ := hx.1.1
  have hxW₀ : (x, z₀) ∈ W₀ := hx.1.2
  constructor
  · intro hxy
    have hex : e (x, y) = (x, z₀) := by simp [he_coe, Φ, hxy]
    have hleft : e.symm (e (x, y)) = (x, y) := e.left_inv (hUV_src ⟨hxU₀, hy⟩)
    rw [hex] at hleft
    simpa [g] using congrArg Prod.snd hleft.symm
  · intro hyg
    subst hyg
    have hright : e (e.symm (x, z₀)) = (x, z₀) := e.right_inv hxW₀.1
    have hfst : (e.symm (x, z₀)).1 = x := by
      simpa [he_coe, Φ] using congrArg Prod.fst hright
    have hp : e.symm (x, z₀) = (x, g x) := Prod.ext hfst rfl
    rw [hp] at hright
    simpa [he_coe, Φ] using congrArg Prod.snd hright

omit [CompleteSpace E] in
private lemma hasFDerivAt_scalar_of_deriv_ne_zero
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀))
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0) :
    ∃ L : 𝕜 ≃L[𝕜] 𝕜, HasFDerivAt (fun y ↦ f (x₀, y)) (L : 𝕜 →L[𝕜] 𝕜) y₀ := by
  let L : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 _ hderiv)
  have hdiff : DifferentiableAt 𝕜 (fun y ↦ f (x₀, y)) y₀ :=
    hf.curry_right.differentiableAt
  exact ⟨L, hdiff.hasDerivAt.hasFDerivAt⟩

end BanachAnalyticImplicit
section ScalarAnalyticImplicit

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **One-dimensional scalar Analytic Implicit Function Theorem.**
If $f \colon E \times \mathbb{K} \to \mathbb{K}$ is analytic at $(x_0, y_0)$ with
$f(x_0, y_0) = z_0$ and nonvanishing partial derivative $\partial_y f(x_0, y_0) \neq 0$, then
there exist open neighborhoods $U$ of $x_0$ and $V$ of $y_0$ and a function $g \colon E \to
\mathbb{K}$ analytic on $U$ such that $g(x_0) = y_0$, $g(U) \subseteq V$, and
$f(x, y) = z_0 \iff y = g(x)$ on $U \times V$. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit_scalar
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ z₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0) :
    ∃ (U : Set E) (V : Set 𝕜) (g : E → 𝕜),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_scalar_of_deriv_ne_zero hf hderiv
  exact hf.exists_analyticOnNhd_implicit hf0 L hfd
end ScalarAnalyticImplicit

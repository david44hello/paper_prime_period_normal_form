-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Tests
public import PrimePeriod.Implicit

@[expose] public section

/-!
# Stationarity at the anchor through every tested order (§4.1)

For fixed step and cycle length we solve the interior gradient equation
jointly in phase and amplitude. Its derivative in the interior variables
is the negative weighted Dirichlet form. The analytic implicit function
theorem therefore applies even though the branches supplied by `Through`
are chosen separately at each phase.

* `exists_joint` constructs the locally unique analytic branch.
* `Joint.branch_anchor` evaluates the derivative in the cyclic anchor.
* `mixed_jets` justifies applying the phase derivative to a tested jet.
* `stationary_of_branch` works for any original branch at the given phase.
* `through_joint` returns the branch and the full jets together.
* `approached_full` and `prime_full` retain the given sequence and prime tests.

All use only the `Admissible` component of the theorem's data (`Data.base`).
-/

noncomputable section
namespace PrimePeriod.AnchorJets
open Set Filter Topology Finset

abbrev Interior (q : ℕ) := ↥(Set.Ioo (0 : ℕ) q)
abbrev W (q : ℕ) := Interior q → ℝ
abbrev Param := ℝ × ℝ

variable {q : ℕ} {L : Edge} {μ t y s : ℝ} {I : Set ℝ}

def path (u : W q) (i : ℕ) : ℝ := if h : i ∈ Set.Ioo (0 : ℕ) q then u ⟨i, h⟩ else 0
def restrictRow (q : ℕ) (u : ℕ → ℝ) : W q := fun i => u i.val

@[simp] theorem path_zero (i : ℕ) : path (0 : W q) i = 0 := by simp [path]
@[simp] theorem path_left (u : W q) : path u 0 = 0 := by simp [path]
@[simp] theorem path_right (u : W q) : path u q = 0 := by simp [path]
@[simp] theorem path_interior (u : W q) (i : Interior q) : path u i.val = u i := by
  simp only [path, dite_eq_left i.property]

def energy (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (p : Param × W q) : ℝ :=
  action L μ q p.1.1 t p.1.2 (path p.2)

def gradient (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (p : Param × W q) : W q →L[ℝ] ℝ :=
  fderiv ℝ (fun u => energy L μ q t (p.1, u)) p.2

section Directional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem line_deriv {A : E → F} {x v : E} {b : ℝ}
    (h : DifferentiableAt ℝ A (x + b • v)) :
    HasDerivAt (fun c : ℝ => A (x + c • v)) (fderiv ℝ A (x + b • v) v) b := by
  have hd : HasDerivAt (fun c : ℝ => x + c • v) v b := by
    simpa using ((hasDerivAt_id' b).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt b hd

theorem line_at_zero {A : E → F} {x : E} (h : DifferentiableAt ℝ A x) (v : E) :
    HasDerivAt (fun c : ℝ => A (x + c • v)) (fderiv ℝ A x v) 0 := by
  simpa only [zero_smul, add_zero] using
    (line_deriv (x := x) (v := v) (b := 0) (A := A) (by simpa using h))

theorem line_second {A : E → ℝ} {x : E} (h : AnalyticAt ℝ A x) (v : E) :
    iteratedDeriv 2 (fun c : ℝ => A (x + c • v)) 0 =
      fderiv ℝ (fderiv ℝ A) x v v := by
  have ht : Tendsto (fun c : ℝ => x + c • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun c : ℝ => x + c • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have he : deriv (fun c : ℝ => A (x + c • v)) =ᶠ[𝓝 0]
      (fun b => fderiv ℝ A (x + b • v) v) := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with b hb
    exact (line_deriv hb.differentiableAt).deriv
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa only [map_zero, add_zero] using
    ((line_at_zero h.fderiv.differentiableAt v).clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

theorem eval_analytic {A : E → F →L[ℝ] ℝ} {x : E} (h : AnalyticAt ℝ A x) (v : F) :
    AnalyticAt ℝ (fun z => A z v) x :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp h

theorem eval_deriv {A : E → F →L[ℝ] ℝ} {x : E} (h : DifferentiableAt ℝ A x)
    (v : F) (w : E) : fderiv ℝ (fun z => A z v) x w = fderiv ℝ A x w v := by
  rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

end Directional

/-! ## The second variation at zero amplitude -/

/-- The two tangent vectors in the phase and edge-increment variables. -/
def ex : Param := (1, 0)
def ed : Param := (0, 1)

theorem vector_split (a b : ℝ) : (a, b) = a • ex + b • ed := by
  simp [ex, ed, Prod.smul_mk, Prod.mk_add_mk]

theorem x_deriv {A : Param → ℝ} {x d : ℝ} (h : DifferentiableAt ℝ A (x,d)) :
    deriv (fun z => A (z,d)) x = fderiv ℝ A (x,d) ex := by
  have hdx : HasDerivAt (fun z => (z,d)) ex x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x d)
  exact (h.hasFDerivAt.comp_hasDerivAt x hdx).deriv

theorem d_deriv {A : Param → ℝ} {x d : ℝ} (h : DifferentiableAt ℝ A (x,d)) :
    deriv (fun z => A (x,z)) d = fderiv ℝ A (x,d) ed := by
  have hdx : HasDerivAt (fun z => (x,z)) ed d :=
    (hasDerivAt_const d x).prodMk (hasDerivAt_id' d)
  exact (h.hasFDerivAt.comp_hasDerivAt d hdx).deriv

theorem flat_axis {A : Param → ℝ} (ha : ∀ x, AnalyticAt ℝ A (x,0))
    (h0 : ∀ x, A (x,0) = 0) (hd : ∀ x, deriv (fun z => A (x,z)) 0 = 0) (x : ℝ) :
    fderiv ℝ A (x,0) = 0 := by
  have hx : fderiv ℝ A (x,0) ex = 0 := by
    rw [← x_deriv (ha x).differentiableAt]
    simp only [h0, deriv_const']
  have hy := (d_deriv (ha x).differentiableAt).symm.trans (hd x)
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  rw [vector_split a b, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]
  rfl

theorem flat_hessian {A : Param → ℝ} {x : ℝ} (ha : AnalyticAt ℝ A (x,0))
    (hz : ∀ z, fderiv ℝ A (z,0) = 0) (a b : ℝ) :
    iteratedDeriv 2 (fun c : ℝ => A (x + c * a, c * b)) 0 =
      b ^ 2 * iteratedDeriv 2 (fun c : ℝ => A (x,c)) 0 := by
  let B := fderiv ℝ (fderiv ℝ A) (x,0)
  have hx : B ex = 0 := by
    have h := line_at_zero ha.fderiv.differentiableAt ex
    have he : (fun c : ℝ => fderiv ℝ A ((x, (0 : ℝ)) + c • ex)) = fun _ => 0 := by
      funext c
      simp [ex, Prod.smul_mk, Prod.mk_add_mk, hz]
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  have hsym : B ed ex = 0 := by
    have h : IsSymmSndFDerivAt ℝ A (x,0) := ha.contDiffAt.isSymmSndFDerivAt_of_omega
    change B ed ex = 0
    exact (h ed ex).trans (by change B ex ed = 0; rw [hx]; rfl)
  have h1 : iteratedDeriv 2 (fun c : ℝ => A (x + c * a, c * b)) 0 = B (a,b) (a,b) := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, B] using line_second ha (a,b)
  have h2 : iteratedDeriv 2 (fun c : ℝ => A (x,c)) 0 = B ed ed := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, ed, B] using line_second ha ed
  rw [h1, h2, vector_split a b]
  simp only [map_add, map_smul, hx, smul_zero, zero_add]
  change a * (b * B ed ex) + b * (b * B ed ed) = _
  rw [hsym]
  ring

def edge0 (L : Edge) (t : ℝ) (z : Param) := L z.1 z.2 0 t

theorem edge0_an (hL : Admissible L I) (ht : t ∈ I) (x : ℝ) :
    AnalyticAt ℝ (edge0 L t) (x,0) :=
  (hL t ht x).1.comp_of_eq (f := fun z : Param => (z.1,z.2,0,t))
    (analyticAt_fst.prod (analyticAt_snd.prod (analyticAt_const.prod analyticAt_const))) rfl

theorem edge0_flat (hL : Admissible L I) (ht : t ∈ I) (x : ℝ) :
    fderiv ℝ (edge0 L t) (x,0) = 0 :=
  flat_axis (edge0_an hL ht) (fun z => (hL t ht z).2.2.1)
    (fun z => (hL t ht z).2.2.2.1) x

theorem path_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {u : E → W q} (hu : AnalyticAt ℝ u x) (i : ℕ) :
    AnalyticAt ℝ (fun z => path (u z) i) x := by
  by_cases hi : i ∈ Set.Ioo (0 : ℕ) q
  · simp only [path, dite_eq_left hi]
    let ev : W q →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨i, hi⟩ : Interior q)
    exact (ev.analyticAt _).comp hu
  · simp only [path, dite_eq_right hi]
    exact analyticAt_const

theorem energy_an (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    AnalyticAt ℝ (energy L μ q t) ((y,0),0) := by
  unfold energy action
  apply Finset.analyticAt_fun_sum
  intro i _
  let p : Param × W q := ((y,0),0)
  have hu : AnalyticAt ℝ (fun z : Param × W q => z.2) p := analyticAt_snd
  have hx : AnalyticAt ℝ (fun z : Param × W q => phase z.1.1 t i + path z.2 i) p :=
    ((analyticAt_fst.comp analyticAt_fst).add analyticAt_const).add (path_an hu i)
  have hd := (path_an hu (i+1)).sub (path_an hu i)
  have ha : AnalyticAt ℝ (fun z : Param × W q => amp μ z.1.2 (path z.2 i)) p :=
    (analyticAt_snd.comp analyticAt_fst).mul
      (analyticAt_const.mul (path_an hu i)).rexp
  exact (hL t ht (phase y t i)).1.comp_of_eq
    (hx.prod (hd.prod (ha.prod (analyticAt_const (v := t))))) (by simp [p, amp])

theorem gradient_eq {p : Param × W q} (h : AnalyticAt ℝ (energy L μ q t) p) :
    gradient L μ q t p = (fderiv ℝ (energy L μ q t) p).comp
      (ContinuousLinearMap.inr ℝ Param (W q)) :=
  (HasFDerivAt.comp (𝕜 := ℝ) (g := energy L μ q t) (f := fun u => (p.1,u))
    p.2 h.differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

theorem gradient_an {p : Param × W q} (h : AnalyticAt ℝ (energy L μ q t) p) :
    AnalyticAt ℝ (gradient L μ q t) p := by
  let c := (ContinuousLinearMap.compL ℝ (W q) (Param × W q) ℝ).flip
    (ContinuousLinearMap.inr ℝ Param (W q))
  have he : (fun z => c (fderiv ℝ (energy L μ q t) z)) =ᶠ[𝓝 p] gradient L μ q t :=
    h.eventually_analyticAt.mono fun _ hz => (gradient_eq hz).symm
  exact ((c.analyticAt _).comp h.fderiv).congr he

def jump (u : W q) (i : ℕ) : ℝ := path u (i+1) - path u i

def ray (L : Edge) (y t : ℝ) (u : W q) (i : ℕ) (b : ℝ) : ℝ :=
  edge0 L t (phase y t i + b * path u i, b * jump u i)

theorem energy_ray (L : Edge) (μ y t : ℝ) (u : W q) :
    (fun b : ℝ => energy L μ q t ((y,0), (0 : W q) + b • u)) =
      fun b => ∑ i ∈ range q, ray L y t u i b := by
  have he (b : ℝ) (i : ℕ) : path (b • u) i = b * path u i := by
    unfold path
    split <;> simp
  funext b
  simp only [zero_add, energy, action, he, amp, zero_mul, ray, edge0, jump, mul_sub]

theorem gradient_zero (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    gradient L μ q t ((y,0),0) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  have hv := line_at_zero (energy_an hL ht μ y q).curry_right.differentiableAt u
  change HasDerivAt (fun b : ℝ => energy L μ q t ((y,0), 0 + b • u))
    (gradient L μ q t ((y,0),0) u) 0 at hv
  rw [energy_ray] at hv
  have hi (i : ℕ) : HasDerivAt (ray L y t u i) 0 0 := by
    have h := line_at_zero (edge0_an hL ht (phase y t i)).differentiableAt
      (path u i, jump u i)
    simp [Prod.smul_mk, Prod.mk_add_mk, edge0_flat hL ht] at h
    exact h
  have h := HasDerivAt.fun_sum (u := range q) (A := ray L y t u) (A' := fun _ => 0)
    (fun i _ => hi i)
  simpa using hv.unique h

/-- The exact negative weighted Dirichlet form, including both endpoint edges. -/
theorem hessian_eq (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) (u : W q) :
    fderiv ℝ (fun v => gradient L μ q t ((y,0), v)) 0 u u =
      ∑ i ∈ range q, jump u i ^ 2 * iteratedDeriv 2
        (fun d => L (phase y t i) d 0 t) 0 := by
  have he := line_second (energy_an hL ht μ y q).curry_right u
  change iteratedDeriv 2 (fun b : ℝ => energy L μ q t ((y,0), 0 + b • u)) 0 = _ at he
  rw [← show iteratedDeriv 2 (fun b : ℝ => energy L μ q t ((y,0), 0 + b • u)) 0 =
      fderiv ℝ (fun v => gradient L μ q t ((y,0), v)) 0 u u from he, energy_ray]
  have hr (i : ℕ) : AnalyticAt ℝ (ray L y t u i) 0 := by
    exact (edge0_an hL ht (phase y t i)).comp_of_eq
      (f := fun b : ℝ => (phase y t i + b * path u i, b * jump u i))
      ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
        (analyticAt_id.mul analyticAt_const)) (by simp)
  rw [iteratedDeriv_fun_sum (f := ray L y t u) (fun i _ => (hr i).contDiffAt)]
  exact sum_congr rfl fun i _ => flat_hessian (edge0_an hL ht _) (edge0_flat hL ht) _ _

theorem hessian_bijective (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    Function.Bijective (fderiv ℝ (fun v => gradient L μ q t ((y,0), v)) 0) := by
  let B := fderiv ℝ (fun v => gradient L μ q t ((y,0), v)) 0
  have hinj : Function.Injective B.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    change B u = 0 at hu
    have he := hessian_eq hL ht μ y u
    change B u u = _ at he
    rw [hu] at he
    change (0 : ℝ) = _ at he
    have hz : ∀ i < q, path u (i+1) = path u i := by
      have hz := (Finset.sum_eq_zero_iff_of_nonpos (s := range q)
        (f := fun i => jump u i ^ 2 * iteratedDeriv 2 (fun d => L (phase y t i) d 0 t) 0)
        (fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hL t ht _).2.2.2.2.le)).mp he.symm
      intro i hi
      have hm := (mul_eq_zero.mp (hz i (mem_range.mpr hi))).resolve_right
        (hL t ht _).2.2.2.2.ne
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hm)
    have he0 (i : ℕ) (hi : i ≤ q) : path u i = 0 := by
      induction i with
      | zero => exact path_left u
      | succ i ih => exact (hz i hi).trans (ih (by omega))
    funext i
    exact (path_interior u i).symm.trans (he0 _ i.property.2.le)
  have hm : Module.finrank ℝ (W q) = Module.finrank ℝ (W q →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (W q →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (W q →L[ℝ] ℝ)).finrank_eq, Module.finrank_linearMap]
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hinj⟩

/-- A joint branch is local in both arguments. Uniqueness is only a germ
statement, enough to identify each of the separately tested branches. -/
structure Joint (L : Edge) (μ : ℝ) (q : ℕ) (t y : ℝ) (u : Param → W q) : Prop where
  an : AnalyticAt ℝ u (y,0)
  zero : u (y,0) = 0
  critical : ∀ᶠ x in 𝓝 ((y,0) : Param), gradient L μ q t (x, u x) = 0
  unique : ∀ᶠ x in 𝓝 ((y,0) : Param), ∀ᶠ p : Param × W q in 𝓝 (x,0),
    gradient L μ q t p = 0 → p.2 = u p.1

theorem exists_joint (hL : Admissible L I) (ht : t ∈ I) (μ y : ℝ) (q : ℕ) :
    ∃ u, Joint L μ q t y u := by
  let A := gradient L μ q t
  let B := fderiv ℝ (fun v => A ((y,0), v)) 0
  let e := (LinearEquiv.ofBijective B.toLinearMap
    (hessian_bijective hL ht μ y q)).toContinuousLinearEquiv
  have ha := gradient_an (energy_an hL ht μ y q)
  have he : HasFDerivAt (fun v => gradient L μ q t ((y,0), v))
      (e : W q →L[ℝ] (W q →L[ℝ] ℝ)) 0 :=
    ha.curry_right.differentiableAt.hasFDerivAt
  obtain ⟨U,V,u,hU,hx,hV,h0,hu,hau,huV,hs⟩ :=
    ha.exists_analyticOnNhd_implicit (gradient_zero hL ht μ y q) e he
  refine ⟨u, hau _ hx, hu, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hx] with x h
    exact (hs x h (u x) (huV x h)).mpr rfl
  · filter_upwards [hU.mem_nhds hx] with x h
    filter_upwards [(hU.prod hV).mem_nhds (show (x, (0 : W q)) ∈ U ×ˢ V from ⟨h, h0⟩)]
      with p hp
    exact (hs _ hp.1 _ hp.2).mp

/-! ## Link to the coordinate derivatives in `Anchored` -/

theorem action_congr {u v : ℕ → ℝ} (h : ∀ i ≤ q, u i = v i) :
    action L μ q y t s u = action L μ q y t s v := by
  apply Finset.sum_congr rfl
  intro i hi
  have hq := mem_range.mp hi
  rw [h i hq.le, h (i+1) hq]

theorem path_restrict {u : ℕ → ℝ} (h0 : u 0 = 0) (hq : u q = 0) (i : ℕ) (hi : i ≤ q) :
    path (restrictRow q u) i = u i := by
  unfold path
  split
  · rfl
  · next h =>
      simp only [Set.mem_Ioo] at h
      rcases (show i = 0 ∨ i = q by omega) with rfl | rfl
      · exact h0.symm
      · exact hq.symm

def direction (i : Interior q) : W q := Pi.single i 1

theorem energy_coordinate (μ y t s : ℝ) (L : Edge) (u : W q) (i : Interior q) (b : ℝ) :
    energy L μ q t ((y,s), u + (b - u i) • direction i) =
      action L μ q y t s (Function.update (path u) i.val b) := by
  apply action_congr
  intro j _
  by_cases h : j = i.val
  · subst j
    simp [direction]
  · rw [Function.update_of_ne h]
    unfold path
    split
    · next hj =>
        have hne : (⟨j,hj⟩ : Interior q) ≠ i := fun e => h (congrArg Subtype.val e)
        simp [direction, hne]
    · rfl

theorem coordinate_deriv {u : W q}
    (ha : AnalyticAt ℝ (energy L μ q t) ((y,s),u)) (i : Interior q) :
    HasDerivAt (fun b => action L μ q y t s (Function.update (path u) i.val b))
      (gradient L μ q t ((y,s),u) (direction i)) (u i) := by
  have h := line_at_zero ha.curry_right.differentiableAt (direction i)
  have hh := HasDerivAt.comp_sub_const (u i) (u i)
    (f := fun c => energy L μ q t ((y,s), u + c • direction i))
    (f' := gradient L μ q t ((y,s),u) (direction i)) (by rw [sub_self]; exact h)
  simp_rw [energy_coordinate] at hh
  exact hh

theorem gradient_of_anchored {v : ℕ → ℝ}
    (ha : AnalyticAt ℝ (energy L μ q t) ((y,s),restrictRow q v))
    (hv : Anchored L μ q y t s v) :
    gradient L μ q t ((y,s),restrictRow q v) = 0 := by
  let D := gradient L μ q t ((y,s),restrictRow q v)
  have hdir (i : Interior q) : D (direction i) = 0 := by
    have he : (fun b => action L μ q y t s (Function.update (path (restrictRow q v)) i.val b)) =
        fun b => action L μ q y t s (Function.update v i.val b) := by
      funext b
      apply action_congr
      intro j hj
      by_cases h : j = i.val
      · simp [h]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact path_restrict hv.1 hv.2.1 j hj
    have hd := coordinate_deriv ha i
    rw [he] at hd
    exact hd.unique (hv.2.2 i.val i.property.1 i.property.2)
  apply ContinuousLinearMap.ext
  intro w
  change D w = 0
  rw [← Finset.univ_sum_single w, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have he : Pi.single i (w i) = w i • direction i := by
    funext j
    by_cases h : j = i <;> simp [direction, h]
  rw [he, map_smul, hdir, smul_zero]

theorem anchored_of_gradient {u : W q}
    (ha : AnalyticAt ℝ (energy L μ q t) ((y,s),u))
    (hg : gradient L μ q t ((y,s),u) = 0) :
    Anchored L μ q y t s (path u) := by
  refine ⟨path_left u, path_right u, ?_⟩
  intro j hj hq
  let i : Interior q := ⟨j, hj, hq⟩
  have h := coordinate_deriv ha i
  rw [hg] at h
  rw [show path u j = u i from path_interior u i]
  exact h

/-! ## Envelope identity at the anchored vertex -/

/-- Indices zero and q are the same variable in the cyclic action. -/
def moveAnchor (q : ℕ) (v : ℕ → ℝ) (b : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = q then b else v i

def anchorPartial (L : Edge) (μ : ℝ) (q : ℕ) (y t s : ℝ) (v : ℕ → ℝ) : ℝ :=
  deriv (fun b => action L μ q y t s (moveAnchor q v b)) 0

def value (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (u : Param → W q) (x : Param) : ℝ :=
  energy L μ q t (x, u x)

def shiftCurve (μ y s b : ℝ) : Param := (y + b, amp μ s b)

@[simp] theorem shiftCurve_zero (μ y s : ℝ) : shiftCurve μ y s 0 = (y,s) := by
  simp [shiftCurve, amp]

theorem shiftCurve_deriv (μ y s : ℝ) :
    HasDerivAt (shiftCurve μ y s) (1, μ * s) 0 := by
  have h : HasDerivAt (fun b => amp μ s b) (μ * s) 0 := by
    simpa [amp, mul_comm] using (((hasDerivAt_id' (0 : ℝ)).const_mul μ).exp.const_mul s)
  exact ((hasDerivAt_id' (0 : ℝ)).const_add y).prodMk h

/-- The interior coordinates compensate for the common shift, so only the
two copies of the anchored coordinate change. -/
theorem shifted_energy (L : Edge) (μ y t s : ℝ) (v : W q) (b : ℝ) :
    energy L μ q t (shiftCurve μ y s b, v - b • (1 : W q)) =
      action L μ q y t s (moveAnchor q (path v) b) := by
  unfold energy shiftCurve
  dsimp only
  rw [shift_action]
  apply action_congr
  intro i hi
  by_cases h : i = 0 ∨ i = q
  · rcases h with rfl | rfl <;> simp [moveAnchor]
  · have hmem : i ∈ Set.Ioo (0 : ℕ) q := ⟨by omega, by omega⟩
    simp [moveAnchor, h, path, hmem]

theorem value_an {u : Param → W q} {x : Param} (hu : AnalyticAt ℝ u x)
    (he : AnalyticAt ℝ (energy L μ q t) (x,u x)) :
    AnalyticAt ℝ (value L μ q t u) x :=
  he.comp₂ (f := id) (g := u) analyticAt_id hu

/-- At a critical interior configuration the differential of the action
is insensitive to the interior part of the tangent vector. -/
theorem envelope {u : Param → W q} {x : Param} (hu : AnalyticAt ℝ u x)
    (he : AnalyticAt ℝ (energy L μ q t) (x,u x))
    (hg : gradient L μ q t (x,u x) = 0) (v : Param) (w : W q) :
    fderiv ℝ (energy L μ q t) (x,u x) (v,w) = fderiv ℝ (value L μ q t u) x v := by
  let D := fderiv ℝ (energy L μ q t) (x,u x)
  have hz (a : W q) : D (0,a) = 0 := by
    rw [gradient_eq he] at hg
    exact DFunLike.congr_fun hg a
  have hsplit (a : W q) : D (v,a) = D (v,0) := by
    rw [show (v,a) = (v,(0 : W q)) + (0,a) by simp, map_add, hz, add_zero]
  have hc : HasFDerivAt (value L μ q t u)
      (D.comp ((ContinuousLinearMap.id ℝ Param).prod (fderiv ℝ u x))) x :=
    HasFDerivAt.comp (g := energy L μ q t) (f := fun z => (z,u z)) x
      he.differentiableAt.hasFDerivAt ((hasFDerivAt_id x).prodMk hu.differentiableAt.hasFDerivAt)
  rw [hc.fderiv]
  exact (hsplit w).trans (hsplit _).symm

/-- The identity of §4.1, with an actual derivative in the anchor variable. -/
theorem anchor_identity {u : Param → W q} (hu : AnalyticAt ℝ u (y,s))
    (he : AnalyticAt ℝ (energy L μ q t) ((y,s),u (y,s)))
    (hg : gradient L μ q t ((y,s),u (y,s)) = 0) :
    HasDerivAt (fun b => action L μ q y t s (moveAnchor q (path (u (y,s))) b))
      (deriv (fun z => value L μ q t u (z,s)) y +
        μ * s * deriv (fun z => value L μ q t u (y,z)) s) 0 := by
  let c (b : ℝ) := (shiftCurve μ y s b, u (y,s) - b • (1 : W q))
  have hc : HasDerivAt c ((1, μ * s), -(1 : W q)) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (1 : W q)).const_sub (u (y,s))
    exact (shiftCurve_deriv μ y s).prodMk (by simpa only [one_smul] using h)
  have hc0 : c 0 = ((y,s),u (y,s)) := by simp [c]
  have ha : DifferentiableAt ℝ (energy L μ q t) (c 0) := hc0.symm ▸ he.differentiableAt
  have hd := ha.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [hc0, envelope hu he hg, vector_split 1 (μ * s), map_add, map_smul, map_smul,
    one_smul, smul_eq_mul] at hd
  rw [x_deriv (value_an hu he).differentiableAt, d_deriv (value_an hu he).differentiableAt]
  simpa only [Function.comp_def, c, shifted_energy] using hd

variable {u : Param → W q}

theorem Joint.regular (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I) :
    ∀ᶠ x in 𝓝 ((y,0) : Param), AnalyticAt ℝ u x ∧
      AnalyticAt ℝ (energy L μ q t) (x,u x) ∧ gradient L μ q t (x,u x) = 0 := by
  have hc : ContinuousAt (fun x => (x,u x)) ((y,0) : Param) :=
    continuousAt_id.prodMk h.an.continuousAt
  have he : AnalyticAt ℝ (energy L μ q t) ((y,0),u (y,0)) := by
    rw [h.zero]
    exact energy_an hL ht μ y q
  filter_upwards [h.an.eventually_analyticAt, hc.eventually he.eventually_analyticAt,
    h.critical] with x ha hb hg
  exact ⟨ha, hb, hg⟩

theorem Joint.anchor_identity (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I) :
    ∀ᶠ x in 𝓝 ((y,0) : Param), anchorPartial L μ q x.1 t x.2 (path (u x)) =
      deriv (fun z => value L μ q t u (z,x.2)) x.1 +
        μ * x.2 * deriv (fun z => value L μ q t u (x.1,z)) x.2 := by
  filter_upwards [h.regular hL ht] with x hx
  exact (AnchorJets.anchor_identity (y := x.1) (s := x.2) hx.1 hx.2.1 hx.2.2).deriv

/-! ## Passing the tests to the joint branch -/

theorem restrict_tendsto {r : ℝ} {v : ℝ → ℕ → ℝ} (hr : 0 < r)
    (hv : Branch L μ q y t r v) :
    Tendsto (fun b => restrictRow q (v b)) (𝓝 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (hv.2.1 i.val 0 ⟨neg_lt_zero.mpr hr,hr⟩).continuousAt.tendsto
  rw [hv.1] at h
  exact h

/-- Every tested branch is the implicit branch as a germ on the finite cycle.
No uniform lower bound on the radii supplied by `Through` is needed. -/
theorem branch_eq {r : ℝ} {v : ℝ → ℕ → ℝ} (hr : 0 < r)
    (hv : Branch L μ q y t r v) (hL : Admissible L I) (ht : t ∈ I)
    (hu : ∀ᶠ p : Param × W q in 𝓝 (((y,0) : Param),0),
      gradient L μ q t p = 0 → p.2 = u p.1) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i ≤ q, path (u (y,b)) i = v b i := by
  have hpair : Tendsto (fun b => (((y,b) : Param),restrictRow q (v b))) (𝓝 0)
      (𝓝 ((y,0),0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds (restrict_tendsto hr hv)
  filter_upwards [hpair.eventually hu,
    hpair.eventually (energy_an hL ht μ y q).eventually_analyticAt,
    Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with b hb he hb'
  have hanch := hv.2.2 b (abs_lt.mpr hb')
  have eq : restrictRow q (v b) = u (y,b) := hb (gradient_of_anchored he hanch)
  rw [← eq]
  exact path_restrict hanch.1 hanch.2.1

theorem Joint.value_test {n : ℕ} (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I)
    (test : Through L μ q t n) :
    ∀ᶠ z in 𝓝 y, ∀ j ≤ n, iteratedDeriv j (fun b => value L μ q t u (z,b)) 0 = 0 := by
  have hinc : Tendsto (fun z : ℝ => ((z,0) : Param)) (𝓝 y) (𝓝 (y,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hinc.eventually h.unique] with z hz
  obtain ⟨r, hr, v, hv, htest⟩ := test z
  have he : (fun b => value L μ q t u (z,b)) =ᶠ[𝓝 0]
      (fun b => action L μ q z t b (v b)) :=
    (branch_eq hr hv hL ht hz).mono fun _ h' => action_congr h'
  exact fun j hj => (he.iteratedDeriv_eq j).trans (htest j hj)

/-! ## Commuting the phase derivative with amplitude jets -/

def dx (A : Param → ℝ) (x : Param) := fderiv ℝ A x ex
def ds (A : Param → ℝ) (x : Param) := fderiv ℝ A x ed

variable {A : Param → ℝ}

theorem mixed (ha : AnalyticAt ℝ A (y,s)) : ds (dx A) (y,s) = dx (ds A) (y,s) := by
  have h : IsSymmSndFDerivAt ℝ A (y,s) := ha.contDiffAt.isSymmSndFDerivAt_of_omega
  exact (eval_deriv ha.fderiv.differentiableAt ex ed).trans
    ((h ed ex).trans (eval_deriv ha.fderiv.differentiableAt ed ex).symm)

theorem vertical {P : Param → Prop} (h : ∀ᶠ x in 𝓝 ((y,s) : Param), P x) :
    ∀ᶠ b in 𝓝 s, P (y,b) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem horizontal {P : Param → Prop} (h : ∀ᶠ x in 𝓝 ((y,s) : Param), P x) :
    ∀ᶠ z in 𝓝 y, P (z,s) :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h

theorem mixed_jets (ha : AnalyticAt ℝ A (y,s)) (n : ℕ) :
    iteratedDeriv n (fun b => dx A (y,b)) s =
      deriv (fun z => iteratedDeriv n (fun b => A (z,b)) s) y := by
  induction n generalizing A with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (x_deriv ha.differentiableAt).symm
  | succ n ih =>
    have hds : AnalyticAt ℝ (ds A) (y,s) := eval_analytic ha.fderiv ed
    have hswap : deriv (fun b => dx A (y,b)) =ᶠ[𝓝 s] fun b => dx (ds A) (y,b) := by
      filter_upwards [vertical ha.eventually_analyticAt] with b hb
      have hx : AnalyticAt ℝ (dx A) (y,b) := eval_analytic hb.fderiv ex
      exact (d_deriv hx.differentiableAt).trans (mixed hb)
    have hds' : (fun z => iteratedDeriv n (fun b => ds A (z,b)) s) =ᶠ[𝓝 y]
        (fun z => iteratedDeriv n (deriv (fun b => A (z,b))) s) := by
      filter_upwards [horizontal ha.eventually_analyticAt] with z hz
      have he : (fun b => ds A (z,b)) =ᶠ[𝓝 s] deriv (fun b => A (z,b)) :=
        (vertical hz.eventually_analyticAt).mono fun _ hb => (d_deriv hb.differentiableAt).symm
      exact he.iteratedDeriv_eq n
    simp only [iteratedDeriv_succ']
    exact (hswap.iteratedDeriv_eq n).trans ((ih hds).trans hds'.deriv_eq)

theorem phase_jet (ha : AnalyticAt ℝ A (y,0)) {j : ℕ}
    (hz : ∀ᶠ z in 𝓝 y, iteratedDeriv j (fun b => A (z,b)) 0 = 0) :
    iteratedDeriv j (fun b => deriv (fun z => A (z,b)) y) 0 = 0 := by
  have he : (fun b => deriv (fun z => A (z,b)) y) =ᶠ[𝓝 0] fun b => dx A (y,b) :=
    (vertical ha.eventually_analyticAt).mono fun _ hb => x_deriv hb.differentiableAt
  have hzero : (fun z => iteratedDeriv j (fun b => A (z,b)) 0) =ᶠ[𝓝 y] fun _ => 0 := hz
  rw [he.iteratedDeriv_eq, mixed_jets ha, hzero.deriv_eq, deriv_const']

theorem euler_jet {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0) {j : ℕ}
    (hz : iteratedDeriv j g 0 = 0) (μ : ℝ) :
    iteratedDeriv j (fun b => μ * b * deriv g b) 0 = 0 := by
  have h : AnalyticAt ℝ (fun b : ℝ => μ * b) 0 := analyticAt_const.mul analyticAt_id
  rw [iteratedDeriv_fun_mul (f := fun b => μ * b) (g := deriv g)
    h.contDiffAt ha.deriv.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases hi' : i = 1
  · subst i
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel hij, hz, mul_zero]
  · have he : iteratedDeriv i (fun b : ℝ => μ * b) 0 = 0 := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero, ite_eq_right hi', mul_zero]
    rw [he, mul_zero, zero_mul]

theorem Joint.anchor_jet {n : ℕ} (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I)
    (test : Through L μ q t n) (j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun b => anchorPartial L μ q y t b (path (u (y,b)))) 0 = 0 := by
  let E := value L μ q t u
  have hE : AnalyticAt ℝ E (y,0) :=
    value_an h.an (h.regular hL ht).self_of_nhds.2.1
  have hz : ∀ᶠ z in 𝓝 y, iteratedDeriv j (fun b => E (z,b)) 0 = 0 :=
    (h.value_test hL ht test).mono fun _ he => he j hj
  have hphase : AnalyticAt ℝ (fun b => deriv (fun z => E (z,b)) y) 0 := by
    have hex : AnalyticAt ℝ (dx E) (y,0) := eval_analytic hE.fderiv ex
    exact hex.curry_right.congr ((vertical hE.eventually_analyticAt).mono
      fun _ hb => (x_deriv hb.differentiableAt).symm)
  have hscale : AnalyticAt ℝ (fun b => μ * b * deriv (fun c => E (y,c)) b) 0 :=
    (analyticAt_const.mul analyticAt_id).mul hE.curry_right.deriv
  have hid : (fun b => anchorPartial L μ q y t b (path (u (y,b)))) =ᶠ[𝓝 0]
      (fun b => deriv (fun z => E (z,b)) y + μ * b * deriv (fun c => E (y,c)) b) :=
    vertical (h.anchor_identity hL ht)
  rw [hid.iteratedDeriv_eq, iteratedDeriv_fun_add hphase.contDiffAt hscale.contDiffAt,
    phase_jet hE hz, euler_jet hE.curry_right hz.self_of_nhds, add_zero]

/-! ## Full stationary jets for the original `Branch` and `Through` -/

/-- The actual cyclic coordinate variation. The right endpoint belongs to
the coordinate zero, while the other coordinates have a single copy. -/
def vary (q : ℕ) (v : ℕ → ℝ) (i : ℕ) (b : ℝ) : ℕ → ℝ :=
  if i = 0 then moveAnchor q v b else Function.update v i b

def partialAt (L : Edge) (μ : ℝ) (q : ℕ) (y t s : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  deriv (fun b => action L μ q y t s (vary q v i b)) (v i)

/-- The partials exist on an amplitude neighborhood. Both the value and
all q stationary equations have zero jets at zero, through degree n. -/
structure StationaryJets (L : Edge) (μ : ℝ) (q : ℕ) (y t : ℝ)
    (v : ℝ → ℕ → ℝ) (n : ℕ) : Prop where
  value_analytic : AnalyticAt ℝ (fun b => action L μ q y t b (v b)) 0
  partial_analytic : ∀ i < q, AnalyticAt ℝ (fun b => partialAt L μ q y t b (v b) i) 0
  genuine : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i < q,
    HasDerivAt (fun w => action L μ q y t b (vary q (v b) i w))
      (partialAt L μ q y t b (v b) i) (v b i)
  value_zero : ∀ j ≤ n, iteratedDeriv j (fun b => action L μ q y t b (v b)) 0 = 0
  partial_zero : ∀ i < q, ∀ j ≤ n,
    iteratedDeriv j (fun b => partialAt L μ q y t b (v b) i) 0 = 0

theorem StationaryJets.mono {v : ℝ → ℕ → ℝ} {m n : ℕ}
    (h : StationaryJets L μ q y t v n) (hm : m ≤ n) : StationaryJets L μ q y t v m :=
  ⟨h.value_analytic, h.partial_analytic, h.genuine, fun j hj => h.value_zero j (hj.trans hm),
    fun i hi j hj => h.partial_zero i hi j (hj.trans hm)⟩

theorem move_congr {v w : ℕ → ℝ} (h : ∀ i ≤ q, v i = w i) :
    (fun c => action L μ q y t s (moveAnchor q v c)) =
    (fun c => action L μ q y t s (moveAnchor q w c)) := by
  funext c
  apply action_congr
  intro i hi
  simp only [moveAnchor, h i hi]

theorem Joint.branch_eq (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I)
    {r : ℝ} {v : ℝ → ℕ → ℝ} (hr : 0 < r) (hv : Branch L μ q y t r v) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i ≤ q, path (u (y,b)) i = v b i :=
  AnchorJets.branch_eq hr hv hL ht h.unique.self_of_nhds

/-- Envelope formula directly for any branch returned by the tests. -/
theorem Joint.branch_anchor (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I)
    {r : ℝ} {v : ℝ → ℕ → ℝ} (hr : 0 < r) (hv : Branch L μ q y t r v) :
    ∀ᶠ b in 𝓝 (0 : ℝ),
      HasDerivAt (fun w => action L μ q y t b (moveAnchor q (v b) w))
        (deriv (fun z => value L μ q t u (z,b)) y +
          μ * b * deriv (fun c => value L μ q t u (y,c)) b) (v b 0) := by
  filter_upwards [h.branch_eq hL ht hr hv, vertical (h.regular hL ht)] with b hb he
  have h0 : v b 0 = 0 := (hb 0 (Nat.zero_le _)).symm.trans (path_left _)
  rw [h0, ← move_congr (L := L) (μ := μ) (y := y) (t := t) (s := b) hb]
  exact AnchorJets.anchor_identity he.1 he.2.1 he.2.2

theorem interior_partial {v : ℕ → ℝ} (hv : Anchored L μ q y t s v)
    (i : ℕ) (hi : 0 < i) (hiq : i < q) :
    HasDerivAt (fun w => action L μ q y t s (vary q v i w)) 0 (v i) := by
  simp only [vary, ite_eq_right hi.ne']
  exact hv.2.2 i hi hiq

/-- Theorem 1.1, §4.1. This holds for *any* anchored branch through zero.
The branch in `Through` can depend on the phase, without any compatibility
assumption between its choices at different phases. -/
theorem stationary_of_branch {r : ℝ} {v : ℝ → ℕ → ℝ} {n : ℕ}
    (hL : Admissible L I) (ht : t ∈ I) (test : Through L μ q t n)
    (hr : 0 < r) (hv : Branch L μ q y t r v) : StationaryJets L μ q y t v n := by
  obtain ⟨u, hu⟩ := exists_joint hL ht μ y q
  have heq := hu.branch_eq hL ht hr hv
  have hanch : ∀ᶠ b in 𝓝 (0 : ℝ), Anchored L μ q y t b (v b) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with b hb
    exact hv.2.2 b (abs_lt.mpr hb)
  have hval : (fun b => action L μ q y t b (v b)) =ᶠ[𝓝 0]
      (fun b => value L μ q t u (y,b)) :=
    heq.mono fun _ hb => (action_congr hb).symm
  have hE := value_an hu.an (hu.regular hL ht).self_of_nhds.2.1
  have hinterior (i : ℕ) (hi : i < q) (hz : i ≠ 0) :
      (fun b => partialAt L μ q y t b (v b) i) =ᶠ[𝓝 0] fun _ => 0 :=
    hanch.mono fun _ ha => (interior_partial ha i (Nat.pos_of_ne_zero hz) hi).deriv
  constructor
  · exact hE.curry_right.congr hval.symm
  · intro i hi
    by_cases hz : i = 0
    · subst i
      let E := value L μ q t u
      have hx : AnalyticAt ℝ (fun b => dx E (y,b)) 0 :=
        (eval_analytic hE.fderiv ex).curry_right
      have hs : AnalyticAt ℝ (fun b => ds E (y,b)) 0 :=
        (eval_analytic hE.fderiv ed).curry_right
      have ha : AnalyticAt ℝ (fun b => dx E (y,b) + μ * b * ds E (y,b)) 0 :=
        hx.add ((analyticAt_const.mul analyticAt_id).mul hs)
      apply ha.congr
      filter_upwards [hu.branch_anchor hL ht hr hv, vertical hE.eventually_analyticAt]
        with b hb he
      rw [x_deriv he.differentiableAt, d_deriv he.differentiableAt] at hb
      exact hb.deriv.symm
    · exact analyticAt_const.congr (hinterior i hi hz).symm
  · filter_upwards [hu.branch_anchor hL ht hr hv, hanch] with b hb ha
    intro i hi
    by_cases hz : i = 0
    · subst i
      simp only [partialAt, vary, ite_true]
      exact hb.differentiableAt.hasDerivAt
    · exact (interior_partial ha i (Nat.pos_of_ne_zero hz) hi).differentiableAt.hasDerivAt
  · intro j hj
    exact (hval.iteratedDeriv_eq j).trans ((hu.value_test hL ht test).self_of_nhds j hj)
  · intro i hi j hj
    by_cases hz : i = 0
    · subst i
      have he : (fun b => partialAt L μ q y t b (v b) 0) =ᶠ[𝓝 0]
          (fun b => anchorPartial L μ q y t b (path (u (y,b)))) := by
        filter_upwards [heq, hanch] with b hb ha
        simp only [partialAt, vary, ite_true, ha.1, anchorPartial]
        rw [move_congr (L := L) (μ := μ) (y := y) (t := t) (s := b) hb]
      exact (he.iteratedDeriv_eq j).trans (hu.anchor_jet hL ht test j hj)
    · rw [(hinterior i hi hz).iteratedDeriv_eq j]
      simp

theorem Joint.branch (h : Joint L μ q t y u) (hL : Admissible L I) (ht : t ∈ I) :
    ∃ r > 0, Branch L μ q y t r (fun b => path (u (y,b))) := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (vertical (h.regular hL ht))
  refine ⟨r, hr, fun i => by simp [h.zero], ?_, ?_⟩
  · intro i b hb
    have h' := hball (y := b) (by simpa [Real.dist_eq, abs_lt] using hb)
    exact path_an h'.1.curry_right i
  · intro b hb
    have h' := hball (y := b) (by simpa [Real.dist_eq] using hb)
    exact anchored_of_gradient h'.2.1 h'.2.2

def FullTests (L : Edge) (μ : ℝ) (q : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ y, ∃ r > 0, ∃ v, Branch L μ q y t r v ∧ StationaryJets L μ q y t v n

/-- Simultaneous local joint analyticity, stationarity and value jets. -/
theorem through_joint {n : ℕ} (hL : Admissible L I) (ht : t ∈ I)
    (test : Through L μ q t n) (y : ℝ) :
    ∃ u, Joint L μ q t y u ∧ ∃ r > 0, Branch L μ q y t r (fun b => path (u (y,b))) ∧
      StationaryJets L μ q y t (fun b => path (u (y,b))) n := by
  obtain ⟨u, hu⟩ := exists_joint hL ht μ y q
  obtain ⟨r, hr, hb⟩ := hu.branch hL ht
  exact ⟨u, hu, r, hr, hb, stationary_of_branch hL ht test hr hb⟩

theorem through_full {n : ℕ} (hL : Admissible L I) (ht : t ∈ I)
    (test : Through L μ q t n) : FullTests L μ q t n := by
  intro y
  obtain ⟨r, hr, v, hv, _⟩ := test y
  exact ⟨r, hr, v, hv, stationary_of_branch hL ht test hr hv⟩

theorem FullTests.mono {m n : ℕ} (h : FullTests L μ q t n) (hm : m ≤ n) :
    FullTests L μ q t m := by
  intro y
  obtain ⟨r, hr, v, hv, hs⟩ := h y
  exact ⟨r, hr, v, hv, hs.mono hm⟩

theorem through_iff_full {n : ℕ} (hL : Admissible L I) (ht : t ∈ I) :
    Through L μ q t n ↔ FullTests L μ q t n := by
  refine ⟨through_full hL ht, ?_⟩
  intro h y
  obtain ⟨r, hr, v, hv, hs⟩ := h y
  exact ⟨r, hr, v, hv, hs.value_zero⟩

/-- Every fixed degree is eventually tested, with all stationarity equations
and the value equation on the original approximating sequence. -/
theorem approached_full (hL : Admissible L I) (h : Approached L μ I t) :
    ∃ (p q m : ℕ → ℕ) (M : ℝ), Tendsto q atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun i => step (p i) (q i)) atTop (𝓝 t) ∧
      (∀ i, 0 < q i ∧ Nat.Coprime (p i) (q i) ∧ step (p i) (q i) ∈ I ∧
        t < step (p i) (q i) ∧ (q i : ℝ) * (step (p i) (q i) - t) ≤ M) ∧
      (∀ᶠ i in atTop, FullTests L μ (q i) (step (p i) (q i)) (m i)) ∧
      ∀ k, ∀ᶠ i in atTop, FullTests L μ (q i) (step (p i) (q i)) k := by
  obtain ⟨p, q, m, M, hq, hm, ht, hs, test⟩ := h
  have hj : ∀ᶠ i in atTop, FullTests L μ (q i) (step (p i) (q i)) (m i) :=
    test.mono fun i hi => through_full hL (hs i).2.2.1 hi
  refine ⟨p, q, m, M, hq, hm, ht, hs, hj, fun k => ?_⟩
  filter_upwards [hj, hm.eventually (eventually_ge_atTop k)] with i hi hki
  exact hi.mono hki

/-- For an arbitrary unbounded family of tested primes the same full jets
hold through N q, and hence through any fixed order for all large tests. -/
theorem prime_full {N : ℕ → ℕ} {S : Set ℕ} (hL : Admissible L I)
    (h : PrimeTests L μ I S N) (k : ℕ) :
    ∀ᶠ q in atTop, q ∈ S → q.Prime → ∀ p : ℕ, p.Coprime q → step p q ∈ I →
      FullTests L μ q (step p q) (N q) ∧ FullTests L μ q (step p q) k := by
  filter_upwards [h.2.1 k, h.2.2] with q hn hq
  intro hmem hp p hcop ht
  have hj := through_full hL ht (hq hmem hp p hcop ht)
  exact ⟨hj, hj.mono (hn hmem hp)⟩

end PrimePeriod.AnchorJets

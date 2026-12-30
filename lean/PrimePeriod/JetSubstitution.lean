-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Divide
public import PrimePeriod.AnchorJets
public import PrimePeriod.Passage
public import PrimePeriod.ScaledLimits

@[expose] public section

/-!
# Taylor coefficients along analytic curves

Division in one coordinate splits off one power of the motion. The
remaining terms are multiplied by a series of zero constant coefficient,
so the coefficient recursion terminates without any convergence argument
for formal substitutions. We use this twice, first on velocity, then on
displacement. The latter use also interchanges the two Taylor extractions.
-/

noncomputable section
namespace PrimePeriod.JetScaled
open Filter Topology Finset Passage Passage.Taylor Passage.Substitution AnchorJets
open PowerSeries (coeff_mk)

def motion (u : ℝ → ℝ) : Motion := fun h => tcoef u (h+1)

theorem jet_eq {u : ℝ → ℝ} (h : u 0 = 0) : jet u = series (motion u) := by
  apply PowerSeries.ext
  intro j
  cases j with
  | zero =>
    change cf 0 _ = cf 0 _
    rw [cf0_series]
    simp [cf, jet, tcoef, h]
  | succ j =>
    change cf (j+1) _ = cf (j+1) _
    rw [cf_series]
    simp [motion, cf, jet]

theorem jet_congr {u v : ℝ → ℝ} (he : u =ᶠ[𝓝 0] v) : jet u = jet v :=
  congrArg PowerSeries.mk (funext (tcoef_congr he))

theorem jet_add {u v : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    jet (fun r => u r + v r) = jet u + jet v := by
  apply PowerSeries.ext
  intro j
  simp only [jet, coeff_mk, map_add, tcoef, iteratedDeriv_fun_add hu.contDiffAt hv.contDiffAt,
    add_div]

theorem coef_sub {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (j : ℕ) :
    tcoef (fun r => f r - g r) j = tcoef f j - tcoef g j := by
  simp only [tcoef, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem coef_div (f : ℝ → ℝ) (c : ℝ) (j : ℕ) :
    tcoef (fun r => f r / c) j = tcoef f j / c := by
  simp only [div_eq_mul_inv, tcoef, iteratedDeriv_mul_const_field]
  ring

theorem coef_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (j : ℕ) :
    tcoef (fun r => f r + g r) j = tcoef f j + tcoef g j := by
  simp only [tcoef, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem coef_shift {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (c : ℝ) (j : ℕ) :
    tcoef (fun x => x * g x + c) (j+1) = tcoef g j := by
  have hu : AnalyticAt ℝ (fun x => x * g x) 0 := analyticAt_id.mul hg
  rw [coef_add hu (analyticAt_const (v := c)),
    tcoef_mul (f := fun x => x) analyticAt_id hg]
  have hn : (1 : ℕ) ∈ range (j+1+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem 1 hn]
  · simp [tcoef, iteratedDeriv_const, Nat.factorial]
  · intro i _ hi
    simp [tcoef, iteratedDeriv_fun_id_zero, hi]

section Plug
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {f : ℝ × E → ℝ} {u : ℝ → ℝ}

/-- Expand the first coordinate while the remaining arguments follow a curve. -/
def columns (f : ℝ × E → ℝ) (g : ℝ → E) : Bi :=
  PowerSeries.mk fun a => jet (fun r => tcoef (fun x => f (x,g r)) a)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem columns_zero (f : ℝ × E → ℝ) (g : ℝ → E) :
    col 0 (columns f g) = jet (fun r => f (0,g r)) := by
  simp [columns, col, tcoef]

theorem columns_split (hf : AnalyticAt ℝ f (0,g 0)) (hg : AnalyticAt ℝ g 0) :
    ∃ k : ℝ × E → ℝ, AnalyticAt ℝ k (0,g 0) ∧
      (∀ᶠ z in 𝓝 ((0,g 0) : ℝ × E), f z = z.1 * k z + f (0,z.2)) ∧
      tail (columns f g) = columns k g := by
  have hd : AnalyticAt ℝ (fun z : ℝ × E => f z - f (0,z.2)) (0,g 0) :=
    hf.sub (hf.comp_of_eq (f := fun z : ℝ × E => (0,z.2))
      (analyticAt_const.prod analyticAt_snd) rfl)
  obtain ⟨k,hk,he⟩ := analyticAt_div_fst hd (Eventually.of_forall fun _ => sub_self _)
  have hh : ∀ᶠ z in 𝓝 ((0,g 0) : ℝ × E), f z = z.1 * k z + f (0,z.2) :=
    he.mono fun _ h => sub_eq_iff_eq_add.mp h
  refine ⟨k,hk,hh,?_⟩
  apply PowerSeries.ext
  intro j
  simp only [tail, columns, col, coeff_mk]
  apply jet_congr
  have hc := (continuousAt_const (y := (0 : ℝ))).prodMk hg.continuousAt
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hh),
    hc.eventually hk.eventually_analyticAt] with r hr ha
  have hx : (fun x => f (x,g r)) =ᶠ[𝓝 0] fun x => x * k (x,g r) + f (0,g r) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hr
  exact (tcoef_congr hx (j+1)).trans (coef_shift ha.curry_left _ _)

theorem plug_coeff (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hg : AnalyticAt ℝ g 0) (hf : AnalyticAt ℝ f (0,g 0)) (j : ℕ) :
    cf j (plug (motion u) (columns f g)) = cf j (jet (fun r => f (u r,g r))) := by
  induction j using Nat.strongRecOn generalizing f with
  | ind j ih =>
    obtain ⟨k,hk,hs,he⟩ := columns_split hf hg
    have hc : AnalyticAt ℝ (fun r => (u r,g r)) 0 := hu.prod hg
    have ht : Tendsto (fun r => (u r,g r)) (𝓝 0) (𝓝 (0,g 0)) := by
      simpa only [hz] using hc.continuousAt.tendsto
    have h1 : AnalyticAt ℝ (fun r => k (u r,g r)) 0 :=
      hk.comp_of_eq hc (by rw [hz])
    have h2 : AnalyticAt ℝ (fun r => f (0,g r)) 0 :=
      hf.comp (f := fun r => (0,g r)) (x := 0) (analyticAt_const.prod hg)
    have hmul : AnalyticAt ℝ (fun r => u r * k (u r,g r)) 0 := hu.mul h1
    have h3 : (fun r => f (u r,g r)) =ᶠ[𝓝 0]
        fun r => u r * k (u r,g r) + f (0,g r) := ht.eventually hs
    rw [plug_split, he, columns_zero, jet_congr h3, jet_add hmul h2,
      jet_mul hu h1, jet_eq hz, map_add, map_add]
    congr 1
    rw [cf, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun l hl => ?_
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hl
    cases hl' : l.1 with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m => exact congrArg (_ * ·) (ih l.2 (by omega) hk)

theorem plug_jet (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hg : AnalyticAt ℝ g 0) (hf : AnalyticAt ℝ f (0,g 0)) :
    plug (motion u) (columns f g) = jet (fun r => f (u r,g r)) :=
  PowerSeries.ext (plug_coeff hu hz hg hf)

end Plug

/-! ## Commuting coefficient extraction in two variables -/

theorem deriv_coef {f : Param → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f (x,0)) (c : ℕ) :
    deriv (fun u => tcoef (fun r => f (u,r)) c) x =
      tcoef (fun r => deriv (fun u => f (u,r)) x) c := by
  have he : (fun r => deriv (fun u => f (u,r)) x) =ᶠ[𝓝 0] fun r => dx f (x,r) :=
    (vertical hf.eventually_analyticAt).mono fun _ h => x_deriv h.differentiableAt
  rw [tcoef_congr he, tcoef, mixed_jets hf]
  simp only [tcoef, div_eq_mul_inv, deriv_mul_const_field]

theorem mixed_iter {f : Param → ℝ} (hf : AnalyticAt ℝ f (0,0)) (a c : ℕ) :
    iteratedDeriv a (fun u => tcoef (fun r => f (u,r)) c) 0 =
      tcoef (fun r => iteratedDeriv a (fun u => f (u,r)) 0) c := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    have hd : AnalyticAt ℝ (dx f) (0,0) := eval_analytic hf.fderiv ex
    have he : deriv (fun u => tcoef (fun r => f (u,r)) c) =ᶠ[𝓝 0]
        fun u => tcoef (fun r => dx f (u,r)) c := by
      filter_upwards [horizontal hf.eventually_analyticAt] with u hu
      rw [deriv_coef hu]
      exact tcoef_congr ((vertical hu.eventually_analyticAt).mono
        fun _ h => x_deriv h.differentiableAt) c
    simp only [iteratedDeriv_succ']
    rw [he.iteratedDeriv_eq, ih hd]
    apply tcoef_congr
    filter_upwards [vertical hf.eventually_analyticAt] with r hr
    have hh : (fun u => dx f (u,r)) =ᶠ[𝓝 0] deriv (fun u => f (u,r)) :=
      (horizontal hr.eventually_analyticAt).mono fun _ h => (x_deriv h.differentiableAt).symm
    exact hh.iteratedDeriv_eq a

theorem mixed_coef {f : Param → ℝ} (hf : AnalyticAt ℝ f (0,0)) (a c : ℕ) :
    tcoef (fun u => tcoef (fun r => f (u,r)) c) a =
      tcoef (fun r => tcoef (fun u => f (u,r)) a) c := by
  rw [tcoef, mixed_iter hf, ← coef_div]
  rfl

abbrev Tri := ℝ → ℝ → ℝ → ℝ
abbrev Point := Param × ℝ
def tri (F : Tri) (p : Point) := F p.1.1 p.2 p.1.2
def Regular (F : Tri) := AnalyticAt ℝ (tri F) ((0,0),0)

variable {F : Tri} {u v : ℝ → ℝ}

theorem inner_columns (hf : Regular F) (b : ℕ) :
    slice (edgeJet F) b =
      columns (fun z : Param => tcoef (fun w => F z.1 w z.2) b) id := by
  have hb := Taylor.analytic_coef (F := tri F) hf b
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [Passage.slice, edgeJet, columns, jet, coeff_mk, id_eq]
  exact mixed_coef hb a c

theorem outer_columns (hf : Regular F) (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    (PowerSeries.mk fun b => plug (motion u) (slice (edgeJet F) b)) =
      columns (fun z : ℝ × Param => F z.2.1 z.1 z.2.2) (fun r => (u r,r)) := by
  apply PowerSeries.ext
  intro b
  rw [PowerSeries.coeff_mk, inner_columns hf]
  conv_rhs => rw [columns, PowerSeries.coeff_mk]
  have h : AnalyticAt ℝ (fun z : Param => tcoef (fun w => F z.1 w z.2) b) (0,0) :=
    Taylor.analytic_coef (F := tri F) hf b
  exact plug_jet (g := id) (f := fun z : Param => tcoef (fun w => F z.1 w z.2) b)
    hu hz analyticAt_id h

/-- The actual trivariate edge evaluated on analytic curves has exactly
the formal series defined by Passage.raw, coefficient by coefficient. -/
theorem raw_jet (hf : Regular F) (hu : AnalyticAt ℝ u 0) (hz : u 0 = 0)
    (hv : AnalyticAt ℝ v 0) (hvz : v 0 = 0) :
    raw (edgeJet F) (motion u) (motion v) = jet (fun r => F (u r) (v r) r) := by
  have ha : AnalyticAt ℝ (fun z : ℝ × Param => F z.2.1 z.1 z.2.2) (0,u 0,0) :=
    (show AnalyticAt ℝ (tri F) ((0,0),0) from hf).comp_of_eq
      (f := fun z : ℝ × Param => (z.2,z.1))
      (analyticAt_snd.prod analyticAt_fst) (by simp [hz])
  rw [raw, outer_columns hf hu hz]
  exact plug_jet hv hvz (hu.prod analyticAt_id) ha

end PrimePeriod.JetScaled

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Rigidity
public import PrimePeriod.Integral

/-!
# From closed shooting to the two small branches

For Proposition 2.1, `Straight.chart` constructs the analytic change of variables.
`Straight.Closed.state` extends the shot from one period to all relative times.
`Straight.Closed.motion_limit` controls the translated position and its variation,
and `Straight.Closed.lift` uses the inverse chart to reparametrize that family.
The final step uses the equation and action identities from RigidityTransport.
-/

@[expose] public section

noncomputable section
namespace PrimePeriod.Rigidity
open Function Set Filter intervalIntegral PrimePeriod.Crossing
open scoped Topology NNReal Interval

namespace Straight
variable {A B C : ℝ → ℝ} {μ T : ℝ}

def dir (μ : ℝ) := if 0 < μ then (1 : ℝ) else -1

theorem dir_cases (μ : ℝ) : dir μ = 1 ∨ dir μ = -1 := by
  unfold dir
  split <;> simp

theorem orient_eq (μ x : ℝ) : orient μ x = dir μ * x := by
  unfold orient dir
  split <;> simp

def pull (μ : ℝ) (A : ℝ → ℝ) (x : ℝ) := A (dir μ * x)

theorem pull_an (ha : AnalyticOnNhd ℝ A univ) (μ x : ℝ) : AnalyticAt ℝ (pull μ A) x :=
  (ha _ trivial).comp (f := fun t => dir μ * t) (analyticAt_const.mul analyticAt_id)

theorem pull_per (ha : Periodic A T) (μ : ℝ) : Periodic (pull μ A) T := by
  intro x
  simpa only [comp_apply,orient_eq,pull] using orient_periodic ha μ x

theorem per_deriv (ha : Periodic A T) (hd : Differentiable ℝ A) : Periodic (deriv A) T := by
  intro x
  have h := (hd (x+T)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const T)
  simpa only [comp_def, ha _, mul_one] using h.deriv.symm

theorem per_bound (ht : 0 < T) (hp : Periodic A T) (hc : Continuous A) :
    ∃ K, ∀ x, ‖A x‖ ≤ K := by
  obtain ⟨x,hx⟩ := periodic_max ht (hp.comp (fun t => ‖t‖)) hc.norm
  exact ⟨_,hx⟩

def prim (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, g t

theorem prim_deriv (ha : Continuous A) (x : ℝ) : HasDerivAt (prim A) (A x) x :=
  integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

theorem prim_add (ha : Continuous A) (hp : Periodic A T) (x : ℝ) :
    prim A (x+T) = prim A x + prim A T := by
  have h := integral_add_adjacent_intervals (ha.intervalIntegrable (0:ℝ) x
    (μ := MeasureTheory.volume)) (ha.intervalIntegrable x (x+T))
  rw [hp.intervalIntegral_add_eq x 0,zero_add] at h
  exact h.symm

theorem prim_an (ha : ∀ x, AnalyticAt ℝ A x) (x : ℝ) : AnalyticAt ℝ (prim A) x := by
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => A p.2) (0,x) := (ha x).comp analyticAt_snd
  have hl := (PrimePeriod.analyticAt_integral_snd hg).comp
    (f := fun t : ℝ => ((0:ℝ),t)) (x := x) (analyticAt_const.prod analyticAt_id)
  apply ((analyticAt_const (v := prim A x)).add hl).congr
  filter_upwards with t
  change prim A x + (t-x) * (∫ s in (0:ℝ)..1, A (x + (t-x)*s)) = prim A t
  by_cases he : t = x
  · simp [he]
  have h : (t-x) * (∫ s in (0:ℝ)..1, A (x + (t-x)*s)) = ∫ s in x..t, A s := by
    have eq := integral_comp_mul_left (a := (0:ℝ)) (b := 1) (fun u => A (x+u))
      (sub_ne_zero.mpr he)
    simp only [mul_zero,mul_one,integral_comp_add_left,add_zero,add_sub_cancel,smul_eq_mul] at eq
    rw [eq,mul_inv_cancel_left₀ (sub_ne_zero.mpr he)]
  rw [h]
  exact integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- The periodic solution of the damped equation is determined by its forcing. -/
theorem damped_unique {F G : ℝ → ℝ} (ht : 0 < T) (hk : μ ≠ 0)
    (pf : Periodic F T) (pg : Periodic G T)
    (hf : ∀ x, HasDerivAt F (A x - μ * F x) x)
    (hg : ∀ x, HasDerivAt G (A x - μ * G x) x) : F = G := by
  apply sub_eq_zero.mp
  apply periodic_decay ht hk (f := F-G) (fun x => by simp only [Pi.sub_apply,pf x,pg x])
  intro x
  convert (hf x).sub (hg x) using 1
  simp only [Pi.sub_apply]
  ring

/-- Integrating factor solution with the initial constant fixed by periodicity. -/
theorem damped (ht : 0 < T) (hk : 0 < μ)
    (ha : ∀ x, AnalyticAt ℝ A x) (hp : Periodic A T) :
    ∃ F : ℝ → ℝ, Periodic F T ∧ (∀ x, HasDerivAt F (A x - μ * F x) x) ∧
      ∀ x, AnalyticAt ℝ F x := by
  let g := fun t => Real.exp (μ*t) * A t
  have hg (x) : AnalyticAt ℝ g x :=
    (analyticAt_const.mul analyticAt_id).rexp.mul (ha x)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let d := Real.exp (μ*T)
  have hd : d - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk ht)).ne'
  let c := prim g T / (d-1)
  have hshift (x) : prim g (x+T) + c = d * (prim g x + c) := by
    have hz (t) : HasDerivAt (fun u => prim g (u+T) - d * prim g u) 0 t := by
      have h := ((prim_deriv hc (t+T)).comp t ((hasDerivAt_id' t).add_const T)).fun_sub
        ((prim_deriv hc t).const_mul d)
      simpa only [comp_def,g,d,hp t,mul_add,Real.exp_add,mul_one,one_mul,mul_left_comm,
        mul_assoc,mul_comm,sub_self] using h
    have ht' := constant_of_dzero hz x 0
    have h0 : prim g 0 = 0 := by simp [prim]
    rw [zero_add,h0,mul_zero,sub_zero] at ht'
    have hct : c * (d-1) = prim g T := div_mul_cancel₀ _ hd
    linarith
  refine ⟨fun x => Real.exp (-(μ*x)) * (prim g x + c), ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rw [hshift,mul_add,neg_add,Real.exp_add]
    unfold d
    rw [Real.exp_neg (μ*T)]
    field_simp
  · intro x
    have h := (((hasDerivAt_id' x).const_mul μ).neg.exp).fun_mul ((prim_deriv hc x).add_const c)
    convert h using 1
    simp only [g,Pi.neg_apply,Real.exp_neg]
    field_simp
    ring
  · intro x
    exact (analyticAt_const.mul analyticAt_id).neg.rexp.mul ((prim_an hg x).add analyticAt_const)

/-- Normalize the primitive of the square root of the mass to degree one. -/
theorem scale (ht : 0 < T) (ha : ∀ x, AnalyticAt ℝ A x) (hp : Periodic A T)
    (hpos : ∀ x, 0 < A x) :
    ∃ (a : ℝ) (f : ℝ → ℝ), 0 < a ∧ a = (∫ t in (0:ℝ)..T, Real.sqrt (A t)) / T ∧
      f 0 = 0 ∧ (∀ x, f (x+T) = f x + T) ∧
      Bijective f ∧ (∀ x, HasDerivAt f (Real.sqrt (A x) / a) x) ∧
      (∀ x, AnalyticAt ℝ f x) ∧ (∀ y, AnalyticAt ℝ (invFun f) y) := by
  let g := fun x => Real.sqrt (A x)
  have hg (x) : AnalyticAt ℝ g x := by
    apply (((ha x).log (hpos x)).mul (analyticAt_const (v := (1/2:ℝ)))).rexp.congr
    filter_upwards with y
    simp only [g, Pi.mul_apply, comp_apply, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos y)]
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hgp : Periodic g T := fun x => congrArg Real.sqrt (hp x)
  have hgz : 0 < prim g T := intervalIntegral_pos_of_pos
    (hc.intervalIntegrable _ _) (fun x => Real.sqrt_pos.2 (hpos x)) ht
  let a := prim g T / T
  have hap : 0 < a := div_pos hgz ht
  let f := fun x => prim g x / a
  have hf (x) : AnalyticAt ℝ f x := (prim_an hg x).div_const
  have hd (x) : HasDerivAt f (g x / a) x := (prim_deriv hc x).div_const _
  have hdp (x) : 0 < deriv f x := (hd x).deriv.symm ▸ div_pos (Real.sqrt_pos.mpr (hpos x)) hap
  have hmon := strictMono_of_deriv_pos hdp
  have hshift (x) : f (x+T) = f x + T := by
    dsimp only [f,a]
    rw [prim_add hc hgp,add_div]
    field_simp
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hsur : Surjective f := by
    have hper : Periodic (fun x => f x - x) T := by
      intro x
      simp only [hshift,add_sub_add_right_eq_sub]
    obtain ⟨K,hK⟩ := per_bound ht hper (hfc.sub continuous_id')
    simp only [Real.norm_eq_abs,abs_le] at hK
    intro y
    have h0 : 0 ≤ K := by linarith [(hK 0).1,(hK 0).2]
    obtain ⟨x,_,he⟩ := intermediate_value_Icc (show y-K ≤ y+K by linarith)
      hfc.continuousOn (show y ∈ Icc _ _ from ⟨by linarith [(hK (y-K)).2],
        by linarith [(hK (y+K)).1]⟩)
    exact ⟨x,he⟩
  refine ⟨a,f,hap,rfl,by simp [f,prim],hshift,⟨hmon.injective,hsur⟩,hd,hf,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hsur y
  apply ((hf x).analyticAt_localInverse (hdp x).ne').congr
  filter_upwards [(hf x).hasStrictDerivAt.eventually_right_inverse (hdp x).ne'] with z hz
  exact hmon.injective (hz.trans (rightInverse_invFun hsur z).symm)

structure RegularChart (q : Chart A C B T μ) : Prop where
  af : ∀ x, AnalyticAt ℝ q.f x
  aF : ∀ x, AnalyticAt ℝ q.F x
  ag : ∀ y, AnalyticAt ℝ (invFun q.f) y
  mean : q.a = (∫ t in (0:ℝ)..T, Real.sqrt (A t)) / T

/-- The inverse coordinate g is analytic by the local inverse theorem at
each point, and g(y + T) = g(y) + T makes the pulled-back potentials periodic. -/
theorem chart (h : Data A C B T μ) : ∃ q : Chart A C B T μ, RegularChart q := by
  have ha := pull_an h.regA μ
  have hb := pull_an h.regB μ
  have hc := pull_an h.regC μ
  have pa := pull_per h.perA μ
  have pb := pull_per h.perB μ
  have pc := pull_per h.perC μ
  have hm := abs_pos.mpr h.exponent
  obtain ⟨a,f,ha0,hmean,h0,hs,hbij,hd,hf,hg⟩ :=
    scale h.period ha pa (fun x => h.positive _)
  obtain ⟨F,pF,dF,hF⟩ := damped h.period hm
    (A := fun t => pull μ A t * pull μ C t) (fun x => (ha x).mul (hc x))
    (fun x => by simp only [pa x,pc x])
  let g := invFun f
  have gf : LeftInverse g f := leftInverse_invFun hbij.1
  have fg : RightInverse g f := rightInverse_invFun hbij.2
  have gs (y) : g (y+T) = g y + T := by
    apply hbij.1
    rw [fg,hs,fg]
  let b := fun y => Real.exp (|μ| * (g y - y))
  have ab (y) : AnalyticAt ℝ b y :=
    (analyticAt_const.mul ((hg y).sub analyticAt_id)).rexp
  have bp : Periodic b T := by
    intro y
    simp only [b,gs,add_sub_add_right_eq_sub]
  let V := fun y => pull μ A (g y) / (2*a^2)
  let H := fun y => b y ^ 2 * (pull μ A (g y) * pull μ C (g y)^2 - pull μ B (g y)) / a^2
  let W := fun y => b y * deriv F (g y) / a^2
  have pd := per_deriv pF (fun t => (dF t).differentiableAt)
  have hr : Regular |μ| T V H W := by
    refine ⟨hm,h.period,fun y => ((ha _).comp (hg y)).div_const,?_,?_,?_,?_,?_⟩
    · intro y
      exact ((ab y).pow 2 |>.mul ((((ha _).comp (hg y)).mul
        (((hc _).comp (hg y)).pow 2)).sub ((hb _).comp (hg y)))).div_const
    · intro y
      exact ((ab y).mul ((hF _).deriv.comp (hg y))).div_const
    · intro y
      simp only [V,gs,pa _]
    · intro y
      simp only [H,gs,bp _,pa _,pb _,pc _]
    · intro y
      simp only [W,gs,bp _,pd _]
  refine ⟨⟨a,ha0,f,F,h0,hs,hbij,?_,pF,?_,V,H,W,?_,?_,?_,hr⟩,hf,hF,hg,?_⟩
  · intro x
    simpa only [orient_eq,pull] using hd x
  · intro x
    simpa only [orient_eq,pull] using dF x
  · intro x
    simp only [V,gf _,orient_eq,pull]
  · intro x
    simp only [H,b,gf _,orient_eq,pull]
  · intro x
    simp only [W,b,gf _]
  · have he := orient_integral (h.perA.comp Real.sqrt) μ
    simp only [comp_apply,orient_eq] at he
    simpa only [pull,he] using hmean

/-! The relative time coordinate runs from zero to T. At the cut we use
analytic continuation of the ODE on either side and local uniqueness. -/

abbrev State := ℝ × ℝ

/-- Each analytic germ solves the ODE on a full neighborhood once it solves
it on a half-interval. Local uniqueness then identifies the two germs. -/
theorem ode_germ {f g : ℝ → State} {v : ℝ → State → State}
    (hv : AnalyticAt ℝ (uncurry v) (0,f 0))
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (he : f 0 = g 0)
    (hf' : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (v t (f t)) t)
    (hg' : ∀ᶠ t in 𝓝[<] (0:ℝ), HasDerivAt g (v t (g t)) t) :
    f =ᶠ[𝓝 0] g := by
  have extend (u : ℝ → State) (hu : AnalyticAt ℝ u 0) (h0 : f 0 = u 0)
      (hd : ∃ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt u (v t (u t)) t) :
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (v t (u t)) t := by
    have ha : AnalyticAt ℝ (fun t => v t (u t)) 0 := by
      rw [h0] at hv
      exact hv.comp (f := fun t => (t,u t)) (analyticAt_id.prod hu)
    have heq := (hu.deriv.frequently_eq_iff_eventually_eq ha).mp
      (hd.mono fun t ht => ht.deriv)
    filter_upwards [hu.eventually_analyticAt,heq] with t ht he'
    rw [← he']
    exact ht.differentiableAt.hasDerivAt
  obtain ⟨K,S,hS,hL⟩ := (hv.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hmem (u : ℝ → State) (hu : AnalyticAt ℝ u 0) (h0 : f 0 = u 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), (t,u t) ∈ S := by
    rw [h0] at hS
    exact (continuousAt_id.prodMk_nhds hu.continuousAt) hS
  refine ODE_solution_unique_of_eventually (v := v) (s := fun t => {p | (t,p) ∈ S})
    (K := K) ?_ ((extend f hf rfl (hf'.frequently.filter_mono (nhdsGT_le_nhdsNE _))).and
      (hmem f hf rfl)) ((extend g hg he (hg'.frequently.filter_mono (nhdsLT_le_nhdsNE _))).and
      (hmem g hg he)) he
  filter_upwards with t
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  simpa [Prod.dist_eq,uncurry] using hL.dist_le_mul (x := (t,a)) ha (y := (t,b)) hb

/-- Uniformity at the cut follows by the identity theorem in a common time
interval for parameters near the given pair. -/
theorem joint_germ {f g : State → ℝ → State} {p : State}
    (hf : AnalyticAt ℝ (uncurry f) (p,0))
    (hg : AnalyticAt ℝ (uncurry g) (p,0))
    (he : ∀ᶠ q in 𝓝 p, f q =ᶠ[𝓝 0] g q) :
    uncurry f =ᶠ[𝓝 (p,0)] uncurry g := by
  have h := hf.eventually_analyticAt.and hg.eventually_analyticAt
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hA (q) (hq : q ∈ U) :
      AnalyticOnNhd ℝ (f q) (Ioo l r) ∧ AnalyticOnNhd ℝ (g q) (Ioo l r) := by
    have hh (x) (hx : x ∈ Ioo l r) := @hUV (q,x) ⟨hq,hsub hx⟩
    exact ⟨fun x hx => (hh x hx).1.comp (f := fun t => (q,t)) (analyticAt_const.prod analyticAt_id),
      fun x hx => (hh x hx).2.comp (f := fun t => (q,t)) (analyticAt_const.prod analyticAt_id)⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds hU,
    continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hlr.1 hlr.2),
    continuousAt_fst.preimage_mem_nhds he] with z hz ht heq
  exact (hA z.1 hz).1.eqOn_of_preconnected_of_eventuallyEq (hA z.1 hz).2
    isPreconnected_Ioo hlr heq ht

def field (A C B : ℝ → ℝ) (μ : ℝ) (p : State) (t : ℝ) (u : State) : State :=
  (p.2 * (invMass A (p.1+t) u.1 * u.2 + drift C μ (p.1+t) u.1),
   p.2 * (quad A (p.1+t) u.1 * u.2^2 - linear C μ (p.1+t) u.1 * u.2 -
      source B μ (p.1+t) u.1))

theorem field_an (h : Data A C B T μ) (p : State) (z : ℝ × State) :
    AnalyticAt ℝ (uncurry (field A C B μ p)) z := by
  have hu : AnalyticAt ℝ (fun q : ℝ × State => q.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun q : ℝ × State => q.2.2) z := analyticAt_snd.comp analyticAt_snd
  have hx : AnalyticAt ℝ (fun q : ℝ × State => p.1+q.1+q.2.1) z :=
    (analyticAt_const.add analyticAt_fst).add hu
  have ha := (h.regA _ trivial).fun_comp hx
  have hb := (h.regB _ trivial).fun_comp hx
  have hc := (h.regC _ trivial).fun_comp hx
  have hd := (h.regA _ trivial).deriv.fun_comp hx
  have he := (h.regB _ trivial).deriv.fun_comp hx
  have hf := (h.regC _ trivial).deriv.fun_comp hx
  have hp := h.positive (p.1+z.1+z.2.1)
  have hm : AnalyticAt ℝ (fun q : ℝ × State => Real.exp (μ*q.2.1)) z :=
    (analyticAt_const.mul hu).rexp
  have hn : AnalyticAt ℝ (fun q : ℝ × State => Real.exp (2*μ*q.2.1)) z :=
    (analyticAt_const.mul hu).rexp
  have hq := hd.div (analyticAt_const (v := (2:ℝ)) |>.mul (ha.pow 2))
    (show 2 * A (p.1+z.1+z.2.1)^2 ≠ 0 by positivity)
  exact (analyticAt_const.mul (((ha.inv hp.ne').mul hv).add (hm.mul hc))).prod
    (analyticAt_const.mul (((hq.mul (hv.pow 2)).sub
      ((hm.mul (hf.add (analyticAt_const.mul hc))).mul hv)).sub
      ((hn.mul (he.add (analyticAt_const.mul hb))).div_const)))

theorem field_per (h : Data A C B T μ) (p : State) (z : State) :
    Periodic (fun t => field A C B μ p t z) T := by
  intro t
  have hd := per_deriv h.perA (fun x => (h.regA x trivial).differentiableAt)
  have he := per_deriv h.perB h.diffB
  have hf := per_deriv h.perC h.diffC
  simp only [field,invMass,drift,quad,linear,source,← add_assoc,
    add_right_comm (p.1+t) T z.1,h.perA _,h.perB _,h.perC _,hd _,he _,hf _]

/-- The input to the translation step, including both vanishing traces. -/
structure Closed (A C B : ℝ → ℝ) (T μ : ℝ) where
  h : Data A C B T μ
  s : Shooting A C B T μ
  res : ∀ y r, r ∈ Ioo (-s.δ) s.δ → residual s.z T y r = 0
  act : ∀ y r, r ∈ Ioo (-s.δ) s.δ → realValue A B μ T s.u s.z y r = 0

namespace Closed

variable (c : Closed A C B T μ) {p : State} {t : ℝ}

def amps := Ioo (-c.s.δ) c.s.δ

theorem zero_mem : 0 ∈ c.amps := ⟨neg_neg_of_pos c.s.pos,c.s.pos⟩

/-- The parameter pair is (phase, amplitude). The output is (u, z) at
relative time t, with physical momentum equal to the amplitude times z. -/
def raw (p : State) (t : ℝ) : State :=
  (c.s.u p.1 p.2 (p.1+t), c.s.z p.1 p.2 (p.1+t))

theorem raw_an (hp : p.2 ∈ c.amps) (ht : t ∈ Icc 0 T) :
    AnalyticAt ℝ (uncurry c.raw) (p,t) := by
  have hx : p.1+t ∈ Icc p.1 (p.1+T) := ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩
  have hg : AnalyticAt ℝ (fun q : State × ℝ => (q.1.1,q.1.2,q.1.1+q.2)) (p,t) := by
    have hy : AnalyticAt ℝ (fun q : State × ℝ => q.1.1) (p,t) := analyticAt_fst.comp analyticAt_fst
    exact hy.prod ((analyticAt_snd.comp analyticAt_fst).prod (hy.add analyticAt_snd))
  exact ((c.s.regU _ _ _ hp hx).prod (c.s.regZ _ _ _ hp hx)).comp_of_eq hg rfl

theorem raw_deriv (hp : p.2 ∈ c.amps) (ht : t ∈ Icc 0 T) :
    HasDerivAt (c.raw p) (field A C B μ p t (c.raw p t)) t := by
  have hx : p.1+t ∈ Icc p.1 (p.1+T) := ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩
  have hd := ((c.s.du _ _ _ hp hx).prodMk (c.s.dz _ _ _ hp hx)).scomp t
    ((hasDerivAt_id' t).const_add p.1)
  rw [one_smul] at hd
  exact hd

theorem raw_end (hp : p.2 ∈ c.amps) : c.raw p 0 = c.raw p T := by
  obtain ⟨hl,hr⟩ := c.s.ends p.1 _ hp
  exact Prod.ext (by simp only [raw,add_zero,hl,hr]) (by
    simp only [raw,add_zero]
    exact (sub_eq_zero.mp (c.res _ _ hp)).symm)

theorem seam (hp : p.2 ∈ c.amps) :
    uncurry c.raw =ᶠ[𝓝 (p,0)] (fun z => c.raw z.1 (z.2+T)) := by
  have ht := c.h.period
  refine joint_germ (g := fun q t => c.raw q (t+T))
    (c.raw_an hp ⟨le_rfl,ht.le⟩) ?_ ?_
  · exact (c.raw_an hp ⟨ht.le,le_rfl⟩).comp_of_eq
      (f := fun z : State × ℝ => (z.1,z.2+T)) (analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)) (by simp)
  filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)] with q hq
  change q.2 ∈ c.amps at hq
  refine ode_germ (v := field A C B μ q) (field_an c.h q _)
    ((c.raw_an (p := q) hq ⟨le_rfl,ht.le⟩).comp (f := fun t => (q,t)) (by fun_prop))
    ((c.raw_an (p := q) hq ⟨ht.le,le_rfl⟩).comp_of_eq
      (f := fun t => (q,t+T)) (by fun_prop) (by simp)) (by simpa using c.raw_end (p := q) hq) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with t hl hr
    exact c.raw_deriv hq ⟨le_of_lt hl,le_of_lt hr⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (neg_neg_of_pos ht))] with t hr hl
    change t < 0 at hr
    change -T < t at hl
    have hd := (c.raw_deriv (p := q) hq (t := t+T) ⟨by linarith,by linarith⟩).comp_add_const t T
    have hper := field_per c.h q (c.raw q (t+T)) t
    dsimp only at hper
    rw [hper] at hd
    exact hd

/-- The shooting solution with time measured from its anchor, on the whole line. -/
def state (p : State) (t : ℝ) := c.raw p (toIcoMod c.h.period 0 t)

theorem time_per (p : State) : Periodic (c.state p) T :=
  fun t => congrArg (c.raw p) (toIcoMod_periodic c.h.period 0 t)

theorem state_eq (hp : p.2 ∈ c.amps) (ht : t ∈ Icc 0 T) : c.state p t = c.raw p t := by
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hz : c.state p 0 = c.raw p 0 := congrArg (c.raw p)
      ((toIcoMod_eq_self c.h.period).mpr (by simpa using c.h.period))
    exact (show c.state p T = c.state p 0 by simpa using c.time_per p 0).trans
      (hz.trans (c.raw_end hp))
  exact congrArg (c.raw p) ((toIcoMod_eq_self c.h.period).mpr (by
    rw [zero_add]
    exact ⟨ht.1,hlt⟩))

/-- The representative in [0,T) may jump at zero. The matching germs
ensure the periodic state still agrees locally with the original shot. -/
theorem state_germ (hp : p.2 ∈ c.amps) (ht : t ∈ Ico 0 T) :
    uncurry c.state =ᶠ[𝓝 (p,t)] uncurry c.raw := by
  have aux (q : State) (x : ℝ) (hx : x ∈ Ico 0 T) : c.state q x = c.raw q x :=
    congrArg (c.raw q) ((toIcoMod_eq_self c.h.period).mpr (by rwa [zero_add]))
  rcases ht.1.eq_or_lt with h|h
  · subst t
    filter_upwards [c.seam hp,continuousAt_snd.preimage_mem_nhds
      (Ioo_mem_nhds (neg_neg_of_pos c.h.period) c.h.period)] with z hz hzt
    change -T < z.2 ∧ z.2 < T at hzt
    change c.state z.1 z.2 = c.raw z.1 z.2
    rcases le_or_gt 0 z.2 with hpos|hneg
    · exact aux _ _ ⟨hpos,hzt.2⟩
    rw [← c.time_per z.1 z.2,aux _ _ ⟨by linarith [hzt.1],by linarith⟩]
    exact hz.symm
  filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds h ht.2)] with z hz
  exact aux _ _ ⟨le_of_lt hz.1,hz.2⟩

theorem state_an (hp : p.2 ∈ c.amps) (x : ℝ) :
    AnalyticAt ℝ (uncurry c.state) (p,x) := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico c.h.period x 0
  rw [zero_add] at hn
  have ha := (c.raw_an hp (Ico_subset_Icc_self hn)).congr (c.state_germ hp hn).symm
  apply (ha.comp (f := fun z : State × ℝ => (z.1,z.2 + n • T)) (x := (p,x))
    (analyticAt_fst.prod (analyticAt_snd.add analyticAt_const))).congr
  exact Eventually.of_forall fun z => (c.time_per z.1).zsmul n z.2

theorem state_deriv (hp : p.2 ∈ c.amps) (x : ℝ) :
    HasDerivAt (c.state p) (field A C B μ p x (c.state p x)) x := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico c.h.period x 0
  rw [zero_add] at hn
  have heq : c.state p =ᶠ[𝓝 (x+n • T)] c.raw p :=
    (c.state_germ hp hn).comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
  have hd := ((c.raw_deriv hp (Ico_subset_Icc_self hn)).congr_of_eventuallyEq heq).comp_add_const x
    (n • T)
  have hh := (field_per c.h p (c.state p x)).zsmul n x
  change field A C B μ p (x+n • T) (c.state p x) = field A C B μ p x (c.state p x) at hh
  rw [← heq.self_of_nhds,(c.time_per p).zsmul n x,hh] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ((c.time_per p).zsmul n t).symm)

theorem phase_per {r : ℝ} (hr : r ∈ c.amps) (x : ℝ) :
    Periodic (fun y => c.state (y,r) x) T := by
  intro y
  let t := toIcoMod c.h.period 0 x
  have ht : t ∈ Ico 0 T := toIcoMod_mem_Ico' c.h.period x
  have hx : y+t ∈ Icc y (y+T) :=
    ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2.le _⟩
  change (c.s.u (y+T) r (y+T+t),c.s.z (y+T) r (y+T+t)) =
    (c.s.u y r (y+t),c.s.z y r (y+t))
  rw [add_right_comm y T t,c.s.shiftU _ _ _ hr hx,c.s.shiftZ _ _ _ hr hx]

theorem state_zero (y x : ℝ) : (c.state (y,0) x).1 = 0 := by
  let t := toIcoMod c.h.period 0 x
  have ht : t ∈ Ico 0 T := toIcoMod_mem_Ico' c.h.period x
  have hx : y+t ∈ Icc y (y+T) :=
    ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2.le _⟩
  change c.s.u y 0 (y+t) = 0
  simpa only [iteratedDeriv_zero,Nat.factorial_zero, Nat.cast_one, (c.s.shot y).base, mul_zero]
    using c.s.tayU y _ hx 0

theorem state_start (hp : p.2 ∈ c.amps) : (c.state p 0).1 = 0 := by
  rw [c.state_eq hp ⟨le_rfl,c.h.period.le⟩]
  simpa only [raw,add_zero] using (c.s.ends p.1 _ hp).1

/-! Vary the phase and the amplitude together. At fixed relative time,
`path` records the translated position up to a constant independent of b. -/

def path (p : State) (x b : ℝ) :=
  b + dir μ * (c.state (p.1 + dir μ * b,p.2 * Real.exp (|μ| * b)) x).1

def slope (p : State) (x : ℝ) := deriv (c.path p x) 0

theorem slope_zero (y x : ℝ) : c.slope (y,0) x = 1 := by
  have he : c.path (y,0) x = fun b => b := by
    funext b
    simp only [path,zero_mul,c.state_zero,mul_zero,add_zero]
  rw [slope,he]
  exact (hasDerivAt_id' (0:ℝ)).deriv

theorem slope_time (p : State) : Periodic (c.slope p) T := by
  intro t
  have he : c.path p (t+T) = c.path p t := by
    funext b
    simp only [path,c.time_per _ t]
  rw [slope,he,slope]

theorem slope_phase {r : ℝ} (hr : r ∈ c.amps) (t : ℝ) :
    Periodic (fun y => c.slope (y,r) t) T := by
  intro y
  apply EventuallyEq.deriv_eq
  have ht : Tendsto (fun b : ℝ => r * Real.exp (|μ| * b)) (𝓝 0) (𝓝 r) := by
    simpa using (show ContinuousAt (fun b : ℝ => r * Real.exp (|μ| * b)) 0 by fun_prop).tendsto
  filter_upwards [ht (isOpen_Ioo.mem_nhds hr)] with b hb
  change r * Real.exp (|μ| * b) ∈ c.amps at hb
  have he : c.state (y+dir μ*b+T,r*Real.exp (|μ| * b)) t =
      c.state (y+dir μ*b,r*Real.exp (|μ| * b)) t := c.phase_per hb t _
  simp only [path,add_right_comm y T,he]

theorem slope_formula (hp : p.2 ∈ c.amps) (x : ℝ) :
    c.slope p x = 1 + dir μ *
      (fderiv ℝ (uncurry c.state) (p,x) ((dir μ, p.2*|μ|),0)).1 := by
  let j := fun b : ℝ => ((p.1 + dir μ * b,p.2 * Real.exp (|μ| * b)),x)
  have hj : HasDerivAt j ((dir μ,p.2*|μ|),0) 0 := by
    have hd := (hasDerivAt_id' (0:ℝ))
    simpa only [j,mul_one,mul_zero,Real.exp_zero,one_mul] using
      ((((hd.const_mul (dir μ)).const_add p.1).prodMk
        ((hd.const_mul |μ|).exp.const_mul p.2)).prodMk (hasDerivAt_const (0:ℝ) x))
  have hj0 : j 0 = (p,x) := by simp [j]
  have hs : HasFDerivAt (uncurry c.state) (fderiv ℝ (uncurry c.state) (p,x)) (j 0) :=
    hj0.symm ▸ (c.state_an hp x).differentiableAt.hasFDerivAt
  have hu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hs.comp_hasDerivAt 0 hj)
  exact ((hasDerivAt_id' (0:ℝ)).fun_add (hu.const_mul (dir μ))).deriv

theorem slope_cont (y t : ℝ) : ContinuousAt
    (fun z : State × ℝ => c.slope z.1 z.2) ((y,0),t) := by
  have ha := (c.state_an (p := (y,0)) c.zero_mem t).fderiv.continuousAt
  have hb : ContinuousAt (fun z : State × ℝ => ((dir μ,z.1.2*|μ|),(0:ℝ))) ((y,0),t) := by
    fun_prop
  have hc := (ha.clm_apply hb).fst
  have hd : ContinuousAt (fun z : State × ℝ => 1 + dir μ *
      (fderiv ℝ (uncurry c.state) z ((dir μ,z.1.2*|μ|),0)).1) ((y,0),t) :=
    continuousAt_const.add (continuousAt_const.mul hc)
  apply hd.congr
  have hz : ContinuousAt (fun z : State × ℝ => z.1.2) ((y,0),t) := by fun_prop
  filter_upwards [hz.preimage_mem_nhds (isOpen_Ioo.mem_nhds c.zero_mem)] with z hr
  exact (c.slope_formula (p := z.1) hr z.2).symm

def close (ε r y t : ℝ) : Prop :=
  |(c.state (y,r) t).1| < ε ∧ |c.slope (y,r) t - 1| < ε

theorem per_check {P : ℝ → Prop} (ht : 0 < T) (hp : Periodic P T) (x : ℝ) :
    ∃ t ∈ Icc 0 T, P t = P x := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico ht x 0
  rw [zero_add] at hn
  exact ⟨_,Ico_subset_Icc_self hn,hp.zsmul n x⟩

/-- The estimate near zero amplitude is uniform in both phase and time.
First restrict to a compact square, then use the two periods. -/
theorem eventually_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ∈ c.amps ∧ ∀ y t, c.close ε r y t := by
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ (Icc (0:ℝ) T) ×ˢ (Icc (0:ℝ) T), c.close ε r z.1 z.2 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨y,t⟩ _
    have hj : ContinuousAt (fun z : ℝ × State => ((z.2.1,z.1),z.2.2)) (0,y,t) := by fun_prop
    have h₁ := (c.state_an (p := (y,0)) c.zero_mem t).continuousAt.fst.abs
    have h₂ := ((c.slope_cont y t).sub (continuousAt_const (y := (1:ℝ)))).abs
    have ha : |(c.state (y,0) t).1| < ε := by simpa [c.state_zero] using hε
    have hb : |c.slope (y,0) t - 1| < ε := by simpa [c.slope_zero] using hε
    exact hj.eventually ((h₁.eventually (gt_mem_nhds ha)).and (h₂.eventually (gt_mem_nhds hb)))
  filter_upwards [isOpen_Ioo.mem_nhds c.zero_mem,hu] with r hr hb
  refine ⟨hr,fun y t => ?_⟩
  have hp : Periodic (fun z => c.close ε r z t) T := by
    intro z
    simp only [close,show c.state (z+T,r) t = c.state (z,r) t from c.phase_per hr t z,
      show c.slope (z+T,r) t = c.slope (z,r) t from c.slope_phase hr t z]
  obtain ⟨y',hy,he⟩ := per_check c.h.period hp y
  have hq : Periodic (c.close ε r y') T := by
    intro z
    simp only [close,c.time_per _ z,c.slope_time _ z]
  obtain ⟨t',ht,he'⟩ := per_check c.h.period hq t
  exact he ▸ he' ▸ hb (y',t') ⟨hy,ht⟩

/-! Translate the initial point and reflect time and displacement together
for a negative exponent. The momentum itself does not change sign. -/

def launch (μ σ a : ℝ) : State := (dir μ * a, σ * Real.exp (|μ| * a))

def motion (σ a x : ℝ) :=
  a + x + dir μ * (c.state (launch μ σ a) (dir μ*x)).1

def weight (p : State) (x : ℝ) := p.2 * Real.exp (μ * (c.state p (dir μ*x)).1)
def momentum (p : State) (x : ℝ) := p.2 * (c.state p (dir μ*x)).2

variable {a σ : ℝ}

theorem motion_an (hr : (launch μ σ a).2 ∈ c.amps) (x : ℝ) :
    AnalyticAt ℝ (uncurry (c.motion σ)) (a,x) := by
  have hj : AnalyticAt ℝ (fun z : ℝ × ℝ => (launch μ σ z.1,dir μ*z.2)) (a,x) :=
    ((analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul
      (analyticAt_const.mul analyticAt_fst).rexp)).prod (analyticAt_const.mul analyticAt_snd)
  have hs := (c.state_an hr (dir μ*x)).comp_of_eq hj rfl
  exact (analyticAt_fst.add analyticAt_snd).add (analyticAt_const.mul (analyticAt_fst.comp hs))

theorem motion_start (hr : (launch μ σ a).2 ∈ c.amps) : c.motion σ a 0 = a := by
  rw [motion,mul_zero,c.state_start hr]
  ring

theorem motion_turn (σ a x : ℝ) : c.motion σ a (x+T) = c.motion σ a x + T := by
  have hper : c.state (launch μ σ a) (dir μ*(x+T)) = c.state (launch μ σ a) (dir μ*x) := by
    rcases dir_cases μ with he|he
    · simpa only [he,one_mul] using c.time_per (launch μ σ a) x
    · simpa only [he,neg_one_mul,neg_add,add_comm] using (c.time_per (launch μ σ a)).neg (-x)
  rw [motion,motion,hper]
  ring

theorem motion_variation (σ a x : ℝ) :
    variation (c.motion σ) a x = c.slope (launch μ σ a) (dir μ*x) := by
  have he : (fun b => c.motion σ (a+b) x) =
      fun b => (a+x) + c.path (launch μ σ a) (dir μ*x) b := by
    funext b
    simp only [motion,path,launch,mul_add,Real.exp_add,← mul_assoc]
    ring
  have hd := deriv_comp_const_add (fun b => c.motion σ b x) a 0
  rw [add_zero,he,deriv_const_add] at hd
  exact hd.symm

/-- At the negative end the displacement from a + x tends uniformly to zero,
and the derivative with respect to a tends uniformly to one. -/
theorem motion_limit (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atBot, (launch μ σ a).2 ∈ c.amps ∧ ∀ x,
      |c.motion σ a x - (a+x)| < ε ∧ |variation (c.motion σ) a x - 1| < ε := by
  have ht : Tendsto (fun a => (launch μ σ a).2) atBot (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,comp_apply,id_eq,launch] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (abs_pos.mpr c.h.exponent) tendsto_id)).const_mul σ
  filter_upwards [ht.eventually (c.eventually_close hε)] with a ha
  refine ⟨ha.1,fun x => ?_⟩
  have he : |dir μ| = 1 := by rcases dir_cases μ with h|h <;> simp [h]
  rw [c.motion_variation,motion,add_sub_cancel_left,abs_mul,he,one_mul]
  exact ha.2 (launch μ σ a).1 (dir μ*x)

theorem dir_sq (μ : ℝ) : dir μ * dir μ = 1 := by
  rcases dir_cases μ with h|h <;> simp [h]

theorem dir_abs (μ : ℝ) : dir μ * μ = |μ| := by
  unfold dir
  split_ifs with hm
  · rw [one_mul,abs_of_pos hm]
  · rw [neg_one_mul,abs_of_nonpos (le_of_not_gt hm)]

theorem abs_dir (μ : ℝ) : |μ| * dir μ = μ := by
  rw [← dir_abs,mul_comm _ (dir μ),← mul_assoc,dir_sq,one_mul]

theorem oriented_deriv (ha : Differentiable ℝ A) (μ x : ℝ) :
    deriv (A ∘ orient μ) x = deriv A (orient μ x) * dir μ := by
  have ho : HasDerivAt (orient μ) (dir μ) x := by
    simpa only [show orient μ = fun y => dir μ * y from funext (orient_eq μ),mul_one]
      using (hasDerivAt_id' x).const_mul (dir μ)
  exact ((ha _).hasDerivAt.comp x ho).deriv

theorem position (σ a x : ℝ) :
    orient μ (c.motion σ a x) = (launch μ σ a).1 + dir μ*x +
      (c.state (launch μ σ a) (dir μ*x)).1 := by
  rw [orient_eq,motion,mul_add,mul_add,← mul_assoc (dir μ) (dir μ),dir_sq,one_mul]
  rfl

theorem amplitude (σ a x : ℝ) :
    c.weight (launch μ σ a) x = σ * Real.exp (|μ| * (c.motion σ a x - x)) := by
  rw [motion,show ∀ u : ℝ, |μ| * (a + x + dir μ*u - x) = |μ| * a + μ*u from
    fun u => by linear_combination u * abs_dir μ,Real.exp_add]
  simp only [weight,launch,mul_assoc]

theorem velocity (hr : (launch μ σ a).2 ∈ c.amps) (x : ℝ) :
    deriv (c.motion σ a) x - 1 -
      c.weight (launch μ σ a) x * (C ∘ orient μ) (c.motion σ a x) =
      (A (orient μ (c.motion σ a x)))⁻¹ * c.momentum (launch μ σ a) x := by
  let p := launch μ σ a
  have hu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (dir μ*x)
    (c.state_deriv hr (dir μ*x))
  have hv := (((hasDerivAt_id' x).const_add a).fun_add
    ((hu.comp x ((hasDerivAt_id' x).const_mul (dir μ))).const_mul (dir μ))).deriv
  change deriv (c.motion σ a) x =
    1 + dir μ * ((field A C B μ p (dir μ*x) (c.state p (dir μ*x))).1 * (dir μ * 1)) at hv
  rw [hv,mul_one,mul_comm _ (dir μ),← mul_assoc (dir μ) (dir μ),dir_sq,one_mul,
    comp_apply,position]
  simp only [field,invMass,drift,weight,momentum,p]
  ring

theorem double_exp (μ u : ℝ) : Real.exp (2*μ*u) = Real.exp (μ*u)^2 := by
  rw [show 2*μ*u = μ*u + μ*u by ring,Real.exp_add,pow_two]

private theorem force_identity (q dq d dc b db z r u : ℝ) (hq : 0 < q) (μ : ℝ) :
    r * (r * (dq / (2*q^2) * z^2 - Real.exp (μ*u)*(dc + μ*d)*z -
        Real.exp (2*μ*u)*(db + 2*μ*b)/2) * (dir μ*1)) =
      dq*dir μ/2 * (q⁻¹*(r*z))^2 -
        (r*Real.exp (μ*u))*(dc*dir μ + |μ| * d)*(r*z) -
        (r*Real.exp (μ*u))^2*(db*dir μ + 2*|μ| * b)/2 := by
  rw [double_exp,← dir_abs]
  field_simp

theorem momentum_ode (hr : (launch μ σ a).2 ∈ c.amps) (x : ℝ) :
    HasDerivAt (c.momentum (launch μ σ a))
      (deriv (A ∘ orient μ) (c.motion σ a x)/2 *
        (deriv (c.motion σ a) x - 1 - c.weight (launch μ σ a) x *
          (C ∘ orient μ) (c.motion σ a x))^2 -
      c.weight (launch μ σ a) x * (deriv (C ∘ orient μ) (c.motion σ a x) +
        |μ| * (C ∘ orient μ) (c.motion σ a x)) * c.momentum (launch μ σ a) x -
      (c.weight (launch μ σ a) x)^2 * (deriv (B ∘ orient μ) (c.motion σ a x) +
        2*|μ| * (B ∘ orient μ) (c.motion σ a x))/2) x := by
  have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (dir μ*x)
    (c.state_deriv hr (dir μ*x))
  have hp := (hz.comp x ((hasDerivAt_id' x).const_mul (dir μ))).const_mul (launch μ σ a).2
  rw [c.velocity hr, oriented_deriv (fun t => (c.h.regA t trivial).differentiableAt),
    oriented_deriv c.h.diffC, oriented_deriv c.h.diffB,comp_apply,comp_apply,c.position]
  convert hp using 1
  · rfl
  let p := launch μ σ a
  let v := c.state p (dir μ*x)
  let X := p.1+dir μ*x+v.1
  exact (force_identity (A X) (deriv A X) (C X) (deriv C X) (B X) (deriv B X)
    v.2 p.2 v.1 (c.h.positive X) μ).symm

def traceDensity (p : State) (t : ℝ) :=
  pot B μ (p.1+t) (c.state p t).1 - invMass A (p.1+t) (c.state p t).1 * (c.state p t).2^2

theorem trace_per (p : State) : Periodic (c.traceDensity p) T := by
  intro t
  simp only [traceDensity,pot,invMass,c.time_per p t,← add_assoc,
    add_right_comm (p.1+t) T _,c.h.perA _,c.h.perB _]

theorem trace_zero (hp : p.2 ∈ c.amps) : (∫ t in (0:ℝ)..T, c.traceDensity p t) = 0 := by
  let g := fun x => pot B μ x (c.s.u p.1 p.2 x) - invMass A x (c.s.u p.1 p.2 x) *
    (c.s.z p.1 p.2 x)^2
  have he : (∫ t in (0:ℝ)..T, c.traceDensity p t) = ∫ t in (0:ℝ)..T, g (p.1+t) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le c.h.period.le] at ht
    rw [traceDensity,c.state_eq hp ht]
    rfl
  rw [he,integral_comp_add_left,add_zero]
  exact c.act _ _ hp

private theorem cost_identity (q b r z μ u : ℝ) (hq : 0 < q) :
    (q * (q⁻¹*(r*z))^2 - (r * Real.exp (μ*u))^2 * b)/2 =
      (-r^2/2) * (Real.exp (2*μ*u) * b - q⁻¹ * z^2) := by
  rw [double_exp]
  field_simp
  ring

/-- In relative time the physical density is the trace density multiplied
by -r²/2. Reflection preserves its integral by periodicity. -/
theorem cost_zero (hr : (launch μ σ a).2 ∈ c.amps) :
    (∫ x in (0:ℝ)..T, physicalCost (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ)
      (c.motion σ a) (c.weight (launch μ σ a)) x) = 0 := by
  let p := launch μ σ a
  have he (x : ℝ) : physicalCost (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ)
      (c.motion σ a) (c.weight p) x = (-p.2^2/2) * (c.traceDensity p ∘ orient μ) x := by
    unfold physicalCost
    rw [c.velocity hr,comp_apply,comp_apply,comp_apply,c.position,orient_eq μ x]
    let v := c.state p (dir μ*x)
    let X := p.1+dir μ*x+v.1
    exact cost_identity (A X) (B X) p.2 v.2 μ v.1 (c.h.positive X)
  trans ∫ x in (0:ℝ)..T, (-p.2^2/2) * (c.traceDensity p ∘ orient μ) x
  · exact integral_congr fun x _ => he x
  rw [integral_const_mul,orient_integral (c.trace_per p),c.trace_zero (p := p) hr,mul_zero]

theorem physical (hr : (launch μ σ a).2 ∈ c.amps) :
    Physical |μ| T σ (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ)
      (c.motion σ a) (c.weight (launch μ σ a)) (c.momentum (launch μ σ a)) := by
  refine ⟨?_,c.motion_turn σ a,c.amplitude σ a,?_,c.momentum_ode hr,c.cost_zero hr⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ((c.motion_an hr x).comp (f := fun t => (a,t)) (analyticAt_const.prod analyticAt_id)).contDiffAt
  · intro x
    rw [c.velocity hr,comp_apply,mul_inv_cancel_left₀ (c.h.positive _).ne']

include c in
/-- Reparametrization by the straightened initial point. The same argument
works for every fixed real multiplier of the exponential. -/
theorem lift {q : Chart A C B T μ} (hq : RegularChart q) (σ : ℝ) :
    Nonempty (Lift |μ| T σ (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ) q.f) := by
  let g := invFun q.f
  have fg : RightInverse g q.f := rightInverse_invFun q.diffeo.2
  have hd (x) : 0 < deriv q.f x := by
    rw [(q.df x).deriv]
    exact div_pos (Real.sqrt_pos.mpr (c.h.positive _)) q.pos
  have hg (y) : 0 < deriv g y := by
    have h := ((hq.af (g y)).differentiableAt.hasDerivAt.comp y
      (hq.ag y).differentiableAt.hasDerivAt).deriv
    have hid : q.f ∘ g = id := funext fg
    change deriv (q.f ∘ g) y = deriv q.f (g y) * deriv g y at h
    rw [hid,deriv_id] at h
    exact pos_of_mul_pos_right (show 0 < deriv q.f (g y) * deriv g y by rw [← h]; norm_num)
      (hd _).le
  have hglt {u y} (hy : y < q.f u) : g y < u :=
    (strictMono_of_deriv_pos hd).lt_iff_lt.mp (by rwa [fg])
  obtain ⟨a₀,h₀⟩ := eventually_atBot.mp (c.motion_limit σ zero_lt_one)
  let X := fun y => c.motion σ (g y)
  have hx (y) (hy : y < q.f a₀) : (launch μ σ (g y)).2 ∈ c.amps := (h₀ _ (hglt hy).le).1
  refine ⟨⟨q.f a₀, X, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy x
    have hj : AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1) (y,x) :=
      (hq.ag y).comp_of_eq analyticAt_fst rfl
    exact (c.motion_an (hx y hy) x).comp_of_eq (f := fun z : ℝ × ℝ => (g z.1,z.2))
      (hj.prod analyticAt_snd) rfl
  · intro y hy
    exact (congrArg q.f (c.motion_start (hx y hy))).trans (fg y)
  · intro y hy x
    have hv : 0 < variation (c.motion σ) (g y) x := by
      have hlow := (abs_lt.mp ((h₀ _ (hglt hy).le).2 x).2).1
      linarith
    have ha : AnalyticAt ℝ (fun t => c.motion σ t x) (g y) :=
      (c.motion_an (hx y hy) x).comp (f := fun t => (t,x)) (analyticAt_id.prod analyticAt_const)
    have he := (ha.differentiableAt.hasDerivAt.comp y (hq.ag y).differentiableAt.hasDerivAt).deriv
    change 0 < deriv ((fun t => c.motion σ t x) ∘ g) y
    rw [he]
    exact mul_pos hv (hg y)
  · intro z
    filter_upwards [eventually_lt_atBot (q.f a₀),eventually_lt_atBot (q.f (z-1))] with y hy hz x
    have hb := (abs_lt.mp ((h₀ _ (hglt hy).le).2 x).1).2
    change c.motion σ (g y) x - x ≤ z
    linarith [hglt hz]
  · intro y hy
    exact ⟨_,_,c.physical (hx y hy)⟩

end Closed

end Straight

/-- Analytic chart and ordered physical families from closed shooting. -/
theorem lift_of_shooting : LiftGap := by
  intro A C B T μ h s hm hv
  obtain ⟨q,hq⟩ := Straight.chart h
  let c : Straight.Closed A C B T μ := ⟨h,s,hm,hv⟩
  exact ⟨q,hq.af,fun σ _ => c.lift hq σ⟩

/-- Proposition 2.1, §2.1, after Dirichlet shooting and its two trace tests. -/
theorem straightening_of_shooting : StraighteningGap := straightening lift_of_shooting

/-- Dense formal tests give both small branches for any real shooting family. -/
theorem Shooting.small {A C B : ℝ → ℝ} {T μ : ℝ} (s : Shooting A C B T μ)
    (h : Data A C B T μ) (hf : FormalHyp A C B T μ) :
    ∃ q : Chart A C B T μ, Small |μ| T q.cost q.V q.H q.W ∧ Small |μ| T q.cost q.V q.H (-q.W) := by
  obtain ⟨hm,hv⟩ := s.closed h hf
  exact straightening_of_shooting A C B T μ h s hm hv

end PrimePeriod.Rigidity

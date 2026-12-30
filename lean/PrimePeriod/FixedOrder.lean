-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PrimePeriod.Main
public import PrimePeriod.AnchorJets

@[expose] public section

/-!
# No fixed finite order suffices (page 2)

For the edge with potential z^(m+1), replace the amplitude by s^(m+1)
and the exponent by (m+1)μ in the linear-potential problem. This is an
identity of actions before imposing any critical-point condition. Local
uniqueness then transfers the calculation to every anchored branch.
-/

noncomputable section
namespace PrimePeriod.FixedOrder
open Set Filter Topology Finset AnchorJets

def edge (m : ℕ) : Edge := fun _ d z _ => -(d^2 / ((2 : ℕ) : ℝ)) + z^(m+1)

variable {m p q : ℕ} {μ y t r : ℝ} {I : Set ℝ} {v : ℝ → ℕ → ℝ}

theorem analytic (m : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (edgeMap (edge m)) x := by
  have hs : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ × ℝ => z.2) x := analyticAt_snd
  have hd := analyticAt_fst.comp hs
  have hz := analyticAt_fst.comp (analyticAt_snd.comp hs)
  unfold edgeMap edge
  simp only [div_eq_mul_inv]
  exact ((hd.pow 2).mul analyticAt_const).neg.add (hz.pow _)

theorem admissible (m : ℕ) (I : Set ℝ) : Admissible (edge m) I := by
  intro t ht y
  have h := example_admissible 0 I t ht y
  have he : (fun d => edge m y d 0 t) = fun d => exampleEdge 0 y d 0 t := by
    funext d
    simp [edge,exampleEdge,amp]
  refine ⟨analytic m _,Eventually.of_forall fun _ => rfl,
    (congrFun he 0).trans h.2.2.1,?_,?_⟩
  · rw [he]
    exact h.2.2.2.1
  · rw [he]
    exact h.2.2.2.2

theorem data (m : ℕ) (hμ : μ ≠ 0) (hc : OrdConnected I) (hn : I.Nonempty)
    (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) : Data (edge m) μ I := by
  refine ⟨hμ,hc,hn,ho,hi,admissible m I,?_⟩
  exact fun _ _ => ⟨Set.univ,univ_mem,1,one_pos,fun _ _ _ _ _ _ =>
    ⟨fun _ => rfl,fun _ => analytic m _⟩⟩

/-- Extract jets under the ramified amplitude substitution. -/
theorem power_jets {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (m : ℕ) :
    (∀ j ≤ m, iteratedDeriv j (fun s => f (s^(m+1))) 0 = 0) ∧
    iteratedDeriv (m+1) (fun s => f (s^(m+1))) 0 =
      ((m+1).factorial : ℝ) * deriv f 0 := by
  let g := fun s : ℝ => deriv f (s^(m+1))
  have hp : AnalyticAt ℝ (fun s : ℝ => s^(m+1)) 0 := analyticAt_id.pow _
  have h0 : (0 : ℝ)^(m+1) = 0 := by simp
  have hg : AnalyticAt ℝ g 0 := hf.deriv.comp_of_eq hp h0
  have he : deriv (fun s : ℝ => f (s^(m+1))) =ᶠ[𝓝 0]
      fun s => ((m+1 : ℕ) : ℝ) * (s^m * g s) := by
    have hl := hp.continuousAt.tendsto
    rw [h0] at hl
    filter_upwards [hl.eventually hf.eventually_analyticAt] with s hs
    have hd := hs.differentiableAt.hasDerivAt.comp (h := fun z : ℝ => z^(m+1)) s
      (hasDerivAt_pow (m+1) s)
    simp only [Function.comp_def, Nat.add_sub_cancel] at hd
    rw [hd.deriv]
    unfold g
    ring
  have hp' : AnalyticAt ℝ (fun s : ℝ => s^m) 0 := analyticAt_id.pow _
  have formula (k : ℕ) :
      iteratedDeriv (k+1) (fun s : ℝ => f (s^(m+1))) 0 =
      ((m+1 : ℕ) : ℝ) * iteratedDeriv k (fun s => s^m * g s) 0 := by
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  constructor
  · intro j hj
    cases j with
    | zero => simp [hz]
    | succ k =>
      rw [formula, iteratedDeriv_fun_mul hp'.contDiffAt hg.contDiffAt]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
      intro i hi
      have hm : i ≠ m := (lt_of_lt_of_le (mem_range.mp hi) hj).ne
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right hm]
      ring
  · rw [formula, iteratedDeriv_fun_mul hp'.contDiffAt hg.contDiffAt,
      Finset.sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
    · simp [g, Nat.factorial_succ, Nat.descFactorial_self, mul_assoc]
    · intro i _ hi
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi]
      ring

def exponent (m : ℕ) (μ : ℝ) : ℝ := ((m+1 : ℕ) : ℝ) * μ

theorem action_power (m : ℕ) (μ : ℝ) (q : ℕ) (y t s : ℝ) (u : ℕ → ℝ) :
    action (edge m) μ q y t s u =
      action (edge 0) (exponent m μ) q y t (s^(m+1)) u := by
  refine sum_congr rfl fun i _ => ?_
  simp only [edge, amp, exponent, zero_add, pow_one, mul_pow, mul_assoc, Real.exp_natCast_mul]

def lift (m : ℕ) (v : ℝ → ℕ → ℝ) (s : ℝ) := v (s^(m+1))

theorem lift_branch (hr : 0 < r) (hv : Branch (edge 0) (exponent m μ) q y t r v) :
    ∃ R > 0, Branch (edge m) μ q y t R (lift m v) := by
  have hc : Continuous (fun s : ℝ => s^(m+1)) := by fun_prop
  have hl := hc.tendsto 0
  simp only [zero_pow (Nat.succ_ne_zero m)] at hl
  obtain ⟨R,hR,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hl.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr))
  refine ⟨R,hR,fun i => by simp [lift,hv.1],?_,?_⟩
  · intro i s hs
    have h := hsmall (y := s) (by simpa [Real.dist_eq, abs_lt] using hs)
    exact (hv.2.1 i _ h).comp (f := fun z : ℝ => z^(m+1)) (x := s) (analyticAt_id.pow _)
  · intro s hs
    have h := hv.2.2 _ (abs_lt.mpr (hsmall (y := s) (by simpa [Real.dist_eq] using hs)))
    refine ⟨h.1,h.2.1,fun i hi hiq => ?_⟩
    rw [show (fun w => action (edge m) μ q y t s (Function.update (lift m v s) i w)) = _
      from funext fun w => action_power m μ q y t s (Function.update (lift m v s) i w)]
    exact h.2.2 i hi hiq

/-- The derivative at zero receives exactly one from every edge. -/
theorem linear_value (hr : 0 < r) (hv : Branch (edge 0) μ q y t r v) :
    let f := fun s => action (edge 0) μ q y t s (v s)
    AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ deriv f 0 = (q : ℝ) := by
  intro f
  have ha (i : ℕ) : AnalyticAt ℝ (fun s => v s i) 0 :=
    hv.2.1 i 0 ⟨neg_lt_zero.mpr hr,hr⟩
  let d := fun i s => v s (i+1) - v s i
  let b := fun i s => Real.exp (μ * v s i)
  let term := fun i s => -(d i s * d i s / 2) + s * b i s
  have hd (i : ℕ) : AnalyticAt ℝ (d i) 0 := (ha (i+1)).sub (ha i)
  have hb (i : ℕ) : AnalyticAt ℝ (b i) 0 := (analyticAt_const.mul (ha i)).rexp
  have he : f = fun s => ∑ i ∈ range q, term i s := by
    funext s
    simp [f,action,edge,amp,term,d,b,pow_two]
  have ht (i : ℕ) : HasDerivAt (term i) 1 0 := by
    have hd' := (hd i).differentiableAt.hasDerivAt
    have h := ((hd'.mul hd').div_const 2).neg.add
      ((hasDerivAt_id' (0 : ℝ)).mul (hb i).differentiableAt.hasDerivAt)
    have h0 : d i 0 = 0 := by simp [d,hv.1]
    have h1 : b i 0 = 1 := by simp [b,hv.1]
    simp only [h0,h1,mul_zero,zero_mul,zero_add,zero_div,neg_zero,one_mul,add_zero] at h
    exact h
  rw [he]
  refine ⟨?_,by simp [term,d,hv.1],?_⟩
  · apply Finset.analyticAt_fun_sum
    intro i _
    unfold term
    simp only [div_eq_mul_inv]
    exact (((hd i).mul (hd i)).mul analyticAt_const).neg.add (analyticAt_id.mul (hb i))
  · simpa using (HasDerivAt.fun_sum (u := range q) (A := term) (A' := fun _ => 1)
      (fun i _ => ht i)).deriv

theorem exists_branch (m : ℕ) (μ : ℝ) (q : ℕ) (y t : ℝ) :
    ∃ r > 0, ∃ v, Branch (edge m) μ q y t r v := by
  have h := admissible m Set.univ
  obtain ⟨u,hu⟩ := exists_joint h (mem_univ t) μ y q
  obtain ⟨r,hr,hb⟩ := hu.branch h (mem_univ t)
  exact ⟨r,hr,_,hb⟩

/-- Every anchored branch agrees with the substituted linear-potential
branch on the full finite row. No uniqueness outside the period is used. -/
theorem branch_lift (hr : 0 < r) (hv : Branch (edge m) μ q y t r v) :
    ∃ R > 0, ∃ w, Branch (edge 0) (exponent m μ) q y t R w ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ≤ q, v s i = w (s^(m+1)) i := by
  obtain ⟨R,hR,w,hw⟩ := exists_branch 0 (exponent m μ) q y t
  obtain ⟨ρ,hρ,hb⟩ := lift_branch hR hw
  have h := admissible m Set.univ
  obtain ⟨u,hu⟩ := exists_joint h (mem_univ t) μ y q
  refine ⟨R,hR,w,hw,?_⟩
  filter_upwards [hu.branch_eq h (mem_univ t) hr hv,
    hu.branch_eq h (mem_univ t) hρ hb] with s hs hs'
  exact fun i hi => (hs i hi).symm.trans (hs' i hi)

/-- No displacement of the finite configuration occurs through degree m. -/
theorem displacement_zero (hr : 0 < r) (hv : Branch (edge m) μ q y t r v)
    (i : ℕ) (hi : i ≤ q) (j : ℕ) (hj : j ≤ m) :
    iteratedDeriv j (fun s => v s i) 0 = 0 := by
  obtain ⟨R,hR,w,hw,he⟩ := branch_lift hr hv
  have heq : (fun s => v s i) =ᶠ[𝓝 0] fun s => w (s^(m+1)) i :=
    he.mono fun _ hs => hs i hi
  rw [heq.iteratedDeriv_eq]
  exact (power_jets (hw.2.1 i 0 ⟨neg_lt_zero.mpr hR,hR⟩) (hw.1 i) m).1 j hj

/-- The full tested jet and the next derivative for any choice of branch. -/
theorem value_jets (hr : 0 < r) (hv : Branch (edge m) μ q y t r v) :
    let E := fun s => action (edge m) μ q y t s (v s)
    (∀ j ≤ m, iteratedDeriv j E 0 = 0) ∧
      iteratedDeriv (m+1) E 0 = ((m+1).factorial : ℝ) * (q : ℝ) := by
  intro E
  obtain ⟨R,hR,w,hw,he⟩ := branch_lift hr hv
  let f := fun s => action (edge 0) (exponent m μ) q y t s (w s)
  have heq : E =ᶠ[𝓝 0] fun s => f (s^(m+1)) := by
    filter_upwards [he] with s hs
    exact (action_power m μ q y t s (v s)).trans (action_congr hs)
  obtain ⟨ha,hz,hd⟩ := linear_value hR hw
  have h := power_jets (f := f) ha hz m
  exact ⟨fun j hj => (heq.iteratedDeriv_eq j).trans (h.1 j hj),
    (heq.iteratedDeriv_eq (m+1)).trans (h.2.trans (congrArg (((m+1).factorial : ℝ) * ·) hd))⟩

/-- The normalized coefficient is q, strictly positive for a nonempty cycle. -/
theorem leading_coefficient (hr : 0 < r) (hv : Branch (edge m) μ q y t r v) :
    iteratedDeriv (m+1) (fun s => action (edge m) μ q y t s (v s)) 0 /
      ((m+1).factorial : ℝ) = q := by
  rw [(value_jets hr hv).2]
  have hn : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- All lengths, steps and exponents, without even requiring rational closure. -/
theorem passes (m : ℕ) (μ : ℝ) (q : ℕ) (t : ℝ) : Through (edge m) μ q t m := by
  intro y
  obtain ⟨r,hr,v,hv⟩ := exists_branch m μ q y t
  exact ⟨r,hr,v,hv,(value_jets hr hv).1⟩

theorem fails_next (m : ℕ) (μ : ℝ) (hq : 0 < q) (t : ℝ) :
    ¬ Through (edge m) μ q t (m+1) := by
  intro h
  obtain ⟨r,hr,v,hv,hz⟩ := h 0
  have he := (value_jets hr hv).2.symm.trans (hz (m+1) le_rfl)
  exact (show 0 < ((m+1).factorial : ℝ) * (q : ℝ) by positivity).ne he.symm

theorem through_iff (m : ℕ) (μ : ℝ) (hq : 0 < q) (t : ℝ) (n : ℕ) :
    Through (edge m) μ q t n ↔ n ≤ m := by
  constructor
  · intro hn
    by_contra h
    apply fails_next m μ hq t
    intro y
    obtain ⟨r,hr,v,hv,hz⟩ := hn y
    exact ⟨r,hr,v,hv,fun j hj => hz j (by omega)⟩
  · intro hn y
    obtain ⟨r,hr,v,hv,hz⟩ := passes m μ q t y
    exact ⟨r,hr,v,hv,fun j hj => hz j (hj.trans hn)⟩

theorem not_uniform (m : ℕ) (μ : ℝ) (hq : 0 < q) (hp : p.Coprime q)
    (ht : step p q ∈ I) : ¬ UniformVanishing (edge m) μ I := by
  intro h
  exact fails_next m μ hq _ (all_tests_of_uniform h p q hq hp ht (m+1))

theorem not_normal (m : ℕ) (μ : ℝ) (hq : 0 < q) (hp : p.Coprime q)
    (ht : step p q ∈ I) : ¬ NormalForm (edge m) μ I :=
  fun h => not_uniform m μ hq hp ht (normal_implies_vanishing h)

/-- Every nonempty open step interval in the theorem already contains a
reduced rational step. The counterexample works for each such interval. -/
theorem counterexample (m : ℕ) (hμ : μ ≠ 0) (hc : OrdConnected I) (hn : I.Nonempty)
    (ho : IsOpen I) (hi : I ⊆ Ioo 0 Real.pi) :
    Data (edge m) μ I ∧ (∀ q t, Through (edge m) μ q t m) ∧
      (¬ UniformVanishing (edge m) μ I) ∧ ¬ NormalForm (edge m) μ I := by
  obtain ⟨t,ht⟩ := hn
  have hp : ∀ k : ℕ, ∃ q ∈ (Set.univ : Set ℕ), q.Prime ∧ k ≤ q := by
    intro k
    obtain ⟨q,hk,hq⟩ := Nat.exists_infinite_primes k
    exact ⟨q,mem_univ _,hq,hk⟩
  obtain ⟨p,q,_,_,hall⟩ := prime_approach ho hi ht hp
  obtain ⟨_,hq,hcop,hstep,_,_⟩ := hall 0
  exact ⟨data m hμ hc ⟨t,ht⟩ ho hi,passes m μ,not_uniform m μ hq.pos hcop hstep,
    not_normal m μ hq.pos hcop hstep⟩


end PrimePeriod.FixedOrder

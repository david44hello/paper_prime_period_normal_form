-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import PrimePeriod.ScaledLimits
public import PrimePeriod.Rigidity

@[expose] public section

/-! # Section 4.4 

* `odd_resonance` uses one anchored test and the pure-potential energy argument.
* `even_resonance_of_dense_tests` takes Proposition 2.1 as an explicit input.
  It needs the phase mean of D, and proves the projected mean of U is zero.
* `Flow.supported` and `Flow.descend` justify the formal change of variable
  for every positive j. The reduced momentum is shifted by one degree.
-/

noncomputable section
namespace PrimePeriod.Passage.Resonance
open PowerSeries ScaledLimits
open scoped Topology


variable {j n d m : ℕ} {T μ y : ℝ} {A C B : ℝ → ℝ}

/-- Physical (unreduced) momentum. The powers d and m are independent so
the pure-potential case also fits before the change of amplitude. -/
def speed (A C : ℝ → ℝ) (μ : ℝ) (d : ℕ) (x : ℝ) (u p : Series) :=
  Rigidity.jet (Rigidity.invMass A x) u * p + X^d * Rigidity.jet (Rigidity.drift C μ x) u

def force (A C B : ℝ → ℝ) (μ : ℝ) (d m : ℕ) (x : ℝ) (u p : Series) :=
  Rigidity.jet (Rigidity.quad A x) u * p^2 -
  X^d * Rigidity.jet (Rigidity.linear C μ x) u * p -
  X^m * Rigidity.jet (Rigidity.source B μ x) u

/-- Twice the action density after substitution of the velocity. -/
def value (A B : ℝ → ℝ) (μ : ℝ) (m : ℕ) (x : ℝ) (u p : Series) :=
  X^m * Rigidity.jet (Rigidity.pot B μ x) u - Rigidity.jet (Rigidity.invMass A x) u * p^2

structure Flow (A C B : ℝ → ℝ) (T μ y : ℝ) (d m : ℕ) where
  u : ℝ → Series
  p : ℝ → Series
  u0 : ∀ x, coeff 0 (u x) = 0
  p0 : ∀ x, coeff 0 (p x) = 0
  anchor : u y = 0
  perU : Function.Periodic u T
  perP : Function.Periodic p T
  du : ∀ n x, HasDerivAt (fun t => coeff n (u t))
    (coeff n (speed A C μ d x (u x) (p x))) x
  dp : ∀ n x, HasDerivAt (fun t => coeff n (p t))
    (coeff n (force A C B μ d m x (u x) (p x))) x
  action : ∀ n, (∫ x in (0:ℝ)..T, coeff n (value A B μ m x (u x) (p x))) = 0

/-- Support strictly below n. At a new order a pure kinetic ambiguity
remains until the two endpoint conditions have been used. -/
def Below (j n : ℕ) (s : Series) : Prop := ∀ i < n, ¬ j ∣ i → coeff i s = 0

namespace Below
variable {s t : Series}

theorem mul (hs : Below j n s) (ht : Below j n t) : Below j n (s*t) := by
  intro k hk hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases h : j ∣ ij.1
  · have hn : ¬ j ∣ ij.2 := fun h' => hd (he ▸ dvd_add h h')
    rw [ht _ (by omega) hn, mul_zero]
  · rw [hs _ (by omega) h, zero_mul]

theorem pow (hs : Below j n s) (r : ℕ) : Below j n (s^r) := by
  induction r with
  | zero =>
    intro k _ hk
    have h : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    simp [coeff_one, h]
  | succ r ih => rw [pow_succ]; exact ih.mul hs

theorem jet (hs : Below j n s) (f : ℝ → ℝ) : Below j n (Rigidity.jet f s) := by
  intro k hk hd
  simp only [Rigidity.jet, coeff_mk]
  exact Finset.sum_eq_zero fun i _ => by rw [hs.pow i k hk hd, mul_zero]

theorem monomial {r : ℕ} (hd : j ∣ r) : Below j n (X^r) := by
  intro k _ hk
  have h : k ≠ r := by rintro rfl; exact hk hd
  simp [coeff_X_pow, h]

/-- At an excluded degree only the constant of the first factor can
contribute when the second has zero constant term. -/
theorem top (hs : Below j n s) (ht : Below j n t) (ht0 : coeff 0 t = 0)
    (hn : ¬ j ∣ n) : coeff n (s*t) = coeff 0 s * coeff n t := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · rintro ⟨k,l⟩ hkl hne
    have he : k+l = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    have hl : l < n := by
      by_contra! he'
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    by_cases h : l = 0
    · simp [h, ht0]
    by_cases hh : j ∣ l
    · have hk : ¬ j ∣ k := fun h' => hn (he ▸ dvd_add h' hh)
      exact mul_eq_zero.mpr (.inl (hs _ (by omega) hk))
    · exact mul_eq_zero.mpr (.inr (ht _ hl hh))

theorem shifted (hs : Below j n s) {r : ℕ} (hr : 0 < r) (hd : j ∣ r)
    (hn : ¬ j ∣ n) : coeff n (X^r * s) = 0 := by
  rw [coeff_X_pow_mul']
  split
  next h =>
    apply hs _ (by omega)
    intro he
    exact hn (by simpa [Nat.sub_add_cancel h] using dvd_add he hd)
  next => rfl

end Below

namespace Flow
variable (s : Flow A C B T μ y j (2*j))

/-- At every missing degree the two equations reduce to the homogeneous
kinetic boundary problem. This works for all positive j, with no parity
condition and no extraction of real roots. -/
theorem supported (hT : 0 < T) (hA : ∀ x, 0 < A x) (hj : 0 < j)
    (n : ℕ) (hn : ¬ j ∣ n) : ∀ x, coeff n (s.u x) = 0 ∧ coeff n (s.p x) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hu (x) : Below j n (s.u x) := fun k hk hd => (ih k hk hd x).1
    have hp (x) : Below j n (s.p x) := fun k hk hd => (ih k hk hd x).2
    have hdu (x) : HasDerivAt (fun t => coeff n (s.u t))
        ((A x)⁻¹ * coeff n (s.p x)) x := by
      have h := s.du n x
      rw [speed, map_add, ((hu x).jet _).top (hp x) (s.p0 x) hn,
        ((hu x).jet _).shifted hj dvd_rfl hn, add_zero, Rigidity.jet_zero,
        Rigidity.invMass, add_zero] at h
      exact h
    have hdp (x) : HasDerivAt (fun t => coeff n (s.p t)) 0 x := by
      have h := s.dp n x
      have hm : Below j n (X^j) := Below.monomial dvd_rfl
      have hv : coeff 0 (s.p x ^ 2) = 0 := by rw [pow_two, Rigidity.coeff0_mul, s.p0, mul_zero]
      rw [force, map_sub, map_sub, ((hu x).jet _).top ((hp x).pow 2) hv hn,
        (hm.mul ((hu x).jet _)).top (hp x) (s.p0 x) hn,
        ((hu x).jet _).shifted (by omega : 0 < 2*j) (dvd_mul_left _ _) hn,
        pow_two, (hp x).top (hp x) (s.p0 x) hn, s.p0, Rigidity.coeff0_mul (X^j),
        coeff_X_pow, ite_eq_right (Ne.symm hj.ne')] at h
      simpa only [mul_zero, zero_mul, sub_zero] using h
    obtain ⟨hu',hp'⟩ := Rigidity.kinetic_unique (y := y) hT hA _ _ hdu hdp
      (by rw [s.anchor, map_zero]) (by rw [s.perU, s.anchor, map_zero])
    exact fun x => ⟨hu' x,hp' x⟩

end Flow


def contract (j : ℕ) (s : Series) : Series := PowerSeries.mk fun n => coeff (j*n) s

theorem expand_contract (hj : j ≠ 0) (s : Series) (hs : ∀ n, ¬j ∣ n → coeff n s = 0) :
    expand j hj (contract j s) = s := by
  apply PowerSeries.ext
  intro n
  by_cases hn : j ∣ n
  · obtain ⟨n,rfl⟩ := hn
    rw [coeff_expand_mul, contract, coeff_mk]
  · rw [coeff_expand_of_not_dvd _ _ _ hn, hs n hn]

theorem expand_jet (hj : j ≠ 0) (f : ℝ → ℝ) {u : Series} (hu : coeff 0 u = 0) :
    expand j hj (Rigidity.jet f u) = Rigidity.jet f (expand j hj u) := by
  apply PowerSeries.ext
  intro n
  simp only [Rigidity.jet, coeff_expand, coeff_mk, ← map_pow]
  by_cases hn : j ∣ n
  · simp only [ite_eq_left hn]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self _ _)))
      (fun k _ hk => ?_)
    have hlt : n / j < k := by simp only [Finset.mem_range] at hk; omega
    have hx : X ∣ u := X_dvd_iff.mpr (by rwa [← coeff_zero_eq_constantCoeff_apply])
    rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx k) _ hlt, mul_zero]
  · simp [hn]

theorem expand_speed (hj : j ≠ 0) (A C : ℝ → ℝ) (μ : ℝ) (d : ℕ) (x : ℝ)
    {u : Series} (hu : coeff 0 u = 0) (p : Series) :
    expand j hj (speed A C μ d x u p) =
      speed A C μ (j*d) x (expand j hj u) (expand j hj p) := by
  simp only [speed, map_add, map_mul, map_pow, expand_X, expand_jet hj _ hu, pow_mul]

theorem expand_force (hj : j ≠ 0) (A C B : ℝ → ℝ) (μ : ℝ) (d m : ℕ) (x : ℝ)
    {u : Series} (hu : coeff 0 u = 0) (p : Series) :
    expand j hj (force A C B μ d m x u p) =
      force A C B μ (j*d) (j*m) x (expand j hj u) (expand j hj p) := by
  simp only [force, map_sub, map_mul, map_pow, expand_X, expand_jet hj _ hu, pow_mul]

theorem expand_value (hj : j ≠ 0) (A B : ℝ → ℝ) (μ : ℝ) (m : ℕ) (x : ℝ)
    {u : Series} (hu : coeff 0 u = 0) (p : Series) :
    expand j hj (value A B μ m x u p) =
      value A B μ (j*m) x (expand j hj u) (expand j hj p) := by
  simp only [value, map_sub, map_mul, map_pow, expand_X, expand_jet hj _ hu, pow_mul]

namespace Flow
variable (s : Flow A C B T μ y d m)

/-- Pull back along r ↦ r^j. At a missing index the derivative equation and
the integral both reduce to zero. -/
def pull (j : ℕ) (hj : j ≠ 0) : Flow A C B T μ y (j*d) (j*m) where
  u x := expand j hj (s.u x)
  p x := expand j hj (s.p x)
  u0 x := by simpa [coeff_expand] using s.u0 x
  p0 x := by simpa [coeff_expand] using s.p0 x
  anchor := by rw [s.anchor, map_zero]
  perU x := by simp only [s.perU x]
  perP x := by simp only [s.perP x]
  du n x := by
    rw [← expand_speed hj _ _ _ _ _ (s.u0 x)]
    by_cases h : j ∣ n
    · obtain ⟨n,rfl⟩ := h
      simpa only [coeff_expand_mul] using s.du n x
    · simp only [coeff_expand_of_not_dvd _ _ _ h]
      exact hasDerivAt_const _ _
  dp n x := by
    rw [← expand_force hj _ _ _ _ _ _ _ (s.u0 x)]
    by_cases h : j ∣ n
    · obtain ⟨n,rfl⟩ := h
      simpa only [coeff_expand_mul] using s.dp n x
    · simp only [coeff_expand_of_not_dvd _ _ _ h]
      exact hasDerivAt_const _ _
  action n := by
    simp_rw [← expand_value hj _ _ _ _ _ (s.u0 _)]
    by_cases h : j ∣ n
    · obtain ⟨n,rfl⟩ := h
      simpa only [coeff_expand_mul] using s.action n
    · simp [coeff_expand_of_not_dvd _ _ _ h]

end Flow


namespace Flow
variable (s : Flow A C B T μ y j (2*j))

theorem uncontract (hT : 0 < T) (hA : ∀ x, 0 < A x) (hj : 0 < j) (x : ℝ) :
    expand j hj.ne' (contract j (s.u x)) = s.u x ∧
    expand j hj.ne' (contract j (s.p x)) = s.p x :=
  ⟨expand_contract _ _ fun n hn => (s.supported hT hA hj n hn x).1,
    expand_contract _ _ fun n hn => (s.supported hT hA hj n hn x).2⟩

theorem contract_base (x : ℝ) : coeff 0 (contract j (s.u x)) = 0 := by
  simp only [contract, coeff_mk, mul_zero, s.u0]

/-- Exact descent to the variable r^j. The index j*n is used in every
coefficient, including in the action. -/
def descend (hT : 0 < T) (hA : ∀ x, 0 < A x) (hj : 0 < j) :
    Flow A C B T μ y 1 2 where
  u x := contract j (s.u x)
  p x := contract j (s.p x)
  u0 := s.contract_base
  p0 x := by simp [contract, s.p0]
  anchor := by ext; simp [s.anchor, contract]
  perU x := by simp only [s.perU x]
  perP x := by simp only [s.perP x]
  du n x := by
    have e := s.uncontract hT hA hj x
    rw [← coeff_expand_mul j hj.ne' (speed A C μ 1 x (contract j (s.u x)) (contract j (s.p x))) n,
      expand_speed _ _ _ _ _ _ (s.contract_base _),
      e.1, e.2, mul_one]
    simpa only [contract, coeff_mk] using s.du (j*n) x
  dp n x := by
    have e := s.uncontract hT hA hj x
    rw [← coeff_expand_mul j hj.ne' (force A C B μ 1 2 x (contract j (s.u x)) (contract j (s.p x))) n,
      expand_force _ _ _ _ _ _ _ _ (s.contract_base _),
      e.1, e.2, mul_one, mul_comm j 2]
    simpa only [contract, coeff_mk] using s.dp (j*n) x
  action n := by
    have he (x) : coeff n (value A B μ 2 x (contract j (s.u x)) (contract j (s.p x))) =
        coeff (j*n) (value A B μ (2*j) x (s.u x) (s.p x)) := by
      have e := s.uncontract hT hA hj x
      rw [← coeff_expand_mul j hj.ne', expand_value _ _ _ _ _ _ (s.contract_base _),
        e.1, e.2, mul_comm j 2]
    simp_rw [he]
    exact s.action _

def reduced (p : Series) : Series := PowerSeries.mk (fun n => coeff (n+1) p)

theorem physical (p : Series) (hp : coeff 0 p = 0) : p = X * reduced p := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [coeff_zero_X_mul, hp]
  · rw [coeff_succ_X_mul, reduced, coeff_mk]

variable (t : Flow A C B T μ y 1 2)
theorem reduced_speed (x : ℝ) :
    speed A C μ 1 x (t.u x) (t.p x) =
      X * Rigidity.speed A C μ x (t.u x) (reduced (t.p x)) := by
  conv_lhs => rw [physical (t.p x) (t.p0 x)]
  unfold speed Rigidity.speed
  ring

theorem reduced_force (x : ℝ) :
    force A C B μ 1 2 x (t.u x) (t.p x) =
      X * (X * Rigidity.force A C B μ x (t.u x) (reduced (t.p x))) := by
  conv_lhs => rw [physical (t.p x) (t.p0 x)]
  unfold force Rigidity.force
  ring

theorem reduced_value (x : ℝ) :
    value A B μ 2 x (t.u x) (t.p x) =
      X * (X * Rigidity.value A B μ x (t.u x) (reduced (t.p x))) := by
  conv_lhs => rw [physical (t.p x) (t.p0 x)]
  unfold value Rigidity.value
  ring

def loop : Rigidity.FormalLoop A C B T μ y where
  u := t.u
  z x := reduced (t.p x)
  base := t.u0
  left := t.anchor
  right := (t.perU y).trans t.anchor
  du n x := by rw [← t.reduced_speed]; exact t.du n x
  dz n x := by
    have h := t.dp (n+1) x
    rw [t.reduced_force, coeff_succ_X_mul] at h
    simpa only [reduced, coeff_mk] using h
  perU := t.perU
  perZ x := by simp only [t.perP x]
  action n := by
    simpa only [t.reduced_value, coeff_succ_X_mul] using t.action (n+1+1)

end Flow


/-! Identification of the Taylor and momentum conventions of Passage and
Rigidity. The u-derivatives below differentiate both shifted arguments. -/
open Substitution

theorem jet_const (k : ℝ) (f : ℝ → ℝ) (u : Series) :
    Rigidity.jet (fun t => k * f t) u = PowerSeries.C k * Rigidity.jet f u := by
  apply PowerSeries.ext
  intro n
  simp only [Rigidity.jet, coeff_C_mul, coeff_mk, iteratedDeriv_const_mul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem jet_zero_fn (u : Series) : Rigidity.jet (fun _ => 0) u = 0 := by
  apply PowerSeries.ext
  intro n
  simp [Rigidity.jet]

theorem sub_stiff (u : Motion) (f : ℝ → ℝ) :
    subHom u (Taylor.stiff f) = Rigidity.jet f (series u) := by
  change plug _ _ = _
  apply PowerSeries.ext
  intro n
  simp only [plug, Taylor.stiff, Taylor.jet, col, cf, coeff_mk, coeff_map, coeff_C_mul,
    Rigidity.jet, tcoef]

theorem d_stiff (f : ℝ → ℝ) :
    derivative (Taylor.stiff f) = Taylor.stiff (deriv f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_derivative, Taylor.stiff, Taylor.jet, coeff_map, coeff_mk, tcoef,
    iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  have he (z : ℝ) : z / (((n:ℝ)+1) * n.factorial) * (n+1) = z / n.factorial := by
    field_simp
  conv_rhs => rw [← he]
  rw [map_mul, map_add, map_one, map_natCast]

theorem bi_mode (f : ℝ → ℝ) (r : ℕ) :
    Taylor.bi (fun t z => f t * z^r) =
      PowerSeries.C (X^r : Series) * Taylor.stiff f := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro c
  simp only [Taylor.bi, coeff_mk, Taylor.stiff, Taylor.jet, coeff_C_mul, coeff_map,
    coeff_mul_C, coeff_X_pow, mono_coef]
  by_cases h : c = r
  · simp [h]
  · simp [h, tcoef]

theorem sub_mode (u : Motion) (f : ℝ → ℝ) (r : ℕ) :
    subHom u (Taylor.bi (fun t z => f t * z^r)) = X^r * Rigidity.jet f (series u) := by
  rw [bi_mode, map_mul, subHom_C, sub_stiff]

theorem sub_dmode (u : Motion) (f : ℝ → ℝ) (r : ℕ) :
    subHom u (derivative (Taylor.bi (fun t z => f t * z^r))) =
      X^r * Rigidity.jet (deriv f) (series u) := by
  simp only [bi_mode, Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero,
    add_zero, d_stiff, map_mul, subHom_C, sub_stiff]

theorem deriv_drift (hc : Differentiable ℝ C) (μ x : ℝ) :
    deriv (Rigidity.drift C μ x) = Rigidity.linear C μ x := by
  funext t
  have he := ((hasDerivAt_id' t).const_mul μ).exp
  have hg := (hc (x+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)
  unfold Rigidity.drift Rigidity.linear
  refine (he.fun_mul hg).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

theorem deriv_pot (hb : Differentiable ℝ B) (μ x : ℝ) :
    deriv (fun t => (1/2) * Rigidity.pot B μ x t) = Rigidity.source B μ x := by
  change deriv (fun t => (1/2) * Rigidity.drift B (2*μ) x t) = _
  funext t
  rw [deriv_const_mul_field, deriv_drift hb]
  unfold Rigidity.linear Rigidity.source
  ring

theorem deriv_mass (ha : Differentiable ℝ A) (hp : ∀ x, 0 < A x) (x : ℝ) :
    Rigidity.quad A x = fun t => -(1/2) * deriv (Rigidity.invMass A x) t := by
  funext t
  have hd := (ha (x+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)
  have hi := (hd.inv (hp (x+t)).ne').deriv
  unfold Rigidity.quad
  change _ = _ * deriv (fun z => (A (x+z))⁻¹) t
  refine Eq.trans ?_ (congrArg ((-(1/2) : ℝ) * ·) hi.symm)
  simp only [Function.comp_apply]
  ring


/-- No integral constraints are packaged here. In particular, the mean
of B will be deduced from the second-order action equation. -/
structure RegularData (A C B : ℝ → ℝ) (T : ℝ) : Prop where
  period : 0 < T
  positive : ∀ x, 0 < A x
  regA : Regular T A
  regC : Regular T C
  regB : Regular T B

def model (A C B : ℝ → ℝ) (μ : ℝ) (d m : ℕ) : Model where
  k := A
  b ξ v r := Real.exp (μ*v) * C ξ * r^d
  pot ξ v r := (1/2) * (Real.exp (2*μ*v) * B ξ) * r^m

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem smooth_mode {F : ℝ → ℝ} (hf : Regular T F) (k μ x : ℝ) (m : ℕ) :
    Taylor.Smooth (fun v r => k * (Real.exp (μ*v) * F (x+v)) * r^m) := by
  apply Taylor.smooth_of_joint
  have h : AnalyticAt ℝ (fun z : ℝ × ℝ => F (x+z.1)) (0,0) :=
    (hf.an (x+0)).comp (f := fun z : ℝ × ℝ => x+z.1) (by fun_prop)
  exact (analyticAt_const.mul (AnalyticAt.mul (by fun_prop) h)).mul (by fun_prop)

theorem RegularData.model_hyp (h : RegularData A C B T) (μ : ℝ) (hd : 0 < d) (hm : 0 < m) :
    (model A C B μ d m).Hypotheses := by
  refine ⟨h.positive, fun x => (h.regA.an (x+0)).comp (analyticAt_const.add analyticAt_id),
    ?_, fun x => smooth_mode h.regB (1/2) (2*μ) x m, ?_, ?_⟩
  · intro x
    change Taylor.Smooth (fun v r => Real.exp (μ*v) * C (x+v) * r^d)
    simpa only [one_mul] using smooth_mode h.regC 1 μ x d
  · intro x
    exact Filter.Eventually.of_forall fun v => by simp [model, Model.B, hd.ne']
  · intro x
    exact Filter.Eventually.of_forall fun v => by simp [model, Model.R, hm.ne']

/-- With p defined by the original velocity derivative, the speed, force
and twice the value take exactly the unreduced shooting form. -/
theorem identify (h : RegularData A C B T) (hd : 0 < d) (hm : 0 < m)
    (μ x : ℝ) (u : Motion) (p : Series) :
    let q := ((model A C B μ d m).square x).evaluate u
    q.speed p = speed A C μ d x (series u) p ∧
    q.load p = force A C B μ d m x (series u) p ∧
    2 * q.cost p = value A B μ m x (series u) p := by
  let M := model A C B μ d m
  let q := (M.square x).evaluate u
  have hk := M.coeff_inv (h.model_hyp μ hd hm) x u
  rw [d_stiff, sub_stiff, sub_stiff] at hk
  have hw : q.W = Rigidity.jet (Rigidity.invMass A x) (series u) := hk.1.symm
  have hw' : q.Wu = Rigidity.jet (deriv (Rigidity.invMass A x)) (series u) := hk.2.symm
  have hb : q.B = X^d * Rigidity.jet (Rigidity.drift C μ x) (series u) :=
    sub_mode u _ d
  have hb' : q.Bu = X^d * Rigidity.jet (Rigidity.linear C μ x) (series u) := by
    rw [← deriv_drift (fun t => (h.regC.an t).differentiableAt)]
    exact sub_dmode u _ d
  have hr : q.R = X^m * (Quadratic.half * Rigidity.jet (Rigidity.pot B μ x) (series u)) := by
    rw [Quadratic.half, ← jet_const]
    exact sub_mode u _ m
  have hr' : q.Ru = X^m * Rigidity.jet (Rigidity.source B μ x) (series u) := by
    rw [← deriv_pot (fun t => (h.regB.an t).differentiableAt)]
    exact sub_dmode u _ m
  change q.speed p = _ ∧ q.load p = _ ∧ 2 * q.cost p = _
  refine ⟨?_, ?_, ?_⟩
  · rw [Quadratic.speed, hw, hb, speed, add_comm]
  · rw [Quadratic.load, hw', hb', hr', force,
      deriv_mass (fun t => (h.regA.an t).differentiableAt) h.positive, jet_const, map_neg,
      Quadratic.half]
    ring
  · rw [Quadratic.cost, hw, hr, value]
    linear_combination (X^m * Rigidity.jet (Rigidity.pot B μ x) (series u) -
      Rigidity.jet (Rigidity.invMass A x) (series u) * p^2) * Square.half_double

variable {U P : ℝ → Motion}

theorem unpack (h : RegularData A C B T) (hd : 0 < d) (hm : 0 < m)
    (s : FormalStationary T y (model A C B μ d m).integrand U P) (x : ℝ) :
    tangent U x = speed A C μ d x (series (U x)) (series (P x)) ∧
    tangent P x = force A C B μ d m x (series (U x)) (series (P x)) ∧
    2 * raw (edgeJet ((model A C B μ d m).integrand x)) (U x) (velocity U x) =
      value A B μ m x (series (U x)) (series (P x)) := by
  have ha := h.model_hyp μ hd hm
  have he := (model A C B μ d m).integrand_jet ha x
  have h1 := s.momentum x
  have h2 := s.euler x
  rw [he, Square.momentum] at h1
  rw [he, Square.force] at h2
  rw [he, Square.value]
  have hv := Quadratic.eliminate (((model A C B μ d m).base ha x).valid (U x)) h1
  have hi := identify h hd hm μ x (U x) (series (P x))
  exact ⟨hv.1.trans hi.1, h2.trans (hv.2.1.trans hi.2.1),
    (congrArg ((2 : Series) * ·) hv.2.2).trans hi.2.2⟩

theorem has_tangent (h : ∀ n, Regular T (fun x => U x n)) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => coeff n (series (U z))) (coeff n (tangent U x)) x := by
  cases n with
  | zero =>
    simp only [tangent, coeff_zero_eq_constantCoeff_apply, const_series]
    exact hasDerivAt_const _ _
  | succ n =>
    simp only [series, tangent, coeff_mk]
    exact ((h n).an x).differentiableAt.hasDerivAt

def toFlow (h : RegularData A C B T) (hd : 0 < d) (hm : 0 < m)
    (s : FormalStationary T y (model A C B μ d m).integrand U P) :
    Flow A C B T μ y d m where
  u x := series (U x)
  p x := series (P x)
  u0 _ := cf0_series _
  p0 _ := cf0_series _
  anchor := by
    apply PowerSeries.ext
    rintro (_|n)
    · rw [coeff_zero_eq_constantCoeff_apply, const_series, map_zero]
    · rw [map_zero]
      exact (cf_series _ _).trans (s.anchored n)
  perU x := congrArg series (funext fun n => (s.analytic n).per x)
  perP x := congrArg series (funext fun n => (s.mom_regular n).per x)
  du n x := by
    rw [← (unpack h hd hm s x).1]
    exact has_tangent s.analytic n x
  dp n x := by
    rw [← (unpack h hd hm s x).2.1]
    exact has_tangent s.mom_regular n x
  action n := by
    simp_rw [← fun x => (unpack h hd hm s x).2.2, coeff_ofNat_mul,
      intervalIntegral.integral_const_mul, (s.zero_action n).2, mul_zero]


/-! ## Elimination at the level of the effective equation -/

/-- At zero drift its power can be assigned freely. -/
def Flow.zeroDrift (s : Flow A 0 B T μ y d m) (k : ℕ) : Flow A 0 B T μ y k m where
  u := s.u
  p := s.p
  u0 := s.u0
  p0 := s.p0
  anchor := s.anchor
  perU := s.perU
  perP := s.perP
  du n x := by
    have hz : Rigidity.drift 0 μ x = fun _ => 0 := by funext v; simp [Rigidity.drift]
    simpa only [speed, hz, jet_zero_fn, mul_zero] using s.du n x
  dp n x := by
    have hz : Rigidity.linear 0 μ x = fun _ => 0 := by funext v; simp [Rigidity.linear]
    simpa only [force, hz, jet_zero_fn, mul_zero] using s.dp n x
  action := s.action

/-- For a drift of genuine mean zero, the zeroth reduced momentum vanishes
and the value equation forces the potential mean to vanish. -/
theorem first_coefficients (h : RegularData A C B T)
    (hc : (∫ x in (0:ℝ)..T, C x) = 0) (s : Rigidity.FormalLoop A C B T μ y) :
    (∀ x, coeff 0 (s.z x) = 0) ∧
    (∀ x, HasDerivAt (fun t => coeff 1 (s.u t)) (C x) x) ∧
    (∫ x in (0:ℝ)..T, B x) = 0 :=
  s.first h.period h.positive h.regA.cont h.regC.cont hc

theorem RegularData.data (h : RegularData A C B T) (hμ : μ ≠ 0)
    (hc : (∫ x in (0:ℝ)..T, C x) = 0) (s : Rigidity.FormalLoop A C B T μ y) :
    Rigidity.Data A C B T μ :=
  ⟨h.period, hμ, h.positive, fun x _ => h.regA.an x, fun x _ => h.regC.an x,
    fun x _ => h.regB.an x, h.regA.per, h.regC.per, h.regB.per, hc,
    (first_coefficients h hc s).2.2⟩

/-- Pulling the pure potential of order l back under r ↦ r² gives a potential
of order 2l. After descent the reduced shooting system is the pure case of
the order-two system. A single anchor suffices. -/
theorem pure_elimination (h : RegularData A 0 B T) (hμ : μ ≠ 0) (hj : 0 < j)
    (s : FormalStationary T y (model A 0 B μ j j).integrand U P) : B = 0 := by
  let a := toFlow h hj hj s
  let b := (a.pull 2 (by decide)).zeroDrift j
  let t := (b.descend h.period h.positive hj).loop
  exact Rigidity.pure_potential (h.data hμ (by simp) t) t rfl

/-- The loop in the new formal variable. Its n-th displacement coefficient
is exactly the (j*n)-th old one, and the n-th reduced momentum coefficient
is the (j*(n+1))-st old one. -/
def mixed_loop (h : RegularData A C B T) (hj : 0 < j)
    (s : FormalStationary T y (model A C B μ j (2*j)).integrand U P) :
    Rigidity.FormalLoop A C B T μ y :=
  ((toFlow h hj (by omega) s).descend h.period h.positive hj).loop

theorem mixed_coefficients (h : RegularData A C B T) (hj : 0 < j)
    (s : FormalStationary T y (model A C B μ j (2*j)).integrand U P) (n : ℕ) (x : ℝ) :
    coeff n ((mixed_loop h hj s).u x) = coeff (j*n) (series (U x)) ∧
    coeff n ((mixed_loop h hj s).z x) = coeff (j*(n+1)) (series (P x)) := by
  change coeff n (contract j (series (U x))) = _ ∧
    coeff n (Flow.reduced (contract j (series (P x)))) = _
  simp only [Flow.reduced, contract, coeff_mk, and_self]

theorem mixed_support (h : RegularData A C B T) (hj : 0 < j)
    (s : FormalStationary T y (model A C B μ j (2*j)).integrand U P)
    (n : ℕ) (hn : ¬ j ∣ n) (x : ℝ) :
    coeff n (series (U x)) = 0 ∧ coeff n (series (P x)) = 0 :=
  (toFlow h hj (by omega) s).supported h.period h.positive hj n hn x

/-- The only rigidity input to mixed elimination is Proposition 2.1 itself.
The required zero mean of B is proved using any one of the supplied loops. -/
theorem mixed_elimination (prop : Rigidity.Proposition21)
    (h : RegularData A C B T) (hμ : μ ≠ 0)
    (hc : (∫ x in (0:ℝ)..T, C x) = 0) (hj : 0 < j)
    (hd : Dense {y | ∃ U P, FormalStationary T y (model A C B μ j (2*j)).integrand U P}) :
    C = 0 ∧ B = 0 := by
  have hh : Rigidity.FormalHyp A C B T μ := by
    apply hd.mono
    rintro z ⟨u,p,hs⟩
    exact ⟨mixed_loop h hj hs⟩
  obtain ⟨z,u,p,hs⟩ := hd.nonempty
  exact prop A C B T μ (h.data hμ hc (mixed_loop h hj hs)) hh


/-! ## The two real integrands of Section 4.4 -/

def pureIntegrand (A V : ℝ → ℝ) (lam : ℝ) (l : ℕ) : Integrand := fun x u v r =>
  -(1/2)*A (x+u)*v^2 + r^l * Real.exp (l*lam*u) * V (x+u)

def mixedIntegrand (A C B : ℝ → ℝ) (lam : ℝ) (j : ℕ) : Integrand := fun x u v r =>
  let w := r^j * Real.exp (j * lam * u)
  (-(1/2)*A (x+u)*(v - w * C (x+u))^2 + (1/2)*w^2 * B (x+u))

theorem pure_as_model (A V : ℝ → ℝ) (lam : ℝ) (l : ℕ) :
    pureIntegrand A V lam l =
      (model A 0 (fun x => 2 * V x) (l*lam/2) l l).integrand := by
  funext x u v r
  simp only [pureIntegrand, model, Model.integrand, Pi.zero_apply, mul_zero,
    zero_mul, sub_zero, show 2 * ((l:ℝ)*lam/2) = l*lam by ring]
  ring

theorem mixed_as_model (A C B : ℝ → ℝ) (lam : ℝ) (j : ℕ) :
    mixedIntegrand A C B lam j = (model A C B (j*lam) j (2*j)).integrand := by
  funext x u v r
  simp only [mixedIntegrand, model, Model.integrand]
  rw [show 2 * ((j : ℝ)*lam)*u = j*lam*u + j*lam*u by ring,
    Real.exp_add, mul_comm 2 j, pow_mul]
  ring

variable {lam : ℝ}

/-- Pure potential at *any* positive exponent l. No prior vanishing mean
is needed, and a single actual loop at a single anchor suffices. -/
theorem pure_vanish {V : ℝ → ℝ} {l : ℕ} (hT : 0 < T) (ha : ∀ x, 0 < A x)
    (hA : Regular T A) (hv : Regular T V) (hl : 0 < l) (hlam : lam ≠ 0)
    (s : FormalStationary T y (pureIntegrand A V lam l) U P) : V = 0 := by
  rw [pure_as_model] at s
  have hb : Regular T (fun x => 2 * V x) :=
    ⟨fun x => analyticAt_const.mul (hv.an x), fun x => congrArg ((2 : ℝ) * ·) (hv.per x)⟩
  have h : RegularData A 0 (fun x => 2 * V x) T :=
    ⟨hT, ha, hA, ⟨fun _ => analyticAt_const, fun _ => rfl⟩, hb⟩
  have he : (l : ℝ) * lam / 2 ≠ 0 := div_ne_zero
    (mul_ne_zero (by exact_mod_cast hl.ne') hlam) (by norm_num)
  have hz := pure_elimination h he hl s
  funext x
  have hx : 2 * V x = 0 := congrFun hz x
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

/-- Mixed case for a dense set of anchors and zero mean of the drift.
There is no hypothesis on the potential mean. -/
theorem mixed_vanish (prop : Rigidity.Proposition21)
    (h : RegularData A C B T) (hj : 0 < j) (hlam : lam ≠ 0)
    (hc : (∫ x in (0:ℝ)..T, C x) = 0)
    (hd : Dense {z | ∃ U P, FormalStationary T z (mixedIntegrand A C B lam j) U P}) :
    C = 0 ∧ B = 0 := by
  rw [mixed_as_model] at hd
  exact mixed_elimination prop h (mul_ne_zero (by exact_mod_cast hj.ne') hlam) hc hj hd

/-! ## Direct consequences of the scaled passage theorems -/
variable {G : Grid} {L : Lagrangian}

theorem odd_resonance (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (oddOrder j) j) (hk : ∀ x, 0 < k L G.t₀ x)
    (hs : Sampling G) (hp : Primitive G) (hlam : lam ≠ 0)
    {u p : Family G Motion} {N : ℕ → ℕ} (ht : Tested G L (oddScale j) lam u p N) :
    G.proj (V L G.t₀ j) = 0 := by
  obtain ⟨X,P,_,_,s⟩ := odd_passage hl hg hj ho hk hs hp ht
  have he : effectiveIntegrand G (oddModel L G.t₀ lam j) =
      pureIntegrand (ScaledLimits.A G L) (G.proj (V L G.t₀ j)) lam (oddOrder j) := by
    funext x a v r
    exact odd_effective G L lam j x a v r
  rw [he] at s
  obtain ⟨ha, hpos⟩ := A_regular (G := G) hl hk
  have hv : Regular G.T (G.proj (V L G.t₀ j)) :=
    G.reg_proj (hl.regular_coef 0 (oddOrder j))
  exact pure_vanish G.T_pos hpos ha hv (odd_pos hj) hlam s

/-- Only the anchor changes. In particular q₀, the projection, the periods,
the tested steps and the limiting step remain fixed. -/
def reanchor (G : Grid) (z : ℝ) : Grid := { G with y := z }

/-- All data required at a tested anchor, before passage to the limit. -/
def MixedTests (G : Grid) (L : Lagrangian) (j : ℕ) (lam : ℝ) (z : ℝ) : Prop :=
  Sampling (reanchor G z) ∧ Primitive (reanchor G z) ∧
    ∃ (u p : Family (reanchor G z) Motion) (N : ℕ → ℕ),
      Tested (reanchor G z) L (evenScale j) lam u p N

theorem projected_mean {f : ℝ → ℝ} (G : Grid) (hf : Continuous f)
    (hz : circleMean f = 0) : (∫ x in (0:ℝ)..G.T, G.proj f x) = 0 := by
  have he := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  rw [G.integral_proj hf, he, zero_div]

theorem mixed_data (hl : EdgeData L G.t₀) (hk : ∀ x, 0 < k L G.t₀ x) (j : ℕ) :
    RegularData (ScaledLimits.A G L) (G.proj (D L G.t₀ j)) (G.proj (ScaledLimits.U L G.t₀ j)) G.T :=
  ⟨G.T_pos, (A_regular hl hk).2, (A_regular hl hk).1, G.reg_proj (regular_D hl hk j),
    G.reg_proj (regular_U hl hk j)⟩

theorem at_anchor (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (2*j) j) (hk : ∀ x, 0 < k L G.t₀ x)
    (ht : MixedTests G L j lam y) :
    ∃ X P, FormalStationary G.T y (mixedIntegrand (ScaledLimits.A G L)
      (G.proj (D L G.t₀ j)) (G.proj (ScaledLimits.U L G.t₀ j)) lam j) X P := by
  obtain ⟨hs,hp,u,p,N,h⟩ := ht
  have hg' : Approach (reanchor G y) := ⟨hg.step,hg.right⟩
  obtain ⟨X,P,_,_,s⟩ := even_passage (G := reanchor G y) hl hg' hj ho hk hs hp h
  have he : effectiveIntegrand (reanchor G y) (evenModel L (reanchor G y).t₀ lam j) =
      mixedIntegrand (ScaledLimits.A G L) (G.proj (D L G.t₀ j))
        (G.proj (ScaledLimits.U L G.t₀ j)) lam j := by
    funext x a v r
    exact even_effective G L lam j x a v r
  rw [he] at s
  exact ⟨X,P,s⟩

/-- Equation (doublezero). The mean hypothesis is on D on the original
circle. The potential mean on [0,T] follows from the value equation. -/
theorem even_resonance (prop : Rigidity.Proposition21)
    (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (2*j) j) (hk : ∀ x, 0 < k L G.t₀ x) (hlam : lam ≠ 0)
    (hz : circleMean (D L G.t₀ j) = 0)
    (ht : Dense {z | MixedTests G L j lam z}) :
    G.proj (D L G.t₀ j) = 0 ∧ G.proj (ScaledLimits.U L G.t₀ j) = 0 := by
  refine mixed_vanish prop (mixed_data hl hk j) hj hlam
    (projected_mean G (regular_D hl hk j).cont hz) ?_
  exact ht.mono fun z hs => at_anchor hl hg hj ho hk hs


/-! Reuse both grid lemmas across all anchors. Only the finite stationarity
and value tests need a dense set of starting phases. -/
open Filter

theorem shift_phase (G : Grid) (z : ℝ) (n : ℕ) (i : G.Site n) :
    (reanchor G z).phase n i = G.phase n i + (z-G.y) := by
  simp only [reanchor, Grid.phase]
  ring

theorem shift_regular {f : ℝ → ℝ} (hf : Regular T f) (a : ℝ) :
    Regular T (fun x => f (x+a)) :=
  ⟨fun x => (hf.an _).comp (analyticAt_id.add analyticAt_const),
    fun x => by simp only [add_right_comm x T a, hf.per (x+a)]⟩

theorem shift_sampling (hs : Sampling G) (z : ℝ) : Sampling (reanchor G z) := by
  intro f hc hp
  let a := z-G.y
  have hper : Function.Periodic (fun x => f (x+a)) (2*Real.pi) := by
    intro x
    simp only [add_right_comm x (2*Real.pi) a, hp (x+a)]
  have hh := hs (fun x => f (x+a)) (hc.comp (continuous_id.add continuous_const)) hper
  have he : circleMean (fun x => f (x+a)) = circleMean f := by
    rw [circleMean, circleMean, intervalIntegral.integral_comp_add_right, zero_add,
      add_comm (2*Real.pi) a, hp.intervalIntegral_add_eq a 0, zero_add]
  rw [he] at hh
  have heq : (fun n i => f ((reanchor G z).phase n i)) =
      (fun n (i : G.Site n) => f (G.phase n i + a)) := by
    funext n i
    exact congrArg f (shift_phase G z n i)
  rw [heq]
  exact hh

theorem shift_primitive (hp : Primitive G) (z : ℝ) : Primitive (reanchor G z) := by
  intro D hd u f h
  let a := z-G.y
  have hg : Matches G (D u) (fun x => f (x+a)) := by
    refine ⟨shift_regular h.reg a, fun ε hε => ?_⟩
    filter_upwards [h.close ε hε] with n hn i
    have hi := hn i
    rw [shift_phase] at hi
    exact hi
  obtain ⟨F,hr,hc,hd'⟩ := hp D hd u _ hg
  refine ⟨fun x => F (x + -a), shift_regular hr (-a), ?_, ?_⟩
  · intro ε hε
    filter_upwards [hc ε hε] with n hn i
    rw [shift_phase G z n i]
    change |G.center u n i - F (G.phase n i + a + -a)| < ε
    simpa only [add_neg_cancel_right] using hn i
  · intro x
    have he : G.proj (fun t => f (t+a)) (x + -a) = (reanchor G z).proj f x := by
      change _ = G.proj f x
      unfold Grid.proj
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        dsimp
        congr 1
        ring
    have ht := (hd' (x + -a)).comp x ((hasDerivAt_id' x).add_const (-a))
    rw [he, mul_one] at ht
    exact ht

/-- The mixed result with grid hypotheses only once, and with the precise
finite-jet hypothesis at each member of a dense set of anchors. -/
theorem even_resonance_of_dense_tests (prop : Rigidity.Proposition21)
    (hl : EdgeData L G.t₀) (hg : Approach G) (hj : 0 < j)
    (ho : Orders L G.t₀ (2*j) j) (hk : ∀ x, 0 < k L G.t₀ x)
    (hs : Sampling G) (hp : Primitive G) (hlam : lam ≠ 0)
    (hz : circleMean (D L G.t₀ j) = 0)
    (ht : Dense {z | ∃ (u p : Family (reanchor G z) Motion) (N : ℕ → ℕ),
      Tested (reanchor G z) L (evenScale j) lam u p N}) :
    G.proj (D L G.t₀ j) = 0 ∧ G.proj (ScaledLimits.U L G.t₀ j) = 0 :=
  even_resonance prop hl hg hj ho hk hlam hz
    (ht.mono fun z h => ⟨shift_sampling hs z, shift_primitive hp z, h⟩)


end PrimePeriod.Passage.Resonance

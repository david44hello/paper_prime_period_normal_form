-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.RigidityVariation
public import PrimePeriod.RigidityOrders
public import PrimePeriod.RigidityProfile
public import PrimePeriod.RigidityHeight
public import PrimePeriod.RigidityEnergy
public import PrimePeriod.RigidityJacobi
public import PrimePeriod.RigidityContinuation
public import PrimePeriod.RigidityCompact
public import PrimePeriod.RigidityLinearization
public import PrimePeriod.RigidityEndpoint
public import PrimePeriod.RigidityShooting
public import PrimePeriod.RigidityTransport
public import PrimePeriod.RigidityUniform

/-!
# Real stationary loops, Proposition 2.1

The input is `FormalHyp`. Each witness uses displacement u and momentum P = r z.
Both are genuine power series, and the action test uses twice the integrand
after division by r². `Shot.unique` needs only the two Dirichlet conditions.

`proposition21_of_flows` is the most detailed conditional reduction.
Its inputs, besides the imported `Crossing.Lemma31`, are the following Props.

* `InitialFlowGap` and `TaylorGap` concern the Cauchy flow and Taylor expansion.
* `LiftGap` concerns the analytic chart and the two physical families.
* `ReturnMapGap` supplies analytic initial-value data for the limiting orbit.
* `FieldGap`, `CornerGap`, `RiseGap`, `SideGap` and `StrictGap` concern
  the primitive of the slope field, the regularity of J and the three cost estimates.

The propositions `UpperGap`, `MinimumGap` and `CompactnessGap` are discharged
by `upper_energy`, `minimum_energy` and `endpoint_compactness`. The intermediate
interfaces `ShootingGap`, `StraighteningGap` and `ContinuationGap` are retained
for use with independent proofs of the corresponding steps.
-/

@[expose] public section

noncomputable section
namespace PrimePeriod.Rigidity

open PowerSeries
open scoped Interval

/-- Formal displacement and reduced momentum are power series in the amplitude r.
For the positive stiffness in Proposition 2.1, the momentum for the
negated action is P = r z. -/
abbrev Series := PowerSeries ℝ

/-- For f analytic at zero and a displacement of zero constant term, this
evaluates the Taylor expansion by a finite sum at each order. -/
def jet (f : ℝ → ℝ) (u : Series) : Series :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n+1),
    iteratedDeriv k f 0 / (k.factorial : ℝ) * coeff n (u ^ k)

@[simp] theorem jet_zero (f : ℝ → ℝ) (u : Series) : coeff 0 (jet f u) = f 0 := by
  simp [jet]

theorem jet_one (f : ℝ → ℝ) (u : Series) :
    coeff 1 (jet f u) = deriv f 0 * coeff 1 u := by
  simp [jet, Finset.sum_range_succ]

/-- Agreement through order n, inclusive. -/
def Agree (n : ℕ) (s t : Series) := ∀ k ≤ n, coeff k s = coeff k t

variable {n : ℕ} {a b c d : Series}

theorem Agree.mul (ha : Agree n a b) (hc : Agree n c d) : Agree n (a*c) (b*d) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have h : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [ha i (by omega), hc j (by omega)]

theorem Agree.pow (ha : Agree n a b) (k : ℕ) : Agree n (a^k) (b^k) := by
  induction k with
  | zero => simp [Agree]
  | succ k ih => simpa only [pow_succ] using ih.mul ha

theorem Agree.jet_eq (hu : Agree n a b) (f : ℝ → ℝ) : Agree n (jet f a) (jet f b) := by
  intro i hi
  simp only [jet, coeff_mk]
  exact Finset.sum_congr rfl fun j _ => by rw [hu.pow j i hi]

theorem coeff_mul_delta (n : ℕ) (a b : Series) (h : ∀ k < n, coeff k b = 0) :
    coeff n (a*b) = coeff 0 a * coeff n b := by
  rw [coeff_mul, Finset.sum_eq_single (0,n)]
  · rintro ⟨i,j⟩ hij hne
    have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : j < n := by
      by_contra! hge
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [h j hj]
  · simp

/-- Coefficients of the reciprocal mass, scaled drift, quadratic force,
linear force and potential force, all as functions of the displacement. -/
def invMass (A : ℝ → ℝ) (x v : ℝ) := (A (x+v))⁻¹
def drift (C : ℝ → ℝ) (μ x v : ℝ) := Real.exp (μ*v) * C (x+v)
def pot (B : ℝ → ℝ) (μ x v : ℝ) := Real.exp (((2 : ℕ) : ℝ)*μ*v) * B (x+v)
def quad (A : ℝ → ℝ) (x v : ℝ) := deriv A (x+v) / (((2 : ℕ) : ℝ) * A (x+v)^2)
def linear (C : ℝ → ℝ) (μ x v : ℝ) :=
  Real.exp (μ*v) * (deriv C (x+v) + μ*C (x+v))
def source (B : ℝ → ℝ) (μ x v : ℝ) :=
  Real.exp (((2 : ℕ) : ℝ)*μ*v) * (deriv B (x+v) + ((2 : ℕ) : ℝ)*μ*B (x+v)) / ((2 : ℕ) : ℝ)

def speed (A C : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (invMass A x) u * z + jet (drift C μ x) u

def force (A C B : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (quad A x) u * z^2 - jet (linear C μ x) u * z - jet (source B μ x) u

/-- Under the data and displacement conditions of Proposition 2.1 the velocity
equation gives twice the original Lagrangian divided by r² in this form. -/
def value (A B : ℝ → ℝ) (μ x : ℝ) (u z : Series) :=
  jet (pot B μ x) u - jet (invMass A x) u * z^2

/-- The Euler–Lagrange system u' = r speed, z' = r force. The displacement
has zero constant coefficient and is zero at both endpoints. -/
structure Shot (A C B : ℝ → ℝ) (T μ y : ℝ) where
  u : ℝ → Series
  z : ℝ → Series
  base : ∀ x, coeff 0 (u x) = 0
  left : u y = 0
  right : u (y+T) = 0
  du : ∀ n x, HasDerivAt (fun t => coeff n (u t))
    (coeff n (X * speed A C μ x (u x) (z x))) x
  dz : ∀ n x, HasDerivAt (fun t => coeff n (z t))
    (coeff n (X * force A C B μ x (u x) (z x))) x

/-- A single pair of periodic series for all orders. With the data of
Proposition 2.1 the integrals express coefficientwise zero action. -/
structure FormalLoop (A C B : ℝ → ℝ) (T μ y : ℝ) extends Shot A C B T μ y where
  perU : Function.Periodic u T
  perZ : Function.Periodic z T
  action : ∀ n, (∫ x in (0:ℝ)..T, coeff n (value A B μ x (u x) (z x))) = 0

def FormalHyp (A C B : ℝ → ℝ) (T μ : ℝ) : Prop :=
  Dense {y | Nonempty (FormalLoop A C B T μ y)}

variable {A C B : ℝ → ℝ} {T μ y : ℝ}

theorem force_eq (hu : Agree n a b) (hz : Agree n c d) (A C B : ℝ → ℝ) (μ x : ℝ) :
    coeff n (force A C B μ x a c) = coeff n (force A C B μ x b d) := by
  simp only [force, map_sub]
  rw [((hu.jet_eq _).mul (hz.pow 2)) n le_rfl, ((hu.jet_eq _).mul hz) n le_rfl,
    hu.jet_eq _ n le_rfl]

theorem speed_diff (hu : Agree n a b) (hz : ∀ k < n, coeff k c = coeff k d)
    (A C : ℝ → ℝ) (μ x : ℝ) :
    coeff n (speed A C μ x a c) - coeff n (speed A C μ x b d) =
      (A x)⁻¹ * (coeff n c - coeff n d) := by
  have hδ : ∀ k < n, coeff k (c-d) = 0 := fun k hk => by rw [map_sub, hz k hk, sub_self]
  have hd : Agree n d d := fun _ _ => rfl
  have h := coeff_mul_delta n (jet (invMass A x) a) (c-d) hδ
  rw [jet_zero, invMass, add_zero, mul_sub, map_sub, map_sub] at h
  simp only [speed, map_add]
  rw [hu.jet_eq (drift C μ x) n le_rfl, ← ((hu.jet_eq (invMass A x)).mul hd) n le_rfl]
  simpa only [add_sub_add_right_eq_sub] using h

theorem constant_of_dzero {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) x y

/-- The homogeneous anchored kinetic problem has only the zero solution. -/
theorem kinetic_unique (hT : 0 < T) (hA : ∀ x, 0 < A x) (u z : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u ((A x)⁻¹ * z x) x)
    (hz : ∀ x, HasDerivAt z 0 x)
    (hy : u y = 0) (hend : u (y+T) = 0) : (∀ x, u x = 0) ∧ (∀ x, z x = 0) := by
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right y hT)
    hcont.continuousOn (hy.trans hend.symm) (fun x _ => hu x)
  have hzt : z t = 0 := (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (hA t).ne')
  have hzero (x : ℝ) : z x = 0 := (constant_of_dzero hz x t).trans hzt
  have hu0 (x : ℝ) : HasDerivAt u 0 x := by simpa [hzero] using hu x
  exact ⟨fun x => (constant_of_dzero hu0 x y).trans hy, hzero⟩

/-- Formal uniqueness for Dirichlet shooting. No momentum endpoint matching
or action hypothesis is used. -/
theorem Shot.unique (hT : 0 < T) (hA : ∀ x, 0 < A x) (s t : Shot A C B T μ y) :
    s.u = t.u ∧ s.z = t.z := by
  have aux (n : ℕ) : (∀ x, Agree n (s.u x) (t.u x)) ∧
      (∀ x k, k < n → coeff k (s.z x) = coeff k (t.z x)) := by
    induction n with
    | zero =>
      exact ⟨fun x k hk => by simp [Nat.eq_zero_of_le_zero hk, s.base, t.base],
        fun _ _ hk => by omega⟩
    | succ n ih =>
      obtain ⟨hu,hz⟩ := ih
      have hp (x : ℝ) : HasDerivAt (fun r => coeff n (s.z r) - coeff n (t.z r)) 0 x := by
        have h := (s.dz n x).fun_sub (t.dz n x)
        cases n with
        | zero => simpa only [coeff_zero_X_mul, sub_self] using h
        | succ k =>
          have he := force_eq (n := k) (fun j hj => hu x j (by omega))
            (fun j hj => hz x j (by omega)) A C B μ x
          simpa only [coeff_succ_X_mul, he, sub_self] using h
      have hv (x : ℝ) : HasDerivAt
          (fun r => coeff (n+1) (s.u r) - coeff (n+1) (t.u r))
          ((A x)⁻¹ * (coeff n (s.z x) - coeff n (t.z x))) x := by
        simpa only [coeff_succ_X_mul, speed_diff (hu x) (hz x)] using
          (s.du (n+1) x).fun_sub (t.du (n+1) x)
      obtain ⟨hv0,hp0⟩ := kinetic_unique (y := y) hT hA _ _ hv hp
        (by simp [s.left,t.left]) (by simp [s.right,t.right])
      constructor
      · intro x k hk
        by_cases h : k = n+1
        · exact h.symm ▸ sub_eq_zero.mp (hv0 x)
        · exact hu x k (by omega)
      · intro x k hk
        by_cases h : k = n
        · exact h.symm ▸ sub_eq_zero.mp (hp0 x)
        · exact hz x k (by omega)
  exact ⟨funext fun x => PowerSeries.ext fun n => (aux n).1 x n le_rfl,
         funext fun x => PowerSeries.ext fun n => (aux (n+1)).2 x n (Nat.lt_succ_self n)⟩

open intervalIntegral

/-- Zero integral forces pointwise vanishing on the entire periodic extension. -/
theorem periodic_zero {f : ℝ → ℝ} (hT : 0 < T) (hp : Function.Periodic f T)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hi : (∫ x in (0:ℝ)..T, f x) = 0) :
    ∀ x, f x = 0 := by
  intro x
  by_contra h
  have hlt := lt_add_of_pos_right x hT
  have pos := intervalIntegral.integral_pos hlt hc.continuousOn (fun t _ => hn t)
    ⟨x, ⟨le_rfl,hlt.le⟩, (hn x).lt_of_ne (Ne.symm h)⟩
  rw [hp.intervalIntegral_add_eq x 0, zero_add, hi] at pos
  exact lt_irrefl _ pos

theorem vanishing_H (hT : 0 < T) (hA : ∀ x, 0 < A x)
    (hBc : Continuous B) (hBp : Function.Periodic B T)
    (hB : (∫ x in (0:ℝ)..T, B x) = 0) (h : ∀ x, A x * C x ^ 2 - B x = 0) :
    C = 0 ∧ B = 0 := by
  have hz := periodic_zero hT hBp hBc
    (fun x => (sub_eq_zero.mp (h x)) ▸ mul_nonneg (hA x).le (sq_nonneg (C x))) hB
  refine ⟨funext fun x => ?_, funext hz⟩
  have he := (sub_eq_zero.mp (h x)).trans (hz x)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hA x).ne')

theorem coeff0_mul (a b : Series) : coeff 0 (a*b) = coeff 0 a * coeff 0 b :=
  coeff_mul_delta 0 a b (by simp)

theorem FormalLoop.first (s : FormalLoop A C B T μ y) (hT : 0 < T)
    (hA : ∀ x, 0 < A x) (hcA : Continuous A) (hcC : Continuous C)
    (hm : (∫ x in (0:ℝ)..T, C x) = 0) :
    (∀ x, coeff 0 (s.z x) = 0) ∧
    (∀ x, HasDerivAt (fun t => coeff 1 (s.u t)) (C x) x) ∧
    (∫ x in (0:ℝ)..T, B x) = 0 := by
  have hz (x : ℝ) : HasDerivAt (fun t => coeff 0 (s.z t)) 0 x := by
    simpa only [coeff_zero_X_mul] using s.dz 0 x
  have hz' (x : ℝ) : coeff 0 (s.z x) = coeff 0 (s.z 0) := constant_of_dzero hz x 0
  have hu (x : ℝ) : HasDerivAt (fun t => coeff 1 (s.u t))
      ((A x)⁻¹ * coeff 0 (s.z 0) + C x) x := by
    have h := s.du (0+1) x
    rw [coeff_succ_X_mul, speed, map_add, coeff0_mul, jet_zero, jet_zero, hz' x] at h
    simpa [invMass, drift] using h
  have hi : IntervalIntegrable (fun t => (A t)⁻¹) MeasureTheory.volume 0 T :=
    (hcA.inv₀ (fun t => (hA t).ne')).intervalIntegrable _ _
  have hj := hcC.intervalIntegrable (0:ℝ) T (μ := MeasureTheory.volume)
  have ht := integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
    ((hi.mul_const (coeff 0 (s.z 0))).add hj)
  have huT : s.u T = s.u 0 := by simpa using s.perU 0
  rw [huT, sub_self, integral_add (hi.mul_const _) hj, integral_mul_const, hm, add_zero] at ht
  have pos := intervalIntegral_pos_of_pos hi (fun x => inv_pos.mpr (hA x)) hT
  have z0 := (mul_eq_zero.mp ht).resolve_left pos.ne'
  refine ⟨fun x => (hz' x).trans z0, fun x => by simpa [z0] using hu x, ?_⟩
  have zero (x : ℝ) : coeff 0 (s.z x) = 0 := (hz' x).trans z0
  have h := s.action 0
  simp only [value, map_sub, pow_two, coeff0_mul, jet_zero, zero] at h
  simpa [pot] using h


/-- Second coefficient when the first displacement vanishes. -/
theorem coeff2_sq (u : Series) (h : coeff 0 u = 0) :
    coeff 2 (u^2) = coeff 1 u ^ 2 := by
  have hd : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := rfl
  rw [pow_two, coeff_mul, hd]
  simp only [Finset.sum_insert (by simp : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by simp : (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton, h, zero_mul, mul_zero, zero_add, add_zero, pow_two]

theorem jet_two (f : ℝ → ℝ) (u : Series) (h : coeff 0 u = 0) (h' : coeff 1 u = 0) :
    coeff 2 (jet f u) = deriv f 0 * coeff 2 u := by
  simp [jet, Finset.sum_range_succ, coeff2_sq u h, h']

theorem coeff2_mass (u z : Series) (h : coeff 0 z = 0) :
    coeff 2 (u * z^2) = coeff 0 u * coeff 1 z ^ 2 := by
  have hs (k : ℕ) (hk : k < 2) : coeff k (z^2) = 0 := by
    interval_cases k
    · rw [pow_two, coeff0_mul, h, zero_mul]
    · rw [pow_two, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, h, mul_zero, add_zero]
  rw [coeff_mul_delta 2 u _ hs, coeff2_sq z h]

theorem drift_deriv (hc : Differentiable ℝ C) (μ x : ℝ) :
    deriv (drift C μ x) 0 = deriv C x + μ * C x := by
  have he := ((hasDerivAt_id' (0:ℝ)).const_mul μ).exp
  have hg := (hc (x+0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  have hd := (he.fun_mul hg).deriv
  unfold drift
  simpa [Function.comp_def, add_comm] using hd

theorem FormalLoop.second (s : FormalLoop A C B T μ y)
    (hc : Differentiable ℝ C) (hz : ∀ x, coeff 0 (s.z x) = 0) (x : ℝ) :
    HasDerivAt (fun t => coeff 2 (s.u t))
      ((A x)⁻¹ * coeff 1 (s.z x) + (deriv C x + μ*C x) * coeff 1 (s.u x)) x ∧
    HasDerivAt (fun t => coeff 1 (s.z t)) (-(deriv B x + 2*μ*B x) / 2) x := by
  constructor
  · have h := s.du (1+1) x
    rw [coeff_succ_X_mul, speed, map_add, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, jet_zero, hz, jet_one (drift C μ x), drift_deriv hc] at h
    simpa [invMass, mul_comm] using h
  · have h := s.dz (0+1) x
    simp only [coeff_succ_X_mul, force, map_sub, coeff0_mul, pow_two, hz, jet_zero] at h
    rw [neg_div]
    simpa [source] using h

/-- A periodic derivative integrates to zero. -/
theorem cycle_deriv {f g : ℝ → ℝ} (hp : Function.Periodic f T)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (∫ x in (0:ℝ)..T, g x) = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (by simpa using hp 0)

/-- An action coefficient which is a derivative plus a nonnegative kinetic
energy forces the corresponding momentum coefficient to vanish. -/
theorem energy_zero (hT : 0 < T) (hA : ∀ x, 0 < A x)
    (hcA : Continuous A) (hpA : Function.Periodic A T)
    {z g f : ℝ → ℝ} (hz : Continuous z) (hpz : Function.Periodic z T)
    (hp : Function.Periodic f T) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x - (A x)⁻¹ * z x ^ 2) x)
    (hi : (∫ x in (0:ℝ)..T, g x) = 0) : ∀ x, z x = 0 := by
  have hk : Continuous (fun x => (A x)⁻¹ * z x ^ 2) :=
    (hcA.inv₀ (fun x => (hA x).ne')).mul (hz.pow 2)
  have he := cycle_deriv hp hd (hg.sub hk)
  rw [integral_sub (hg.intervalIntegrable _ _) (hk.intervalIntegrable _ _), hi, zero_sub,
    neg_eq_zero] at he
  have hp' : Function.Periodic (fun x => (A x)⁻¹ * z x ^ 2) T := by
    intro x
    simp only [hpA x, hpz x]
  have ha := periodic_zero hT hp' hk
    (fun t => mul_nonneg (inv_pos.mpr (hA t)).le (sq_nonneg _)) he
  exact fun x => sq_eq_zero_iff.mp ((mul_eq_zero.mp (ha x)).resolve_left
    (inv_pos.mpr (hA x)).ne')

/-- Common assumptions for the real rigidity proposition. -/
structure Data (A C B : ℝ → ℝ) (T μ : ℝ) : Prop where
  period : 0 < T
  exponent : μ ≠ 0
  positive : ∀ x, 0 < A x
  regA : AnalyticOnNhd ℝ A Set.univ
  regC : AnalyticOnNhd ℝ C Set.univ
  regB : AnalyticOnNhd ℝ B Set.univ
  perA : Function.Periodic A T
  perC : Function.Periodic C T
  perB : Function.Periodic B T
  meanC : (∫ x in (0:ℝ)..T, C x) = 0
  meanB : (∫ x in (0:ℝ)..T, B x) = 0

theorem Data.contA (h : Data A C B T μ) : Continuous A :=
  continuous_iff_continuousAt.mpr fun x => (h.regA x trivial).continuousAt

theorem Data.diffC (h : Data A C B T μ) : Differentiable ℝ C :=
  fun x => (h.regC x trivial).differentiableAt

theorem Data.diffB (h : Data A C B T μ) : Differentiable ℝ B :=
  fun x => (h.regB x trivial).differentiableAt

theorem Shot.contU (s : Shot A C B T μ y) (n : ℕ) : Continuous (fun t => coeff n (s.u t)) :=
  continuous_iff_continuousAt.mpr fun x => (s.du n x).continuousAt

theorem Shot.contZ (s : Shot A C B T μ y) (n : ℕ) : Continuous (fun t => coeff n (s.z t)) :=
  continuous_iff_continuousAt.mpr fun x => (s.dz n x).continuousAt

/-- Pure drift. The fourth action coefficient kills z₁. Integrating the
second velocity equation by parts then kills the mean square of C. -/
theorem pure_drift (h : Data A C B T μ) (s : FormalLoop A C B T μ y)
    (hB : B = 0) : C = 0 := by
  obtain ⟨hz,hu,_⟩ := s.first h.period h.positive h.contA h.diffC.continuous h.meanC
  have h2 := s.second h.diffC hz
  have hi := s.action 2
  have hv (x : ℝ) : coeff 2 (value A B μ x (s.u x) (s.z x)) =
      -((A x)⁻¹ * coeff 1 (s.z x) ^ 2) := by
    have he : pot B μ x = 0 := by ext; simp [pot, hB]
    rw [value, map_sub, coeff2_mass _ _ (hz x), jet_zero, he]
    simp [jet, invMass]
  simp only [hv, integral_neg, neg_eq_zero] at hi
  have hpz : Function.Periodic (fun t => coeff 1 (s.z t)) T := fun x => by simp only [s.perZ x]
  have hk : Continuous (fun x => (A x)⁻¹ * coeff 1 (s.z x) ^ 2) :=
    (h.contA.inv₀ (fun x => (h.positive x).ne')).mul ((s.contZ 1).pow 2)
  have hz1 := energy_zero h.period h.positive h.contA h.perA (s.contZ 1) hpz
    (f := fun _ => 0) (fun _ => rfl) hk
    (fun x => by simpa only [sub_self] using hasDerivAt_const x (0:ℝ)) hi
  let F := fun t => coeff 1 (s.u t) * C t +
    μ/2 * (coeff 1 (s.u t))^2 - coeff 2 (s.u t)
  have hp : Function.Periodic F T := fun x => by simp only [F, s.perU x, h.perC x]
  have hd (x : ℝ) : HasDerivAt F (C x ^ 2) x := by
    have hd' := (((hu x).mul (h.diffC x).hasDerivAt).fun_add
      (((hu x).pow 2).const_mul (μ/2))).fun_sub (h2 x).1
    convert hd' using 1
    rw [hz1]
    ring
  have he := cycle_deriv hp hd (h.diffC.continuous.pow 2)
  have hpC : Function.Periodic (fun t => C t ^ 2) T := fun x => by simp only [h.perC x]
  have hv0 := periodic_zero h.period hpC (h.diffC.continuous.pow 2) (fun _ => sq_nonneg _) he
  exact funext fun x => sq_eq_zero_iff.mp (hv0 x)

/-- The only periodic solution of f' + k f = 0 for k ≠ 0 is zero. -/
theorem periodic_decay {k : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hk : k ≠ 0)
    (hp : Function.Periodic f T) (hf : ∀ x, HasDerivAt f (-k * f x) x) : f = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.exp (k*t) * f t) 0 x := by
    convert (((hasDerivAt_id' x).const_mul k).exp.mul (hf x)) using 1
    ring
  have h := constant_of_dzero hd T 0
  simp only [show f T = f 0 by simpa using hp 0, mul_zero, Real.exp_zero, one_mul] at h
  have hn : Real.exp (k*T) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun he => mul_ne_zero hk hT.ne'
      (Real.exp_injective (he.trans Real.exp_zero.symm))
  have h0 := (mul_eq_zero.mp (show (Real.exp (k*T) - 1) * f 0 = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left hn
  refine funext fun x => ?_
  have hx := constant_of_dzero hd x 0
  rw [h0, mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

/-- Pure potential. Testing the linearized equation against its displacement
is integration of the derivative of -2 u₂ z₁. -/
theorem pure_potential (h : Data A C B T μ) (s : FormalLoop A C B T μ y)
    (hC : C = 0) : B = 0 := by
  obtain ⟨hz,hu,_⟩ := s.first h.period h.positive h.contA h.diffC.continuous h.meanC
  have h2 := s.second h.diffC hz
  have hu0 (x : ℝ) : HasDerivAt (fun t => coeff 1 (s.u t)) 0 x := by
    simpa [hC] using hu x
  have hu1 (x : ℝ) : coeff 1 (s.u x) = 0 := by
    rw [constant_of_dzero hu0 x y, s.left, map_zero]
  let g := fun x => (deriv B x + 2*μ*B x) * coeff 2 (s.u x) -
    (A x)⁻¹ * coeff 1 (s.z x) ^ 2
  have hv (x : ℝ) : coeff 2 (value A B μ x (s.u x) (s.z x)) = g x := by
    rw [value, map_sub, coeff2_mass _ _ (hz x), jet_zero, jet_two _ _ (s.base x) (hu1 x)]
    change deriv (drift B (2*μ) x) 0 * _ - _ = _
    rw [drift_deriv h.diffB]
    simp only [g, invMass, add_zero]
  have hi := s.action 2
  simp only [hv] at hi
  have hc : Continuous (deriv B) :=
    continuous_iff_continuousAt.mpr fun x => (h.regB x trivial).deriv.continuousAt
  have hg : Continuous g :=
    ((hc.add (continuous_const.mul h.diffB.continuous)).mul (s.contU 2)).sub
      ((h.contA.inv₀ (fun x => (h.positive x).ne')).mul ((s.contZ 1).pow 2))
  let F := fun x => -2 * (coeff 2 (s.u x) * coeff 1 (s.z x))
  have hp : Function.Periodic F T := fun x => by simp only [F, s.perU x, s.perZ x]
  have hd (x : ℝ) : HasDerivAt F (g x - (A x)⁻¹ * coeff 1 (s.z x) ^ 2) x := by
    convert (((h2 x).1.mul (h2 x).2).const_mul (-2)) using 1
    unfold g
    rw [hu1]
    ring
  have hpz : Function.Periodic (fun t => coeff 1 (s.z t)) T := fun x => by simp only [s.perZ x]
  have hz1 := energy_zero h.period h.positive h.contA h.perA (s.contZ 1) hpz hp hg hd hi
  apply periodic_decay h.period (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h.exponent) h.perB
  intro x
  have hl : HasDerivAt (fun t => coeff 1 (s.z t)) 0 x := by
    simp only [hz1]
    exact hasDerivAt_const _ _
  have he := (h2 x).2.unique hl
  convert (h.diffB x).hasDerivAt using 1
  linarith


open Filter Set
open scoped Topology

/-- A trace of the real shooting solution on a uniform amplitude interval. -/
def Trace (δ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, AnalyticOnNhd ℝ (f y) (Ioo (-δ) δ)) ∧
  ∀ r ∈ Ioo (-δ) δ, Continuous (fun y => f y r)

def residual (z : ℝ → ℝ → ℝ → ℝ) (T y r : ℝ) := z y r (y+T) - z y r y

def realValue (A B : ℝ → ℝ) (μ T : ℝ) (u z : ℝ → ℝ → ℝ → ℝ) (y r : ℝ) :=
  ∫ x in y..y+T, pot B μ x (u y r x) - invMass A x (u y r x) * (z y r x)^2

/-- Real Dirichlet shooting before the endpoint momentum and action tests.
Taylor identities are specified for the integrated and endpoint observables. -/
structure Shooting (A C B : ℝ → ℝ) (T μ : ℝ) where
  δ : ℝ
  pos : 0 < δ
  u : ℝ → ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ → ℝ
  regU : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) (y,r,x)
  regZ : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => z p.1 p.2.1 p.2.2) (y,r,x)
  shiftU : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) → u (y+T) r (x+T) = u y r x
  shiftZ : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) → z (y+T) r (x+T) = z y r x
  ends : ∀ y r, r ∈ Ioo (-δ) δ → u y r y = 0 ∧ u y r (y+T) = 0
  du : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    HasDerivAt (u y r) (r * (invMass A x (u y r x) * z y r x + drift C μ x (u y r x))) x
  dz : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    HasDerivAt (z y r) (r * (quad A x (u y r x) * (z y r x)^2 -
      linear C μ x (u y r x) * z y r x - source B μ x (u y r x))) x
  shot : ∀ y, Shot A C B T μ y
  tayU : ∀ y x, x ∈ Icc y (y+T) → ∀ n : ℕ, iteratedDeriv n (fun r => u y r x) 0 =
    n.factorial * coeff n ((shot y).u x)
  tayZ : ∀ y x, x ∈ Icc y (y+T) → ∀ n : ℕ, iteratedDeriv n (fun r => z y r x) 0 =
    n.factorial * coeff n ((shot y).z x)
  mismatchTrace : Trace δ (residual z T)
  actionTrace : Trace δ (realValue A B μ T u z)
  mismatchCoeff : ∀ y n, iteratedDeriv n (residual z T y) 0 = (n.factorial : ℝ) *
    (coeff n ((shot y).z (y+T)) - coeff n ((shot y).z y))
  actionCoeff : ∀ y n, iteratedDeriv n (realValue A B μ T u z y) 0 = (n.factorial : ℝ) *
    ∫ x in y..y+T, coeff n (value A B μ x ((shot y).u x) ((shot y).z x))

theorem Trace.zero {δ : ℝ} {f : ℝ → ℝ → ℝ} {S : Set ℝ} (hf : Trace δ f)
    (hδ : 0 < δ) (hd : Dense S) (hz : ∀ y ∈ S, ∀ n, iteratedDeriv n (f y) 0 = 0) :
    ∀ y r, r ∈ Ioo (-δ) δ → f y r = 0 := by
  intro y r hr
  have hI : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have hEq : EqOn (fun t => f t r) (fun _ => 0) S := by
    intro x hx
    have ht : analyticOrderAt (f x) 0 = ⊤ := by
      by_contra hn
      have hle : ((analyticOrderNatAt (f x) 0 + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f x) 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.1 x 0 hI)).mpr
          (fun i _ => hz x hx i)
      have hne : ((analyticOrderNatAt (f x) 0 + 1 : ℕ) : ℕ∞) ≤
          (analyticOrderNatAt (f x) 0 : ℕ∞) := hle.trans_eq (Nat.cast_analyticOrderNatAt hn).symm
      exact (Nat.not_succ_le_self _) (by exact_mod_cast hne)
    exact (hf.1 x).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_Ioo hI (analyticOrderAt_eq_top.mp ht) hr
  exact hEq.closure (hf.2 r hr) continuous_const (hd y)

/-- Both signs of the amplitude, at every starting phase, from dense formal tests. -/
theorem Shooting.closed (s : Shooting A C B T μ) (h : Data A C B T μ)
    (hf : FormalHyp A C B T μ) :
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → residual s.z T y r = 0) ∧
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → realValue A B μ T s.u s.z y r = 0) := by
  constructor
  · apply s.mismatchTrace.zero s.pos hf
    rintro y ⟨l⟩ n
    obtain ⟨_,hz⟩ := Shot.unique h.period h.positive (s.shot y) l.toShot
    rw [s.mismatchCoeff, hz, l.perZ y, sub_self, mul_zero]
  · apply s.actionTrace.zero s.pos hf
    rintro y ⟨l⟩ n
    obtain ⟨hu,hz⟩ := Shot.unique h.period h.positive (s.shot y) l.toShot
    have hp : Function.Periodic (fun x => coeff n (value A B μ x (l.u x) (l.z x))) T := by
      intro x
      have hpot : pot B μ (x+T) = pot B μ x := by
        funext v
        rw [pot,pot,add_right_comm,h.perB (x+v)]
      have hi : invMass A (x+T) = invMass A x := by
        funext v
        rw [invMass,invMass,add_right_comm,h.perA (x+v)]
      simp only [value, hpot, hi, l.perU x, l.perZ x]
    rw [s.actionCoeff,hu,hz,hp.intervalIntegral_add_eq y 0,zero_add,l.action n,mul_zero]

/-- Analytic Dirichlet shooting and termwise Taylor calculus. -/
def ShootingGap : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → Nonempty (Shooting A C B T μ)

/-- Reflect the original arguments only when μ is negative. -/
def orient (μ x : ℝ) := if 0 < μ then x else -x

/-- The precise straightening data of §2.1, including the reflected case. -/
structure Chart (A C B : ℝ → ℝ) (T μ : ℝ) where
  a : ℝ
  pos : 0 < a
  f : ℝ → ℝ
  F : ℝ → ℝ
  norm : f 0 = 0
  shift : ∀ x, f (x+T) = f x + T
  diffeo : Function.Bijective f
  df : ∀ x, HasDerivAt f (Real.sqrt (A (orient μ x))/a) x
  perF : Function.Periodic F T
  dF : ∀ x, HasDerivAt F (A (orient μ x)*C (orient μ x) - |μ| * F x) x
  V : ℝ → ℝ
  H : ℝ → ℝ
  W : ℝ → ℝ
  vdef : ∀ x, V (f x) = A (orient μ x) / (2*a^2)
  hdef : ∀ x, H (f x) = Real.exp (|μ| * (x-f x))^2 *
    (A (orient μ x) * C (orient μ x)^2 - B (orient μ x)) / a^2
  wdef : ∀ x, W (f x) = Real.exp (|μ| * (x-f x)) * deriv F x / a^2
  regular : Regular |μ| T V H W

def Chart.cost (q : Chart A C B T μ) :=
  (∫ x in (0:ℝ)..T, A x) / q.a^2

/-- Translate the small closed solutions, straighten and parametrize by Y(0). -/
def StraighteningGap : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → ∀ s : Shooting A C B T μ,
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → residual s.z T y r = 0) →
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → realValue A B μ T s.u s.z y r = 0) →
    ∃ q : Chart A C B T μ, Small |μ| T q.cost q.V q.H q.W ∧ Small |μ| T q.cost q.V q.H (-q.W)

theorem Chart.vanish (q : Chart A C B T μ) (h : Data A C B T μ) (he : q.H = 0) :
    C = 0 ∧ B = 0 := by
  apply vanishing_H h.period h.positive h.diffB.continuous h.perB h.meanB
  intro x
  have hx : orient μ (orient μ x) = x := by unfold orient; split <;> simp
  have hz := q.hdef (orient μ x)
  rw [he,hx,Pi.zero_apply] at hz
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right
    (pow_ne_zero 2 q.pos.ne'))).resolve_left (pow_ne_zero 2 (Real.exp_pos _).ne')

theorem orient_periodic (hp : Function.Periodic A T) (μ : ℝ) :
    Function.Periodic (A ∘ orient μ) T := by
  unfold orient
  split_ifs with hm
  · exact hp
  · intro x
    simp only [Function.comp_apply,neg_add]
    simpa only [add_comm] using hp.neg (-x)

theorem orient_integral (hp : Function.Periodic A T) (μ : ℝ) :
    (∫ x in (0:ℝ)..T, (A ∘ orient μ) x) = ∫ x in (0:ℝ)..T, A x := by
  by_cases hm : 0 < μ
  · simp [orient,hm]
  · simp only [Function.comp_apply,orient,ite_eq_right hm]
    rw [integral_comp_neg,neg_zero]
    simpa using hp.intervalIntegral_add_eq (-T) 0

theorem Chart.change (q : Chart A C B T μ) (h : Data A C B T μ) {σ : ℝ} (hs : σ^2 = 1) :
    Change |μ| T q.a σ (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ)
      q.f q.F q.V q.H (fun t => σ * q.W t) := by
  have ho : Differentiable ℝ (orient μ) := by
    unfold orient
    split_ifs <;> fun_prop
  have hd : Differentiable ℝ A := fun x => (h.regA x trivial).differentiableAt
  have hr : Regular |μ| T q.V q.H (fun t => σ*q.W t) :=
    ⟨q.regular.pos,h.period,q.regular.hV,q.regular.hH,
      fun x => analyticAt_const.mul (q.regular.hW x), q.regular.pV,q.regular.pH,
      fun t => by simp only [q.regular.pW t]⟩
  refine ⟨q.pos,fun x => h.positive _,hd.comp ho,h.diffC.comp ho,h.diffB.comp ho,
    orient_periodic h.perA μ,q.perF,q.df,q.dF,hr,?_⟩
  intro x y
  have he : Real.exp (|μ| * (y-x)) =
      Real.exp (|μ| * (q.f y - x)) * Real.exp (|μ| * (y-q.f y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [U,q.vdef,q.wdef,q.hdef,he,Function.comp_apply,mul_pow,hs]
  have hn := q.pos.ne'
  field_simp

/-- Construct the analytic chart and the translated,
reflected physical families at the two signs, with order near the negative end. -/
def LiftGap : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → ∀ s : Shooting A C B T μ,
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → residual s.z T y r = 0) →
    (∀ y r, r ∈ Ioo (-s.δ) s.δ → realValue A B μ T s.u s.z y r = 0) →
    ∃ q : Chart A C B T μ, (∀ x, AnalyticAt ℝ q.f x) ∧
      ∀ σ : ℝ, σ^2 = 1 → Nonempty (Lift |μ| T σ (A ∘ orient μ) (C ∘ orient μ) (B ∘ orient μ) q.f)

theorem straightening (lift : LiftGap) : StraighteningGap := by
  intro A C B T μ h s hres hval
  obtain ⟨q,hq,hfam⟩ := lift A C B T μ h s hres hval
  have both (σ : ℝ) (hs : σ^2 = 1) :
      Small |μ| T q.cost q.V q.H (fun x => σ*q.W x) := by
    obtain ⟨b⟩ := hfam σ hs
    have ht := (q.change h hs).small hq q.shift b
    rw [orient_integral h.perA] at ht
    exact ht
  refine ⟨q,by simpa using both 1 (by norm_num),?_⟩
  change Small |μ| T q.cost q.V q.H (fun x => -q.W x)
  simpa only [neg_one_mul] using both (-1) (by norm_num)

/-- Proposition 2.1, stated independently of the proof obligations. -/
def Proposition21 : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → FormalHyp A C B T μ → C = 0 ∧ B = 0

/-- General reduction. Lemma 3.1 is imported verbatim from CrossingBase.
UpperGap and MinimumGap are proved in RigidityEnergy. -/
theorem proposition21_of_estimates (cross : PrimePeriod.Crossing.Lemma31)
    (ha : ShootingGap) (hb : StraighteningGap) (hc : ContinuationGap)
    (hu : UpperGap) (hm : MinimumGap) (hf : FieldGap) (hj : CornerGap)
    (hr : RiseGap) (hs : SideGap) (hq : StrictGap) : Proposition21 := by
  intro A C B T μ h hformal
  obtain ⟨s⟩ := ha A C B T μ h
  obtain ⟨hres,hval⟩ := s.closed h hformal
  obtain ⟨q,h₁,h₂⟩ := hb A C B T μ h s hres hval
  exact q.vanish h (straight_rigidity cross hc hu hm hf hj hr hs hq q.regular h₁ h₂)

/-- Reduction with the energy and continuation arguments discharged down
to analytic return data. -/
theorem proposition21_of_return_map (cross : PrimePeriod.Crossing.Lemma31)
    (ha : ShootingGap) (hb : StraighteningGap) (hc : ReturnMapGap)
    (hf : FieldGap) (hj : CornerGap) (hr : RiseGap) (hs : SideGap) (hq : StrictGap) :
    Proposition21 :=
  proposition21_of_estimates cross ha hb (continuation_of_return_map hc)
    upper_energy minimum_energy hf hj hr hs hq

/-- Alternative interface when the straightening proof supplies physical
lifts. The change of the differential equation and action is automatic. -/
theorem proposition21_of_lifts (cross : PrimePeriod.Crossing.Lemma31)
    (ha : ShootingGap) (hb : LiftGap) (hc : ReturnMapGap)
    (hf : FieldGap) (hj : CornerGap) (hr : RiseGap) (hs : SideGap) (hq : StrictGap) :
    Proposition21 :=
  proposition21_of_return_map cross ha (straightening hb) hc hf hj hr hs hq


/-- Local analytic Cauchy flow in the variables v = u/r and z = P/r.
The free datum p is the initial value of z. There is no condition at y+T. -/
structure InitialFlow (A C B : ℝ → ℝ) (T μ : ℝ) where
  δ : ℝ
  pos : 0 < δ
  v : ((ℝ × ℝ) × ℝ) → ℝ → ℝ
  z : ((ℝ × ℝ) × ℝ) → ℝ → ℝ
  init : ∀ y r p, |r| < δ → |p| < δ → v ((y,r),p) y = 0 ∧ z ((y,r),p) y = p
  perV : ∀ y r p x, v ((y+T,r),p) (x+T) = v ((y,r),p) x
  perZ : ∀ y r p x, z ((y+T,r),p) (x+T) = z ((y,r),p) x
  regV : ∀ y r p x, |r| < δ → |p| < δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (Function.uncurry v) (((y,r),p),x)
  regZ : ∀ y r p x, |r| < δ → |p| < δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (Function.uncurry z) (((y,r),p),x)
  dv : ∀ y r p x, |r| < δ → |p| < δ → x ∈ Icc y (y+T) →
    let u := r * v ((y,r),p) x
    HasDerivAt (v ((y,r),p)) (invMass A x u * z ((y,r),p) x + drift C μ x u) x
  dz : ∀ y r p x, |r| < δ → |p| < δ → x ∈ Icc y (y+T) →
    let u := r * v ((y,r),p) x
    HasDerivAt (z ((y,r),p)) (r * (quad A x u * (z ((y,r),p) x)^2 -
      linear C μ x u * z ((y,r),p) x - source B μ x u)) x

def InitialFlow.endpoint (f : InitialFlow A C B T μ) (t : (ℝ × ℝ) × ℝ) :=
  f.v t (t.1.1 + T)

/-- The shooting derivative at the zero solution is the integral of 1/A.
In the rescaled variables the endpoint is exactly linear at r = 0. -/
theorem InitialFlow.zero_endpoint (f : InitialFlow A C B T μ) (h : Data A C B T μ)
    (y p : ℝ) (hp : |p| < f.δ) :
    f.endpoint ((y,0),p) = (∫ t in (0:ℝ)..T, (A t)⁻¹) * p := by
  have h0 : |(0:ℝ)| < f.δ := by simpa using f.pos
  have ht := lt_add_of_pos_right y h.period
  obtain ⟨hv,hz⟩ := f.init y 0 p h0 hp
  have hzc (x : ℝ) (hx : x ∈ Icc y (y+T)) : f.z ((y,0),p) x = p := by
    have hd (t : ℝ) (ht' : t ∈ uIcc y x) : HasDerivAt (f.z ((y,0),p)) 0 t := by
      rw [uIcc_of_le hx.1] at ht'
      simpa only [zero_mul] using f.dz y 0 p t h0 hp ⟨ht'.1,ht'.2.trans hx.2⟩
    have he := integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
    rw [hz] at he
    exact sub_eq_zero.mp (by simpa using he.symm)
  have hd (x : ℝ) (hx : x ∈ uIcc y (y+T)) :
      HasDerivAt (f.v ((y,0),p)) ((A x)⁻¹*p + C x) x := by
    rw [uIcc_of_le ht.le] at hx
    simpa [invMass,drift,hzc x hx] using f.dv y 0 p x h0 hp hx
  have hi : IntervalIntegrable (fun t => (A t)⁻¹) MeasureTheory.volume y (y+T) :=
    (h.contA.inv₀ (fun t => (h.positive t).ne')).intervalIntegrable _ _
  have hj := h.diffC.continuous.intervalIntegrable y (y+T) (μ := MeasureTheory.volume)
  have ht' := integral_eq_sub_of_hasDerivAt hd ((hi.mul_const p).add hj)
  have hpi : Function.Periodic (fun x => (A x)⁻¹) T :=
    fun x => by simp only [h.perA x]
  rw [hv,sub_zero,integral_add (hi.mul_const p) hj, integral_mul_const,
    hpi.intervalIntegral_add_eq y 0,h.perC.intervalIntegral_add_eq y 0,zero_add,h.meanC,add_zero] at ht'
  exact ht'.symm

theorem InitialFlow.initialMap (f : InitialFlow A C B T μ) (h : Data A C B T μ) :
    InitialMap T f.endpoint := by
  have h0 : |(0:ℝ)| < f.δ := by simpa using f.pos
  have hreg (y : ℝ) : AnalyticAt ℝ f.endpoint ((y,0),0) := by
    have hv := f.regV y 0 0 (y+T) h0 h0 ⟨le_add_of_nonneg_right h.period.le,le_rfl⟩
    have ha : AnalyticAt ℝ (fun t : (ℝ × ℝ) × ℝ => (t,t.1.1 + T)) ((y,0),0) :=
      analyticAt_id.prod ((analyticAt_fst.comp analyticAt_fst).add analyticAt_const)
    exact hv.comp (f := fun t : (ℝ × ℝ) × ℝ => (t,t.1.1+T)) (x := ((y,0),0)) ha
  refine ⟨h.period,fun y r p => f.perV y r p (y+T),
    fun y => by rw [f.zero_endpoint h y 0 h0,mul_zero],hreg,fun y => ?_⟩
  let I := ∫ t in (0:ℝ)..T, (A t)⁻¹
  have hi : 0 < I := intervalIntegral_pos_of_pos
    (f := fun t => (A t)⁻¹) ((h.contA.inv₀ (fun t => (h.positive t).ne')).intervalIntegrable _ _)
      (fun t => inv_pos.mpr (h.positive t)) h.period
  have he : (fun p => f.endpoint ((y,0),p)) =ᶠ[𝓝 0] (fun p => I*p) := by
    filter_upwards [continuous_id'.continuousAt.abs.eventually (gt_mem_nhds h0)] with p hp
    exact f.zero_endpoint h y p hp
  have hd := (hreg y).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) (y,(0:ℝ))).prodMk (hasDerivAt_id' (0:ℝ)))
  have heq := hd.unique (((hasDerivAt_id' (0:ℝ)).const_mul I).congr_of_eventuallyEq he)
  rw [heq,mul_one]
  exact hi.ne'

/-- Separate the real shooting boundary problem from Taylor calculus. -/
structure Boundary (A C B : ℝ → ℝ) (T μ : ℝ) where
  δ : ℝ
  pos : 0 < δ
  u : ℝ → ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ → ℝ
  base : ∀ y x, u y 0 x = 0
  regU : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) (y,r,x)
  regZ : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => z p.1 p.2.1 p.2.2) (y,r,x)
  shiftU : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) → u (y+T) r (x+T) = u y r x
  shiftZ : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) → z (y+T) r (x+T) = z y r x
  ends : ∀ y r, r ∈ Ioo (-δ) δ → u y r y = 0 ∧ u y r (y+T) = 0
  du : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    HasDerivAt (u y r) (r * (invMass A x (u y r x) * z y r x + drift C μ x (u y r x))) x
  dz : ∀ y r x, r ∈ Ioo (-δ) δ → x ∈ Icc y (y+T) →
    HasDerivAt (z y r) (r * (quad A x (u y r x) * (z y r x)^2 -
      linear C μ x (u y r x) * z y r x - source B μ x (u y r x))) x

theorem InitialFlow.boundary (f : InitialFlow A C B T μ) (h : Data A C B T μ) :
    Nonempty (Boundary A C B T μ) := by
  obtain ⟨ε,hε,hD,p,_,hp⟩ := (f.initialMap h).solve f.pos
  let j := fun t : ℝ × ℝ × ℝ => (t.1,t.2.1)
  let K := fun t : ℝ × ℝ × ℝ => ((j t,p (j t)),t.2.2)
  have hk (y r x : ℝ) (hr : r ∈ Ioo (-ε) ε) : AnalyticAt ℝ K (y,r,x) := by
    have hj : AnalyticAt ℝ j (y,r,x) :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    exact (hj.prod ((hp y r (abs_lt.mpr hr)).1.comp (f := j) hj)).prod
      (analyticAt_snd.comp analyticAt_snd)
  refine ⟨ε,hε,(fun y r x => r*f.v ((y,r),p (y,r)) x),
    (fun y r x => f.z ((y,r),p (y,r)) x),fun _ _ => zero_mul _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y r x hr hx
    have hv := f.regV y r (p (y,r)) x ((abs_lt.mpr hr).trans_le hD) (hp y r (abs_lt.mpr hr)).2.1 hx
    exact (analyticAt_fst.comp analyticAt_snd).mul (hv.comp (f := K) (x := (y,r,x)) (hk y r x hr))
  · intro y r x hr hx
    have hz := f.regZ y r (p (y,r)) x ((abs_lt.mpr hr).trans_le hD) (hp y r (abs_lt.mpr hr)).2.1 hx
    exact hz.comp (f := K) (x := (y,r,x)) (hk y r x hr)
  · intro y r x hr _
    simp only [(hp y r (abs_lt.mpr hr)).2.2.2,f.perV]
  · intro y r x hr _
    simp only [(hp y r (abs_lt.mpr hr)).2.2.2,f.perZ]
  · intro y r hr
    obtain ⟨_,hpr,hg,_⟩ := hp y r (abs_lt.mpr hr)
    exact ⟨mul_eq_zero_of_right r (f.init y r _ ((abs_lt.mpr hr).trans_le hD) hpr).1,
      mul_eq_zero_of_right r hg⟩
  · intro y r x hr hx
    exact (f.dv y r _ x ((abs_lt.mpr hr).trans_le hD) (hp y r (abs_lt.mpr hr)).2.1 hx).const_mul r
  · intro y r x hr hx
    exact f.dz y r _ x ((abs_lt.mpr hr).trans_le hD) (hp y r (abs_lt.mpr hr)).2.1 hx

/-- Initial-value problem. Joint analytic dependence on initial data
and time on the single period, uniformly over the periodic phase. -/
def InitialFlowGap : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → Nonempty (InitialFlow A C B T μ)

/-- Taylor calculus. Expand the analytic boundary solution, extend the
triangular coefficient ODEs to the line, and differentiate the action integral. -/
def TaylorGap : Prop :=
  ∀ (A C B : ℝ → ℝ) (T μ : ℝ), Data A C B T μ → ∀ f : Boundary A C B T μ,
    ∃ s : Shooting A C B T μ, s.δ = f.δ ∧ s.u = f.u ∧ s.z = f.z

theorem shooting (hi : InitialFlowGap) (ht : TaylorGap) : ShootingGap := by
  intro A C B T μ h
  obtain ⟨f⟩ := hi A C B T μ h
  obtain ⟨b⟩ := f.boundary h
  obtain ⟨s,_⟩ := ht A C B T μ h b
  exact ⟨s⟩


/-- Detailed reduction exposing the residual initial flow and Taylor
hypotheses separately. For a direct proof of StraighteningGap one can
instead use proposition21_of_return_map with shooting hi ht. -/
theorem proposition21_of_flows (cross : PrimePeriod.Crossing.Lemma31)
    (hi : InitialFlowGap) (ht : TaylorGap) (hl : LiftGap) (hc : ReturnMapGap)
    (hf : FieldGap) (hj : CornerGap) (hr : RiseGap) (hs : SideGap) (hq : StrictGap) :
    Proposition21 :=
  proposition21_of_lifts cross (shooting hi ht) hl hc hf hj hr hs hq

end PrimePeriod.Rigidity

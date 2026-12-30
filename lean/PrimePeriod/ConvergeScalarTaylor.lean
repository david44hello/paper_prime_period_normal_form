-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PrimePeriod.ConvergeModes

@[expose] public section
noncomputable section

namespace PrimePeriod.Converge
open Set Metric Filter Topology
open scoped NNReal


/-! Taylor coefficients of a real polynomial substituted into the analytic
Wiener map. Each coefficient only uses a finite prefix of the formal series. -/

def realCoeff (g : ℝ → ℝ) (j : ℕ) := (j.factorial:ℝ)⁻¹ * iteratedDeriv j g 0

lemma coeff_restrict {f : ℂ → ℂ} {g : ℝ → ℝ} (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ s : ℝ in 𝓝 0, f s = (g s : ℂ)) (j : ℕ) :
    coeff f j = (realCoeff g j : ℂ) := by
  have hh : (fun s : ℝ => (f s).re) =ᶠ[𝓝 0] g :=
    he.mono fun s hs => by simp [hs]
  have hg : AnalyticAt ℝ g 0 := (analyticAt_congr hh).mp
    (AnalyticAt.re_ofReal (by simpa using hf))
  have h₁ : iteratedDeriv j (Complex.ofRealCLM ∘ g) 0 = ((iteratedDeriv j g 0 : ℝ) : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      Complex.ofRealCLM.iteratedFDeriv_comp_left (hg.contDiffAt (n := j)) le_rfl]
    rfl
  have he' : (f ∘ Complex.ofRealCLM) =ᶠ[𝓝 (0:ℝ)] Complex.ofRealCLM ∘ g := he
  obtain ⟨p,r,hp⟩ := hf
  have hr : HasFPowerSeriesOnBall f (p.restrictScalars ℝ) (Complex.ofRealCLM 0) r := by
    rw [map_zero]; exact hp.restrictScalars
  have hs := hr.compContinuousLinearMap (u := Complex.ofRealCLM) (x := 0)
  have h₂ : iteratedDeriv j (f ∘ Complex.ofRealCLM) 0 = iteratedDeriv j f 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      ← hp.factorial_smul 1 j, ← hs.factorial_smul 1 j]
    simp [FormalMultilinearSeries.compContinuousLinearMap,
      FormalMultilinearSeries.restrictScalars]
  rw [coeff, realCoeff, ← h₂, he'.iteratedDeriv_eq j, h₁, smul_eq_mul]
  push_cast
  rfl

def pad {j : ℕ} (v : Fin j → State) (i : ℕ) := if hi : i < j then v ⟨i,hi⟩ else 0
def poly {j : ℕ} (v : Fin j → State) (z : ℂ) :=
  ∑ i ∈ Finset.range j, z ^ i • pad v i

lemma poly_analytic {j : ℕ} (v : Fin j → State) : AnalyticAt ℂ (poly v) 0 := by
  unfold poly
  refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
  exact (analyticAt_id.pow _).fun_smul analyticAt_const

lemma poly_coeff {j : ℕ} (v : Fin j → State) (i : ℕ) : coeff (poly v) i = pad v i := by
  refine coeff_of_sum zero_lt_one (fun z _ => ?_) i
  refine hasSum_sum_of_ne_finset_zero ?_
  intro n hn
  simp [pad, show ¬n < j from mt Finset.mem_range.mpr hn]

lemma poly_zero {j : ℕ} {v : Fin j → State} (hz : ∀ i : Fin j, i.val = 0 → v i = 0) :
    poly v 0 = 0 := by
  have hh : pad v 0 = 0 := by
    unfold pad
    split_ifs with h
    · exact hz _ rfl
    rfl
  simpa [coeff,hh] using poly_coeff v 0

lemma jet_poly {F : Nonlinearity} {U : Set ℂ} {t : ℂ} {j : ℕ}
    (h : TaylorRule U F (taylorJet F)) (ht : t ∈ U) {v : Fin j → State} (hz : poly v 0 = 0) :
    coeff (fun s => F t s (poly v s)) j = taylorJet F j t v := by
  rw [h.subst _ ht _ (poly_analytic _) hz]
  congr 1
  funext i
  simp [poly_coeff, pad, i.isLt]

def truncReal (u : Rows) (j : ℕ) (y t s : ℝ) :=
  ∑ i ∈ Finset.range j, s^i * u i y t

def reads (y : ℝ) (ρ : ℝ) (w : State) : ℂ × ℂ :=
  (evaluator ρ y w.1,evaluator ρ y w.2)

lemma poly_reads {j : ℕ} {v : Fin j → State} {u p : Rows} {y ρ t : ℝ}
    (h : ∀ i : Fin j, reads y ρ (v i) = ((u i y t : ℂ),(p i y t : ℂ))) (s : ℝ) :
    reads y ρ (poly v s) = ((truncReal u j y t s : ℂ),(truncReal p j y t s : ℂ)) := by
  have hv (i) (hi : i ∈ Finset.range j) :
      reads y ρ (pad v i) = ((u i y t : ℂ),(p i y t : ℂ)) := by
    rw [pad, dite_eq_left (Finset.mem_range.mp hi)]
    exact h _
  simp only [reads, poly, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    map_sum, map_smul, truncReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, smul_eq_mul]
  exact Prod.ext (Finset.sum_congr rfl fun i hi => congrArg ((s:ℂ)^i * ·)
    (congrArg Prod.fst (hv i hi))) (Finset.sum_congr rfl fun i hi => congrArg ((s:ℂ)^i * ·)
    (congrArg Prod.snd (hv i hi)))

end PrimePeriod.Converge

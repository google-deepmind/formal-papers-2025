module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2511_11394.BandGeometry
public import Papers.arxiv_2511_11394.Defs
public import Papers.arxiv_2511_11394.MetriplecticFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Periodic Integration by Parts and Functional Derivatives on the Brillouin Zone

This module formalizes the periodic integration by parts and functional-derivative calculus of
Bruno Mera and Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through Coupling to a
Markovian Bath* (`arXiv:2511.11394v2`, `arxiv_v2.tex:183-198`), using standard Lean axioms:

1. **Periodic integration by parts on $\mathrm{BZ}^2 = [0, 2\pi]^2$**: vanishing integrals of
   partial derivatives, scalar and matrix-trace integration by parts, and the anisotropic
   Laplacian Green identity.
2. **Scale invariance and functional derivatives**: scale invariance of $\mathrm{tr}_h(g)$ and
   $E_{\mathrm{D}}(P)$ under $h \mapsto c h$ ($c > 0$), Gateaux directional derivatives and
   smooth time-dependent derivatives of $E_{\mathrm{D}}(P)$ and the small-$\mathbf{q}$
   approximate Hartree-Fock energy $H_S^{\mathrm{approx}}[P]$, establishing
   $(2\pi)^2 \frac{\delta H_S}{\delta P(\mathbf{k})} = \lambda_T T(\mathbf{k}) -
   \lambda_{\mathrm{D}} \Delta_h P(\mathbf{k})$.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory Filter

/-! ### Private Calculus and Periodicity Helpers -/

section PrivateHelpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma intervalIntegral_zero_of_forall {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) hf, intervalIntegral.integral_zero]

private lemma hasDerivAt_prodMk_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : X)) t := by
  simpa using
    ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_update (k : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ Function.update k i s) (Pi.single i (1 : ℝ)) (k i) := by
  rw [show (fun s : ℝ ↦ Function.update k i s) =
      fun s ↦ k + (s - k i) • Pi.single i (1 : ℝ) from
    funext fun s ↦ funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]]
  simpa using (hasDerivAt_const (k i) k).fun_add
    (((hasDerivAt_id' (k i)).fun_sub (hasDerivAt_const (k i) (k i))).smul_const (Pi.single i 1))

private lemma hasDerivAt_prodMk_update (t : ℝ) (k : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ (t, Function.update k i s))
      ((0 : ℝ), Pi.single i (1 : ℝ)) (k i) := by
  simpa using
    ((hasDerivAt_const (k i) t).hasFDerivAt.prodMk (hasDerivAt_update k i).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_comp_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {k : Fin 2 → ℝ} (i : Fin 2) (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update k i s)) (fderiv ℝ f k (Pi.single i 1)) (k i) := by
  have h1 := hf.hasFDerivAt
  rw [← Function.update_eq_self i k] at h1
  have h2 := h1.comp_hasDerivAt (k i) (hasDerivAt_update k i)
  rw [Function.update_eq_self] at h2
  exact h2

private lemma partialDeriv_eq_fderiv_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {k : Fin 2 → ℝ} (i : Fin 2) (hf : DifferentiableAt ℝ f k) :
    partialDeriv i f k = fderiv ℝ f k (Pi.single i 1) := by
  rw [partialDeriv_def]
  exact (hasDerivAt_comp_update i hf).deriv

private lemma contDiff_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {m : ℕ} (i : Fin 2) (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    ContDiff ℝ m (partialDeriv i f) := by
  have hEq : partialDeriv i f = fun k ↦ fderiv ℝ f k (Pi.single i 1) :=
    funext fun k ↦ partialDeriv_eq_fderiv_single i (hf.differentiable (by positivity) k)
  rw [hEq]
  exact (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const

private lemma continuous_partialDeriv_of_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (i : Fin 2) (hf : ContDiff ℝ 1 f) :
    Continuous (partialDeriv i f) := by
  simpa using (contDiff_partialDeriv (m := 0) i (by simpa using hf)).continuous

private lemma contDiff_partialDeriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {m : ℕ} (i j : Fin 2) (hf : ContDiff ℝ (m + 2 : ℕ) f) :
    ContDiff ℝ m (partialDeriv2 i j f) := by
  have hEq : partialDeriv2 i j f = partialDeriv i (partialDeriv j f) :=
    funext fun k ↦ partialDeriv2_def i j f k
  rw [hEq]
  exact contDiff_partialDeriv i (contDiff_partialDeriv (m := m + 1) j hf)

private lemma deriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (x c : ℝ) :
    deriv (fun s ↦ g (s + c)) x = deriv g (x + c) := by
  by_cases hg : DifferentiableAt ℝ g (x + c)
  · have hd := hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).add_const c)
    exact hd.deriv.trans hg.hasDerivAt.deriv.symm
  · have h1 : ¬DifferentiableAt ℝ (fun s ↦ g (s + c)) x := fun h ↦ by
      have h0 : DifferentiableAt ℝ (fun s ↦ g (s + c)) ((fun y ↦ y - c) (x + c)) := by
        simpa using h
      have h2 : DifferentiableAt ℝ g (x + c) := by
        simpa [Function.comp_def] using h0.comp (x + c) (differentiableAt_id.sub_const c)
      exact hg h2
    rw [deriv_zero_of_not_differentiableAt h1, deriv_zero_of_not_differentiableAt hg]

private lemma isBZPeriodic_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (i : Fin 2) (hf : IsBZPeriodic f) :
    IsBZPeriodic (partialDeriv i f) := by
  rw [isBZPeriodic_iff] at hf ⊢
  rcases fin2_cases i with rfl | rfl
  · refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [partialDeriv_def, partialDeriv_def]
      have hEq : (fun s : ℝ ↦ f (Function.update ![k 0 + 2 * Real.pi, k 1] 0 s)) =
          fun s ↦ f (Function.update k 0 s) := funext fun s ↦ by
        congr 1; ext j; fin_cases j <;> simp
      have hShift : (fun s : ℝ ↦ f (Function.update k 0 (s + 2 * Real.pi))) =
          fun s ↦ f (Function.update k 0 s) := funext fun s ↦ by
        simpa [show Function.update k 0 (s + 2 * Real.pi) = ![s + 2 * Real.pi, k 1] by
            ext j; fin_cases j <;> simp,
          show Function.update k 0 s = ![s, k 1] by ext j; fin_cases j <;> simp] using
          hf.1 ![s, k 1]
      rw [hEq, Matrix.cons_val_zero, ← deriv_shift (fun s ↦ f (Function.update k 0 s)), hShift]
    · rw [partialDeriv_def, partialDeriv_def]
      have hEq : (fun s : ℝ ↦ f (Function.update ![k 0, k 1 + 2 * Real.pi] 0 s)) =
          fun s ↦ f (Function.update k 0 s) := funext fun s ↦ by
        simpa [show Function.update ![k 0, k 1 + 2 * Real.pi] 0 s = ![s, k 1 + 2 * Real.pi] by
            ext j; fin_cases j <;> simp,
          show Function.update k 0 s = ![s, k 1] by ext j; fin_cases j <;> simp] using
          hf.2 ![s, k 1]
      rw [hEq]; simp
  · refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [partialDeriv_def, partialDeriv_def]
      have hEq : (fun s : ℝ ↦ f (Function.update ![k 0 + 2 * Real.pi, k 1] 1 s)) =
          fun s ↦ f (Function.update k 1 s) := funext fun s ↦ by
        simpa [show Function.update ![k 0 + 2 * Real.pi, k 1] 1 s = ![k 0 + 2 * Real.pi, s] by
            ext j; fin_cases j <;> simp,
          show Function.update k 1 s = ![k 0, s] by ext j; fin_cases j <;> simp] using
          hf.1 ![k 0, s]
      rw [hEq]; simp
    · rw [partialDeriv_def, partialDeriv_def]
      have hEq : (fun s : ℝ ↦ f (Function.update ![k 0, k 1 + 2 * Real.pi] 1 s)) =
          fun s ↦ f (Function.update k 1 s) := funext fun s ↦ by
        congr 1; ext j; fin_cases j <;> simp
      have hShift : (fun s : ℝ ↦ f (Function.update k 1 (s + 2 * Real.pi))) =
          fun s ↦ f (Function.update k 1 s) := funext fun s ↦ by
        simpa [show Function.update k 1 (s + 2 * Real.pi) = ![k 0, s + 2 * Real.pi] by
            ext j; fin_cases j <;> simp,
          show Function.update k 1 s = ![k 0, s] by ext j; fin_cases j <;> simp] using
          hf.2 ![k 0, s]
      rw [hEq, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← deriv_shift (fun s ↦ f (Function.update k 1 s)), hShift]

private lemma isBZPeriodic_matrixPartialDeriv {n : Type*} {P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (i : Fin 2) (hP : IsBZPeriodic P) : IsBZPeriodic (matrixPartialDeriv i P) := by
  rw [isBZPeriodic_iff] at hP ⊢
  have hEntry : ∀ a b, IsBZPeriodic (fun k ↦ P k a b) := fun a b ↦
    (isBZPeriodic_iff _).mpr ⟨fun k ↦ congr_fun (congr_fun (hP.1 k) a) b,
      fun k ↦ congr_fun (congr_fun (hP.2 k) a) b⟩
  exact ⟨fun k ↦ Matrix.ext fun a b ↦ by
      rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
      exact ((isBZPeriodic_iff _).mp (isBZPeriodic_partialDeriv i (hEntry a b))).1 k,
    fun k ↦ Matrix.ext fun a b ↦ by
      rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
      exact ((isBZPeriodic_iff _).mp (isBZPeriodic_partialDeriv i (hEntry a b))).2 k⟩

private lemma hasDerivAt_param_intervalIntegral {G G' : ℝ → ℝ → ℝ} (t₀ a b : ℝ)
    (hCont : Continuous (Function.uncurry G))
    (hCont' : Continuous (Function.uncurry G'))
    (hDeriv : ∀ t y, HasDerivAt (fun s ↦ G s y) (G' t y) t) :
    HasDerivAt (fun t ↦ ∫ y in a..b, G t y) (∫ y in a..b, G' t₀ y) t₀ := by
  have h1 : HasFDerivAt (fun s ↦ ∫ y in a..b, G s y)
      (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) t₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (u := Set.univ) Filter.univ_mem hCont.continuousOn
      (fun y _ s _ ↦ (hDeriv s y).differentiableAt.differentiableWithinAt) ?_
    have hEq : (fun x : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ G s x.2) x.1) =
        fun x : ℝ × ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' x.1 x.2) := by
      funext ⟨s, y⟩
      exact ContinuousLinearMap.ext fun v ↦ by
        rw [(hDeriv s y).hasFDerivAt.fderiv]
        simp
    rw [hEq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hCont'.continuousOn
  have hInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ G s y) t₀) volume a b := by
    have hEq : (fun y ↦ fderiv ℝ (fun s ↦ G s y) t₀) =
        fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' t₀ y) := by
      funext y
      exact ContinuousLinearMap.ext fun v ↦ by
        rw [(hDeriv t₀ y).hasFDerivAt.fderiv]
        simp
    rw [hEq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (hCont'.comp (Continuous.prodMk continuous_const continuous_id))).intervalIntegrable a b
  have hEval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hInt
  refine h1.hasDerivAt.congr_deriv ?_
  rw [show (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) 1 =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) from rfl,
    ← hEval]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    simpa [ContinuousLinearMap.apply_apply] using (hDeriv t₀ y).deriv

private lemma hasDerivAt_bzIntegral {F F' : ℝ → (Fin 2 → ℝ) → ℝ} (t₀ : ℝ)
    (hCont : Continuous (Function.uncurry F))
    (hCont' : Continuous (Function.uncurry F'))
    (hDeriv : ∀ t k, HasDerivAt (fun s ↦ F s k) (F' t k) t) :
    HasDerivAt (fun t ↦ bzIntegral (F t)) (bzIntegral (F' t₀)) t₀ := by
  have hMk : Continuous fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, ![p.1.2, p.2]) :=
    Continuous.prodMk (continuous_fst.comp continuous_fst)
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_snd.comp continuous_fst
        · exact continuous_snd)
  have hInnerCont :
      Continuous fun p : ℝ × ℝ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F p.1 ![p.2, k₁] :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ ↦ fun k₁ : ℝ ↦ F p.1 ![p.2, k₁])
      (hCont.comp hMk) 0 (2 * Real.pi)
  have hInnerCont' :
      Continuous fun p : ℝ × ℝ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' p.1 ![p.2, k₁] :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ ↦ fun k₁ : ℝ ↦ F' p.1 ![p.2, k₁])
      (hCont'.comp hMk) 0 (2 * Real.pi)
  have hInnerDeriv : ∀ t k₀,
      HasDerivAt (fun s ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F s ![k₀, k₁])
        (∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' t ![k₀, k₁]) t := fun t k₀ ↦
    hasDerivAt_param_intervalIntegral
      (G := fun s k₁ ↦ F s ![k₀, k₁]) (G' := fun s k₁ ↦ F' s ![k₀, k₁])
      t 0 (2 * Real.pi)
      (hCont.comp (Continuous.prodMk continuous_fst
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_snd])))
      (hCont'.comp (Continuous.prodMk continuous_fst
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_snd])))
      (fun s k₁ ↦ hDeriv s ![k₀, k₁])
  simpa only [bzIntegral_def] using
    hasDerivAt_param_intervalIntegral
      (G := fun t k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F t ![k₀, k₁])
      (G' := fun t k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' t ![k₀, k₁])
      t₀ 0 (2 * Real.pi) hInnerCont hInnerCont' hInnerDeriv

private lemma contDiff1_timeDeriv_of_jointC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun t ↦ f (t, p.2)) p.1) := by
  have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun t ↦ f (t, p.2)) p.1) =
      fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : Fin 2 → ℝ)) := by
    funext ⟨t, k⟩
    exact ((hf.differentiable (by norm_num) (t, k)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_prodMk_fst t k)).deriv
  rw [hEq]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff1_spaceDeriv_of_jointC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} (i : Fin 2) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ partialDeriv i (fun k ↦ f (p.1, k)) p.2) := by
  have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ partialDeriv i (fun k ↦ f (p.1, k)) p.2) =
      fun p ↦ fderiv ℝ f p ((0 : ℝ), Pi.single i (1 : ℝ)) := by
    funext ⟨t, k⟩
    rw [partialDeriv_def]
    have h2 := (hf.differentiable (by norm_num) (t, k)).hasFDerivAt
    rw [← Function.update_eq_self i k] at h2
    have h3 := h2.comp_hasDerivAt (k i) (hasDerivAt_prodMk_update t k i)
    rw [Function.update_eq_self] at h3
    exact h3.deriv
  rw [hEq]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma hasDerivAt_spaceDeriv_of_jointC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} (i : Fin 2) (hf : ContDiff ℝ 2 f) (t₀ : ℝ) (k : Fin 2 → ℝ) :
    HasDerivAt (fun t ↦ partialDeriv i (fun x ↦ f (t, x)) k)
      (partialDeriv i (fun x ↦ deriv (fun t ↦ f (t, x)) t₀) k) t₀ := by
  have hSpaceEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ partialDeriv i (fun x ↦ f (p.1, x)) p.2) =
      fun p ↦ fderiv ℝ f p ((0 : ℝ), Pi.single i (1 : ℝ)) := by
    funext ⟨t, x⟩
    rw [partialDeriv_def]
    have h2 := (hf.differentiable (by norm_num) (t, x)).hasFDerivAt
    rw [← Function.update_eq_self i x] at h2
    have h3 := h2.comp_hasDerivAt (x i) (hasDerivAt_prodMk_update t x i)
    rw [Function.update_eq_self] at h3
    exact h3.deriv
  have hTimeEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun t ↦ f (t, p.2)) p.1) =
      fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : Fin 2 → ℝ)) := by
    funext ⟨t, x⟩
    exact ((hf.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_prodMk_fst t x)).deriv
  have hF2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t₀, k)
  have hLHS : HasDerivAt (fun t ↦ fderiv ℝ f (t, k) ((0 : ℝ), Pi.single i (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) (t₀, k) ((1 : ℝ), (0 : Fin 2 → ℝ)) ((0 : ℝ), Pi.single i (1 : ℝ)))
      t₀ := by
    have hF1 : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ f q ((0 : ℝ), Pi.single i (1 : ℝ)))
        ((fderiv ℝ (fderiv ℝ f) (t₀, k)).flip ((0 : ℝ), Pi.single i (1 : ℝ))) (t₀, k) := by
      simpa using hF2.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), Pi.single i (1 : ℝ)) (t₀, k))
    exact hF1.comp_hasDerivAt t₀ (hasDerivAt_prodMk_fst t₀ k)
  have hRHS : partialDeriv i (fun x ↦ fderiv ℝ f (t₀, x) ((1 : ℝ), (0 : Fin 2 → ℝ))) k =
      fderiv ℝ (fderiv ℝ f) (t₀, k) ((0 : ℝ), Pi.single i (1 : ℝ)) ((1 : ℝ), (0 : Fin 2 → ℝ)) := by
    rw [partialDeriv_def]
    have hF1 : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ f q ((1 : ℝ), (0 : Fin 2 → ℝ)))
        ((fderiv ℝ (fderiv ℝ f) (t₀, k)).flip ((1 : ℝ), (0 : Fin 2 → ℝ))) (t₀, k) := by
      simpa using hF2.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : Fin 2 → ℝ)) (t₀, k))
    rw [← Function.update_eq_self i k] at hF1
    have h2 := hF1.comp_hasDerivAt (k i) (hasDerivAt_prodMk_update t₀ k i)
    rw [Function.update_eq_self] at h2
    exact h2.deriv
  have hSymm := (hf.contDiffAt (x := (t₀, k)).isSymmSndFDerivAt (by simp)).eq
    ((1 : ℝ), (0 : Fin 2 → ℝ)) ((0 : ℝ), Pi.single i (1 : ℝ))
  have hL : (fun t ↦ partialDeriv i (fun x ↦ f (t, x)) k) =
      fun t ↦ fderiv ℝ f (t, k) ((0 : ℝ), Pi.single i (1 : ℝ)) :=
    funext fun t ↦ congr_fun hSpaceEq (t, k)
  have hR : (fun x ↦ deriv (fun t ↦ f (t, x)) t₀) =
      fun x ↦ fderiv ℝ f (t₀, x) ((1 : ℝ), (0 : Fin 2 → ℝ)) :=
    funext fun x ↦ congr_fun hTimeEq (t₀, x)
  rw [hL, hR, hRHS, ← hSymm]
  exact hLHS

end PrivateHelpers

/-! ### 1. Periodic Integration by Parts on $\mathrm{BZ}^2 = [0, 2\pi]^2$ -/

section PeriodicIBP

/-- The Brillouin-zone integral of any coordinate partial derivative of a $2\pi$-periodic $C^1$
scalar function vanishes: $\int_{\mathrm{BZ}^2} \partial_i f(\mathbf{k})\, d^2\mathbf{k} = 0$. -/
theorem bzIntegral_partialDeriv_eq_zero {f : (Fin 2 → ℝ) → ℝ} (i : Fin 2)
    (hPer : IsBZPeriodic f) (hC1 : ContDiff ℝ 1 f) :
    bzIntegral (partialDeriv i f) = 0 := by
  rw [bzIntegral_def]
  have hPer' := (isBZPeriodic_iff _).mp hPer
  have hContD : Continuous (partialDeriv i f) := continuous_partialDeriv_of_C1 i hC1
  rcases fin2_cases i with rfl | rfl
  · have hMk : Continuous fun p : ℝ × ℝ ↦ ![p.1, p.2] :=
      continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd]
    have hIntOn : IntegrableOn (Function.uncurry fun k₀ k₁ ↦ partialDeriv 0 f ![k₀, k₁])
        (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) := by
      have hComp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        isCompact_Icc.prod isCompact_Icc
      refine ((hContD.comp hMk).continuousOn.integrableOn_compact hComp).mono_set ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hIntOn]
    refine intervalIntegral_zero_of_forall fun k₁ _ ↦ ?_
    have hFTC : (∫ k₀ in (0 : ℝ)..(2 * Real.pi), partialDeriv 0 f ![k₀, k₁]) =
        f ![2 * Real.pi, k₁] - f ![0, k₁] := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun k₀ ↦ f ![k₀, k₁])
        (fun k₀ _ ↦ ?_) ?_
      · have hUpd := hasDerivAt_comp_update (f := f) (k := ![k₀, k₁]) 0
          (hC1.differentiable one_ne_zero ![k₀, k₁])
        rw [← partialDeriv_eq_fderiv_single 0 (hC1.differentiable one_ne_zero ![k₀, k₁])] at hUpd
        convert hUpd using 1
        · ext s; congr 1; ext j; fin_cases j <;> simp
        · simp
      · exact (hContD.comp (continuous_pi fun j ↦ by
          fin_cases j <;> [exact continuous_id; exact continuous_const])).intervalIntegrable
          0 (2 * Real.pi)
    rw [hFTC]
    have hEq := hPer'.1 ![0, k₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hEq
    rw [hEq, sub_self]
  · refine intervalIntegral_zero_of_forall fun k₀ _ ↦ ?_
    have hFTC : (∫ k₁ in (0 : ℝ)..(2 * Real.pi), partialDeriv 1 f ![k₀, k₁]) =
        f ![k₀, 2 * Real.pi] - f ![k₀, 0] := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun k₁ ↦ f ![k₀, k₁])
        (fun k₁ _ ↦ ?_) ?_
      · have hUpd := hasDerivAt_comp_update (f := f) (k := ![k₀, k₁]) 1
          (hC1.differentiable one_ne_zero ![k₀, k₁])
        rw [← partialDeriv_eq_fderiv_single 1 (hC1.differentiable one_ne_zero ![k₀, k₁])] at hUpd
        convert hUpd using 1
        · ext s; congr 1; ext j; fin_cases j <;> simp
        · simp
      · exact (hContD.comp (continuous_pi fun j ↦ by
          fin_cases j <;> [exact continuous_const; exact continuous_id])).intervalIntegrable
          0 (2 * Real.pi)
    rw [hFTC]
    have hEq := hPer'.2 ![k₀, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hEq
    rw [hEq, sub_self]

/-- Periodic scalar integration by parts on $\mathrm{BZ}^2$:
$\int_{\mathrm{BZ}^2} f \, \partial_i g = -\int_{\mathrm{BZ}^2} (\partial_i f) \, g$. -/
theorem bzIntegral_mul_partialDeriv {f g : (Fin 2 → ℝ) → ℝ} (i : Fin 2)
    (hfP : IsBZPeriodic f) (hgP : IsBZPeriodic g)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    bzIntegral (fun k ↦ f k * partialDeriv i g k) =
      -bzIntegral (fun k ↦ partialDeriv i f k * g k) := by
  have hfP' := (isBZPeriodic_iff _).mp hfP
  have hgP' := (isBZPeriodic_iff _).mp hgP
  have hProdPer : IsBZPeriodic (fun k ↦ f k * g k) :=
    (isBZPeriodic_iff _).mpr ⟨fun k ↦ by rw [hfP'.1 k, hgP'.1 k],
      fun k ↦ by rw [hfP'.2 k, hgP'.2 k]⟩
  have hZero := bzIntegral_partialDeriv_eq_zero i hProdPer (hf.mul hg)
  have hProdRule : partialDeriv i (fun k ↦ f k * g k) =
      fun k ↦ partialDeriv i f k * g k + f k * partialDeriv i g k := by
    funext k
    rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
    have hdf := (hasDerivAt_comp_update i (hf.differentiable one_ne_zero k)).differentiableAt
    have hdg := (hasDerivAt_comp_update i (hg.differentiable one_ne_zero k)).differentiableAt
    simpa [Function.update_eq_self] using (hdf.hasDerivAt.fun_mul hdg.hasDerivAt).deriv
  have hC1 : Continuous (fun k ↦ partialDeriv i f k * g k) :=
    (continuous_partialDeriv_of_C1 i hf).mul hg.continuous
  have hC2 : Continuous (fun k ↦ f k * partialDeriv i g k) :=
    hf.continuous.mul (continuous_partialDeriv_of_C1 i hg)
  rw [hProdRule, bzIntegral_add hC1.continuousOn hC2.continuousOn] at hZero
  linarith

/-- Periodic matrix-trace integration by parts on $\mathrm{BZ}^2$:
$\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}((\partial_i A) B) =
-\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}(A (\partial_i B))$. -/
theorem bzIntegral_re_trace_partialDeriv_mul {n : Type*} [Fintype n]
    {A B : (Fin 2 → ℝ) → Matrix n n ℂ} (i : Fin 2)
    (hAP : IsBZPeriodic A) (hBP : IsBZPeriodic B)
    (hA : ∀ a b, ContDiff ℝ 1 (fun k ↦ A k a b))
    (hB : ∀ a b, ContDiff ℝ 1 (fun k ↦ B k a b)) :
    bzIntegral (fun k ↦ ((matrixPartialDeriv i A k * B k).trace).re) =
      -bzIntegral (fun k ↦ ((A k * matrixPartialDeriv i B k).trace).re) := by
  have hAP' := (isBZPeriodic_iff _).mp hAP
  have hBP' := (isBZPeriodic_iff _).mp hBP
  let F : (Fin 2 → ℝ) → ℝ := fun k ↦ ((A k * B k).trace).re
  have hFPer : IsBZPeriodic F := (isBZPeriodic_iff _).mpr
    ⟨fun k ↦ by simp [F, hAP'.1 k, hBP'.1 k], fun k ↦ by simp [F, hAP'.2 k, hBP'.2 k]⟩
  have hFC1 : ContDiff ℝ 1 F := by
    have hEq : F = fun k ↦ ∑ a : n, ∑ b : n, Complex.reCLM (A k a b * B k b a) := by
      funext k
      simp [F, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [hEq]
    exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
      Complex.reCLM.contDiff.comp ((hA a b).mul (hB b a))
  have hZero := bzIntegral_partialDeriv_eq_zero i hFPer hFC1
  have hDerivF : partialDeriv i F = fun k ↦
      ((matrixPartialDeriv i A k * B k).trace).re +
        ((A k * matrixPartialDeriv i B k).trace).re := by
    funext k
    rw [partialDeriv_def]
    have hEntry : ∀ a b, HasDerivAt
        (fun s ↦ A (Function.update k i s) a b * B (Function.update k i s) b a)
        (matrixPartialDeriv i A k a b * B k b a + A k a b * matrixPartialDeriv i B k b a)
        (k i) := fun a b ↦ by
      have hdA : HasDerivAt (fun s ↦ A (Function.update k i s) a b)
          (matrixPartialDeriv i A k a b) (k i) := by
        rw [matrixPartialDeriv_apply, partialDeriv_def]
        exact (hasDerivAt_comp_update i
          ((hA a b).differentiable one_ne_zero k)).differentiableAt.hasDerivAt
      have hdB : HasDerivAt (fun s ↦ B (Function.update k i s) b a)
          (matrixPartialDeriv i B k b a) (k i) := by
        rw [matrixPartialDeriv_apply, partialDeriv_def]
        exact (hasDerivAt_comp_update i
          ((hB b a).differentiable one_ne_zero k)).differentiableAt.hasDerivAt
      simpa [Function.update_eq_self] using hdA.fun_mul hdB
    have hSum : HasDerivAt (fun s ↦ (A (Function.update k i s) * B (Function.update k i s)).trace)
        ((matrixPartialDeriv i A k * B k).trace + (A k * matrixPartialDeriv i B k).trace)
        (k i) := by
      have hRaw := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦ hEntry a b
      convert hRaw using 1
      · funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    dsimp only [F]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (k i) hSum).deriv
  have hDACont : ∀ a b, Continuous (fun k ↦ matrixPartialDeriv i A k a b) := fun a b ↦ by
    simpa only [matrixPartialDeriv_apply] using continuous_partialDeriv_of_C1 i (hA a b)
  have hDBCont : ∀ a b, Continuous (fun k ↦ matrixPartialDeriv i B k a b) := fun a b ↦ by
    simpa only [matrixPartialDeriv_apply] using continuous_partialDeriv_of_C1 i (hB a b)
  have hACont : ∀ a b, Continuous (fun k ↦ A k a b) := fun a b ↦ (hA a b).continuous
  have hBCont : ∀ a b, Continuous (fun k ↦ B k a b) := fun a b ↦ (hB a b).continuous
  have hCont1 : Continuous (fun k ↦ ((matrixPartialDeriv i A k * B k).trace).re) := by
    rw [show (fun k ↦ ((matrixPartialDeriv i A k * B k).trace).re) =
        fun k ↦ ∑ a : n, ∑ b : n, (matrixPartialDeriv i A k a b * B k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hCont2 : Continuous (fun k ↦ ((A k * matrixPartialDeriv i B k).trace).re) := by
    rw [show (fun k ↦ ((A k * matrixPartialDeriv i B k).trace).re) =
        fun k ↦ ∑ a : n, ∑ b : n, (A k a b * matrixPartialDeriv i B k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  rw [hDerivF, bzIntegral_add hCont1.continuousOn hCont2.continuousOn] at hZero
  linarith

/-- Anisotropic Green's identity on $\mathrm{BZ}^2$:
$\int_{\mathrm{BZ}^2} \sum_{i,j} h^{ij}\,\mathrm{Re}\,\mathrm{tr}((\partial_i A)(\partial_j P))
= -\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}(A \,\Delta_h P)$. -/
theorem bzIntegral_anisotropic_ibp {n : Type*} [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    {A P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hAP : IsBZPeriodic A) (hPP : IsBZPeriodic P)
    (hA : ∀ a b, ContDiff ℝ 1 (fun k ↦ A k a b))
    (hP : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b)) :
    bzIntegral (fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        h⁻¹ i j * ((matrixPartialDeriv i A k * matrixPartialDeriv j P k).trace).re) =
      -bzIntegral (fun k ↦ ((A k * bzAnisotropicLaplacian h P k).trace).re) := by
  have hACont : ∀ a b, Continuous (fun k ↦ A k a b) := fun a b ↦ (hA a b).continuous
  have hDACont : ∀ i a b, Continuous (fun k ↦ matrixPartialDeriv i A k a b) := fun i a b ↦ by
    simpa only [matrixPartialDeriv_apply] using continuous_partialDeriv_of_C1 i (hA a b)
  have hDPCont : ∀ j a b, Continuous (fun k ↦ matrixPartialDeriv j P k a b) := fun j a b ↦ by
    simpa only [matrixPartialDeriv_apply] using
      continuous_partialDeriv_of_C1 j ((hP a b).of_le (by norm_num))
  have hD2PCont : ∀ i j a b, Continuous (fun k ↦ matrixPartialDeriv2 i j P k a b) :=
    fun i j a b ↦ by
      simpa only [matrixPartialDeriv2_apply] using
        (contDiff_partialDeriv2 (m := 0) i j (hP a b)).continuous
  have hContTerm : ∀ i j : Fin 2,
      Continuous (fun k ↦ h⁻¹ i j * ((matrixPartialDeriv i A k *
        matrixPartialDeriv j P k).trace).re) := fun i j ↦ by
    rw [show (fun k ↦ h⁻¹ i j * ((matrixPartialDeriv i A k * matrixPartialDeriv j P k).trace).re) =
        fun k ↦ h⁻¹ i j * ∑ a : n, ∑ b : n,
          (matrixPartialDeriv i A k a b * matrixPartialDeriv j P k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hContLapTerm : ∀ i j : Fin 2,
      Continuous (fun k ↦ h⁻¹ i j * ((A k * matrixPartialDeriv2 i j P k).trace).re) := fun i j ↦ by
    rw [show (fun k ↦ h⁻¹ i j * ((A k * matrixPartialDeriv2 i j P k).trace).re) =
        fun k ↦ h⁻¹ i j * ∑ a : n, ∑ b : n,
          (A k a b * matrixPartialDeriv2 i j P k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hExpandLHS :
      bzIntegral (fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        h⁻¹ i j * ((matrixPartialDeriv i A k * matrixPartialDeriv j P k).trace).re) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        h⁻¹ i j * bzIntegral (fun k ↦
          ((matrixPartialDeriv i A k * matrixPartialDeriv j P k).trace).re) := by
    simp only [Fin.sum_univ_two]
    rw [bzIntegral_add ((hContTerm 0 0).fun_add (hContTerm 0 1)).continuousOn
        ((hContTerm 1 0).fun_add (hContTerm 1 1)).continuousOn,
      bzIntegral_add (hContTerm 0 0).continuousOn (hContTerm 0 1).continuousOn,
      bzIntegral_add (hContTerm 1 0).continuousOn (hContTerm 1 1).continuousOn,
      bzIntegral_const_mul, bzIntegral_const_mul, bzIntegral_const_mul, bzIntegral_const_mul]
  have hExpandRHS :
      bzIntegral (fun k ↦ ((A k * bzAnisotropicLaplacian h P k).trace).re) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        h⁻¹ i j * bzIntegral (fun k ↦ ((A k * matrixPartialDeriv2 i j P k).trace).re) := by
    have hPt : (fun k ↦ ((A k * bzAnisotropicLaplacian h P k).trace).re) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2,
          h⁻¹ i j * ((A k * matrixPartialDeriv2 i j P k).trace).re := by
      funext k
      rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def]
      simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hPt]
    simp only [Fin.sum_univ_two]
    rw [bzIntegral_add ((hContLapTerm 0 0).fun_add (hContLapTerm 0 1)).continuousOn
        ((hContLapTerm 1 0).fun_add (hContLapTerm 1 1)).continuousOn,
      bzIntegral_add (hContLapTerm 0 0).continuousOn (hContLapTerm 0 1).continuousOn,
      bzIntegral_add (hContLapTerm 1 0).continuousOn (hContLapTerm 1 1).continuousOn,
      bzIntegral_const_mul, bzIntegral_const_mul, bzIntegral_const_mul, bzIntegral_const_mul]
  rw [hExpandLHS, hExpandRHS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIBP := bzIntegral_re_trace_partialDeriv_mul i hAP
    (isBZPeriodic_matrixPartialDeriv j hPP) hA (fun a b ↦ by
      rw [show (fun k ↦ matrixPartialDeriv j P k a b) = partialDeriv j (fun k ↦ P k a b) from
        funext fun k ↦ matrixPartialDeriv_apply j P k a b]
      exact_mod_cast contDiff_partialDeriv (m := 1) j (hP a b))
  have hD2 : ∀ k, matrixPartialDeriv i (matrixPartialDeriv j P) k = matrixPartialDeriv2 i j P k :=
    fun k ↦ by
      ext a b; simp [matrixPartialDeriv2_apply, matrixPartialDeriv_apply, partialDeriv2_def]
  simp_rw [hD2] at hIBP
  rw [hIBP, mul_neg]

end PeriodicIBP

/-! ### 2. Scale Invariance and Functional Derivatives -/

section FunctionalDerivatives

variable {n : Type*} [Fintype n]

/-- Positive rescaling $h \mapsto c h$ ($c > 0$) leaves the anisotropic metric trace
$\mathrm{tr}_h(g) = \sqrt{\det h}\sum_{i,j} (h^{-1})_{ij} g_{ij}$ invariant
(`arxiv_v2.tex:184, 192`). -/
theorem anisotropicMetricTrace_smul {h : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 < c) (hh : IsPosDefMetric2 h) (dP : Fin 2 → Matrix n n ℂ) :
    anisotropicMetricTrace (c • h) dP = anisotropicMetricTrace h dP := by
  have hDetPos : 0 < h.det := ((isPosDefMetric2_iff h).mp hh).2.2
  have hDetSmul : (c • h).det = c ^ 2 * h.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hInvSmul : (c • h)⁻¹ = c⁻¹ • h⁻¹ := by
    have hUnit : IsUnit h.det := isUnit_iff_ne_zero.mpr hDetPos.ne'
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv h hUnit]
  rw [anisotropicMetricTrace_def, anisotropicMetricTrace_def, hDetSmul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, hInvSmul]
  have hSum : (∑ i : Fin 2, ∑ j : Fin 2, (c⁻¹ • h⁻¹) i j * quantumMetricEntry dP i j) =
      c⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * quantumMetricEntry dP i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hSum]
  field_simp [hc.ne']

/-- Positive rescaling $h \mapsto c h$ ($c > 0$) leaves the Dirichlet energy $E_{\mathrm{D}}(P)$
invariant (`arxiv_v2.tex:183-194`), justifying the unimodular normalization $\det h = 1$. -/
theorem bzDirichletEnergy_smul {h : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 < c) (hh : IsPosDefMetric2 h) (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzDirichletEnergy (c • h) P = bzDirichletEnergy h P := by
  rw [bzDirichletEnergy_def, bzDirichletEnergy_def]
  simp_rw [dirichletEnergyDensity_def, anisotropicMetricTrace_smul hc hh]

/-- Gateaux directional derivative of the Brillouin-zone Dirichlet energy $E_{\mathrm{D}}$
along $s \mapsto P + s\,\delta P$ at $s = 0$:
$\left.\frac{d}{ds}\right|_{s=0} E_{\mathrm{D}}(P + s\,\delta P) =
-\frac{1}{2}\sqrt{\det h}\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}((\Delta_h P)\,\delta P)$
(`arxiv_v2.tex:183-198`). -/
theorem hasDerivAt_bzDirichletEnergy_line {h : Matrix (Fin 2) (Fin 2) ℝ}
    (hh : IsPosDefMetric2 h) {P δP : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPP : IsBZPeriodic P) (hδP : IsBZPeriodic δP)
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (hδC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ δP k a b)) :
    HasDerivAt (fun s : ℝ ↦ bzDirichletEnergy h (fun k ↦ P k + s • δP k))
      (-(2 : ℝ)⁻¹ * Real.sqrt h.det *
        bzIntegral (fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re)) 0 := by
  have hPC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ P k a b) := fun a b ↦ (hPC2 a b).of_le (by norm_num)
  have hDLin : ∀ s : ℝ, ∀ i k,
      matrixPartialDeriv i (fun x ↦ P x + s • δP x) k =
        matrixPartialDeriv i P k + (s : ℂ) • matrixPartialDeriv i δP k := by
    intro s i k; ext a b
    rw [matrixPartialDeriv_apply, Matrix.add_apply, Matrix.smul_apply, matrixPartialDeriv_apply,
      matrixPartialDeriv_apply, partialDeriv_def, partialDeriv_def, partialDeriv_def]
    have hdP :=
      (hasDerivAt_comp_update i ((hPC1 a b).differentiable one_ne_zero k)).differentiableAt
    have hdδ :=
      (hasDerivAt_comp_update i ((hδC1 a b).differentiable one_ne_zero k)).differentiableAt
    have hComb := hdP.hasDerivAt.fun_add (hdδ.hasDerivAt.const_mul (s : ℂ))
    simpa [Complex.real_smul] using hComb.deriv
  have hSymm : ∀ i j : Fin 2, h⁻¹ j i = h⁻¹ i j := fun i j ↦
    congr_fun (congr_fun (hInv_symm hh).eq i) j
  let q₀ : (Fin 2 → ℝ) → ℝ := fun k ↦
    ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
      ((matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace).re
  let q₁ : (Fin 2 → ℝ) → ℝ := fun k ↦
    2 * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
      ((matrixPartialDeriv i δP k * matrixPartialDeriv j P k).trace).re
  let q₂ : (Fin 2 → ℝ) → ℝ := fun k ↦
    ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
      ((matrixPartialDeriv i δP k * matrixPartialDeriv j δP k).trace).re
  have hContMat : ∀ (A B : (Fin 2 → ℝ) → Matrix n n ℂ),
      (∀ a b, ContDiff ℝ 1 (fun k ↦ A k a b)) → (∀ a b, ContDiff ℝ 1 (fun k ↦ B k a b)) →
      Continuous (fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
        ((matrixPartialDeriv i A k * matrixPartialDeriv j B k).trace).re) := by
    intro A B hA hB
    have hDA : ∀ i a b, Continuous (fun k ↦ matrixPartialDeriv i A k a b) := fun i a b ↦ by
      simpa only [matrixPartialDeriv_apply] using continuous_partialDeriv_of_C1 i (hA a b)
    have hDB : ∀ j a b, Continuous (fun k ↦ matrixPartialDeriv j B k a b) := fun j a b ↦ by
      simpa only [matrixPartialDeriv_apply] using continuous_partialDeriv_of_C1 j (hB a b)
    rw [show (fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ((matrixPartialDeriv i A k * matrixPartialDeriv j B k).trace).re) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ∑ a : n, ∑ b : n, (matrixPartialDeriv i A k a b * matrixPartialDeriv j B k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hCont0 : Continuous q₀ := hContMat P P hPC1 hPC1
  have hCont1 : Continuous q₁ := continuous_const.mul (hContMat δP P hδC1 hPC1)
  have hCont2 : Continuous q₂ := hContMat δP δP hδC1 hδC1
  have hPoly : (fun s : ℝ ↦ bzDirichletEnergy h (fun k ↦ P k + s • δP k)) =
      fun s : ℝ ↦ (4 : ℝ)⁻¹ * Real.sqrt h.det *
        (bzIntegral q₀ + s * bzIntegral q₁ + s ^ 2 * bzIntegral q₂) := by
    funext s
    rw [bzDirichletEnergy_eq_quarter_bzIntegral_anisotropicMetricTrace]
    have hPt : (fun k ↦ anisotropicMetricTrace h
        (fun i ↦ matrixPartialDeriv i (fun x ↦ P x + s • δP x) k)) =
        fun k ↦ Real.sqrt h.det * (q₀ k + s * q₁ k + s ^ 2 * q₂ k) := by
      funext k
      rw [anisotropicMetricTrace_def]
      congr 1
      have hExpand : ∀ i j : Fin 2,
          quantumMetricEntry (fun l ↦ matrixPartialDeriv l (fun x ↦ P x + s • δP x) k) i j =
            ((matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace).re +
            s * (((matrixPartialDeriv i P k * matrixPartialDeriv j δP k).trace).re +
              ((matrixPartialDeriv i δP k * matrixPartialDeriv j P k).trace).re) +
            s ^ 2 * ((matrixPartialDeriv i δP k * matrixPartialDeriv j δP k).trace).re := by
        intro i j
        rw [quantumMetricEntry_apply, hDLin s i k, hDLin s j k]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero, add_zero]
        ring
      have hC01 :
          h⁻¹ 0 1 * ((matrixPartialDeriv 0 P k * matrixPartialDeriv 1 δP k).trace).re +
          h⁻¹ 1 0 * ((matrixPartialDeriv 1 P k * matrixPartialDeriv 0 δP k).trace).re =
          h⁻¹ 0 1 * ((matrixPartialDeriv 0 δP k * matrixPartialDeriv 1 P k).trace).re +
          h⁻¹ 1 0 * ((matrixPartialDeriv 1 δP k * matrixPartialDeriv 0 P k).trace).re := by
        rw [hSymm 0 1, Matrix.trace_mul_comm (matrixPartialDeriv 0 P k),
          Matrix.trace_mul_comm (matrixPartialDeriv 1 P k)]
        ring
      have hTr00 : ((matrixPartialDeriv 0 P k * matrixPartialDeriv 0 δP k).trace).re =
          ((matrixPartialDeriv 0 δP k * matrixPartialDeriv 0 P k).trace).re := by
        rw [Matrix.trace_mul_comm]
      have hTr11 : ((matrixPartialDeriv 1 P k * matrixPartialDeriv 1 δP k).trace).re =
          ((matrixPartialDeriv 1 δP k * matrixPartialDeriv 1 P k).trace).re := by
        rw [Matrix.trace_mul_comm]
      dsimp only [q₀, q₁, q₂]
      simp only [hExpand, Fin.sum_univ_two, hTr00, hTr11]
      linear_combination s * hC01
    have hCs1 : Continuous (fun k ↦ s * q₁ k) := continuous_const.mul hCont1
    have hCs2 : Continuous (fun k ↦ s ^ 2 * q₂ k) := continuous_const.mul hCont2
    rw [hPt, (bzIntegral_const_mul (Real.sqrt h.det) _),
      bzIntegral_add (hCont0.fun_add hCs1).continuousOn hCs2.continuousOn,
      bzIntegral_add hCont0.continuousOn hCs1.continuousOn,
      (bzIntegral_const_mul s q₁), (bzIntegral_const_mul (s ^ 2) q₂), mul_assoc]
  rw [hPoly]
  have hDerivPoly : HasDerivAt
      (fun s : ℝ ↦ (4 : ℝ)⁻¹ * Real.sqrt h.det *
        (bzIntegral q₀ + s * bzIntegral q₁ + s ^ 2 * bzIntegral q₂))
      ((4 : ℝ)⁻¹ * Real.sqrt h.det * bzIntegral q₁) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ bzIntegral q₀ + s * bzIntegral q₁) (bzIntegral q₁) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (bzIntegral q₀)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (bzIntegral q₁))
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * bzIntegral q₂) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (bzIntegral q₂)
    simpa using (h1.fun_add h2).const_mul ((4 : ℝ)⁻¹ * Real.sqrt h.det)
  refine hDerivPoly.congr_deriv ?_
  have hQ1 : bzIntegral q₁ =
      -2 * bzIntegral (fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re) := by
    have hSymmTr : (fun k ↦ ((δP k * bzAnisotropicLaplacian h P k).trace).re) =
        fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re :=
      funext fun k ↦ by rw [Matrix.trace_mul_comm]
    rw [show q₁ = fun k ↦ 2 * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
        ((matrixPartialDeriv i δP k * matrixPartialDeriv j P k).trace).re from rfl,
      (bzIntegral_const_mul 2 _), bzIntegral_anisotropic_ibp h hδP hPP hδC1 hPC2, hSymmTr]
    ring
  rw [hQ1]
  ring

/-- Gateaux directional derivative of the small-$\mathbf{q}$ approximate Hartree-Fock energy
functional $H_S^{\mathrm{approx}}[P] = \lambda_T E_T(P) + \frac{2\lambda_{\mathrm{D}}}{(2\pi)^2}
E_{\mathrm{D}}(P)$ for unimodular $h$ ($\det h = 1$), establishing `arxiv_v2.tex:196`:
$(2\pi)^2 \frac{\delta H_S}{\delta P(\mathbf{k})} =
\lambda_T T(\mathbf{k}) - \lambda_{\mathrm{D}} \Delta_h P(\mathbf{k})$. -/
theorem hasDerivAt_bzApproxHartreeFockEnergy_line (lamT lamD : ℝ)
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T P δP : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    (hPP : IsBZPeriodic P) (hδP : IsBZPeriodic δP)
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (hδC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ δP k a b)) :
    HasDerivAt (fun s : ℝ ↦ bzApproxHartreeFockEnergy lamT lamD h T (fun k ↦ P k + s • δP k))
      (bzIntegral (fun k ↦ ((bzApproxFunctionalDeriv lamT lamD h T P k * δP k).trace).re)) 0 := by
  have hPCont : ∀ a b, Continuous (fun k ↦ P k a b) := fun a b ↦ (hPC2 a b).continuous
  have hδCont : ∀ a b, Continuous (fun k ↦ δP k a b) := fun a b ↦ (hδC1 a b).continuous
  have hD2Cont : ∀ i j a b, Continuous (fun k ↦ matrixPartialDeriv2 i j P k a b) :=
    fun i j a b ↦ by
      simpa only [matrixPartialDeriv2_apply] using
        (contDiff_partialDeriv2 (m := 0) i j (hPC2 a b)).continuous
  have hContTP : Continuous (fun k ↦ ((T k * P k).trace).re) := by
    rw [show (fun k ↦ ((T k * P k).trace).re) =
      fun k ↦ ∑ a : n, ∑ b : n, (T k a b * P k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hContTδ : Continuous (fun k ↦ ((T k * δP k).trace).re) := by
    rw [show (fun k ↦ ((T k * δP k).trace).re) =
      fun k ↦ ∑ a : n, ∑ b : n, (T k a b * δP k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hContLapδ : Continuous (fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re) := by
    rw [show (fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ∑ a : n, ∑ b : n, (matrixPartialDeriv2 i j P k a b * δP k b a).re from
      funext fun k ↦ by
        rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def]
        simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
          Complex.mul_re]]
    fun_prop
  have hKin : HasDerivAt (fun s : ℝ ↦ bzKineticEnergy T (fun k ↦ P k + s • δP k))
      (((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ ((T k * δP k).trace).re)) 0 := by
    have hEq : (fun s : ℝ ↦ bzKineticEnergy T (fun k ↦ P k + s • δP k)) =
        fun s : ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
          (bzIntegral (fun k ↦ ((T k * P k).trace).re) +
            s * bzIntegral (fun k ↦ ((T k * δP k).trace).re)) := by
      funext s
      rw [bzKineticEnergy_def]
      congr 1
      have hPt : (fun k ↦ ((T k * (P k + s • δP k)).trace).re) =
          fun k ↦ ((T k * P k).trace).re + s * ((T k * δP k).trace).re := by
        funext k
        simp [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
      have hCont_sTδ : Continuous (fun k ↦ s * ((T k * δP k).trace).re) :=
        continuous_const.mul hContTδ
      rw [hPt, bzIntegral_add hContTP.continuousOn hCont_sTδ.continuousOn,
        (bzIntegral_const_mul s (fun k ↦ ((T k * δP k).trace).re))]
    rw [hEq]
    simpa using (((hasDerivAt_const (0 : ℝ) _).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const _)).const_mul (((2 * Real.pi) ^ 2)⁻¹))
  have hDir := hasDerivAt_bzDirichletEnergy_line hh hPP hδP hPC2 hδC1
  have hTot := (hKin.const_mul lamT).fun_add (hDir.const_mul (2 * lamD / (2 * Real.pi) ^ 2))
  simp only [bzApproxHartreeFockEnergy_def]
  refine hTot.congr_deriv ?_
  have hPt : (fun k ↦ ((bzApproxFunctionalDeriv lamT lamD h T P k * δP k).trace).re) =
      fun k ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (lamT * ((T k * δP k).trace).re -
          lamD * ((bzAnisotropicLaplacian h P k * δP k).trace).re) := by
    funext k
    rw [bzApproxFunctionalDeriv_def, bzRescaledApproxFunctionalDeriv_def,
      Matrix.smul_mul, Matrix.trace_smul, sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ← Complex.ofReal_inv]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
  have hCont_lamT : Continuous (fun k ↦ lamT * ((T k * δP k).trace).re) :=
    continuous_const.mul hContTδ
  have hCont_lamD : Continuous (fun k ↦ lamD * ((bzAnisotropicLaplacian h P k * δP k).trace).re) :=
    continuous_const.mul hContLapδ
  rw [hPt, (bzIntegral_const_mul (((2 * Real.pi) ^ 2)⁻¹) _),
    bzIntegral_sub hCont_lamT.continuousOn hCont_lamD.continuousOn,
    (bzIntegral_const_mul lamT (fun k ↦ ((T k * δP k).trace).re)),
    (bzIntegral_const_mul lamD (fun k ↦ ((bzAnisotropicLaplacian h P k * δP k).trace).re)),
    hUnim, Real.sqrt_one]
  ring

/-- Time derivative of the Brillouin-zone Dirichlet energy $E_{\mathrm{D}}(P(t))$ along a smooth
$2\pi$-periodic family $P : \mathbb{R} \times \mathbb{R}^2 \to M_n(\mathbb{C})$:
$\frac{d}{dt} E_{\mathrm{D}}(P(t)) = -\frac{1}{2}\sqrt{\det h}
\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\big((\Delta_h P(t, \mathbf{k}))\,\dot{P}(t,
\mathbf{k})\big)$. -/
theorem hasDerivAt_bzDirichletEnergy_along_family {h : Matrix (Fin 2) (Fin 2) ℝ}
    (hh : IsPosDefMetric2 h) {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ}
    {dP : (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hdP : ∀ k a b, HasDerivAt (fun t ↦ P t k a b) (dP k a b) t₀) :
    HasDerivAt (fun t ↦ bzDirichletEnergy h (P t))
      (-(2 : ℝ)⁻¹ * Real.sqrt h.det *
        bzIntegral (fun k ↦ ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re)) t₀ := by
  let D : Fin 2 → ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun i t k ↦ matrixPartialDeriv i (P t) k
  let D' : Fin 2 → ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun i t k ↦
    Matrix.of fun a b ↦ partialDeriv i (fun x ↦ deriv (fun s ↦ P s x a b) t) k
  have hDC1 : ∀ i a b, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ D i p.1 p.2 a b) := fun i a b ↦ by
    simpa only [D, matrixPartialDeriv_apply] using contDiff1_spaceDeriv_of_jointC2 i (hPC2 a b)
  have hDCont : ∀ i a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ D i p.1 p.2 a b) := fun i a b ↦
    (hDC1 i a b).continuous
  have hD'Cont : ∀ i a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ D' i p.1 p.2 a b) := by
    intro i a b
    have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ D' i p.1 p.2 a b) =
        fun p ↦ deriv (fun s ↦ D i s p.2 a b) p.1 := by
      funext ⟨t, k⟩
      simpa only [D, D', Matrix.of_apply, matrixPartialDeriv_apply] using
        (hasDerivAt_spaceDeriv_of_jointC2 i (hPC2 a b) t k).deriv.symm
    rw [hEq]
    have hEq2 : (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun s ↦ D i s p.2 a b) p.1) =
        fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ D i q.1 q.2 a b) p
          ((1 : ℝ), (0 : Fin 2 → ℝ)) := by
      funext ⟨t, k⟩
      exact (((hDC1 i a b).differentiable one_ne_zero (t, k)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk_fst t k)).deriv
    rw [hEq2]
    exact ((hDC1 i a b).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦ dirichletEnergyDensity h (fun i ↦ D i t k)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦
    (4 : ℝ)⁻¹ * Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
      (((D' i t k * D j t k).trace).re + ((D i t k * D' j t k).trace).re)
  have hFCont : Continuous (Function.uncurry F) := by
    rw [show Function.uncurry F = fun p : ℝ × (Fin 2 → ℝ) ↦
        (4 : ℝ)⁻¹ * (Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ∑ a : n, ∑ b : n, (D i p.1 p.2 a b * D j p.1 p.2 b a).re) from
      funext fun ⟨t, k⟩ ↦ by
        simp [F, dirichletEnergyDensity_def, anisotropicMetricTrace_def, quantumMetricEntry_apply,
          Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hF'Cont : Continuous (Function.uncurry F') := by
    rw [show Function.uncurry F' = fun p : ℝ × (Fin 2 → ℝ) ↦
        (4 : ℝ)⁻¹ * Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ((∑ a : n, ∑ b : n, (D' i p.1 p.2 a b * D j p.1 p.2 b a).re) +
            ∑ a : n, ∑ b : n, (D i p.1 p.2 a b * D' j p.1 p.2 b a).re) from
      funext fun ⟨t, k⟩ ↦ by
        simp [F', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hFDeriv : ∀ t k, HasDerivAt (fun s ↦ F s k) (F' t k) t := by
    intro t k
    have hProd : ∀ i j : Fin 2,
        HasDerivAt (fun s ↦ ((D i s k * D j s k).trace).re)
          (((D' i t k * D j t k).trace).re + ((D i t k * D' j t k).trace).re) t := by
      intro i j
      have hC : HasDerivAt (fun s ↦ (D i s k * D j s k).trace)
          ((D' i t k * D j t k).trace + (D i t k * D' j t k).trace) t := by
        have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
            (hasDerivAt_spaceDeriv_of_jointC2 i (hPC2 a b) t k).fun_mul
              (hasDerivAt_spaceDeriv_of_jointC2 j (hPC2 b a) t k)
        convert hSum using 1
        · funext s; simp [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        · simp [D, D', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
      refine hRe.congr_deriv ?_
      simp
    have hTot := ((HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin 2 ↦ fun _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j : Fin 2 ↦ fun _ ↦
        (hProd i j).const_mul (h⁻¹ i j)).const_mul
        (Real.sqrt h.det)).const_mul (4 : ℝ)⁻¹
    convert hTot using 1
    · funext s
      simp [F, dirichletEnergyDensity_def, anisotropicMetricTrace_def, quantumMetricEntry_apply]
    · simp only [F', mul_assoc]
  have hMain := hasDerivAt_bzIntegral t₀ hFCont hF'Cont hFDeriv
  simp only [bzDirichletEnergy_def]
  refine hMain.congr_deriv ?_
  have hdPEq : ∀ i k, D' i t₀ k = matrixPartialDeriv i dP k := by
    intro i k; ext a b
    simp only [D', Matrix.of_apply, matrixPartialDeriv_apply]
    congr 1; funext x; exact (hdP x a b).deriv
  have hdPPer : IsBZPeriodic dP := by
    rw [isBZPeriodic_iff]
    constructor
    · intro k; ext a b
      have h1 := hdP ![k 0 + 2 * Real.pi, k 1] a b
      have h2 := hdP k a b
      have hEq : (fun t ↦ P t ![k 0 + 2 * Real.pi, k 1] a b) = fun t ↦ P t k a b :=
        funext fun t ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer t)).1 k) a) b
      rw [hEq] at h1
      exact h1.unique h2
    · intro k; ext a b
      have h1 := hdP ![k 0, k 1 + 2 * Real.pi] a b
      have h2 := hdP k a b
      have hEq : (fun t ↦ P t ![k 0, k 1 + 2 * Real.pi] a b) = fun t ↦ P t k a b :=
        funext fun t ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer t)).2 k) a) b
      rw [hEq] at h1
      exact h1.unique h2
  have hdPC1 : ∀ a b, ContDiff ℝ 1 (fun k ↦ dP k a b) := fun a b ↦ by
    have hEq : (fun k ↦ dP k a b) = fun k ↦ deriv (fun t ↦ P t k a b) t₀ :=
      funext fun k ↦ (hdP k a b).deriv.symm
    rw [hEq]
    exact (contDiff1_timeDeriv_of_jointC2 (hPC2 a b)).comp (contDiff_const.prodMk contDiff_id)
  have hPt0C2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P t₀ k a b) := fun a b ↦
    (hPC2 a b).comp (contDiff_const.prodMk contDiff_id)
  have hSymm : ∀ i j : Fin 2, h⁻¹ j i = h⁻¹ i j := fun i j ↦
    congr_fun (congr_fun (hInv_symm hh).eq i) j
  have hF'Simp : F' t₀ = fun k ↦
      (2 : ℝ)⁻¹ * Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
        ((matrixPartialDeriv i dP k * matrixPartialDeriv j (P t₀) k).trace).re := by
    funext k
    simp only [F', D, hdPEq]
    have hCross :
        (∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ((matrixPartialDeriv i (P t₀) k * matrixPartialDeriv j dP k).trace).re) =
        ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ((matrixPartialDeriv i dP k * matrixPartialDeriv j (P t₀) k).trace).re := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hSymm i j, Matrix.trace_mul_comm]
    simp_rw [mul_add, Finset.sum_add_distrib, hCross]
    ring
  rw [hF'Simp, bzIntegral_const_mul, bzIntegral_anisotropic_ibp h hdPPer (hPPer t₀) hdPC1 hPt0C2]
  have hSwap : (fun k ↦ ((dP k * bzAnisotropicLaplacian h (P t₀) k).trace).re) =
      fun k ↦ ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re :=
    funext fun k ↦ by rw [Matrix.trace_mul_comm]
  rw [hSwap]
  ring

/-- Time derivative of the small-$\mathbf{q}$ approximate Hartree-Fock energy functional
$H_S^{\mathrm{approx}}[P(t)]$ along a smooth $2\pi$-periodic family $P(t, \mathbf{k})$ for a
unimodular positive-definite metric $h$ ($\det h = 1$). -/
theorem hasDerivAt_bzApproxHartreeFockEnergy_along_family (lamT lamD : ℝ)
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {dP : (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hdP : ∀ k a b, HasDerivAt (fun t ↦ P t k a b) (dP k a b) t₀) :
    HasDerivAt (fun t ↦ bzApproxHartreeFockEnergy lamT lamD h T (P t))
      (bzIntegral (fun k ↦ ((bzApproxFunctionalDeriv lamT lamD h T (P t₀) k * dP k).trace).re))
      t₀ := by
  let P' : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun t k ↦
    Matrix.of fun a b ↦ deriv (fun s ↦ P s k a b) t
  have hPCont : ∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b) := fun a b ↦
    (hPC2 a b).continuous
  have hP'Cont : ∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ P' p.1 p.2 a b) := fun a b ↦
    (contDiff1_timeDeriv_of_jointC2 (hPC2 a b)).continuous
  have hKin : HasDerivAt (fun t ↦ bzKineticEnergy T (P t))
      (((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ ((T k * dP k).trace).re)) t₀ := by
    have hInt : HasDerivAt (fun t ↦ bzIntegral (fun k ↦ ((T k * P t k).trace).re))
        (bzIntegral (fun k ↦ ((T k * P' t₀ k).trace).re)) t₀ := by
      refine hasDerivAt_bzIntegral (F := fun t k ↦ ((T k * P t k).trace).re)
        (F' := fun t k ↦ ((T k * P' t k).trace).re) t₀ ?_ ?_ ?_
      · rw [show Function.uncurry (fun t k ↦ ((T k * P t k).trace).re) =
            fun p : ℝ × (Fin 2 → ℝ) ↦ ∑ a : n, ∑ b : n, (T p.2 a b * P p.1 p.2 b a).re from
          funext fun ⟨t, k⟩ ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Complex.re_sum]]
        fun_prop
      · rw [show Function.uncurry (fun t k ↦ ((T k * P' t k).trace).re) =
            fun p : ℝ × (Fin 2 → ℝ) ↦ ∑ a : n, ∑ b : n, (T p.2 a b * P' p.1 p.2 b a).re from
          funext fun ⟨t, k⟩ ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Complex.re_sum]]
        fun_prop
      · intro t k
        have hC : HasDerivAt (fun s ↦ (T k * P s k).trace) ((T k * P' t k).trace) t := by
          have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
            HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
              (((hPC2 b a).differentiable (by norm_num) (t, k)).hasFDerivAt.comp_hasDerivAt t
                (hasDerivAt_prodMk_fst t k)).differentiableAt.hasDerivAt.const_mul (T k a b)
          convert hSum using 1
          · funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          · simp [P', Function.comp_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
        refine hRe.congr_deriv ?_
        simp
    have hEqP' : P' t₀ = dP := by
      funext k; ext a b; exact (hdP k a b).deriv
    rw [hEqP'] at hInt
    simpa only [bzKineticEnergy_def] using hInt.const_mul (((2 * Real.pi) ^ 2)⁻¹)
  have hDir := hasDerivAt_bzDirichletEnergy_along_family hh hPPer hPC2 hdP
  have hTot := (hKin.const_mul lamT).fun_add (hDir.const_mul (2 * lamD / (2 * Real.pi) ^ 2))
  simp only [bzApproxHartreeFockEnergy_def]
  refine hTot.congr_deriv ?_
  have hdPCont : ∀ a b, Continuous (fun k ↦ dP k a b) := fun a b ↦ by
    have hEq : (fun k ↦ dP k a b) = fun k ↦ P' t₀ k a b :=
      funext fun k ↦ (hdP k a b).deriv.symm
    rw [hEq]
    exact (hP'Cont a b).comp (Continuous.prodMk continuous_const continuous_id)
  have hPt0C2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P t₀ k a b) := fun a b ↦
    (hPC2 a b).comp (contDiff_const.prodMk contDiff_id)
  have hD2Cont : ∀ i j a b, Continuous (fun k ↦ matrixPartialDeriv2 i j (P t₀) k a b) :=
    fun i j a b ↦ by
      simpa only [matrixPartialDeriv2_apply] using
        (contDiff_partialDeriv2 (m := 0) i j (hPt0C2 a b)).continuous
  have hContTdP : Continuous (fun k ↦ ((T k * dP k).trace).re) := by
    rw [show (fun k ↦ ((T k * dP k).trace).re) =
        fun k ↦ ∑ a : n, ∑ b : n, (T k a b * dP k b a).re from
      funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    fun_prop
  have hContLapdP :
      Continuous (fun k ↦ ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re) := by
    rw [show (fun k ↦ ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j *
          ∑ a : n, ∑ b : n, (matrixPartialDeriv2 i j (P t₀) k a b * dP k b a).re from
      funext fun k ↦ by
        rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def]
        simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
          Complex.mul_re]]
    fun_prop
  have hPt : (fun k ↦ ((bzApproxFunctionalDeriv lamT lamD h T (P t₀) k * dP k).trace).re) =
      fun k ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (lamT * ((T k * dP k).trace).re -
          lamD * ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re) := by
    funext k
    rw [bzApproxFunctionalDeriv_def, bzRescaledApproxFunctionalDeriv_def,
      Matrix.smul_mul, Matrix.trace_smul, sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ← Complex.ofReal_inv]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
  have hCont_lamT : Continuous (fun k ↦ lamT * ((T k * dP k).trace).re) :=
    continuous_const.mul hContTdP
  have hCont_lamD :
      Continuous (fun k ↦ lamD * ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re) :=
    continuous_const.mul hContLapdP
  rw [hPt, (bzIntegral_const_mul (((2 * Real.pi) ^ 2)⁻¹) _),
    bzIntegral_sub hCont_lamT.continuousOn hCont_lamD.continuousOn,
    (bzIntegral_const_mul lamT (fun k ↦ ((T k * dP k).trace).re)),
    (bzIntegral_const_mul lamD (fun k ↦ ((bzAnisotropicLaplacian h (P t₀) k * dP k).trace).re)),
    hUnim, Real.sqrt_one]
  ring

end FunctionalDerivatives

end Papers.arxiv_2511_11394

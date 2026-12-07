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
public import Papers.arxiv_2511_11394.DirichletRelaxation
public import Papers.arxiv_2511_11394.MetriplecticFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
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
# Harmonic Bands, Integrated Lyapunov Dissipation, and Chern Conservation

This module formalizes the harmonic-band variational characterization, Lyapunov dissipation, and
topological Chern-number conservation theorems of Bruno Mera and Tomoki Ozawa, *Relaxation toward
an Ideal Chern Band through Coupling to a Markovian Bath* (`arXiv:2511.11394v2`,
`arxiv_v2.tex:154-216`), using standard Lean axioms:

1. **Harmonic bands and Grassmannian Euler-Lagrange characterization**: equivalence of
   $Q(\Delta_h P)P = 0$, $[P, \Delta_h P] = 0$, and $\Pi_P(\Delta_h P) = 0$; genuine
   unitary-conjugation variations $P_s(\mathbf{k}) = e^{is A(\mathbf{k})} P(\mathbf{k})
   e^{-is A(\mathbf{k})}$ preserving the Slater Grassmannian; and the Euler-Lagrange theorem
   characterizing harmonic bands as stationary points of $E_{\mathrm{D}}$.
2. **Integrated Lyapunov dissipation and dominant-Dirichlet monotonicity**: integrated energy
   dissipation along the Brillouin-zone metriplectic flow, global monotonicity (`AntitoneOn`) of
   $H_S^{\mathrm{approx}}$ and $E_{\mathrm{D}}$ in the dominant-Dirichlet regime
   ($\lambda_T = 0$, $\lambda_{\mathrm{D}} > 0$), and exact characterization of vanishing
   dissipation by the harmonic band equation, together with a concrete non-vacuity witness
   `bzHarmonicBand_witness`.
3. **Topological conservation of the Chern number**: the algebraic triple-product vanishing
   identity $\mathrm{tr}(X Y Z) = 0$ for projector derivatives, the exact-divergence identity
   for $\partial_t F_{12}$, and constancy of $\mathcal{C}(P(t))$ along smooth $2\pi$-periodic
   Slater-projector evolutions.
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

private lemma partialDeriv2_comm_of_C2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 2 f) (k : Fin 2 → ℝ) :
    partialDeriv2 1 0 f k = partialDeriv2 0 1 f k := by
  have hSnd : ∀ i j : Fin 2,
      partialDeriv2 i j f k = fderiv ℝ (fderiv ℝ f) k (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    rw [partialDeriv2_def,
      show partialDeriv j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
        funext fun x ↦ partialDeriv_eq_fderiv_single j (hf.differentiable (by norm_num) x)]
    have hDf : HasFDerivAt (fun x ↦ fderiv ℝ f x (Pi.single j 1))
        ((fderiv ℝ (fderiv ℝ f) k).flip (Pi.single j 1)) k := by
      simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero k
        ).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) k)
    rw [partialDeriv_eq_fderiv_single i hDf.differentiableAt, hDf.fderiv]
    rfl
  rw [hSnd 1 0, hSnd 0 1]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)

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
  rw [isBZPeriodic_iff _] at hf
  rw [isBZPeriodic_iff _]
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
      have hIdx : ![k 0 + 2 * Real.pi, k 1] 0 = k 0 + 2 * Real.pi := by simp
      rw [hEq, hIdx, ← deriv_shift (fun s ↦ f (Function.update k 0 s)), hShift]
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
      have hIdx : ![k 0, k 1 + 2 * Real.pi] 1 = k 1 + 2 * Real.pi := by simp
      rw [hEq, hIdx, ← deriv_shift (fun s ↦ f (Function.update k 1 s)), hShift]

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

private lemma const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) :=
    fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun t ht ↦ by
      rw [(hf t (interior_subset ht)).deriv]
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun t ht ↦ by
      rw [(hf t (interior_subset ht)).deriv]
  exact le_antisymm
    (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
    (hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)

end PrivateHelpers

/-! ### 1. Harmonic Band Equivalences and Grassmannian Euler-Lagrange Theorem -/

section HarmonicBands

/-- The anisotropic Laplacian $\Delta_h P(\mathbf{k})$ of an everywhere Hermitian $C^2$ band is
Hermitian. -/
theorem isHermitian_bzAnisotropicLaplacian {n : Type*} (h : Matrix (Fin 2) (Fin 2) ℝ)
    {P : (Fin 2 → ℝ) → Matrix n n ℂ} (hHerm : ∀ x, (P x).IsHermitian)
    (hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b)) (k : Fin 2 → ℝ) :
    (bzAnisotropicLaplacian h P k).IsHermitian := by
  have hC1 : ∀ a b, ContDiff ℝ 1 (fun x ↦ P x a b) := fun a b ↦ (hC2 a b).of_le (by norm_num)
  have hD2Herm : ∀ i j : Fin 2, (matrixPartialDeriv2 i j P k).IsHermitian := fun i j ↦
    isHermitian_matrixPartialDeriv2 hHerm
      (fun x a b ↦
        (hasDerivAt_comp_update j ((hC1 a b).differentiable one_ne_zero x)).differentiableAt)
      (fun a b ↦ by
        have hDj : ContDiff ℝ 1 (fun x ↦ matrixPartialDeriv j P x a b) := by
          rw [show (fun x ↦ matrixPartialDeriv j P x a b) = partialDeriv j (fun x ↦ P x a b) from
            funext fun x ↦ matrixPartialDeriv_apply j P x a b]
          exact_mod_cast contDiff_partialDeriv (m := 1) j (hC2 a b)
        exact (hasDerivAt_comp_update i (hDj.differentiable one_ne_zero k)).differentiableAt)
  rw [Matrix.IsHermitian, bzAnisotropicLaplacian_def, anisotropicLaplacian_def,
    Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (hD2Herm i j).eq]
  simp

variable {n : Type*} [Fintype n]

/-- For a Slater projector $P$ and a Hermitian matrix $\Delta P$, the harmonic-map condition
$Q(\Delta P)P = 0$ is equivalent to the commutator condition $[P, \Delta P] = 0$
(`arxiv_v2.tex:204-205`). -/
theorem isHarmonicProjectorQPP_iff_isHarmonicProjectorComm [DecidableEq n]
    {P ΔP : Matrix n n ℂ} (hP : IsSlaterProjector P) (hΔ : ΔP.IsHermitian) :
    IsHarmonicProjectorQPP P ΔP ↔ IsHarmonicProjectorComm P ΔP := by
  rw [isHarmonicProjectorQPP_iff, isHarmonicProjectorComm_iff, complProjector_def, matrixComm_def]
  constructor
  · intro hQ
    have h1 : ΔP * P = P * ΔP * P := by
      have hSub : ΔP * P - P * ΔP * P = 0 := by
        simpa [sub_mul, one_mul, mul_assoc] using hQ
      exact sub_eq_zero.mp hSub
    have h2 : P * ΔP = P * ΔP * P := by
      have hConj := congr_arg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul, hP.isHermitian.eq, hΔ.eq, mul_assoc] using hConj
    rw [h2, ← h1, sub_self]
  · intro hC
    have hComm : P * ΔP = ΔP * P := sub_eq_zero.mp hC
    rw [sub_mul, one_mul, sub_mul, hComm, mul_assoc, hP.mul_self, sub_self]

/-- For an idempotent projector $P$, the commutator condition $[P, \Delta P] = 0$ is equivalent
to vanishing of the Grassmannian tangent projection $\Pi_P(\Delta P) = 0$. -/
theorem isHarmonicProjectorComm_iff_grassmannianProj_eq_zero
    {P ΔP : Matrix n n ℂ} (hP : IsSlaterProjector P) :
    IsHarmonicProjectorComm P ΔP ↔ grassmannianProj P ΔP = 0 := by
  rw [isHarmonicProjectorComm_iff,
    grassmannianProj_eq_zero_iff_matrixComm_eq_zero hP.isIdempotentElem]

/-- For a $C^2$ Slater-projector band, the harmonic band condition
$Q(\mathbf{k})(\Delta_h P(\mathbf{k})) P(\mathbf{k}) = 0$ on $\mathrm{BZ}^2$ is equivalent to
$[P(\mathbf{k}), \Delta_h P(\mathbf{k})] = 0$ on $\mathrm{BZ}^2$ (`arxiv_v2.tex:204-205`). -/
theorem isBZHarmonicBand_iff_comm [DecidableEq n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    {P : (Fin 2 → ℝ) → Matrix n n ℂ} (hP : ∀ k, IsSlaterProjector (P k))
    (hC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b)) :
    IsBZHarmonicBand h P ↔
      ∀ k ∈ bzSet, matrixComm (P k) (bzAnisotropicLaplacian h P k) = 0 := by
  rw [isBZHarmonicBand_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [isHarmonicProjectorQPP_iff_isHarmonicProjectorComm (hP k)
    (isHermitian_bzAnisotropicLaplacian h (fun x ↦ (hP x).isHermitian) hC2 k),
    isHarmonicProjectorComm_iff]

/-- One-parameter unitary conjugation variation
$P_s(\mathbf{k}) = e^{is A(\mathbf{k})} P(\mathbf{k}) e^{-is A(\mathbf{k})}$ on the Slater
Grassmannian generated by a Hermitian matrix field $A(\mathbf{k})$. -/
noncomputable def unitaryConjVariation [DecidableEq n]
    (A P : (Fin 2 → ℝ) → Matrix n n ℂ) (s : ℝ) (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((s : ℂ) • (I • A k)) * P k * NormedSpace.exp (-(s : ℂ) • (I • A k))

theorem unitaryConjVariation_def [DecidableEq n]
    (A P : (Fin 2 → ℝ) → Matrix n n ℂ) (s : ℝ) (k : Fin 2 → ℝ) :
    unitaryConjVariation A P s k =
      NormedSpace.exp ((s : ℂ) • (I • A k)) * P k * NormedSpace.exp (-(s : ℂ) • (I • A k)) := by
  rfl

@[simp]
theorem unitaryConjVariation_zero [DecidableEq n]
    (A P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    unitaryConjVariation A P 0 k = P k := by
  simp [unitaryConjVariation_def]

/-- Unitary conjugation by $e^{is A(\mathbf{k})}$ preserves the Slater-projector Grassmannian
for every Hermitian generator $A(\mathbf{k})$ and real parameter $s$. -/
theorem isSlaterProjector_unitaryConjVariation [DecidableEq n]
    {A P : (Fin 2 → ℝ) → Matrix n n ℂ} {s : ℝ} {k : Fin 2 → ℝ}
    (hP : IsSlaterProjector (P k)) (hA : (A k).IsHermitian) :
    IsSlaterProjector (unitaryConjVariation A P s k) := by
  set X : Matrix n n ℂ := (s : ℂ) • (I • A k)
  have hNeg : -(s : ℂ) • (I • A k) = -X := by simp [X, neg_smul]
  have hXSkew : Xᴴ = -X := by
    simp [X, Matrix.conjTranspose_smul, hA.eq, neg_smul]
  have hInvL : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)),
      neg_add_cancel, NormedSpace.exp_zero]
  rw [isSlaterProjector_iff, unitaryConjVariation_def, hNeg]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_neg,
      hXSkew, neg_neg, hP.isHermitian.eq, mul_assoc]
  · change (NormedSpace.exp X * P k * NormedSpace.exp (-X)) *
        (NormedSpace.exp X * P k * NormedSpace.exp (-X)) =
      NormedSpace.exp X * P k * NormedSpace.exp (-X)
    calc (NormedSpace.exp X * P k * NormedSpace.exp (-X)) *
          (NormedSpace.exp X * P k * NormedSpace.exp (-X))
        = NormedSpace.exp X * P k * (NormedSpace.exp (-X) * NormedSpace.exp X) * P k *
            NormedSpace.exp (-X) := by noncomm_ring
      _ = NormedSpace.exp X * (P k * P k) * NormedSpace.exp (-X) := by
          rw [hInvL, mul_one]; noncomm_ring
      _ = NormedSpace.exp X * P k * NormedSpace.exp (-X) := by rw [hP.mul_self]

section UnitaryVariationCalculus

open scoped Matrix.Norms.Operator

private lemma contDiff2_unitaryConjVariation [DecidableEq n]
    {A P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (hAC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ A k a b)) :
    ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ unitaryConjVariation A P p.1 p.2 a b) := by
  have hEntry : ∀ a b : n, ContDiff ℝ 2 (fun M : Matrix n n ℂ ↦ M a b) := fun a b ↦
    (LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix n n ℂ ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl : Matrix n n ℂ →ₗ[ℝ] ℂ }).contDiff
  have hOfMat : ∀ {f : ℝ × (Fin 2 → ℝ) → Matrix n n ℂ},
      (∀ a b, ContDiff ℝ 2 (fun p ↦ f p a b)) → ContDiff ℝ 2 f := by
    intro f hf
    let e : (n → n → ℂ) ≃ₗ[ℝ] Matrix n n ℂ :=
      { toFun := Matrix.of
        invFun := fun M a b ↦ M a b
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hPi : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ fun a b ↦ f p a b) :=
      contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ hf a b
    exact e.toContinuousLinearEquiv.contDiff.comp hPi
  have hP : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.2) :=
    hOfMat fun a b ↦ (hPC2 a b).comp contDiff_snd
  have hArg : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ (p.1 : ℂ) • (I • A p.2)) := by
    have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ (p.1 : ℂ) • (I • A p.2)) =
        fun p ↦ p.1 • (I • A p.2) := funext fun p ↦ by
      ext a b; simp [Complex.real_smul]
    rw [hEq]
    have hI : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ I • A p.2) :=
      hOfMat fun a b ↦ contDiff_const.mul ((hAC2 a b).comp contDiff_snd)
    exact contDiff_fst.smul hI
  have hExpPos : ContDiff ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) ↦ NormedSpace.exp ((p.1 : ℂ) • (I • A p.2))) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix n n ℂ) (k := 2)).comp hArg
  have hExpNeg : ContDiff ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) ↦ NormedSpace.exp (-(p.1 : ℂ) • (I • A p.2))) := by
    simp_rw [neg_smul]
    exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix n n ℂ) (k := 2)).comp hArg.neg
  have hProd : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ unitaryConjVariation A P p.1 p.2) :=
    (hExpPos.mul hP).mul hExpNeg
  exact fun a b ↦ (hEntry a b).comp hProd

private lemma hasDerivAt_unitaryConjVariation_zero [DecidableEq n]
    (A P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) (a b : n) :
    HasDerivAt (fun s : ℝ ↦ unitaryConjVariation A P s k a b)
      ((I • matrixComm (A k) (P k)) a b) 0 := by
  let L := LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix n n ℂ ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl : Matrix n n ℂ →ₗ[ℝ] ℂ }
  have hExp1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (I • A k) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hExp1
  have hExp2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(I • A k)) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hExp2
  have hExp1' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (I • A k))) (I • A k) 0 :=
    hExp1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s : ℝ ↦ by congr 1)
  have hExp2' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s : ℂ) • (I • A k)))
      (-(I • A k)) 0 :=
    hExp2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s : ℝ ↦
      congrArg NormedSpace.exp (by ext r c; simp))
  have hProd := (hExp1'.fun_mul (hasDerivAt_const (0 : ℝ) (P k))).fun_mul hExp2'
  refine (L.hasFDerivAt.comp_hasDerivAt 0 hProd).congr_deriv ?_
  simp only [L, Complex.ofReal_zero, zero_smul, neg_zero, NormedSpace.exp_zero, mul_zero,
    add_zero, mul_one, one_mul, matrixComm_def, sub_eq_add_neg]
  change (I • A k * P k + P k * -(I • A k)) a b = (I • (A k * P k + -(P k * A k))) a b
  simp
  ring

end UnitaryVariationCalculus

/-- First variation of the Dirichlet energy along a Grassmannian unitary-conjugation path
$P_s(\mathbf{k}) = e^{is A(\mathbf{k})} P(\mathbf{k}) e^{-is A(\mathbf{k})}$ at $s = 0$:
$\left.\frac{d}{ds}\right|_{s=0} E_{\mathrm{D}}(P_s) =
-\frac{1}{2}\sqrt{\det h}\int_{\mathrm{BZ}^2}
\mathrm{Re}\,\mathrm{tr}\big(i[P, \Delta_h P]\,A\big)$. -/
theorem hasDerivAt_bzDirichletEnergy_unitaryConjVariation [DecidableEq n]
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h)
    {A P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPPer : IsBZPeriodic P) (hAPer : IsBZPeriodic A)
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b))
    (hAC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ A k a b)) :
    HasDerivAt (fun s : ℝ ↦ bzDirichletEnergy h (unitaryConjVariation A P s))
      (-(2 : ℝ)⁻¹ * Real.sqrt h.det *
        bzIntegral (fun k ↦
          ((I • matrixComm (P k) (bzAnisotropicLaplacian h P k) * A k).trace).re)) 0 := by
  have hPPer' := (isBZPeriodic_iff _).mp hPPer
  have hAPer' := (isBZPeriodic_iff _).mp hAPer
  have hVarPer : ∀ s, IsBZPeriodic (unitaryConjVariation A P s) := fun s ↦ (isBZPeriodic_iff _).mpr
    ⟨fun k ↦ by simp [unitaryConjVariation_def, hAPer'.1 k, hPPer'.1 k],
     fun k ↦ by simp [unitaryConjVariation_def, hAPer'.2 k, hPPer'.2 k]⟩
  have hMain := hasDerivAt_bzDirichletEnergy_along_family hh hVarPer
    (contDiff2_unitaryConjVariation hPC2 hAC2)
    (fun k a b ↦ hasDerivAt_unitaryConjVariation_zero A P k a b)
  have h0 : unitaryConjVariation A P 0 = P := funext fun k ↦ unitaryConjVariation_zero A P k
  rw [h0] at hMain
  refine hMain.congr_deriv ?_
  congr 2; funext k; congr 1
  symm
  calc (I • matrixComm (P k) (bzAnisotropicLaplacian h P k) * A k).trace
      = I * (P k * bzAnisotropicLaplacian h P k * A k -
          bzAnisotropicLaplacian h P k * P k * A k).trace := by
        simp [matrixComm_def, Matrix.trace_smul, sub_mul]
    _ = I * ((bzAnisotropicLaplacian h P k * A k * P k).trace -
          (bzAnisotropicLaplacian h P k * P k * A k).trace) := by
        rw [Matrix.trace_sub,
          show (P k * bzAnisotropicLaplacian h P k * A k).trace =
              (bzAnisotropicLaplacian h P k * A k * P k).trace by
            rw [mul_assoc (P k), Matrix.trace_mul_comm]]
    _ = (bzAnisotropicLaplacian h P k * (I • matrixComm (A k) (P k))).trace := by
        simp [matrixComm_def, mul_sub, Matrix.trace_smul, Matrix.trace_sub, mul_assoc]

/-- Euler-Lagrange characterization of harmonic bands (`arxiv_v2.tex:204-205`): a $2\pi$-periodic
$C^4$ Slater-projector band $P$ is a harmonic band ($Q(\Delta_h P)P = 0$) if and only if
$E_{\mathrm{D}}$ is stationary at $s = 0$ under every smooth $2\pi$-periodic Hermitian unitary
conjugation variation $P_s = e^{is A} P e^{-is A}$. -/
theorem isBZHarmonicBand_iff_stationary_dirichletEnergy [DecidableEq n]
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h)
    {P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPPer : IsBZPeriodic P) (hP : ∀ k, IsSlaterProjector (P k))
    (hPC4 : ∀ a b, ContDiff ℝ 4 (fun k ↦ P k a b)) :
    IsBZHarmonicBand h P ↔
      ∀ (A : (Fin 2 → ℝ) → Matrix n n ℂ),
        IsBZPeriodic A → (∀ k, (A k).IsHermitian) →
        (∀ a b, ContDiff ℝ 2 (fun k ↦ A k a b)) →
        deriv (fun s ↦ bzDirichletEnergy h (unitaryConjVariation A P s)) 0 = 0 := by
  have hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b) := fun a b ↦ (hPC4 a b).of_le (by norm_num)
  rw [isBZHarmonicBand_iff_comm h hP hPC2]
  constructor
  · intro hComm A hAPer _ hAC2
    rw [(hasDerivAt_bzDirichletEnergy_unitaryConjVariation hh hPPer hAPer hPC2 hAC2).deriv]
    have hInt0 : bzIntegral (fun k ↦
        ((I • matrixComm (P k) (bzAnisotropicLaplacian h P k) * A k).trace).re) = 0 := by
      rw [bzIntegral_def]
      refine intervalIntegral_zero_of_forall fun k₀ hk₀ ↦ ?_
      refine intervalIntegral_zero_of_forall fun k₁ hk₁ ↦ ?_
      have hkMem : ![k₀, k₁] ∈ bzSet := (mem_bzSet_iff _).mpr
        ⟨Set.uIcc_of_le Real.two_pi_pos.le ▸ hk₀, Set.uIcc_of_le Real.two_pi_pos.le ▸ hk₁⟩
      rw [hComm ![k₀, k₁] hkMem, smul_zero, zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [hInt0, mul_zero]
  · intro hStat
    let A : (Fin 2 → ℝ) → Matrix n n ℂ := fun k ↦
      I • matrixComm (P k) (bzAnisotropicLaplacian h P k)
    have hPPer' := (isBZPeriodic_iff _).mp hPPer
    have hLapPer : IsBZPeriodic (bzAnisotropicLaplacian h P) := by
      have hD2Per : ∀ i j : Fin 2, IsBZPeriodic (matrixPartialDeriv2 i j P) := fun i j ↦ by
        have hD2Eq : matrixPartialDeriv2 i j P = matrixPartialDeriv i (matrixPartialDeriv j P) := by
          funext k; ext a b
          simp [matrixPartialDeriv2_apply, matrixPartialDeriv_apply, partialDeriv2_def]
        rw [hD2Eq]
        exact isBZPeriodic_matrixPartialDeriv i (isBZPeriodic_matrixPartialDeriv j hPPer)
      exact (isBZPeriodic_iff _).mpr
        ⟨fun k ↦ by
            simp [bzAnisotropicLaplacian_def, anisotropicLaplacian_def,
              fun i j ↦ ((isBZPeriodic_iff _).mp (hD2Per i j)).1 k],
         fun k ↦ by
            simp [bzAnisotropicLaplacian_def, anisotropicLaplacian_def,
              fun i j ↦ ((isBZPeriodic_iff _).mp (hD2Per i j)).2 k]⟩
    have hLapPer' := (isBZPeriodic_iff _).mp hLapPer
    have hAPer : IsBZPeriodic A := (isBZPeriodic_iff _).mpr
      ⟨fun k ↦ by simp [A, hPPer'.1 k, hLapPer'.1 k],
       fun k ↦ by simp [A, hPPer'.2 k, hLapPer'.2 k]⟩
    have hAHerm : ∀ k, (A k).IsHermitian := fun k ↦ by
      have hL := isHermitian_bzAnisotropicLaplacian h (fun x ↦ (hP x).isHermitian) hPC2 k
      simpa [A, hamiltonianFlowRHS_def] using
        isHermitian_hamiltonianFlowRHS hL (hP k).isHermitian
    have hLapC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ bzAnisotropicLaplacian h P k a b) := fun a b ↦ by
      have hEq : (fun k ↦ bzAnisotropicLaplacian h P k a b) =
          fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, (h⁻¹ i j : ℂ) * matrixPartialDeriv2 i j P k a b := by
        funext k
        simp [bzAnisotropicLaplacian_def, anisotropicLaplacian_def, Matrix.sum_apply]
      rw [hEq]
      exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        contDiff_const.mul (by
          rw [show (fun k ↦ matrixPartialDeriv2 i j P k a b) =
            partialDeriv2 i j (fun k ↦ P k a b) from
            funext fun k ↦ matrixPartialDeriv2_apply i j P k a b]
          exact_mod_cast contDiff_partialDeriv2 (m := 2) i j (hPC4 a b))
    have hAC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ A k a b) := fun a b ↦ by
      have hEq : (fun k ↦ A k a b) = fun k ↦ I *
          ((∑ c : n, P k a c * bzAnisotropicLaplacian h P k c b) -
            ∑ c : n, bzAnisotropicLaplacian h P k a c * P k c b) := by
        funext k; simp [A, matrixComm_apply, Matrix.mul_apply]
      rw [hEq]
      exact contDiff_const.mul ((ContDiff.sum fun c _ ↦ (hPC2 a c).mul (hLapC2 c b)).sub
        (ContDiff.sum fun c _ ↦ (hLapC2 a c).mul (hPC2 c b)))
    have hZero := hStat A hAPer hAHerm hAC2
    rw [(hasDerivAt_bzDirichletEnergy_unitaryConjVariation hh hPPer hAPer hPC2 hAC2).deriv] at hZero
    have hSqrtPos : 0 < Real.sqrt h.det := Real.sqrt_pos.mpr ((isPosDefMetric2_iff h).mp hh).2.2
    have hInt0 : bzIntegral (fun k ↦ ((A k * A k).trace).re) = 0 := by
      have hCoeffNe : -(2 : ℝ)⁻¹ * Real.sqrt h.det ≠ 0 := by linarith
      exact (mul_eq_zero.mp hZero).resolve_left hCoeffNe
    have hACont : ∀ a b, Continuous (fun k ↦ A k a b) := fun a b ↦ (hAC2 a b).continuous
    have hContAA : Continuous (fun k ↦ ((A k * A k).trace).re) := by
      rw [show (fun k ↦ ((A k * A k).trace).re) =
          fun k ↦ ∑ a : n, ∑ b : n, (A k a b * A k b a).re from
        funext fun k ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
      fun_prop
    have hAll0 := (bzIntegral_eq_zero_iff_of_continuousOn_nonneg hContAA.continuousOn
      fun k _ ↦ re_trace_mul_self_nonneg_of_isHermitian (hAHerm k)).mp hInt0
    intro k hk
    have hAk0 : A k = 0 :=
      (re_trace_mul_self_eq_zero_iff_of_isHermitian (hAHerm k)).mp (hAll0 k hk)
    exact (smul_eq_zero.mp hAk0).resolve_left Complex.I_ne_zero

end HarmonicBands

/-! ### 2. Integrated Lyapunov Dissipation and Dominant-Dirichlet Monotonicity -/

section IntegratedLyapunov

variable {n : Type*} [Fintype n]

/-- Integrated Lyapunov dissipation identity along the Brillouin-zone metriplectic flow
(`arxiv_v2.tex:154-159`): for unimodular positive-definite $h$,
$\frac{d}{dt} H_S^{\mathrm{approx}}[P(t)] =
-\gamma \int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\big(\Pi_P(\frac{\delta H_S}{\delta P})^2
\big)$. -/
theorem hasDerivAt_bzApproxHartreeFockEnergy_along_metriplecticFlow [DecidableEq n]
    (γ lamT lamD : ℝ)
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hSlater : ∀ k, IsSlaterProjector (P t₀ k))
    (hFlow : ∀ k a b, HasDerivAt (fun t ↦ P t k a b)
      (metriplecticFlowRHS γ (bzApproxFunctionalDeriv lamT lamD h T (P t₀) k) (P t₀ k) a b) t₀) :
    HasDerivAt (fun t ↦ bzApproxHartreeFockEnergy lamT lamD h T (P t))
      (-γ * bzIntegral (fun k ↦
        ((grassmannianProj (P t₀ k)
          (bzApproxFunctionalDeriv lamT lamD h T (P t₀) k) ^ 2).trace).re)) t₀ := by
  have hMain := hasDerivAt_bzApproxHartreeFockEnergy_along_family lamT lamD hh hUnim hTCont
    hPPer hPC2 hFlow
  refine hMain.congr_deriv ?_
  rw [← bzIntegral_const_mul]
  congr 1; funext k
  rw [sq, re_trace_mul_metriplecticFlowRHS_eq γ (hSlater k).isIdempotentElem]

/-- Global Lyapunov monotonicity (`AntitoneOn`) of $H_S^{\mathrm{approx}}[P(t)]$ on $[a, b]$
along any smooth $2\pi$-periodic Slater-projector trajectory solving the Brillouin-zone
metriplectic flow for $\gamma \ge 0$. -/
theorem antitoneOn_bzApproxHartreeFockEnergy_along_metriplecticFlow {γ : ℝ} (hγ : 0 ≤ γ)
    (lamT lamD : ℝ) {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTHerm : ∀ k, (T k).IsHermitian)
    (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {a b : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ r c, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 r c))
    (hSlater : ∀ t ∈ Set.Icc a b, ∀ k, IsSlaterProjector (P t k))
    (hFlow : ∀ t ∈ Set.Icc a b, ∀ k r c, HasDerivAt (fun s ↦ P s k r c)
      (metriplecticFlowRHS γ (bzApproxFunctionalDeriv lamT lamD h T (P t) k) (P t k) r c) t) :
    AntitoneOn (fun t ↦ bzApproxHartreeFockEnergy lamT lamD h T (P t)) (Set.Icc a b) := by
  have : DecidableEq n := Classical.decEq n
  have hD : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ bzApproxHartreeFockEnergy lamT lamD h T (P s))
        (-γ * bzIntegral (fun k ↦
          ((grassmannianProj (P t k)
            (bzApproxFunctionalDeriv lamT lamD h T (P t) k) ^ 2).trace).re)) t :=
    fun t ht ↦ hasDerivAt_bzApproxHartreeFockEnergy_along_metriplecticFlow γ lamT lamD hh hUnim
      hTCont hPPer hPC2 (hSlater t ht) (hFlow t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have htIcc := interior_subset ht
  rw [(hD t htIcc).deriv]
  have hPtC2 : ∀ r c, ContDiff ℝ 2 (fun k ↦ P t k r c) := fun r c ↦
    (hPC2 r c).comp (contDiff_const.prodMk contDiff_id)
  have hIntNN : 0 ≤ bzIntegral (fun k ↦
      ((grassmannianProj (P t k)
        (bzApproxFunctionalDeriv lamT lamD h T (P t) k) ^ 2).trace).re) := by
    refine bzIntegral_nonneg fun k _ ↦ ?_
    have hLapH := isHermitian_bzAnisotropicLaplacian h (fun x ↦ (hSlater t htIcc x).isHermitian)
      hPtC2 k
    have hFH : (bzApproxFunctionalDeriv lamT lamD h T (P t) k).IsHermitian := by
      rw [Matrix.IsHermitian, bzApproxFunctionalDeriv_def, bzRescaledApproxFunctionalDeriv_def,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, (hTHerm k).eq, hLapH.eq]
      simp
    rw [sq]
    exact re_trace_mul_self_nonneg_of_isHermitian
      (isHermitian_grassmannianProj (hSlater t htIcc k).isHermitian hFH)
  nlinarith

/-- Instantaneous Dirichlet energy dissipation in the dominant-Dirichlet regime
($\lambda_T = 0$, `arxiv_v2.tex:210-214`): for unimodular positive-definite $h$,
$\frac{d}{dt} E_{\mathrm{D}}(P(t)) = -\frac{\gamma \lambda_{\mathrm{D}}}{2(2\pi)^2}
\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\big(\Pi_P(\Delta_h P)^2\big)$. -/
theorem hasDerivAt_bzDirichletEnergy_along_dominantDirichletFlow [DecidableEq n]
    (γ lamD : ℝ)
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hSlater : ∀ k, IsSlaterProjector (P t₀ k))
    (hFlow : ∀ k a b, HasDerivAt (fun t ↦ P t k a b)
      (metriplecticFlowRHS γ (bzApproxFunctionalDeriv 0 lamD h T (P t₀) k) (P t₀ k) a b) t₀) :
    HasDerivAt (fun t ↦ bzDirichletEnergy h (P t))
      (-(γ * lamD / (2 * (2 * Real.pi) ^ 2)) * bzIntegral (fun k ↦
        ((grassmannianProj (P t₀ k) (bzAnisotropicLaplacian h (P t₀) k) ^ 2).trace).re)) t₀ := by
  have hMain := hasDerivAt_bzDirichletEnergy_along_family hh hPPer hPC2 hFlow
  rw [hUnim, Real.sqrt_one, mul_one] at hMain
  refine hMain.congr_deriv ?_
  rw [← bzIntegral_const_mul, ← bzIntegral_const_mul]
  congr 1; funext k
  set Δ := bzAnisotropicLaplacian h (P t₀) k
  set c : ℝ := -lamD * ((2 * Real.pi) ^ 2)⁻¹
  have hFD : bzApproxFunctionalDeriv 0 lamD h T (P t₀) k = (c : ℂ) • Δ := by
    rw [bzApproxFunctionalDeriv_def, bzRescaledApproxFunctionalDeriv_def]
    ext a b
    simp only [c, Matrix.smul_apply, Complex.ofReal_zero, zero_smul,
      zero_sub, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  rw [hFD, metriplecticFlowRHS_def, matrixComm_smul_right, grassmannianProj_smul_right,
    mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_mul_matrixComm_self, smul_zero, smul_zero, zero_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_mul_grassmannianProj_eq_trace_sq (hSlater k).isIdempotentElem,
    sq (grassmannianProj (P t₀ k) Δ)]
  simp only [c, Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- Global monotonicity (`AntitoneOn`) of the Dirichlet energy $E_{\mathrm{D}}(P(t))$ on $[a, b]$
in the dominant-Dirichlet regime ($\lambda_T = 0$, $\lambda_{\mathrm{D}} > 0$, $\gamma \ge 0$;
`arxiv_v2.tex:210-214`). -/
theorem antitoneOn_bzDirichletEnergy_along_dominantDirichletFlow {γ lamD : ℝ}
    (hγ : 0 ≤ γ) (hlamD : 0 < lamD)
    {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : IsPosDefMetric2 h) (hUnim : h.det = 1)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {a b : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC2 : ∀ r c, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 r c))
    (hSlater : ∀ t ∈ Set.Icc a b, ∀ k, IsSlaterProjector (P t k))
    (hFlow : ∀ t ∈ Set.Icc a b, ∀ k r c, HasDerivAt (fun s ↦ P s k r c)
      (metriplecticFlowRHS γ (bzApproxFunctionalDeriv 0 lamD h T (P t) k) (P t k) r c) t) :
    AntitoneOn (fun t ↦ bzDirichletEnergy h (P t)) (Set.Icc a b) := by
  have : DecidableEq n := Classical.decEq n
  have hD : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ bzDirichletEnergy h (P s))
        (-(γ * lamD / (2 * (2 * Real.pi) ^ 2)) * bzIntegral (fun k ↦
          ((grassmannianProj (P t k) (bzAnisotropicLaplacian h (P t) k) ^ 2).trace).re)) t :=
    fun t ht ↦ hasDerivAt_bzDirichletEnergy_along_dominantDirichletFlow γ lamD hh hUnim
      hPPer hPC2 (hSlater t ht) (hFlow t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have htIcc := interior_subset ht
  rw [(hD t htIcc).deriv]
  have hPtC2 : ∀ r c, ContDiff ℝ 2 (fun k ↦ P t k r c) := fun r c ↦
    (hPC2 r c).comp (contDiff_const.prodMk contDiff_id)
  have hIntNN : 0 ≤ bzIntegral (fun k ↦
      ((grassmannianProj (P t k) (bzAnisotropicLaplacian h (P t) k) ^ 2).trace).re) := by
    refine bzIntegral_nonneg fun k _ ↦ ?_
    rw [sq]
    exact re_trace_mul_self_nonneg_of_isHermitian
      (isHermitian_grassmannianProj (hSlater t htIcc k).isHermitian
        (isHermitian_bzAnisotropicLaplacian h (fun x ↦ (hSlater t htIcc x).isHermitian) hPtC2 k))
  have hCoeff : 0 ≤ γ * lamD / (2 * (2 * Real.pi) ^ 2) := by positivity
  nlinarith

/-- For $\gamma > 0$ and $\lambda_{\mathrm{D}} > 0$, the dominant-Dirichlet dissipation rate
vanishes if and only if $P$ is a harmonic band (`IsBZHarmonicBand h P`, `arxiv_v2.tex:204-214`). -/
theorem dominantDirichlet_dissipation_eq_zero_iff_isBZHarmonicBand [DecidableEq n]
    {γ lamD : ℝ} (hγ : 0 < γ) (hlamD : 0 < lamD)
    (h : Matrix (Fin 2) (Fin 2) ℝ) {P : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hP : ∀ k, IsSlaterProjector (P k))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun k ↦ P k a b)) :
    -(γ * lamD / (2 * (2 * Real.pi) ^ 2)) * bzIntegral (fun k ↦
        ((grassmannianProj (P k) (bzAnisotropicLaplacian h P k) ^ 2).trace).re) = 0 ↔
      IsBZHarmonicBand h P := by
  have hCoeffNe : -(γ * lamD / (2 * (2 * Real.pi) ^ 2)) ≠ 0 := by
    have hPos : 0 < γ * lamD / (2 * (2 * Real.pi) ^ 2) := by positivity
    linarith
  have hPCont : ∀ a b, Continuous (fun k ↦ P k a b) := fun a b ↦ (hPC2 a b).continuous
  have hD2Cont : ∀ i j a b, Continuous (fun k ↦ matrixPartialDeriv2 i j P k a b) :=
    fun i j a b ↦ by
      simpa only [matrixPartialDeriv2_apply] using
        (contDiff_partialDeriv2 (m := 0) i j (hPC2 a b)).continuous
  have hLapCont : ∀ a b, Continuous (fun k ↦ bzAnisotropicLaplacian h P k a b) := fun a b ↦ by
    rw [show (fun k ↦ bzAnisotropicLaplacian h P k a b) =
        fun k ↦ ∑ i : Fin 2, ∑ j : Fin 2, (h⁻¹ i j : ℂ) * matrixPartialDeriv2 i j P k a b from
      funext fun k ↦ by simp [bzAnisotropicLaplacian_def, anisotropicLaplacian_def,
        Matrix.sum_apply]]
    fun_prop
  have hProjCont : ∀ a b,
      Continuous (fun k ↦ grassmannianProj (P k) (bzAnisotropicLaplacian h P k) a b) := by
    intro a b
    rw [show (fun k ↦ grassmannianProj (P k) (bzAnisotropicLaplacian h P k) a b) =
        fun k ↦ (∑ c : n, P k a c *
            ((∑ d : n, P k c d * bzAnisotropicLaplacian h P k d b) -
              ∑ d : n, bzAnisotropicLaplacian h P k c d * P k d b)) -
          ∑ c : n, ((∑ d : n, P k a d * bzAnisotropicLaplacian h P k d c) -
            ∑ d : n, bzAnisotropicLaplacian h P k a d * P k d c) * P k c b from
      funext fun k ↦ by simp [grassmannianProj_def, matrixComm_apply, Matrix.mul_apply]]
    fun_prop
  have hIntCont : Continuous (fun k ↦
      ((grassmannianProj (P k) (bzAnisotropicLaplacian h P k) ^ 2).trace).re) := by
    rw [show (fun k ↦
        ((grassmannianProj (P k) (bzAnisotropicLaplacian h P k) ^ 2).trace).re) =
        fun k ↦ ∑ a : n, ∑ b : n,
          (grassmannianProj (P k) (bzAnisotropicLaplacian h P k) a b *
            grassmannianProj (P k) (bzAnisotropicLaplacian h P k) b a).re from
      funext fun k ↦ by simp [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Complex.re_sum]]
    fun_prop
  have hProjHerm : ∀ k, (grassmannianProj (P k) (bzAnisotropicLaplacian h P k)).IsHermitian :=
    fun k ↦ isHermitian_grassmannianProj (hP k).isHermitian
      (isHermitian_bzAnisotropicLaplacian h (fun x ↦ (hP x).isHermitian) hPC2 k)
  rw [mul_eq_zero, or_iff_right hCoeffNe,
    bzIntegral_eq_zero_iff_of_continuousOn_nonneg hIntCont.continuousOn
      (fun k _ ↦ by rw [sq]; exact re_trace_mul_self_nonneg_of_isHermitian (hProjHerm k)),
    isBZHarmonicBand_iff_comm h hP hPC2]
  refine forall₂_congr fun k _ ↦ ?_
  rw [sq, re_trace_mul_self_eq_zero_iff_of_isHermitian (hProjHerm k),
    grassmannianProj_eq_zero_iff_matrixComm_eq_zero (hP k).isIdempotentElem]

/-- Concrete non-vacuity witness for harmonic bands and vanishing dominant-Dirichlet dissipation
(`arxiv_v2.tex:204-214`): the constant rank-1 Bloch projector
$P_{\mathrm{const}}(\mathbf{k}) = \mathrm{diag}(1, 0)$ is $2\pi$-periodic, $C^4$-smooth, a
rank-1 Slater projector at every $\mathbf{k} \in \mathbb{R}^2$, satisfies the harmonic band
equation $Q(\Delta_{I_2} P_{\mathrm{const}}) P_{\mathrm{const}} = 0$, and has zero
dominant-Dirichlet dissipation rate for all $\gamma, \lambda_{\mathrm{D}} \in \mathbb{R}$. -/
theorem bzHarmonicBand_witness :
    let P_const : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![(1 : ℂ), 0; 0, 0]
    IsBZPeriodic P_const ∧
      (∀ a b, ContDiff ℝ 4 (fun k ↦ P_const k a b)) ∧
      (∀ k, IsRankSlaterProjector 1 (P_const k)) ∧
      IsBZHarmonicBand (1 : Matrix (Fin 2) (Fin 2) ℝ) P_const ∧
      ∀ γ lamD : ℝ,
        -(γ * lamD / (2 * (2 * Real.pi) ^ 2)) *
          bzIntegral (fun k ↦
            ((grassmannianProj (P_const k)
              (bzAnisotropicLaplacian (1 : Matrix (Fin 2) (Fin 2) ℝ) P_const k) ^ 2).trace).re) =
          0 := by
  intro P_const
  have hLap0 : ∀ k, bzAnisotropicLaplacian (1 : Matrix (Fin 2) (Fin 2) ℝ) P_const k = 0 := by
    intro k
    have hD2 : ∀ i j : Fin 2, matrixPartialDeriv2 i j P_const k = 0 := by
      intro i j; ext a b
      rw [matrixPartialDeriv2_apply, partialDeriv2_def, partialDeriv_def]
      have hInner : partialDeriv j (fun x ↦ P_const x a b) = fun _ ↦ (0 : ℂ) := by
        funext x
        rw [partialDeriv_def]
        exact deriv_const (x j) (P_const x a b)
      rw [hInner]
      exact deriv_const (k i) (0 : ℂ)
    rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def]
    simp [hD2]
  have hHarm : IsBZHarmonicBand (1 : Matrix (Fin 2) (Fin 2) ℝ) P_const := by
    rw [isBZHarmonicBand_iff]
    intro k _
    rw [isHarmonicProjectorQPP_iff, hLap0 k, mul_zero, zero_mul]
  refine ⟨(isBZPeriodic_iff _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ contDiff_const, ?_, hHarm, ?_⟩
  · intro k
    rw [isRankSlaterProjector_iff, isSlaterProjector_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P_const]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [P_const, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P_const, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · intro γ lamD
    have hInt0 : bzIntegral (fun k ↦
        ((grassmannianProj (P_const k)
          (bzAnisotropicLaplacian (1 : Matrix (Fin 2) (Fin 2) ℝ) P_const k) ^ 2).trace).re) =
        0 := by
      simp_rw [hLap0]
      simp only [grassmannianProj_def, matrixComm_zero_right, zero_mul,
        sq, Matrix.trace_zero, Complex.zero_re]
      simpa using bzIntegral_const 0
    rw [hInt0, mul_zero]

end IntegratedLyapunov

/-! ### 3. Topological Conservation of the Chern Number -/

section ChernConservation

variable {n : Type*} [Fintype n]

/-- Algebraic triple-product vanishing identity for projector derivatives: if $P^2 = P$ and
$X, Y, Z$ satisfy the first-order projector derivative relation $D P + P D = D$, then
$\mathrm{tr}(X Y Z) = 0$. -/
theorem trace_mul_mul_eq_zero_of_isProjectorDeriv {R : Type*} [CommRing R]
    {P X Y Z : Matrix n n R} (hP : IsIdempotentElem P)
    (hX : IsProjectorDeriv P X) (hY : IsProjectorDeriv P Y) (hZ : IsProjectorDeriv P Z) :
    (X * Y * Z).trace = 0 := by
  have hXY : P * (X * Y) = (X * Y) * P := by
    have h1 : P * X = X - X * P := eq_sub_of_add_eq' hX.eq
    have h2 : P * Y = Y - Y * P := eq_sub_of_add_eq' hY.eq
    calc P * (X * Y) = (P * X) * Y := (mul_assoc P X Y).symm
      _ = (X - X * P) * Y := by rw [h1]
      _ = X * Y - X * (P * Y) := by noncomm_ring
      _ = X * Y - X * (Y - Y * P) := by rw [h2]
      _ = X * Y * P := by noncomm_ring
  have hXYZ : IsProjectorDeriv P (X * Y * Z) := by
    rw [isProjectorDeriv_iff]
    calc X * Y * Z * P + P * (X * Y * Z)
        = X * Y * (Z * P) + (P * (X * Y)) * Z := by noncomm_ring
      _ = X * Y * (Z * P) + X * Y * P * Z := by rw [hXY]
      _ = X * Y * (Z * P + P * Z) := by noncomm_ring
      _ = X * Y * Z := by rw [hZ.eq]
  exact trace_deriv_eq_zero hP hXYZ

/-- Exact-divergence identity for the time derivative of Berry curvature along a smooth
Slater-projector evolution $P(t, \mathbf{k})$:
$\partial_t F_{12} = \partial_0 \big(-2\,\mathrm{Im}\,\mathrm{tr}(P[\dot{P}, \partial_1 P])\big)
+ \partial_1 \big(-2\,\mathrm{Im}\,\mathrm{tr}(P[\partial_0 P, \dot{P}])\big)$. -/
theorem deriv_berryCurvature_eq_div
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {dP : (Fin 2 → ℝ) → Matrix n n ℂ}
    {t₀ : ℝ} {k : Fin 2 → ℝ}
    (hSlater : ∀ t x, IsSlaterProjector (P t x))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hdP : ∀ x a b, HasDerivAt (fun t ↦ P t x a b) (dP x a b) t₀) :
    deriv (fun t ↦ bzBerryCurvature (P t) k) t₀ =
      partialDeriv 0 (fun x ↦
          -2 * ((P t₀ x * matrixComm (dP x) (matrixPartialDeriv 1 (P t₀) x)).trace).im) k +
        partialDeriv 1 (fun x ↦
          -2 * ((P t₀ x * matrixComm (matrixPartialDeriv 0 (P t₀) x) (dP x)).trace).im) k := by
  have hPt0C2 : ∀ a b, ContDiff ℝ 2 (fun x ↦ P t₀ x a b) := fun a b ↦
    (hPC2 a b).comp (contDiff_const.prodMk contDiff_id)
  have hPt0C1 : ∀ a b, ContDiff ℝ 1 (fun x ↦ P t₀ x a b) := fun a b ↦
    (hPt0C2 a b).of_le (by norm_num)
  have hdPC1 : ∀ a b, ContDiff ℝ 1 (fun x ↦ dP x a b) := fun a b ↦ by
    have hEq : (fun x ↦ dP x a b) = fun x ↦ deriv (fun t ↦ P t x a b) t₀ :=
      funext fun x ↦ (hdP x a b).deriv.symm
    rw [hEq]
    exact (contDiff1_timeDeriv_of_jointC2 (hPC2 a b)).comp (contDiff_const.prodMk contDiff_id)
  have hTraceDeriv : ∀ {A B C : ℝ → Matrix n n ℂ} {dA dB dC : Matrix n n ℂ} {s₀ : ℝ},
      (∀ a b, HasDerivAt (fun s ↦ A s a b) (dA a b) s₀) →
      (∀ a b, HasDerivAt (fun s ↦ B s a b) (dB a b) s₀) →
      (∀ a b, HasDerivAt (fun s ↦ C s a b) (dC a b) s₀) →
      HasDerivAt (fun s ↦ (A s * matrixComm (B s) (C s)).trace)
        ((dA * matrixComm (B s₀) (C s₀) + A s₀ * matrixComm dB (C s₀) +
          A s₀ * matrixComm (B s₀) dC).trace) s₀ := by
    intro A B C dA dB dC s₀ hA hB hC
    have hProd3 : ∀ {U V W : ℝ → Matrix n n ℂ} {dU dV dW : Matrix n n ℂ},
        (∀ a b, HasDerivAt (fun s ↦ U s a b) (dU a b) s₀) →
        (∀ a b, HasDerivAt (fun s ↦ V s a b) (dV a b) s₀) →
        (∀ a b, HasDerivAt (fun s ↦ W s a b) (dW a b) s₀) →
        HasDerivAt (fun s ↦ (U s * (V s * W s)).trace)
          ((dU * (V s₀ * W s₀) + U s₀ * (dV * W s₀) + U s₀ * (V s₀ * dW)).trace) s₀ := by
      intro U V W dU dV dW hU hV hW
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun c : n ↦ fun _ ↦
            (hU a b).fun_mul ((hV b c).fun_mul (hW c a))
      convert hSum using 1
      · funext s
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
          Finset.sum_add_distrib, mul_add, add_assoc]
    have hSub := (hProd3 hA hB hC).fun_sub (hProd3 hA hC hB)
    convert hSub using 1
    · funext s; simp [matrixComm_def, mul_sub, Matrix.trace_sub]
    · simp only [matrixComm_def, mul_sub, Matrix.trace_add, Matrix.trace_sub]; ring
  have hDiffSpace : ∀ i : Fin 2, ∀ a b,
      HasDerivAt (fun t ↦ matrixPartialDeriv i (P t) k a b)
        (matrixPartialDeriv i dP k a b) t₀ := fun i a b ↦ by
    have h1 := hasDerivAt_spaceDeriv_of_jointC2 i (hPC2 a b) t₀ k
    have hEq : (fun x ↦ deriv (fun t ↦ P t x a b) t₀) = fun x ↦ dP x a b :=
      funext fun x ↦ (hdP x a b).deriv
    rw [hEq] at h1
    simpa only [matrixPartialDeriv_apply] using h1
  have hLHS_C := hTraceDeriv (hdP k) (hDiffSpace 0) (hDiffSpace 1)
  have hUpdP : ∀ i : Fin 2, ∀ a b,
      HasDerivAt (fun s ↦ P t₀ (Function.update k i s) a b)
        (matrixPartialDeriv i (P t₀) k a b) (k i) := fun i a b ↦ by
    rw [matrixPartialDeriv_apply, partialDeriv_def]
    exact (hasDerivAt_comp_update i
      ((hPt0C1 a b).differentiable one_ne_zero k)).differentiableAt.hasDerivAt
  have hUpddP : ∀ i : Fin 2, ∀ a b,
      HasDerivAt (fun s ↦ dP (Function.update k i s) a b)
        (matrixPartialDeriv i dP k a b) (k i) := fun i a b ↦ by
    rw [matrixPartialDeriv_apply, partialDeriv_def]
    exact (hasDerivAt_comp_update i
      ((hdPC1 a b).differentiable one_ne_zero k)).differentiableAt.hasDerivAt
  have hUpdD : ∀ i j : Fin 2, ∀ a b,
      HasDerivAt (fun s ↦ matrixPartialDeriv j (P t₀) (Function.update k i s) a b)
        (matrixPartialDeriv2 i j (P t₀) k a b) (k i) := fun i j a b ↦ by
    have hDj : ContDiff ℝ 1 (fun x ↦ matrixPartialDeriv j (P t₀) x a b) := by
      rw [show (fun x ↦ matrixPartialDeriv j (P t₀) x a b) =
        partialDeriv j (fun x ↦ P t₀ x a b) from
        funext fun x ↦ matrixPartialDeriv_apply j (P t₀) x a b]
      exact_mod_cast contDiff_partialDeriv (m := 1) j (hPt0C2 a b)
    have h1 :=
      (hasDerivAt_comp_update i (hDj.differentiable one_ne_zero k)).differentiableAt.hasDerivAt
    refine h1.congr_deriv ?_
    rw [matrixPartialDeriv2_apply, partialDeriv2_def, partialDeriv_def]
    congr 1; funext s; exact matrixPartialDeriv_apply j (P t₀) (Function.update k i s) a b
  have hDiv0_C := hTraceDeriv (hUpdP 0) (hUpddP 0) (hUpdD 0 1)
  have hDiv1_C := hTraceDeriv (hUpdP 1) (hUpdD 1 0) (hUpddP 1)
  simp only [Function.update_eq_self] at hDiv0_C hDiv1_C
  have hLHS : deriv (fun t ↦ bzBerryCurvature (P t) k) t₀ =
      -2 * ((dP k * matrixComm (matrixPartialDeriv 0 (P t₀) k) (matrixPartialDeriv 1 (P t₀) k) +
        P t₀ k * matrixComm (matrixPartialDeriv 0 dP k) (matrixPartialDeriv 1 (P t₀) k) +
        P t₀ k * matrixComm (matrixPartialDeriv 0 (P t₀) k)
          (matrixPartialDeriv 1 dP k)).trace).im := by
    simp only [bzBerryCurvature_def, berryCurvatureDensity_apply]
    rw [deriv_const_mul_field (-2 : ℝ)]
    have hImL : HasDerivAt (fun t ↦ ((P t k * matrixComm (matrixPartialDeriv 0 (P t) k)
          (matrixPartialDeriv 1 (P t) k)).trace).im)
        ((dP k * matrixComm (matrixPartialDeriv 0 (P t₀) k) (matrixPartialDeriv 1 (P t₀) k) +
          P t₀ k * matrixComm (matrixPartialDeriv 0 dP k) (matrixPartialDeriv 1 (P t₀) k) +
          P t₀ k * matrixComm (matrixPartialDeriv 0 (P t₀) k)
            (matrixPartialDeriv 1 dP k)).trace).im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hLHS_C
    exact congrArg (-2 * ·) hImL.deriv
  have hDiv0 : partialDeriv 0 (fun x ↦
        -2 * ((P t₀ x * matrixComm (dP x) (matrixPartialDeriv 1 (P t₀) x)).trace).im) k =
      -2 * ((matrixPartialDeriv 0 (P t₀) k * matrixComm (dP k) (matrixPartialDeriv 1 (P t₀) k) +
        P t₀ k * matrixComm (matrixPartialDeriv 0 dP k) (matrixPartialDeriv 1 (P t₀) k) +
        P t₀ k * matrixComm (dP k) (matrixPartialDeriv2 0 1 (P t₀) k)).trace).im := by
    rw [partialDeriv_def, deriv_const_mul_field (-2 : ℝ)]
    have hIm0 : HasDerivAt (fun s ↦ ((P t₀ (Function.update k 0 s) *
          matrixComm (dP (Function.update k 0 s))
            (matrixPartialDeriv 1 (P t₀) (Function.update k 0 s))).trace).im)
        ((matrixPartialDeriv 0 (P t₀) k * matrixComm (dP k) (matrixPartialDeriv 1 (P t₀) k) +
          P t₀ k * matrixComm (matrixPartialDeriv 0 dP k) (matrixPartialDeriv 1 (P t₀) k) +
          P t₀ k * matrixComm (dP k) (matrixPartialDeriv2 0 1 (P t₀) k)).trace).im (k 0) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (k 0) hDiv0_C
    exact congrArg (-2 * ·) hIm0.deriv
  have hDiv1 : partialDeriv 1 (fun x ↦
        -2 * ((P t₀ x * matrixComm (matrixPartialDeriv 0 (P t₀) x) (dP x)).trace).im) k =
      -2 * ((matrixPartialDeriv 1 (P t₀) k * matrixComm (matrixPartialDeriv 0 (P t₀) k) (dP k) +
        P t₀ k * matrixComm (matrixPartialDeriv2 1 0 (P t₀) k) (dP k) +
        P t₀ k * matrixComm (matrixPartialDeriv 0 (P t₀) k)
          (matrixPartialDeriv 1 dP k)).trace).im := by
    rw [partialDeriv_def, deriv_const_mul_field (-2 : ℝ)]
    have hIm1 : HasDerivAt (fun s ↦ ((P t₀ (Function.update k 1 s) *
          matrixComm (matrixPartialDeriv 0 (P t₀) (Function.update k 1 s))
            (dP (Function.update k 1 s))).trace).im)
        ((matrixPartialDeriv 1 (P t₀) k * matrixComm (matrixPartialDeriv 0 (P t₀) k) (dP k) +
          P t₀ k * matrixComm (matrixPartialDeriv2 1 0 (P t₀) k) (dP k) +
          P t₀ k * matrixComm (matrixPartialDeriv 0 (P t₀) k)
            (matrixPartialDeriv 1 dP k)).trace).im (k 1) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (k 1) hDiv1_C
    exact congrArg (-2 * ·) hIm1.deriv
  have hIdem := (hSlater t₀ k).isIdempotentElem
  have hPD_t : IsProjectorDeriv (P t₀ k) (dP k) := by
    rw [isProjectorDeriv_iff]; ext a b
    have hSq : HasDerivAt (fun t ↦ (P t k * P t k) a b)
        ((dP k * P t₀ k + P t₀ k * dP k) a b) t₀ := by
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun c : n ↦ fun _ ↦
        (hdP k a c).fun_mul (hdP k c b)
      simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hSum
    have hEq : (fun t ↦ (P t k * P t k) a b) = fun t ↦ P t k a b :=
      funext fun t ↦ congr_fun (congr_fun (hSlater t k).mul_self a) b
    rw [hEq] at hSq
    exact hSq.unique (hdP k a b)
  have hPD_s : ∀ i : Fin 2, IsProjectorDeriv (P t₀ k) (matrixPartialDeriv i (P t₀) k) := fun i ↦
    isProjectorDeriv_matrixPartialDeriv (fun x ↦ (hSlater t₀ x).isIdempotentElem)
      (fun a b ↦ (hUpdP i a b).differentiableAt)
  have hKill : ∀ {X Y Z : Matrix n n ℂ},
      IsProjectorDeriv (P t₀ k) X → IsProjectorDeriv (P t₀ k) Y → IsProjectorDeriv (P t₀ k) Z →
      (X * matrixComm Y Z).trace = 0 := fun hX hY hZ ↦ by
    rw [matrixComm_def, mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
      trace_mul_mul_eq_zero_of_isProjectorDeriv hIdem hX hY hZ,
      trace_mul_mul_eq_zero_of_isProjectorDeriv hIdem hX hZ hY, sub_self]
  have hComm2 : matrixPartialDeriv2 1 0 (P t₀) k = matrixPartialDeriv2 0 1 (P t₀) k := by
    ext a b
    rw [matrixPartialDeriv2_apply, matrixPartialDeriv2_apply]
    exact partialDeriv2_comm_of_C2 (hPt0C2 a b) k
  rw [hLHS, hDiv0, hDiv1]
  simp only [Matrix.trace_add, hKill hPD_t (hPD_s 0) (hPD_s 1),
    hKill (hPD_s 0) hPD_t (hPD_s 1), hKill (hPD_s 1) (hPD_s 0) hPD_t, zero_add, hComm2,
    matrixComm_skew (matrixPartialDeriv2 0 1 (P t₀) k) (dP k), mul_neg, Matrix.trace_neg,
    Complex.add_im, Complex.neg_im]
  ring

/-- Instantaneous topological conservation of the Chern number (`arxiv_v2.tex:214-215`):
along any smooth $2\pi$-periodic Slater-projector evolution $P(t, \mathbf{k})$,
$\frac{d}{dt} \mathcal{C}(P(t)) = 0$. -/
theorem hasDerivAt_bzChernNumber_along_smooth_periodic_flow
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hSlater : ∀ t k, IsSlaterProjector (P t k))
    (hPC2 : ∀ a b, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b)) :
    HasDerivAt (fun t ↦ bzChernNumber (P t)) 0 t₀ := by
  let P' : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun t k ↦
    Matrix.of fun a b ↦ deriv (fun s ↦ P s k a b) t
  have hDiffP : ∀ t k a b, HasDerivAt (fun s ↦ P s k a b) (P' t k a b) t := fun t k a b ↦ by
    have h1 := ((hPC2 a b).differentiable (by norm_num) (t, k)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_prodMk_fst t k)
    simpa [P', Function.comp_def] using h1.differentiableAt.hasDerivAt
  let D : Fin 2 → ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun i t k ↦ matrixPartialDeriv i (P t) k
  let D' : Fin 2 → ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun i t k ↦
    Matrix.of fun a b ↦ partialDeriv i (fun x ↦ deriv (fun s ↦ P s x a b) t) k
  have hDC1 : ∀ i a b, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ D i p.1 p.2 a b) := fun i a b ↦ by
    simpa only [D, matrixPartialDeriv_apply] using contDiff1_spaceDeriv_of_jointC2 i (hPC2 a b)
  have hDCont : ∀ i a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ D i p.1 p.2 a b) := fun i a b ↦
    (hDC1 i a b).continuous
  have hP'Cont : ∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ P' p.1 p.2 a b) := fun a b ↦
    (contDiff1_timeDeriv_of_jointC2 (hPC2 a b)).continuous
  have hD'Cont : ∀ i a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ D' i p.1 p.2 a b) := by
    intro i a b
    have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ D' i p.1 p.2 a b) =
        fun p ↦ deriv (fun s ↦ D i s p.2 a b) p.1 := funext fun ⟨t, k⟩ ↦ by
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
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦ bzBerryCurvature (P t) k
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦
    -2 * ((P' t k * matrixComm (D 0 t k) (D 1 t k) +
      P t k * matrixComm (D' 0 t k) (D 1 t k) +
      P t k * matrixComm (D 0 t k) (D' 1 t k)).trace).im
  have hContTriple : ∀ (U V W : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ),
      (∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ U p.1 p.2 a b)) →
      (∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ V p.1 p.2 a b)) →
      (∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ W p.1 p.2 a b)) →
      Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦
        ((U p.1 p.2 * matrixComm (V p.1 p.2) (W p.1 p.2)).trace).im) := by
    intro U V W hU hV hW
    rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦
          ((U p.1 p.2 * matrixComm (V p.1 p.2) (W p.1 p.2)).trace).im) =
        fun p ↦ ∑ a : n, ∑ b : n, (U p.1 p.2 a b *
          ((∑ c : n, V p.1 p.2 b c * W p.1 p.2 c a) -
            ∑ c : n, W p.1 p.2 b c * V p.1 p.2 c a)).im from
      funext fun ⟨t, k⟩ ↦ by
        simp [matrixComm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.im_sum]]
    fun_prop
  have hFCont : Continuous (Function.uncurry F) := by
    rw [show Function.uncurry F = fun p : ℝ × (Fin 2 → ℝ) ↦
        -2 * ((P p.1 p.2 * matrixComm (D 0 p.1 p.2) (D 1 p.1 p.2)).trace).im from
      funext fun ⟨t, k⟩ ↦ by simp [F, bzBerryCurvature_def, berryCurvatureDensity_apply, D]]
    exact continuous_const.mul (hContTriple P (D 0) (D 1)
      (fun a b ↦ (hPC2 a b).continuous) (hDCont 0) (hDCont 1))
  have hF'Cont : Continuous (Function.uncurry F') := by
    rw [show Function.uncurry F' = fun p : ℝ × (Fin 2 → ℝ) ↦
        -2 * (((P' p.1 p.2 * matrixComm (D 0 p.1 p.2) (D 1 p.1 p.2)).trace).im +
          ((P p.1 p.2 * matrixComm (D' 0 p.1 p.2) (D 1 p.1 p.2)).trace).im +
          ((P p.1 p.2 * matrixComm (D 0 p.1 p.2) (D' 1 p.1 p.2)).trace).im) from
      funext fun ⟨t, k⟩ ↦ by
        simp only [Function.uncurry_apply_pair, F']
        rw [Matrix.trace_add, Matrix.trace_add, Complex.add_im, Complex.add_im]]
    exact continuous_const.mul
      (((hContTriple P' (D 0) (D 1) hP'Cont (hDCont 0) (hDCont 1)).fun_add
        (hContTriple P (D' 0) (D 1) (fun a b ↦ (hPC2 a b).continuous) (hD'Cont 0)
          (hDCont 1))).fun_add
        (hContTriple P (D 0) (D' 1) (fun a b ↦ (hPC2 a b).continuous) (hDCont 0) (hD'Cont 1)))
  have hFDeriv : ∀ t k, HasDerivAt (fun s ↦ F s k) (F' t k) t := by
    intro t k
    have hDiffD : ∀ i : Fin 2, ∀ a b,
        HasDerivAt (fun s ↦ D i s k a b) (D' i t k a b) t := fun i a b ↦ by
      simpa only [D, D', Matrix.of_apply, matrixPartialDeriv_apply] using
        hasDerivAt_spaceDeriv_of_jointC2 i (hPC2 a b) t k
    have hProd3 : ∀ {U V W : ℝ → Matrix n n ℂ} {dU dV dW : Matrix n n ℂ},
        (∀ a b, HasDerivAt (fun s ↦ U s a b) (dU a b) t) →
        (∀ a b, HasDerivAt (fun s ↦ V s a b) (dV a b) t) →
        (∀ a b, HasDerivAt (fun s ↦ W s a b) (dW a b) t) →
        HasDerivAt (fun s ↦ (U s * (V s * W s)).trace)
          ((dU * (V t * W t) + U t * (dV * W t) + U t * (V t * dW)).trace) t := by
      intro U V W dU dV dW hU hV hW
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun c : n ↦ fun _ ↦
            (hU a b).fun_mul ((hV b c).fun_mul (hW c a))
      convert hSum using 1
      · funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
          Finset.sum_add_distrib, mul_add, add_assoc]
    have hC : HasDerivAt (fun s ↦ (P s k * matrixComm (D 0 s k) (D 1 s k)).trace)
        ((P' t k * matrixComm (D 0 t k) (D 1 t k) +
          P t k * matrixComm (D' 0 t k) (D 1 t k) +
          P t k * matrixComm (D 0 t k) (D' 1 t k)).trace) t := by
      have hSub := (hProd3 (hDiffP t k) (hDiffD 0) (hDiffD 1)).fun_sub
        (hProd3 (hDiffP t k) (hDiffD 1) (hDiffD 0))
      convert hSub using 1
      · funext s; simp [matrixComm_def, mul_sub, Matrix.trace_sub]
      · simp only [matrixComm_def, mul_sub, Matrix.trace_add, Matrix.trace_sub]; ring
    have hIm := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hC).const_mul (-2 : ℝ)
    simp only [F, bzBerryCurvature_def, berryCurvatureDensity_apply]
    exact hIm
  have hIntDeriv := (hasDerivAt_bzIntegral t₀ hFCont hF'Cont hFDeriv).const_mul (4 * Real.pi)⁻¹
  have hF'Eq : F' t₀ = fun k ↦
      partialDeriv 0 (fun x ↦
          -2 * ((P t₀ x * matrixComm (P' t₀ x) (matrixPartialDeriv 1 (P t₀) x)).trace).im) k +
        partialDeriv 1 (fun x ↦
          -2 * ((P t₀ x * matrixComm (matrixPartialDeriv 0 (P t₀) x) (P' t₀ x)).trace).im) k := by
    funext k
    rw [← (hFDeriv t₀ k).deriv]
    exact deriv_berryCurvature_eq_div hSlater hPC2 (hDiffP t₀)
  have hP'Per : IsBZPeriodic (P' t₀) := by
    rw [isBZPeriodic_iff]
    constructor
    · intro k; ext a b
      have h1 := hDiffP t₀ ![k 0 + 2 * Real.pi, k 1] a b
      have h2 := hDiffP t₀ k a b
      have hEq : (fun s ↦ P s ![k 0 + 2 * Real.pi, k 1] a b) = fun s ↦ P s k a b :=
        funext fun s ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer s)).1 k) a) b
      rw [hEq] at h1
      exact h1.unique h2
    · intro k; ext a b
      have h1 := hDiffP t₀ ![k 0, k 1 + 2 * Real.pi] a b
      have h2 := hDiffP t₀ k a b
      have hEq : (fun s ↦ P s ![k 0, k 1 + 2 * Real.pi] a b) = fun s ↦ P s k a b :=
        funext fun s ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer s)).2 k) a) b
      rw [hEq] at h1
      exact h1.unique h2
  have hPt0C2 : ∀ a b, ContDiff ℝ 2 (fun x ↦ P t₀ x a b) := fun a b ↦
    (hPC2 a b).comp (contDiff_const.prodMk contDiff_id)
  have hP't0C1 : ∀ a b, ContDiff ℝ 1 (fun x ↦ P' t₀ x a b) := fun a b ↦
    (contDiff1_timeDeriv_of_jointC2 (hPC2 a b)).comp (contDiff_const.prodMk contDiff_id)
  have hJ_C1 : ∀ (U V W : (Fin 2 → ℝ) → Matrix n n ℂ),
      (∀ a b, ContDiff ℝ 1 (fun x ↦ U x a b)) →
      (∀ a b, ContDiff ℝ 1 (fun x ↦ V x a b)) →
      (∀ a b, ContDiff ℝ 1 (fun x ↦ W x a b)) →
      ContDiff ℝ 1 (fun x ↦ -2 * ((U x * matrixComm (V x) (W x)).trace).im) := by
    intro U V W hU hV hW
    have hEq : (fun x ↦ -2 * ((U x * matrixComm (V x) (W x)).trace).im) =
        fun x ↦ -2 * ∑ a : n, ∑ b : n,
          Complex.imCLM (U x a b * ((∑ c : n, V x b c * W x c a) -
            ∑ c : n, W x b c * V x c a)) := by
      funext x
      simp [matrixComm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.im_sum]
    rw [hEq]
    exact contDiff_const.mul (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
      Complex.imCLM.contDiff.comp ((hU a b).mul ((ContDiff.sum fun c _ ↦ (hV b c).mul (hW c a)).sub
        (ContDiff.sum fun c _ ↦ (hW b c).mul (hV c a)))))
  let J₀ : (Fin 2 → ℝ) → ℝ := fun x ↦
    -2 * ((P t₀ x * matrixComm (P' t₀ x) (matrixPartialDeriv 1 (P t₀) x)).trace).im
  let J₁ : (Fin 2 → ℝ) → ℝ := fun x ↦
    -2 * ((P t₀ x * matrixComm (matrixPartialDeriv 0 (P t₀) x) (P' t₀ x)).trace).im
  have hPt0Per' := (isBZPeriodic_iff _).mp (hPPer t₀)
  have hP'Per' := (isBZPeriodic_iff _).mp hP'Per
  have hD0Per' := (isBZPeriodic_iff _).mp (isBZPeriodic_matrixPartialDeriv 0 (hPPer t₀))
  have hD1Per' := (isBZPeriodic_iff _).mp (isBZPeriodic_matrixPartialDeriv 1 (hPPer t₀))
  have hJ0Per : IsBZPeriodic J₀ := (isBZPeriodic_iff _).mpr
    ⟨fun x ↦ by simp [J₀, hPt0Per'.1 x, hP'Per'.1 x, hD1Per'.1 x],
     fun x ↦ by simp [J₀, hPt0Per'.2 x, hP'Per'.2 x, hD1Per'.2 x]⟩
  have hJ1Per : IsBZPeriodic J₁ := (isBZPeriodic_iff _).mpr
    ⟨fun x ↦ by simp [J₁, hPt0Per'.1 x, hP'Per'.1 x, hD0Per'.1 x],
     fun x ↦ by simp [J₁, hPt0Per'.2 x, hP'Per'.2 x, hD0Per'.2 x]⟩
  have hJ0C1 : ContDiff ℝ 1 J₀ := hJ_C1 (P t₀) (P' t₀) (matrixPartialDeriv 1 (P t₀))
    (fun a b ↦ (hPt0C2 a b).of_le (by norm_num)) hP't0C1
    (fun a b ↦ by
      rw [show (fun x ↦ matrixPartialDeriv 1 (P t₀) x a b) =
        partialDeriv 1 (fun x ↦ P t₀ x a b) from
        funext fun x ↦ matrixPartialDeriv_apply 1 (P t₀) x a b]
      exact_mod_cast contDiff_partialDeriv (m := 1) 1 (hPt0C2 a b))
  have hJ1C1 : ContDiff ℝ 1 J₁ := hJ_C1 (P t₀) (matrixPartialDeriv 0 (P t₀)) (P' t₀)
    (fun a b ↦ (hPt0C2 a b).of_le (by norm_num))
    (fun a b ↦ by
      rw [show (fun x ↦ matrixPartialDeriv 0 (P t₀) x a b) =
        partialDeriv 0 (fun x ↦ P t₀ x a b) from
        funext fun x ↦ matrixPartialDeriv_apply 0 (P t₀) x a b]
      exact_mod_cast contDiff_partialDeriv (m := 1) 0 (hPt0C2 a b)) hP't0C1
  have hIntZero : bzIntegral (F' t₀) = 0 := by
    rw [hF'Eq, bzIntegral_add (continuous_partialDeriv_of_C1 0 hJ0C1).continuousOn
        (continuous_partialDeriv_of_C1 1 hJ1C1).continuousOn,
      bzIntegral_partialDeriv_eq_zero 0 hJ0Per hJ0C1,
      bzIntegral_partialDeriv_eq_zero 1 hJ1Per hJ1C1, add_zero]
  rw [hIntZero, mul_zero] at hIntDeriv
  simpa only [bzChernNumber_def] using hIntDeriv

/-- Global topological conservation of the Chern number (`arxiv_v2.tex:214-215`): along any smooth
$2\pi$-periodic Slater-projector evolution $P(t, \mathbf{k})$,
$\mathcal{C}(P(b)) = \mathcal{C}(P(a))$ for all $a \le b$. -/
theorem bzChernNumber_const_along_smooth_periodic_flow
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hSlater : ∀ t k, IsSlaterProjector (P t k))
    (hPC2 : ∀ r c, ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 r c)) :
    bzChernNumber (P b) = bzChernNumber (P a) :=
  const_on_Icc_of_hasDerivAt_zero hab fun _ _ ↦
    hasDerivAt_bzChernNumber_along_smooth_periodic_flow hPPer hSlater hPC2

end ChernConservation

end Papers.arxiv_2511_11394

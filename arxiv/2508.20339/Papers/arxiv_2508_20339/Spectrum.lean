module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20339.CollocationAdjoint

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fokker–Planck and Koopman Eigenpairs, Biorthogonality, and Spectral Mode Expansion

Formalizes the forward and backward eigenvalue problems, stationary probability densities,
biorthogonality on rectangular domains, the robustly oscillatory spectral gap condition, and the
time-dependent spectral mode PDE identities from Section 2 (`\label{sec: ml : math prelim}`,
lines 156–183 of `sub1.tex`, `arXiv:2508.20339v1`) under standard
Lean axioms:

1. **Forward and backward eigenpairs and stationary densities**:
   `IsForwardEigenpair`, `IsBackwardEigenpair`, `IsForwardEigenpair.conj`,
   `IsBackwardEigenpair.conj`, `isBackwardEigenpair_zero_one`, `IsStationaryDensity`, and
   `IsStationaryDensity.isForwardEigenpair_zero`.
2. **Biorthogonality on rectangular domains**:
   `integral_mul_eq_zero_of_eigenpair_ne` and concrete intended-domain eigenpair/biorthogonality
   witness `dirichlet_eigenpair_biorthogonality_witness`.
3. **Robustly oscillatory spectrum and gap-factor discrepancy**:
   `IsRobustlyOscillatorySpec`, `IsRobustlyOscillatorySpec.re_lt_re_one`, positive witness
   `isRobustlyOscillatorySpec_parabolic_witness`, and gap-factor counterexample
   `not_more_negative_real_part_of_upsilon_lt_one`.
4. **Spectral mode expansion and forward/backward Kolmogorov PDE derivatives**:
   `spectralModeTerm`, `hasDerivAt_spectralModeTerm_t`, `hasDerivAt_spectralModeTerm_s`,
   `exp_mul_add_conj_eq_two_re`, `spectralModeTerm_add_conj`, and finite-mode transition expansion
   PDE identities `hasDerivAt_finiteSpectralExpansion_t` and
   `hasDerivAt_finiteSpectralExpansion_s`.

## Source correspondence

Anchored to `sub1.tex` (`arXiv:2508.20339v1`):

- Forward and backward eigenvalue problems (`\label{eq: ml : eigenvalue equations}`, lines 156–164):
  `IsForwardEigenpair`, `IsBackwardEigenpair`, `IsForwardEigenpair.conj`,
  `IsBackwardEigenpair.conj`, `isBackwardEigenpair_zero_one`, `IsStationaryDensity`, and
  `IsStationaryDensity.isForwardEigenpair_zero`.
- Biorthonormal eigenfunctions and compact rectangular domain (`\label{sec: ml : math prelim}`,
  lines 167–183): `integral_mul_eq_zero_of_eigenpair_ne` and
  `dirichlet_eigenpair_biorthogonality_witness`.
- Robustly oscillatory spectral assumptions (`\label{sec: ml : math prelim}`, line 166):
  `IsRobustlyOscillatorySpec`, `IsRobustlyOscillatorySpec.re_lt_re_one`,
  `isRobustlyOscillatorySpec_parabolic_witness`, and
  `not_more_negative_real_part_of_upsilon_lt_one`.
- Eigenfunction expansion of the transition density (`\label{eq: ml : inf sum}`, lines 168–180):
  `spectralModeTerm`,
  `hasDerivAt_spectralModeTerm_t`, `hasDerivAt_spectralModeTerm_s`, `exp_mul_add_conj_eq_two_re`,
  `spectralModeTerm_add_conj`, `hasDerivAt_finiteSpectralExpansion_t`, and
  `hasDerivAt_finiteSpectralExpansion_s`.

## Formalization Notes

Section 2 (`sub1.tex`, line 166) states condition (iii) of a *robustly oscillatory* system as:
"all other eigenvalues $\lambda'$ have more negative real parts,
$\Re[\lambda'] < \upsilon\,\Re[\lambda_1]$, where $0 < \upsilon \in \mathbb{R}$." Because
$\Re[\lambda_1] < 0$ by condition (i), when $0 < \upsilon < 1$ we have
$\upsilon\,\Re[\lambda_1] > \Re[\lambda_1]$, allowing higher eigenvalues $\lambda'$ with
*less* negative real parts than $\lambda_1$ (`not_more_negative_real_part_of_upsilon_lt_one`).
Requiring $1 \le \upsilon$ repairs the implication $\Re[\lambda'] < \Re[\lambda_1]$
(`IsRobustlyOscillatorySpec.re_lt_re_one`).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology

section EigenpairsAndStationaryDensity

/-- Forward Fokker–Planck eigenpair $(\lambda, P)$ on $\Omega$: $P \in C^2(\Omega; \mathbb{C})$,
$P$ is not identically zero on $\Omega$, and $\mathcal{L}[P](x) = \lambda P(x)$ for all
$x \in \Omega$. -/
def IsForwardEigenpair {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ)
    (P : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiffOn ℝ 2 P Ω ∧ (∃ x ∈ Ω, P x ≠ 0) ∧
    ∀ x ∈ Ω, forwardOpC f g P x = lam * P x

/-- Definitional expansion of `IsForwardEigenpair`. -/
lemma isForwardEigenpair_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsForwardEigenpair f g Ω lam P =
      (ContDiffOn ℝ 2 P Ω ∧ (∃ x ∈ Ω, P x ≠ 0) ∧ ∀ x ∈ Ω, forwardOpC f g P x = lam * P x) := by
  rfl

/-- Characterization of `IsForwardEigenpair`. -/
@[simp, grind =] lemma isForwardEigenpair_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (P : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsForwardEigenpair f g Ω lam P ↔
      ContDiffOn ℝ 2 P Ω ∧ (∃ x ∈ Ω, P x ≠ 0) ∧ ∀ x ∈ Ω, forwardOpC f g P x = lam * P x := by
  rfl

/-- Backward SKO eigenpair $(\lambda, Q)$ on $\Omega$: $Q \in C^2(\Omega; \mathbb{C})$, $Q$ is not
identically zero on $\Omega$, and $\mathcal{L}^\dagger[Q](x) = \lambda Q(x)$ for all
$x \in \Omega$. -/
def IsBackwardEigenpair {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (Q : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiffOn ℝ 2 Q Ω ∧ (∃ x ∈ Ω, Q x ≠ 0) ∧ ∀ x ∈ Ω, backwardOpC f g Q x = lam * Q x

/-- Definitional expansion of `IsBackwardEigenpair`. -/
lemma isBackwardEigenpair_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsBackwardEigenpair f g Ω lam Q =
      (ContDiffOn ℝ 2 Q Ω ∧ (∃ x ∈ Ω, Q x ≠ 0) ∧ ∀ x ∈ Ω, backwardOpC f g Q x = lam * Q x) := by
  rfl

/-- Characterization of `IsBackwardEigenpair`. -/
@[simp, grind =] lemma isBackwardEigenpair_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (lam : ℂ) (Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsBackwardEigenpair f g Ω lam Q ↔
      ContDiffOn ℝ 2 Q Ω ∧ (∃ x ∈ Ω, Q x ≠ 0) ∧ ∀ x ∈ Ω, backwardOpC f g Q x = lam * Q x := by
  rfl

/-- Complex-conjugate symmetry of `IsForwardEigenpair`: if $(\lambda, P)$ is a forward eigenpair
on $\Omega$, then $(\overline{\lambda}, \overline{P})$ is also a forward eigenpair on $\Omega$. -/
theorem IsForwardEigenpair.conj {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ} {P : EuclideanSpace ℝ (Fin n) → ℂ}
    (hP : IsForwardEigenpair f g Ω lam P) :
    IsForwardEigenpair f g Ω (star lam) (star ∘ P) := by
  rw [isForwardEigenpair_iff] at hP ⊢
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hP.1, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hne⟩ := hP.2.1; exact ⟨x₀, hx₀, by simpa using hne⟩
  · rw [forwardOpC_conj, hP.2.2 x hx]; simp

/-- Complex-conjugate symmetry of `IsBackwardEigenpair`: if $(\lambda, Q)$ is a backward eigenpair
on $\Omega$, then $(\overline{\lambda}, \overline{Q})$ is also a backward eigenpair on $\Omega$. -/
theorem IsBackwardEigenpair.conj {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ} {Q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hQ : IsBackwardEigenpair f g Ω lam Q) :
    IsBackwardEigenpair f g Ω (star lam) (star ∘ Q) := by
  rw [isBackwardEigenpair_iff] at hQ ⊢
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hQ.1, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hne⟩ := hQ.2.1; exact ⟨x₀, hx₀, by simpa using hne⟩
  · rw [backwardOpC_conj, hQ.2.2 x hx]; simp

/-- The constant function $1$ is a backward eigenfunction with eigenvalue $0$ on any nonempty
domain $\Omega$. -/
theorem isBackwardEigenpair_zero_one {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty) :
    IsBackwardEigenpair f g Ω 0 (fun _ ↦ 1) := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  rw [isBackwardEigenpair_iff]
  exact ⟨contDiffOn_const, ⟨x₀, hx₀, one_ne_zero⟩, fun x _ ↦ by simp⟩

/-- Stationary probability density $P_0 : \mathbb{R}^n \to \mathbb{R}$ on $\Omega$: $P_0$ is $C^2$
on $\Omega$, nonnegative on $\Omega$, integrable on $\Omega$ with $\int_\Omega P_0(x)\,dx = 1$, and
satisfies $\mathcal{L}[P_0](x) = 0$ for all $x \in \Omega$. -/
def IsStationaryDensity {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 P₀ Ω ∧ (∀ x ∈ Ω, 0 ≤ P₀ x) ∧ IntegrableOn P₀ Ω volume ∧
    (∫ x in Ω, P₀ x = 1) ∧ ∀ x ∈ Ω, forwardOp f g P₀ x = 0

/-- Definitional expansion of `IsStationaryDensity`. -/
lemma isStationaryDensity_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStationaryDensity f g Ω P₀ = (ContDiffOn ℝ 2 P₀ Ω ∧ (∀ x ∈ Ω, 0 ≤ P₀ x) ∧
      IntegrableOn P₀ Ω volume ∧ (∫ x in Ω, P₀ x = 1) ∧ ∀ x ∈ Ω, forwardOp f g P₀ x = 0) := by
  rfl

/-- Characterization of `IsStationaryDensity`. -/
@[simp, grind =] lemma isStationaryDensity_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStationaryDensity f g Ω P₀ ↔ ContDiffOn ℝ 2 P₀ Ω ∧ (∀ x ∈ Ω, 0 ≤ P₀ x) ∧
      IntegrableOn P₀ Ω volume ∧ (∫ x in Ω, P₀ x = 1) ∧ ∀ x ∈ Ω, forwardOp f g P₀ x = 0 := by
  rfl

/-- Every stationary probability density $P_0$ on $\Omega$ defines a complex forward eigenpair
$(0, P_0)$ for the Fokker–Planck operator `forwardOpC`. -/
theorem IsStationaryDensity.isForwardEigenpair_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {P₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP₀ : IsStationaryDensity f g Ω P₀) :
    IsForwardEigenpair f g Ω 0 (fun x ↦ (P₀ x : ℂ)) := by
  rw [isStationaryDensity_iff] at hP₀
  rcases hP₀ with ⟨hc2, _, _, hint1, hop⟩
  have hne : ∃ x ∈ Ω, (P₀ x : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ x in Ω, P₀ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ Complex.ofReal_eq_zero.mp (hall x hx)
    linarith
  rw [isForwardEigenpair_iff]
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hc2, hne, fun x hx ↦ ?_⟩
  rw [forwardOpC_ofReal, hop x hx]
  simp

end EigenpairsAndStationaryDensity

section BiorthogonalityOnRectBox

/-- Biorthogonality on `rectBox a b`: if $(\lambda, P)$ is a forward eigenpair and $(\mu, Q)$ is a
backward eigenpair on an open domain $\Omega \supseteq \mathrm{rectBox}\,a\,b$ with
$\lambda \ne \mu$ and vanishing boundary values $P = 0$, $Q = 0$ on all faces of `rectBox a b`,
then $\int_{\mathrm{rectBox}\,a\,b} P(x) Q(x)\,dx = 0$. -/
theorem integral_mul_eq_zero_of_eigenpair_ne {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (hbox : rectBox a b ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {lam μ : ℂ} {P Q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) Ω)
    (hP : IsForwardEigenpair f g Ω lam P) (hQ : IsBackwardEigenpair f g Ω μ Q) (hne : lam ≠ μ)
    (hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → P x = 0 ∧ Q x = 0) :
    ∫ x in rectBox a b, P x * Q x = 0 := by
  rw [isForwardEigenpair_iff] at hP
  rw [isBackwardEigenpair_iff] at hQ
  have hbox_meas : MeasurableSet (rectBox a b) := measurableSet_rectBox a b
  have hadj := integral_forwardOpC_mul_eq_of_contDiffOn hΩ hab hbox hf hg hP.1 hQ.1 hbc
  have hL : ∫ x in rectBox a b, forwardOpC f g P x * Q x =
      lam * ∫ x in rectBox a b, P x * Q x := by
    rw [setIntegral_congr_fun hbox_meas fun x hx ↦ by rw [hP.2.2 x (hbox hx), mul_assoc],
      integral_const_mul]
  have hR : ∫ x in rectBox a b, P x * backwardOpC f g Q x =
      μ * ∫ x in rectBox a b, P x * Q x := by
    rw [setIntegral_congr_fun hbox_meas fun x hx ↦ by
      rw [hQ.2.2 x (hbox hx), mul_left_comm], integral_const_mul]
  have hdiff : (lam - μ) * ∫ x in rectBox a b, P x * Q x = 0 := by
    linear_combination hL.symm.trans (hadj.trans hR)
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma coordDeriv_sin_freq (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (k * y 0)) x =
      k * Real.cos (k * x 0) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k (x 0) := by
    simpa using (hasDerivAt_id (x 0)).const_mul k
  have hφ : HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (k * Real.cos (k * x 0)) (x 0) := by
    simpa [mul_comm] using hlin.sin
  have hfd : HasFDerivAt ((fun t : ℝ ↦ Real.sin (k * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (k * Real.cos (k * x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    hφ.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [coordDeriv_apply]
  change (fderiv ℝ ((fun t : ℝ ↦ Real.sin (k * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0)) x)
      (EuclideanSpace.single 0 1) = _
  rw [hfd.fderiv]; simp

private lemma coordDeriv_cos_freq (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * Real.cos (k * y 0)) x =
      -(k ^ 2) * Real.sin (k * x 0) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k (x 0) := by
    simpa using (hasDerivAt_id (x 0)).const_mul k
  have hψ : HasDerivAt (fun t : ℝ ↦ k * Real.cos (k * t)) (-(k ^ 2) * Real.sin (k * x 0)) (x 0) :=
    (hlin.cos.const_mul k).congr_deriv (by ring)
  have hfd : HasFDerivAt ((fun t : ℝ ↦ k * Real.cos (k * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(k ^ 2) * Real.sin (k * x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    hψ.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [coordDeriv_apply]
  change (fderiv ℝ ((fun t : ℝ ↦ k * Real.cos (k * t)) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0)) x)
      (EuclideanSpace.single 0 1) = _
  rw [hfd.fderiv]; simp

/-- **Concrete eigenpair and biorthogonality witness on `[0, π]`**: for 1D zero-drift diffusion
with $g \equiv \sqrt{2}\,I_1$ on $\Omega = \mathbb{R}$, $P(x) = \sin(x_0)$ is a forward eigenmode
with eigenvalue $-1$ and $Q(x) = \sin(2 x_0)$ is a backward eigenmode with eigenvalue $-4 \ne -1$,
both vanish on the boundary faces of `rectBox ![0] ![π]`, and their pairing integral over
`rectBox ![0] ![π]` vanishes. -/
theorem dirichlet_eigenpair_biorthogonality_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ Real.sqrt 2
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ Real.pi
    let P : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (Real.sin (x 0) : ℂ)
    let Q : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (Real.sin (2 * x 0) : ℂ)
    IsSmoothItoSystem Set.univ f g ∧
      IsForwardEigenpair f g Set.univ (-1) P ∧
      IsBackwardEigenpair f g Set.univ (-4) Q ∧
      ∫ x in rectBox a b, P x * Q x = 0 := by
  intro f g a b P Q
  have hcov : ∀ y : EuclideanSpace ℝ (Fin 1), diffusionCov g y 0 0 = 2 := fun y ↦ by
    simp [g, diffusionCov_apply, Matrix.mul_apply, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hito : IsSmoothItoSystem Set.univ f g := by
    rw [isSmoothItoSystem_iff]
    refine ⟨contDiffOn_const, fun _ _ ↦ contDiffOn_const, fun x _ ↦ ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hcov x]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hsin1_c2 : ContDiff ℝ 2 P :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff)
  have hsin2_c2 : ContDiff ℝ 2 Q :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff))
  have hP_eig : IsForwardEigenpair f g Set.univ (-1) P := by
    rw [isForwardEigenpair_iff]
    refine ⟨hsin1_c2.contDiffOn, ⟨EuclideanSpace.single 0 (Real.pi / 2), trivial, ?_⟩, fun x _ ↦ ?_⟩
    · simp [P, EuclideanSpace.single]
    · have h2 : coordDeriv 0 (coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.sin (y 0)))
          x = -2 * Real.sin (x 0) := by
        have hstep1 : coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.sin (y 0)) =
            fun y ↦ 2 * (1 * Real.cos (1 * y 0)) := by
          ext y
          have hd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (1 * z 0)) y :=
            (Real.differentiable_sin.comp
              ((differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable)) y
          have hsm := hd.hasFDerivAt.const_smul (2 : ℝ)
          rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.sin (z 0)) =
              (2 : ℝ) • fun z ↦ Real.sin (1 * z 0) by ext z; simp,
            coordDeriv_apply, hsm.fderiv, smul_apply, smul_eq_mul,
            ← coordDeriv_apply, coordDeriv_sin_freq 1 y]
        have hstep2 : DifferentiableAt ℝ
            (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 * Real.cos (1 * y 0)) x :=
          ((differentiable_const _).mul (Real.differentiable_cos.comp
            ((differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable))) x
        have hsm2 := hstep2.hasFDerivAt.const_smul (2 : ℝ)
        rw [hstep1, show (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * (1 * Real.cos (1 * y 0))) =
            (2 : ℝ) • fun y ↦ 1 * Real.cos (1 * y 0) by ext y; simp,
          coordDeriv_apply, hsm2.fderiv, smul_apply, smul_eq_mul,
          ← coordDeriv_apply, coordDeriv_cos_freq 1 x]
        simp only [one_mul]; ring
      change forwardOpC f g (fun y ↦ (Real.sin (y 0) : ℂ)) x = (-1) * (Real.sin (x 0) : ℂ)
      rw [forwardOpC_ofReal, forwardOp_apply]
      simp only [Fin.sum_univ_one, f, Pi.zero_apply, PiLp.zero_apply, zero_mul, hcov]
      rw [show coordDeriv 0 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0 by
        simp [coordDeriv_apply], h2]
      push_cast; ring
  have hQ_eig : IsBackwardEigenpair f g Set.univ (-4) Q := by
    rw [isBackwardEigenpair_iff]
    refine ⟨hsin2_c2.contDiffOn, ⟨EuclideanSpace.single 0 (Real.pi / 4), trivial, ?_⟩, fun x _ ↦ ?_⟩
    · simp [Q, EuclideanSpace.single,
        show (2 : ℂ) * ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
    · have h2 : coordDeriv 0 (coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (2 * y 0)))
          x = -4 * Real.sin (2 * x 0) := by
        rw [show coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (2 * y 0)) =
            fun y ↦ 2 * Real.cos (2 * y 0) from funext (coordDeriv_sin_freq 2),
          coordDeriv_cos_freq 2 x]
        ring
      change backwardOpC f g (fun y ↦ (Real.sin (2 * y 0) : ℂ)) x =
        (-4) * (Real.sin (2 * x 0) : ℂ)
      rw [backwardOpC_ofReal, backwardOp_apply]
      simp only [Fin.sum_univ_one, f, Pi.zero_apply, PiLp.zero_apply, zero_mul, hcov, h2]
      push_cast; ring
  have hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → P x = 0 ∧ Q x = 0 := by
    intro i x _ hface; fin_cases i
    dsimp [P, Q, a, b] at hface ⊢
    rcases hface with h0 | hpi
    · rw [h0]; simp
    · rw [hpi]; simp [Real.sin_two_pi]
  exact ⟨hito, hP_eig, hQ_eig, integral_mul_eq_zero_of_eigenpair_ne isOpen_univ
    (fun _ ↦ Real.pi_pos.le) (subset_univ _) contDiffOn_const (fun _ _ ↦ contDiffOn_const)
    hP_eig hQ_eig (by norm_num) hbc⟩

end BiorthogonalityOnRectBox

section RobustlyOscillatoryAndModes

/-- Robustly oscillatory spectrum predicate for an indexed sequence of eigenvalues
`ev : ℕ → ℂ` and gap factor `υ : ℝ`:
(i) `ev 0 = 0` and all nontrivial eigenvalues have strictly negative real parts;
(ii) `(ev 1, ev 2)` is a nonreal complex-conjugate pair (`(ev 1).im ≠ 0`, `ev 2 = star (ev 1)`);
(iii) `1 ≤ υ` and every higher eigenvalue `ev n` ($n \ge 3$) satisfies
$\Re[\lambda_n] < \upsilon\,\Re[\lambda_1]$. -/
def IsRobustlyOscillatorySpec (ev : ℕ → ℂ) (υ : ℝ) : Prop :=
  ev 0 = 0 ∧ (∀ n, 1 ≤ n → (ev n).re < 0) ∧ (ev 1).im ≠ 0 ∧
    ev 2 = star (ev 1) ∧ 1 ≤ υ ∧ ∀ n, 3 ≤ n → (ev n).re < υ * (ev 1).re

/-- Definitional expansion of `IsRobustlyOscillatorySpec`. -/
lemma isRobustlyOscillatorySpec_def (ev : ℕ → ℂ) (υ : ℝ) :
    IsRobustlyOscillatorySpec ev υ = (ev 0 = 0 ∧ (∀ n, 1 ≤ n → (ev n).re < 0) ∧
      (ev 1).im ≠ 0 ∧ ev 2 = star (ev 1) ∧ 1 ≤ υ ∧ ∀ n, 3 ≤ n → (ev n).re < υ * (ev 1).re) := by
  rfl

/-- Characterization of `IsRobustlyOscillatorySpec`. -/
@[simp, grind =] lemma isRobustlyOscillatorySpec_iff (ev : ℕ → ℂ) (υ : ℝ) :
    IsRobustlyOscillatorySpec ev υ ↔ ev 0 = 0 ∧ (∀ n, 1 ≤ n → (ev n).re < 0) ∧
      (ev 1).im ≠ 0 ∧ ev 2 = star (ev 1) ∧ 1 ≤ υ ∧ ∀ n, 3 ≤ n → (ev n).re < υ * (ev 1).re := by
  rfl

/-- Under `IsRobustlyOscillatorySpec ev υ`, every higher eigenvalue ($n \ge 3$) has strictly more
negative real part than `ev 1`. -/
theorem IsRobustlyOscillatorySpec.re_lt_re_one {ev : ℕ → ℂ} {υ : ℝ}
    (h : IsRobustlyOscillatorySpec ev υ) {n : ℕ} (hn : 3 ≤ n) : (ev n).re < (ev 1).re := by
  rw [isRobustlyOscillatorySpec_iff] at h
  have h1re : (ev 1).re < 0 := h.2.1 1 le_rfl
  have hυ : 1 ≤ υ := h.2.2.2.2.1
  have hmul : υ * (ev 1).re ≤ (ev 1).re := by nlinarith
  exact (h.2.2.2.2.2 n hn).trans_le hmul

/-- Concrete parabolic oscillator spectrum witness ($\lambda_0 = 0$,
$\lambda_{2m-1} = \mu m^2 + i \omega m$, $\lambda_{2m} = \mu m^2 - i \omega m$ for $\mu < 0$ and
$\omega \ne 0$) satisfying `IsRobustlyOscillatorySpec` with gap factor $\upsilon = 3$. -/
theorem isRobustlyOscillatorySpec_parabolic_witness {μ freq : ℝ} (hμ : μ < 0) (hfreq : freq ≠ 0) :
    let ev : ℕ → ℂ := fun n ↦
      if n = 0 then 0
      else
        let m : ℕ := (n + 1) / 2
        if n % 2 = 1 then ((μ * (m : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((freq * (m : ℝ) : ℝ) : ℂ)
        else ((μ * (m : ℝ) ^ 2 : ℝ) : ℂ) - Complex.I * ((freq * (m : ℝ) : ℝ) : ℂ)
    IsRobustlyOscillatorySpec ev 3 := by
  intro ev
  rw [isRobustlyOscillatorySpec_iff]
  refine ⟨by simp [ev], fun n hn ↦ ?_, ?_, ?_, by norm_num, fun n hn ↦ ?_⟩
  · have hne0 : n ≠ 0 := by omega
    have hm_pos : 1 ≤ (n + 1) / 2 := by omega
    have hm_real : (1 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hm_pos
    have hsq_pos : (0 : ℝ) < (((n + 1) / 2 : ℕ) : ℝ) ^ 2 := by positivity
    by_cases hmod : n % 2 = 1 <;>
      simp only [ev, hne0, hmod, ↓reduceIte, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul,
        sub_zero, add_zero] <;>
      nlinarith
  · simpa [ev] using hfreq
  · apply Complex.ext <;> simp [ev]
  · have hne0 : n ≠ 0 := by omega
    have hm_ge2 : 2 ≤ (n + 1) / 2 := by omega
    have hm_real : (2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hm_ge2
    have hsq_ge4 : (4 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hev1 : (ev 1).re = μ := by simp [ev]
    rw [hev1]
    by_cases hmod : n % 2 = 1 <;>
      simp only [ev, hne0, hmod, ↓reduceIte, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul,
        sub_zero, add_zero] <;>
      nlinarith

/-- Sharpness counterexample for the source gap assumption $0 < \upsilon$: whenever
$0 < \upsilon < 1$, there exists an eigenvalue sequence satisfying the negative-real-part,
conjugate-pair, and $\Re[\lambda_n] < \upsilon\,\Re[\lambda_1]$ ($n \ge 3$) conditions for which
every higher eigenvalue ($n \ge 3$) has strictly less negative real part than $\lambda_1$. -/
theorem not_more_negative_real_part_of_upsilon_lt_one {υ : ℝ} (h0 : 0 < υ) (h1 : υ < 1) :
    ∃ ev : ℕ → ℂ, ev 0 = 0 ∧ (∀ n, 1 ≤ n → (ev n).re < 0) ∧ (ev 1).im ≠ 0 ∧
      ev 2 = star (ev 1) ∧ (∀ n, 3 ≤ n → (ev n).re < υ * (ev 1).re) ∧
      ∀ n, 3 ≤ n → ¬ (ev n).re < (ev 1).re := by
  let ev : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0 | 1 => ⟨-2, 10⟩ | 2 => ⟨-2, -10⟩ | k + 3 => ⟨-(1 + υ), (k : ℝ)⟩
  refine ⟨ev, rfl, ?_, by norm_num [ev], by apply Complex.ext <;> norm_num [ev], ?_, ?_⟩
  · intro n hn; rcases n with _ | _ | _ | k
    · exact absurd hn (by decide)
    · norm_num [ev]
    · norm_num [ev]
    · simp only [ev]; linarith
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [ev]; linarith
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [ev]; linarith

/-- Single mode term $e^{\lambda (t - s)} P(y) Q(x)$ in the spectral eigenfunction expansion of
the transition density $\rho(y, t \mid x, s)$. -/
noncomputable def spectralModeTerm {n : ℕ} (lam : ℂ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℂ :=
  Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * P y * Q x

/-- Function-level definitional equation for `spectralModeTerm`. -/
lemma spectralModeTerm_def {n : ℕ} (lam : ℂ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    spectralModeTerm lam P Q = fun (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
        Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * P y * Q x := by rfl

/-- Pointwise evaluation of `spectralModeTerm`. -/
@[simp, grind =] lemma spectralModeTerm_apply {n : ℕ} (lam : ℂ)
    (P Q : EuclideanSpace ℝ (Fin n) → ℂ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    spectralModeTerm lam P Q y t x s =
      Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * P y * Q x := by rfl

/-- Forward time-derivative PDE identity for a spectral mode term: when $(\lambda, P)$ is a
forward eigenpair on an open set $\Omega$ containing $y$, $t \mapsto e^{\lambda(t-s)} P(y) Q(x)$
has derivative $\mathcal{L}_y [z \mapsto e^{\lambda(t-s)} P(z) Q(x)]$ at $t$. -/
theorem hasDerivAt_spectralModeTerm_t {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ g z i j) Ω)
    {lam : ℂ} {P Q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hP : IsForwardEigenpair f g Ω lam P) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ spectralModeTerm lam P Q y t' x s)
      (forwardOpC f g (fun z ↦ spectralModeTerm lam P Q z t x s) y) t := by
  rw [isForwardEigenpair_iff] at hP
  have hof : HasDerivAt (fun t' : ℝ ↦ (t' : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun t' : ℝ ↦ lam * ((t' : ℂ) - (s : ℂ))) lam t := by
    simpa using (hof.sub_const (s : ℂ)).const_mul lam
  have hmode : HasDerivAt (fun t' : ℝ ↦ spectralModeTerm lam P Q y t' x s)
      (Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * lam * P y * Q x) t := by
    simpa [spectralModeTerm_apply, mul_assoc] using (hlin.cexp.mul_const (P y)).mul_const (Q x)
  have hsm : (fun z ↦ spectralModeTerm lam P Q z t x s) =
      (Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * Q x) • P := by
    ext z; simp [spectralModeTerm_apply]; ring
  have hop : forwardOpC f g (fun z ↦ spectralModeTerm lam P Q z t x s) y =
      Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * lam * P y * Q x := by
    rw [hsm, forwardOpC_smul _ (hf.contDiffAt (hΩ.mem_nhds hy))
      (fun i j ↦ (hg i j).contDiffAt (hΩ.mem_nhds hy)) (hP.1.contDiffAt (hΩ.mem_nhds hy)),
      hP.2.2 y hy]
    ring
  rwa [hop]

/-- Backward time-derivative PDE identity for a spectral mode term: when $(\lambda, Q)$ is a
backward eigenpair on an open set $\Omega$ containing $x$, $s \mapsto e^{\lambda(t-s)} P(y) Q(x)$
has derivative $-\mathcal{L}^\dagger_x [z \mapsto e^{\lambda(t-s)} P(y) Q(z)]$ at $s$. -/
theorem hasDerivAt_spectralModeTerm_s {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {lam : ℂ} {P Q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hQ : IsBackwardEigenpair f g Ω lam Q) (y : EuclideanSpace ℝ (Fin n))
    (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ spectralModeTerm lam P Q y t x s')
      (-backwardOpC f g (fun z ↦ spectralModeTerm lam P Q y t z s) x) s := by
  rw [isBackwardEigenpair_iff] at hQ
  have hof : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  have hlin : HasDerivAt (fun s' : ℝ ↦ lam * ((t : ℂ) - (s' : ℂ))) (-lam) s := by
    simpa using (hof.const_sub (t : ℂ)).const_mul lam
  have hmode : HasDerivAt (fun s' : ℝ ↦ spectralModeTerm lam P Q y t x s')
      (-(Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * lam * P y * Q x)) s :=
    ((hlin.cexp.mul_const (P y)).mul_const (Q x)).congr_deriv (by ring)
  have hsm : (fun z ↦ spectralModeTerm lam P Q y t z s) =
      (Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * P y) • Q := by
    ext z; simp [spectralModeTerm_apply]
  have hop : -backwardOpC f g (fun z ↦ spectralModeTerm lam P Q y t z s) x =
      -(Complex.exp (lam * ((t : ℂ) - (s : ℂ))) * lam * P y * Q x) := by
    rw [hsm, backwardOpC_smul f g _ (hQ.1.contDiffAt (hΩ.mem_nhds hx)), hQ.2.2 x hx]; ring
  rwa [hop]

private lemma forwardOpC_finset_sum {n m : ℕ} {ι : Type*} (S : Finset ι)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ι → EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hu : ∀ k ∈ S, ContDiffAt ℝ 2 (u k) x) :
    forwardOpC f g (fun y ↦ ∑ k ∈ S, u k y) x = ∑ k ∈ S, forwardOpC f g (u k) x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hua : ContDiffAt ℝ 2 (u a) x := hu a (Finset.mem_insert_self a S)
    have huS : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ S, u k y) x :=
      ContDiffAt.sum fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
    rw [show (fun y ↦ ∑ k ∈ insert a S, u k y) = u a + fun y ↦ ∑ k ∈ S, u k y by
        ext y; exact Finset.sum_insert ha,
      forwardOpC_add hf hg hua huS, Finset.sum_insert ha,
      ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)]

private lemma backwardOpC_finset_sum {n m : ℕ} {ι : Type*} (S : Finset ι)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {u : ι → EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k ∈ S, ContDiffAt ℝ 2 (u k) x) :
    backwardOpC f g (fun y ↦ ∑ k ∈ S, u k y) x = ∑ k ∈ S, backwardOpC f g (u k) x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hua : ContDiffAt ℝ 2 (u a) x := hu a (Finset.mem_insert_self a S)
    have huS : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ S, u k y) x :=
      ContDiffAt.sum fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
    rw [show (fun y ↦ ∑ k ∈ insert a S, u k y) = u a + fun y ↦ ∑ k ∈ S, u k y by
        ext y; exact Finset.sum_insert ha,
      backwardOpC_add f g hua huS, Finset.sum_insert ha,
      ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)]

/-- Forward Fokker–Planck PDE identity for a truncated spectral transition expansion
$P_0(y) + \sum_{k \in S} e^{\lambda_k (t - s)} P_k(y) Q_k(x)$. -/
theorem hasDerivAt_finiteSpectralExpansion_t {n m : ℕ} {ι : Type*} (S : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ g z i j) Ω)
    {P₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hP₀_c2 : ContDiffOn ℝ 2 P₀ Ω)
    (hP₀_op : ∀ y ∈ Ω, forwardOp f g P₀ y = 0)
    (lam : ι → ℂ) (P Q : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hP : ∀ k ∈ S, IsForwardEigenpair f g Ω (lam k) (P k))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt
      (fun t' : ℝ ↦ (P₀ y : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t' x s)
      (forwardOpC f g (fun z ↦ (P₀ z : ℂ) +
        ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) z t x s) y) t := by
  have hsum_deriv : HasDerivAt
      (fun t' : ℝ ↦ (P₀ y : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t' x s)
      (∑ k ∈ S, forwardOpC f g (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) z t x s) y) t := by
    simpa only [zero_add] using (hasDerivAt_const t (P₀ y : ℂ)).fun_add
      (HasDerivAt.fun_sum fun k hk ↦
        hasDerivAt_spectralModeTerm_t hΩ hf hg (hP k hk) hy t x s (Q := Q k))
  have hfx := hf.contDiffAt (hΩ.mem_nhds hy)
  have hgx := fun i j ↦ (hg i j).contDiffAt (hΩ.mem_nhds hy)
  have hP₀_c : ContDiffAt ℝ 2 (fun z ↦ (P₀ z : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (hP₀_c2.contDiffAt (hΩ.mem_nhds hy))
  have hmode_c2 : ∀ k ∈ S,
      ContDiffAt ℝ 2 (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) z t x s) y := fun k hk ↦ by
    have hk_eig := (isForwardEigenpair_iff f g Ω (lam k) (P k)).mp (hP k hk)
    have hsm : (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) z t x s) =
        fun z ↦ (Complex.exp (lam k * ((t : ℂ) - (s : ℂ))) * Q k x) • P k z := by
      ext z; simp [spectralModeTerm_apply]; ring
    rw [hsm]
    exact (hk_eig.1.contDiffAt (hΩ.mem_nhds hy)).const_smul
      (Complex.exp (lam k * ((t : ℂ) - (s : ℂ))) * Q k x)
  have hop_eq : forwardOpC f g (fun z ↦ (P₀ z : ℂ) +
      ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) z t x s) y =
      ∑ k ∈ S, forwardOpC f g (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) z t x s) y := by
    rw [show (fun z ↦ (P₀ z : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) z t x s) =
        (fun z ↦ (P₀ z : ℂ)) + fun z ↦ ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) z t x s by
        rfl,
      forwardOpC_add hfx hgx hP₀_c (ContDiffAt.sum hmode_c2), forwardOpC_ofReal, hP₀_op y hy,
      Complex.ofReal_zero, zero_add, forwardOpC_finset_sum S hfx hgx hmode_c2]
  rwa [hop_eq]

/-- Backward Kolmogorov / SKO PDE identity for a truncated spectral transition expansion
$P_0(y) + \sum_{k \in S} e^{\lambda_k (t - s)} P_k(y) Q_k(x)$. -/
theorem hasDerivAt_finiteSpectralExpansion_s {n m : ℕ} {ι : Type*} (S : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (P₀ : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ι → ℂ)
    (P Q : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hQ : ∀ k ∈ S, IsBackwardEigenpair f g Ω (lam k) (Q k))
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (s : ℝ) :
    HasDerivAt
      (fun s' : ℝ ↦ (P₀ y : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t x s')
      (-backwardOpC f g (fun z ↦ (P₀ y : ℂ) +
        ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t z s) x) s := by
  have hsum_deriv : HasDerivAt
      (fun s' : ℝ ↦ (P₀ y : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t x s')
      (∑ k ∈ S, -backwardOpC f g (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) y t z s) x) s := by
    simpa only [zero_add] using (hasDerivAt_const s (P₀ y : ℂ)).fun_add
      (HasDerivAt.fun_sum fun k hk ↦
        hasDerivAt_spectralModeTerm_s hΩ f g (hQ k hk) y t hx s (P := P k))
  have hmode_c2 : ∀ k ∈ S,
      ContDiffAt ℝ 2 (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) y t z s) x := fun k hk ↦ by
    have hk_eig := (isBackwardEigenpair_iff f g Ω (lam k) (Q k)).mp (hQ k hk)
    have hsm : (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) y t z s) =
        fun z ↦ (Complex.exp (lam k * ((t : ℂ) - (s : ℂ))) * P k y) • Q k z := by
      ext z; simp [spectralModeTerm_apply]
    rw [hsm]
    exact (hk_eig.1.contDiffAt (hΩ.mem_nhds hx)).const_smul
      (Complex.exp (lam k * ((t : ℂ) - (s : ℂ))) * P k y)
  have hop_eq : -backwardOpC f g (fun z ↦ (P₀ y : ℂ) +
      ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t z s) x =
      ∑ k ∈ S, -backwardOpC f g (fun z ↦ spectralModeTerm (lam k) (P k) (Q k) y t z s) x := by
    rw [show (fun z ↦ (P₀ y : ℂ) + ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t z s) =
        (fun _ ↦ (P₀ y : ℂ)) + fun z ↦ ∑ k ∈ S, spectralModeTerm (lam k) (P k) (Q k) y t z s by
        rfl,
      backwardOpC_add f g contDiffAt_const (ContDiffAt.sum hmode_c2), backwardOpC_const, zero_add,
      backwardOpC_finset_sum S f g hmode_c2, Finset.sum_neg_distrib]
  rwa [hop_eq]

/-- Realification identity for a complex-conjugate exponential mode pair:
$e^{\lambda \tau} p q + e^{\overline{\lambda} \tau} \overline{p}\,\overline{q} =
2 \Re\!\left(e^{\lambda \tau} p q\right)$ for $\tau \in \mathbb{R}$. -/
theorem exp_mul_add_conj_eq_two_re (lam p q : ℂ) (τ : ℝ) :
    Complex.exp (lam * (τ : ℂ)) * p * q +
        Complex.exp (star lam * (τ : ℂ)) * star p * star q =
      ((2 * (Complex.exp (lam * (τ : ℂ)) * p * q).re : ℝ) : ℂ) := by
  have hconj : Complex.exp (star lam * (τ : ℂ)) * star p * star q =
      star (Complex.exp (lam * (τ : ℂ)) * p * q) := by
    have harg : star lam * (τ : ℂ) = starRingEnd ℂ (lam * (τ : ℂ)) := by simp [Complex.conj_ofReal]
    have hexp : Complex.exp (star lam * (τ : ℂ)) = star (Complex.exp (lam * (τ : ℂ))) := by
      rw [harg, Complex.star_def]; exact Complex.exp_conj (lam * (τ : ℂ))
    rw [hexp]; simp [mul_comm, mul_left_comm]
  rw [hconj]
  simpa using Complex.add_conj (Complex.exp (lam * (τ : ℂ)) * p * q)

/-- Mode-level realification of a conjugate pair of `spectralModeTerm`s. -/
theorem spectralModeTerm_add_conj {n : ℕ} (lam : ℂ) (P Q : EuclideanSpace ℝ (Fin n) → ℂ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    spectralModeTerm lam P Q y t x s +
        spectralModeTerm (star lam) (star ∘ P) (star ∘ Q) y t x s =
      ((2 * (spectralModeTerm lam P Q y t x s).re : ℝ) : ℂ) := by
  simpa [spectralModeTerm_apply, Complex.ofReal_sub] using
    exp_mul_add_conj_eq_two_re lam (P y) (Q x) (t - s)

end RobustlyOscillatoryAndModes

end Papers.arxiv_2508_20339

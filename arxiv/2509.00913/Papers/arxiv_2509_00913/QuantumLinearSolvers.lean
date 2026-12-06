module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2509_00913.ConditionAndSparsity

/-!
# Quantum Linear Solver Complexities, Growth Classes, and Runtime Ratios

This module formalizes Section II, Section III.C (Definitions III.4–III.5), and Supplemental
Material Section S.4 classical solver comparisons (KMP and planar Laplacian solvers) from Shetty et
al., *"Do quantum linear solvers offer advantage for networks-based system of linear equations?"*
(`arXiv:2509.00913v1`).

## Main declarations

- `Papers.arxiv_2509_00913.IsConstantGrowth`,
  `Papers.arxiv_2509_00913.IsPolylogGrowth`,
  `Papers.arxiv_2509_00913.IsPolynomialGrowth`,
  `Papers.arxiv_2509_00913.IsExponentialGrowth`:
  asymptotic parameter growth classes (Section II.A).
- `Papers.arxiv_2509_00913.clsRuntime`, `Papers.arxiv_2509_00913.hhlRuntime`,
  `Papers.arxiv_2509_00913.hhlAaRuntime`, `Papers.arxiv_2509_00913.hhlVtaaRuntime`,
  `Papers.arxiv_2509_00913.psiHhlRuntime`,
  `Papers.arxiv_2509_00913.phaseRandomisationRuntime`,
  `Papers.arxiv_2509_00913.cksRuntime`, `Papers.arxiv_2509_00913.aqcExpRuntime`,
  `Papers.arxiv_2509_00913.dreamQlsRuntime`:
  Table I solver runtime expressions (Table I).
- `Papers.arxiv_2509_00913.runtimeRatio`, `Papers.arxiv_2509_00913.hhlRuntimeRatio`,
  `Papers.arxiv_2509_00913.hhlAaRuntimeRatio`,
  `Papers.arxiv_2509_00913.psiHhlRuntimeRatio`,
  `Papers.arxiv_2509_00913.phaseRandomisationRuntimeRatio`,
  `Papers.arxiv_2509_00913.cksOneRuntimeRatio`,
  `Papers.arxiv_2509_00913.dreamQlsRuntimeRatio`:
  runtime complexity ratios $R(\mathcal{N})$ (Definition II.4, Eqs. (1)–(3)), quotient
  identities against CLS, crossover criteria ($R > 1$), and solver comparison hierarchy.
- `Papers.arxiv_2509_00913.kmpRuntime`, `Papers.arxiv_2509_00913.kmpHhlRatio`,
  `Papers.arxiv_2509_00913.planarRuntime`, `Papers.arxiv_2509_00913.planarHhlRatio`:
  Koutis–Miller–Peng and planar-graph Laplacian classical solver benchmarks from Section S.4.
- `Papers.arxiv_2509_00913.HasHhlAdvantage`, `Papers.arxiv_2509_00913.HasNoHhlAdvantage`:
  asymptotic HHL advantage / non-advantage classification predicates (Definitions III.4–III.5).

## Source correspondence

- Section II.A (growth classes): `IsConstantGrowth`, `IsPolylogGrowth`,
  `IsPolynomialGrowth`, `IsExponentialGrowth`.
- Table I (runtime complexities): `clsRuntime`, `hhlRuntime`,
  `hhlAaRuntime`, `hhlVtaaRuntime`, `psiHhlRuntime`, `phaseRandomisationRuntime`, `cksRuntime`,
  `aqcExpRuntime`, `aqcExpRuntime_eq_cksRuntime`, `dreamQlsRuntime`.
- Definition II.4 and Eqs. (1)–(3): `runtimeRatio`, `hhlRuntimeRatio`, `hhlAaRuntimeRatio`,
  `psiHhlRuntimeRatio`, `phaseRandomisationRuntimeRatio`, `cksOneRuntimeRatio`,
  `dreamQlsRuntimeRatio`, `one_lt_runtimeRatio_iff`, `hhlRuntimeRatio_le_hhlAaRuntimeRatio`,
  `hhlAaRuntimeRatio_le_psiHhlRuntimeRatio`, `psiHhlRuntimeRatio_le_dreamQlsRuntimeRatio`.
- Section S.4 (KMP and planar solvers): `kmpRuntime`, `kmpHhlRatio`,
  `kmpRuntime_div_hhlRuntime_log_eq`, `planarRuntime`, `planarHhlRatio`,
  `planarRuntime_div_hhlRuntime_log_eq`, `clsRuntime_div_hhlRuntime_log_eq`.
- Section III.C (Definitions III.4–III.5): `HasHhlAdvantage`, `HasNoHhlAdvantage`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_00913

/-! ### 1. Growth Classes -/

section GrowthClasses

/-- A real function `f : ℝ → ℝ` has constant growth if `f N = c` for some real constant `c`. -/
@[expose, nolint defsWithUnderscore] def IsConstantGrowth (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ N : ℝ, f N = c

theorem isConstantGrowth_iff (f : ℝ → ℝ) :
    IsConstantGrowth f ↔ ∃ c : ℝ, ∀ N : ℝ, f N = c :=
  Iff.rfl

/-- A real function `f : ℝ → ℝ` has polylogarithmic growth if `f N = p(\mathrm{log}(N))` for some
real polynomial `p : Polynomial ℝ`. -/
@[expose, nolint defsWithUnderscore] def IsPolylogGrowth (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ N : ℝ, f N = p.eval (Real.log N)

theorem isPolylogGrowth_iff (f : ℝ → ℝ) :
    IsPolylogGrowth f ↔ ∃ p : Polynomial ℝ, ∀ N : ℝ, f N = p.eval (Real.log N) :=
  Iff.rfl

/-- A real function `f : ℝ → ℝ` has polynomial growth if `f N = p(N)` for some real polynomial
`p : Polynomial ℝ`. -/
@[expose, nolint defsWithUnderscore] def IsPolynomialGrowth (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ N : ℝ, f N = p.eval N

theorem isPolynomialGrowth_iff (f : ℝ → ℝ) :
    IsPolynomialGrowth f ↔ ∃ p : Polynomial ℝ, ∀ N : ℝ, f N = p.eval N :=
  Iff.rfl

/-- A real function `f : ℝ → ℝ` has exponential growth if
`f N = a₂ * \mathrm{exp}(a₁ * N) + a₀` for some real coefficients `a₂, a₁, a₀`. -/
@[expose, nolint defsWithUnderscore] def IsExponentialGrowth (f : ℝ → ℝ) : Prop :=
  ∃ a₂ a₁ a₀ : ℝ, ∀ N : ℝ, f N = a₂ * Real.exp (a₁ * N) + a₀

theorem isExponentialGrowth_iff (f : ℝ → ℝ) :
    IsExponentialGrowth f ↔ ∃ a₂ a₁ a₀ : ℝ, ∀ N : ℝ, f N = a₂ * Real.exp (a₁ * N) + a₀ :=
  Iff.rfl

/-- Every constant function `fun _ ↦ c` has constant growth. -/
theorem isConstantGrowth_const (c : ℝ) : IsConstantGrowth (fun _ : ℝ ↦ c) :=
  ⟨c, fun _ ↦ rfl⟩

/-- Any constant-growth function is a degree-zero instance of polylogarithmic growth. -/
theorem IsConstantGrowth.isPolylogGrowth {f : ℝ → ℝ} (h : IsConstantGrowth f) :
    IsPolylogGrowth f := by
  rcases h with ⟨c, hc⟩
  refine ⟨Polynomial.C c, fun N ↦ ?_⟩
  rw [hc N, Polynomial.eval_C]

/-- Any constant-growth function is a degree-zero instance of polynomial growth. -/
theorem IsConstantGrowth.isPolynomialGrowth {f : ℝ → ℝ} (h : IsConstantGrowth f) :
    IsPolynomialGrowth f := by
  rcases h with ⟨c, hc⟩
  refine ⟨Polynomial.C c, fun N ↦ ?_⟩
  rw [hc N, Polynomial.eval_C]

/-- Any constant-growth function is a degenerate (`a₂ = 0`) instance of the exponential growth
family. -/
theorem IsConstantGrowth.isExponentialGrowth {f : ℝ → ℝ} (h : IsConstantGrowth f) :
    IsExponentialGrowth f := by
  rcases h with ⟨c, hc⟩
  refine ⟨0, 0, c, fun N ↦ ?_⟩
  rw [hc N, zero_mul, zero_add]

/-- The natural logarithm `Real.log` has polylogarithmic growth (realized by `Polynomial.X`). -/
theorem isPolylogGrowth_log : IsPolylogGrowth Real.log :=
  ⟨Polynomial.X, fun _ ↦ Polynomial.eval_X.symm⟩

/-- The identity function `id : ℝ → ℝ` has polynomial growth (realized by `Polynomial.X`). -/
theorem isPolynomialGrowth_id : IsPolynomialGrowth id :=
  ⟨Polynomial.X, fun _ ↦ Polynomial.eval_X.symm⟩

/-- Polylogarithmic growth is closed under pointwise addition. -/
theorem IsPolylogGrowth.add {f g : ℝ → ℝ} (hf : IsPolylogGrowth f) (hg : IsPolylogGrowth g) :
    IsPolylogGrowth (fun N ↦ f N + g N) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p + q, fun N ↦ ?_⟩
  simp only [hp N, hq N, Polynomial.eval_add]

/-- Polylogarithmic growth is closed under pointwise multiplication. -/
theorem IsPolylogGrowth.mul {f g : ℝ → ℝ} (hf : IsPolylogGrowth f) (hg : IsPolylogGrowth g) :
    IsPolylogGrowth (fun N ↦ f N * g N) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p * q, fun N ↦ ?_⟩
  simp only [hp N, hq N, Polynomial.eval_mul]

/-- Polynomial growth is closed under pointwise addition. -/
theorem IsPolynomialGrowth.add {f g : ℝ → ℝ} (hf : IsPolynomialGrowth f)
    (hg : IsPolynomialGrowth g) : IsPolynomialGrowth (fun N ↦ f N + g N) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p + q, fun N ↦ ?_⟩
  simp only [hp N, hq N, Polynomial.eval_add]

/-- Polynomial growth is closed under pointwise multiplication. -/
theorem IsPolynomialGrowth.mul {f g : ℝ → ℝ} (hf : IsPolynomialGrowth f)
    (hg : IsPolynomialGrowth g) : IsPolynomialGrowth (fun N ↦ f N * g N) := by
  rcases hf with ⟨p, hp⟩
  rcases hg with ⟨q, hq⟩
  refine ⟨p * q, fun N ↦ ?_⟩
  simp only [hp N, hq N, Polynomial.eval_mul]

end GrowthClasses

/-! ### 2. Runtime Complexities and Runtime Complexity Ratios $R(\mathcal{N})$ -/

section RuntimesAndRatios

/-- Classical linear solver (CLS, conjugate-gradient benchmark) runtime expression
$\mathcal{N} s \sqrt{\kappa} \mathrm{log}(1/\epsilon)$, parameterized by `invEps = 1 / \epsilon`. -/
@[expose, nolint defsWithUnderscore] noncomputable def clsRuntime (N s κ invEps : ℝ) : ℝ :=
  N * s * Real.sqrt κ * Real.log invEps

/-- Definitional expansion of `clsRuntime`. -/
theorem clsRuntime_def (N s κ invEps : ℝ) :
    clsRuntime N s κ invEps = N * s * Real.sqrt κ * Real.log invEps :=
  rfl

/-- HHL algorithm runtime expression $\mathrm{log}(\mathcal{N}) s^2 \kappa^3 (1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def hhlRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s ^ 2 * κ ^ 3 * invEps

/-- Definitional expansion of `hhlRuntime`. -/
theorem hhlRuntime_def (N s κ invEps : ℝ) :
    hhlRuntime N s κ invEps = Real.log N * s ^ 2 * κ ^ 3 * invEps :=
  rfl

/-- HHL with Amplitude Amplification (HHL-AA) runtime expression
$\mathrm{log}(\mathcal{N}) s^2 \kappa^2 (1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def hhlAaRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s ^ 2 * κ ^ 2 * invEps

/-- Definitional expansion of `hhlAaRuntime`. -/
theorem hhlAaRuntime_def (N s κ invEps : ℝ) :
    hhlAaRuntime N s κ invEps = Real.log N * s ^ 2 * κ ^ 2 * invEps :=
  rfl

/-- HHL with Variable Time Amplitude Amplification (HHL-VTAA) runtime expression
$\mathrm{log}(\mathcal{N}) s^2 \kappa \mathrm{log}^3(\kappa / \epsilon) (1/\epsilon)^3
\mathrm{log}^2(1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def hhlVtaaRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s ^ 2 * κ * (Real.log (κ * invEps)) ^ 3 * invEps ^ 3 * (Real.log invEps) ^ 2

/-- Definitional expansion of `hhlVtaaRuntime`. -/
theorem hhlVtaaRuntime_def (N s κ invEps : ℝ) :
    hhlVtaaRuntime N s κ invEps =
      Real.log N * s ^ 2 * κ * (Real.log (κ * invEps)) ^ 3 * invEps ^ 3 *
        (Real.log invEps) ^ 2 :=
  rfl

/-- Psi-HHL runtime expression $\mathrm{log}(\mathcal{N}) s^2 \kappa (1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def psiHhlRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s ^ 2 * κ * invEps

/-- Definitional expansion of `psiHhlRuntime`. -/
theorem psiHhlRuntime_def (N s κ invEps : ℝ) :
    psiHhlRuntime N s κ invEps = Real.log N * s ^ 2 * κ * invEps :=
  rfl

/-- Phase randomisation method runtime expression
$\mathrm{log}(\mathcal{N}) s \kappa \mathrm{log}(\kappa) (1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def phaseRandomisationRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s * κ * Real.log κ * invEps

/-- Definitional expansion of `phaseRandomisationRuntime`. -/
theorem phaseRandomisationRuntime_def (N s κ invEps : ℝ) :
    phaseRandomisationRuntime N s κ invEps = Real.log N * s * κ * Real.log κ * invEps :=
  rfl

/-- CKS($p$) algorithm runtime expression
$\mathrm{log}(\mathcal{N}) s \kappa \mathrm{log}^p(s \kappa / \epsilon)$ with polylogarithmic
exponent `p : ℕ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def cksRuntime (p : ℕ) (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s * κ * (Real.log (s * κ * invEps)) ^ p

/-- Definitional expansion of `cksRuntime`. -/
theorem cksRuntime_def (p : ℕ) (N s κ invEps : ℝ) :
    cksRuntime p N s κ invEps = Real.log N * s * κ * (Real.log (s * κ * invEps)) ^ p :=
  rfl

/-- AQC(exp)($p$) algorithm runtime expression
$\mathrm{log}(\mathcal{N}) s \kappa \mathrm{log}^p(s \kappa / \epsilon)$ with polylogarithmic
exponent `p : ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aqcExpRuntime (p : ℕ) (N s κ invEps : ℝ) : ℝ :=
  Real.log N * s * κ * (Real.log (s * κ * invEps)) ^ p

/-- Definitional expansion of `aqcExpRuntime`. -/
theorem aqcExpRuntime_def (p : ℕ) (N s κ invEps : ℝ) :
    aqcExpRuntime p N s κ invEps = Real.log N * s * κ * (Real.log (s * κ * invEps)) ^ p :=
  rfl

/-- AQC(exp)($p$) and CKS($p$) share the same asymptotic runtime expression. -/
theorem aqcExpRuntime_eq_cksRuntime (p : ℕ) (N s κ invEps : ℝ) :
    aqcExpRuntime p N s κ invEps = cksRuntime p N s κ invEps :=
  rfl

/-- Dream QLS benchmark runtime expression
$\mathrm{log}(\mathcal{N}) \sqrt{s} \kappa \mathrm{log}(1/\epsilon)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def dreamQlsRuntime (N s κ invEps : ℝ) : ℝ :=
  Real.log N * Real.sqrt s * κ * Real.log invEps

/-- Definitional expansion of `dreamQlsRuntime`. -/
theorem dreamQlsRuntime_def (N s κ invEps : ℝ) :
    dreamQlsRuntime N s κ invEps = Real.log N * Real.sqrt s * κ * Real.log invEps :=
  rfl

/-- General runtime complexity ratio
$$R(\mathcal{N}) =
\frac{\mathcal{N} \mathrm{log}(\mathrm{log}(\mathcal{N}))}{\mathrm{log}^2(\mathcal{N})}
\frac{s \sqrt{\kappa}}{f(s) g(\kappa)}$$
comparing CLS to a QLS with separable sparsity factor `f s`, condition-number factor `g κ`, and
precision scaling $1/\epsilon = \mathrm{log}(\mathcal{N})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def runtimeRatio (f g : ℝ → ℝ) (N s κ : ℝ) : ℝ :=
  (N * Real.log (Real.log N) / (Real.log N) ^ 2) * (s * Real.sqrt κ / (f s * g κ))

/-- Definitional expansion of `runtimeRatio`. -/
theorem runtimeRatio_def (f g : ℝ → ℝ) (N s κ : ℝ) :
    runtimeRatio f g N s κ =
      (N * Real.log (Real.log N) / (Real.log N) ^ 2) * (s * Real.sqrt κ / (f s * g κ)) :=
  rfl

/-- Runtime complexity ratio $R(\mathcal{N})_1$ for HHL:
$$R(\mathcal{N})_1 = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\mathrm{log}(\mathrm{log}(\mathcal{N}))}{\mathrm{log}(\mathcal{N}) \kappa^{5/2} s}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def hhlRuntimeRatio (N s κ : ℝ) : ℝ :=
  (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (5 / 2 : ℝ) * s))

/-- Definitional expansion of `hhlRuntimeRatio`. -/
theorem hhlRuntimeRatio_def (N s κ : ℝ) :
    hhlRuntimeRatio N s κ =
      (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (5 / 2 : ℝ) * s)) :=
  rfl

/-- Runtime complexity ratio for HHL with Amplitude Amplification (HHL-AA):
$$R_{\mathrm{HHL\text{-}AA}}(\mathcal{N}) = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\mathrm{log}(\mathrm{log}(\mathcal{N}))}{\mathrm{log}(\mathcal{N}) \kappa^{3/2} s}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def hhlAaRuntimeRatio (N s κ : ℝ) : ℝ :=
  (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (3 / 2 : ℝ) * s))

/-- Definitional expansion of `hhlAaRuntimeRatio`. -/
theorem hhlAaRuntimeRatio_def (N s κ : ℝ) :
    hhlAaRuntimeRatio N s κ =
      (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (3 / 2 : ℝ) * s)) :=
  rfl

/-- Runtime complexity ratio for Psi-HHL:
$$R_{\mathrm{Psi\text{-}HHL}}(\mathcal{N}) = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\mathrm{log}(\mathrm{log}(\mathcal{N}))}{\mathrm{log}(\mathcal{N}) \kappa^{1/2} s}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def psiHhlRuntimeRatio (N s κ : ℝ) : ℝ :=
  (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (1 / 2 : ℝ) * s))

/-- Definitional expansion of `psiHhlRuntimeRatio`. -/
theorem psiHhlRuntimeRatio_def (N s κ : ℝ) :
    psiHhlRuntimeRatio N s κ =
      (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (1 / 2 : ℝ) * s)) :=
  rfl

/-- Runtime complexity ratio for the phase randomisation method (independent of sparsity $s$,
which cancels against CLS):
$$R_{\mathrm{PRM}}(\mathcal{N}) = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\mathrm{log}(\mathrm{log}(\mathcal{N}))}{\mathrm{log}(\mathcal{N}) \kappa^{1/2}
\mathrm{log}(\kappa)}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def phaseRandomisationRuntimeRatio (N κ : ℝ) : ℝ :=
  (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ (1 / 2 : ℝ) * Real.log κ))

/-- Definitional expansion of `phaseRandomisationRuntimeRatio`. -/
theorem phaseRandomisationRuntimeRatio_def (N κ : ℝ) :
    phaseRandomisationRuntimeRatio N κ =
      (N / Real.log N) *
        (Real.log (Real.log N) / (Real.log N * κ ^ (1 / 2 : ℝ) * Real.log κ)) :=
  rfl

/-- Runtime complexity ratio $R(\mathcal{N})_2$ for CKS(1) and AQC(1):
$$R(\mathcal{N})_2 = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\mathrm{log}(\mathrm{log}(\mathcal{N}))}{\sqrt{\kappa}
\mathrm{log}(\mathrm{log}(\mathcal{N}) s \kappa)}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def cksOneRuntimeRatio (N s κ : ℝ) : ℝ :=
  (N / Real.log N) *
    (Real.log (Real.log N) / (Real.sqrt κ * Real.log (Real.log N * s * κ)))

/-- Definitional expansion of `cksOneRuntimeRatio`. -/
theorem cksOneRuntimeRatio_def (N s κ : ℝ) :
    cksOneRuntimeRatio N s κ =
      (N / Real.log N) *
        (Real.log (Real.log N) / (Real.sqrt κ * Real.log (Real.log N * s * κ))) :=
  rfl

/-- Runtime complexity ratio $R(\mathcal{N})_3$ for the dream QLS benchmark:
$$R(\mathcal{N})_3 = \frac{\mathcal{N}}{\mathrm{log}(\mathcal{N})}
\frac{\sqrt{s}}{\sqrt{\kappa}}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def dreamQlsRuntimeRatio (N s κ : ℝ) : ℝ :=
  (N / Real.log N) * (Real.sqrt s / Real.sqrt κ)

/-- Definitional expansion of `dreamQlsRuntimeRatio`. -/
theorem dreamQlsRuntimeRatio_def (N s κ : ℝ) :
    dreamQlsRuntimeRatio N s κ = (N / Real.log N) * (Real.sqrt s / Real.sqrt κ) :=
  rfl

private lemma rpow_half_mul_five_halves {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (1 / 2 : ℝ) * κ ^ (5 / 2 : ℝ) = κ ^ 3 := by
  rw [← Real.rpow_add hκ]
  norm_num

private lemma rpow_half_mul_three_halves {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (1 / 2 : ℝ) * κ ^ (3 / 2 : ℝ) = κ ^ 2 := by
  rw [← Real.rpow_add hκ]
  norm_num

private lemma rpow_half_mul_half {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (1 / 2 : ℝ) * κ ^ (1 / 2 : ℝ) = κ := by
  rw [← Real.rpow_add hκ]
  norm_num

/-- The explicit HHL ratio `hhlRuntimeRatio` coincides with `runtimeRatio` specialized to
$f(s) = s^2$ and $g(\kappa) = \kappa^3$. -/
theorem hhlRuntimeRatio_eq_runtimeRatio (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    hhlRuntimeRatio N s κ = runtimeRatio (fun x ↦ x ^ 2) (fun y ↦ y ^ 3) N s κ := by
  rw [hhlRuntimeRatio_def, runtimeRatio_def, Real.sqrt_eq_rpow, ← rpow_half_mul_five_halves hκ]
  have hs0 : s ≠ 0 := hs.ne'
  have hκ0 : κ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hcancel :
      s * κ ^ (1 / 2 : ℝ) / (s ^ 2 * (κ ^ (1 / 2 : ℝ) * κ ^ (5 / 2 : ℝ))) =
        1 / (κ ^ (5 / 2 : ℝ) * s) := by
    have hmul :
        s ^ 2 * (κ ^ (1 / 2 : ℝ) * κ ^ (5 / 2 : ℝ)) =
          (s * κ ^ (1 / 2 : ℝ)) * (κ ^ (5 / 2 : ℝ) * s) := by ring
    rw [hmul, ← div_div, div_self (mul_ne_zero hs0 hκ0)]
  rw [hcancel]
  ring

/-- The explicit HHL-AA ratio `hhlAaRuntimeRatio` coincides with `runtimeRatio` specialized to
$f(s) = s^2$ and $g(\kappa) = \kappa^2$. -/
theorem hhlAaRuntimeRatio_eq_runtimeRatio (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    hhlAaRuntimeRatio N s κ = runtimeRatio (fun x ↦ x ^ 2) (fun y ↦ y ^ 2) N s κ := by
  rw [hhlAaRuntimeRatio_def, runtimeRatio_def, Real.sqrt_eq_rpow, ← rpow_half_mul_three_halves hκ]
  have hs0 : s ≠ 0 := hs.ne'
  have hκ0 : κ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hcancel :
      s * κ ^ (1 / 2 : ℝ) / (s ^ 2 * (κ ^ (1 / 2 : ℝ) * κ ^ (3 / 2 : ℝ))) =
        1 / (κ ^ (3 / 2 : ℝ) * s) := by
    have hmul :
        s ^ 2 * (κ ^ (1 / 2 : ℝ) * κ ^ (3 / 2 : ℝ)) =
          (s * κ ^ (1 / 2 : ℝ)) * (κ ^ (3 / 2 : ℝ) * s) := by ring
    rw [hmul, ← div_div, div_self (mul_ne_zero hs0 hκ0)]
  rw [hcancel]
  ring

/-- The explicit Psi-HHL ratio `psiHhlRuntimeRatio` coincides with `runtimeRatio` specialized to
$f(s) = s^2$ and $g(\kappa) = \kappa$. -/
theorem psiHhlRuntimeRatio_eq_runtimeRatio (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    psiHhlRuntimeRatio N s κ = runtimeRatio (fun x ↦ x ^ 2) (fun y ↦ y) N s κ := by
  rw [psiHhlRuntimeRatio_def, runtimeRatio_def, Real.sqrt_eq_rpow]
  have hs0 : s ≠ 0 := hs.ne'
  have hκ0 : κ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hcancel :
      s * κ ^ (1 / 2 : ℝ) / (s ^ 2 * κ) =
        1 / (κ ^ (1 / 2 : ℝ) * s) := by
    conv_lhs =>
      enter [2, 2]
      rw [← rpow_half_mul_half hκ]
    have hmul :
        s ^ 2 * (κ ^ (1 / 2 : ℝ) * κ ^ (1 / 2 : ℝ)) =
          (s * κ ^ (1 / 2 : ℝ)) * (κ ^ (1 / 2 : ℝ) * s) := by ring
    rw [hmul, ← div_div, div_self (mul_ne_zero hs0 hκ0)]
  rw [hcancel]
  ring

/-- The explicit phase-randomisation ratio `phaseRandomisationRuntimeRatio` coincides with
`runtimeRatio` specialized to $f(s) = s$ and $g(\kappa) = \kappa \mathrm{log}(\kappa)$,
demonstrating that sparsity $s$ cancels out. -/
theorem phaseRandomisationRuntimeRatio_eq_runtimeRatio (N : ℝ) {s κ : ℝ} (hs : 0 < s)
    (hκ : 0 < κ) :
    phaseRandomisationRuntimeRatio N κ =
      runtimeRatio (fun x ↦ x) (fun y ↦ y * Real.log y) N s κ := by
  rw [phaseRandomisationRuntimeRatio_def, runtimeRatio_def, Real.sqrt_eq_rpow]
  have hs0 : s ≠ 0 := hs.ne'
  have hκ0 : κ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hcancel :
      s * κ ^ (1 / 2 : ℝ) / (s * (κ * Real.log κ)) =
        1 / (κ ^ (1 / 2 : ℝ) * Real.log κ) := by
    conv_lhs =>
      enter [2, 2, 1]
      rw [← rpow_half_mul_half hκ]
    have hmul :
        s * (κ ^ (1 / 2 : ℝ) * κ ^ (1 / 2 : ℝ) * Real.log κ) =
          (s * κ ^ (1 / 2 : ℝ)) * (κ ^ (1 / 2 : ℝ) * Real.log κ) := by ring
    rw [hmul, ← div_div, div_self (mul_ne_zero hs0 hκ0)]
  rw [hcancel]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$, the quotient of CLS runtime by HHL
runtime equals `hhlRuntimeRatio N s κ`. -/
theorem hhlRuntimeRatio_eq_cls_div_hhl (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / hhlRuntime N s κ (Real.log N) = hhlRuntimeRatio N s κ := by
  rw [hhlRuntimeRatio_eq_runtimeRatio N hs hκ, runtimeRatio_def, clsRuntime_def, hhlRuntime_def]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$, the quotient of CLS runtime by HHL-AA
runtime equals `hhlAaRuntimeRatio N s κ`. -/
theorem hhlAaRuntimeRatio_eq_cls_div_hhlAa (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / hhlAaRuntime N s κ (Real.log N) =
      hhlAaRuntimeRatio N s κ := by
  rw [hhlAaRuntimeRatio_eq_runtimeRatio N hs hκ, runtimeRatio_def, clsRuntime_def,
    hhlAaRuntime_def]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$, the quotient of CLS runtime by Psi-HHL
runtime equals `psiHhlRuntimeRatio N s κ`. -/
theorem psiHhlRuntimeRatio_eq_cls_div_psiHhl (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / psiHhlRuntime N s κ (Real.log N) =
      psiHhlRuntimeRatio N s κ := by
  rw [psiHhlRuntimeRatio_eq_runtimeRatio N hs hκ, runtimeRatio_def, clsRuntime_def,
    psiHhlRuntime_def]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$, the quotient of CLS runtime by CKS(1)
runtime equals `cksOneRuntimeRatio N s κ`. -/
theorem cksOneRuntimeRatio_eq_cls_div_cks (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / cksRuntime 1 N s κ (Real.log N) =
      cksOneRuntimeRatio N s κ := by
  rw [clsRuntime_def, cksRuntime_def, cksOneRuntimeRatio_def, pow_one]
  have hs0 : s ≠ 0 := hs.ne'
  have hsqrt : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hκ_eq : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt hκ.le).symm
  have hlog : Real.log (s * κ * Real.log N) = Real.log (Real.log N * s * κ) := by ring_nf
  rw [hlog]
  conv_lhs =>
    enter [2, 1, 2]
    rw [hκ_eq]
  have hfactor :
      N * s * Real.sqrt κ * Real.log (Real.log N) /
          (Real.log N * s * (Real.sqrt κ * Real.sqrt κ) * Real.log (Real.log N * s * κ)) =
        ((s * Real.sqrt κ) * (N * Real.log (Real.log N))) /
          ((s * Real.sqrt κ) *
            (Real.log N * (Real.sqrt κ * Real.log (Real.log N * s * κ)))) := by ring
  rw [hfactor, mul_div_mul_left _ _ (mul_ne_zero hs0 hsqrt)]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$ with $\mathcal{N} > e$, the quotient of
CLS runtime by the dream QLS runtime equals `dreamQlsRuntimeRatio N s κ`. -/
theorem dreamQlsRuntimeRatio_eq_cls_div_dreamQls {N s κ : ℝ} (hN : Real.exp 1 < N)
    (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / dreamQlsRuntime N s κ (Real.log N) =
      dreamQlsRuntimeRatio N s κ := by
  rw [clsRuntime_def, dreamQlsRuntime_def, dreamQlsRuntimeRatio_def]
  have hlogN : 1 < Real.log N := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hN
  have hloglogN : Real.log (Real.log N) ≠ 0 := (Real.log_pos hlogN).ne'
  have hsqrt_s : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsqrt_k : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hs_eq : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
  have hκ_eq : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt hκ.le).symm
  conv_lhs =>
    enter [1, 1, 1, 2]
    rw [hs_eq]
  conv_lhs =>
    enter [2, 1, 2]
    rw [hκ_eq]
  have hfactor :
      N * (Real.sqrt s * Real.sqrt s) * Real.sqrt κ * Real.log (Real.log N) /
          (Real.log N * Real.sqrt s * (Real.sqrt κ * Real.sqrt κ) * Real.log (Real.log N)) =
        ((Real.sqrt s * Real.sqrt κ * Real.log (Real.log N)) * (N * Real.sqrt s)) /
          ((Real.sqrt s * Real.sqrt κ * Real.log (Real.log N)) *
            (Real.log N * Real.sqrt κ)) := by ring
  rw [hfactor,
    mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hsqrt_s hsqrt_k) hloglogN)]
  ring

/-- At precision $1/\epsilon = \mathrm{log}(\mathcal{N})$, the quotient of CLS runtime by the
phase randomisation runtime equals `phaseRandomisationRuntimeRatio N κ` (independent of $s$). -/
theorem phaseRandomisationRuntimeRatio_eq_cls_div (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    clsRuntime N s κ (Real.log N) / phaseRandomisationRuntime N s κ (Real.log N) =
      phaseRandomisationRuntimeRatio N κ := by
  rw [phaseRandomisationRuntimeRatio_eq_runtimeRatio N hs hκ, runtimeRatio_def, clsRuntime_def,
    phaseRandomisationRuntime_def]
  ring

/-- General quantum advantage crossover criterion ($R(\mathcal{N}) > 1$). -/
theorem one_lt_runtimeRatio_iff (N : ℝ) {s κ : ℝ} {f g : ℝ → ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hfs : 0 < f s) (hgk : 0 < g κ) :
    1 < runtimeRatio f g N s κ ↔
      f s * g κ / (s * Real.sqrt κ) < N * Real.log (Real.log N) / (Real.log N) ^ 2 := by
  rw [runtimeRatio_def]
  have hnum : 0 < s * Real.sqrt κ := mul_pos hs (Real.sqrt_pos.mpr hκ)
  have hden : 0 < f s * g κ := mul_pos hfs hgk
  rw [mul_div_assoc', lt_div_iff₀ hden, div_lt_iff₀ hnum, one_mul, mul_comm]

/-- HHL quantum advantage crossover criterion ($R(\mathcal{N})_1 > 1$). -/
theorem one_lt_hhlRuntimeRatio_iff (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    1 < hhlRuntimeRatio N s κ ↔
      κ ^ (5 / 2 : ℝ) * s < N * Real.log (Real.log N) / (Real.log N) ^ 2 := by
  have hrew :
      hhlRuntimeRatio N s κ =
        (N * Real.log (Real.log N) / (Real.log N) ^ 2) / (κ ^ (5 / 2 : ℝ) * s) := by
    rw [hhlRuntimeRatio_def]
    ring
  rw [hrew, one_lt_div (mul_pos (Real.rpow_pos_of_pos hκ _) hs)]

/-- HHL-AA quantum advantage crossover criterion. -/
theorem one_lt_hhlAaRuntimeRatio_iff (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    1 < hhlAaRuntimeRatio N s κ ↔
      κ ^ (3 / 2 : ℝ) * s < N * Real.log (Real.log N) / (Real.log N) ^ 2 := by
  have hrew :
      hhlAaRuntimeRatio N s κ =
        (N * Real.log (Real.log N) / (Real.log N) ^ 2) / (κ ^ (3 / 2 : ℝ) * s) := by
    rw [hhlAaRuntimeRatio_def]
    ring
  rw [hrew, one_lt_div (mul_pos (Real.rpow_pos_of_pos hκ _) hs)]

/-- Psi-HHL quantum advantage crossover criterion. -/
theorem one_lt_psiHhlRuntimeRatio_iff (N : ℝ) {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    1 < psiHhlRuntimeRatio N s κ ↔
      κ ^ (1 / 2 : ℝ) * s < N * Real.log (Real.log N) / (Real.log N) ^ 2 := by
  have hrew :
      psiHhlRuntimeRatio N s κ =
        (N * Real.log (Real.log N) / (Real.log N) ^ 2) / (κ ^ (1 / 2 : ℝ) * s) := by
    rw [psiHhlRuntimeRatio_def]
    ring
  rw [hrew, one_lt_div (mul_pos (Real.rpow_pos_of_pos hκ _) hs)]

/-- Phase randomisation quantum advantage crossover criterion. -/
theorem one_lt_phaseRandomisationRuntimeRatio_iff (N : ℝ) {κ : ℝ} (hκ : 1 < κ) :
    1 < phaseRandomisationRuntimeRatio N κ ↔
      κ ^ (1 / 2 : ℝ) * Real.log κ < N * Real.log (Real.log N) / (Real.log N) ^ 2 := by
  have hrew :
      phaseRandomisationRuntimeRatio N κ =
        (N * Real.log (Real.log N) / (Real.log N) ^ 2) /
          (κ ^ (1 / 2 : ℝ) * Real.log κ) := by
    rw [phaseRandomisationRuntimeRatio_def]
    ring
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  rw [hrew, one_lt_div (mul_pos (Real.rpow_pos_of_pos hκ_pos _) (Real.log_pos hκ))]

/-- When the condition number $\kappa$ equals the sparsity $s > 0$, the dream QLS runtime ratio
simplifies to $\mathcal{N} / \mathrm{log}(\mathcal{N})$. -/
theorem dreamQlsRuntimeRatio_self (N : ℝ) {s : ℝ} (hs : 0 < s) :
    dreamQlsRuntimeRatio N s s = N / Real.log N := by
  rw [dreamQlsRuntimeRatio_def, div_self (Real.sqrt_pos.mpr hs).ne', mul_one]

private lemma one_lt_log_of_exp_one_lt {N : ℝ} (hN : Real.exp 1 < N) : 1 < Real.log N := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hN

private lemma hhl_family_ratio_le_of_exponent_le {N s κ a b : ℝ} (hN : Real.exp 1 < N)
    (hs : 0 < s) (hκ : 1 ≤ κ) (hab : a ≤ b) :
    (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ b * s)) ≤
      (N / Real.log N) * (Real.log (Real.log N) / (Real.log N * κ ^ a * s)) := by
  have hN_pos : 0 < N := (Real.exp_pos 1).trans hN
  have hlogN1 : 1 < Real.log N := one_lt_log_of_exp_one_lt hN
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans hlogN1
  have hloglogN_pos : 0 < Real.log (Real.log N) := Real.log_pos hlogN1
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN_pos.le hlogN_pos.le)
  refine div_le_div_of_nonneg_left hloglogN_pos.le
    (mul_pos (mul_pos hlogN_pos (Real.rpow_pos_of_pos hκ_pos _)) hs) ?_
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  refine mul_le_mul_of_nonneg_left ?_ hlogN_pos.le
  exact Real.rpow_le_rpow_of_exponent_le hκ hab

/-- Solver ratio hierarchy (HHL vs. HHL-AA). -/
theorem hhlRuntimeRatio_le_hhlAaRuntimeRatio {N s κ : ℝ} (hN : Real.exp 1 < N) (hs : 0 < s)
    (hκ : 1 ≤ κ) : hhlRuntimeRatio N s κ ≤ hhlAaRuntimeRatio N s κ := by
  rw [hhlRuntimeRatio_def, hhlAaRuntimeRatio_def]
  exact hhl_family_ratio_le_of_exponent_le hN hs hκ (by norm_num)

/-- Solver ratio hierarchy (HHL-AA vs. Psi-HHL). -/
theorem hhlAaRuntimeRatio_le_psiHhlRuntimeRatio {N s κ : ℝ} (hN : Real.exp 1 < N) (hs : 0 < s)
    (hκ : 1 ≤ κ) : hhlAaRuntimeRatio N s κ ≤ psiHhlRuntimeRatio N s κ := by
  rw [hhlAaRuntimeRatio_def, psiHhlRuntimeRatio_def]
  exact hhl_family_ratio_le_of_exponent_le hN hs hκ (by norm_num)

/-- Solver ratio hierarchy (Psi-HHL vs. Dream QLS). -/
theorem psiHhlRuntimeRatio_le_dreamQlsRuntimeRatio {N s κ : ℝ} (hN : Real.exp 1 < N)
    (hs : 1 ≤ s) (hκ : 0 < κ) : psiHhlRuntimeRatio N s κ ≤ dreamQlsRuntimeRatio N s κ := by
  rw [psiHhlRuntimeRatio_def, dreamQlsRuntimeRatio_def, Real.sqrt_eq_rpow κ]
  have hN_pos : 0 < N := (Real.exp_pos 1).trans hN
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans (one_lt_log_of_exp_one_lt hN)
  have hloglogN_le : Real.log (Real.log N) ≤ Real.log N :=
    (Real.log_le_sub_one_of_pos hlogN_pos).trans (sub_le_self _ zero_le_one)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hκ_half_pos : 0 < κ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hκ _
  have h1 : Real.log (Real.log N) / (Real.log N * κ ^ (1 / 2 : ℝ) * s) ≤
      1 / κ ^ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos hlogN_pos hκ_half_pos) hs_pos) hκ_half_pos, one_mul]
    have hlog_le : Real.log (Real.log N) ≤ Real.log N * s :=
      hloglogN_le.trans (le_mul_of_one_le_right hlogN_pos.le hs)
    have hmul := mul_le_mul_of_nonneg_right hlog_le hκ_half_pos.le
    linarith
  have h2 : 1 / κ ^ (1 / 2 : ℝ) ≤ Real.sqrt s / κ ^ (1 / 2 : ℝ) :=
    div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hs) hκ_half_pos.le
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hN_pos.le hlogN_pos.le)

end RuntimesAndRatios

/-! ### 3. Section S.4 Specialized Classical Laplacian Benchmarks (KMP & Planar) -/

section SpecializedClassical

/-- Koutis–Miller–Peng (KMP) nearly-linear Laplacian solver runtime at sparse edge budget
$M \sim N$, precision $1/\epsilon = \mathrm{log}(N)$, and polylog factor $k = 1$ (Section S.4). -/
@[expose, nolint defsWithUnderscore] noncomputable def kmpRuntime (N : ℝ) : ℝ :=
  N * (Real.log N) ^ 2 * Real.log (Real.log N) *
    Real.log (N * (Real.log N) ^ 2 * Real.log (Real.log N))

/-- Runtime complexity ratio comparing KMP to HHL at $\kappa = s = \mathrm{log}(N)$:
$N \mathrm{log}(\mathrm{log}(N)) \mathrm{log}(N \mathrm{log}^2(N) \mathrm{log}(\mathrm{log}(N))) /
\mathrm{log}^5(N)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def kmpHhlRatio (N : ℝ) : ℝ :=
  N * Real.log (Real.log N) * Real.log (N * (Real.log N) ^ 2 * Real.log (Real.log N)) /
    (Real.log N) ^ 5

/-- Specialized planar-graph Laplacian solver runtime at $M \sim N$ and
$1/\epsilon = \mathrm{log}(N)$: $\mathcal{O}(N \mathrm{log}(\mathrm{log}(N)))$ (Section S.4). -/
@[expose, nolint defsWithUnderscore] noncomputable def planarRuntime (N : ℝ) : ℝ :=
  N * Real.log (Real.log N)

/-- Runtime complexity ratio comparing the planar Laplacian solver to HHL at
$\kappa = s = \mathrm{log}(N)$: $N \mathrm{log}(\mathrm{log}(N)) / \mathrm{log}^7(N)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def planarHhlRatio (N : ℝ) : ℝ :=
  N * Real.log (Real.log N) / (Real.log N) ^ 7

/-- At $\kappa = s = \mathrm{log}(N)$ and $1/\epsilon = \mathrm{log}(N)$ (for $N > e$), CLS vs. HHL
simplifies to $N \mathrm{log}(\mathrm{log}(N)) / \mathrm{log}^{11/2}(N)$. -/
theorem clsRuntime_div_hhlRuntime_log_eq {N : ℝ} (hN : Real.exp 1 < N) :
    clsRuntime N (Real.log N) (Real.log N) (Real.log N) /
        hhlRuntime N (Real.log N) (Real.log N) (Real.log N) =
      N * Real.log (Real.log N) / (Real.log N) ^ (11 / 2 : ℝ) := by
  have hlog : 0 < Real.log N := zero_lt_one.trans (one_lt_log_of_exp_one_lt hN)
  rw [clsRuntime_def, hhlRuntime_def, Real.sqrt_eq_rpow]
  have hrpow : (Real.log N) ^ (11 / 2 : ℝ) * (Real.log N) ^ (1 / 2 : ℝ) = (Real.log N) ^ 6 := by
    rw [← Real.rpow_add hlog]
    norm_num
  have hmul : Real.log N * (Real.log N) ^ 2 * (Real.log N) ^ 3 * Real.log N =
      Real.log N * (Real.log N) ^ 6 := by ring
  rw [hmul, ← hrpow]
  have hne1 : Real.log N ≠ 0 := hlog.ne'
  have hne2 : (Real.log N) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog _).ne'
  have hne3 : (Real.log N) ^ (11 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog _).ne'
  field_simp [hne1, hne2, hne3]

/-- At $\kappa = s = \mathrm{log}(N)$ and $1/\epsilon = \mathrm{log}(N)$ (for $N > e$),
`kmpRuntime N / hhlRuntime N (log N) (log N) (log N) = kmpHhlRatio N`. -/
theorem kmpRuntime_div_hhlRuntime_log_eq {N : ℝ} (hN : Real.exp 1 < N) :
    kmpRuntime N / hhlRuntime N (Real.log N) (Real.log N) (Real.log N) = kmpHhlRatio N := by
  have hlog : Real.log N ≠ 0 := (zero_lt_one.trans (one_lt_log_of_exp_one_lt hN)).ne'
  rw [kmpRuntime, hhlRuntime_def, kmpHhlRatio]
  field_simp [hlog]

/-- At $\kappa = s = \mathrm{log}(N)$ and $1/\epsilon = \mathrm{log}(N)$,
`planarRuntime N / hhlRuntime N (log N) (log N) (log N) = planarHhlRatio N`. -/
theorem planarRuntime_div_hhlRuntime_log_eq (N : ℝ) :
    planarRuntime N / hhlRuntime N (Real.log N) (Real.log N) (Real.log N) = planarHhlRatio N := by
  rw [planarRuntime, hhlRuntime_def, planarHhlRatio]
  ring

end SpecializedClassical

/-! ### 4. Good vs. Bad Asymptotic Advantage Categories (Definitions III.4–III.5) -/

section AdvantageClassification

/-- A parameterized linear-system family with asymptotic sizes `N`, sparsities `s`, and condition
numbers `κ` is a **good family** (Definition III.4, `main.tex:299-300, 376-378`) if HHL achieves
exponential speedup in $\log \mathcal{N}$ (polynomial separation in $\mathcal{N}$) over CLS:
$\exists \delta > 0,\ \forall^\infty n,\ (N n)^\delta \le R(\mathcal{N})_1$. -/
@[expose, nolint defsWithUnderscore] def HasHhlAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Filter.atTop, (N n) ^ δ ≤ hhlRuntimeRatio (N n) (s n) (κ n)

theorem hasHhlAdvantage_iff (N s κ : ℕ → ℝ) :
    HasHhlAdvantage N s κ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Filter.atTop, (N n) ^ δ ≤ hhlRuntimeRatio (N n) (s n) (κ n) :=
  Iff.rfl

/-- A parameterized linear-system family is a **bad family** (Definition III.5, `main.tex:299-300,
382-384`) if HHL offers no exponential speedup over CLS (including constant or logarithmic ratios
$R(\mathcal{N})_1 = o(\mathcal{N}^\delta)$ for every $\delta > 0$). -/
@[expose, nolint defsWithUnderscore] def HasNoHhlAdvantage (N s κ : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, hhlRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ

theorem hasNoHhlAdvantage_iff (N s κ : ℕ → ℝ) :
    HasNoHhlAdvantage N s κ ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, hhlRuntimeRatio (N n) (s n) (κ n) < (N n) ^ δ :=
  Iff.rfl

/-- `HasNoHhlAdvantage` implies `¬ HasHhlAdvantage`. -/
theorem HasNoHhlAdvantage.not_hasHhlAdvantage {N s κ : ℕ → ℝ} (h : HasNoHhlAdvantage N s κ) :
    ¬ HasHhlAdvantage N s κ := by
  rintro ⟨δ, hδ, hgood⟩
  obtain ⟨n, hn1, hn2⟩ := ((h δ hδ).and hgood).exists
  linarith

end AdvantageClassification

end Papers.arxiv_2509_00913

end

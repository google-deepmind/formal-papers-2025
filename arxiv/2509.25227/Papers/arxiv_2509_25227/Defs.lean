module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Generalized Homogeneity Functions: Core Definitions and Basic Equivalences

This module defines the core notions of generalized homogeneity from Martin Himmel,
*Homogeneity* (`arXiv:2509.25227v2`), together with dual homogeneity functions, bivariable
homogeneity and mean functionals, Cauchy functional equation predicates, $k$-variable Cauchy
quotients, additive and multiplicative even/odd decompositions, and bivariable weight functions.
It also proves the introductory reciprocity, exponential-logarithmic conjugation equivalences,
symmetry characterizations, and interval translation/scaling constancy lemmas used throughout the
paper.

## Main declarations

* `Papers.arxiv_2509_25227.IsHomogeneousOn`, `Papers.arxiv_2509_25227.IsTranslativeOn`:
  classical multiplicative homogeneity and additive translativity on `I × T`.
* `Papers.arxiv_2509_25227.IsMulHomogeneousWith`,
  `Papers.arxiv_2509_25227.IsAddHomogeneousWith`,
  `Papers.arxiv_2509_25227.IsExpHomogeneousWith`,
  `Papers.arxiv_2509_25227.IsLogHomogeneousWith`:
  generalized homogeneity predicates with respect to `M, A, E, L : ℝ → ℝ → ℝ`.
* `Papers.arxiv_2509_25227.addHom`, `Papers.arxiv_2509_25227.mulHom`,
  `Papers.arxiv_2509_25227.expHom`, `Papers.arxiv_2509_25227.logHom` and
  `dualAddHom`, `dualMulHom`, `dualExpHom`, `dualLogHom`:
  the four homogeneity functions and four dual homogeneity functions of a generator `f`.
* `Papers.arxiv_2509_25227.bivarAddHom`, `bivarMulHom`, `bivarExpHom`, `bivarLogHom`,
  `harmonicMean`, `arithMean`, `geomMean`, `IsInternalMean`, `meanWeight`, `betaType`:
  bivariable homogeneity operators, classical means, internality, and weight functions.
* `Papers.arxiv_2509_25227.IsAdditiveOn`, `IsExponentialOn`, `IsLogarithmicOn`,
  `IsMultiplicativeOn`, `addCauchyQuotient`, `expCauchyQuotient`, `logCauchyQuotient`,
  `mulCauchyQuotient`: Cauchy equations on `I` and $k$-variable Cauchy quotients.
* `Papers.arxiv_2509_25227.evenPart`, `oddPart`, `mulEvenPart`, `mulOddPart`,
  `IsMulEvenOnPos`, `IsMulOddOnPos`, `expLogConj`: additive and multiplicative even/odd parts.
* `Papers.arxiv_2509_25227.mulHom_eq_expHom_comp_exp`, `logHom_comp_log_eq_addHom`,
  `mulHom_expLogConj_eq_exp_addHom`: conjugation equivalences between homogeneity types.
* `Papers.arxiv_2509_25227.isConst_of_mulHom_symm`, `isConst_of_logHom_symm`,
  `addHom_symm_iff_isConst`, `expHom_symm_iff_isConst`: symmetry characterizations.
* `Papers.arxiv_2509_25227.isConstOn_of_add_invariant`,
  `Papers.arxiv_2509_25227.isConstOn_of_mul_invariant`: constancy of shift-invariant and
  scale-invariant functions on intervals.

## Source correspondence

* Section 1, Introduction (`Homogeneity.tex`, lines 90–207):
  classical homogeneity/translativity, the four generalized homogeneity definitions, and the four
  canonical homogeneity functions.
* Section 1.1 (`Homogeneity.tex`, lines 209–241): dual homogeneity functions.
* Section 1.2 (`Homogeneity.tex`, lines 243–275): conjugation relations via `exp` and `log`.
* Section 1.3 (`Homogeneity.tex`, lines 277–343): symmetry of homogeneity functions iff `f` is
  constant.
* Sections 3–4, 7–11 (`Homogeneity.tex`, lines 1102–1255, 1885–2517): shared definitions for
  means, Cauchy equations, Cauchy quotients, even/odd parts, and weight functions.

## Formalization Notes

None in Section 1.1–1.3; see `README.md#formalization-notes` for downstream sections.
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Classical and Generalized Homogeneity Predicates -/

/-- Classical multiplicative homogeneity of `f : ℝ → ℝ` on `I` with respect to `T`: there exists
`m : ℝ → ℝ` such that `f (t * x) = m t * f x` for all `x ∈ I` and `t ∈ T`. -/
def IsHomogeneousOn (I T : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ m : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, f (t * x) = m t * f x

@[simp]
theorem isHomogeneousOn_iff (I T : Set ℝ) (f : ℝ → ℝ) :
    IsHomogeneousOn I T f ↔ ∃ m : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, f (t * x) = m t * f x := by rfl

/-- Classical additive translativity of `f : ℝ → ℝ` on `I` with respect to `T`: there exists
`a : ℝ → ℝ` such that `f (x + t) = a t + f x` for all `x ∈ I` and `t ∈ T`. -/
def IsTranslativeOn (I T : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, f (x + t) = a t + f x

@[simp]
theorem isTranslativeOn_iff (I T : Set ℝ) (f : ℝ → ℝ) :
    IsTranslativeOn I T f ↔ ∃ a : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, f (x + t) = a t + f x := by rfl

/-- Generalized multiplicative homogeneity of `f` on `I × T` with respect to `M : ℝ → ℝ → ℝ`:
`f (t * x) = M x t * f x` for all `x ∈ I` and `t ∈ T`. -/
def IsMulHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) (M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ t ∈ T, f (t * x) = M x t * f x

@[simp]
theorem isMulHomogeneousWith_iff (I T : Set ℝ) (f : ℝ → ℝ) (M : ℝ → ℝ → ℝ) :
    IsMulHomogeneousWith I T f M ↔ ∀ x ∈ I, ∀ t ∈ T, f (t * x) = M x t * f x := by rfl

/-- Generalized additive homogeneity (translativity) of `f` on `I × T` with respect to
`A : ℝ → ℝ → ℝ`: `f (x + t) = A x t + f x` for all `x ∈ I` and `t ∈ T`. -/
def IsAddHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ t ∈ T, f (x + t) = A x t + f x

@[simp]
theorem isAddHomogeneousWith_iff (I T : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ) :
    IsAddHomogeneousWith I T f A ↔ ∀ x ∈ I, ∀ t ∈ T, f (x + t) = A x t + f x := by rfl

/-- Generalized exponential homogeneity of `f` on `I × T` with respect to `E : ℝ → ℝ → ℝ`:
`f (x + t) = E x t * f x` for all `x ∈ I` and `t ∈ T`. -/
def IsExpHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ t ∈ T, f (x + t) = E x t * f x

@[simp]
theorem isExpHomogeneousWith_iff (I T : Set ℝ) (f : ℝ → ℝ) (E : ℝ → ℝ → ℝ) :
    IsExpHomogeneousWith I T f E ↔ ∀ x ∈ I, ∀ t ∈ T, f (x + t) = E x t * f x := by rfl

/-- Generalized logarithmic homogeneity of `f` on `I × T` with respect to `L : ℝ → ℝ → ℝ`:
`f (t * x) = L x t + f x` for all `x ∈ I` and `t ∈ T`. -/
def IsLogHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ t ∈ T, f (t * x) = L x t + f x

@[simp]
theorem isLogHomogeneousWith_iff (I T : Set ℝ) (f : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    IsLogHomogeneousWith I T f L ↔ ∀ x ∈ I, ∀ t ∈ T, f (t * x) = L x t + f x := by rfl

/-- When `T = I`, any multiplicative homogeneity function `M` of `f` on `I` satisfies
`M x t * f x = M t x * f t`, and `M x t = (f t / f x) * M t x` whenever `f x ≠ 0`. -/
theorem IsMulHomogeneousWith.swap_mul_eq {I : Set ℝ} {f : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hM : IsMulHomogeneousWith I I f M) {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) :
    M x t * f x = M t x * f t := by
  have h1 : f (t * x) = M x t * f x := hM x hx t ht
  have h2 : f (x * t) = M t x * f t := hM t ht x hx
  rw [mul_comm] at h1
  exact h1.symm.trans h2

/-- Reciprocity law for a multiplicative homogeneity function `M` on `T = I` at non-zeros of `f`. -/
theorem IsMulHomogeneousWith.eq_div_mul_swap {I : Set ℝ} {f : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hM : IsMulHomogeneousWith I I f M) {x t : ℝ} (hx : x ∈ I) (ht : t ∈ I) (hfx : f x ≠ 0) :
    M x t = f t / f x * M t x := by
  have h := hM.swap_mul_eq hx ht
  calc
    M x t = M x t * f x / f x := (mul_div_cancel_right₀ (M x t) hfx).symm
    _ = M t x * f t / f x := by rw [h]
    _ = f t / f x * M t x := by ring

/-! ### Homogeneity and Dual Homogeneity Functions -/

/-- Additive homogeneity function `A_f(x, t) = f(x + t) - f(x)` of a generator `f : ℝ → ℝ`. -/
def addHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (x + t) - f x

theorem addHom_def (f : ℝ → ℝ) : addHom f = fun x t ↦ f (x + t) - f x := by rfl

@[simp]
theorem addHom_apply (f : ℝ → ℝ) (x t : ℝ) : addHom f x t = f (x + t) - f x := by rfl

/-- Multiplicative homogeneity function `M_f(x, t) = f(t * x) / f(x)` of a generator `f : ℝ → ℝ`. -/
noncomputable def mulHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (t * x) / f x

theorem mulHom_def (f : ℝ → ℝ) : mulHom f = fun x t ↦ f (t * x) / f x := by rfl

@[simp]
theorem mulHom_apply (f : ℝ → ℝ) (x t : ℝ) : mulHom f x t = f (t * x) / f x := by rfl

/-- Exponential homogeneity function `E_f(x, t) = f(x + t) / f(x)` of a generator `f : ℝ → ℝ`. -/
noncomputable def expHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (x + t) / f x

theorem expHom_def (f : ℝ → ℝ) : expHom f = fun x t ↦ f (x + t) / f x := by rfl

@[simp]
theorem expHom_apply (f : ℝ → ℝ) (x t : ℝ) : expHom f x t = f (x + t) / f x := by rfl

/-- Logarithmic homogeneity function `L_f(x, t) = f(t * x) - f(x)` of a generator `f : ℝ → ℝ`. -/
def logHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (t * x) - f x

theorem logHom_def (f : ℝ → ℝ) : logHom f = fun x t ↦ f (t * x) - f x := by rfl

@[simp]
theorem logHom_apply (f : ℝ → ℝ) (x t : ℝ) : logHom f x t = f (t * x) - f x := by rfl

/-- A non-vanishing function `f` on `I` is multiplicatively homogeneous with respect to `mulHom f`,
and `mulHom f` is uniquely determined on `I × T`. -/
theorem isMulHomogeneousWith_iff_eq_mulHom {I T : Set ℝ} {f : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ I, f x ≠ 0) :
    IsMulHomogeneousWith I T f M ↔ ∀ x ∈ I, ∀ t ∈ T, M x t = mulHom f x t := by
  simp only [isMulHomogeneousWith_iff, mulHom_apply]
  constructor
  · intro h x hx t ht
    exact (eq_div_iff (hf x hx)).mpr (h x hx t ht).symm
  · intro h x hx t ht
    rw [h x hx t ht, div_mul_cancel₀ _ (hf x hx)]

/-- Every function `f` is additively homogeneous with respect to `addHom f`, and `addHom f` is the
unique additive homogeneity function of `f` on `I × T`. -/
theorem isAddHomogeneousWith_iff_eq_addHom (I T : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ) :
    IsAddHomogeneousWith I T f A ↔ ∀ x ∈ I, ∀ t ∈ T, A x t = addHom f x t := by
  simp only [isAddHomogeneousWith_iff, addHom_apply]
  constructor
  · intro h x hx t ht
    linarith [h x hx t ht]
  · intro h x hx t ht
    linarith [h x hx t ht]

/-- A non-vanishing function `f` on `I` is exponentially homogeneous with respect to `expHom f`,
and `expHom f` is uniquely determined on `I × T`. -/
theorem isExpHomogeneousWith_iff_eq_expHom {I T : Set ℝ} {f : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ I, f x ≠ 0) :
    IsExpHomogeneousWith I T f E ↔ ∀ x ∈ I, ∀ t ∈ T, E x t = expHom f x t := by
  simp only [isExpHomogeneousWith_iff, expHom_apply]
  constructor
  · intro h x hx t ht
    exact (eq_div_iff (hf x hx)).mpr (h x hx t ht).symm
  · intro h x hx t ht
    rw [h x hx t ht, div_mul_cancel₀ _ (hf x hx)]

/-- Every function `f` is logarithmically homogeneous with respect to `logHom f`, and `logHom f` is
the unique logarithmic homogeneity function of `f` on `I × T`. -/
theorem isLogHomogeneousWith_iff_eq_logHom (I T : Set ℝ) (f : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    IsLogHomogeneousWith I T f L ↔ ∀ x ∈ I, ∀ t ∈ T, L x t = logHom f x t := by
  simp only [isLogHomogeneousWith_iff, logHom_apply]
  constructor
  · intro h x hx t ht
    linarith [h x hx t ht]
  · intro h x hx t ht
    linarith [h x hx t ht]

/-- Additive dual homogeneity function `ā_f(x, t) = f(x + t) + f(x)`. -/
def dualAddHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (x + t) + f x

theorem dualAddHom_def (f : ℝ → ℝ) : dualAddHom f = fun x t ↦ f (x + t) + f x := by rfl

@[simp]
theorem dualAddHom_apply (f : ℝ → ℝ) (x t : ℝ) : dualAddHom f x t = f (x + t) + f x := by rfl

/-- Multiplicative dual homogeneity function `m̄_f(x, t) = f(t * x) * f(x)`. -/
def dualMulHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (t * x) * f x

theorem dualMulHom_def (f : ℝ → ℝ) : dualMulHom f = fun x t ↦ f (t * x) * f x := by rfl

@[simp]
theorem dualMulHom_apply (f : ℝ → ℝ) (x t : ℝ) : dualMulHom f x t = f (t * x) * f x := by rfl

/-- Exponential dual homogeneity function `ē_f(x, t) = f(x + t) * f(x)`. -/
def dualExpHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (x + t) * f x

theorem dualExpHom_def (f : ℝ → ℝ) : dualExpHom f = fun x t ↦ f (x + t) * f x := by rfl

@[simp]
theorem dualExpHom_apply (f : ℝ → ℝ) (x t : ℝ) : dualExpHom f x t = f (x + t) * f x := by rfl

/-- Logarithmic dual homogeneity function `l̄_f(x, t) = f(t * x) + f(x)`. -/
def dualLogHom (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (t * x) + f x

theorem dualLogHom_def (f : ℝ → ℝ) : dualLogHom f = fun x t ↦ f (t * x) + f x := by rfl

@[simp]
theorem dualLogHom_apply (f : ℝ → ℝ) (x t : ℝ) : dualLogHom f x t = f (t * x) + f x := by rfl

/-! ### Conjugation Relations Between Types of Homogeneity -/

/-- Exponential-logarithmic conjugate `(exp ∘ f ∘ log)(u) = exp(f(log u))` on `(0, +∞)`. -/
noncomputable def expLogConj (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (f (Real.log u))

theorem expLogConj_def (f : ℝ → ℝ) : expLogConj f = fun u ↦ Real.exp (f (Real.log u)) := by rfl

@[simp]
theorem expLogConj_apply (f : ℝ → ℝ) (u : ℝ) : expLogConj f u = Real.exp (f (Real.log u)) := by rfl

/-- Under `x = exp u` and `t = exp s`, the multiplicative homogeneity function of `f` equals the
exponential homogeneity function of `f ∘ exp`. -/
theorem mulHom_exp_eq_expHom_comp_exp (f : ℝ → ℝ) (u s : ℝ) :
    mulHom f (Real.exp u) (Real.exp s) = expHom (f ∘ Real.exp) u s := by
  simp only [mulHom_apply, expHom_apply, Function.comp_apply]
  rw [← Real.exp_add, add_comm]

/-- Equivalently, for positive `x` and `t`, `mulHom f x t = expHom (f ∘ exp) (log x) (log t)`. -/
theorem mulHom_eq_expHom_comp_exp (f : ℝ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    mulHom f x t = expHom (f ∘ Real.exp) (Real.log x) (Real.log t) := by
  rw [← mulHom_exp_eq_expHom_comp_exp, Real.exp_log hx, Real.exp_log ht]

/-- Multiplicative homogeneity of `f` on `I × T ⊆ (0, +∞)²` with respect to `M` is equivalent to
exponential homogeneity of `f ∘ exp` on `(exp ⁻¹' I) × (exp ⁻¹' T)` with respect to
`(u, s) ↦ M (exp u) (exp s)`. -/
theorem isMulHomogeneousWith_iff_isExpHomogeneousWith_comp_exp {I T : Set ℝ}
    (hI : I ⊆ Set.Ioi 0) (hT : T ⊆ Set.Ioi 0) (f : ℝ → ℝ) (M : ℝ → ℝ → ℝ) :
    IsMulHomogeneousWith I T f M ↔
      IsExpHomogeneousWith (Real.exp ⁻¹' I) (Real.exp ⁻¹' T) (f ∘ Real.exp)
        (fun u s ↦ M (Real.exp u) (Real.exp s)) := by
  simp only [isMulHomogeneousWith_iff, isExpHomogeneousWith_iff, Function.comp_apply]
  constructor
  · intro h u hu s hs
    rw [Real.exp_add, mul_comm]
    exact h (Real.exp u) hu (Real.exp s) hs
  · intro h x hx t ht
    have hlogx : Real.log x ∈ Real.exp ⁻¹' I := by
      change Real.exp (Real.log x) ∈ I; rwa [Real.exp_log (hI hx)]
    have hlogt : Real.log t ∈ Real.exp ⁻¹' T := by
      change Real.exp (Real.log t) ∈ T; rwa [Real.exp_log (hT ht)]
    have hxt := h (Real.log x) hlogx (Real.log t) hlogt
    rwa [Real.exp_add, Real.exp_log (hI hx), Real.exp_log (hT ht), mul_comm x t] at hxt

/-- Under `g = f ∘ log` on `(0, +∞)`, the logarithmic homogeneity function of `g` at positive
arguments `(u, s)` equals `addHom f (log u) (log s)`. -/
theorem logHom_comp_log_eq_addHom (f : ℝ → ℝ) {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    logHom (f ∘ Real.log) u s = addHom f (Real.log u) (Real.log s) := by
  simp only [logHom_apply, addHom_apply, Function.comp_apply]
  rw [Real.log_mul hs.ne' hu.ne', add_comm]

/-- Additive homogeneity of `f` on `I × T` with respect to `A` is equivalent to logarithmic
homogeneity of `f ∘ log` on `(exp '' I) × (exp '' T)` with respect to
`(u, s) ↦ A (log u) (log s)`. -/
theorem isAddHomogeneousWith_iff_isLogHomogeneousWith_comp_log
    (I T : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ) :
    IsAddHomogeneousWith I T f A ↔
      IsLogHomogeneousWith (Real.exp '' I) (Real.exp '' T) (f ∘ Real.log)
        (fun u s ↦ A (Real.log u) (Real.log s)) := by
  simp only [isAddHomogeneousWith_iff, isLogHomogeneousWith_iff, Function.comp_apply]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← Real.exp_add, Real.log_exp, Real.log_exp, Real.log_exp, add_comm t x]
    exact h x hx t ht
  · intro h x hx t ht
    have hxt := h (Real.exp x) ⟨x, hx, rfl⟩ (Real.exp t) ⟨t, ht, rfl⟩
    rwa [← Real.exp_add, Real.log_exp, Real.log_exp, Real.log_exp, add_comm t x] at hxt

/-- Under `h = exp ∘ f ∘ log` on `(0, +∞)`, the multiplicative homogeneity function of `h` at
positive `(u, s)` equals `exp (addHom f (log u) (log s))`. -/
theorem mulHom_expLogConj_eq_exp_addHom (f : ℝ → ℝ) {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    mulHom (expLogConj f) u s = Real.exp (addHom f (Real.log u) (Real.log s)) := by
  simp only [mulHom_apply, expLogConj_apply, addHom_apply]
  rw [← Real.exp_sub, Real.log_mul hs.ne' hu.ne', add_comm]

/-- Additive homogeneity of `f` on `I × T` with respect to `A` is equivalent to multiplicative
homogeneity of `expLogConj f` on `(exp '' I) × (exp '' T)` with respect to
`(u, s) ↦ exp (A (log u) (log s))`. -/
theorem isAddHomogeneousWith_iff_isMulHomogeneousWith_expLogConj
    (I T : Set ℝ) (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ) :
    IsAddHomogeneousWith I T f A ↔
      IsMulHomogeneousWith (Real.exp '' I) (Real.exp '' T) (expLogConj f)
        (fun u s ↦ Real.exp (A (Real.log u) (Real.log s))) := by
  simp only [isAddHomogeneousWith_iff, isMulHomogeneousWith_iff, expLogConj_apply]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← Real.exp_add, Real.log_exp, Real.log_exp, Real.log_exp, add_comm t x, ← Real.exp_add]
    exact congrArg Real.exp (h x hx t ht)
  · intro h x hx t ht
    have hxt := h (Real.exp x) ⟨x, hx, rfl⟩ (Real.exp t) ⟨t, ht, rfl⟩
    rw [← Real.exp_add, Real.log_exp, Real.log_exp, Real.log_exp, add_comm t x, ← Real.exp_add]
      at hxt
    exact Real.exp_injective hxt

/-! ### Symmetry of Homogeneity Functions -/

/-- A positive function `f` on `I` whose multiplicative homogeneity function is symmetric on `I`
is constant on `I`. -/
theorem isConst_of_mulHom_symm {I : Set ℝ} {f : ℝ → ℝ}
    (hI_mul : ∀ x ∈ I, ∀ t ∈ I, t * x ∈ I) (hf_pos : ∀ x ∈ I, 0 < f x)
    (hsym : ∀ x ∈ I, ∀ t ∈ I, mulHom f x t = mulHom f t x) :
    ∀ x ∈ I, ∀ t ∈ I, f x = f t := by
  intro x hx t ht
  have htx_pos : 0 < f (t * x) := hf_pos (t * x) (hI_mul x hx t ht)
  have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
  have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
  have h := hsym x hx t ht
  simp only [mulHom_apply] at h
  rw [mul_comm x t] at h
  have h' : f (t * x) * f t = f (t * x) * f x := (div_eq_div_iff hfx_ne hft_ne).mp h
  exact (mul_left_cancel₀ htx_pos.ne' h').symm

/-- For positive `f` on `I` closed under multiplication, `mulHom f` is symmetric on `I` if and only
if `f` is constant on `I`. -/
theorem mulHom_symm_iff_isConst {I : Set ℝ} {f : ℝ → ℝ}
    (hI_mul : ∀ x ∈ I, ∀ t ∈ I, t * x ∈ I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t ∈ I, mulHom f x t = mulHom f t x) ↔ ∀ x ∈ I, ∀ t ∈ I, f x = f t := by
  constructor
  · exact isConst_of_mulHom_symm hI_mul hf_pos
  · intro hconst x hx t ht
    simp only [mulHom_apply, mul_comm t x, hconst x hx t ht]

/-- For any `f : ℝ → ℝ`, `logHom f` is symmetric on `I` if and only if `f` is constant on `I`. -/
theorem logHom_symm_iff_isConst (I : Set ℝ) (f : ℝ → ℝ) :
    (∀ x ∈ I, ∀ t ∈ I, logHom f x t = logHom f t x) ↔ ∀ x ∈ I, ∀ t ∈ I, f x = f t := by
  simp only [logHom_apply]
  constructor
  · intro h x hx t ht
    have hxt := h x hx t ht
    rw [mul_comm t x] at hxt
    linarith
  · intro h x hx t ht
    rw [mul_comm t x, h x hx t ht]

/-- Consequence form of logarithmic symmetry: if `logHom f x t = logHom f t x` on `I`, then `f` is
constant on `I`. -/
theorem isConst_of_logHom_symm {I : Set ℝ} {f : ℝ → ℝ}
    (hsym : ∀ x ∈ I, ∀ t ∈ I, logHom f x t = logHom f t x) :
    ∀ x ∈ I, ∀ t ∈ I, f x = f t :=
  (logHom_symm_iff_isConst I f).mp hsym

/-- For any `f : ℝ → ℝ`, `addHom f` is symmetric on `I` if and only if `f` is constant on `I`. -/
theorem addHom_symm_iff_isConst (I : Set ℝ) (f : ℝ → ℝ) :
    (∀ x ∈ I, ∀ t ∈ I, addHom f x t = addHom f t x) ↔ ∀ x ∈ I, ∀ t ∈ I, f x = f t := by
  simp only [addHom_apply]
  constructor
  · intro h x hx t ht
    have hxt := h x hx t ht
    rw [add_comm x t] at hxt
    linarith
  · intro h x hx t ht
    rw [add_comm x t, h x hx t ht]

/-- For positive `f` on `I` closed under addition, `expHom f` is symmetric on `I` if and only if
`f` is constant on `I`. -/
theorem expHom_symm_iff_isConst {I : Set ℝ} {f : ℝ → ℝ}
    (hI_add : ∀ x ∈ I, ∀ t ∈ I, x + t ∈ I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t ∈ I, expHom f x t = expHom f t x) ↔ ∀ x ∈ I, ∀ t ∈ I, f x = f t := by
  constructor
  · intro hsym x hx t ht
    have hxt_pos : 0 < f (x + t) := hf_pos (x + t) (hI_add x hx t ht)
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
    have h := hsym x hx t ht
    simp only [expHom_apply] at h
    rw [add_comm t x] at h
    have h' : f (x + t) * f t = f (x + t) * f x := (div_eq_div_iff hfx_ne hft_ne).mp h
    exact (mul_left_cancel₀ hxt_pos.ne' h').symm
  · intro hconst x hx t ht
    simp only [expHom_apply, add_comm x t, hconst x hx t ht]

/-! ### Bivariable Homogeneity, Means, Cauchy Equations, Quotients, Even/Odd Parts, and Weights -/

/-- Bivariable additive homogeneity function `A_M(x, y, t) = M(x + t, y + t) - M(x, y)`. -/
def bivarAddHom (M : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  M (x + t) (y + t) - M x y

theorem bivarAddHom_def (M : ℝ → ℝ → ℝ) :
    bivarAddHom M = fun x y t ↦ M (x + t) (y + t) - M x y := by rfl

@[simp]
theorem bivarAddHom_apply (M : ℝ → ℝ → ℝ) (x y t : ℝ) :
    bivarAddHom M x y t = M (x + t) (y + t) - M x y := by rfl

/-- Bivariable multiplicative homogeneity function `M_M(x, y, t) = M(t * x, t * y) / M(x, y)`. -/
noncomputable def bivarMulHom (M : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := M (t * x) (t * y) / M x y

theorem bivarMulHom_def (M : ℝ → ℝ → ℝ) :
    bivarMulHom M = fun x y t ↦ M (t * x) (t * y) / M x y := by rfl

@[simp]
theorem bivarMulHom_apply (M : ℝ → ℝ → ℝ) (x y t : ℝ) :
    bivarMulHom M x y t = M (t * x) (t * y) / M x y := by rfl

/-- Bivariable exponential homogeneity function `E_M(x, y, t) = M(x + t, y + t) / M(x, y)`. -/
noncomputable def bivarExpHom (M : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := M (x + t) (y + t) / M x y

theorem bivarExpHom_def (M : ℝ → ℝ → ℝ) :
    bivarExpHom M = fun x y t ↦ M (x + t) (y + t) / M x y := by rfl

@[simp]
theorem bivarExpHom_apply (M : ℝ → ℝ → ℝ) (x y t : ℝ) :
    bivarExpHom M x y t = M (x + t) (y + t) / M x y := by rfl

/-- Bivariable logarithmic homogeneity function `L_M(x, y, t) = M(t * x, t * y) - M(x, y)`. -/
def bivarLogHom (M : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := M (t * x) (t * y) - M x y

theorem bivarLogHom_def (M : ℝ → ℝ → ℝ) :
    bivarLogHom M = fun x y t ↦ M (t * x) (t * y) - M x y := by rfl

@[simp]
theorem bivarLogHom_apply (M : ℝ → ℝ → ℝ) (x y t : ℝ) :
    bivarLogHom M x y t = M (t * x) (t * y) - M x y := by rfl

/-- Harmonic mean `H(x, y) = 2 * x * y / (x + y)`. -/
noncomputable def harmonicMean (x y : ℝ) : ℝ := 2 * x * y / (x + y)

theorem harmonicMean_def : harmonicMean = fun x y ↦ 2 * x * y / (x + y) := by rfl

@[simp]
theorem harmonicMean_apply (x y : ℝ) : harmonicMean x y = 2 * x * y / (x + y) := by rfl

/-- Arithmetic mean `A(x, y) = (x + y) / 2`. -/
noncomputable def arithMean (x y : ℝ) : ℝ := (x + y) / 2

theorem arithMean_def : arithMean = fun x y ↦ (x + y) / 2 := by rfl

@[simp]
theorem arithMean_apply (x y : ℝ) : arithMean x y = (x + y) / 2 := by rfl

/-- Geometric mean `G(x, y) = sqrt(x * y)`. -/
noncomputable def geomMean (x y : ℝ) : ℝ := Real.sqrt (x * y)

theorem geomMean_def : geomMean = fun x y ↦ Real.sqrt (x * y) := by rfl

@[simp]
theorem geomMean_apply (x y : ℝ) : geomMean x y = Real.sqrt (x * y) := by rfl

/-- Internality predicate defining a bivariable mean `M` on `I`: for all `x, y ∈ I`, `M x y ∈ I`
and `min x y ≤ M x y ≤ max x y`. -/
def IsInternalMean (I : Set ℝ) (M : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ I, ∀ y ∈ I, M x y ∈ I) ∧ ∀ x ∈ I, ∀ y ∈ I, min x y ≤ M x y ∧ M x y ≤ max x y

@[simp]
theorem isInternalMean_iff (I : Set ℝ) (M : ℝ → ℝ → ℝ) :
    IsInternalMean I M ↔
      (∀ x ∈ I, ∀ y ∈ I, M x y ∈ I) ∧ ∀ x ∈ I, ∀ y ∈ I, min x y ≤ M x y ∧ M x y ≤ max x y := by
  rfl

/-- Additive Cauchy functional equation `f(x + y) = f(x) + f(y)` for all `x, y ∈ I`. -/
def IsAdditiveOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x + f y

@[simp]
theorem isAdditiveOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsAdditiveOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x + f y := by rfl

/-- Exponential Cauchy functional equation `f(x + y) = f(x) * f(y)` for all `x, y ∈ I`. -/
def IsExponentialOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x * f y

@[simp]
theorem isExponentialOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsExponentialOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x * f y := by rfl

/-- Logarithmic Cauchy functional equation `f(x * y) = f(x) + f(y)` for all `x, y ∈ I`. -/
def IsLogarithmicOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, f (x * y) = f x + f y

@[simp]
theorem isLogarithmicOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsLogarithmicOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, f (x * y) = f x + f y := by rfl

/-- Multiplicative Cauchy functional equation `f(x * y) = f(x) * f(y)` for all `x, y ∈ I`. -/
def IsMultiplicativeOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ I, f (x * y) = f x * f y

@[simp]
theorem isMultiplicativeOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsMultiplicativeOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, f (x * y) = f x * f y := by rfl

/-- Additive $k$-variable Cauchy quotient `A_f(x) = (∑ i, f (x i)) / f (∑ i, x i)`. -/
noncomputable def addCauchyQuotient (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (∑ i, f (x i)) / f (∑ i, x i)

theorem addCauchyQuotient_def (f : ℝ → ℝ) (k : ℕ) :
    addCauchyQuotient f (k := k) = fun x ↦ (∑ i, f (x i)) / f (∑ i, x i) := by rfl

@[simp]
theorem addCauchyQuotient_apply (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) :
    addCauchyQuotient f x = (∑ i, f (x i)) / f (∑ i, x i) := by rfl

/-- Exponential $k$-variable Cauchy quotient (beta-type function)
`B_f(x) = (∏ i, f (x i)) / f (∑ i, x i)`. -/
noncomputable def expCauchyQuotient (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (∏ i, f (x i)) / f (∑ i, x i)

theorem expCauchyQuotient_def (f : ℝ → ℝ) (k : ℕ) :
    expCauchyQuotient f (k := k) = fun x ↦ (∏ i, f (x i)) / f (∑ i, x i) := by rfl

@[simp]
theorem expCauchyQuotient_apply (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) :
    expCauchyQuotient f x = (∏ i, f (x i)) / f (∑ i, x i) := by rfl

/-- Logarithmic $k$-variable Cauchy quotient `L_f(x) = (∑ i, f (x i)) / f (∏ i, x i)`. -/
noncomputable def logCauchyQuotient (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (∑ i, f (x i)) / f (∏ i, x i)

theorem logCauchyQuotient_def (f : ℝ → ℝ) (k : ℕ) :
    logCauchyQuotient f (k := k) = fun x ↦ (∑ i, f (x i)) / f (∏ i, x i) := by rfl

@[simp]
theorem logCauchyQuotient_apply (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) :
    logCauchyQuotient f x = (∑ i, f (x i)) / f (∏ i, x i) := by rfl

/-- Multiplicative $k$-variable Cauchy quotient `P_f(x) = (∏ i, f (x i)) / f (∏ i, x i)`. -/
noncomputable def mulCauchyQuotient (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (∏ i, f (x i)) / f (∏ i, x i)

theorem mulCauchyQuotient_def (f : ℝ → ℝ) (k : ℕ) :
    mulCauchyQuotient f (k := k) = fun x ↦ (∏ i, f (x i)) / f (∏ i, x i) := by rfl

@[simp]
theorem mulCauchyQuotient_apply (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) :
    mulCauchyQuotient f x = (∏ i, f (x i)) / f (∏ i, x i) := by rfl

/-- Even part `f_e(x) = (f x + f (-x)) / 2` of `f : ℝ → ℝ`. -/
noncomputable def evenPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x + f (-x)) / 2

theorem evenPart_def (f : ℝ → ℝ) : evenPart f = fun x ↦ (f x + f (-x)) / 2 := by rfl

@[simp]
theorem evenPart_apply (f : ℝ → ℝ) (x : ℝ) : evenPart f x = (f x + f (-x)) / 2 := by rfl

/-- Odd part `f_o(x) = (f x - f (-x)) / 2` of `f : ℝ → ℝ`. -/
noncomputable def oddPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f (-x)) / 2

theorem oddPart_def (f : ℝ → ℝ) : oddPart f = fun x ↦ (f x - f (-x)) / 2 := by rfl

@[simp]
theorem oddPart_apply (f : ℝ → ℝ) (x : ℝ) : oddPart f x = (f x - f (-x)) / 2 := by rfl

/-- Multiplicative even part `g_{me}(u) = sqrt(g u * g (1 / u))` of a positive function `g`. -/
noncomputable def mulEvenPart (g : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt (g u * g (1 / u))

theorem mulEvenPart_def (g : ℝ → ℝ) : mulEvenPart g = fun u ↦ Real.sqrt (g u * g (1 / u)) := by rfl

@[simp]
theorem mulEvenPart_apply (g : ℝ → ℝ) (u : ℝ) : mulEvenPart g u = Real.sqrt (g u * g (1 / u)) := by
  rfl

/-- Multiplicative odd part `g_{mo}(u) = sqrt(g u / g (1 / u))` of a positive function `g`. -/
noncomputable def mulOddPart (g : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt (g u / g (1 / u))

theorem mulOddPart_def (g : ℝ → ℝ) : mulOddPart g = fun u ↦ Real.sqrt (g u / g (1 / u)) := by rfl

@[simp]
theorem mulOddPart_apply (g : ℝ → ℝ) (u : ℝ) : mulOddPart g u = Real.sqrt (g u / g (1 / u)) := by
  rfl

/-- A function `g` is multiplicatively even on `(0, +∞)` if `g (1 / u) = g u` for all `u > 0`. -/
def IsMulEvenOnPos (g : ℝ → ℝ) : Prop := ∀ u > 0, g (1 / u) = g u

@[simp]
theorem isMulEvenOnPos_iff (g : ℝ → ℝ) : IsMulEvenOnPos g ↔ ∀ u > 0, g (1 / u) = g u := by rfl

/-- A function `g` is multiplicatively odd on `(0, +∞)` if `g (1 / u) = 1 / g u` for all `u > 0`. -/
def IsMulOddOnPos (g : ℝ → ℝ) : Prop := ∀ u > 0, g (1 / u) = 1 / g u

@[simp]
theorem isMulOddOnPos_iff (g : ℝ → ℝ) : IsMulOddOnPos g ↔ ∀ u > 0, g (1 / u) = 1 / g u := by rfl

/-- Weight function `λ_M(x, y) = (M x y - y) / (x - y)` of a bivariable function `M`. -/
noncomputable def meanWeight (M : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (M x y - y) / (x - y)

theorem meanWeight_def (M : ℝ → ℝ → ℝ) : meanWeight M = fun x y ↦ (M x y - y) / (x - y) := by rfl

@[simp]
theorem meanWeight_apply (M : ℝ → ℝ → ℝ) (x y : ℝ) : meanWeight M x y = (M x y - y) / (x - y) := by
  rfl

/-- Bivariable beta-type function `B_f(x, y) = f x * f y / f (x + y)` generated by `f`. -/
noncomputable def betaType (f : ℝ → ℝ) (x y : ℝ) : ℝ := f x * f y / f (x + y)

theorem betaType_def (f : ℝ → ℝ) : betaType f = fun x y ↦ f x * f y / f (x + y) := by rfl

@[simp]
theorem betaType_apply (f : ℝ → ℝ) (x y : ℝ) : betaType f x y = f x * f y / f (x + y) := by rfl

/-! ### Interval Translation and Scaling Constancy Lemmas -/

/-- If `I` is an interval and `T` is a non-degenerate interval, any function `h : ℝ → ℝ`
satisfying `h (x + t) = h x` for all `x ∈ I` and `t ∈ T` is constant on `I`. -/
theorem isConstOn_of_add_invariant {I T : Set ℝ} {h : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hinv : ∀ x ∈ I, ∀ t ∈ T, h (x + t) = h x) :
    ∀ x ∈ I, ∀ y ∈ I, h x = h y := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hT_nontriv
  have hab_ex : ∃ a ∈ T, ∃ b ∈ T, a < b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨t₁, ht₁, t₂, ht₂, hlt⟩
    · exact ⟨t₂, ht₂, t₁, ht₁, hlt⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hab_ex
  have hIcc : Set.Icc a b ⊆ T := hT.out ha hb
  have hstep : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → v - u ≤ b - a → h u = h v := by
    intro u hu v hv huv hdiff
    have ht_mem : a + (v - u) ∈ T := hIcc ⟨by linarith, by linarith⟩
    have h1 : h (u + (a + (v - u))) = h u := hinv u hu _ ht_mem
    have h2 : h (v + a) = h v := hinv v hv a ha
    have heq : u + (a + (v - u)) = v + a := by ring
    rw [heq] at h1
    exact h1.symm.trans h2
  have hle : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → h x = h y := by
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (b - a))
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hba : 0 < b - a := sub_pos.mpr hab
    let δ := (y - x) / (n + 1 : ℝ)
    have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hxy) hn_pos.le
    have hδ_le : δ ≤ b - a := by
      rw [div_le_iff₀ hn_pos]
      have hlt : y - x < n * (b - a) := (div_lt_iff₀ hba).mp hn
      nlinarith
    have hgrid_mem : ∀ j : ℕ, j ≤ n + 1 → x + j * δ ∈ I := by
      intro j hj
      apply hI.out hx hy
      refine ⟨by nlinarith, ?_⟩
      have hj' : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
      calc
        x + j * δ ≤ x + (n + 1 : ℝ) * ((y - x) / (n + 1 : ℝ)) := by gcongr
        _ = y := by rw [mul_div_cancel₀ _ hn_pos.ne']; ring
    have hchain : ∀ j : ℕ, j ≤ n + 1 → h x = h (x + j * δ) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ n + 1 := Nat.le_of_succ_le hj
        rw [ih hj_le]
        apply hstep (x + j * δ) (hgrid_mem j hj_le) (x + (j + 1 : ℕ) * δ) (hgrid_mem (j + 1) hj)
        · push_cast; linarith
        · push_cast; linarith
    have hlast := hchain (n + 1) le_rfl
    have hend : x + ((n + 1 : ℕ) : ℝ) * δ = y := by
      push_cast; dsimp [δ]; rw [mul_div_cancel₀ _ hn_pos.ne']; ring
    rwa [hend] at hlast
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hle x hx y hy hxy
  · exact (hle y hy x hx hyx).symm

/-- If `I` is an interval and `T` is a non-degenerate interval with `T · I ⊆ I` and either
`0 ∉ I` or `0 ∈ T`, any function `h : ℝ → ℝ` satisfying `h (t * x) = h x` for all `x ∈ I` and
`t ∈ T` is constant on `I`. -/
theorem isConstOn_of_mul_invariant {I T : Set ℝ} {h : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (hinv : ∀ x ∈ I, ∀ t ∈ T, h (t * x) = h x) :
    ∀ x ∈ I, ∀ y ∈ I, h x = h y := by
  rcases h0 with h0I | h0T
  · intro x hx y hy
    have hT_pos : ∀ t ∈ T, 0 < t := by
      intro t ht
      by_contra ht_le
      push Not at ht_le
      have htx_mem : t * x ∈ I := hTI x hx t ht
      have h0_mem : (0 : ℝ) ∈ I := by
        rcases lt_or_gt_of_ne (fun hx0 : x = 0 ↦ h0I (hx0 ▸ hx)) with hx_neg | hx_pos
        · exact hI.out hx htx_mem ⟨hx_neg.le, mul_nonneg_of_nonpos_of_nonpos ht_le hx_neg.le⟩
        · exact hI.out htx_mem hx ⟨mul_nonpos_of_nonpos_of_nonneg ht_le hx_pos.le, hx_pos.le⟩
      exact h0I h0_mem
    have hsame_sign : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
        · exact Or.inr ⟨hx_neg, hy_neg⟩
        · exact False.elim (h0I hy)
        · exact False.elim (h0I (hI.out hx hy ⟨hx_neg.le, hy_pos.le⟩))
      · exact False.elim (h0I hx)
      · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
        · exact False.elim (h0I (hI.out hy hx ⟨hy_neg.le, hx_pos.le⟩))
        · exact False.elim (h0I hy)
        · exact Or.inl ⟨hx_pos, hy_pos⟩
    let T' : Set ℝ := Real.exp ⁻¹' T
    have hT'_ord : T'.OrdConnected :=
      ⟨fun _ hu _ hv _ hw ↦ hT.out hu hv ⟨Real.exp_le_exp.mpr hw.1, Real.exp_le_exp.mpr hw.2⟩⟩
    have hT'_nontriv : T'.Nontrivial := by
      obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hT_nontriv
      refine ⟨Real.log t₁, ?_, Real.log t₂, ?_, ?_⟩
      · change Real.exp (Real.log t₁) ∈ T; rwa [Real.exp_log (hT_pos t₁ ht₁)]
      · change Real.exp (Real.log t₂) ∈ T; rwa [Real.exp_log (hT_pos t₂ ht₂)]
      · intro hlog_eq
        apply hne
        rw [← Real.exp_log (hT_pos t₁ ht₁), ← Real.exp_log (hT_pos t₂ ht₂), hlog_eq]
    rcases hsame_sign with ⟨hx_pos, hy_pos⟩ | ⟨hx_neg, hy_neg⟩
    · let I' : Set ℝ := Real.exp ⁻¹' I
      have hI'_ord : I'.OrdConnected :=
        ⟨fun _ hu _ hv _ hw ↦ hI.out hu hv ⟨Real.exp_le_exp.mpr hw.1, Real.exp_le_exp.mpr hw.2⟩⟩
      have hconst := isConstOn_of_add_invariant hI'_ord hT'_ord hT'_nontriv
        (h := fun u ↦ h (Real.exp u))
        (fun u hu s hs ↦ by
          rw [Real.exp_add, mul_comm]
          exact hinv (Real.exp u) hu (Real.exp s) hs)
      have hlogx : Real.log x ∈ I' := by change Real.exp (Real.log x) ∈ I; rwa [Real.exp_log hx_pos]
      have hlogy : Real.log y ∈ I' := by change Real.exp (Real.log y) ∈ I; rwa [Real.exp_log hy_pos]
      have hres := hconst (Real.log x) hlogx (Real.log y) hlogy
      rwa [Real.exp_log hx_pos, Real.exp_log hy_pos] at hres
    · let I' : Set ℝ := (fun u ↦ -Real.exp u) ⁻¹' I
      have hI'_ord : I'.OrdConnected :=
        ⟨fun _ hu _ hv _ hw ↦ hI.out hv hu
          ⟨neg_le_neg (Real.exp_le_exp.mpr hw.2), neg_le_neg (Real.exp_le_exp.mpr hw.1)⟩⟩
      have hconst := isConstOn_of_add_invariant hI'_ord hT'_ord hT'_nontriv
        (h := fun u ↦ h (-Real.exp u))
        (fun u hu s hs ↦ by
          have heq : -Real.exp (u + s) = Real.exp s * (-Real.exp u) := by rw [Real.exp_add]; ring
          rw [heq]
          exact hinv (-Real.exp u) hu (Real.exp s) hs)
      have hlogx : Real.log (-x) ∈ I' := by
        change -Real.exp (Real.log (-x)) ∈ I
        rw [Real.exp_log (neg_pos.mpr hx_neg), neg_neg]; exact hx
      have hlogy : Real.log (-y) ∈ I' := by
        change -Real.exp (Real.log (-y)) ∈ I
        rw [Real.exp_log (neg_pos.mpr hy_neg), neg_neg]; exact hy
      have hres := hconst (Real.log (-x)) hlogx (Real.log (-y)) hlogy
      rwa [Real.exp_log (neg_pos.mpr hx_neg), Real.exp_log (neg_pos.mpr hy_neg),
        neg_neg, neg_neg] at hres
  · intro x hx y hy
    have hx0 := hinv x hx 0 h0T
    have hy0 := hinv y hy 0 h0T
    simp only [zero_mul] at hx0 hy0
    exact hx0.symm.trans hy0

end Papers.arxiv_2509_25227

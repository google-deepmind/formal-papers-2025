module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical $q$-Painlevé Equations of $A_7^{(1)}$-, $A_6^{(1)}$-, and $A_5^{(1)}$-Surface Types

This module formalizes the six canonical $q$-Painlevé equations of $A_7^{(1)}$-, $A_6^{(1)}$-,
and $A_5^{(1)}$-surface types listed in Appendix A (`\label{appendix:qP_list}`, Equations
(A.2)–(A.8)) together with Remark A.2 (the scalar elimination form (A.9) of
$q$-P$_{\mathrm{II}}$) from Nobutaka Nakazono's paper (`arXiv:2503.06013v4`). All results are
proved unconditionally over an arbitrary field `K` under standard Lean axioms.

## Main declarations

- `isQPI_A7`, `isQPI_A7_iff`: $q$-P$_{\mathrm{I}}(A_7^{(1)})$ (Equation (A.2)).
- `isQPI_A6`, `isQPI_A6_iff`: $q$-P$_{\mathrm{I}}(A_6^{(1)})$ (Equation (A.3)).
- `isQPII`, `isQPII_iff`: $q$-P$_{\mathrm{II}}$ (Equation (A.4)).
- `isQPIII_D7`, `isQPIII_D7_iff`: $q$-P$_{\mathrm{III}}^{D_7^{(1)}}$ (Equation (A.5)).
- `isQPIII`, `isQPIII_iff`: $q$-P$_{\mathrm{III}}$ (Equation (A.6)).
- `IsQPIV`, `isQPIV_iff`: $q$-P$_{\mathrm{IV}}$ (Equations (A.7)–(A.8)) with $f g h = t^2$ and
  $c_1 c_2 c_3 = q$.
- `qPII_eliminated_of_isQPII`: Remark A.2 scalar elimination form (A.9) of $q$-P$_{\mathrm{II}}$.

## Source correspondence

- `\label{appendix:qP_list}`, `\label{eqn:appendix_A7_0}`: `isQPI_A7`, `isQPI_A7_iff`
- `\label{eqn:appendix_A6_0}`: `isQPI_A6`, `isQPI_A6_iff`
- `\label{eqn:appendix_A6_1}`: `isQPII`, `isQPII_iff`, `qPII_eliminated_of_isQPII`
- `\label{eqn:appendix_A6_2}`: `isQPIII_D7`, `isQPIII_D7_iff`
- `\label{eqn:appendix_A5_1}`: `isQPIII`, `isQPIII_iff`
- `\label{eqn:appendix_A5_2}`: `IsQPIV`, `isQPIV_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section CanonicalQPainleve

variable {K : Type*} [Field K]

/-- **$q$-P$_{\mathrm{I}}(A_7^{(1)})$** (Equation (A.2)):
$\overline{f} \underline{f} = (f + 1) / (t f^2)$ where $\overline{\cdot} : n \mapsto n + 1$ and
$\underline{\cdot} : n \mapsto n - 1$. -/
def isQPI_A7 (t f : ℤ → K) : Prop :=
  ∀ n : ℤ, f (n + 1) * f (n - 1) = (f n + 1) / (t n * f n ^ 2)

/-- Unfolding lemma for `isQPI_A7`. -/
theorem isQPI_A7_iff (t f : ℤ → K) :
    isQPI_A7 t f ↔ ∀ n : ℤ, f (n + 1) * f (n - 1) = (f n + 1) / (t n * f n ^ 2) :=
  Iff.rfl

/-- **$q$-P$_{\mathrm{I}}(A_6^{(1)})$** (Equation (A.3)):
$\overline{f} \underline{f} = (f + 1) / (t f)$. -/
def isQPI_A6 (t f : ℤ → K) : Prop :=
  ∀ n : ℤ, f (n + 1) * f (n - 1) = (f n + 1) / (t n * f n)

/-- Unfolding lemma for `isQPI_A6`. -/
theorem isQPI_A6_iff (t f : ℤ → K) :
    isQPI_A6 t f ↔ ∀ n : ℤ, f (n + 1) * f (n - 1) = (f n + 1) / (t n * f n) :=
  Iff.rfl

/-- **$q$-P$_{\mathrm{II}}$** (Equation (A.4)):
$\overline{f} f = (\overline{g} + 1) / (t \overline{g})$ and
$\overline{g} g = c_1 (f + 1) / (t f)$. -/
def isQPII (c₁ : K) (t f g : ℤ → K) : Prop :=
  ∀ n : ℤ,
    f (n + 1) * f n = (g (n + 1) + 1) / (t n * g (n + 1)) ∧
      g (n + 1) * g n = (c₁ * (f n + 1)) / (t n * f n)

/-- Unfolding lemma for `isQPII`. -/
theorem isQPII_iff (c₁ : K) (t f g : ℤ → K) :
    isQPII c₁ t f g ↔
      ∀ n : ℤ,
        f (n + 1) * f n = (g (n + 1) + 1) / (t n * g (n + 1)) ∧
          g (n + 1) * g n = (c₁ * (f n + 1)) / (t n * f n) :=
  Iff.rfl

/-- **$q$-P$_{\mathrm{III}}^{D_7^{(1)}}$** (Equation (A.5)):
$\overline{f} f = c_1 (1 + \overline{g}) / \overline{g}^2$ and
$\overline{g} g = (1 + t^{-1} f) / (f (1 + c_1^{-1} f))$. -/
def isQPIII_D7 (c₁ : K) (t f g : ℤ → K) : Prop :=
  ∀ n : ℤ,
    f (n + 1) * f n = (c₁ * (1 + g (n + 1))) / g (n + 1) ^ 2 ∧
      g (n + 1) * g n = (1 + (t n)⁻¹ * f n) / (f n * (1 + c₁⁻¹ * f n))

/-- Unfolding lemma for `isQPIII_D7`. -/
theorem isQPIII_D7_iff (c₁ : K) (t f g : ℤ → K) :
    isQPIII_D7 c₁ t f g ↔
      ∀ n : ℤ,
        f (n + 1) * f n = (c₁ * (1 + g (n + 1))) / g (n + 1) ^ 2 ∧
          g (n + 1) * g n = (1 + (t n)⁻¹ * f n) / (f n * (1 + c₁⁻¹ * f n)) :=
  Iff.rfl

/-- **$q$-P$_{\mathrm{III}}$** (Equation (A.6)):
$\overline{f} f = c_1 (1 + c_2 t \overline{g}) / (\overline{g} (c_2 t + \overline{g}))$ and
$\overline{g} g = c_1 (1 + t f) / (f (t + f))$. -/
def isQPIII (c₁ c₂ : K) (t f g : ℤ → K) : Prop :=
  ∀ n : ℤ,
    f (n + 1) * f n =
        (c₁ * (1 + c₂ * t n * g (n + 1))) / (g (n + 1) * (c₂ * t n + g (n + 1))) ∧
      g (n + 1) * g n = (c₁ * (1 + t n * f n)) / (f n * (t n + f n))

/-- Unfolding lemma for `isQPIII`. -/
theorem isQPIII_iff (c₁ c₂ : K) (t f g : ℤ → K) :
    isQPIII c₁ c₂ t f g ↔
      ∀ n : ℤ,
        f (n + 1) * f n =
            (c₁ * (1 + c₂ * t n * g (n + 1))) / (g (n + 1) * (c₂ * t n + g (n + 1))) ∧
          g (n + 1) * g n = (c₁ * (1 + t n * f n)) / (f n * (t n + f n)) :=
  Iff.rfl

/-- **$q$-P$_{\mathrm{IV}}$** (Equation (A.7)) together with the algebraic constraints
$f g h = t^2$ and $c_1 c_2 c_3 = q$ (Equation (A.8)). -/
structure IsQPIV (q c₁ c₂ c₃ : K) (t f g h : ℤ → K) : Prop where
  paramRel : c₁ * c₂ * c₃ = q
  varRel : ∀ n : ℤ, f n * g n * h n = t n ^ 2
  eqF : ∀ n : ℤ,
    f (n + 1) / g n =
      (c₁ * c₂ * (1 + c₃ * h n * (c₁ * f n + 1))) / (1 + c₁ * f n * (c₂ * g n + 1))
  eqG : ∀ n : ℤ,
    g (n + 1) / h n =
      (c₂ * c₃ * (1 + c₁ * f n * (c₂ * g n + 1))) / (1 + c₂ * g n * (c₃ * h n + 1))
  eqH : ∀ n : ℤ,
    h (n + 1) / f n =
      (c₃ * c₁ * (1 + c₂ * g n * (c₃ * h n + 1))) / (1 + c₃ * h n * (c₁ * f n + 1))

/-- Unfolding lemma for `IsQPIV`. -/
theorem isQPIV_iff (q c₁ c₂ c₃ : K) (t f g h : ℤ → K) :
    IsQPIV q c₁ c₂ c₃ t f g h ↔
      c₁ * c₂ * c₃ = q ∧
        (∀ n : ℤ, f n * g n * h n = t n ^ 2) ∧
        (∀ n : ℤ,
          f (n + 1) / g n =
            (c₁ * c₂ * (1 + c₃ * h n * (c₁ * f n + 1))) /
              (1 + c₁ * f n * (c₂ * g n + 1))) ∧
        (∀ n : ℤ,
          g (n + 1) / h n =
            (c₂ * c₃ * (1 + c₁ * f n * (c₂ * g n + 1))) /
              (1 + c₂ * g n * (c₃ * h n + 1))) ∧
        (∀ n : ℤ,
          h (n + 1) / f n =
            (c₃ * c₁ * (1 + c₂ * g n * (c₃ * h n + 1))) /
              (1 + c₃ * h n * (c₁ * f n + 1))) :=
  ⟨fun H ↦ ⟨H.paramRel, H.varRel, H.eqF, H.eqG, H.eqH⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- **Remark A.2** (Equation (A.9)): eliminating $g$ from $q$-P$_{\mathrm{II}}$ with
$t_{n} = q t_{n-1}$ yields $(\overline{f} f - 1 / t)(\underline{f} f - q / t) =
(q f) / (c_1 t (f + 1))$. -/
theorem qPII_eliminated_of_isQPII {q c₁ : K} (hq : q ≠ 0) (hc₁ : c₁ ≠ 0)
    {t f g : ℤ → K} (ht_step : ∀ n : ℤ, t n = q * t (n - 1))
    (ht : ∀ n : ℤ, t n ≠ 0) (hf : ∀ n : ℤ, f n ≠ 0) (hf1 : ∀ n : ℤ, f n + 1 ≠ 0)
    (hg : ∀ n : ℤ, g n ≠ 0) (hsys : isQPII c₁ t f g) (n : ℤ) :
    (f (n + 1) * f n - 1 / t n) * (f (n - 1) * f n - q / t n) =
      (q * f n) / (c₁ * t n * (f n + 1)) := by
  have h1 := ((isQPII_iff c₁ t f g).mp hsys n).1
  have h2 := ((isQPII_iff c₁ t f g).mp hsys (n - 1)).1
  have h3 := ((isQPII_iff c₁ t f g).mp hsys n).2
  have hidx : n - 1 + 1 = n := sub_add_cancel n 1
  rw [hidx] at h2
  have htn := ht n
  have htn1 := ht (n - 1)
  have hfn := hf n
  have hfn1 := hf1 n
  have hgn := hg n
  have hgn1 := hg (n + 1)
  have hstep := ht_step n
  have hf_fwd : f (n + 1) * f n - 1 / t n = 1 / (t n * g (n + 1)) := by
    rw [h1]
    field_simp [htn, hgn1]
    ring
  have hf_bwd : f (n - 1) * f n - q / t n = q / (t n * g n) := by
    rw [mul_comm (f (n - 1)), h2, hstep]
    field_simp [hq, htn1, hgn]
    ring
  rw [hf_fwd, hf_bwd]
  have h3' : g (n + 1) * g n * (t n * f n) = c₁ * (f n + 1) :=
    (eq_div_iff (mul_ne_zero htn hfn)).mp h3
  field_simp [hq, hc₁, htn, hfn, hfn1, hgn, hgn1]
  linear_combination -h3'

end CanonicalQPainleve

end Papers.arxiv_2503_06013

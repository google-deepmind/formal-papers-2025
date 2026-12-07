module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.FrechetCase
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Data.EReal.Operations

/-!
# Section 5, Example 1: Positive-Part Asymmetric Norm on $\ell^2(\mathbb{N}, \mathbb{R})$

Formalizes Section 5, Example 1 (`document.tex:844-935`) of Jan Fischer and Jobst Ziebell,
*Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*,
`arXiv:2504.00675v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_00675.l2PosAsymmetricNorm`: the positive-part asymmetric norm
  $p(x) = \sqrt{\sum_{n=0}^{\infty} \max(0, x_n)^2}$ on $\ell^2(\mathbb{N}, \mathbb{R})$.
- `Papers.arxiv_2504_00675.l2PosAsymmetricNorm_apply` and
  `Papers.arxiv_2504_00675.l2NegAsymmetricNorm_apply`: coordinatewise series formulas for $p$
  and its conjugate $\bar{p}(x) = p(-x)$.
- `Papers.arxiv_2504_00675.l2NegNormSq`,
  `Papers.arxiv_2504_00675.isProperFunc_l2NegNormSq`, and
  `Papers.arxiv_2504_00675.isConvexFunc_l2NegNormSq`: the squared conjugate asymmetric norm
  $f(x) = \bar{p}(x)^2$ and proofs of its properness and convexity.
- `Papers.arxiv_2504_00675.l2NonposSubcone`,
  `Papers.arxiv_2504_00675.l2ConjDualRep`,
  `Papers.arxiv_2504_00675.l2ConjDualEquiv`,
  `Papers.arxiv_2504_00675.l2ConjDualNorm_eq`, and
  `Papers.arxiv_2504_00675.mem_l2ConjDual_iff_exists_nonpos`: identification of the conjugate
  dual cone $\bar{X}^*$ with the closed nonpositive cone
  $\{y \in \ell^2(\mathbb{N}, \mathbb{R}) : \forall n,\ y_n \le 0\}$ under the $\ell^2$ inner
  product, and equality of the dual cone norm $\|\cdot\|_{\bar{X}^*}$ with $\bar{p}$.
- `Papers.arxiv_2504_00675.l2ConjDual_not_strict_neg_zero`,
  `Papers.arxiv_2504_00675.l2ConjDual_not_strict_neg_basis`, and
  `Papers.arxiv_2504_00675.l2ConjDual_ne_strict_neg_cone`: counterexamples showing that
  strict coordinatewise negativity $y_n < 0$ fails for both $0 \in \bar{X}^*$ and the nonzero
  basis functional $-e_0 \in \bar{X}^*$, and full negation of the strict-negativity claim.
- `Papers.arxiv_2504_00675.fenchelConj_l2NegNormSq`: explicit Fenchel conjugate formula
  $f^*(\varphi) = \bar{p}(y)^2 / 4$.
- `Papers.arxiv_2504_00675.l2Example_tilted_min_value`,
  `Papers.arxiv_2504_00675.l2Example_tilted_sub_min_ge`, and
  `Papers.arxiv_2504_00675.l2Example_frechetCondII`: attainment of the minimum of
  $g(x) = f(x) - \varphi(x)$ at $x_0 = \frac{1}{2} y$, quadratic growth bound
  $g(x) - g(x_0) \ge \bar{p}(x - x_0)^2$, and verification of condition `(ii)` of Theorem
  `thm:FrechetCase`.
- `Papers.arxiv_2504_00675.l2Example_frechetCondI`,
  `Papers.arxiv_2504_00675.l2NegNormSq_lowerSemicontinuousAt`, and
- `Papers.arxiv_2504_00675.fenchelConj_l2NegNormSq_hasRightFrechetDerivAt` and
  `Papers.arxiv_2504_00675.frechetCase_nonvacuity_l2`: deduction of condition `(i)`,
  $\tau_p$-lower semicontinuity of $f$ at $x_0 = \frac{1}{2} y$, right Fréchet
  differentiability of $f^*$ at every $\varphi \in \bar{X}^*$ with derivative
  $\psi \mapsto \psi(x_0)$, and joint-hypothesis non-vacuity witness at $\varphi = -e_0$.

## Source correspondence

Corresponds to Section 5, Example 1 (`document.tex:844-935`) of `arXiv:2504.00675v2`:

- Definition of $p$ and $f = \bar{p}^2$ (`document.tex:845-857`):
  `Papers.arxiv_2504_00675.l2PosAsymmetricNorm`,
  `Papers.arxiv_2504_00675.l2NegNormSq`,
  `Papers.arxiv_2504_00675.isProperFunc_l2NegNormSq`,
  `Papers.arxiv_2504_00675.isConvexFunc_l2NegNormSq`.
- Conjugate dual cone $\bar{X}^*$ and dual cone norm $\|\cdot\|_{\bar{X}^*} = \bar{p}$
  (`document.tex:858-871`):
  `Papers.arxiv_2504_00675.l2NonposSubcone`,
  `Papers.arxiv_2504_00675.l2ConjDualRep`,
  `Papers.arxiv_2504_00675.l2ConjDualEquiv`,
  `Papers.arxiv_2504_00675.l2ConjDualNorm_eq`,
  `Papers.arxiv_2504_00675.mem_l2ConjDual_iff_exists_nonpos`.
- Conjugate formula $f^*(y) = \bar{p}(y)^2 / 4$ (`document.tex:872-888`):
  `Papers.arxiv_2504_00675.fenchelConj_l2NegNormSq`.
- Minimizer $y / 2$, quadratic lower bound, and condition `(ii)` (`document.tex:890-932`):
  `Papers.arxiv_2504_00675.l2Example_tilted_min_value`,
  `Papers.arxiv_2504_00675.l2Example_tilted_sub_min_ge`,
  `Papers.arxiv_2504_00675.l2Example_frechetCondII`.
- Application of Theorem `thm:FrechetCase` `(ii) ⇒ (i)` (`document.tex:933-934`):
  `Papers.arxiv_2504_00675.l2Example_frechetCondI`,
  `Papers.arxiv_2504_00675.l2NegNormSq_lowerSemicontinuousAt`,
  `Papers.arxiv_2504_00675.fenchelConj_l2NegNormSq_hasRightFrechetDerivAt`,
  `Papers.arxiv_2504_00675.frechetCase_nonvacuity_l2`.

## Formalization notes

- At `document.tex:860-868`, the paper writes
  $\bar{X}^* = \{x \in l^2 \mid \forall n \in \mathbb{N} : x_n < 0\}$ with strict inequality
  $x_n < 0$. The conjugate dual cone is in fact the closed nonpositive cone
  $\{y \in \ell^2(\mathbb{N}, \mathbb{R}) \mid \forall n \in \mathbb{N} : y_n \le 0\}$: both
  $y = 0$ (`l2ConjDual_not_strict_neg_zero`) and $y = -e_0$ (`l2ConjDual_not_strict_neg_basis`)
  define elements of $\bar{X}^*$ via $\langle y, \cdot \rangle$ while failing $\forall n,\ y_n < 0$,
  and `l2ConjDual_ne_strict_neg_cone` disproves the strict-negativity characterization directly.
-/

public section

noncomputable section

open Filter Metric PaperLib.Metric Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2504_00675

section PosPartAsymmetricNorm

private def posPartL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ max 0 (x n), (lp.memℓp x).mono' fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (x n))]
    exact max_le (abs_nonneg _) (le_abs_self _)⟩

private lemma posPartL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    posPartL2 x n = max 0 (x n) := rfl

private lemma summable_max_zero_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun n : ℕ ↦ max 0 (x n) ^ 2 := by
  have hmem : Memℓp (posPartL2 x) 2 := lp.memℓp (posPartL2 x)
  have hsum := hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [posPartL2_apply, Real.norm_eq_abs, sq_abs] using hsum

private lemma eq_zero_of_tsum_max_zero_sq_eq_zero {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : ∑' n : ℕ, max 0 (x n) ^ 2 = 0) (n : ℕ) :
    max 0 (x n) ^ 2 = 0 := by
  by_contra! hne
  have hpos : 0 < max 0 (x n) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
  have hle : max 0 (x n) ^ 2 ≤ ∑' k : ℕ, max 0 (x k) ^ 2 :=
    (summable_max_zero_sq x).le_tsum n (fun _ _ ↦ sq_nonneg _)
  linarith

private lemma norm_posPartL2_eq_sqrt (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖posPartL2 x‖ = √(∑' n : ℕ, max 0 (x n) ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, Real.sqrt_eq_rpow]
  norm_num [posPartL2_apply, Real.norm_eq_abs, sq_abs]

/-- The positive-part asymmetric norm $p(x) = \sqrt{\sum_{n=0}^{\infty} \max(0, x_n)^2}$ on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
@[expose] def l2PosAsymmetricNorm : AsymmetricNorm (lp (fun _ : ℕ ↦ ℝ) 2) where
  toFun x := √(∑' n : ℕ, max 0 (x n) ^ 2)
  nonneg' _ := Real.sqrt_nonneg _
  eq_zero_of_eq_zero' x hx hnx := by
    have hs1 : ∑' n : ℕ, max 0 (x n) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hx
    have hs2 : ∑' n : ℕ, max 0 ((-x) n) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hnx
    ext n
    have hxn_le : x n ≤ 0 :=
      max_eq_left_iff.mp (sq_eq_zero_iff.mp (eq_zero_of_tsum_max_zero_sq_eq_zero hs1 n))
    have hnxn_le : -x n ≤ 0 :=
      max_eq_left_iff.mp (sq_eq_zero_iff.mp (eq_zero_of_tsum_max_zero_sq_eq_zero hs2 n))
    change x n = (0 : lp (fun _ : ℕ ↦ ℝ) 2) n
    have hzero : (0 : lp (fun _ : ℕ ↦ ℝ) 2) n = 0 := rfl
    linarith
  smul_nonneg' r hr x := by
    have hterm : ∀ n : ℕ, max 0 ((r • x) n) ^ 2 = r ^ 2 * max 0 (x n) ^ 2 := by
      intro n
      have hcoord : (r • x) n = r * x n := rfl
      rw [hcoord]
      rcases le_total (x n) 0 with h | h
      · rw [max_eq_left h, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr h),
          zero_pow two_ne_zero, mul_zero]
      · rw [max_eq_right h, max_eq_right (mul_nonneg hr h), mul_pow]
    simp_rw [hterm, tsum_mul_left]
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  add_le' x y := by
    rw [← norm_posPartL2_eq_sqrt, ← norm_posPartL2_eq_sqrt, ← norm_posPartL2_eq_sqrt]
    have hmono : ‖posPartL2 (x + y)‖ ≤ ‖posPartL2 x + posPartL2 y‖ := by
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      have h1 : posPartL2 (x + y) n = max 0 (x n + y n) := rfl
      have h2 : (posPartL2 x + posPartL2 y) n = max 0 (x n) + max 0 (y n) := rfl
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
        abs_of_nonneg (le_max_left 0 (x n + y n)),
        abs_of_nonneg (add_nonneg (le_max_left 0 (x n)) (le_max_left 0 (y n)))]
      exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact hmono.trans (norm_add_le _ _)

@[simp]
lemma l2PosAsymmetricNorm_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2PosAsymmetricNorm x = √(∑' n : ℕ, max 0 (x n) ^ 2) := rfl

@[simp]
lemma l2NegAsymmetricNorm_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2PosAsymmetricNorm.conj x = √(∑' n : ℕ, max 0 (-x n) ^ 2) := rfl

private lemma l2NegAsymmetricNorm_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2PosAsymmetricNorm.conj x ^ 2 = ∑' n : ℕ, max 0 (-x n) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

private lemma l2NegAsymmetricNorm_le_norm (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2PosAsymmetricNorm.conj x ≤ ‖x‖ := by
  calc l2PosAsymmetricNorm.conj x
      = √(∑' n : ℕ, max 0 ((-x) n) ^ 2) := rfl
    _ = ‖posPartL2 (-x)‖ := (norm_posPartL2_eq_sqrt (-x)).symm
    _ ≤ ‖-x‖ := by
        refine lp.norm_mono (by norm_num) fun n ↦ ?_
        have h1 : posPartL2 (-x) n = max 0 ((-x) n) := rfl
        rw [Real.norm_eq_abs, h1, abs_of_nonneg (le_max_left 0 ((-x) n))]
        exact max_le (abs_nonneg _) (le_abs_self _)
    _ = ‖x‖ := norm_neg x

private lemma norm_sq_eq_tsum_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp x
  norm_num [Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma l2NegAsymmetricNorm_eq_norm_of_nonpos {y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hy : ∀ n : ℕ, y n ≤ 0) :
    l2PosAsymmetricNorm.conj y = ‖y‖ := by
  have hsq : l2PosAsymmetricNorm.conj y ^ 2 = ‖y‖ ^ 2 := by
    rw [l2NegAsymmetricNorm_sq, norm_sq_eq_tsum_sq]
    refine tsum_congr fun n ↦ ?_
    rw [max_eq_right (neg_nonneg.mpr (hy n)), neg_sq]
  nlinarith [l2PosAsymmetricNorm.conj.nonneg y, norm_nonneg y]

end PosPartAsymmetricNorm

section QuadraticFunctional

/-- The squared conjugate asymmetric norm $f(x) = \bar{p}(x)^2$ on $\ell^2(\mathbb{N}, \mathbb{R})$,
valued in $\overline{\mathbb{R}}$. -/
@[expose] def l2NegNormSq (x : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  ((l2PosAsymmetricNorm.conj x ^ 2 : ℝ) : EReal)

@[simp]
lemma l2NegNormSq_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2NegNormSq x = ((l2PosAsymmetricNorm.conj x ^ 2 : ℝ) : EReal) := rfl

/-- The functional $f(x) = \bar{p}(x)^2$ is proper on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isProperFunc_l2NegNormSq : IsProperFunc l2NegNormSq :=
  isProperFunc_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- The functional $f(x) = \bar{p}(x)^2$ is convex on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isConvexFunc_l2NegNormSq : IsConvexFunc l2NegNormSq := by
  rw [isConvexFunc_iff]
  rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, l2NegNormSq_apply, EReal.coe_le_coe_iff] at hx₁ hx₂
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    NNReal.smul_def, smul_eq_mul, l2NegNormSq_apply, EReal.coe_le_coe_iff]
  have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
  set pConj := l2PosAsymmetricNorm.conj
  have h1 : 0 ≤ pConj ((a : ℝ) • x₁ + (b : ℝ) • x₂) := pConj.nonneg _
  have h2 : pConj ((a : ℝ) • x₁ + (b : ℝ) • x₂) ≤ (a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂ := by
    calc pConj ((a : ℝ) • x₁ + (b : ℝ) • x₂)
        ≤ pConj ((a : ℝ) • x₁) + pConj ((b : ℝ) • x₂) := pConj.map_add_le _ _
      _ = (a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂ := by
        rw [pConj.map_smul_of_nonneg a.coe_nonneg, pConj.map_smul_of_nonneg b.coe_nonneg]
  have hsq1 : pConj ((a : ℝ) • x₁ + (b : ℝ) • x₂) ^ 2 ≤
      ((a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂) ^ 2 := by
    nlinarith
  have hsq2 : ((a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂) ^ 2 ≤
      (a : ℝ) * pConj x₁ ^ 2 + (b : ℝ) * pConj x₂ ^ 2 := by
    have hid : (a : ℝ) * pConj x₁ ^ 2 + (b : ℝ) * pConj x₂ ^ 2 -
        ((a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂) ^ 2 =
        (a : ℝ) * (b : ℝ) * (pConj x₁ - pConj x₂) ^ 2 := by
      have h1a : 1 - (a : ℝ) = (b : ℝ) := by linarith
      have h1b : 1 - (b : ℝ) = (a : ℝ) := by linarith
      calc (a : ℝ) * pConj x₁ ^ 2 + (b : ℝ) * pConj x₂ ^ 2 -
            ((a : ℝ) * pConj x₁ + (b : ℝ) * pConj x₂) ^ 2
          = (a : ℝ) * (1 - (a : ℝ)) * pConj x₁ ^ 2 + (b : ℝ) * (1 - (b : ℝ)) * pConj x₂ ^ 2 -
              2 * (a : ℝ) * (b : ℝ) * pConj x₁ * pConj x₂ := by ring
        _ = (a : ℝ) * (b : ℝ) * pConj x₁ ^ 2 + (b : ℝ) * (a : ℝ) * pConj x₂ ^ 2 -
              2 * (a : ℝ) * (b : ℝ) * pConj x₁ * pConj x₂ := by rw [h1a, h1b]
        _ = (a : ℝ) * (b : ℝ) * (pConj x₁ - pConj x₂) ^ 2 := by ring
    have hnonneg : 0 ≤ (a : ℝ) * (b : ℝ) * (pConj x₁ - pConj x₂) ^ 2 :=
      mul_nonneg (mul_nonneg a.coe_nonneg b.coe_nonneg) (sq_nonneg _)
    linarith
  have hlin : (a : ℝ) * pConj x₁ ^ 2 + (b : ℝ) * pConj x₂ ^ 2 ≤ (a : ℝ) * t₁ + (b : ℝ) * t₂ := by
    nlinarith [a.coe_nonneg, b.coe_nonneg]
  linarith

end QuadraticFunctional

section ConjugateDualCone

/-- The closed nonpositive cone $\{y \in \ell^2(\mathbb{N}, \mathbb{R}) : \forall n,\ y_n \le 0\}$,
which represents $\bar{X}^* = \mathrm{DualCone}(\bar{p})$ under the $\ell^2$ inner product. -/
@[expose] def l2NonposSubcone : Type _ :=
  {y : lp (fun _ : ℕ ↦ ℝ) 2 // ∀ n : ℕ, y n ≤ 0}

instance : CoeOut l2NonposSubcone (lp (fun _ : ℕ ↦ ℝ) 2) where
  coe y := y.1

@[ext]
theorem l2NonposSubcone.ext ⦃y₁ y₂ : l2NonposSubcone⦄
    (h : (y₁ : lp (fun _ : ℕ ↦ ℝ) 2) = y₂) : y₁ = y₂ :=
  Subtype.ext h

instance : Zero l2NonposSubcone where
  zero := ⟨0, fun n ↦ by simp⟩

instance : Add l2NonposSubcone where
  add y₁ y₂ := ⟨y₁.1 + y₂.1, fun n ↦ add_nonpos (y₁.2 n) (y₂.2 n)⟩

instance : AddCommMonoid l2NonposSubcone where
  nsmul := nsmulRec
  add_assoc a b c := l2NonposSubcone.ext (add_assoc a.1 b.1 c.1)
  zero_add a := l2NonposSubcone.ext (zero_add a.1)
  add_zero a := l2NonposSubcone.ext (add_zero a.1)
  add_comm a b := l2NonposSubcone.ext (add_comm a.1 b.1)

instance : SMul ℝ≥0 l2NonposSubcone where
  smul r y := ⟨(r : ℝ) • y.1, fun n ↦
    mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg (y.2 n)⟩

instance : Module ℝ≥0 l2NonposSubcone where
  one_smul y := l2NonposSubcone.ext (one_smul ℝ y.1)
  mul_smul r s y := l2NonposSubcone.ext (mul_smul (r : ℝ) (s : ℝ) y.1)
  smul_zero r := l2NonposSubcone.ext (smul_zero (r : ℝ))
  smul_add r y₁ y₂ := l2NonposSubcone.ext (smul_add (r : ℝ) y₁.1 y₂.1)
  add_smul r s y := l2NonposSubcone.ext (add_smul (r : ℝ) (s : ℝ) y.1)
  zero_smul y := l2NonposSubcone.ext (zero_smul ℝ y.1)

/-- Cauchy–Schwarz upper bound for coordinatewise nonpositive sequences: if $y_n \le 0$ for
all $n \in \mathbb{N}$, then $\langle y, x \rangle_{\mathbb{R}} \le \bar{p}(y)\bar{p}(x)$. -/
theorem inner_le_conj_mul_conj_of_nonpos {y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hy : ∀ n : ℕ, y n ≤ 0) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪y, x⟫_ℝ ≤ l2PosAsymmetricNorm.conj y * l2PosAsymmetricNorm.conj x := by
  have h1 : ⟪y, x⟫_ℝ ≤ ⟪posPartL2 (-y), posPartL2 (-x)⟫_ℝ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp.summable_inner y x)
      (lp.summable_inner (posPartL2 (-y)) (posPartL2 (-x)))
    simp only [RCLike.inner_apply, conj_trivial, posPartL2_apply, lp.coeFn_neg, Pi.neg_apply]
    have hyn : max 0 (-y n) = -y n := max_eq_right (neg_nonneg.mpr (hy n))
    have hxn : -x n ≤ max 0 (-x n) := le_max_right 0 (-x n)
    rw [hyn]
    nlinarith [hy n]
  have h2 : ⟪posPartL2 (-y), posPartL2 (-x)⟫_ℝ ≤ ‖posPartL2 (-y)‖ * ‖posPartL2 (-x)‖ :=
    real_inner_le_norm _ _
  have h3 : ‖posPartL2 (-y)‖ = l2PosAsymmetricNorm.conj y := by
    rw [norm_posPartL2_eq_sqrt, l2NegAsymmetricNorm_apply]
    rfl
  have h4 : ‖posPartL2 (-x)‖ = l2PosAsymmetricNorm.conj x := by
    rw [norm_posPartL2_eq_sqrt, l2NegAsymmetricNorm_apply]
    rfl
  rw [h3, h4] at h2
  exact h1.trans h2

/-- Construction of an element of $\mathrm{DualCone}(\bar{p})$ from a coordinatewise nonpositive
sequence $y \in \ell^2(\mathbb{N}, \mathbb{R})$ via the $\ell^2$ inner product
$x \mapsto \langle y, x \rangle_{\mathbb{R}}$. -/
@[expose] def l2NonposToDualCone {y : lp (fun _ : ℕ ↦ ℝ) 2} (hy : ∀ n : ℕ, y n ≤ 0) :
    AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj where
  toLinearMap := innerSL ℝ y |>.toLinearMap
  bounded' := ⟨l2PosAsymmetricNorm.conj y, l2PosAsymmetricNorm.conj.nonneg y,
    inner_le_conj_mul_conj_of_nonpos hy⟩

@[simp]
lemma l2NonposToDualCone_apply {y : lp (fun _ : ℕ ↦ ℝ) 2} (hy : ∀ n : ℕ, y n ≤ 0)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2NonposToDualCone hy x = ⟪y, x⟫_ℝ := rfl

private lemma abs_apply_le_dualConeNorm_mul_norm
    (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    |φ x| ≤ l2PosAsymmetricNorm.conj.dualConeNorm φ * ‖x‖ := by
  set C : ℝ := l2PosAsymmetricNorm.conj.dualConeNorm φ
  have hC : 0 ≤ C := (l2PosAsymmetricNorm.conj.dualConeNorm).nonneg φ
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg : -φ x ≤ C * ‖x‖ := by
      calc -φ x = φ (-x) := (φ.map_neg x).symm
        _ ≤ C * l2PosAsymmetricNorm.conj (-x) :=
            l2PosAsymmetricNorm.conj.apply_le_dualConeNorm_mul φ (-x)
        _ ≤ C * ‖-x‖ := mul_le_mul_of_nonneg_left (l2NegAsymmetricNorm_le_norm (-x)) hC
        _ = C * ‖x‖ := by rw [norm_neg]
    linarith
  · calc φ x ≤ C * l2PosAsymmetricNorm.conj x :=
          l2PosAsymmetricNorm.conj.apply_le_dualConeNorm_mul φ x
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (l2NegAsymmetricNorm_le_norm x) hC

/-- The Riesz representative $y \in \ell^2(\mathbb{N}, \mathbb{R})$ of a functional
$\varphi \in \mathrm{DualCone}(\bar{p})$, satisfying
$\varphi(x) = \langle y, x \rangle_{\mathbb{R}}$ for all $x \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
@[expose] def l2ConjDualRep (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm
    (φ.toLinearMap.mkContinuous (l2PosAsymmetricNorm.conj.dualConeNorm φ) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_dualConeNorm_mul_norm φ x)

/-- Every Riesz representative $y = \mathrm{l2ConjDualRep}(\varphi)$ of
$\varphi \in \mathrm{DualCone}(\bar{p})$ satisfies $\varphi(x) = \langle y, x \rangle_{\mathbb{R}}$.
-/
theorem l2ConjDualRep_inner (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪l2ConjDualRep φ, x⟫_ℝ = φ x :=
  InnerProductSpace.toDual_symm_apply

/-- Every Riesz representative $y = \mathrm{l2ConjDualRep}(\varphi)$ of
$\varphi \in \mathrm{DualCone}(\bar{p})$ satisfies $y_n \le 0$ for all $n \in \mathbb{N}$. -/
theorem l2ConjDualRep_nonpos (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) (n : ℕ) :
    l2ConjDualRep φ n ≤ 0 := by
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n 1
  have he_inner : l2ConjDualRep φ n = φ e := by
    have h := l2ConjDualRep_inner φ e
    rw [lp.inner_single_right] at h
    simpa [RCLike.inner_apply] using h
  have he_conj : l2PosAsymmetricNorm.conj e = 0 := by
    rw [l2NegAsymmetricNorm_apply, Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)]
    have hzero : ∀ k : ℕ, max 0 (-e k) ^ 2 = 0 := by
      intro k
      by_cases hk : k = n
      · subst hk
        have hself : e k = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 k 1
        rw [hself]
        norm_num
      · have hne : e k = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 n 1 hk
        rw [hne]
        norm_num
    simp_rw [hzero, tsum_zero]
  obtain ⟨C, _, hC⟩ := φ.bounded
  rw [he_inner]
  calc φ e ≤ C * l2PosAsymmetricNorm.conj e := hC e
    _ = 0 := by rw [he_conj, mul_zero]

/-- The canonical $\mathbb{R}_{\ge 0}$-linear isomorphism between
$\bar{X}^* = \mathrm{DualCone}(\bar{p})$ and the closed nonpositive cone
$\{y \in \ell^2(\mathbb{N}, \mathbb{R}) : \forall n,\ y_n \le 0\}$. -/
@[expose] def l2ConjDualEquiv :
    AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj ≃ₗ[ℝ≥0] l2NonposSubcone where
  toFun φ := ⟨l2ConjDualRep φ, l2ConjDualRep_nonpos φ⟩
  map_add' φ ψ := by
    apply l2NonposSubcone.ext
    apply ext_inner_right ℝ
    intro x
    change ⟪l2ConjDualRep (φ + ψ), x⟫_ℝ = ⟪l2ConjDualRep φ + l2ConjDualRep ψ, x⟫_ℝ
    rw [l2ConjDualRep_inner, AsymmetricNorm.DualCone.add_apply,
      inner_add_left, l2ConjDualRep_inner, l2ConjDualRep_inner]
  map_smul' r φ := by
    apply l2NonposSubcone.ext
    apply ext_inner_right ℝ
    intro x
    change ⟪l2ConjDualRep (r • φ), x⟫_ℝ = ⟪(r : ℝ) • l2ConjDualRep φ, x⟫_ℝ
    rw [l2ConjDualRep_inner, AsymmetricNorm.DualCone.smul_apply,
      inner_smul_left, RCLike.conj_to_real, l2ConjDualRep_inner]
  invFun y := l2NonposToDualCone y.2
  left_inv φ := by
    ext x
    exact l2ConjDualRep_inner φ x
  right_inv y := by
    apply l2NonposSubcone.ext
    apply ext_inner_right ℝ
    intro x
    rw [l2ConjDualRep_inner]
    rfl

@[simp]
lemma l2ConjDualEquiv_apply_coe (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    ((l2ConjDualEquiv φ : l2NonposSubcone) : lp (fun _ : ℕ ↦ ℝ) 2) = l2ConjDualRep φ := rfl

@[simp]
lemma l2ConjDualEquiv_symm_apply (y : l2NonposSubcone) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (l2ConjDualEquiv.symm y) x = ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), x⟫_ℝ := rfl

/-- Exact dual cone norm identity (`document.tex:871`): the conjugate dual cone norm
$\|\varphi\|_{\bar{X}^*}$ equals $\bar{p}(y)$ for $y = \mathrm{l2ConjDualRep}(\varphi)$. -/
theorem l2ConjDualNorm_eq (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    l2PosAsymmetricNorm.conj.dualConeNorm φ = l2PosAsymmetricNorm.conj (l2ConjDualRep φ) := by
  set y : lp (fun _ : ℕ ↦ ℝ) 2 := l2ConjDualRep φ
  have hy : ∀ n : ℕ, y n ≤ 0 := l2ConjDualRep_nonpos φ
  have hle : l2PosAsymmetricNorm.conj.dualConeNorm φ ≤ l2PosAsymmetricNorm.conj y := by
    refine l2PosAsymmetricNorm.conj.dualConeNorm_le_of_forall_le φ
      (l2PosAsymmetricNorm.conj.nonneg y) fun x ↦ ?_
    rw [← l2ConjDualRep_inner φ x]
    exact inner_le_conj_mul_conj_of_nonpos hy x
  have hynorm : l2PosAsymmetricNorm.conj y = ‖y‖ := l2NegAsymmetricNorm_eq_norm_of_nonpos hy
  have hge : l2PosAsymmetricNorm.conj y ≤ l2PosAsymmetricNorm.conj.dualConeNorm φ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
    · rw [hynorm, ← h0]
      exact (l2PosAsymmetricNorm.conj.dualConeNorm).nonneg φ
    · have hpair : ‖y‖ ^ 2 ≤ l2PosAsymmetricNorm.conj.dualConeNorm φ * ‖y‖ := by
        calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
          _ = φ y := l2ConjDualRep_inner φ y
          _ ≤ l2PosAsymmetricNorm.conj.dualConeNorm φ * l2PosAsymmetricNorm.conj y :=
              l2PosAsymmetricNorm.conj.apply_le_dualConeNorm_mul φ y
          _ = l2PosAsymmetricNorm.conj.dualConeNorm φ * ‖y‖ := by rw [hynorm]
      rw [hynorm]
      nlinarith
  exact le_antisymm hle hge

/-- A linear functional $\varphi : \ell^2(\mathbb{N}, \mathbb{R}) \to_{\mathbb{R}} \mathbb{R}$
belongs to $\bar{X}^* = \mathrm{DualCone}(\bar{p})$ if and only if it is represented by the
inner product against a coordinatewise nonpositive sequence
$y \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem mem_l2ConjDual_iff_exists_nonpos
    (φ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, φ x ≤ C * l2PosAsymmetricNorm.conj x) ↔
      ∃ y : lp (fun _ : ℕ ↦ ℝ) 2, (∀ n : ℕ, y n ≤ 0) ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, φ x = ⟪y, x⟫_ℝ := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨y, hy, hrep⟩ ↦ ?_⟩
  · let ψ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj := ⟨φ, hbdd⟩
    exact ⟨l2ConjDualRep ψ, l2ConjDualRep_nonpos ψ, fun x ↦ (l2ConjDualRep_inner ψ x).symm⟩
  · refine ⟨l2PosAsymmetricNorm.conj y, l2PosAsymmetricNorm.conj.nonneg y, fun x ↦ ?_⟩
    rw [hrep x]
    exact inner_le_conj_mul_conj_of_nonpos hy x

/-- **Counterexample (zero functional)**: the zero functional belongs to $\bar{X}^*$,
with Riesz representative $y = 0 \in \ell^2(\mathbb{N}, \mathbb{R})$ satisfying $y_n \le 0$ for all
$n$ but failing the strict inequality $\forall n,\ y_n < 0$ written at `document.tex:866`. -/
theorem l2ConjDual_not_strict_neg_zero :
    ∃ (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) (y : lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, φ x = ⟪y, x⟫_ℝ) ∧
      (∀ n : ℕ, y n ≤ 0) ∧
      ¬ (∀ n : ℕ, y n < 0) :=
  ⟨0, 0, fun _ ↦ by simp, fun n ↦ by simp, fun h ↦ by simpa using h 0⟩

/-- **Counterexample (nonzero functional)**: $y = -e_0 \in \ell^2(\mathbb{N}, \mathbb{R})$
is nonzero and defines an element of $\bar{X}^*$ via $\langle y, \cdot \rangle_{\mathbb{R}}$,
yet $y_1 = 0 \not< 0$, refuting the strict inequality at `document.tex:866` even away from $0$. -/
theorem l2ConjDual_not_strict_neg_basis :
    ∃ (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) (y : lp (fun _ : ℕ ↦ ℝ) 2),
      y ≠ 0 ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, φ x = ⟪y, x⟫_ℝ) ∧
      (∀ n : ℕ, y n ≤ 0) ∧
      ¬ (∀ n : ℕ, y n < 0) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := -e₀
  have hy : ∀ n : ℕ, y n ≤ 0 := by
    intro n
    have hn_neg : y n = -(e₀ n) := rfl
    rw [hn_neg, neg_nonpos]
    by_cases hn : n = 0
    · subst hn
      rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1]
      norm_num
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 0 1 hn]
  refine ⟨l2NonposToDualCone hy, y, ?_, fun _ ↦ rfl, hy, ?_⟩
  · intro hy0
    have h0 : y 0 = 0 := by simp [hy0]
    have hval : y 0 = -(1 : ℝ) := by
      change -(e₀ 0) = -1
      rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1]
    linarith
  · intro hstrict
    have h1 := hstrict 1
    have hval : y 1 = 0 := by
      change -(e₀ 1) = 0
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 0 1 one_ne_zero, neg_zero]
    linarith

/-- **Counterexample (full dual-cone refutation)**: no characterization of $\bar{X}^*$ as
inner products against sequences with strictly negative coordinates $y_n < 0$ for all $n$ can hold,
even for nonzero functionals such as $\varphi = \langle -e_0, \cdot \rangle$. -/
theorem l2ConjDual_ne_strict_neg_cone :
    ¬ (∀ φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj,
      ∃ y : lp (fun _ : ℕ ↦ ℝ) 2, (∀ n : ℕ, y n < 0) ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, φ x = ⟪y, x⟫_ℝ) := by
  intro hall
  obtain ⟨φ, y₀, _, hy₀_rep, _, hy_not⟩ := l2ConjDual_not_strict_neg_basis
  obtain ⟨y, hy_strict, hy_rep⟩ := hall φ
  have huniq : y = y₀ := by
    apply ext_inner_right ℝ
    intro x
    rw [← hy_rep x, hy₀_rep x]
  exact hy_not (huniq ▸ hy_strict)

end ConjugateDualCone

section ConjugateAndMinimizer

/-- Value of $g(x) = \bar{p}(x)^2 - \varphi(x)$ at $x_0 = \frac{1}{2} y$ (`document.tex:893`):
$g(y / 2) = -\frac{1}{4} \bar{p}(y)^2$. -/
theorem l2Example_tilted_min_value (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := l2ConjDualRep φ
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • y
    l2PosAsymmetricNorm.conj x₀ ^ 2 - φ x₀ = -(l2PosAsymmetricNorm.conj y ^ 2 / 4) := by
  intro y x₀
  have hy : ∀ n : ℕ, y n ≤ 0 := l2ConjDualRep_nonpos φ
  have hx₀_conj : l2PosAsymmetricNorm.conj x₀ = (1 / 2 : ℝ) * l2PosAsymmetricNorm.conj y := by
    simpa [x₀] using l2PosAsymmetricNorm.conj.map_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) y
  have hφx₀ : φ x₀ = (1 / 2 : ℝ) * l2PosAsymmetricNorm.conj y ^ 2 := by
    rw [← l2ConjDualRep_inner φ x₀]
    change ⟪y, (1 / 2 : ℝ) • y⟫_ℝ = (1 / 2 : ℝ) * l2PosAsymmetricNorm.conj y ^ 2
    rw [inner_smul_right, real_inner_self_eq_norm_sq, l2NegAsymmetricNorm_eq_norm_of_nonpos hy]
  rw [hx₀_conj, hφx₀]
  ring

/-- Quadratic growth lower bound (`document.tex:901-929`): for every
$\varphi \in \mathrm{DualCone}(\bar{p})$ with Riesz representative $y$ and $x_0 = \frac{1}{2} y$,
every $x \in \ell^2(\mathbb{N}, \mathbb{R})$ satisfies
$g(x) - g(x_0) \ge \bar{p}(x - x_0)^2$. -/
theorem l2Example_tilted_sub_min_ge (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := l2ConjDualRep φ
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • y
    l2PosAsymmetricNorm.conj (x - x₀) ^ 2 ≤
      (l2PosAsymmetricNorm.conj x ^ 2 - φ x) -
        (l2PosAsymmetricNorm.conj x₀ ^ 2 - φ x₀) := by
  intro y x₀
  have hy : ∀ n : ℕ, y n ≤ 0 := l2ConjDualRep_nonpos φ
  rw [l2Example_tilted_min_value φ]
  have hφx : φ x = ∑' n : ℕ, y n * x n := by
    calc φ x = ⟪y, x⟫_ℝ := (l2ConjDualRep_inner φ x).symm
      _ = ∑' n : ℕ, y n * x n := by
          rw [lp.inner_eq_tsum]
          refine tsum_congr fun n ↦ ?_
          simp [RCLike.inner_apply, mul_comm]
  have hy_sq : l2PosAsymmetricNorm.conj y ^ 2 / 4 = ∑' n : ℕ, y n ^ 2 / 4 := by
    rw [l2NegAsymmetricNorm_eq_norm_of_nonpos hy, norm_sq_eq_tsum_sq, div_eq_mul_inv,
      ← tsum_mul_right]
    refine tsum_congr fun n ↦ by ring
  have hs_x : Summable fun n : ℕ ↦ max 0 (-x n) ^ 2 := by
    simpa [lp.coeFn_neg] using summable_max_zero_sq (-x)
  have hs_yx : Summable fun n : ℕ ↦ y n * x n := by
    have h := lp.summable_inner (𝕜 := ℝ) y x
    simpa [RCLike.inner_apply, mul_comm] using h
  have hs_y4 : Summable fun n : ℕ ↦ y n ^ 2 / 4 := by
    have h := (lp.summable_inner (𝕜 := ℝ) y y).mul_right (1 / 4 : ℝ)
    simpa [RCLike.inner_apply, sq, div_eq_mul_inv] using h
  have hs_diff : Summable fun n : ℕ ↦ max 0 (-(x - x₀) n) ^ 2 := by
    simpa [lp.coeFn_neg] using summable_max_zero_sq (-(x - x₀))
  have hs_rhs : Summable fun n : ℕ ↦ max 0 (-x n) ^ 2 - y n * x n + y n ^ 2 / 4 :=
    (hs_x.sub hs_yx).add hs_y4
  rw [l2NegAsymmetricNorm_sq (x - x₀), l2NegAsymmetricNorm_sq x, hφx, hy_sq,
    sub_neg_eq_add, ← hs_x.tsum_sub hs_yx, ← (hs_x.sub hs_yx).tsum_add hs_y4]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hs_diff hs_rhs
  have hcoord : -(x - x₀) n = (1 / 2 : ℝ) * y n - x n := by
    change -(x n - (1 / 2 : ℝ) * y n) = (1 / 2 : ℝ) * y n - x n
    ring
  rw [hcoord]
  rcases le_total (x n) 0 with hxn | hxn
  · have hmax_x : max 0 (-x n) = -x n := max_eq_right (neg_nonneg.mpr hxn)
    rw [hmax_x]
    have hmax_sq : max 0 ((1 / 2 : ℝ) * y n - x n) ^ 2 ≤ ((1 / 2 : ℝ) * y n - x n) ^ 2 := by
      rcases le_total 0 ((1 / 2 : ℝ) * y n - x n) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, zero_pow two_ne_zero]
        exact sq_nonneg _
    have hid : (-x n) ^ 2 - y n * x n + y n ^ 2 / 4 = ((1 / 2 : ℝ) * y n - x n) ^ 2 := by ring
    linarith
  · have hnonpos : (1 / 2 : ℝ) * y n - x n ≤ 0 := by linarith [hy n]
    rw [max_eq_left hnonpos, zero_pow two_ne_zero]
    have h1 : 0 ≤ max 0 (-x n) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ -y n * x n := mul_nonneg (neg_nonneg.mpr (hy n)) hxn
    have h3 : 0 ≤ y n ^ 2 / 4 := by positivity
    linarith

/-- Explicit Fenchel conjugate formula (`document.tex:875-888`): for every
$\varphi \in \mathrm{DualCone}(\bar{p})$ with Riesz representative
$y = \mathrm{l2ConjDualRep}(\varphi)$, $f^*(\varphi) = \bar{p}(y)^2 / 4$. -/
theorem fenchelConj_l2NegNormSq (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    fenchelConj l2PosAsymmetricNorm l2NegNormSq φ =
      ((l2PosAsymmetricNorm.conj (l2ConjDualRep φ) ^ 2 / 4 : ℝ) : EReal) := by
  set y : lp (fun _ : ℕ ↦ ℝ) 2 := l2ConjDualRep φ
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • y
  rw [fenchelConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [l2NegNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hgrow := l2Example_tilted_sub_min_ge φ x
    dsimp only at hgrow
    have hmin := l2Example_tilted_min_value φ
    dsimp only at hmin
    have hnonneg : 0 ≤ l2PosAsymmetricNorm.conj (x - x₀) ^ 2 := sq_nonneg _
    linarith
  · refine le_trans ?_ (le_iSup (fun x ↦ ((φ x : EReal) - l2NegNormSq x)) x₀)
    rw [l2NegNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmin := l2Example_tilted_min_value φ
    dsimp only at hmin
    linarith

/-- Verification of condition `(ii)` of Theorem `thm:FrechetCase` (`document.tex:932`) at
$x_0 = \frac{1}{2} y$: $x_0$ minimizes $g = f - \varphi$ and every minimizing sequence converges
to $x_0$ in $\bar{X}$. -/
theorem l2Example_frechetCondII (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    FrechetCondII l2PosAsymmetricNorm l2NegNormSq
      ((1 / 2 : ℝ) • l2ConjDualRep φ) φ := by
  set y : lp (fun _ : ℕ ↦ ℝ) 2 := l2ConjDualRep φ
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • y
  have hmin_val : l2NegNormSq x₀ - (φ x₀ : EReal) =
      ((-(l2PosAsymmetricNorm.conj y ^ 2 / 4) : ℝ) : EReal) := by
    rw [l2NegNormSq_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    exact l2Example_tilted_min_value φ
  have hmin : l2NegNormSq x₀ - (φ x₀ : EReal) =
      ⨅ z : lp (fun _ : ℕ ↦ ℝ) 2, (l2NegNormSq z - (φ z : EReal)) := by
    refine le_antisymm (le_iInf fun z ↦ ?_)
      (iInf_le (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ l2NegNormSq z - (φ z : EReal)) x₀)
    rw [hmin_val, l2NegNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hgrow := l2Example_tilted_sub_min_ge φ z
    dsimp only at hgrow
    have hmin := l2Example_tilted_min_value φ
    dsimp only at hmin
    have hnonneg : 0 ≤ l2PosAsymmetricNorm.conj (z - x₀) ^ 2 := sq_nonneg _
    linarith
  refine frechetCondII_iff.mpr ⟨hmin, fun u hu ↦ ?_⟩
  have hu_real : Filter.Tendsto
      (fun n ↦ (l2PosAsymmetricNorm.conj (u n) ^ 2 - φ (u n)) -
        (l2PosAsymmetricNorm.conj x₀ ^ 2 - φ x₀))
      Filter.atTop (nhds 0) := by
    have hu' : Filter.Tendsto
        (fun n ↦ (((l2PosAsymmetricNorm.conj (u n) ^ 2 - φ (u n) : ℝ)) : EReal))
        Filter.atTop
        (nhds (((l2PosAsymmetricNorm.conj x₀ ^ 2 - φ x₀ : ℝ)) : EReal)) := by
      simpa only [l2NegNormSq_apply, ← EReal.coe_sub] using hu
    rw [EReal.tendsto_coe] at hu'
    have hsub := hu'.sub_const (l2PosAsymmetricNorm.conj x₀ ^ 2 - φ x₀)
    simpa only [sub_self] using hsub
  have hsq_tendsto : Filter.Tendsto (fun n ↦ l2PosAsymmetricNorm.conj (u n - x₀) ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_real
      (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    exact l2Example_tilted_sub_min_ge φ (u n)
  have hsqrt := hsq_tendsto.sqrt
  rw [Real.sqrt_zero] at hsqrt
  simpa [Real.sqrt_sq (l2PosAsymmetricNorm.conj.nonneg _)] using hsqrt

/-- Condition `(i)` of Theorem `thm:FrechetCase` holds at
$\bigl(\frac{1}{2} \mathrm{l2ConjDualRep}(\varphi), \varphi\bigr)$ for every
$\varphi \in \mathrm{DualCone}(\bar{p})$ (`document.tex:933-934`). -/
theorem l2Example_frechetCondI (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    FrechetCondI l2PosAsymmetricNorm l2NegNormSq
      ((1 / 2 : ℝ) • l2ConjDualRep φ) φ :=
  frechetCase_two_imp_one l2PosAsymmetricNorm isProperFunc_l2NegNormSq
    isConvexFunc_l2NegNormSq ((1 / 2 : ℝ) • l2ConjDualRep φ) φ (l2Example_frechetCondII φ)

/-- The functional $f(x) = \bar{p}(x)^2$ is lower semicontinuous at
$x_0 = \frac{1}{2} \mathrm{l2ConjDualRep}(\varphi)$ with respect to the forward topology
$\tau_p$ (`document.tex:933`). -/
theorem l2NegNormSq_lowerSemicontinuousAt
    (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    @LowerSemicontinuousAt (lp (fun _ : ℕ ↦ ℝ) 2) EReal
      l2PosAsymmetricNorm.toTopologicalSpace _ l2NegNormSq
      ((1 / 2 : ℝ) • l2ConjDualRep φ) :=
  (frechetCondI_iff.mp (l2Example_frechetCondI φ)).1

/-- The Fenchel conjugate $f^*$ of $f(x) = \bar{p}(x)^2$ is right Fréchet differentiable at every
$\varphi \in \bar{X}^*$ with derivative $\psi \mapsto \psi\bigl(\frac{1}{2} y\bigr)$
(`document.tex:933-934`). -/
theorem fenchelConj_l2NegNormSq_hasRightFrechetDerivAt
    (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) :
    HasRightFrechetDerivAt l2PosAsymmetricNorm.conj.dualConeNorm
      (fenchelConj l2PosAsymmetricNorm l2NegNormSq) φ
      (fun ψ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj ↦
        ψ ((1 / 2 : ℝ) • l2ConjDualRep φ)) :=
  (frechetCondI_iff.mp (l2Example_frechetCondI φ)).2.1

/-- **Joint-hypothesis non-vacuity witness for Example 1 and Theorem `thm:FrechetCase`**: at the
nonzero conjugate dual functional $\varphi = \langle -e_0, \cdot \rangle_{\mathbb{R}} \in
\bar{X}^*$ and minimizer $x_0 = \frac{1}{2} \mathrm{l2ConjDualRep}(\varphi)$, the functional
$f = \bar{p}^2$ is proper and convex and satisfies all three conditions `(i)`, `(ii)`, and `(iii)`
of Theorem `thm:FrechetCase` simultaneously. -/
theorem frechetCase_nonvacuity_l2 :
    ∃ (φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj)
      (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      φ ≠ 0 ∧
      IsProperFunc l2NegNormSq ∧
      IsConvexFunc l2NegNormSq ∧
      FrechetCondI l2PosAsymmetricNorm l2NegNormSq x₀ φ ∧
      FrechetCondII l2PosAsymmetricNorm l2NegNormSq x₀ φ ∧
      FrechetCondIII l2PosAsymmetricNorm l2NegNormSq x₀ := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := -e₀
  have hy : ∀ n : ℕ, y n ≤ 0 := by
    intro n
    have hn_neg : y n = -(e₀ n) := rfl
    rw [hn_neg, neg_nonpos]
    by_cases hn : n = 0
    · subst hn
      rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1]
      norm_num
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 0 1 hn]
  let φ : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj := l2NonposToDualCone hy
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : φ e₀ = (0 : AsymmetricNorm.DualCone l2PosAsymmetricNorm.conj) e₀ :=
      congrArg (fun ψ ↦ ψ e₀) h0
    have hev : φ e₀ = -1 := by
      change ⟪y, e₀⟫_ℝ = -1
      rw [show y = -e₀ from rfl, inner_neg_left, real_inner_self_eq_norm_sq]
      simp [e₀]
    rw [AsymmetricNorm.DualCone.zero_apply] at h1
    linarith
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • l2ConjDualRep φ
  have hi : FrechetCondI l2PosAsymmetricNorm l2NegNormSq x₀ φ := l2Example_frechetCondI φ
  have hii : FrechetCondII l2PosAsymmetricNorm l2NegNormSq x₀ φ := l2Example_frechetCondII φ
  have hiii : FrechetCondIII l2PosAsymmetricNorm l2NegNormSq x₀ :=
    frechetCase_two_imp_three l2PosAsymmetricNorm isProperFunc_l2NegNormSq x₀ φ hii
  exact ⟨φ, x₀, hφ_ne, isProperFunc_l2NegNormSq, isConvexFunc_l2NegNormSq, hi, hii, hiii⟩

end ConjugateAndMinimizer

end Papers.arxiv_2504_00675

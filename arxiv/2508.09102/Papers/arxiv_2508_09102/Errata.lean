module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.HilbertDecomposition
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric

/-!
# Formal Counterexamples to Literal $L^2(P)$ Closure and Quotient/Constant Identities

This module provides explicit, standard-Lean-axioms counterexamples documenting every literal
statement discrepancy in `arxiv.tex` (`arXiv:2508.09102`):

1. **Non-closure of $L^2(P)$ under pointwise multiplication**: On $\mathbb{N}$ with the
   geometric probability measure $P(\{n\}) = \frac{3}{4} \cdot 4^{-n}$, the variable
   $X(n) = (3/2)^n$ belongs to $L^2(P)$ while $X^2 \notin L^2(P)$
   (`erratum_l2_not_closed_under_mul`).
2. **Failure of quotient descent in the Remark ("Parameters as quotient classes", L120–129)**:
   Under the literal centering operator $T_H = \mathrm{Id}_H - \eta \circ P : L^2(P) \to L^2(P)$,
   $X$ and $\eta(PX)$ represent the same class in $H / \ker P$, yet
   $T_H(\eta(PX)) = 0 \neq T_H(X)$ for non-constant $X$, and no map $H / \ker P \to H$ equals
   $X \mapsto X - \eta(PX)$ (`erratum_remark_quotient_not_wellDefined`).
3. **Failure of `prop:cent-exp`, the two Corollaries (L218, L228), and `lem:pieces` under literal
   $T_H$**: When $T_H$ acts on scalar expectations embedded via $\eta$, $T_H(\eta(c)) = 0$
   refutes the literal $H$-operator readings on the symmetric Bernoulli law on `Bool`
   (`erratum_prop_cent_exp_literal`, `erratum_cor_leibniz_literal`, `erratum_cor_cov_literal`,
   `erratum_lem_pieces_literal`).

See `Papers/arxiv_2508_09102/PathwiseEIC.lean`, `Papers/arxiv_2508_09102/DominatedModel.lean`,
`Papers/arxiv_2508_09102/DominatedEIC.lean`, `Papers/arxiv_2508_09102/CommutatorAlgebra.lean`,
and `Papers/arxiv_2508_09102/JacobiIdentity.lean` for the repaired pathwise-differentiation
and EIC formalization establishing all downstream claims faithfully.

## Main declarations

- `Papers.arxiv_2508_09102.erratum_l2_not_closed_under_mul`
- `Papers.arxiv_2508_09102.symmBoolProb`, `boolVarX`, `boolVarY`
- `Papers.arxiv_2508_09102.errata_nonvacuity_symmBernoulli`
- `Papers.arxiv_2508_09102.erratum_remark_quotient_not_wellDefined`
- `Papers.arxiv_2508_09102.erratum_prop_cent_exp_literal`
- `Papers.arxiv_2508_09102.erratum_cor_leibniz_literal`
- `Papers.arxiv_2508_09102.erratum_cor_cov_literal`
- `Papers.arxiv_2508_09102.erratum_lem_pieces_literal`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Section 2 setup (L92–94): `erratum_l2_not_closed_under_mul`.
- Remark "Parameters as quotient classes" (L120–129): `erratum_remark_quotient_not_wellDefined`.
- `\label{prop:cent-exp}` (L203–209): `erratum_prop_cent_exp_literal`.
- Corollary (L218–220) and `\label{cor:cov}` (L228–230): `erratum_cor_leibniz_literal`,
  `erratum_cor_cov_literal`.
- `\label{lem:pieces}` (L242–251): `erratum_lem_pieces_literal`.

## Formalization Notes

Every theorem in this module establishes a literal counterexample under standard Lean axioms on a
concrete non-degenerate probability measure.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_09102

section L2ProductCounterexample

private noncomputable def geomWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n)

private noncomputable def geomProb : Measure ℕ :=
  Measure.count.withDensity geomWeight

private lemma tsum_geomWeight_real :
    ∑' n : ℕ, (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_geomWeight_real :
    Summable fun n : ℕ ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem isProbabilityMeasure_geomProb : IsProbabilityMeasure geomProb := by
  refine ⟨?_⟩
  rw [geomProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have hnonneg : ∀ n : ℕ, 0 ≤ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := fun n ↦ by positivity
  simp_rw [geomWeight]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg summable_geomWeight_real, tsum_geomWeight_real,
    ENNReal.ofReal_one]

/-- Counterexample to closure of $L^2(P)$ under pointwise multiplication (`arxiv.tex:93`):
on $\mathbb{N}$ equipped with the geometric probability measure $P(\{n\}) = \frac{3}{4} 4^{-n}$,
the function $X(n) = (3/2)^n$ belongs to $L^2(P)$, yet $X^2 \notin L^2(P)$. -/
theorem erratum_l2_not_closed_under_mul :
    ∃ (P : Measure ℕ), IsProbabilityMeasure P ∧ ∃ X : ℕ → ℝ,
      MemLp X 2 P ∧ ¬ MemLp (fun n ↦ X n * X n) 2 P := by
  refine ⟨geomProb, isProbabilityMeasure_geomProb, fun n ↦ (3 / 2 : ℝ) ^ n, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) geomProb :=
      (measurable_of_countable _).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    refine ⟨hmeas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, geomProb, lintegral_withDensity_eq_lintegral_mul _
      (measurable_of_countable _), lintegral_count]
    · have hsum : Summable fun n : ℕ ↦ (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hterm : ∀ n : ℕ,
          (geomWeight * fun a : ℕ ↦ ‖((3 / 2 : ℝ) ^ a) ^ 2‖ₑ) n =
            ENNReal.ofReal ((3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n) := fun n ↦ by
        rw [Pi.mul_apply]
        have hnonneg : 0 ≤ ((3 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
        rw [Real.eNorm_of_nonneg hnonneg, geomWeight, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : ((3 / 2 : ℝ) ^ n) ^ 2 = (9 / 4 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        rw [hpow]
        calc ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) * (9 / 4 : ℝ) ^ n
            = (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (9 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
          _ = (3 / 4 : ℝ) * (9 / 16 : ℝ) ^ n := by norm_num
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top
    · exact measurable_of_countable _
  · intro hmem
    have hmeas : AEStronglyMeasurable (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) geomProb :=
      (measurable_of_countable _).aestronglyMeasurable
    have hint := (memLp_two_iff_integrable_sq hmeas).mp hmem
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm, geomProb, lintegral_withDensity_eq_lintegral_mul _
      (measurable_of_countable _), lintegral_count] at hfin
    · have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      have hge : ∀ n : ℕ, (3 / 4 : ℝ≥0∞) ≤
          (geomWeight * fun a : ℕ ↦ ‖((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) ^ 2‖ₑ) n := fun n ↦ by
        rw [Pi.mul_apply]
        have hnonneg : 0 ≤ ((3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
        rw [Real.eNorm_of_nonneg hnonneg, geomWeight, ← ENNReal.ofReal_mul (by positivity), h34]
        apply ENNReal.ofReal_le_ofReal
        have hpow : ((3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) ^ 2 = (81 / 16 : ℝ) ^ n := by
          rw [← sq, ← pow_mul, ← pow_mul, mul_comm n (2 * 2), pow_mul]
          norm_num
        rw [hpow]
        have hpow_ge : (1 : ℝ) ≤ (81 / 64 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        calc (3 / 4 : ℝ)
            = (3 / 4 : ℝ) * 1 := (mul_one _).symm
          _ ≤ (3 / 4 : ℝ) * (81 / 64 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (81 / 16 : ℝ)) ^ n := by norm_num
          _ = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n * (81 / 16 : ℝ) ^ n := by rw [mul_pow, mul_assoc]
      have htop :
          (∑' n : ℕ, (geomWeight * fun a : ℕ ↦ ‖((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) ^ 2‖ₑ) n) =
            ⊤ := by
        rw [← top_le_iff]
        calc (⊤ : ℝ≥0∞)
            = ∑' _ : ℕ, (3 / 4 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
          _ ≤ ∑' n : ℕ, (geomWeight * fun a : ℕ ↦ ‖((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) ^ 2‖ₑ) n :=
              tsum_le_tsum hge
      rw [htop] at hfin
      exact lt_irrefl ⊤ hfin
    · exact measurable_of_countable _

end L2ProductCounterexample

section LiteralCenteringCounterexamples

/-- Symmetric Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
@[expose] noncomputable def symmBoolProb : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `symmBoolProb`. -/
lemma symmBoolProb_def :
    symmBoolProb = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `symmBoolProb` is a probability measure. -/
theorem isProbabilityMeasure_symmBoolProb : IsProbabilityMeasure symmBoolProb :=
  isProbabilityMeasure_symmBernoulliBool

/-- Local `IsProbabilityMeasure` instance for `symmBoolProb`. -/
local instance instIsProbSymmBool : IsProbabilityMeasure symmBoolProb :=
  isProbabilityMeasure_symmBoolProb

/-- Measure of `{true}` under `symmBoolProb`. -/
@[simp]
theorem symmBoolProb_singleton_true : symmBoolProb {true} = 2⁻¹ := by
  simp [symmBoolProb_def]

/-- Measure of `{false}` under `symmBoolProb`. -/
@[simp]
theorem symmBoolProb_singleton_false : symmBoolProb {false} = 2⁻¹ := by
  simp [symmBoolProb_def]

/-- Characterization of almost-everywhere properties under `symmBoolProb`. -/
theorem ae_symmBoolProb_iff {p : Bool → Prop} :
    (∀ᵐ b ∂symmBoolProb, p b) ↔ p true ∧ p false := by
  constructor
  · intro h
    have hnull : symmBoolProb {b | ¬ p b} = 0 := ae_iff.mp h
    constructor <;> by_contra hnp
    · have hsub : ({true} : Set Bool) ⊆ {b | ¬ p b} := fun b hb ↦ by
        simpa [Set.mem_singleton_iff.mp hb] using hnp
      have h0 : symmBoolProb {true} = 0 := measure_mono_null hsub hnull
      simp [symmBoolProb_singleton_true] at h0
    · have hsub : ({false} : Set Bool) ⊆ {b | ¬ p b} := fun b hb ↦ by
        simpa [Set.mem_singleton_iff.mp hb] using hnp
      have h0 : symmBoolProb {false} = 0 := measure_mono_null hsub hnull
      simp [symmBoolProb_singleton_false] at h0
  · rintro ⟨ht, hf⟩
    exact Eventually.of_forall fun b ↦ by cases b <;> assumption

/-- Test variable $X(\mathrm{true}) = 2, X(\mathrm{false}) = 0$ on `Bool`. -/
@[expose] def boolVarXFun : Bool → ℝ := fun b ↦ if b then 2 else 0

/-- Definitional unfolding of `boolVarXFun`. -/
lemma boolVarXFun_def : boolVarXFun = fun b ↦ if b then 2 else 0 :=
  rfl

/-- Evaluation of `boolVarXFun`. -/
@[simp]
theorem boolVarXFun_apply (b : Bool) : boolVarXFun b = if b then 2 else 0 :=
  rfl

/-- Test variable $Y(\mathrm{true}) = 3, Y(\mathrm{false}) = 1$ on `Bool`. -/
@[expose] def boolVarYFun : Bool → ℝ := fun b ↦ if b then 3 else 1

/-- Definitional unfolding of `boolVarYFun`. -/
lemma boolVarYFun_def : boolVarYFun = fun b ↦ if b then 3 else 1 :=
  rfl

/-- Evaluation of `boolVarYFun`. -/
@[simp]
theorem boolVarYFun_apply (b : Bool) : boolVarYFun b = if b then 3 else 1 :=
  rfl

/-- `boolVarXFun` belongs to $L^p(\mathrm{symmBoolProb})$ for all $p$. -/
theorem memLp_boolVarX (p : ℝ≥0∞) : MemLp boolVarXFun p symmBoolProb :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 2
    (Eventually.of_forall fun b ↦ by cases b <;> simp [boolVarXFun])

/-- `boolVarYFun` belongs to $L^p(\mathrm{symmBoolProb})$ for all $p$. -/
theorem memLp_boolVarY (p : ℝ≥0∞) : MemLp boolVarYFun p symmBoolProb :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 3
    (Eventually.of_forall fun b ↦ by cases b <;> simp [boolVarYFun])

/-- $L^2$ element representing `boolVarXFun` under `symmBoolProb`. -/
@[expose] noncomputable def boolVarX : Lp ℝ 2 symmBoolProb :=
  (memLp_boolVarX 2).toLp boolVarXFun

/-- $L^2$ element representing `boolVarYFun` under `symmBoolProb`. -/
@[expose] noncomputable def boolVarY : Lp ℝ 2 symmBoolProb :=
  (memLp_boolVarY 2).toLp boolVarYFun

/-- Almost-everywhere identification of `boolVarX` with `boolVarXFun`. -/
theorem boolVarX_ae_eq : (boolVarX : Bool → ℝ) =ᵐ[symmBoolProb] boolVarXFun :=
  (memLp_boolVarX 2).coeFn_toLp

/-- Almost-everywhere identification of `boolVarY` with `boolVarYFun`. -/
theorem boolVarY_ae_eq : (boolVarY : Bool → ℝ) =ᵐ[symmBoolProb] boolVarYFun :=
  (memLp_boolVarY 2).coeFn_toLp

private lemma integral_symmBoolProb (f : Bool → ℝ) :
    ∫ b, f b ∂symmBoolProb = (f true + f false) / 2 := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [symmBoolProb, integral_add_measure (Integrable.of_finite.smul_measure h2)
    (Integrable.of_finite.smul_measure h2), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]
  ring

/-- Expectation of `boolVarX` under `symmBoolProb` is $1$. -/
theorem expFunctional_boolVarX : expFunctional symmBoolProb boolVarX = 1 := by
  rw [expFunctional_apply, integral_congr_ae boolVarX_ae_eq, integral_symmBoolProb]
  simp [boolVarXFun]

/-- Expectation of `boolVarY` under `symmBoolProb` is $2$. -/
theorem expFunctional_boolVarY : expFunctional symmBoolProb boolVarY = 2 := by
  rw [expFunctional_apply, integral_congr_ae boolVarY_ae_eq, integral_symmBoolProb]
  simp [boolVarYFun]
  norm_num

/-- Covariance of `boolVarX` and `boolVarY` under `symmBoolProb` is $1$. -/
theorem cov_boolVarXY : cov[boolVarX, boolVarY; symmBoolProb] = 1 := by
  rw [covariance_eq_sub (Lp.memLp boolVarX) (Lp.memLp boolVarY),
    ← expFunctional_apply symmBoolProb boolVarX, ← expFunctional_apply symmBoolProb boolVarY,
    expFunctional_boolVarX, expFunctional_boolVarY]
  have hprod : ((boolVarX : Bool → ℝ) * (boolVarY : Bool → ℝ)) =ᵐ[symmBoolProb]
      fun b ↦ boolVarXFun b * boolVarYFun b := by
    filter_upwards [boolVarX_ae_eq, boolVarY_ae_eq] with b hX hY
    rw [Pi.mul_apply, hX, hY]
  rw [integral_congr_ae hprod, integral_symmBoolProb]
  simp [boolVarXFun, boolVarYFun]
  norm_num

private lemma centerOp_boolVarX_ne_zero : centerOp symmBoolProb boolVarX ≠ 0 := by
  intro h0
  have hinner := congrArg (fun f : Lp ℝ 2 symmBoolProb ↦ ∫ b, f b * f b ∂symmBoolProb) h0
  have hcov : ∫ b, (centerOp symmBoolProb boolVarX) b * (centerOp symmBoolProb boolVarX) b
      ∂symmBoolProb = 1 := by
    calc ∫ b, (centerOp symmBoolProb boolVarX) b * (centerOp symmBoolProb boolVarX) b
          ∂symmBoolProb
        = ∫ b, (boolVarXFun b - 1) * (boolVarXFun b - 1) ∂symmBoolProb := by
            refine integral_congr_ae ?_
            filter_upwards [centerOp_ae_eq symmBoolProb boolVarX, boolVarX_ae_eq] with b hc hx
            rw [hc, expFunctional_boolVarX, hx]
      _ = 1 := by rw [integral_symmBoolProb]; simp [boolVarXFun]; norm_num
  have hzero : ∫ b, (0 : Lp ℝ 2 symmBoolProb) b * (0 : Lp ℝ 2 symmBoolProb) b
      ∂symmBoolProb = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 symmBoolProb] with b hb
    rw [hb, Pi.zero_apply, zero_mul]
  rw [hcov, hzero] at hinner
  norm_num at hinner

/-- Non-vacuity witness on `Bool` under the symmetric Bernoulli probability law:
`boolVarX` and `boolVarY` lie in $L^4(P) \subseteq L^2(P)$, have nonzero means $1$ and $2$,
nonzero covariance $1$, and nonzero centered parts. -/
theorem errata_nonvacuity_symmBernoulli :
    ∃ (P : Measure Bool) (hP : IsProbabilityMeasure P),
      have : IsProbabilityMeasure P := hP
      ∃ X Y : Lp ℝ 2 P,
        MemLp (X : Bool → ℝ) 4 P ∧ MemLp (Y : Bool → ℝ) 4 P ∧
        expFunctional P X = 1 ∧ expFunctional P Y = 2 ∧
        cov[X, Y; P] = 1 ∧ centerOp P X ≠ 0 ∧ centerOp P Y ≠ 0 := by
  refine ⟨symmBoolProb, instIsProbSymmBool, boolVarX, boolVarY, ?_, ?_,
    expFunctional_boolVarX, expFunctional_boolVarY, cov_boolVarXY,
    centerOp_boolVarX_ne_zero, ?_⟩
  · exact (memLp_boolVarX 4).ae_eq boolVarX_ae_eq.symm
  · exact (memLp_boolVarY 4).ae_eq boolVarY_ae_eq.symm
  · intro h0
    have hinner := congrArg (fun f : Lp ℝ 2 symmBoolProb ↦ ∫ b, f b * f b ∂symmBoolProb) h0
    have hcov : ∫ b, (centerOp symmBoolProb boolVarY) b * (centerOp symmBoolProb boolVarY) b
        ∂symmBoolProb = 1 := by
      calc ∫ b, (centerOp symmBoolProb boolVarY) b * (centerOp symmBoolProb boolVarY) b
            ∂symmBoolProb
          = ∫ b, (boolVarYFun b - 2) * (boolVarYFun b - 2) ∂symmBoolProb := by
              refine integral_congr_ae ?_
              filter_upwards [centerOp_ae_eq symmBoolProb boolVarY,
                boolVarY_ae_eq] with b hc hy
              rw [hc, expFunctional_boolVarY, hy]
        _ = 1 := by rw [integral_symmBoolProb]; simp [boolVarYFun]; norm_num
    have hzero : ∫ b, (0 : Lp ℝ 2 symmBoolProb) b * (0 : Lp ℝ 2 symmBoolProb) b
        ∂symmBoolProb = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 symmBoolProb] with b hb
      rw [hb, Pi.zero_apply, zero_mul]
    rw [hcov, hzero] at hinner
    norm_num at hinner

/-- Counterexample to the Remark ("Parameters as quotient classes", `arxiv.tex:120-129`):
$X$ and $\eta(PX)$ represent the same quotient class in $H / \ker P$, yet
$T_H(\eta(PX)) = 0 \neq T_H(X)$, and no map $H / \ker P \to H$ equals $X \mapsto T_H(X)$. -/
theorem erratum_remark_quotient_not_wellDefined :
    Submodule.Quotient.mk (p := zeroMeanL2 symmBoolProb) boolVarX =
      Submodule.Quotient.mk (eta symmBoolProb (expFunctional symmBoolProb boolVarX)) ∧
    centerOp symmBoolProb boolVarX ≠
      centerOp symmBoolProb (eta symmBoolProb (expFunctional symmBoolProb boolVarX)) ∧
    ¬ ∃ T_quot : (Lp ℝ 2 symmBoolProb ⧸ zeroMeanL2 symmBoolProb) → Lp ℝ 2 symmBoolProb,
      ∀ X : Lp ℝ 2 symmBoolProb,
        T_quot (Submodule.Quotient.mk (p := zeroMeanL2 symmBoolProb) X) =
          centerOp symmBoolProb X := by
  refine ⟨quotient_mk_eq_eta_expFunctional symmBoolProb boolVarX, ?_, ?_⟩
  · rw [centerOp_eta]
    exact centerOp_boolVarX_ne_zero
  · rintro ⟨T_quot, hT⟩
    have hmk := quotient_mk_eq_eta_expFunctional symmBoolProb boolVarX
    have heq := congrArg T_quot hmk
    rw [hT boolVarX, hT (eta symmBoolProb (expFunctional symmBoolProb boolVarX)), centerOp_eta]
      at heq
    exact centerOp_boolVarX_ne_zero heq

/-- Counterexample to literal `prop:cent-exp` (`arxiv.tex:203-209`) under $T_H$:
$[T_H, P](X, Y) = (0, 0) \neq (T_H X, T_H Y)$. -/
theorem erratum_prop_cent_exp_literal :
    hilbertCommCenterExp symmBoolProb boolVarX boolVarY ≠
      (centerOp symmBoolProb boolVarX, centerOp symmBoolProb boolVarY) := by
  rw [hilbertCommCenterExp_eq_zero]
  intro h
  exact centerOp_boolVarX_ne_zero (congrArg Prod.fst h).symm

/-- Counterexample to literal Corollary (`arxiv.tex:218-220`) under $T_H$: with
$T_H(\eta(c)) = 0$, the LHS vanishes while the RHS equals $\eta(\mathrm{Cov}_P(X,Y)) \neq 0$. -/
theorem erratum_cor_leibniz_literal :
    mulLp2 symmBoolProb (memLp_hilbertCommCenterExp_mul symmBoolProb boolVarX boolVarY) +
      centerOp symmBoolProb
        (eta symmBoolProb (expFunctional symmBoolProb boolVarX *
          expFunctional symmBoolProb boolVarY)) ≠
      centerOp symmBoolProb
        (eta symmBoolProb (∫ b, boolVarX b * boolVarY b ∂symmBoolProb)) +
        eta symmBoolProb cov[boolVarX, boolVarY; symmBoolProb] := by
  rw [mulLp2_hilbertCommCenterExp_eq_zero, centerOp_eta, centerOp_eta, zero_add, zero_add,
    cov_boolVarXY]
  intro h
  have hn := congrArg norm h
  rw [norm_zero, norm_eta] at hn
  norm_num at hn

/-- Counterexample to literal Corollary `cor:cov` (`arxiv.tex:228-230`) under $T_H$: with
$T_H(\eta(c)) = 0$, the LHS vanishes while the RHS equals $\eta(\mathrm{Cov}_P(X,Y)) \neq 0$. -/
theorem erratum_cor_cov_literal :
    mulLp2 symmBoolProb (memLp_hilbertCommCenterExp_mul symmBoolProb boolVarX boolVarY) ≠
      centerOp symmBoolProb (eta symmBoolProb cov[boolVarX, boolVarY; symmBoolProb]) +
        eta symmBoolProb cov[boolVarX, boolVarY; symmBoolProb] := by
  rw [mulLp2_hilbertCommCenterExp_eq_zero, centerOp_eta, zero_add, cov_boolVarXY]
  intro h
  have hn := congrArg norm h
  rw [norm_zero, norm_eta] at hn
  norm_num at hn

/-- Counterexample to literal `lem:pieces` line 2 (`arxiv.tex:248`) under $T_H$:
evaluating $M(P(X), P(Y))$ via $M(\eta(PX), \eta(PY))$ (`arxiv.tex:159`) makes
$[P, [\otimes, T_H]](X, Y) = \eta(\mathrm{Cov}_P(X, Y))$, which differs from
$\eta(\mathrm{Cov}_P(X, Y)) - (T_H X)(T_H Y) + T_H(\eta(PX \cdot PY))$. -/
theorem erratum_lem_pieces_literal :
    let hT : MemLp (fun b ↦ (centerOp symmBoolProb boolVarX) b *
        (centerOp symmBoolProb boolVarY) b) 2 symmBoolProb :=
      memLp_center_mul_two_of_four
        ((memLp_boolVarX 4).ae_eq boolVarX_ae_eq.symm)
        ((memLp_boolVarY 4).ae_eq boolVarY_ae_eq.symm)
    eta symmBoolProb cov[boolVarX, boolVarY; symmBoolProb] ≠
      eta symmBoolProb cov[boolVarX, boolVarY; symmBoolProb] -
        hT.toLp (fun b ↦ (centerOp symmBoolProb boolVarX) b *
          (centerOp symmBoolProb boolVarY) b) +
        centerOp symmBoolProb
          (eta symmBoolProb (expFunctional symmBoolProb boolVarX *
            expFunctional symmBoolProb boolVarY)) := by
  intro hT heq
  rw [centerOp_eta, add_zero, eq_comm, sub_eq_self] at heq
  have hint := congrArg (expFunctional symmBoolProb) heq
  rw [expFunctional_apply, integral_congr_ae hT.coeFn_toLp, map_zero] at hint
  have hcov_eq : ∫ b, (centerOp symmBoolProb boolVarX) b *
      (centerOp symmBoolProb boolVarY) b ∂symmBoolProb =
      cov[boolVarX, boolVarY; symmBoolProb] := by
    rw [covariance]
    refine integral_congr_ae ?_
    filter_upwards [centerOp_ae_eq symmBoolProb boolVarX,
      centerOp_ae_eq symmBoolProb boolVarY] with b hX hY
    rw [hX, hY, expFunctional_apply, expFunctional_apply]
  rw [hcov_eq, cov_boolVarXY] at hint
  norm_num at hint

end LiteralCenteringCounterexamples

end Papers.arxiv_2508_09102

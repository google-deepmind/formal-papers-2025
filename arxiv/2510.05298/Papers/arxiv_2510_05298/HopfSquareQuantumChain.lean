module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05298.GrowthChainBasics
public import Papers.arxiv_2510_05298.HopfSquareDiaconis
public import Papers.arxiv_2510_05298.QuantumSl2Algebra

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Hopf Square on `U_q(sl₂)`, Boundary Regimes, and Higher-Grading Extensions

Formalizes the quantum-group Hopf-square bridge, the `q = 0` and `q → ∞` boundary regimes, and
the Section 4 future-work formulas of Donovan Snyder, *A Markov Chain Arising from the Hopf
Square Map on a Non-cocommutative Quantum Group* (`Hopf-Square.tex`,
arXiv:2510.05298v1):

1. **Hopf square on `PosBorel q` and `RealUqSl2 q` (Section 3.2, lines 280–310)**:
   - Proves the `q`-commutation identity `K^a E^b = q^{2ab} E^b K^a` and Equation (3) for
     `Ψ²(E^i K^l)` (`q ≠ 0`).
   - Specializes to `i = 0` (`Ψ²(K^l) = K^{2l}`, giving the deterministic doubling transition
     matrix `T(l, j) = δ_{2l, j}`) and `i = 1` (`Ψ²(E K^l) = E K^{2l+1} + q^{2l} E K^{2l}`).
   - Constructs the doubling operator `D` and reduced operator `Φ₁` on `PosBorel.grade q 1`,
     proves `gradedHopfSquare ℝ (grade q) 1 = Φ₁ ∘ D`, shows that normalizing row `l` of `Φ₁` by
     `(1 + q^l)⁻¹` produces `HopfSquare.hopfTransition q`, and proves `Bialgebra.IsMarkovBasisMap`
     and `ProbabilityTheory.IsMarkovKernel` for all `0 ≤ q`.
2. **Boundary regimes `q = 0` and `q → ∞` (Section 3.2, lines 339–344)**:
   - For `q = 0`, computes the exact distribution (`ℙ(X_n = n) = 1/2`, `ℙ(X_n = k) = (1/2)^{n-k}`
     for `k < n`) and exact mean `𝔼[X_n] = n - 1 + (1/2)^n`, proving `𝔼[X_n] / n → 1`.
   - For the limiting `q → ∞` two-state chain (`α_∞(0) = 1/2`, `α_∞(i) = 1` for `i ≥ 1`), proves
     `ℙ(X_n = 0) = (1/2)^n`, `ℙ(X_n = 1) = 1 - (1/2)^n`, and `𝔼[X_n] = 1 - (1/2)^n`.
3. **Section 4 future-work formulas and line 477 erratum (lines 459–488)**:
   - Defines the two-step transition matrix (`i → i, i + 1, i + 2`), proves row-stochasticity and
     the Markov kernel property, and proves equivalence between the martingale condition and
     Snyder's discrete difference equation (lines 461–463).
   - Proves the exact `i = 2` formula for `Ψ²(E^2 K^l)`, exhibits a concrete counterexample at
     `q = 2, l = 1` to line 477's `q^{2(4l)}` (`256 ≠ 16`), and proves stochasticity of the
     normalized `i = 2` transition matrix (lines 482–488).

## Main declarations

- `PosBorel.k_pow_mul_e_pow_eq`, `RealUqSl2.k_pow_mul_e_pow`, `PosBorel.hopfSquare_e_pow_mul_k_pow`,
  `RealUqSl2.hopfSquare_e_pow_mul_k_pow`, `PosBorel.hopfSquare_k_pow`, `RealUqSl2.hopfSquare_k_pow`,
  `PosBorel.instIsGradedComul`, `PosBorel.doublingTransition`,
  `PosBorel.isMarkovBasisMap_gradedHopfSquare_zero`.
- `PosBorel.hopfSquare_e_mul_k_pow`, `RealUqSl2.hopfSquare_e_mul_k_pow`, `PosBorel.doublingOp`,
  `PosBorel.reducedHopfOp`, `PosBorel.gradedHopfSquare_one_eq_comp`, `PosBorel.hopfNormFactor`,
  `PosBorel.normalizedReducedHopfOp`, `PosBorel.repr_normalizedReducedHopfOp_eq_hopfTransition`,
  `PosBorel.isMarkovBasisMap_normalizedReducedHopfOp`,
  `PosBorel.transitionKernel_normalizedReducedHopfOp_eq_hopfKernel`.
- `HopfSquare.hopfChain_q_zero_prob`, `HopfSquare.hopfChain_q_zero_prob_self`,
  `HopfSquare.hopfChain_q_zero_prob_pred`, `HopfSquare.hopfChain_q_zero_expectation`,
  `HopfSquare.tendsto_hopfChain_q_zero_expectation_div`, `HopfSquare.alphaInf`,
  `HopfSquare.twoStateChain_prob_zero`, `HopfSquare.twoStateChain_prob_one`,
  `HopfSquare.twoStateChain_expectation`.
- `HopfSquare.twoStepTransition`, `HopfSquare.isStochasticMatrix_twoStepTransition`,
  `HopfSquare.twoStep_martingale_iff_diff_eq`, `PosBorel.hopfSquare_e_sq_mul_k_pow`,
  `RealUqSl2.hopfSquare_e_sq_mul_k_pow`, `PosBorel.line477_typo_counterexample`,
  `HopfSquare.secondGradingTransition`, `HopfSquare.isStochasticMatrix_secondGradingTransition`.

## Source correspondence

- `Hopf-Square.tex` (arXiv:2510.05298v1):
  - Section 3.2 (lines 280–310): `PosBorel.hopfSquare_e_pow_mul_k_pow`,
    `PosBorel.hopfSquare_k_pow`, `PosBorel.hopfSquare_e_mul_k_pow`,
    `PosBorel.gradedHopfSquare_one_eq_comp`,
    `PosBorel.repr_normalizedReducedHopfOp_eq_hopfTransition`.
  - Section 3.2 boundary regimes (lines 339–344): `HopfSquare.hopfChain_q_zero_prob`,
    `HopfSquare.hopfChain_q_zero_expectation`,
    `HopfSquare.tendsto_hopfChain_q_zero_expectation_div`,
    `HopfSquare.twoStateChain_prob_zero`, `HopfSquare.twoStateChain_prob_one`,
    `HopfSquare.twoStateChain_expectation`.
  - Section 4 (lines 459–488): `HopfSquare.twoStep_martingale_iff_diff_eq`,
    `PosBorel.hopfSquare_e_sq_mul_k_pow`, `PosBorel.line477_typo_counterexample`,
    `HopfSquare.secondGradingTransition`.

## Formalization notes

- Line 477 displays `q^{2(4l)} E^2 K^{2l}` in the expansion of `\Psi^2(E^2 K^l)`, whereas Equation
  (3) at `i = 2, r = 2` gives `q^{2(2 - 2 + 2l)} = q^{4l}` (consistent with `q^{2l}` after
  undoubling in line 484). At `q = 2, l = 1`, `2^{2(4 \cdot 1)} = 256 \neq 16 = 2^{4 \cdot 1}`
  (`PosBorel.line477_typo_counterexample`).
-/

public section
namespace Papers.arxiv_2510_05298

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators DirectSum ENNReal NNReal TensorProduct Topology

/-! ### 1. Hopf square on `PosBorel q` and `RealUqSl2 q` (Section 3.2, lines 280–310) -/

namespace PosBorel

section HopfSquareFormula
variable (q : ℝ) [Fact (q ≠ 0)]

/-- Commutation relation `K^a E^b = q^{2ab} E^b K^a` in `PosBorel q` (`q ≠ 0`). -/
theorem k_pow_mul_e_pow_eq (a b : ℕ) :
    k q ^ a * e q ^ b = q ^ (2 * a * b) • (e q ^ b * k q ^ a) := by
  rw [k_pow_mul_e_pow, ← pow_mul, mul_assoc]

/-- **Equation (3) in `PosBorel q`**: for all `q ≠ 0` and `i, l : ℕ`,
`Ψ²(E^i K^l) = ∑_{r=0}^i q^{r(i - r + 2l)} [i choose r]_q E^i K^{2l + i - r}`. -/
theorem hopfSquare_e_pow_mul_k_pow (i l : ℕ) :
    Bialgebra.hopfSquare ℝ (PosBorel q) (e q ^ i * k q ^ l) =
      ∑ r ∈ Finset.range (i + 1),
        (q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r) •
          (e q ^ i * k q ^ (2 * l + i - r)) := by
  rw [Bialgebra.hopfSquare_apply, comul_e_pow_mul_k_pow, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [map_smul, LinearMap.mul'_apply, mul_assoc (e q ^ (i - r)), ← mul_assoc (k q ^ l),
    k_pow_mul_e_pow_eq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (e q ^ r),
    ← mul_assoc (e q ^ (i - r)), ← pow_add, ← pow_add]
  have he : (i - r) + r = i := Nat.sub_add_cancel hri
  have hk : l + (l + (i - r)) = 2 * l + i - r := by omega
  have hq : (q ^ (r * (i - r)) * TauCeti.quantumBinomial q i r) * q ^ (2 * l * r) =
      q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r := by
    calc (q ^ (r * (i - r)) * TauCeti.quantumBinomial q i r) * q ^ (2 * l * r)
        = (q ^ (r * (i - r)) * q ^ (2 * l * r)) * TauCeti.quantumBinomial q i r := by ring
      _ = q ^ (r * (i - r) + 2 * l * r) * TauCeti.quantumBinomial q i r := by rw [← pow_add]
      _ = q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r := by congr 2; ring
  rw [he, hk, hq]

/-- **Grading `i = 0`** (lines 289–291): `Ψ²(K^l) = K^{2l}` in `PosBorel q`. -/
theorem hopfSquare_k_pow (l : ℕ) :
    Bialgebra.hopfSquare ℝ (PosBorel q) (k q ^ l) = k q ^ (2 * l) := by
  have h := hopfSquare_e_pow_mul_k_pow q 0 l
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton,
    zero_mul, TauCeti.quantumBinomial_self, mul_one, Nat.sub_zero, one_smul] at h
  exact h

/-- **Grading `i = 1`** (lines 294–298):
`Ψ²(E K^l) = E K^{2l+1} + q^{2l} E K^{2l}` in `PosBorel q`. -/
theorem hopfSquare_e_mul_k_pow (l : ℕ) :
    Bialgebra.hopfSquare ℝ (PosBorel q) (e q * k q ^ l) =
      e q * k q ^ (2 * l + 1) + q ^ (2 * l) • (e q * k q ^ (2 * l)) := by
  have h := hopfSquare_e_pow_mul_k_pow q 1 l
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [zero_mul, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one, Nat.sub_zero,
    one_smul, Nat.sub_self, one_mul, zero_add, TauCeti.quantumBinomial_self,
    Nat.add_sub_cancel] at h
  exact h

/-- Comultiplication of `PosBorel q` respects the `E`-degree grading (`Bialgebra.IsGradedComul`). -/
noncomputable instance instIsGradedComul : Bialgebra.IsGradedComul ℝ (grade q) where
  comul_mem_antidiagonal {n x} hx := by
    have hmem := comul_mem_grade q n hx
    have hle : (⨆ (a : ℕ) (b : ℕ) (_ : a + b = n),
        LinearMap.range (TensorProduct.mapIncl (grade q a) (grade q b))) ≤
        ∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range
            (_root_.TensorProduct.map (grade q ij.1).subtype (grade q ij.2).subtype) := by
      refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
      have hmem' : (a, b) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hab
      rw [← Finset.add_sum_erase _ _ hmem']
      exact le_self_add
    exact hle hmem

end HopfSquareFormula

section GradingZeroAndOne

/-- Deterministic doubling transition matrix `T(l, j) = δ_{2l, j}` from the `i = 0` grading
(line 290). -/
@[expose] def doublingTransition (l j : ℕ) : ℝ := if j = 2 * l then 1 else 0

/-- Definitional unfolding of `PosBorel.doublingTransition`. -/
theorem doublingTransition_def (l j : ℕ) :
    doublingTransition l j = if j = 2 * l then 1 else 0 := rfl

@[simp, grind =] theorem doublingTransition_self_two_mul (l : ℕ) :
    doublingTransition l (2 * l) = 1 := by simp [doublingTransition_def]

@[simp, grind =] theorem doublingTransition_of_ne {l j : ℕ} (h : j ≠ 2 * l) :
    doublingTransition l j = 0 := by simp [doublingTransition_def, h]

/-- The deterministic doubling transition matrix `T(l, j) = δ_{2l, j}` is row-stochastic. -/
theorem isStochasticMatrix_doublingTransition :
    ProbabilityTheory.Kernel.IsStochasticMatrix doublingTransition := by
  refine ⟨fun l j ↦ ?_, fun l ↦ ?_⟩
  · rw [doublingTransition_def]; split_ifs <;> norm_num
  · have hsupp : ∀ j ∉ ({2 * l} : Finset ℕ), doublingTransition l j = 0 := fun j hj ↦
      doublingTransition_of_ne (Finset.notMem_singleton.mp hj)
    exact ⟨summable_of_ne_finset_zero hsupp, by rw [tsum_eq_sum hsupp]; simp⟩

section GradedOperators
variable (q : ℝ) [Fact (q ≠ 0)]

/-- Matrix entries of `gradedHopfSquare ℝ (grade q) 0` in `gradeBasis q 0` equal
`doublingTransition`. -/
theorem repr_gradedHopfSquare_zero_eq_doublingTransition (l j : ℕ) :
    (gradeBasis q 0).repr
      (Bialgebra.gradedHopfSquare ℝ (grade q) 0 (gradeBasis q 0 l)) j =
      doublingTransition l j := by
  have heq : Bialgebra.gradedHopfSquare ℝ (grade q) 0 (gradeBasis q 0 l) =
      gradeBasis q 0 (2 * l) := by
    apply Subtype.ext
    rw [Bialgebra.coe_gradedHopfSquare_apply, coe_gradeBasis_apply, coe_gradeBasis_apply]
    simp only [pow_zero, one_mul]
    exact hopfSquare_k_pow q l
  rw [heq, Module.Basis.repr_self, Finsupp.single_apply, doublingTransition_def]
  by_cases hj : j = 2 * l <;> simp [hj, Ne.symm]

/-- On the `i = 0` graded piece `grade q 0`, `gradedHopfSquare` is a Markov basis map in
`gradeBasis q 0` with deterministic doubling matrix `T(l, j) = δ_{2l, j}`. -/
theorem isMarkovBasisMap_gradedHopfSquare_zero :
    Bialgebra.IsMarkovBasisMap
      (Bialgebra.gradedHopfSquare ℝ (grade q) 0) (gradeBasis q 0) := by
  rw [Bialgebra.isMarkovBasisMap_def]
  refine ⟨fun l j ↦ ?_, fun l ↦ ?_⟩
  · dsimp only
    rw [repr_gradedHopfSquare_zero_eq_doublingTransition]
    exact (isStochasticMatrix_doublingTransition).1 l j
  · simp_rw [repr_gradedHopfSquare_zero_eq_doublingTransition]
    exact (isStochasticMatrix_doublingTransition).2 l

/-- The deterministic doubling linear operator `D : grade q 1 →ₗ[ℝ] grade q 1` sending
`E K^l ↦ E K^{2l}` (line 301). -/
noncomputable def doublingOp : grade q 1 →ₗ[ℝ] grade q 1 :=
  (gradeBasis q 1).constr ℝ fun l ↦ gradeBasis q 1 (2 * l)

@[simp] theorem doublingOp_gradeBasis (l : ℕ) :
    doublingOp q (gradeBasis q 1 l) = gradeBasis q 1 (2 * l) :=
  (gradeBasis q 1).constr_basis ℝ _ l

/-- Coercing `doublingOp q (gradeBasis q 1 l)` to `PosBorel q` gives `E K^{2l}`. -/
theorem coe_doublingOp_gradeBasis (l : ℕ) :
    (doublingOp q (gradeBasis q 1 l) : PosBorel q) = e q * k q ^ (2 * l) := by
  rw [doublingOp_gradeBasis, coe_gradeBasis_apply, pow_one]

/-- The reduced Hopf operator `Φ₁ : grade q 1 →ₗ[ℝ] grade q 1` sending
`E K^l ↦ E K^{l+1} + q^l E K^l` (Equation (5), line 305). -/
noncomputable def reducedHopfOp : grade q 1 →ₗ[ℝ] grade q 1 :=
  (gradeBasis q 1).constr ℝ fun l ↦ gradeBasis q 1 (l + 1) + q ^ l • gradeBasis q 1 l

@[simp] theorem reducedHopfOp_gradeBasis (l : ℕ) :
    reducedHopfOp q (gradeBasis q 1 l) = gradeBasis q 1 (l + 1) + q ^ l • gradeBasis q 1 l :=
  (gradeBasis q 1).constr_basis ℝ _ l

/-- Coercing `reducedHopfOp q (gradeBasis q 1 l)` to `PosBorel q` gives
`E K^{l+1} + q^l E K^l`. -/
theorem coe_reducedHopfOp_gradeBasis (l : ℕ) :
    (reducedHopfOp q (gradeBasis q 1 l) : PosBorel q) =
      e q * k q ^ (l + 1) + q ^ l • (e q * k q ^ l) := by
  rw [reducedHopfOp_gradeBasis, Submodule.coe_add, Submodule.coe_smul,
    coe_gradeBasis_apply, coe_gradeBasis_apply, pow_one]

/-- **Operator factorization on `grade q 1`** (lines 299–306):
`gradedHopfSquare ℝ (grade q) 1 = Φ₁ ∘ D`. -/
theorem gradedHopfSquare_one_eq_comp :
    Bialgebra.gradedHopfSquare ℝ (grade q) 1 = (reducedHopfOp q).comp (doublingOp q) := by
  refine (gradeBasis q 1).ext fun l ↦ Subtype.ext ?_
  rw [Bialgebra.coe_gradedHopfSquare_apply, LinearMap.comp_apply, doublingOp_gradeBasis,
    reducedHopfOp_gradeBasis, Submodule.coe_add, Submodule.coe_smul,
    coe_gradeBasis_apply, coe_gradeBasis_apply, coe_gradeBasis_apply, pow_one]
  exact hopfSquare_e_mul_k_pow q l

/-- Row normalization factor `N_{E K^l} = 1 + q^l` of the reduced operator `Φ₁` (line 309). -/
@[expose] def hopfNormFactor (q : ℝ) (l : ℕ) : ℝ := 1 + q ^ l

/-- Definitional unfolding of `PosBorel.hopfNormFactor`. -/
theorem hopfNormFactor_def (q : ℝ) (l : ℕ) : hopfNormFactor q l = 1 + q ^ l := rfl

/-- For `0 ≤ q`, `N_{E K^l} = 1 + q^l > 0`. -/
theorem hopfNormFactor_pos {q : ℝ} (hq : 0 ≤ q) (l : ℕ) : 0 < hopfNormFactor q l := by
  rw [hopfNormFactor_def]; linarith [pow_nonneg hq l]

/-- Row-normalized reduced Hopf operator on `grade q 1`, scaling row `l` by
`(N_{E K^l})⁻¹ = (1 + q^l)⁻¹` (lines 308–310). -/
noncomputable def normalizedReducedHopfOp : grade q 1 →ₗ[ℝ] grade q 1 :=
  (gradeBasis q 1).constr ℝ fun l ↦ (hopfNormFactor q l)⁻¹ • reducedHopfOp q (gradeBasis q 1 l)

/-- Action of `normalizedReducedHopfOp q` on the basis vector `gradeBasis q 1 l` (`0 ≤ q`). -/
theorem normalizedReducedHopfOp_gradeBasis (hq : 0 ≤ q) (l : ℕ) :
    normalizedReducedHopfOp q (gradeBasis q 1 l) =
      (1 - HopfSquare.hopfAlpha q l) • gradeBasis q 1 (l + 1) +
        HopfSquare.hopfAlpha q l • gradeBasis q 1 l := by
  have hden : q ^ l + 1 ≠ 0 := by linarith [pow_nonneg hq l]
  have hc1 : (hopfNormFactor q l)⁻¹ = 1 - HopfSquare.hopfAlpha q l := by
    rw [hopfNormFactor_def, HopfSquare.one_sub_hopfAlpha hq, add_comm]
  have hc0 : (hopfNormFactor q l)⁻¹ * q ^ l = HopfSquare.hopfAlpha q l := by
    rw [hopfNormFactor_def, HopfSquare.hopfAlpha_def]; field_simp [hden]; ring
  rw [normalizedReducedHopfOp, (gradeBasis q 1).constr_basis ℝ _ l, reducedHopfOp_gradeBasis,
    smul_add, smul_smul, hc0, hc1]

/-- **Eq. (1) from `U_q(sl₂)`** (lines 155–157 & 308–310): for all `0 ≤ q`
(`q ≠ 0`), the matrix of `normalizedReducedHopfOp q` in `gradeBasis q 1` equals
`HopfSquare.hopfTransition q`. -/
theorem repr_normalizedReducedHopfOp_eq_hopfTransition (hq : 0 ≤ q) (l j : ℕ) :
    (gradeBasis q 1).repr (normalizedReducedHopfOp q (gradeBasis q 1 l)) j =
      HopfSquare.hopfTransition q l j := by
  rw [normalizedReducedHopfOp_gradeBasis q hq l, map_add, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul,
    HopfSquare.hopfTransition_def, HopfSquare.growthTransition_def]
  by_cases hj0 : j = l
  · subst hj0
    simp
  · by_cases hj1 : j = l + 1
    · subst hj1
      simp
    · simp [hj0, hj1, Ne.symm hj0, Ne.symm hj1]

/-- For `0 ≤ q` (`q ≠ 0`), `normalizedReducedHopfOp q` is a `Bialgebra.IsMarkovBasisMap` on
`grade q 1` in `gradeBasis q 1`. -/
theorem isMarkovBasisMap_normalizedReducedHopfOp (hq : 0 ≤ q) :
    Bialgebra.IsMarkovBasisMap (normalizedReducedHopfOp q) (gradeBasis q 1) := by
  rw [Bialgebra.isMarkovBasisMap_def]
  refine ⟨fun l j ↦ ?_, fun l ↦ ?_⟩
  · dsimp only
    rw [repr_normalizedReducedHopfOp_eq_hopfTransition q hq]
    exact (HopfSquare.isStochasticMatrix_hopfTransition hq).1 l j
  · simp_rw [repr_normalizedReducedHopfOp_eq_hopfTransition q hq]
    exact (HopfSquare.isStochasticMatrix_hopfTransition hq).2 l

/-- For `0 ≤ q` (`q ≠ 0`), the transition kernel induced by `normalizedReducedHopfOp q` is a
Markov kernel and equals `HopfSquare.hopfKernel q`. -/
theorem transitionKernel_normalizedReducedHopfOp_eq_hopfKernel (hq : 0 ≤ q) :
    ProbabilityTheory.Kernel.transitionKernelOfMatrix
      (fun l j ↦ (gradeBasis q 1).repr (normalizedReducedHopfOp q (gradeBasis q 1 l)) j) =
      HopfSquare.hopfKernel q := by
  have hmat : (fun l j ↦ (gradeBasis q 1).repr (normalizedReducedHopfOp q (gradeBasis q 1 l)) j) =
      HopfSquare.hopfTransition q :=
    funext fun l ↦ funext fun j ↦ repr_normalizedReducedHopfOp_eq_hopfTransition q hq l j
  rw [hmat, HopfSquare.hopfKernel_def, HopfSquare.hopfTransition_def, HopfSquare.growthKernel_def]

end GradedOperators
end GradingZeroAndOne
end PosBorel

namespace RealUqSl2

section HopfSquareFormula
variable (q : ℝ)

/-- Commuting `K` past `E^b` in `RealUqSl2 q`. -/
theorem k_mul_e_pow (b : ℕ) : k q * e q ^ b = (q ^ 2) ^ b • (e q ^ b * k q) := by
  have h : SemiconjBy (k q) (e q) (q ^ 2 • e q) := by rw [SemiconjBy, k_mul_e, smul_mul_assoc]
  rw [(h.pow_right b).eq, smul_pow, smul_mul_assoc]

/-- Commutation relation `K^a E^b = q^{2ab} E^b K^a` in `RealUqSl2 q`. -/
theorem k_pow_mul_e_pow (a b : ℕ) :
    k q ^ a * e q ^ b = q ^ (2 * a * b) • (e q ^ b * k q ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, k_mul_e_pow, smul_mul_assoc,
      smul_smul, ← pow_mul, mul_assoc (e q ^ b), ← pow_succ' (k q) a, ← pow_add]
    congr 2; ring

/-- **Equation (3) in `RealUqSl2 q`**: for all `q ≠ 0` and `i, l : ℕ`,
`Ψ²(E^i K^l) = ∑_{r=0}^i q^{r(i - r + 2l)} [i choose r]_q E^i K^{2l + i - r}`. -/
theorem hopfSquare_e_pow_mul_k_pow [Fact (q ≠ 0)] (i l : ℕ) :
    Bialgebra.hopfSquare ℝ (RealUqSl2 q) (e q ^ i * k q ^ l) =
      ∑ r ∈ Finset.range (i + 1),
        (q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r) •
          (e q ^ i * k q ^ (2 * l + i - r)) := by
  rw [Bialgebra.hopfSquare_apply, comul_e_pow_mul_k_pow, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [map_smul, LinearMap.mul'_apply, mul_assoc (e q ^ (i - r)), ← mul_assoc (k q ^ l),
    k_pow_mul_e_pow, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (e q ^ r),
    ← mul_assoc (e q ^ (i - r)), ← pow_add, ← pow_add]
  have he : (i - r) + r = i := Nat.sub_add_cancel hri
  have hk : l + (l + (i - r)) = 2 * l + i - r := by omega
  have hq : (q ^ (r * (i - r)) * TauCeti.quantumBinomial q i r) * q ^ (2 * l * r) =
      q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r := by
    calc (q ^ (r * (i - r)) * TauCeti.quantumBinomial q i r) * q ^ (2 * l * r)
        = (q ^ (r * (i - r)) * q ^ (2 * l * r)) * TauCeti.quantumBinomial q i r := by ring
      _ = q ^ (r * (i - r) + 2 * l * r) * TauCeti.quantumBinomial q i r := by rw [← pow_add]
      _ = q ^ (r * (i - r + 2 * l)) * TauCeti.quantumBinomial q i r := by congr 2; ring
  rw [he, hk, hq]

/-- **Grading `i = 0` in `RealUqSl2 q`**: `Ψ²(K^l) = K^{2l}`. -/
theorem hopfSquare_k_pow [Fact (q ≠ 0)] (l : ℕ) :
    Bialgebra.hopfSquare ℝ (RealUqSl2 q) (k q ^ l) = k q ^ (2 * l) := by
  have h := hopfSquare_e_pow_mul_k_pow q 0 l
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton,
    zero_mul, TauCeti.quantumBinomial_self, mul_one, Nat.sub_zero, one_smul] at h
  exact h

/-- **Grading `i = 1` in `RealUqSl2 q`**:
`Ψ²(E K^l) = E K^{2l+1} + q^{2l} E K^{2l}`. -/
theorem hopfSquare_e_mul_k_pow [Fact (q ≠ 0)] (l : ℕ) :
    Bialgebra.hopfSquare ℝ (RealUqSl2 q) (e q * k q ^ l) =
      e q * k q ^ (2 * l + 1) + q ^ (2 * l) • (e q * k q ^ (2 * l)) := by
  have h := hopfSquare_e_pow_mul_k_pow q 1 l
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [zero_mul, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one, Nat.sub_zero,
    one_smul, Nat.sub_self, one_mul, zero_add, TauCeti.quantumBinomial_self,
    Nat.add_sub_cancel] at h
  exact h

end HopfSquareFormula
end RealUqSl2

/-! ### 2. Boundary regimes `q = 0` and `q → ∞` (Section 3.2, lines 339–344) -/

namespace HopfSquare

section QZeroRegime

@[simp, grind =] theorem hopfAlpha_zero_zero : hopfAlpha 0 0 = 1 / 2 := by
  norm_num [hopfAlpha_def]

@[simp, grind =] theorem hopfAlpha_zero_succ (i : ℕ) : hopfAlpha 0 (i + 1) = 0 := by
  simp [hopfAlpha_def]

/-- For `i ≥ 1`, `hopfAlpha 0 i = 0` (success probability `1` once `X_n ≥ 1`, line 339). -/
theorem hopfAlpha_zero_of_pos {i : ℕ} (hi : 0 < i) : hopfAlpha 0 i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact hopfAlpha_zero_succ m

section Realization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}

/-- **Exact finite-time distribution at `q = 0`**: for `n ≥ 1`, `ℙ(X_n = 0) = (1/2)^n`,
`ℙ(X_n = k) = (1/2)^{n - k + 1}` for `1 ≤ k ≤ n`, and `ℙ(X_n = k) = 0` for `k > n`. -/
theorem hopfChain_q_zero_prob (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    μ.real {ω | X n ω = k} =
      if k = 0 then (1 / 2 : ℝ) ^ n else if k ≤ n then (1 / 2 : ℝ) ^ (n - k + 1) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [growthChain_measureReal_succ_zero hX, growthChain_measureReal_zero hX,
        hopfAlpha_zero_zero]
      norm_num
    | succ k =>
      rw [growthChain_measureReal_succ_succ hX, growthChain_measureReal_zero hX,
        growthChain_measureReal_zero hX]
      cases k <;> simp [hopfAlpha_zero_zero, hopfAlpha_zero_succ]; norm_num
  | succ m ih =>
    cases k with
    | zero =>
      rw [growthChain_measureReal_succ_zero hX, ih 0, hopfAlpha_zero_zero]
      simp [pow_succ']
    | succ k =>
      rw [growthChain_measureReal_succ_succ hX, ih k, ih (k + 1), hopfAlpha_zero_succ]
      simp only [zero_mul, add_zero]
      cases k with
      | zero =>
        simp only [hopfAlpha_zero_zero, ↓reduceIte, Nat.zero_le,
          Nat.succ_ne_zero, Nat.succ_le_succ_iff, Nat.reduceAdd]
        rw [Nat.succ_sub_one, pow_succ']; ring
      | succ j =>
        rw [hopfAlpha_zero_of_pos (Nat.succ_pos j), sub_zero, one_mul]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_le_succ_iff]
        by_cases hjm : j ≤ m
        · simp only [hjm, ↓reduceIte, Nat.succ_sub_succ]
        · simp only [hjm, ↓reduceIte]

/-- At `q = 0` and `n ≥ 1`, `ℙ(X_n = n) = 1 / 2`. -/
theorem hopfChain_q_zero_prob_self (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ)
    {n : ℕ} (hn : 1 ≤ n) : μ.real {ω | X n ω = n} = 1 / 2 := by
  rw [hopfChain_q_zero_prob hX hn n, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), Nat.sub_self, zero_add, pow_one]

/-- At `q = 0` and `n ≥ 2`, `ℙ(X_n = n - 1) = 1 / 4` (while at `n = 1`, `n - 1 = 0` has
probability `1 / 2` by `hopfChain_q_zero_prob_zero`). -/
theorem hopfChain_q_zero_prob_pred (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ)
    {n : ℕ} (hn : 2 ≤ n) : μ.real {ω | X n ω = n - 1} = 1 / 4 := by
  rw [hopfChain_q_zero_prob hX (by omega) (n - 1), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
    show n - (n - 1) + 1 = 2 by omega]
  norm_num

/-- At `q = 0` and all `n : ℕ`, `ℙ(X_n = 0) = (1 / 2)^n`. -/
theorem hopfChain_q_zero_prob_zero (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ)
    (n : ℕ) : μ.real {ω | X n ω = 0} = (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero => rw [growthChain_measureReal_zero hX]; simp
  | succ m =>
    rw [hopfChain_q_zero_prob hX (Nat.succ_pos m) 0,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

private lemma hopfChain_q_zero_expectation_canon (n : ℕ) :
    ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂(hopfChainLaw 0 le_rfl) = (n : ℝ) - 1 + (1 / 2 : ℝ) ^ n := by
  let μ := hopfChainLaw 0 le_rfl
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  have hX : HasLaw (fun ω k ↦ X k ω) (growthChainLaw (hopfAlpha 0) (hopfAlpha_mem_Icc le_rfl)) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ k, StronglyMeasurable (X k) := fun k ↦ (measurable_pi_apply k).stronglyMeasurable
  induction n with
  | zero =>
    have hae0 : (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) =ᵐ[μ] fun _ ↦ 0 :=
      (growthChain_ae_zero hX).mono fun ω h ↦ by have h0 : ω 0 = 0 := h; simp [h0]
    rw [integral_congr_ae hae0]; simp
  | succ n ih =>
    have hstep : (fun ω ↦ hopfAlpha 0 (X n ω) * (X n ω : ℝ) +
        (1 - hopfAlpha 0 (X n ω)) * ((X n ω + 1 : ℕ) : ℝ)) =
        fun ω ↦ (X n ω : ℝ) + 1 - ({ω : ℕ → ℕ | X n ω = 0}).indicator (fun _ ↦ (1 / 2 : ℝ)) ω := by
      funext ω
      by_cases h0 : X n ω = 0
      · simp [h0, hopfAlpha_zero_zero]
      · simp [h0, hopfAlpha_zero_of_pos (Nat.pos_of_ne_zero h0)]
    have hmeas0 : MeasurableSet {ω : ℕ → ℕ | X n ω = 0} :=
      (measurableSet_singleton 0).preimage (measurable_pi_apply n)
    have hint1 : Integrable (fun ω : ℕ → ℕ ↦ (X n ω : ℝ) + 1) μ :=
      (integrable_comp_growthChain hX (fun k ↦ (k : ℝ)) n).add (integrable_const 1)
    have hint_ind : ∫ ω, ({ω : ℕ → ℕ | X n ω = 0}).indicator (fun _ ↦ (1 / 2 : ℝ)) ω ∂μ =
        (1 / 2 : ℝ) ^ (n + 1) := by
      rw [integral_indicator_const (1 / 2 : ℝ) hmeas0, smul_eq_mul, mul_comm,
        hopfChain_q_zero_prob_zero hX n, pow_succ']
    rw [← integral_condExp (Filtration.natural X hX_m |>.le n) (f := fun ω ↦ (X (n + 1) ω : ℝ)),
      integral_congr_ae (condExp_growthChain hX_m hX (fun k : ℕ ↦ (k : ℝ)) n), hstep,
      integral_sub hint1 ((integrable_const (1 / 2 : ℝ)).indicator hmeas0),
      integral_add (integrable_comp_growthChain hX (fun k ↦ (k : ℝ)) n) (integrable_const 1),
      integral_const, probReal_univ, one_smul, hint_ind]
    change ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂μ + 1 - (1 / 2 : ℝ) ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) - 1 + (1 / 2 : ℝ) ^ (n + 1)
    rw [ih, pow_succ']; push_cast; ring

/-- **Exact expectation at `q = 0`** (line 340):
`𝔼[X_n] = n - 1 + (1/2)^n` for all `n : ℕ`. -/
theorem hopfChain_q_zero_expectation (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ)
    (n : ℕ) : ∫ ω, (X n ω : ℝ) ∂μ = (n : ℝ) - 1 + (1 / 2 : ℝ) ^ n := by
  have hmap : ∫ ω, (X n ω : ℝ) ∂μ = ∫ x : ℕ → ℕ, (x n : ℝ) ∂(hopfChainLaw 0 le_rfl) := by
    rw [← hX.map_eq]
    exact (integral_map hX.aemeasurable ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_pi_apply n)).aestronglyMeasurable).symm
  exact hmap.trans (hopfChain_q_zero_expectation_canon n)

/-- **Linear asymptotic rate at `q = 0`** (line 340, `𝔼(X_n) ≈ n`):
`𝔼[X_n] / n → 1` as `n → ∞`. -/
theorem tendsto_hopfChain_q_zero_expectation_div
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 0 le_rfl) μ) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / (n : ℝ)) atTop (nhds 1) := by
  simp_rw [hopfChain_q_zero_expectation hX]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) / (n : ℝ)) atTop (nhds 0) := by
    convert hpow.mul h1 using 1
    · ext n; ring
    · simp
  have hev : (fun n : ℕ ↦ ((n : ℝ) - 1 + (1 / 2 : ℝ) ^ n) / (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ) + ((1 / 2 : ℝ) ^ n) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [tendsto_congr' hev]
  simpa using (tendsto_const_nhds.sub h1).add h2

end Realization
end QZeroRegime

section QInfRegime

/-- Limiting `q → ∞` stay probability `α_∞(0) = 1/2` and `α_∞(i) = 1` for `i ≥ 1`
(lines 342–343). -/
@[expose] noncomputable def alphaInf (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1

/-- Definitional unfolding of `HopfSquare.alphaInf`. -/
theorem alphaInf_def (i : ℕ) : alphaInf i = if i = 0 then 1 / 2 else 1 := rfl

@[simp, grind =] theorem alphaInf_zero : alphaInf 0 = 1 / 2 := rfl

@[simp, grind =] theorem alphaInf_succ (i : ℕ) : alphaInf (i + 1) = 1 := rfl

/-- `alphaInf i ∈ [0, 1]` for all `i : ℕ`. -/
theorem alphaInf_mem_Icc (i : ℕ) : alphaInf i ∈ Set.Icc 0 1 := by
  rw [alphaInf_def]; split_ifs <;> norm_num

section Realization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}

/-- In the limiting two-state process (`q → ∞`), `ℙ(X_n = 0) = (1/2)^n` for all `n : ℕ`. -/
theorem twoStateChain_prob_zero
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw alphaInf alphaInf_mem_Icc) μ) (n : ℕ) :
    μ.real {ω | X n ω = 0} = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => rw [growthChain_measureReal_zero hX]; simp
  | succ n ih =>
    rw [growthChain_measureReal_succ_zero hX, alphaInf_zero, ih, pow_succ']

/-- In the limiting two-state process (`q → ∞`), `ℙ(X_n = 1) = 1 - (1/2)^n` for all `n : ℕ`. -/
theorem twoStateChain_prob_one
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw alphaInf alphaInf_mem_Icc) μ) (n : ℕ) :
    μ.real {ω | X n ω = 1} = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => rw [growthChain_measureReal_zero hX]; simp
  | succ n ih =>
    rw [growthChain_measureReal_succ_succ hX n 0, alphaInf_zero, alphaInf_succ,
      twoStateChain_prob_zero hX n, ih, pow_succ']
    ring

/-- The limiting two-state process (`q → ∞`) never visits states `k ≥ 2`: `ℙ(X_n = k) = 0`. -/
theorem twoStateChain_prob_of_two_le
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw alphaInf alphaInf_mem_Icc) μ)
    (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    μ.real {ω | X n ω = k} = 0 := by
  induction n generalizing k with
  | zero =>
    rw [growthChain_measureReal_zero hX, ite_eq_right_iff.mpr (by omega)]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [growthChain_measureReal_succ_succ hX n (r + 1), alphaInf_succ, alphaInf_succ,
      ih (Nat.le_add_left 2 r)]
    ring

private lemma twoStateChain_expectation_canon (n : ℕ) :
    ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂(growthChainLaw alphaInf alphaInf_mem_Icc) = 1 - (1 / 2 : ℝ) ^ n := by
  let μ := growthChainLaw alphaInf alphaInf_mem_Icc
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  have hX : HasLaw (fun ω k ↦ X k ω) (growthChainLaw alphaInf alphaInf_mem_Icc) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ k, StronglyMeasurable (X k) := fun k ↦ (measurable_pi_apply k).stronglyMeasurable
  induction n with
  | zero =>
    have hae0 : (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) =ᵐ[μ] fun _ ↦ 0 :=
      (growthChain_ae_zero hX).mono fun ω h ↦ by have h0 : ω 0 = 0 := h; simp [h0]
    rw [integral_congr_ae hae0]; simp
  | succ n ih =>
    have hstep : (fun ω ↦ alphaInf (X n ω) * (X n ω : ℝ) +
        (1 - alphaInf (X n ω)) * ((X n ω + 1 : ℕ) : ℝ)) =
        fun ω ↦ (X n ω : ℝ) + ({ω : ℕ → ℕ | X n ω = 0}).indicator (fun _ ↦ (1 / 2 : ℝ)) ω := by
      funext ω
      by_cases h0 : X n ω = 0
      · simp [h0, alphaInf_zero]; ring
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp [hm, alphaInf_succ]
    have hmeas0 : MeasurableSet {ω : ℕ → ℕ | X n ω = 0} :=
      (measurableSet_singleton 0).preimage (measurable_pi_apply n)
    have hint_ind : ∫ ω, ({ω : ℕ → ℕ | X n ω = 0}).indicator (fun _ ↦ (1 / 2 : ℝ)) ω ∂μ =
        (1 / 2 : ℝ) ^ (n + 1) := by
      rw [integral_indicator_const (1 / 2 : ℝ) hmeas0, smul_eq_mul, mul_comm,
        twoStateChain_prob_zero hX n, pow_succ']
    rw [← integral_condExp (Filtration.natural X hX_m |>.le n) (f := fun ω ↦ (X (n + 1) ω : ℝ)),
      integral_congr_ae (condExp_growthChain hX_m hX (fun k : ℕ ↦ (k : ℝ)) n), hstep,
      integral_add (integrable_comp_growthChain hX (fun k ↦ (k : ℝ)) n)
        ((integrable_const (1 / 2 : ℝ)).indicator hmeas0),
      hint_ind]
    change ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂μ + (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ (n + 1)
    rw [ih, pow_succ']; ring

/-- **Expectation of the limiting two-state process (`q → ∞`)** (line 343):
`𝔼[X_n] = 1 - (1/2)^n` for all `n : ℕ`. -/
theorem twoStateChain_expectation
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw alphaInf alphaInf_mem_Icc) μ) (n : ℕ) :
    ∫ ω, (X n ω : ℝ) ∂μ = 1 - (1 / 2 : ℝ) ^ n := by
  have hmap : ∫ ω, (X n ω : ℝ) ∂μ =
      ∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw alphaInf alphaInf_mem_Icc) := by
    rw [← hX.map_eq]
    exact (integral_map hX.aemeasurable ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_pi_apply n)).aestronglyMeasurable).symm
  exact hmap.trans (twoStateChain_expectation_canon n)

end Realization
end QInfRegime

/-! ### 3. Section 4 future-work formulas and line 477 erratum (lines 459–488) -/

section FutureWork

/-- Transition matrix of a general two-step growth chain on `ℕ` with jump probabilities
`p(i)` (`i → i`), `q(i)` (`i → i + 1`), and `1 - p(i) - q(i)` (`i → i + 2`) (line 459). -/
@[expose] def twoStepTransition (p q : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = i then p i
  else if j = i + 1 then q i
  else if j = i + 2 then 1 - p i - q i
  else 0

/-- Definitional unfolding of `HopfSquare.twoStepTransition`. -/
theorem twoStepTransition_def (p q : ℕ → ℝ) (i j : ℕ) :
    twoStepTransition p q i j =
      if j = i then p i else if j = i + 1 then q i else if j = i + 2 then 1 - p i - q i else 0 :=
  rfl

@[simp, grind =] theorem twoStepTransition_self (p q : ℕ → ℝ) (i : ℕ) :
    twoStepTransition p q i i = p i := by simp [twoStepTransition_def]

@[simp, grind =] theorem twoStepTransition_succ (p q : ℕ → ℝ) (i : ℕ) :
    twoStepTransition p q i (i + 1) = q i := by simp [twoStepTransition_def]

@[simp, grind =] theorem twoStepTransition_succ_succ (p q : ℕ → ℝ) (i : ℕ) :
    twoStepTransition p q i (i + 2) = 1 - p i - q i := by simp [twoStepTransition_def]

@[simp, grind =] theorem twoStepTransition_of_ne (p q : ℕ → ℝ) {i j : ℕ}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    twoStepTransition p q i j = 0 := by simp [twoStepTransition_def, h0, h1, h2]

/-- Whenever `0 ≤ p i`, `0 ≤ q i`, and `p i + q i ≤ 1`, `twoStepTransition p q` is
row-stochastic. -/
theorem isStochasticMatrix_twoStepTransition {p q : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, p i + q i ≤ 1) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (twoStepTransition p q) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hpi := hp i; have hqi := hq i; have hpqi := hpq i
    rw [twoStepTransition_def]; split_ifs <;> linarith
  · have hsupp : ∀ j ∉ ({i, i + 1, i + 2} : Finset ℕ), twoStepTransition p q i j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact twoStepTransition_of_ne p q hj.1 hj.2.1 hj.2.2
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by simp), Finset.sum_pair (by omega),
      twoStepTransition_self, twoStepTransition_succ, twoStepTransition_succ_succ]
    ring

/-- Markov transition kernel on `ℕ` associated to `twoStepTransition p q`. -/
@[expose] noncomputable def twoStepKernel (p q : ℕ → ℝ) : Kernel ℕ ℕ :=
  ProbabilityTheory.Kernel.transitionKernelOfMatrix (twoStepTransition p q)

/-- Definitional unfolding of `HopfSquare.twoStepKernel`. -/
theorem twoStepKernel_def (p q : ℕ → ℝ) :
    twoStepKernel p q = ProbabilityTheory.Kernel.transitionKernelOfMatrix (twoStepTransition p q) :=
  rfl

/-- For valid jump probabilities `p, q`, `twoStepKernel p q` is a Markov kernel. -/
theorem isMarkovKernel_twoStepKernel {p q : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, p i + q i ≤ 1) :
    IsMarkovKernel (twoStepKernel p q) :=
  ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix
    (isStochasticMatrix_twoStepTransition hp hq hpq)

/-- Forward discrete time difference `Δ_t f |_{x, n} = f(x, n + 1) - f(x, n)` (line 462). -/
@[expose] def discreteTimeDiff (f : ℕ → ℕ → ℝ) (x n : ℕ) : ℝ := f x (n + 1) - f x n

/-- Definitional unfolding of `HopfSquare.discreteTimeDiff`. -/
theorem discreteTimeDiff_def (f : ℕ → ℕ → ℝ) (x n : ℕ) :
    discreteTimeDiff f x n = f x (n + 1) - f x n := rfl

/-- Forward discrete space difference `Δ_x f |_{x, n} = f(x + 1, n) - f(x, n)` (line 462). -/
@[expose] def discreteSpaceDiff (f : ℕ → ℕ → ℝ) (x n : ℕ) : ℝ := f (x + 1) n - f x n

/-- Definitional unfolding of `HopfSquare.discreteSpaceDiff`. -/
theorem discreteSpaceDiff_def (f : ℕ → ℕ → ℝ) (x n : ℕ) :
    discreteSpaceDiff f x n = f (x + 1) n - f x n := rfl

/-- **Section 4 discrete difference equation** (lines 460–463): for `n ≥ 1`, `f` satisfies the
backward two-step martingale condition at `(x, n - 1)` if and only if
`Δ_t f |_{x, n - 1} = -(1 - p(x)) Δ_x f |_{x, n} - (1 - p(x) - q(x)) Δ_x f |_{x + 1, n}`. -/
theorem twoStep_martingale_iff_diff_eq (p q : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (x : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    p x * f x n + q x * f (x + 1) n + (1 - p x - q x) * f (x + 2) n = f x (n - 1) ↔
      discreteTimeDiff f x (n - 1) =
        -(1 - p x) * discreteSpaceDiff f x n -
          (1 - p x - q x) * discreteSpaceDiff f (x + 1) n := by
  rw [discreteTimeDiff_def, discreteSpaceDiff_def, discreteSpaceDiff_def,
    show n - 1 + 1 = n by omega]
  constructor <;> intro h <;> linarith

/-- Normalized transition matrix for the `i = 2` grading after removing doubling
(lines 482–488). -/
@[expose] noncomputable def secondGradingTransition (q : ℝ) (l j : ℕ) : ℝ :=
  let denom := 1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l)
  if j = l then q ^ (2 * l) / denom
  else if j = l + 1 then q ^ (1 + l) * (q + q⁻¹) / denom
  else if j = l + 2 then 1 / denom
  else 0

/-- Definitional unfolding of `HopfSquare.secondGradingTransition`. -/
theorem secondGradingTransition_def (q : ℝ) (l j : ℕ) :
    secondGradingTransition q l j =
      let denom := 1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l)
      if j = l then q ^ (2 * l) / denom
      else if j = l + 1 then q ^ (1 + l) * (q + q⁻¹) / denom
      else if j = l + 2 then 1 / denom
      else 0 := rfl

/-- For `q > 0`, `secondGradingTransition q` is row-stochastic (lines 482–488). -/
theorem isStochasticMatrix_secondGradingTransition {q : ℝ} (hq : 0 < q) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (secondGradingTransition q) := by
  have hrow : ∀ l : ℕ,
      let p0 := q ^ (2 * l) / (1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l))
      let q0 := q ^ (1 + l) * (q + q⁻¹) / (1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l))
      0 ≤ p0 ∧ 0 ≤ q0 ∧ p0 + q0 ≤ 1 ∧
        1 - p0 - q0 = 1 / (1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l)) := by
    intro l
    have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
    have hmid : 0 < q ^ (1 + l) * (q + q⁻¹) := mul_pos (pow_pos hq _) (by linarith)
    have hpow2 : 0 ≤ q ^ (2 * l) := pow_nonneg hq.le _
    have hden : 0 < 1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l) := by linarith
    refine ⟨div_nonneg hpow2 hden.le, div_nonneg hmid.le hden.le, ?_, ?_⟩
    · rw [← add_div, div_le_one hden]; linarith
    · field_simp [hden.ne']; ring
  have heq : secondGradingTransition q = twoStepTransition
      (fun l ↦ q ^ (2 * l) / (1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l)))
      (fun l ↦ q ^ (1 + l) * (q + q⁻¹) / (1 + q ^ (1 + l) * (q + q⁻¹) + q ^ (2 * l))) := by
    funext l j
    rw [secondGradingTransition_def, twoStepTransition_def]
    dsimp only
    by_cases hj0 : j = l
    · simp [hj0]
    · by_cases hj1 : j = l + 1
      · simp [hj1]
      · by_cases hj2 : j = l + 2
        · simp [hj2, (hrow l).2.2.2]
        · simp [hj0, hj1, hj2]
  rw [heq]
  exact isStochasticMatrix_twoStepTransition
    (fun l ↦ (hrow l).1) (fun l ↦ (hrow l).2.1) (fun l ↦ (hrow l).2.2.1)

end FutureWork
end HopfSquare

namespace PosBorel

/-- **Exact `i = 2` Hopf square formula** from Equation (3) (compare lines 470–479):
`Ψ²(E^2 K^l) = E^2 K^{2l+2} + q^{1+2l}(q + q⁻¹) E^2 K^{2l+1} + q^{4l} E^2 K^{2l}`. -/
theorem hopfSquare_e_sq_mul_k_pow (q : ℝ) [Fact (q ≠ 0)] (l : ℕ) :
    Bialgebra.hopfSquare ℝ (PosBorel q) (e q ^ 2 * k q ^ l) =
      e q ^ 2 * k q ^ (2 * l + 2) +
        (q ^ (1 + 2 * l) * (q + q⁻¹)) • (e q ^ 2 * k q ^ (2 * l + 1)) +
        q ^ (4 * l) • (e q ^ 2 * k q ^ (2 * l)) := by
  have h := hopfSquare_e_pow_mul_k_pow q 2 l
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hbin21 : TauCeti.quantumBinomial q 2 1 = q + q⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl,
      TauCeti.quantumBinomial_succ_succ]
    simp
  have h0 : 0 * (2 - 0 + 2 * l) = 0 := zero_mul _
  have h1 : 1 * (2 - 1 + 2 * l) = 1 + 2 * l := by omega
  have h2 : 2 * (2 - 2 + 2 * l) = 4 * l := by omega
  have hk0 : 2 * l + 2 - 0 = 2 * l + 2 := Nat.sub_zero _
  have hk1 : 2 * l + 2 - 1 = 2 * l + 1 := Nat.succ_sub_one _
  have hk2 : 2 * l + 2 - 2 = 2 * l := Nat.add_sub_cancel _ 2
  rw [h0, h1, h2, hk0, hk1, hk2, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one,
    one_smul, hbin21, TauCeti.quantumBinomial_self, mul_one] at h
  exact h

/-- **Section 4 line 477 erratum counterexample**: at `q = 2` and `l = 1`, the true `(2, 2)`
basis coefficient of `Ψ²(E^2 K)` is `2^4 = 16`, whereas line 477 displays `q^{2(4l)} = 2^8 = 256`,
so the displayed expression differs from `Ψ²(E^2 K)` in `PosBorel 2`. -/
theorem line477_typo_counterexample :
    let _ : Fact ((2 : ℝ) ≠ 0) := ⟨two_ne_zero⟩
    (posBorelBasis 2).repr
        (Bialgebra.hopfSquare ℝ (PosBorel 2) (e 2 ^ 2 * k 2 ^ 1)) (2, 2) = 16 ∧
      (2 : ℝ) ^ (2 * (4 * 1)) = 256 ∧
      Bialgebra.hopfSquare ℝ (PosBorel 2) (e 2 ^ 2 * k 2 ^ 1) ≠
        e 2 ^ 2 * k 2 ^ 4 + ((2 : ℝ) ^ 3 * (2 + (2 : ℝ)⁻¹)) • (e 2 ^ 2 * k 2 ^ 3) +
          (2 : ℝ) ^ (2 * (4 * 1)) • (e 2 ^ 2 * k 2 ^ 2) := by
  let _ : Fact ((2 : ℝ) ≠ 0) := ⟨two_ne_zero⟩
  have hval : Bialgebra.hopfSquare ℝ (PosBorel 2) (e 2 ^ 2 * k 2 ^ 1) =
      posBorelBasis 2 (2, 4) + ((2 : ℝ) ^ 3 * (2 + (2 : ℝ)⁻¹)) • posBorelBasis 2 (2, 3) +
        (16 : ℝ) • posBorelBasis 2 (2, 2) := by
    rw [hopfSquare_e_sq_mul_k_pow 2 1]
    simp only [posBorelBasis_apply]
    norm_num
  have hcoeff : (posBorelBasis 2).repr
      (Bialgebra.hopfSquare ℝ (PosBorel 2) (e 2 ^ 2 * k 2 ^ 1)) (2, 2) = 16 := by
    rw [hval, map_add, map_add, map_smul, map_smul,
      Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  refine ⟨hcoeff, by norm_num, fun heq ↦ ?_⟩
  have hc := congrArg (fun x ↦ (posBorelBasis 2).repr x (2, 2)) heq
  have h24 : e (2 : ℝ) ^ 2 * k 2 ^ 4 = posBorelBasis 2 (2, 4) := (posBorelBasis_apply 2 2 4).symm
  have h23 : e (2 : ℝ) ^ 2 * k 2 ^ 3 = posBorelBasis 2 (2, 3) := (posBorelBasis_apply 2 2 3).symm
  have h22 : e (2 : ℝ) ^ 2 * k 2 ^ 2 = posBorelBasis 2 (2, 2) := (posBorelBasis_apply 2 2 2).symm
  rw [hcoeff, h24, h23, h22, map_add, map_add, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self] at hc
  simp at hc
  norm_num at hc

end PosBorel

namespace RealUqSl2

/-- **Exact `i = 2` Hopf square formula in `RealUqSl2 q`**:
`Ψ²(E^2 K^l) = E^2 K^{2l+2} + q^{1+2l}(q + q⁻¹) E^2 K^{2l+1} + q^{4l} E^2 K^{2l}`. -/
theorem hopfSquare_e_sq_mul_k_pow (q : ℝ) [Fact (q ≠ 0)] (l : ℕ) :
    Bialgebra.hopfSquare ℝ (RealUqSl2 q) (e q ^ 2 * k q ^ l) =
      e q ^ 2 * k q ^ (2 * l + 2) +
        (q ^ (1 + 2 * l) * (q + q⁻¹)) • (e q ^ 2 * k q ^ (2 * l + 1)) +
        q ^ (4 * l) • (e q ^ 2 * k q ^ (2 * l)) := by
  have h := hopfSquare_e_pow_mul_k_pow q 2 l
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hbin21 : TauCeti.quantumBinomial q 2 1 = q + q⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl,
      TauCeti.quantumBinomial_succ_succ]
    simp
  have h0 : 0 * (2 - 0 + 2 * l) = 0 := zero_mul _
  have h1 : 1 * (2 - 1 + 2 * l) = 1 + 2 * l := by omega
  have h2 : 2 * (2 - 2 + 2 * l) = 4 * l := by omega
  have hk0 : 2 * l + 2 - 0 = 2 * l + 2 := Nat.sub_zero _
  have hk1 : 2 * l + 2 - 1 = 2 * l + 1 := Nat.succ_sub_one _
  have hk2 : 2 * l + 2 - 2 = 2 * l := Nat.add_sub_cancel _ 2
  rw [h0, h1, h2, hk0, hk1, hk2, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one,
    one_smul, hbin21, TauCeti.quantumBinomial_self, mul_one] at h
  exact h

end RealUqSl2

end Papers.arxiv_2510_05298

end

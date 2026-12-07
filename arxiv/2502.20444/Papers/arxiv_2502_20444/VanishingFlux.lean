module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vanishing-Flux OSV Reformulation and Exact M2-Brane Charge

Formalizes Section 7 and Appendix A of Luca Cassia and
Kiril Hristov, *Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`): 4d $\mathcal{N}=2$ prepotentials and $\mathbb{C} \times \mathrm{CY}_3$
constant maps (Section 7.1), mixed-ensemble black-hole free energy and the fibration OSV
reformulation vs. original OSV at higher genus (Section 7.2), and the 8-form anomaly polynomial
$I_8 = -c_4(TX_\circ)/24$, exact M2-brane charge, and wrapped-brane flux balance (Appendix A).

## Main declarations

- `prepotentialTwoDeriv`, `prepotentialFourDeriv`, `prepotentialCombined`
- `productCtimesCY3Volume`, `productCtimesCY3GenFun`, `productCtimesCY3ConstMapZero`,
  `productCtimesCY3ConstMapOne`, `productCtimesCY3ConstMapHigher`
- `osvBlackHoleFreeEnergy`, `osvSpindleParam`, `osvShiftedEpsPlus`, `osvShiftedEpsMinus`,
  `osvFibrationGenFun`, `osvFibrationConstMapZero`, `osvFibrationConstMapOne`,
  `osvFibrationConstMapHigher`, `originalOSVConstMapHigher`
- `anomalyPolynomial8`, `anomalyPolynomial8LiteralSign`, `anomalyCounterexampleRoots`,
  `exactM2Charge`, `exactM2ChargeTorsionless`, `wrappedDivisorFlux`, `wrappedPoleFluxPlus`,
  `wrappedPoleFluxMinus`, `wrappedChargeShift`, `exactWrappedDivisorCharge`,
  `exactWrappedPoleChargePlus`, `exactWrappedPoleChargeMinus`,
  `isCalabiYauCharge_fibrationChargeMatrix_iff`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 7 & Appendix A):
  `\label{eq:2derprep}`,
  `\label{eq:M2chargeSi}`.

## Formalization Notes

- In `main.tex` (`arXiv:2502.20444v4`, Appendix A, line 2479),
  $I_8$ has a leading minus sign $-\frac{1}{2 \cdot 4!}(\frac{1}{4}p_1^2 - p_2)$ opposite to the
  Vafa–Witten sign $+\frac{1}{2 \cdot 4!}(\frac{1}{4}p_1^2 - p_2)$; under $c_1(TX_\circ) = 0$,
  line 2479 gives $+c_4/24$ instead of $-c_4/24$ (line 2491 and `\label{eq:QM2}`). Here
  `anomalyPolynomial8` uses the corrected sign and `anomalyPolynomial8LiteralSign_counterexample`
  verifies the discrepancy on `![1, -1, 2, -2]`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Minkowski Vacuum and 4d Prepotentials (Section 7.1) -/

section MinkowskiPrepotential

/-- Two-derivative 4d $\mathcal{N}=2$ prepotential
$F^{2\partial}(X) = \frac{1}{6} C_{abc} \frac{X^a X^b X^c}{X^0}$. -/
def prepotentialTwoDeriv {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (X0 : ℂ) (X : Fin m → ℂ) : ℂ :=
  (1 / 6 : ℂ) * (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * X a * X b * X c) / X0
theorem prepotentialTwoDeriv_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (X0 : ℂ)
    (X : Fin m → ℂ) : prepotentialTwoDeriv C X0 X = (1 / 6 : ℂ) *
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * X a * X b * X c) / X0 := rfl

/-- Degree-2 homogeneity of `prepotentialTwoDeriv` under $X \mapsto s X$ for $s \neq 0$. -/
theorem prepotentialTwoDeriv_smul {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ)
    {s : ℂ} (hs : s ≠ 0) (X0 : ℂ) (X : Fin m → ℂ) :
    prepotentialTwoDeriv C (s * X0) (fun a ↦ s * X a) = s ^ 2 * prepotentialTwoDeriv C X0 X := by
  simp only [prepotentialTwoDeriv_def]
  have hsum : (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      C a b c * (s * X a) * (s * X b) * (s * X c)) =
      s ^ 3 * ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * X a * X b * X c := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, show (1 / 6 : ℂ) * (s ^ 3 * ∑ a, ∑ b, ∑ c, C a b c * X a * X b * X c) / (s * X0) =
    (s * (s ^ 2 * ((1 / 6 : ℂ) * ∑ a, ∑ b, ∑ c, C a b c * X a * X b * X c))) / (s * X0) by ring,
    mul_div_mul_left _ _ hs]; ring

/-- Four-derivative prepotential $F^{4\partial}(X; \hat{A}) = \frac{1}{24}
\frac{\sum_a b_a X^a}{X^0} \hat{A}$. -/
def prepotentialFourDeriv {m : ℕ} (b : Fin m → ℂ) (X0 : ℂ) (X : Fin m → ℂ) (Ahat : ℂ) : ℂ :=
  (1 / 24 : ℂ) * (∑ a : Fin m, b a * X a) / X0 * Ahat
theorem prepotentialFourDeriv_def {m : ℕ} (b : Fin m → ℂ) (X0 : ℂ) (X : Fin m → ℂ) (Ahat : ℂ) :
    prepotentialFourDeriv b X0 X Ahat = (1 / 24 : ℂ) * (∑ a : Fin m, b a * X a) / X0 * Ahat := rfl

/-- Degree-0 homogeneity of `prepotentialFourDeriv` under $X \mapsto s X$ for $s \neq 0$. -/
theorem prepotentialFourDeriv_smul {m : ℕ} (b : Fin m → ℂ) {s : ℂ} (hs : s ≠ 0)
    (X0 : ℂ) (X : Fin m → ℂ) (Ahat : ℂ) :
    prepotentialFourDeriv b (s * X0) (fun a ↦ s * X a) Ahat =
      prepotentialFourDeriv b X0 X Ahat := by
  simp only [prepotentialFourDeriv_def]
  have hsum : (∑ a : Fin m, b a * (s * X a)) = s * ∑ a : Fin m, b a * X a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, show (1 / 24 : ℂ) * (s * ∑ a, b a * X a) / (s * X0) =
    (s * ((1 / 24 : ℂ) * ∑ a, b a * X a)) / (s * X0) by ring, mul_div_mul_left _ _ hs]

/-- Additivity of `prepotentialFourDeriv` in $\hat{A}$. -/
theorem prepotentialFourDeriv_add_right {m : ℕ} (b : Fin m → ℂ) (X0 : ℂ) (X : Fin m → ℂ)
    (Ahat₁ Ahat₂ : ℂ) : prepotentialFourDeriv b X0 X (Ahat₁ + Ahat₂) =
      prepotentialFourDeriv b X0 X Ahat₁ + prepotentialFourDeriv b X0 X Ahat₂ := by
  simp only [prepotentialFourDeriv_def]; ring

/-- Scalar homogeneity of `prepotentialFourDeriv` in $\hat{A}$. -/
theorem prepotentialFourDeriv_smul_right {m : ℕ} (b : Fin m → ℂ) (X0 : ℂ) (X : Fin m → ℂ)
    (c Ahat : ℂ) :
    prepotentialFourDeriv b X0 X (c * Ahat) = c * prepotentialFourDeriv b X0 X Ahat := by
  simp only [prepotentialFourDeriv_def]; ring

/-- Combined two- and four-derivative prepotential (`main.tex` line 2298). -/
def prepotentialCombined {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (b : Fin m → ℂ)
    (X0 : ℂ) (X : Fin m → ℂ) (Ahat : ℂ) : ℂ :=
  prepotentialTwoDeriv C X0 X + prepotentialFourDeriv b X0 X Ahat
theorem prepotentialCombined_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (b : Fin m → ℂ)
    (X0 : ℂ) (X : Fin m → ℂ) (Ahat : ℂ) : prepotentialCombined C b X0 X Ahat =
      prepotentialTwoDeriv C X0 X + prepotentialFourDeriv b X0 X Ahat := rfl

private lemma jkPoles_complexLine : jkPoles (0 : Matrix (Fin 0) (Fin 1) ℝ) ![] = {∅} := by
  ext I; rw [mem_jkPoles_iff, isJKPole_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hI, _⟩ ↦ Finset.card_eq_zero.mp hI, ?_⟩
  rintro rfl
  exact ⟨Finset.card_empty, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun b ↦ Fin.elim0 b⟩

/-- Equivariant volume $\mathrm{vol}_{\mathbb{C}}(\epsilon_0) = \epsilon_0^{-1}$. -/
theorem equivariantVolume_complexLine (ε0 : ℝ) :
    equivariantVolume (0 : Matrix (Fin 0) (Fin 1) ℝ) ![] ![] ![ε0] = ε0⁻¹ := by
  rw [equivariantVolume_def, jkResidue_def, jkPoles_complexLine, Finset.sum_singleton,
    poleResidueTerm_of_card_eq _ Finset.card_empty]
  simp [Matrix.det_isEmpty, Finset.sdiff_empty, equivChernRoot_def]

/-- Equivariant generating function $\mathbb{V}_{\mathbb{C}}(\lambda^0, \epsilon_0) =
\mathrm{e}^{\epsilon_0 \lambda^0}/\epsilon_0$. -/
theorem equivariantIntersectionGenFun_complexLine (lam0 ε0 : ℝ) :
    equivariantIntersectionGenFun (0 : Matrix (Fin 0) (Fin 1) ℝ) ![] ![lam0] ![ε0] =
      Real.exp (ε0 * lam0) / ε0 := by
  rw [equivariantIntersectionGenFun_def, jkResidue_def, jkPoles_complexLine, Finset.sum_singleton,
    poleResidueTerm_of_card_eq _ Finset.card_empty]
  simp [Matrix.det_isEmpty, Finset.sdiff_empty, equivChernRoot_def, div_eq_mul_inv]

/-- Partially toric equivariant volume of $\mathbb{C} \times \mathrm{CY}_3$. -/
def productCtimesCY3Volume {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ) (t : Fin m → ℝ) : ℝ :=
  ε0⁻¹ * classicalConstMapZero C t
theorem productCtimesCY3Volume_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : productCtimesCY3Volume C ε0 t = ε0⁻¹ * classicalConstMapZero C t := rfl

/-- Triple-intersection expansion of `productCtimesCY3Volume`. -/
theorem productCtimesCY3Volume_eq {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : productCtimesCY3Volume C ε0 t =
      (1 / (6 * ε0)) * ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * t a * t b * t c := by
  rw [productCtimesCY3Volume_def, classicalConstMapZero_def]
  simp only [one_div, _root_.mul_inv_rev]; ring

/-- $\lambda^0$-parametrized equivariant volume $\mathbb{V}_{\mathbb{C} \times \mathrm{CY}_3}$. -/
def productCtimesCY3GenFun {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (lam0 ε0 : ℝ)
    (t : Fin m → ℝ) : ℝ := (Real.exp (ε0 * lam0) / ε0) * classicalConstMapZero C t
theorem productCtimesCY3GenFun_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (lam0 ε0 : ℝ)
    (t : Fin m → ℝ) : productCtimesCY3GenFun C lam0 ε0 t =
      (Real.exp (ε0 * lam0) / ε0) * classicalConstMapZero C t := rfl

/-- Genus-zero constant-map term $N_{0,0}^{\mathbb{C} \times \mathrm{CY}_3}$
(`main.tex` lines 2219–2223). -/
def productCtimesCY3ConstMapZero {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : ℝ := ε0⁻¹ * classicalConstMapZero C t
theorem productCtimesCY3ConstMapZero_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : productCtimesCY3ConstMapZero C ε0 t = ε0⁻¹ * classicalConstMapZero C t := rfl

/-- Genus-one term $N_{1,0}^{\mathbb{C} \times \mathrm{CY}_3}$ (`main.tex` line 2234). -/
def productCtimesCY3ConstMapOne {m : ℕ} (b : Fin m → ℝ) (ε0 : ℝ) (t : Fin m → ℝ) : ℝ :=
  ε0⁻¹ * classicalConstMapOne b t
theorem productCtimesCY3ConstMapOne_def {m : ℕ} (b : Fin m → ℝ) (ε0 : ℝ) (t : Fin m → ℝ) :
    productCtimesCY3ConstMapOne b ε0 t = ε0⁻¹ * classicalConstMapOne b t := rfl

/-- Higher-genus constant-map term $N_{\mathfrak{g},0}^{\mathbb{C} \times \mathrm{CY}_3}$
(`main.tex` lines 2244–2247, used for $\mathfrak{g} > 1$). -/
def productCtimesCY3ConstMapHigher (chi : ℝ) (g : ℕ) (ε0 : ℝ) : ℝ :=
  ε0⁻¹ * classicalConstMapHigher chi g
theorem productCtimesCY3ConstMapHigher_def (chi : ℝ) (g : ℕ) (ε0 : ℝ) :
    productCtimesCY3ConstMapHigher chi g ε0 = ε0⁻¹ * classicalConstMapHigher chi g := rfl

/-- Evaluating `productCtimesCY3GenFun` at $\lambda^0 = 0$ gives `productCtimesCY3ConstMapZero`. -/
theorem productCtimesCY3GenFun_zero_lam0 {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : productCtimesCY3GenFun C 0 ε0 t = productCtimesCY3ConstMapZero C ε0 t := by
  rw [productCtimesCY3GenFun_def, mul_zero, Real.exp_zero, one_div,
    productCtimesCY3ConstMapZero_def]

/-- Power-series expansion of `productCtimesCY3GenFun` in $\lambda^0$. -/
theorem productCtimesCY3GenFun_hasSum_lam0 {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ)
    (lam0 ε0 : ℝ) (t : Fin m → ℝ) :
    HasSum (fun k : ℕ ↦ ((ε0 * lam0) ^ k / (k.factorial : ℝ)) *
        productCtimesCY3ConstMapZero C ε0 t) (productCtimesCY3GenFun C lam0 ε0 t) := by
  have hexp : HasSum (fun k : ℕ ↦ (ε0 * lam0) ^ k / (k.factorial : ℝ)) (Real.exp (ε0 * lam0)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (ε0 * lam0)).hasSum
  simpa only [productCtimesCY3GenFun_def, productCtimesCY3ConstMapZero_def, div_eq_mul_inv,
    mul_assoc, mul_left_comm] using hexp.mul_right (productCtimesCY3ConstMapZero C ε0 t)

/-- Match of $N_{0,0}^{\mathbb{C} \times \mathrm{CY}_3}$ with $F^{2\partial}$
(`main.tex` line 2225). -/
theorem productCtimesCY3ConstMapZero_coe {m : ℕ} (C : Fin m → Fin m → Fin m → ℝ) (ε0 : ℝ)
    (t : Fin m → ℝ) : (productCtimesCY3ConstMapZero C ε0 t : ℂ) =
      prepotentialTwoDeriv (fun a b c ↦ (C a b c : ℂ)) (ε0 : ℂ) (fun a ↦ (t a : ℂ)) := by
  rw [productCtimesCY3ConstMapZero_def, classicalConstMapZero_def, prepotentialTwoDeriv_def]
  push_cast; ring

/-- Match of $N_{1,0}^{\mathbb{C} \times \mathrm{CY}_3}$ with $F^{4\partial}$
(`main.tex` lines 2234–2236). -/
theorem productCtimesCY3ConstMapOne_coe {m : ℕ} (b : Fin m → ℝ) (ε0 : ℝ) (t : Fin m → ℝ) :
    (productCtimesCY3ConstMapOne b ε0 t : ℂ) =
      prepotentialFourDeriv (fun a ↦ (b a : ℂ)) (ε0 : ℂ) (fun a ↦ (t a : ℂ)) 1 := by
  rw [productCtimesCY3ConstMapOne_def, classicalConstMapOne_def, prepotentialFourDeriv_def]
  push_cast; ring

/-- Explicit Bernoulli expansion of $N_{\mathfrak{g},0}^{\mathbb{C} \times \mathrm{CY}_3}$
(`main.tex` lines 2244–2247, used for $\mathfrak{g} > 1$). -/
theorem productCtimesCY3ConstMapHigher_eq_bernoulli (chi : ℝ) (g : ℕ) (ε0 : ℝ) :
    productCtimesCY3ConstMapHigher chi g ε0 = |(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ)) *
      (|(bernoulli (2 * g - 2) : ℝ)| / (2 * (g : ℝ) - 2)) *
      (-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ) * (chi / ε0) := by
  rw [productCtimesCY3ConstMapHigher_def, classicalConstMapHigher_def, hodgeIntegralCube_def]; ring

end MinkowskiPrepotential

/-! ### 2. Black Holes and Reformulation of the OSV Conjecture (Section 7.2) -/

section OSVReformulation

/-- Mixed-ensemble black-hole free energy $I_{\mathrm{BH}}(\chi, p) = \frac{1}{2\pi\mathrm{i}}
(F(\chi - \pi\mathrm{i}p; 1) - F(\chi + \pi\mathrm{i}p; 1))$. -/
def osvBlackHoleFreeEnergy {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (b : Fin m → ℂ)
    (χ0 p0 : ℂ) (χ p : Fin m → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    (prepotentialCombined C b (χ0 - Real.pi * Complex.I * p0)
        (fun a ↦ χ a - Real.pi * Complex.I * p a) 1 -
      prepotentialCombined C b (χ0 + Real.pi * Complex.I * p0)
        (fun a ↦ χ a + Real.pi * Complex.I * p a) 1)
theorem osvBlackHoleFreeEnergy_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (b : Fin m → ℂ)
    (χ0 p0 : ℂ) (χ p : Fin m → ℂ) : osvBlackHoleFreeEnergy C b χ0 p0 χ p =
      (2 * Real.pi * Complex.I)⁻¹ * (prepotentialCombined C b (χ0 - Real.pi * Complex.I * p0)
          (fun a ↦ χ a - Real.pi * Complex.I * p a) 1 -
        prepotentialCombined C b (χ0 + Real.pi * Complex.I * p0)
          (fun a ↦ χ a + Real.pi * Complex.I * p a) 1) := rfl

/-- Base $\mathbb{P}^1$ equivariant parameter $\bar{\nu} = a \epsilon_- - b \epsilon_+$
(`main.tex` line 2322). -/
def osvSpindleParam (a b εPlus εMinus : ℂ) : ℂ := a * εMinus - b * εPlus
theorem osvSpindleParam_def (a b εPlus εMinus : ℂ) :
    osvSpindleParam a b εPlus εMinus = a * εMinus - b * εPlus := rfl

/-- North-pole shifted parameter $\epsilon_0^+ := \epsilon_0 + \frac{p^0}{b}\epsilon_+$
(`main.tex` line 2326). -/
def osvShiftedEpsPlus (ε0 p0 b εPlus : ℂ) : ℂ := ε0 + (p0 / b) * εPlus
theorem osvShiftedEpsPlus_def (ε0 p0 b εPlus : ℂ) :
    osvShiftedEpsPlus ε0 p0 b εPlus = ε0 + (p0 / b) * εPlus := rfl

/-- South-pole shifted parameter $\epsilon_0^- := \epsilon_0 + \frac{p^0}{a}\epsilon_-$
(`main.tex` line 2325). -/
def osvShiftedEpsMinus (ε0 p0 a εMinus : ℂ) : ℂ := ε0 + (p0 / a) * εMinus
theorem osvShiftedEpsMinus_def (ε0 p0 a εMinus : ℂ) :
    osvShiftedEpsMinus ε0 p0 a εMinus = ε0 + (p0 / a) * εMinus := rfl

/-- Equivariant volume $\mathbb{V}_Y(\lambda, \epsilon, t)$ with shifted parameters
$\lambda_\pm^0$ (`\label{eq:OSVequivol}`, `main.tex` lines 2320–2328). -/
def osvFibrationGenFun {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ)
    (a b εPlus εMinus lam0 lamPlus lamMinus ε0 p0 : ℂ) (tPlus tMinus : Fin m → ℂ) : ℂ :=
  let ν := osvSpindleParam a b εPlus εMinus
  let eP := osvShiftedEpsPlus ε0 p0 b εPlus
  let eM := osvShiftedEpsMinus ε0 p0 a εMinus
  ν⁻¹ * (Complex.exp (eP * (lam0 + ν / (a * eP) * lamMinus)) * prepotentialTwoDeriv C eP tPlus -
    Complex.exp (eM * (lam0 - ν / (b * eM) * lamPlus)) * prepotentialTwoDeriv C eM tMinus)
theorem osvFibrationGenFun_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ)
    (a b εPlus εMinus lam0 lamPlus lamMinus ε0 p0 : ℂ) (tPlus tMinus : Fin m → ℂ) :
    osvFibrationGenFun C a b εPlus εMinus lam0 lamPlus lamMinus ε0 p0 tPlus tMinus =
      (osvSpindleParam a b εPlus εMinus)⁻¹ *
        (Complex.exp (osvShiftedEpsPlus ε0 p0 b εPlus * (lam0 + osvSpindleParam a b εPlus εMinus
            / (a * osvShiftedEpsPlus ε0 p0 b εPlus) * lamMinus)) *
          prepotentialTwoDeriv C (osvShiftedEpsPlus ε0 p0 b εPlus) tPlus -
        Complex.exp (osvShiftedEpsMinus ε0 p0 a εMinus * (lam0 - osvSpindleParam a b εPlus εMinus
            / (b * osvShiftedEpsMinus ε0 p0 a εMinus) * lamPlus)) *
          prepotentialTwoDeriv C (osvShiftedEpsMinus ε0 p0 a εMinus) tMinus) := rfl

/-- Untwisted supersymmetry value $\bar{\nu} = 2\pi\mathrm{i}$. -/
theorem osvSpindleParam_untwisted :
    osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I) =
      2 * Real.pi * Complex.I := by rw [osvSpindleParam_def]; ring

/-- Under untwisted supersymmetry, $\epsilon_0^+ = \epsilon_0 - \pi \mathrm{i} p^0$. -/
theorem osvShiftedEpsPlus_untwisted (ε0 p0 : ℂ) :
    osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I) = ε0 - Real.pi * Complex.I * p0 := by
  rw [osvShiftedEpsPlus_def]; ring

/-- Under untwisted supersymmetry, $\epsilon_0^- = \epsilon_0 + \pi \mathrm{i} p^0$. -/
theorem osvShiftedEpsMinus_untwisted (ε0 p0 : ℂ) :
    osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I) = ε0 + Real.pi * Complex.I * p0 := by
  rw [osvShiftedEpsMinus_def]; ring

/-- Genus-zero constant-map contribution $N_{0,0}^Y(\epsilon_0, t^a)$ (`main.tex` line 2346). -/
def osvFibrationConstMapZero {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : ℂ :=
  (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
    (prepotentialTwoDeriv C (osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I)) tPlus -
      prepotentialTwoDeriv C (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I)) tMinus)
theorem osvFibrationConstMapZero_def {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : osvFibrationConstMapZero C ε0 p0 tPlus tMinus =
      (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
        (prepotentialTwoDeriv C (osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I)) tPlus -
          prepotentialTwoDeriv C (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I)) tMinus) := rfl

/-- Genus-one constant-map contribution $N_{1,0}^Y(\epsilon_0, t^a)$ (`main.tex` line 2352). -/
def osvFibrationConstMapOne {m : ℕ} (b : Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : ℂ :=
  (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
    (prepotentialFourDeriv b (osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I)) tPlus 1 -
      prepotentialFourDeriv b (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I)) tMinus 1)
theorem osvFibrationConstMapOne_def {m : ℕ} (b : Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : osvFibrationConstMapOne b ε0 p0 tPlus tMinus =
      (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
        (prepotentialFourDeriv b (osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I)) tPlus 1 -
          prepotentialFourDeriv b (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I)) tMinus 1) :=
  rfl

/-- Higher-genus constant-map contribution $N_{\mathfrak{g},0}^Y(\epsilon_0)$
(`main.tex` lines 2378–2379, used for $\mathfrak{g} > 1$). -/
def osvFibrationConstMapHigher (chi : ℂ) (g : ℕ) (ε0 p0 : ℂ) : ℂ :=
  (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
    (((classicalConstMapHigher 1 g : ℝ) : ℂ) * chi *
      ((osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I))⁻¹ -
        (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I))⁻¹))
theorem osvFibrationConstMapHigher_def (chi : ℂ) (g : ℕ) (ε0 p0 : ℂ) :
    osvFibrationConstMapHigher chi g ε0 p0 =
      (osvSpindleParam 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I))⁻¹ *
        (((classicalConstMapHigher 1 g : ℝ) : ℂ) * chi *
          ((osvShiftedEpsPlus ε0 p0 (-1) (Real.pi * Complex.I))⁻¹ -
            (osvShiftedEpsMinus ε0 p0 1 (Real.pi * Complex.I))⁻¹)) := rfl

/-- Evaluating `osvFibrationGenFun` at $\lambda^0 = \lambda^\pm = 0$ gives
`osvFibrationConstMapZero`. -/
theorem osvFibrationGenFun_zero_lam {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) :
    osvFibrationGenFun C 1 (-1) (Real.pi * Complex.I) (Real.pi * Complex.I)
        0 0 0 ε0 p0 tPlus tMinus = osvFibrationConstMapZero C ε0 p0 tPlus tMinus := by
  simp [osvFibrationGenFun_def, osvFibrationConstMapZero_def]

/-- Explicit expression for $N_{0,0}^Y(\epsilon_0, t^a)$ (`main.tex` line 2346). -/
theorem osvFibrationConstMapZero_eq {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : osvFibrationConstMapZero C ε0 p0 tPlus tMinus =
      (12 * Real.pi * Complex.I)⁻¹ *
        ((∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * tPlus a * tPlus b * tPlus c) /
            (ε0 - Real.pi * Complex.I * p0) -
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, C a b c * tMinus a * tMinus b * tMinus c) /
            (ε0 + Real.pi * Complex.I * p0)) := by
  rw [osvFibrationConstMapZero_def, osvSpindleParam_untwisted, osvShiftedEpsPlus_untwisted,
    osvShiftedEpsMinus_untwisted, prepotentialTwoDeriv_def, prepotentialTwoDeriv_def]; ring

/-- Explicit expression for $N_{1,0}^Y(\epsilon_0, t^a)$ (`main.tex` line 2352). -/
theorem osvFibrationConstMapOne_eq {m : ℕ} (b : Fin m → ℂ) (ε0 p0 : ℂ)
    (tPlus tMinus : Fin m → ℂ) : osvFibrationConstMapOne b ε0 p0 tPlus tMinus =
      (48 * Real.pi * Complex.I)⁻¹ *
        ((∑ a : Fin m, b a * tPlus a) / (ε0 - Real.pi * Complex.I * p0) -
          (∑ a : Fin m, b a * tMinus a) / (ε0 + Real.pi * Complex.I * p0)) := by
  rw [osvFibrationConstMapOne_def, osvSpindleParam_untwisted, osvShiftedEpsPlus_untwisted,
    osvShiftedEpsMinus_untwisted, prepotentialFourDeriv_def, prepotentialFourDeriv_def]; ring

/-- Main OSV reformulation identity: under $t_\pm^a = \chi^a \mp \pi\mathrm{i}p^a$ and
$\epsilon_0 = \chi^0$, $I_{\mathrm{BH}}(\chi, p) = N_{0,0}^Y + N_{1,0}^Y$. -/
theorem osvBlackHoleFreeEnergy_eq_constMaps {m : ℕ} (C : Fin m → Fin m → Fin m → ℂ)
    (b : Fin m → ℂ) (χ0 p0 : ℂ) (χ p : Fin m → ℂ) :
    osvBlackHoleFreeEnergy C b χ0 p0 χ p =
      osvFibrationConstMapZero C χ0 p0 (fun a ↦ χ a - Real.pi * Complex.I * p a)
          (fun a ↦ χ a + Real.pi * Complex.I * p a) +
        osvFibrationConstMapOne b χ0 p0 (fun a ↦ χ a - Real.pi * Complex.I * p a)
          (fun a ↦ χ a + Real.pi * Complex.I * p a) := by
  rw [osvBlackHoleFreeEnergy_def, prepotentialCombined_def, prepotentialCombined_def,
    osvFibrationConstMapZero_def, osvFibrationConstMapOne_def, osvSpindleParam_untwisted,
    osvShiftedEpsPlus_untwisted, osvShiftedEpsMinus_untwisted]; ring

private lemma sq_add_pi_sq_mul_sq (ε0 p0 : ℂ) : ε0 ^ 2 + (Real.pi : ℂ) ^ 2 * p0 ^ 2 =
    (ε0 - Real.pi * Complex.I * p0) * (ε0 + Real.pi * Complex.I * p0) := by
  calc ε0 ^ 2 + (Real.pi : ℂ) ^ 2 * p0 ^ 2
    _ = ε0 ^ 2 - (Real.pi * Complex.I * p0) ^ 2 := by rw [mul_pow, mul_pow, Complex.I_sq]; ring
    _ = (ε0 - Real.pi * Complex.I * p0) * (ε0 + Real.pi * Complex.I * p0) := by ring

private lemma real_add_pi_mul_I_ne_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : ℂ) + Real.pi * Complex.I * (b : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, sub_self, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
  exact (mul_eq_zero.mp him).elim Real.pi_ne_zero (fun hb ↦ hab.elim (· hre) (· hb))

/-- Higher-genus rational simplification of $N_{\mathfrak{g},0}^Y(\epsilon_0)$
(`main.tex` lines 2378–2382) for $\epsilon_0 \mp \pi\mathrm{i}p^0 \neq 0$. -/
theorem osvFibrationConstMapHigher_eq (chi : ℂ) (g : ℕ) {ε0 p0 : ℂ}
    (hplus : ε0 - Real.pi * Complex.I * p0 ≠ 0) (hminus : ε0 + Real.pi * Complex.I * p0 ≠ 0) :
    osvFibrationConstMapHigher chi g ε0 p0 = ((|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ)) *
      (|(bernoulli (2 * g - 2) : ℝ)| / (2 * (g : ℝ) - 2)) *
      (-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ) : ℝ) : ℂ) *
      (p0 * chi / (ε0 ^ 2 + (Real.pi : ℂ) ^ 2 * p0 ^ 2)) := by
  rw [osvFibrationConstMapHigher_def, osvSpindleParam_untwisted, osvShiftedEpsPlus_untwisted,
    osvShiftedEpsMinus_untwisted, classicalConstMapHigher_def, hodgeIntegralCube_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((ε0 - Real.pi * Complex.I * p0)⁻¹ - (ε0 + Real.pi * Complex.I * p0)⁻¹) =
      p0 / (ε0 ^ 2 + (Real.pi : ℂ) ^ 2 * p0 ^ 2) := by
    rw [sq_add_pi_sq_mul_sq]; field_simp [hpi, Complex.I_ne_zero, hplus, hminus]; ring
  push_cast
  calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (((-1 : ℂ) ^ g * ((1 : ℂ) / 2) *
      (|(bernoulli (2 * g) : ℝ)| / (2 * (g : ℂ)) * (|(bernoulli (2 * g - 2) : ℝ)| /
        (2 * (g : ℂ) - 2)) * (((2 * g - 2).factorial : ℂ))⁻¹) * chi) *
      ((ε0 - Real.pi * Complex.I * p0)⁻¹ - (ε0 + Real.pi * Complex.I * p0)⁻¹))
    _ = (|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℂ)) * (|(bernoulli (2 * g - 2) : ℝ)| /
          (2 * (g : ℂ) - 2)) * (-1 : ℂ) ^ g / ((2 * g - 2).factorial : ℂ)) *
        (chi * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((ε0 - Real.pi * Complex.I * p0)⁻¹ - (ε0 + Real.pi * Complex.I * p0)⁻¹))) := by ring
    _ = _ := by rw [hdiff]; ring

/-- Real specialization of `osvFibrationConstMapHigher_eq` for $(\epsilon_0, p^0) \neq (0, 0)$. -/
theorem osvFibrationConstMapHigher_real (chi : ℂ) (g : ℕ) {ε0 p0 : ℝ} (hne : ε0 ≠ 0 ∨ p0 ≠ 0) :
    osvFibrationConstMapHigher chi g (ε0 : ℂ) (p0 : ℂ) =
      ((|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ)) *
          (|(bernoulli (2 * g - 2) : ℝ)| / (2 * (g : ℝ) - 2)) *
          (-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ) : ℝ) : ℂ) *
        ((p0 : ℂ) * chi / ((ε0 : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (p0 : ℂ) ^ 2)) := by
  have hplus : (ε0 : ℂ) - Real.pi * Complex.I * (p0 : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using real_add_pi_mul_I_ne_zero (a := ε0) (b := -p0) (by simpa using hne)
  exact osvFibrationConstMapHigher_eq chi g hplus (real_add_pi_mul_I_ne_zero hne)

/-- Higher-genus constant-map term in the original 10d OSV formula (`\label{eq:originalOSV}`,
`main.tex` lines 203 and 2306–2311), with $g_s = (\chi^0 \mp \pi \mathrm{i} p^0)^{-1}$. -/
def originalOSVConstMapHigher (chi : ℂ) (g : ℕ) (χ0 p0 : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (((χ0 - Real.pi * Complex.I * p0)⁻¹) ^ (2 * g - 2) -
    ((χ0 + Real.pi * Complex.I * p0)⁻¹) ^ (2 * g - 2)) * ((classicalConstMapHigher 1 g : ℝ) : ℂ) *
    chi
theorem originalOSVConstMapHigher_def (chi : ℂ) (g : ℕ) (χ0 p0 : ℂ) :
    originalOSVConstMapHigher chi g χ0 p0 = (2 * Real.pi * Complex.I)⁻¹ *
      (((χ0 - Real.pi * Complex.I * p0)⁻¹) ^ (2 * g - 2) -
        ((χ0 + Real.pi * Complex.I * p0)⁻¹) ^ (2 * g - 2)) *
      ((classicalConstMapHigher 1 g : ℝ) : ℂ) * chi := rfl

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two,
    hb3] at h; linarith

/-- Explicit evaluation $N_{2,0}^{\mathrm{CY}_3}(\chi = 1) = \frac{1}{5760}$ at genus 2. -/
theorem classicalConstMapHigher_one_two : classicalConstMapHigher 1 2 = 1 / 5760 := by
  rw [classicalConstMapHigher_def, hodgeIntegralCube_def]; norm_num [bernoulli_two, bernoulli_four]

/-- Genus-two rational expression for `originalOSVConstMapHigher` when
$\chi^0 \mp \pi\mathrm{i}p^0 \neq 0$. -/
theorem originalOSVConstMapHigher_genus_two_eq (chi : ℂ) {χ0 p0 : ℂ}
    (hplus : χ0 - Real.pi * Complex.I * p0 ≠ 0) (hminus : χ0 + Real.pi * Complex.I * p0 ≠ 0) :
    originalOSVConstMapHigher chi 2 χ0 p0 =
      (1 / 5760 : ℂ) * (2 * χ0 * p0 * chi / (χ0 ^ 2 + (Real.pi : ℂ) ^ 2 * p0 ^ 2) ^ 2) := by
  rw [originalOSVConstMapHigher_def, classicalConstMapHigher_one_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 * 2 - 2 : ℕ) = 2 := rfl
  rw [h2, sq_add_pi_sq_mul_sq]; push_cast
  field_simp [hpi, Complex.I_ne_zero, hplus, hminus]; ring

/-- Concrete genus-two witness showing inequivalence of `\label{eq:originalOSV}` and
`\label{eq:finalformnewOSV}` (`main.tex` line 2384). -/
theorem originalOSVConstMapHigher_ne_osvFibrationConstMapHigher_genus_two :
    originalOSVConstMapHigher 1 2 1 1 ≠ osvFibrationConstMapHigher 1 2 1 1 := by
  have hplus : (1 : ℂ) - Real.pi * Complex.I * 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using real_add_pi_mul_I_ne_zero (a := 1) (b := -1) (Or.inl one_ne_zero)
  have hminus : (1 : ℂ) + Real.pi * Complex.I * 1 ≠ 0 :=
    real_add_pi_mul_I_ne_zero (a := 1) (b := 1) (Or.inl one_ne_zero)
  rw [originalOSVConstMapHigher_genus_two_eq 1 hplus hminus,
    osvFibrationConstMapHigher_eq 1 2 hplus hminus]
  have hc : (|(bernoulli (2 * 2) : ℝ)| / (4 * ((2 : ℕ) : ℝ)) * (|(bernoulli (2 * 2 - 2) : ℝ)| /
      (2 * ((2 : ℕ) : ℝ) - 2)) * (-1 : ℝ) ^ 2 / ((2 * 2 - 2).factorial : ℝ)) = 1 / 5760 := by
    norm_num [bernoulli_two, bernoulli_four]
  rw [hc]; intro heq
  have hre := congrArg Complex.re heq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : (0 : ℝ) < 1 + Real.pi ^ 2 := by positivity
  simp only [one_pow, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_ofNat, Complex.ofReal_re] at hre
  have hlin : (2 : ℝ) / (1 + Real.pi ^ 2) ^ 2 = 1 / (1 + Real.pi ^ 2) := by linarith
  have hsq : 1 + Real.pi ^ 2 = 2 := by field_simp [hpos.ne'] at hlin; linarith
  nlinarith

end OSVReformulation

/-! ### 3. 8-Form Anomaly Polynomial and Exact M2-Brane Charge (Appendix A) -/

section AnomalyAndM2Charge

/-- Under $c_1(x) = 0$, the first Pontryagin class satisfies $p_1(x) = -2 c_2(x)$. -/
theorem pontryaginClass_one_of_hasTrivialFirstChern {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) [hx : HasTrivialFirstChern x] : pontryaginClass x 1 = -(2 * chernClass x 2) := by
  have h := hx.chernCharPow_two_add_two_mul_chernClass_two_eq_zero
  rw [← pontryaginClass_one_eq_chernCharPow_two] at h; linear_combination h

/-- Universal Pontryagin-Chern identity $p_2(x) = c_2(x)^2 - 2 c_1(x) c_3(x) + 2 c_4(x)$. -/
theorem pontryaginClass_two_eq {ι R : Type*} [Fintype ι] [CommRing R] (x : ι → R) :
    pontryaginClass x 2 =
      chernClass x 2 ^ 2 - 2 * chernClass x 1 * chernClass x 3 + 2 * chernClass x 4 := by
  have hev := chernClass_sumElim_neg_even x 2
  rw [show (2 * 2 : ℕ) = 4 by rfl, chernClass_sumElim,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ chernClass x a * chernClass (-x) b)] at hev
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    chernClass_neg, chernClass_zero] at hev
  linear_combination -hev

/-- Under $c_1(x) = 0$, the second Pontryagin class reduces to $p_2(x) = c_2(x)^2 + 2 c_4(x)$. -/
theorem pontryaginClass_two_of_hasTrivialFirstChern {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) [hx : HasTrivialFirstChern x] :
    pontryaginClass x 2 = chernClass x 2 ^ 2 + 2 * chernClass x 4 := by
  rw [pontryaginClass_two_eq, chernClass_one, hx.firstChernClass_eq_zero]; ring

/-- Repaired 8-form anomaly polynomial $I_8 = +\frac{1}{48}(\frac{1}{4}p_1^2 - p_2)$
(`main.tex` line 2491). -/
def anomalyPolynomial8 {R : Type*} [CommRing R] [Algebra ℚ R] (p1 p2 : R) : R :=
  algebraMap ℚ R (1 / 48) * (algebraMap ℚ R (1 / 4) * p1 ^ 2 - p2)
theorem anomalyPolynomial8_def {R : Type*} [CommRing R] [Algebra ℚ R] (p1 p2 : R) :
    anomalyPolynomial8 p1 p2 =
      algebraMap ℚ R (1 / 48) * (algebraMap ℚ R (1 / 4) * p1 ^ 2 - p2) := rfl

/-- Literal sign printed in `main.tex` line 2479: $-\frac{1}{48}(\frac{1}{4}p_1^2 - p_2)$. -/
def anomalyPolynomial8LiteralSign {R : Type*} [CommRing R] [Algebra ℚ R] (p1 p2 : R) : R :=
  -anomalyPolynomial8 p1 p2
theorem anomalyPolynomial8LiteralSign_def {R : Type*} [CommRing R] [Algebra ℚ R] (p1 p2 : R) :
    anomalyPolynomial8LiteralSign p1 p2 = -anomalyPolynomial8 p1 p2 := rfl

/-- Calabi–Yau anomaly reduction $I_8(\mathbb{R}^3 \times X_\circ) = -\frac{1}{24} c_4(X_\circ)$
for stabilized Chern roots `Sum.elim (0 : Fin 3 → R) x` (`main.tex` lines 2488–2493). -/
theorem anomalyPolynomial8_sumElim_zero_left {ι R : Type*} [Fintype ι] [CommRing R]
    [Algebra ℚ R] (x : ι → R) [HasTrivialFirstChern x] :
    anomalyPolynomial8 (pontryaginClass (Sum.elim (0 : Fin 3 → R) x) 1)
        (pontryaginClass (Sum.elim (0 : Fin 3 → R) x) 2) =
      -algebraMap ℚ R (1 / 24) * chernClass x 4 := by
  rw [anomalyPolynomial8_def, pontryaginClass_sumElim_zero_left, pontryaginClass_sumElim_zero_left,
    pontryaginClass_one_of_hasTrivialFirstChern, pontryaginClass_two_of_hasTrivialFirstChern]
  have hc4 : algebraMap ℚ R (1 / 4) * (4 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have h24 : algebraMap ℚ R (1 / 48) * (2 : R) = algebraMap ℚ R (1 / 24) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  linear_combination (algebraMap ℚ R (1 / 48) * chernClass x 2 ^ 2) * hc4 - chernClass x 4 * h24

/-- Calabi–Yau 4-fold specialization $I_8 = -c_4(TX_\circ)/24$ via `topChernClass x`. -/
theorem anomalyPolynomial8_sumElim_zero_left_top {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 4 → R) [HasTrivialFirstChern x] :
    anomalyPolynomial8 (pontryaginClass (Sum.elim (0 : Fin 3 → R) x) 1)
        (pontryaginClass (Sum.elim (0 : Fin 3 → R) x) 2) =
      -algebraMap ℚ R (1 / 24) * topChernClass x := by
  rw [anomalyPolynomial8_sumElim_zero_left, ← chernClass_card, Fintype.card_fin]

/-- Concrete Calabi–Yau fourfold Chern roots `(1, -1, 2, -2)` witnessing the line 2479 vs. 2491
sign discrepancy. -/
def anomalyCounterexampleRoots : Fin 4 → ℚ := ![1, -1, 2, -2]
theorem anomalyCounterexampleRoots_def : anomalyCounterexampleRoots = ![1, -1, 2, -2] := rfl

/-- `anomalyCounterexampleRoots` satisfies the Calabi–Yau condition $c_1 = 0$. -/
theorem hasTrivialFirstChern_anomalyCounterexampleRoots :
    HasTrivialFirstChern anomalyCounterexampleRoots := by
  rw [hasTrivialFirstChern_iff, firstChernClass_def, Fin.sum_univ_four,
    anomalyCounterexampleRoots_def]; norm_num

/-- Non-vanishing top Chern class $c_4 = 4$ on `anomalyCounterexampleRoots`. -/
theorem chernClass_four_anomalyCounterexampleRoots :
    chernClass anomalyCounterexampleRoots 4 = 4 := by
  have hc : chernClass anomalyCounterexampleRoots 4 = topChernClass anomalyCounterexampleRoots := by
    simpa [Fintype.card_fin] using chernClass_card anomalyCounterexampleRoots
  rw [hc, topChernClass_def, Fin.prod_univ_four, anomalyCounterexampleRoots_def]; norm_num

/-- Disproof showing `anomalyPolynomial8LiteralSign` (`main.tex` line 2479) gives
$1/6 \neq -1/6 = -c_4/24$ (`main.tex` line 2491) on `anomalyCounterexampleRoots`. -/
theorem anomalyPolynomial8LiteralSign_counterexample :
    anomalyPolynomial8LiteralSign
        (pontryaginClass (Sum.elim (0 : Fin 3 → ℚ) anomalyCounterexampleRoots) 1)
        (pontryaginClass (Sum.elim (0 : Fin 3 → ℚ) anomalyCounterexampleRoots) 2) ≠
      -(1 / 24 : ℚ) * chernClass anomalyCounterexampleRoots 4 ∧
      anomalyPolynomial8LiteralSign (pontryaginClass anomalyCounterexampleRoots 1)
        (pontryaginClass anomalyCounterexampleRoots 2) = 1 / 6 ∧
      -(1 / 24 : ℚ) * chernClass anomalyCounterexampleRoots 4 = -1 / 6 := by
  have hx := hasTrivialFirstChern_anomalyCounterexampleRoots
  have hrep := anomalyPolynomial8_sumElim_zero_left anomalyCounterexampleRoots
  simp only [Algebra.algebraMap_self, RingHom.id_apply,
    chernClass_four_anomalyCounterexampleRoots] at hrep
  have hlit : anomalyPolynomial8LiteralSign (pontryaginClass anomalyCounterexampleRoots 1)
      (pontryaginClass anomalyCounterexampleRoots 2) = 1 / 6 := by
    simpa only [pontryaginClass_sumElim_zero_left] using
      show anomalyPolynomial8LiteralSign
          (pontryaginClass (Sum.elim (0 : Fin 3 → ℚ) anomalyCounterexampleRoots) 1)
          (pontryaginClass (Sum.elim (0 : Fin 3 → ℚ) anomalyCounterexampleRoots) 2) = 1 / 6 by
        rw [anomalyPolynomial8LiteralSign_def, hrep]; norm_num
  have hc4 : -(1 / 24 : ℚ) * chernClass anomalyCounterexampleRoots 4 = -1 / 6 := by
    rw [chernClass_four_anomalyCounterexampleRoots]; norm_num
  refine ⟨?_, hlit, hc4⟩
  rw [pontryaginClass_sumElim_zero_left, pontryaginClass_sumElim_zero_left, hlit, hc4]; norm_num

/-- Exact M2-brane charge $N_{\mathrm{M2}} = N - \frac{\chi(X)}{24}
- \frac{1}{2(2\pi l_P)^6}\int_X F_4 \wedge F_4$. -/
def exactM2Charge (N chi torsionIntegral : ℝ) : ℝ := N - chi / 24 - torsionIntegral
theorem exactM2Charge_def (N chi torsionIntegral : ℝ) :
    exactM2Charge N chi torsionIntegral = N - chi / 24 - torsionIntegral := rfl

/-- Torsionless exact M2-brane charge $N_{\mathrm{M2}} = N - \chi(X)/24$ (`main.tex` line 2515). -/
def exactM2ChargeTorsionless (N chi : ℝ) : ℝ := N - chi / 24
theorem exactM2ChargeTorsionless_def (N chi : ℝ) :
    exactM2ChargeTorsionless N chi = N - chi / 24 := rfl

/-- Zero discrete torsion reduces `exactM2Charge` to `exactM2ChargeTorsionless`. -/
theorem exactM2Charge_zero_torsion (N chi : ℝ) :
    exactM2Charge N chi 0 = exactM2ChargeTorsionless N chi := by
  rw [exactM2Charge_def, exactM2ChargeTorsionless_def, sub_zero]

/-- Derivation of `exactM2Charge` from the $C_3$ equation of motion. -/
theorem exactM2Charge_eq_add_anomalyPolynomial8 {N chi torsionIntegral : ℝ}
    (x : Fin 4 → ℝ) [HasTrivialFirstChern x] (hchi : topChernClass x = chi) :
    N + anomalyPolynomial8 (pontryaginClass (Sum.elim (0 : Fin 3 → ℝ) x) 1)
        (pontryaginClass (Sum.elim (0 : Fin 3 → ℝ) x) 2) - torsionIntegral =
      exactM2Charge N chi torsionIntegral := by
  rw [anomalyPolynomial8_sumElim_zero_left_top, hchi, exactM2Charge_def]
  norm_num [Algebra.algebraMap_eq_smul_one]; ring

/-- Two-derivative wrapped M2-brane flux $n_i N$ on $S_i$. -/
def wrappedDivisorFlux {R : Type*} [Mul R] {d : ℕ} (n : Fin d → R) (i : Fin d) (N : R) : R :=
  n i * N
theorem wrappedDivisorFlux_def {R : Type*} [Mul R] {d : ℕ} (n : Fin d → R) (i : Fin d) (N : R) :
    wrappedDivisorFlux n i N = n i * N := rfl

/-- Two-derivative wrapped M2-brane flux $-a N$ on $S_+$ (`main.tex` line 2531). -/
def wrappedPoleFluxPlus {R : Type*} [Ring R] (a N : R) : R := -a * N
theorem wrappedPoleFluxPlus_def {R : Type*} [Ring R] (a N : R) :
    wrappedPoleFluxPlus a N = -a * N := rfl

/-- Two-derivative wrapped M2-brane flux $-b N$ on $S_-$ (`main.tex` line 2533). -/
def wrappedPoleFluxMinus {R : Type*} [Ring R] (b N : R) : R := -b * N
theorem wrappedPoleFluxMinus_def {R : Type*} [Ring R] (b N : R) :
    wrappedPoleFluxMinus b N = -b * N := rfl

/-- Total two-derivative wrapped flux over all toric divisors over $\mathbb{WP}^1_{a,b}$. -/
theorem wrappedFlux_sum_eq {R : Type*} [Ring R] {d : ℕ} (n : Fin d → R) (a b N : R) :
    (∑ i : Fin d, wrappedDivisorFlux n i N) + wrappedPoleFluxPlus a N + wrappedPoleFluxMinus b N =
      (∑ i : Fin d, n i - a - b) * N := by
  simp only [wrappedDivisorFlux_def, wrappedPoleFluxPlus_def, wrappedPoleFluxMinus_def,
    sub_eq_add_neg, add_mul, neg_mul, ← Finset.sum_mul]

/-- Vanishing characterization of the total wrapped two-derivative flux (`main.tex` line 2535). -/
theorem wrappedFlux_sum_eq_zero_iff {R : Type*} [Ring R] {d : ℕ} (n : Fin d → R) (a b N : R) :
    (∑ i : Fin d, wrappedDivisorFlux n i N) + wrappedPoleFluxPlus a N +
        wrappedPoleFluxMinus b N = 0 ↔ (∑ i : Fin d, n i - a - b) * N = 0 := by
  rw [wrappedFlux_sum_eq]

/-- Vanishing of total wrapped flux under the Calabi–Yau fibration condition $\sum_i n_i = a + b$
(`\label{eq:CYforY}`, `main.tex` line 2535). -/
theorem wrappedFlux_sum_eq_zero_of_cy {R : Type*} [Ring R] {d : ℕ} (n : Fin d → R) (a b N : R)
    (hcy : ∑ i : Fin d, n i = a + b) : (∑ i : Fin d, wrappedDivisorFlux n i N) +
      wrappedPoleFluxPlus a N + wrappedPoleFluxMinus b N = 0 := by
  rw [wrappedFlux_sum_eq, hcy]; simp

/-- Equivalence between `IsCalabiYauCharge` on `fibrationChargeMatrix` and $\sum_i n_i = a + b$
(`\label{eq:CYforY}`, `main.tex` lines 1635 and 2535). -/
theorem isCalabiYauCharge_fibrationChargeMatrix_iff {d : ℕ} (n : Fin d → ℝ) (a b : ℝ) :
    IsCalabiYauCharge (fibrationChargeMatrix n a b) ↔ ∑ i : Fin d, n i = a + b := by
  rw [isCalabiYauCharge_iff, Fin.forall_fin_one]
  simp only [fibrationChargeMatrix_def, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, Fin.sum_univ_two, Finset.sum_neg_distrib, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- Anomaly shift $\delta = -\frac{1}{24} \int_y c_4(TY)$ for a wrapped-brane divisor $y$
(`main.tex` lines 2550, 2555). -/
def wrappedChargeShift (c4Integral : ℝ) : ℝ := -(1 / 24 : ℝ) * c4Integral

theorem wrappedChargeShift_def (c4Integral : ℝ) :
    wrappedChargeShift c4Integral = -(1 / 24 : ℝ) * c4Integral := rfl

/-- On a Calabi–Yau fourfold with Chern roots `x` (`HasTrivialFirstChern x`), the wrapped charge
shift $-\frac{1}{24} c_4(TY)$ equals the 8-form anomaly polynomial $I_8(\mathbb{R}^3 \times Y)$
(`main.tex` lines 2491, 2550). -/
theorem wrappedChargeShift_eq_anomalyPolynomial8 (x : Fin 4 → ℝ) [HasTrivialFirstChern x] :
    wrappedChargeShift (topChernClass x) =
      anomalyPolynomial8 (pontryaginClass (Sum.elim (0 : Fin 3 → ℝ) x) 1)
        (pontryaginClass (Sum.elim (0 : Fin 3 → ℝ) x) 2) := by
  rw [anomalyPolynomial8_sumElim_zero_left_top, wrappedChargeShift_def]
  norm_num [Algebra.algebraMap_eq_smul_one]

/-- Exact wrapped M2-brane charge $N_{\mathrm{M2}, i} = n_i N + \delta_i$ on $S_i$
(`main.tex` line 2539). -/
def exactWrappedDivisorCharge {d : ℕ} (n δ : Fin d → ℝ) (i : Fin d) (N : ℝ) : ℝ :=
  wrappedDivisorFlux n i N + δ i

theorem exactWrappedDivisorCharge_def {d : ℕ} (n δ : Fin d → ℝ) (i : Fin d) (N : ℝ) :
    exactWrappedDivisorCharge n δ i N = n i * N + δ i := rfl

/-- Exact wrapped M2-brane charge $N_{\mathrm{M2}, +} = -a N + \delta_+$ on $S_+$
(`main.tex` line 2539). -/
def exactWrappedPoleChargePlus (a δPlus N : ℝ) : ℝ := wrappedPoleFluxPlus a N + δPlus

theorem exactWrappedPoleChargePlus_def (a δPlus N : ℝ) :
    exactWrappedPoleChargePlus a δPlus N = -a * N + δPlus := rfl

/-- Exact wrapped M2-brane charge $N_{\mathrm{M2}, -} = -b N + \delta_-$ on $S_-$
(`main.tex` line 2539). -/
def exactWrappedPoleChargeMinus (b δMinus N : ℝ) : ℝ := wrappedPoleFluxMinus b N + δMinus

theorem exactWrappedPoleChargeMinus_def (b δMinus N : ℝ) :
    exactWrappedPoleChargeMinus b δMinus N = -b * N + δMinus := rfl

/-- Under the Calabi–Yau fibration condition $\sum_i n_i = a + b$, the two-derivative fluxes
cancel in the total exact wrapped M2-brane charge, leaving the sum of anomaly shifts
(`main.tex` lines 2535–2540). -/
theorem exactWrappedCharge_sum_eq_of_cy {d : ℕ} (n δ : Fin d → ℝ) (a b δPlus δMinus N : ℝ)
    (hcy : ∑ i : Fin d, n i = a + b) :
    (∑ i : Fin d, exactWrappedDivisorCharge n δ i N) +
        exactWrappedPoleChargePlus a δPlus N + exactWrappedPoleChargeMinus b δMinus N =
      (∑ i : Fin d, δ i) + δPlus + δMinus := by
  have hflux := wrappedFlux_sum_eq_zero_of_cy n a b N hcy
  simp only [exactWrappedDivisorCharge, exactWrappedPoleChargePlus, exactWrappedPoleChargeMinus,
    Finset.sum_add_distrib]
  linarith

/-- Total exact wrapped M2-brane charge with $c_4(TY)$ divisor shifts
$\delta_i = -\frac{1}{24}\int_{y_i} c_4(TY)$, $\delta_\pm = -\frac{1}{24}\int_{y_\pm} c_4(TY)$
(`main.tex` lines 2550–2555). -/
theorem exactWrappedCharge_sum_c4_eq_of_cy {d : ℕ} (n c4 : Fin d → ℝ) (a b c4Plus c4Minus N : ℝ)
    (hcy : ∑ i : Fin d, n i = a + b) :
    (∑ i : Fin d, exactWrappedDivisorCharge n (fun j ↦ wrappedChargeShift (c4 j)) i N) +
        exactWrappedPoleChargePlus a (wrappedChargeShift c4Plus) N +
        exactWrappedPoleChargeMinus b (wrappedChargeShift c4Minus) N =
      -(1 / 24 : ℝ) * ((∑ i : Fin d, c4 i) + c4Plus + c4Minus) := by
  rw [exactWrappedCharge_sum_eq_of_cy n _ a b _ _ N hcy]
  simp only [wrappedChargeShift_def, ← Finset.mul_sum]; ring

end AnomalyAndM2Charge

end Papers.arxiv_2502_20444

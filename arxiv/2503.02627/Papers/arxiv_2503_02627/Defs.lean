module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Stable.Basic
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2503_02627.FourierCharFun

/-!
# Linear Statistics, Stable Laws, and Cumulant Conventions

This module defines the smoothed linear statistics $T_r^0$ and $T_r^1$ of independently perturbed
lattices, the canonical dimension-$1$ Euclidean/Schwartz equivalences, the symmetric
$\alpha$-stable law in the paper's $2\pi$-characteristic-function convention, and the block-count
partition formula for cumulants from Section 1.2 and Section 1.4 of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear
statistics of independently perturbed lattices*, `arXiv:2503.02627v1`.

## Main declarations

- `Papers.arxiv_2503_02627.nonStatLinearStat`, `Papers.arxiv_2503_02627.statLinearStat`,
  `Papers.arxiv_2503_02627.linearStat`, `Papers.arxiv_2503_02627.nonStatLinearStat1D`,
  `Papers.arxiv_2503_02627.statLinearStat1D`: smoothed linear statistics $T_r^0$ and $T_r^1$ of
  non-stationary and stationary independently perturbed lattices.
- `Papers.arxiv_2503_02627.euclideanOneEquiv`, `Papers.arxiv_2503_02627.schwartzOneEquiv`:
  canonical dimension-$1$ equivalences linking `EuclideanSpace ℝ (Fin 1)` and `ℝ`.
- `Papers.arxiv_2503_02627.paperStableMeasure`: the symmetric $\alpha$-stable law on $\mathbb{R}$
  whose $2\pi$-characteristic function at scale $s$ is $k \mapsto e^{-|s k|^\alpha}$.
- `Papers.arxiv_2503_02627.diagCumulant_eq_sum_card_parts`: equivalence between
  `ProbabilityTheory.diagCumulant` and Eq. (4) grouped by block count
  $n \in \{1, \dots, m\}$.

## Source correspondence

- `main.tex`:
  - Section 1.2, Eq. (2):
    `nonStatLinearStat`, `statLinearStat`, `linearStat`, `nonStatLinearStat1D`,
    `statLinearStat1D`, `paperStableMeasure`, `perturbationCharFun1D_id_paperStableMeasure`.
  - Section 1.4, Eq. (4):
    `diagCumulant_eq_sum_card_parts`.
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Perturbed Lattice Linear Statistics $T_r^0$ and $T_r^1$ -/

/-- Non-stationary perturbed lattice linear statistic
$T_r^0 = \sum_{x \in \mathbb{Z}^d} f((x + \xi_x) / r)$. -/
noncomputable def nonStatLinearStat {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω) : ℝ :=
  ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + ξ x ω))

theorem nonStatLinearStat_def {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω) :
    nonStatLinearStat f ξ r ω = ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + ξ x ω)) := by rfl

/-- Stationary perturbed lattice linear statistic
$T_r^1 = \sum_{x \in \mathbb{Z}^d} f((x + U + \xi_x) / r)$. -/
noncomputable def statLinearStat {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω) : ℝ :=
  ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + U ω + ξ x ω))

theorem statLinearStat_def {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω) :
    statLinearStat f ξ U r ω =
      ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + U ω + ξ x ω)) := by rfl

/-- Unified family $T_r^i$ ($i \in \{0, 1\}$ via `Fin 2`) from Eq. (1). -/
noncomputable def linearStat {d : ℕ} {Ω : Type*} (i : Fin 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (ω : Ω) : ℝ :=
  Fin.cases (nonStatLinearStat f ξ r ω) (fun _ ↦ statLinearStat f ξ U r ω) i

@[simp]
theorem linearStat_zero {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    linearStat 0 f ξ U r = nonStatLinearStat f ξ r := by
  ext ω; rfl

@[simp]
theorem linearStat_one {d : ℕ} {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    linearStat 1 f ξ U r = statLinearStat f ξ U r := by
  ext ω; rfl

/-- One-dimensional non-stationary perturbed lattice linear statistic
$T_r^0 = \sum_{x \in \mathbb{Z}} f((x + \xi_x) / r)$. -/
noncomputable def nonStatLinearStat1D {Ω : Type*}
    (f : 𝓢(ℝ, ℝ)) (ξ : ℤ → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑' x : ℤ, f (((x : ℝ) + ξ x ω) / r)

theorem nonStatLinearStat1D_def {Ω : Type*}
    (f : 𝓢(ℝ, ℝ)) (ξ : ℤ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    nonStatLinearStat1D f ξ r ω = ∑' x : ℤ, f (((x : ℝ) + ξ x ω) / r) := by rfl

/-- One-dimensional stationary perturbed lattice linear statistic
$T_r^1 = \sum_{x \in \mathbb{Z}} f((x + U + \xi_x) / r)$. -/
noncomputable def statLinearStat1D {Ω : Type*}
    (f : 𝓢(ℝ, ℝ)) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑' x : ℤ, f (((x : ℝ) + U ω + ξ x ω) / r)

theorem statLinearStat1D_def {Ω : Type*}
    (f : 𝓢(ℝ, ℝ)) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ) (r : ℝ) (ω : Ω) :
    statLinearStat1D f ξ U r ω = ∑' x : ℤ, f (((x : ℝ) + U ω + ξ x ω) / r) := by rfl

/-! ### 2. Dimension-1 Euclidean Equivalence and $\alpha$-Stable Law -/

/-- Canonical linear isometry `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
noncomputable def euclideanOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun v := v 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv v := by apply PiLp.ext; intro j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    rfl

@[simp]
theorem euclideanOneEquiv_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanOneEquiv v = v 0 := by rfl

@[simp]
theorem euclideanOneEquiv_symm_apply (t : ℝ) (j : Fin 1) :
    euclideanOneEquiv.symm t j = t := by rfl

/-- Canonical continuous linear equivalence `𝓢(EuclideanSpace ℝ (Fin 1), ℝ) ≃L[ℝ] 𝓢(ℝ, ℝ)`. -/
noncomputable def schwartzOneEquiv : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) ≃L[ℝ] 𝓢(ℝ, ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      euclideanOneEquiv.symm.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      euclideanOneEquiv.toContinuousLinearEquiv)
    (fun f ↦ by
      ext v
      simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
      apply congrArg f
      apply PiLp.ext; intro j; fin_cases j; rfl)
    (fun g ↦ by
      ext t
      simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply])

@[simp]
theorem schwartzOneEquiv_apply (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) (t : ℝ) :
    schwartzOneEquiv f t = f (euclideanOneEquiv.symm t) := by rfl

@[simp]
theorem schwartzOneEquiv_symm_apply (g : 𝓢(ℝ, ℝ)) (v : EuclideanSpace ℝ (Fin 1)) :
    schwartzOneEquiv.symm g v = g (v 0) := by rfl

theorem nonStatLinearStat_dim_one_eq {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ))
    (ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)) (r : ℝ) (ω : Ω) :
    nonStatLinearStat f ξ r ω =
      nonStatLinearStat1D (schwartzOneEquiv f) (fun z ω' ↦ ξ (fun _ ↦ z) ω' 0) r ω := by
  rw [nonStatLinearStat_def, nonStatLinearStat1D_def]
  rw [← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  dsimp only [Equiv.funUnique_apply, schwartzOneEquiv_apply]
  apply congrArg f
  apply PiLp.ext
  intro j
  fin_cases j
  have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
  simp [hx, div_eq_inv_mul]; ring

theorem statLinearStat_dim_one_eq {Ω : Type*}
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ))
    (ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1))
    (U : Ω → EuclideanSpace ℝ (Fin 1)) (r : ℝ) (ω : Ω) :
    statLinearStat f ξ U r ω =
      statLinearStat1D (schwartzOneEquiv f) (fun z ω' ↦ ξ (fun _ ↦ z) ω' 0)
        (fun ω' ↦ U ω' 0) r ω := by
  rw [statLinearStat_def, statLinearStat1D_def]
  rw [← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  dsimp only [Equiv.funUnique_apply, schwartzOneEquiv_apply]
  apply congrArg f
  apply PiLp.ext
  intro j
  fin_cases j
  have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
  simp [hx, div_eq_inv_mul]; ring

/-- Scale conversion $s / (2\pi)$ in `ℝ≥0`. -/
noncomputable def stableTwoPiScale (s : ℝ≥0) : ℝ≥0 :=
  s / ⟨2 * Real.pi, by positivity⟩

@[simp]
theorem coe_stableTwoPiScale (s : ℝ≥0) :
    (stableTwoPiScale s : ℝ) = (s : ℝ) / (2 * Real.pi) := by
  rfl

/-- Symmetric $\alpha$-stable law on $\mathbb{R}$ at scale $s \ge 0$ in the paper's $2\pi$
convention: for $\alpha \in (0, 2]$, $\int_{\mathbb{R}} e^{2\pi i k x}\,\mathrm{d}\mu(x) =
e^{-|s k|^\alpha}$. At $s = 1$, this is the law of $S_\alpha$ in Theorem 1.1(6) and Theorem 4.2. -/
noncomputable def paperStableMeasure (α : ℝ) (s : ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α 0 (stableTwoPiScale s) 0

theorem paperStableMeasure_def (α : ℝ) (s : ℝ≥0) :
    paperStableMeasure α s =
      TauCeti.Probability.stableMeasure α 0 (stableTwoPiScale s) 0 := by rfl

theorem isProbabilityMeasure_paperStableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2) (s : ℝ≥0) :
    IsProbabilityMeasure (paperStableMeasure α s) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) _ 0

/-- Paper $2\pi$-characteristic function of `paperStableMeasure α s` equals
$\exp(-|s k|^\alpha)$. -/
theorem perturbationCharFun1D_id_paperStableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2)
    (s : ℝ≥0) (k : ℝ) :
    perturbationCharFun1D id (paperStableMeasure α s) k =
      Complex.exp (-((|(s : ℝ) * k| ^ α : ℝ) : ℂ)) := by
  rw [perturbationCharFun1D_eq_charFun aemeasurable_id, Measure.map_id, paperStableMeasure_def]
  have hre := TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re hα
    (stableTwoPiScale s) (2 * Real.pi * k)
  have him : (charFun (TauCeti.Probability.stableMeasure α 0
      (stableTwoPiScale s) 0) (2 * Real.pi * k)).im = 0 := by
    rw [TauCeti.Probability.charFun_stableMeasure hα (by norm_num)]
    simp only [zero_mul, Complex.ofReal_zero, zero_add]
    have h0 : (TauCeti.Probability.stableCharacteristicExponent α 0
        ((stableTwoPiScale s : ℝ) * (2 * Real.pi * k))).im = 0 := by
      rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]
      simp
    rw [Complex.exp_im, h0, Real.sin_zero, mul_zero]
  apply Complex.ext
  · rw [hre]
    have hcexp : (Complex.exp (-((|(s : ℝ) * k| ^ α : ℝ) : ℂ))).re =
        Real.exp (-|(s : ℝ) * k| ^ α) := by
      rw [← Complex.ofReal_neg, Complex.exp_ofReal_re]
    rw [hcexp]
    congr 2
    rw [coe_stableTwoPiScale]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  · rw [him, ← Complex.ofReal_neg, Complex.exp_ofReal_im]

/-! ### 3. Cumulant Partition Grouping (`n = 1..m` Blocks) -/

/-- Equivalence between `ProbabilityTheory.diagCumulant m X P` and the paper's
Eq. (3)–(4) grouped by block count $n \in \{1, \dots, m\}$. -/
theorem diagCumulant_eq_sum_card_parts {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    (X : Ω → ℝ) (P : Measure Ω) :
    diagCumulant m X P =
      ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∏ B ∈ Q.parts, ∫ ω, (X ω) ^ B.card ∂P := by
  rw [diagCumulant_def, jointCumulant_eq_sum_finpartition]
  have hprod_eq : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (∏ B ∈ Q.parts, ∫ ω, (∏ _i ∈ B, X ω) ∂P) = ∏ B ∈ Q.parts, ∫ ω, (X ω) ^ B.card ∂P := by
    intro Q
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    simp [Finset.prod_const]
  simp_rw [hprod_eq]
  have hrange : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      Q.parts.card ∈ Finset.Icc 1 m := by
    intro Q
    rw [Finset.mem_Icc]
    have hsum := Q.sum_card_parts
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hcard0 : Q.parts.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hsum
      omega
    · calc Q.parts.card = ∑ _B ∈ Q.parts, 1 := by simp
        _ ≤ ∑ B ∈ Q.parts, B.card :=
            Finset.sum_le_sum fun B hB ↦ Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB)
        _ = m := hsum
  rw [← Finset.sum_fiberwise_of_maps_to fun Q _ ↦ hrange Q]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [(Finset.mem_filter.mp hQ).2]

end Papers.arxiv_2503_02627

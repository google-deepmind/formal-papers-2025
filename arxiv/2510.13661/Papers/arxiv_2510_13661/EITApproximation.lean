module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_13661.Defs

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Pointwise
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Euclidean Information Theory Approximations for Mutual Information

Formalization of locally perturbed probability mass functions and discrete channels, second-order
Taylor expansion of discrete KL divergence, quadratic mutual-information approximations for
$I(U; X)$, $I(U; Y)$, and $I(U; Z)$, and positive homogeneity / scale invariance of the quadratic
EIT-SIC optimization problem for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad
Manjunath, *Local Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.perturbedPMF`,
  `Papers.arxiv_2510_13661.perturbedChannel`,
  `Papers.arxiv_2510_13661.eventually_perturbed_pos`,
  `Papers.arxiv_2510_13661.eventually_perturbed_nonneg`,
  `Papers.arxiv_2510_13661.channelOutputPMF_perturbed_eq`,
  `Papers.arxiv_2510_13661.composeChannel_perturbed_apply`:
  locally perturbed PMFs and channels, local simplex validity around $\epsilon = 0$, exact marginal
  consistency, and Divergence Transfer Matrix propagation through a discrete memoryless channel.
- `Papers.arxiv_2510_13661.discreteKLDiv_perturbed_isBigO`,
  `Papers.arxiv_2510_13661.tendsto_discreteKLDiv_perturbed_div`:
  second-order Taylor expansion $D_{\mathrm{KL}}(Q_X \Vert P_X) = \frac{\epsilon^2}{2}
  \|\mathbf{L}_X\|^2 + O(\epsilon^3)$ and quadratic-ratio limit.
- `Papers.arxiv_2510_13661.approx_IUX_isBigO`,
  `Papers.arxiv_2510_13661.tendsto_perturbed_IUX_div`,
  `Papers.arxiv_2510_13661.approx_IUY_isBigO`,
  `Papers.arxiv_2510_13661.approx_IUY_isBigO_eitObjective`,
  `Papers.arxiv_2510_13661.tendsto_perturbed_IUY_div`,
  `Papers.arxiv_2510_13661.approx_IUZ_isBigO`,
  `Papers.arxiv_2510_13661.approx_IUZ_isBigO_eitObjective`,
  `Papers.arxiv_2510_13661.tendsto_perturbed_IUZ_div`:
  quadratic mutual-information approximations for $I(U; X)$, $I(U; Y)$, and $I(U; Z)$ with
  $O(\epsilon^3)$ remainders and exact $\epsilon \to 0$ rescaled limits.
- `Papers.arxiv_2510_13661.eitOptValueFixedPU_smul`,
  `Papers.arxiv_2510_13661.eitOptValue_smul`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_eitOptValue`:
  positive homogeneity of the quadratic EIT-SIC program and $\epsilon$-invariance of
  `approxLocalSecrecyCapacity`.

## Source correspondence

- Section III-A–III-B (`eq:eit_kl_approx_L`, `eq:eit_dtm_definition_direct`,
  `ath_SIC_EIT_v12.tex:557-660`), Section IV-B Remark 2 (`rem:non_negativity_eit`,
  `ath_SIC_EIT_v12.tex:750-752`), and Appendix A (`ath_SIC_EIT_v12.tex:1200-1311`):
  `perturbedPMF`, `perturbedChannel`, `eventually_perturbed_pos`, `eventually_perturbed_nonneg`,
  `channelOutputPMF_perturbed_eq`, `composeChannel_perturbed_apply`,
  `discreteKLDiv_perturbed_isBigO`.
- Section III-C Lemma 2 (`lem:approx_IUX_formal`, `ath_SIC_EIT_v12.tex:666-674`), Lemma 3
  (`lem:approx_IUY_formal`, `ath_SIC_EIT_v12.tex:678-686`), Lemma 4 (`lem:approx_IUZ_formal`,
  `ath_SIC_EIT_v12.tex:688-696`), and Section IV-A (`ath_SIC_EIT_v12.tex:704-730`):
  `eitObjective_dtmGram_eq`, `approx_IUX_isBigO`, `approx_IUY_isBigO`,
  `approx_IUY_isBigO_eitObjective`, `approx_IUZ_isBigO`, `approx_IUZ_isBigO_eitObjective`.
- Section IV-B Problem 2 (`prob:eit_slic_approximated`, `ath_SIC_EIT_v12.tex:736-748`) and
  Appendix D (`ath_SIC_EIT_v12.tex:1468-1476`):
  `eitOptValueFixedPU_smul`, `eitOptValue_smul`, `approxLocalSecrecyCapacity_eq_eitOptValue`.

## Formalization notes

None in this module; see `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and
`## Refuted Key Results`) for paper-wide notes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open Filter InformationTheory Matrix

namespace Papers.arxiv_2510_13661

/-! ### Perturbed PMFs, Perturbed Channels, Consistency, and DTM Propagation -/

section PerturbedDistributions

variable {U X Y : Type*}

/-- Locally perturbed probability mass function
$Q_X(x) = P_X(x) + \epsilon \sqrt{P_X(x)} L(x)$, valid whenever
$\mathbf{L}^{\mathsf{T}} \sqrt{\mathbf{P}_X} = 0$ and every entry is nonnegative. -/
def perturbedPMF [Fintype X] (pX : PMF X) (L : X → ℝ) (ε : ℝ)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
    have hsum :
        ∑ x : X, ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) = 1 := by
      rw [Finset.sum_add_distrib, pX.sum_toReal_eq_one]
      have hpert :
          ∑ x : X, ε * Real.sqrt (pX x).toReal * L x = ε * (L ⬝ᵥ sqrtVec pX) := by
        simp only [dotProduct, sqrtVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hpert, hL, mul_zero, add_zero]
    rw [hsum, ENNReal.ofReal_one]

/-- Definitional unfolding of `perturbedPMF`. -/
lemma perturbedPMF_def [Fintype X] (pX : PMF X) (L : X → ℝ) (ε : ℝ)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) :
    perturbedPMF pX L ε hL hnn =
      PMF.ofFintype
        (fun x ↦ ENNReal.ofReal ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
          have hsum :
              ∑ x : X, ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) = 1 := by
            rw [Finset.sum_add_distrib, pX.sum_toReal_eq_one]
            have hpert :
                ∑ x : X, ε * Real.sqrt (pX x).toReal * L x = ε * (L ⬝ᵥ sqrtVec pX) := by
              simp only [dotProduct, sqrtVec_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
            rw [hpert, hL, mul_zero, add_zero]
          rw [hsum, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `perturbedPMF`. -/
@[simp]
theorem perturbedPMF_apply [Fintype X] (pX : PMF X) (L : X → ℝ) (ε : ℝ)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) (x : X) :
    perturbedPMF pX L ε hL hnn x =
      ENNReal.ofReal ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) :=
  PMF.ofFintype_apply _ x

/-- Real-valued pointwise evaluation of `perturbedPMF`:
$(Q_X(x)) = P_X(x) + \epsilon \sqrt{P_X(x)} L(x)$. -/
@[grind =]
theorem toReal_perturbedPMF_apply [Fintype X] (pX : PMF X) (L : X → ℝ) (ε : ℝ)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) (x : X) :
    (perturbedPMF pX L ε hL hnn x).toReal =
      (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x := by
  rw [perturbedPMF_apply, ENNReal.toReal_ofReal (hnn x)]

/-- At $\epsilon = 0$, `perturbedPMF` reduces to the reference distribution `pX`. -/
@[simp]
theorem perturbedPMF_zero [Fintype X] (pX : PMF X) (L : X → ℝ)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + (0 : ℝ) * Real.sqrt (pX x).toReal * L x) :
    perturbedPMF pX L 0 hL hnn = pX := by
  ext x
  rw [perturbedPMF_apply]
  simp [ENNReal.ofReal_toReal (pX.apply_ne_top x)]

/-- For a reference PMF in the relative interior of the simplex and a single perturbation vector
`L : X → ℝ`, the perturbed entries remain strictly positive for all sufficiently small `ε`. -/
theorem eventually_perturbed_pos_single [Finite X] (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : X → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : X, 0 < (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x := by
  rw [Filter.eventually_all]
  intro x
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) 0 := by
    fun_prop
  have hval : (0 : ℝ) < (pX x).toReal + (0 : ℝ) * Real.sqrt (pX x).toReal * L x := by
    simpa using hPX x
  exact hcont.eventually (Ioi_mem_nhds hval)

/-- For a reference PMF in the relative interior of the simplex (`∀ x, 0 < (pX x).toReal`) and a
family of perturbation vectors `L : U → X → ℝ`, every perturbed entry is strictly positive on a
neighborhood of `ε = 0`. -/
theorem eventually_perturbed_pos [Finite U] [Finite X] (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : U → X → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u : U, ∀ x : X,
      0 < (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x :=
  Filter.eventually_all.mpr fun u ↦ eventually_perturbed_pos_single pX hPX (L u)

/-- Nonnegativity corollary of `eventually_perturbed_pos`: on a neighborhood of `ε = 0`, all
perturbed entries are nonnegative. -/
theorem eventually_perturbed_nonneg [Finite U] [Finite X] (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : U → X → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u : U, ∀ x : X,
      0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x :=
  (eventually_perturbed_pos pX hPX L).mono fun _ h u x ↦ (h u x).le

/-- Locally perturbed conditional channel $P_{X|U}(x \mid u) = P_X(x) + \epsilon
\sqrt{P_X(x)} L_X(x \mid u)$, falling back to the constant channel `fun _ ↦ pX` outside the valid
perturbation domain. -/
def perturbedChannel [Fintype X] (pX : PMF X) (L : U → X → ℝ) (ε : ℝ) : DiscreteChannel U X := by
  classical
  exact if h : (∀ u, L u ⬝ᵥ sqrtVec pX = 0) ∧
      (∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x) then
    fun u ↦ perturbedPMF pX (L u) ε (h.1 u) (h.2 u)
  else
    fun _ ↦ pX

/-- Definitional unfolding of `perturbedChannel`. -/
lemma perturbedChannel_def [Fintype X] (pX : PMF X) (L : U → X → ℝ) (ε : ℝ) :
    perturbedChannel pX L ε =
      (by
        classical
        exact if h : (∀ u, L u ⬝ᵥ sqrtVec pX = 0) ∧
            (∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x) then
          fun u ↦ perturbedPMF pX (L u) ε (h.1 u) (h.2 u)
        else
          fun _ ↦ pX) := rfl

/-- On the valid domain (orthogonality and pointwise nonnegativity), `perturbedChannel` evaluates to
`perturbedPMF`. -/
theorem perturbedChannel_of_nonneg [Fintype X] (pX : PMF X) (L : U → X → ℝ) (ε : ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x) (u : U) :
    perturbedChannel pX L ε u = perturbedPMF pX (L u) ε (hOrtho u) (hnn u) := by
  rw [perturbedChannel_def, dite_eq_left ⟨hOrtho, hnn⟩]

/-- Real-valued pointwise evaluation of `perturbedChannel` on the valid perturbation domain. -/
theorem toReal_perturbedChannel_apply_of_nonneg [Fintype X] (pX : PMF X) (L : U → X → ℝ) (ε : ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x) (u : U) (x : X) :
    (perturbedChannel pX L ε u x).toReal =
      (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x := by
  rw [perturbedChannel_of_nonneg pX L ε hOrtho hnn u, toReal_perturbedPMF_apply]

/-- At $\epsilon = 0$, `perturbedChannel` equals the constant channel `fun _ ↦ pX`. -/
@[simp]
theorem perturbedChannel_zero [Fintype X] (pX : PMF X) (L : U → X → ℝ) :
    perturbedChannel pX L 0 = fun _ ↦ pX := by
  classical
  rw [perturbedChannel_def]
  split_ifs with h
  · funext u
    exact perturbedPMF_zero pX (L u) (h.1 u) (h.2 u)
  · rfl

/-- Any discrete channel `W` whose rows are local perturbations around `pX` with zero-mean
perturbation family `∑ u, P_U(u) L_u(x) = 0` induces output marginal `pX` exactly. -/
theorem channelOutputPMF_eq_of_perturbed [Fintype U] (pU : PMF U) (pX : PMF X)
    (W : DiscreteChannel U X) (L : U → X → ℝ) (ε : ℝ)
    (hW : ∀ u x, (W u x).toReal = (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    channelOutputPMF pU W = pX := by
  ext x
  refine (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF pU W).apply_ne_top x)
    (pX.apply_ne_top x)).mp ?_
  rw [toReal_channelOutputPMF_apply]
  have hsum :
      ∑ u : U, (pU u).toReal * (W u x).toReal =
        (∑ u : U, (pU u).toReal) * (pX x).toReal +
          ε * Real.sqrt (pX x).toReal * ∑ u : U, (pU u).toReal * L u x := by
    simp_rw [hW, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsum, pU.sum_toReal_eq_one, one_mul, hCons x, mul_zero, add_zero]

/-- Exact marginal consistency for `perturbedChannel`: whenever `∀ x, ∑ u, P_U(u) L_u(x) = 0`,
the induced marginal `channelOutputPMF pU (perturbedChannel pX L ε)` equals `pX` for every
`ε : ℝ`. -/
theorem channelOutputPMF_perturbed_eq [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → X → ℝ) (ε : ℝ) (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    channelOutputPMF pU (perturbedChannel pX L ε) = pX := by
  classical
  by_cases h : (∀ u, L u ⬝ᵥ sqrtVec pX = 0) ∧
      (∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x)
  · exact channelOutputPMF_eq_of_perturbed pU pX (perturbedChannel pX L ε) L ε
      (toReal_perturbedChannel_apply_of_nonneg pX L ε h.1 h.2) hCons
  · have hconst : perturbedChannel pX L ε = fun _ ↦ pX := by
      rw [perturbedChannel_def, dite_eq_right h]
    rw [hconst, channelOutputPMF_def, PMF.bind_const]

/-- Exact Divergence Transfer Matrix propagation of a single perturbed PMF through a discrete
channel `W_Y`: $(Q_X W_Y)(y) = P_Y(y) + \epsilon \sqrt{P_Y(y)} (B_{Y|X} \mathbf{L})(y)$. -/
theorem toReal_channelOutputPMF_perturbedPMF [Fintype X] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : X → ℝ) (ε : ℝ) (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) (y : Y) :
    (channelOutputPMF (perturbedPMF pX L ε hL hnn) W_Y y).toReal =
      (channelOutputPMF pX W_Y y).toReal +
        ε * Real.sqrt (channelOutputPMF pX W_Y y).toReal * (dtm pX W_Y *ᵥ L) y := by
  have hy_ne : Real.sqrt (channelOutputPMF pX W_Y y).toReal ≠ 0 :=
    (Real.sqrt_pos.mpr (hPY y)).ne'
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_perturbedPMF_apply, add_mul, Finset.sum_add_distrib,
    ← toReal_channelOutputPMF_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, dtm_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  field_simp [hy_ne]

/-- Exact Divergence Transfer Matrix propagation for a composed perturbed channel:
$P_{Y|U}(y \mid u) = P_Y(y) + \epsilon \sqrt{P_Y(y)} (B_{Y|X} \mathbf{L}_u)(y)$. -/
theorem composeChannel_perturbed_apply [Fintype X] (pX : PMF X)
    (W_Y : DiscreteChannel X Y) (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : U → X → ℝ) (ε : ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hnn : ∀ u x, 0 ≤ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x)
    (u : U) (y : Y) :
    (composeChannel (perturbedChannel pX L ε) W_Y u y).toReal =
      (channelOutputPMF pX W_Y y).toReal +
        ε * Real.sqrt (channelOutputPMF pX W_Y y).toReal * (dtm pX W_Y *ᵥ L u) y := by
  rw [composeChannel_apply, perturbedChannel_of_nonneg pX L ε hOrtho hnn u]
  exact toReal_channelOutputPMF_perturbedPMF pX W_Y hPY (L u) ε (hOrtho u) (hnn u) y

end PerturbedDistributions

/-! ### Second-order Taylor expansion of discrete KL divergence -/

section KLDivExpansion

variable {X : Type*}

private lemma hasDerivAt_klScalar {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2))
      (Real.log (1 + t) - t) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 t :=
    (hasDerivAt_id t).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
    hadd.log h1t
  have hmul : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
    hadd.mul hlog
  have hquad : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + (2 * t ^ (2 - 1)) / 2) t :=
    (hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)
  convert hmul.sub hquad using 1
  field_simp [h1t]
  ring

private lemma hasDerivAt_klCubicAux {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2) + x ^ 3)
      (Real.log (1 + t) - t + 3 * t ^ 2) t := by
  have h1 := hasDerivAt_klScalar ht
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
  exact h1.add h3

private lemma hasDerivAt_klCubicAux_deriv {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x + 3 * x ^ 2)
      (t * (5 + 6 * t) / (1 + t)) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) 1 t :=
    (hasDerivAt_id t).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
    hadd.log h1t
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x) (1 / (1 + t) - 1) t :=
    hlog.sub (hasDerivAt_id t)
  have hsq : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  convert hlin.add hsq using 1
  field_simp [h1t]
  ring

/-- Elementary second-order remainder bound for $(1 + z) \log(1 + z)$:
for all $z \ge -1/2$, $|(1 + z) \log(1 + z) - (z + z^2 / 2)| \le |z|^3$. -/
private lemma abs_one_add_mul_log_sub_quad_le {z : ℝ} (hz : -1 / 2 ≤ z) :
    |(1 + z) * Real.log (1 + z) - (z + z ^ 2 / 2)| ≤ |z| ^ 3 := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2)
  let v : ℝ → ℝ := fun x ↦ f x + x ^ 3
  let dv : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + 3 * x ^ 2
  have hf_anti : AntitoneOn f (Set.Ici (-1 / 2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun x hx ↦ (hasDerivAt_klScalar (by linarith [Set.mem_Ici.mp hx])).continuousAt
        |>.continuousWithinAt
    · exact fun x hx ↦
        (hasDerivAt_klScalar (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt
          |>.differentiableWithinAt
    · intro x hx
      have hx' : -1 < x := by linarith [Set.mem_Ici.mp (interior_subset hx)]
      rw [(hasDerivAt_klScalar hx').deriv]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]
  have hdv_nonneg : ∀ x ∈ Set.Ici (-1 / 2 : ℝ), 0 ≤ dv x := by
    intro x hx
    have hx' : -1 / 2 ≤ x := Set.mem_Ici.mp hx
    rcases le_total x 0 with hx0 | hx0
    · have hanti : AntitoneOn dv (Set.Icc (-1 / 2 : ℝ) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · exact fun t ht ↦
            (hasDerivAt_klCubicAux_deriv (by linarith [ht.1])).continuousAt.continuousWithinAt
        · exact fun t ht ↦
            (hasDerivAt_klCubicAux_deriv
              (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hasDerivAt_klCubicAux_deriv (by linarith [ht'.1])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg ht'.2 (by linarith [ht'.1])) (by linarith [ht'.1])
      have h0 := hanti ⟨hx', hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
      simpa [dv] using h0
    · have hmono : MonotoneOn dv (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
        · exact fun t ht ↦
            (hasDerivAt_klCubicAux_deriv
              (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
        · exact fun t ht ↦
            (hasDerivAt_klCubicAux_deriv
              (by linarith [Set.mem_Ici.mp (interior_subset ht)])).differentiableAt
                |>.differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
          rw [(hasDerivAt_klCubicAux_deriv (by linarith)).deriv]
          exact div_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
      have h0 := hmono Set.self_mem_Ici hx0 hx0
      simpa [dv] using h0
  have hv_mono : MonotoneOn v (Set.Ici (-1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun x hx ↦
        (hasDerivAt_klCubicAux (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hasDerivAt_klCubicAux
          (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt
            |>.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_klCubicAux (by linarith [Set.mem_Ici.mp (interior_subset hx)])).deriv]
      exact hdv_nonneg x (interior_subset hx)
  have hf0 : f 0 = 0 := by simp [f]
  have hv0 : v 0 = 0 := by simp [v, f]
  have hmem0 : (0 : ℝ) ∈ Set.Ici (-1 / 2 : ℝ) := by norm_num
  have hmemz : z ∈ Set.Ici (-1 / 2 : ℝ) := hz
  rcases le_total z 0 with hz0 | hz0
  · have hfl : 0 ≤ f z := hf0 ▸ hf_anti hmemz hmem0 hz0
    have hvu : v z ≤ 0 := hv0 ▸ hv_mono hmemz hmem0 hz0
    have hfu : f z ≤ -z ^ 3 := by dsimp [v] at hvu; linarith
    rw [abs_of_nonneg hfl, abs_of_nonpos hz0]
    linarith [show (-z) ^ 3 = -z ^ 3 by ring]
  · have hfu : f z ≤ 0 := hf0 ▸ hf_anti hmem0 hmemz hz0
    have hvl : 0 ≤ v z := hv0 ▸ hv_mono hmem0 hmemz hz0
    have hfl : -z ^ 3 ≤ f z := by dsimp [v] at hvl; linarith
    rw [abs_of_nonpos hfu, abs_of_nonneg hz0]
    linarith

/-- Helper converting a cubic `IsBigO` remainder at `0` into an exact `Tendsto` limit after
dividing by `ε ^ 2 / 2` along `𝓝[≠] 0`. -/
private lemma tendsto_div_half_sq_of_isBigO_cube {f : ℝ → ℝ} {c : ℝ}
    (hf : (fun ε : ℝ ↦ f ε - (ε ^ 2 / 2) * c) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) :
    Tendsto (fun ε : ℝ ↦ f ε / (ε ^ 2 / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  rw [Asymptotics.isBigO_iff] at hf
  obtain ⟨C, hC⟩ := hf
  rw [tendsto_sub_nhds_zero_iff.symm]
  have hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖f ε / (ε ^ 2 / 2) - c‖ ≤ (2 * |C|) * |ε| := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hC, self_mem_nhdsWithin] with ε hε hne
    have hε0 : ε ≠ 0 := hne
    have hden_pos : 0 < ε ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hε0) two_pos
    have hdiff : f ε / (ε ^ 2 / 2) - c = (f ε - (ε ^ 2 / 2) * c) / (ε ^ 2 / 2) := by
      field_simp [hden_pos.ne']
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hε
    calc |f ε - ε ^ 2 / 2 * c| / (ε ^ 2 / 2)
        ≤ (C * |ε ^ 3|) / (ε ^ 2 / 2) := div_le_div_of_nonneg_right hε hden_pos.le
      _ ≤ (|C| * |ε ^ 3|) / (ε ^ 2 / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
            hden_pos.le
      _ = (2 * |C|) * |ε| := by
          rw [abs_pow]
          have hsq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
          have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
          calc |C| * |ε| ^ 3 / (ε ^ 2 / 2)
              = |C| * (|ε| ^ 2 * |ε|) / (ε ^ 2 / 2) := by ring
            _ = |C| * (ε ^ 2 * |ε|) / (ε ^ 2 / 2) := by rw [hsq]
            _ = (2 * |C|) * |ε| := by field_simp [hε2]
  have hzero : Tendsto (fun ε : ℝ ↦ (2 * |C|) * |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ (2 * |C|) * |ε|) := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ (2 * |C|) * |ε|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hzero

/-- Helper converting a cubic `IsBigO` remainder at `0` into `Tendsto f (𝓝 0) (𝓝 0)`. -/
private lemma tendsto_zero_of_isBigO_cube {f : ℝ → ℝ} {c : ℝ}
    (hf : (fun ε : ℝ ↦ f ε - (ε ^ 2 / 2) * c) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) :
    Tendsto f (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hcube : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow 3).continuousAt (x := (0 : ℝ)) |>.tendsto
  have hrem : Tendsto (fun ε : ℝ ↦ f ε - (ε ^ 2 / 2) * c) (𝓝 (0 : ℝ)) (𝓝 0) :=
    hf.trans_tendsto hcube
  have hquad : Tendsto (fun ε : ℝ ↦ (ε ^ 2 / 2) * c) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ (ε ^ 2 / 2) * c) := by fun_prop
    simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hsum := hrem.add hquad
  simpa using hsum

/-- Second-order Taylor expansion of discrete KL divergence:
$D_{\mathrm{KL}}(P_X + \epsilon \sqrt{P_X} \odot L \Vert P_X) = \frac{\epsilon^2}{2} \|L\|_2^2 +
O(\epsilon^3)$ as $\epsilon \to 0$. -/
theorem discreteKLDiv_perturbed_isBigO [Fintype X] (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : X → ℝ) (hL : L ⬝ᵥ sqrtVec pX = 0) :
    (fun ε : ℝ ↦
      discreteKLDiv (fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x)
        (fun x ↦ (pX x).toReal) - (ε ^ 2 / 2) * (L ⬝ᵥ L))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  let z : X → ℝ → ℝ := fun x ε ↦ ε * L x / Real.sqrt (pX x).toReal
  let C : ℝ := ∑ x : X, (pX x).toReal * |L x / Real.sqrt (pX x).toReal| ^ 3
  have hexact : ∀ ε : ℝ,
      discreteKLDiv (fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x)
        (fun x ↦ (pX x).toReal) - (ε ^ 2 / 2) * (L ⬝ᵥ L) =
      ∑ x : X, (pX x).toReal *
        ((1 + z x ε) * Real.log (1 + z x ε) - (z x ε + (z x ε) ^ 2 / 2)) := by
    intro ε
    rw [discreteKLDiv_eq_sum]
    have hfirst : ∑ x : X, (pX x).toReal * z x ε = 0 := by
      have hterm : ∀ x : X, (pX x).toReal * z x ε = ε * (L x * sqrtVec pX x) := fun x ↦ by
        have hs_pos : 0 < Real.sqrt (pX x).toReal := Real.sqrt_pos.mpr (hPX x)
        have hsq : Real.sqrt (pX x).toReal * Real.sqrt (pX x).toReal = (pX x).toReal :=
          Real.mul_self_sqrt (hPX x).le
        rw [sqrtVec_apply]
        dsimp only [z]
        field_simp [hs_pos.ne']
        linear_combination -ε * L x * hsq
      simp_rw [hterm, ← Finset.mul_sum]
      change ε * (L ⬝ᵥ sqrtVec pX) = 0
      rw [hL, mul_zero]
    have hsecond : ∑ x : X, (pX x).toReal * ((z x ε) ^ 2 / 2) = (ε ^ 2 / 2) * (L ⬝ᵥ L) := by
      have hterm : ∀ x : X,
          (pX x).toReal * ((z x ε) ^ 2 / 2) = (ε ^ 2 / 2) * (L x * L x) := fun x ↦ by
        have hp_ne : (pX x).toReal ≠ 0 := (hPX x).ne'
        have hs_sq : Real.sqrt (pX x).toReal ^ 2 = (pX x).toReal := Real.sq_sqrt (hPX x).le
        dsimp [z]
        rw [div_pow, hs_sq]
        field_simp [hp_ne]
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have hkl :
        ∑ x : X, ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) *
          Real.log (((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) / (pX x).toReal) =
        ∑ x : X, (pX x).toReal * ((1 + z x ε) * Real.log (1 + z x ε)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hs_pos : 0 < Real.sqrt (pX x).toReal := Real.sqrt_pos.mpr (hPX x)
      have hsq : Real.sqrt (pX x).toReal * Real.sqrt (pX x).toReal = (pX x).toReal :=
        Real.mul_self_sqrt (hPX x).le
      have hratio : ((pX x).toReal + ε * Real.sqrt (pX x).toReal * L x) / (pX x).toReal =
          1 + z x ε := by
        dsimp [z]
        rw [add_div, div_self (hPX x).ne']
        congr 1
        field_simp [(hPX x).ne', hs_pos.ne']
        linear_combination ε * L x * hsq
      have hlin : (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x =
          (pX x).toReal * (1 + z x ε) := by
        rw [← hratio, mul_div_cancel₀ _ (hPX x).ne']
      rw [hratio, hlin, mul_assoc]
    rw [hkl]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hfirst, hsecond,
      zero_add]
  have hz_small : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : X, -1 / 2 ≤ z x ε := by
    rw [Filter.eventually_all]
    intro x
    have hcont : ContinuousAt (fun ε : ℝ ↦ z x ε) 0 := by dsimp [z]; fun_prop
    have hval : (-1 / 2 : ℝ) < z x 0 := by
      simp only [z, zero_mul, zero_div]
      norm_num
    exact (hcont.eventually (Ioi_mem_nhds hval)).mono fun _ h ↦ h.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hz_small] with ε hε
  rw [hexact ε, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |∑ x : X, (pX x).toReal *
          ((1 + z x ε) * Real.log (1 + z x ε) - (z x ε + (z x ε) ^ 2 / 2))|
      ≤ ∑ x : X, |(pX x).toReal *
          ((1 + z x ε) * Real.log (1 + z x ε) - (z x ε + (z x ε) ^ 2 / 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, (pX x).toReal * |z x ε| ^ 3 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [abs_mul, abs_of_pos (hPX x)]
        exact mul_le_mul_of_nonneg_left (abs_one_add_mul_log_sub_quad_le (hε x)) (hPX x).le
    _ = C * |ε ^ 3| := by
        dsimp [C, z]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_div_assoc, abs_mul, mul_pow, abs_pow]
        ring

/-- Exact quadratic-ratio limit of discrete KL divergence along `𝓝[≠] 0`:
$D_{\mathrm{KL}}(P_X + \epsilon \sqrt{P_X} \odot L \Vert P_X) / (\epsilon^2 / 2) \to \|L\|_2^2$. -/
theorem tendsto_discreteKLDiv_perturbed_div [Fintype X] (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : X → ℝ) (hL : L ⬝ᵥ sqrtVec pX = 0) :
    Tendsto
      (fun ε : ℝ ↦
        discreteKLDiv (fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L x)
          (fun x ↦ (pX x).toReal) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (L ⬝ᵥ L)) :=
  tendsto_div_half_sq_of_isBigO_cube (discreteKLDiv_perturbed_isBigO pX hPX L hL)

end KLDivExpansion

/-! ### Quadratic Mutual-Information Approximations -/

section MutualInfoApproximation

variable {U X Y Z : Type*}

/-- Equivalent Gram-matrix representation of the quadratic EIT channel objective:
$\sum_u P_U(u) \mathbf{L}_u^{\mathsf{T}} (B_{Y|X}^{\mathsf{T}} B_{Y|X}) \mathbf{L}_u =
\sum_u P_U(u) \|B_{Y|X} \mathbf{L}_u\|_2^2$. -/
theorem eitObjective_dtmGram_eq [Fintype U] [Fintype X] [Fintype Y]
    (pU : PMF U) (pX : PMF X) (W_Y : DiscreteChannel X Y) (L : U → X → ℝ) :
    eitObjective (dtmGram pX W_Y) pU L =
      ∑ u : U, (pU u).toReal * ((dtm pX W_Y *ᵥ L u) ⬝ᵥ (dtm pX W_Y *ᵥ L u)) := by
  simp only [eitObjective_def, dotProduct_dtmGram_mulVec]

/-- Second-order Taylor expansion of input mutual information under local perturbations:
$I(U; X) = \frac{\epsilon^2}{2} \sum_u P_U(u) \|\mathbf{L}_u\|_2^2 + O(\epsilon^3)$ as
$\epsilon \to 0$. -/
theorem approx_IUX_isBigO [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    (fun ε : ℝ ↦
      channelMutualInfoNat pU (perturbedChannel pX L ε) -
        (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have hsum_bigO :
      (fun ε : ℝ ↦
        ∑ u : U, (pU u).toReal *
          (discreteKLDiv (fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x)
            (fun x ↦ (pX x).toReal) - (ε ^ 2 / 2) * (L u ⬝ᵥ L u)))
        =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
    have h := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset U))
      (A := fun u ε ↦ (pU u).toReal *
        (discreteKLDiv (fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x)
          (fun x ↦ (pX x).toReal) - (ε ^ 2 / 2) * (L u ⬝ᵥ L u)))
      (g := fun ε : ℝ ↦ ε ^ 3) (l := 𝓝 (0 : ℝ)) fun u _ ↦
        (discreteKLDiv_perturbed_isBigO pX hPX (L u) (hOrtho u)).const_mul_left (pU u).toReal
    exact h.congr_left fun ε ↦ Finset.sum_apply ε _ _
  refine Asymptotics.IsBigO.congr' hsum_bigO ?_ EventuallyEq.rfl
  filter_upwards [eventually_perturbed_nonneg pX hPX L] with ε hnn
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv, channelOutputPMF_perturbed_eq pU pX L ε hCons,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hrow : (fun x ↦ (perturbedChannel pX L ε u x).toReal) =
      fun x ↦ (pX x).toReal + ε * Real.sqrt (pX x).toReal * L u x :=
    funext fun x ↦ toReal_perturbedChannel_apply_of_nonneg pX L ε hOrtho hnn u x
  rw [hrow]
  ring

/-- Quadratic-ratio limit of $I(U; X)$ under local perturbations:
$I(U; X) / (\epsilon^2 / 2) \to \sum_u P_U(u) \|\mathbf{L}_u\|_2^2$ as $\epsilon \to 0$. -/
theorem tendsto_perturbed_IUX_div [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto
      (fun ε : ℝ ↦ channelMutualInfoNat pU (perturbedChannel pX L ε) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u))) :=
  tendsto_div_half_sq_of_isBigO_cube (approx_IUX_isBigO pU pX hPX L hOrtho hCons)

/-- Continuity at $\epsilon = 0$: $I(U; X) \to 0$ as $\epsilon \to 0$. -/
theorem tendsto_perturbed_IUX_zero [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (hPX : ∀ x, 0 < (pX x).toReal) (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto (fun ε : ℝ ↦ channelMutualInfoNat pU (perturbedChannel pX L ε))
      (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_isBigO_cube (approx_IUX_isBigO pU pX hPX L hOrtho hCons)

/-- Second-order Taylor expansion of legitimate-channel mutual information under local
perturbations:
$I(U; Y) = \frac{\epsilon^2}{2} \sum_u P_U(u) \|B_{Y|X} \mathbf{L}_u\|_2^2 + O(\epsilon^3)$ as
$\epsilon \to 0$. -/
theorem approx_IUY_isBigO [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U) (pX : PMF X)
    (W_Y : DiscreteChannel X Y)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    (fun ε : ℝ ↦
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) -
        (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal * ((dtm pX W_Y *ᵥ L u) ⬝ᵥ (dtm pX W_Y *ᵥ L u)))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  let pY : PMF Y := channelOutputPMF pX W_Y
  have hsum_bigO :
      (fun ε : ℝ ↦
        ∑ u : U, (pU u).toReal *
          (discreteKLDiv
            (fun y ↦ (pY y).toReal + ε * Real.sqrt (pY y).toReal * (dtm pX W_Y *ᵥ L u) y)
            (fun y ↦ (pY y).toReal) -
            (ε ^ 2 / 2) * ((dtm pX W_Y *ᵥ L u) ⬝ᵥ (dtm pX W_Y *ᵥ L u))))
        =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
    have h := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset U))
      (A := fun u ε ↦ (pU u).toReal *
        (discreteKLDiv
          (fun y ↦ (pY y).toReal + ε * Real.sqrt (pY y).toReal * (dtm pX W_Y *ᵥ L u) y)
          (fun y ↦ (pY y).toReal) -
          (ε ^ 2 / 2) * ((dtm pX W_Y *ᵥ L u) ⬝ᵥ (dtm pX W_Y *ᵥ L u))))
      (g := fun ε : ℝ ↦ ε ^ 3) (l := 𝓝 (0 : ℝ)) fun u _ ↦
        (discreteKLDiv_perturbed_isBigO pY hPY (dtm pX W_Y *ᵥ L u)
          (dtm_preserves_ortho pX W_Y hPY (hOrtho u))).const_mul_left (pU u).toReal
    exact h.congr_left fun ε ↦ Finset.sum_apply ε _ _
  refine Asymptotics.IsBigO.congr' hsum_bigO ?_ EventuallyEq.rfl
  filter_upwards [eventually_perturbed_nonneg pX hPX L] with ε hnn
  have hm_out : channelOutputPMF pU (composeChannel (perturbedChannel pX L ε) W_Y) = pY := by
    rw [channelOutputPMF_composeChannel, channelOutputPMF_perturbed_eq pU pX L ε hCons]
  rw [channelMutualInfoNat_eq_sum_discreteKLDiv, hm_out, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hrow : (fun y ↦ (composeChannel (perturbedChannel pX L ε) W_Y u y).toReal) =
      fun y ↦ (pY y).toReal + ε * Real.sqrt (pY y).toReal * (dtm pX W_Y *ᵥ L u) y :=
    funext fun y ↦ composeChannel_perturbed_apply pX W_Y hPY L ε hOrtho hnn u y
  rw [hrow]
  ring

/-- Equivalent Gram-matrix form of `approx_IUY_isBigO`:
$I(U; Y) = \frac{\epsilon^2}{2} \sum_u P_U(u) \mathbf{L}_u^{\mathsf{T}} V \mathbf{L}_u +
O(\epsilon^3)$ with $V = B_{Y|X}^{\mathsf{T}} B_{Y|X}$. -/
theorem approx_IUY_isBigO_eitObjective [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U)
    (pX : PMF X) (W_Y : DiscreteChannel X Y)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    (fun ε : ℝ ↦
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) -
        (ε ^ 2 / 2) * eitObjective (dtmGram pX W_Y) pU L)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  simpa only [eitObjective_dtmGram_eq] using approx_IUY_isBigO pU pX W_Y hPX hPY L hOrtho hCons

/-- Quadratic-ratio limit of $I(U; Y)$ under local perturbations:
$I(U; Y) / (\epsilon^2 / 2) \to \sum_u P_U(u) \mathbf{L}_u^{\mathsf{T}} V \mathbf{L}_u$ as
$\epsilon \to 0$. -/
theorem tendsto_perturbed_IUY_div [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U)
    (pX : PMF X) (W_Y : DiscreteChannel X Y)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto
      (fun ε : ℝ ↦
        channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (eitObjective (dtmGram pX W_Y) pU L)) :=
  tendsto_div_half_sq_of_isBigO_cube
    (approx_IUY_isBigO_eitObjective pU pX W_Y hPX hPY L hOrtho hCons)

/-- Continuity at $\epsilon = 0$: $I(U; Y) \to 0$ as $\epsilon \to 0$. -/
theorem tendsto_perturbed_IUY_zero [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U)
    (pX : PMF X) (W_Y : DiscreteChannel X Y)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPY : ∀ y, 0 < (channelOutputPMF pX W_Y y).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto
      (fun ε : ℝ ↦ channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Y))
      (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_isBigO_cube
    (approx_IUY_isBigO_eitObjective pU pX W_Y hPX hPY L hOrtho hCons)

/-- Second-order Taylor expansion of eavesdropper mutual information under local perturbations:
$I(U; Z) = \frac{\epsilon^2}{2} \sum_u P_U(u) \|B_{Z|X} \mathbf{L}_u\|_2^2 + O(\epsilon^3)$ as
$\epsilon \to 0$ for channel `W_Z`. -/
theorem approx_IUZ_isBigO [Fintype U] [Fintype X] [Fintype Z] (pU : PMF U) (pX : PMF X)
    (W_Z : DiscreteChannel X Z)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    (fun ε : ℝ ↦
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) -
        (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal * ((dtm pX W_Z *ᵥ L u) ⬝ᵥ (dtm pX W_Z *ᵥ L u)))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) :=
  approx_IUY_isBigO pU pX W_Z hPX hPZ L hOrtho hCons

/-- Equivalent Gram-matrix form of `approx_IUZ_isBigO`:
$I(U; Z) = \frac{\epsilon^2}{2} \sum_u P_U(u) \mathbf{L}_u^{\mathsf{T}} \Lambda \mathbf{L}_u +
O(\epsilon^3)$ with $\Lambda = B_{Z|X}^{\mathsf{T}} B_{Z|X}$. -/
theorem approx_IUZ_isBigO_eitObjective [Fintype U] [Fintype X] [Fintype Z] (pU : PMF U)
    (pX : PMF X) (W_Z : DiscreteChannel X Z)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    (fun ε : ℝ ↦
      channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) -
        (ε ^ 2 / 2) * eitObjective (dtmGram pX W_Z) pU L)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) :=
  approx_IUY_isBigO_eitObjective pU pX W_Z hPX hPZ L hOrtho hCons

/-- Quadratic-ratio limit of $I(U; Z)$ under local perturbations:
$I(U; Z) / (\epsilon^2 / 2) \to \sum_u P_U(u) \mathbf{L}_u^{\mathsf{T}} \Lambda \mathbf{L}_u$ as
$\epsilon \to 0$. -/
theorem tendsto_perturbed_IUZ_div [Fintype U] [Fintype X] [Fintype Z] (pU : PMF U)
    (pX : PMF X) (W_Z : DiscreteChannel X Z)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto
      (fun ε : ℝ ↦
        channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z) / (ε ^ 2 / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (eitObjective (dtmGram pX W_Z) pU L)) :=
  tendsto_perturbed_IUY_div pU pX W_Z hPX hPZ L hOrtho hCons

/-- Continuity at $\epsilon = 0$: $I(U; Z) \to 0$ as $\epsilon \to 0$. -/
theorem tendsto_perturbed_IUZ_zero [Fintype U] [Fintype X] [Fintype Z] (pU : PMF U)
    (pX : PMF X) (W_Z : DiscreteChannel X Z)
    (hPX : ∀ x, 0 < (pX x).toReal)
    (hPZ : ∀ z, 0 < (channelOutputPMF pX W_Z z).toReal)
    (L : U → X → ℝ)
    (hOrtho : ∀ u, L u ⬝ᵥ sqrtVec pX = 0)
    (hCons : ∀ x, ∑ u : U, (pU u).toReal * L u x = 0) :
    Tendsto
      (fun ε : ℝ ↦ channelMutualInfoNat pU (composeChannel (perturbedChannel pX L ε) W_Z))
      (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_perturbed_IUY_zero pU pX W_Z hPX hPZ L hOrtho hCons

end MutualInfoApproximation

/-! ### Positive Homogeneity and Scale Invariance of `approxLocalSecrecyCapacity` -/

section ScaleInvariance

open scoped Pointwise

variable {U X : Type*}

/-- Scaling all perturbation vectors by `s : ℝ` scales the EIT objective quadratically by
`s ^ 2`. -/
theorem eitObjective_smul [Fintype U] [Fintype X] (V : Matrix X X ℝ) (pU : PMF U)
    (L : U → X → ℝ) (s : ℝ) :
    eitObjective V pU (fun u ↦ s • L u) = s ^ 2 * eitObjective V pU L := by
  rw [eitObjective_def, eitObjective_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Scaling all perturbation vectors by a nonzero scalar `s : ℝ` preserves `IsEITSICFeasible`
after scaling the rate and leakage thresholds by `s ^ 2`. -/
theorem isEITSICFeasible_smul_iff [Fintype U] [Fintype X] {pX : PMF X} {Λ : Matrix X X ℝ}
    {R' Θ' : ℝ} {pU : PMF U} {L : U → X → ℝ} {s : ℝ} (hs : s ≠ 0) :
    IsEITSICFeasible pX Λ (s ^ 2 * R') (s ^ 2 * Θ') pU (fun u ↦ s • L u) ↔
      IsEITSICFeasible pX Λ R' Θ' pU L := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hrate :
      ∑ u : U, (pU u).toReal * ((s • L u) ⬝ᵥ (s • L u)) =
        s ^ 2 * ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hleak :
      ∑ u : U, (pU u).toReal * ((s • L u) ⬝ᵥ (Λ *ᵥ (s • L u))) =
        s ^ 2 * ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) :=
    eitObjective_smul Λ pU L s
  have hortho : ∀ u : U, (s • L u) ⬝ᵥ sqrtVec pX = s * (L u ⬝ᵥ sqrtVec pX) := fun u ↦ by
    rw [smul_dotProduct, smul_eq_mul]
  have hcons : ∀ x : X,
      ∑ u : U, (pU u).toReal * (s • L u) x = s * ∑ u : U, (pU u).toReal * L u x := fun x ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [isEITSICFeasible_iff, hrate, hleak, hortho, hcons,
    mul_le_mul_iff_right₀ hs2, mul_eq_zero, hs, false_or]

/-- Positive homogeneity of `eitOptValueFixedPU`: for a fixed source distribution `pU`, scaling
`(R, Θ)` by `c > 0` scales `eitOptValueFixedPU` by `c`. -/
theorem eitOptValueFixedPU_smul [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ)
    {c : ℝ} (hc : 0 < c) (R Θ : ℝ) (pU : PMF U) :
    eitOptValueFixedPU pX V Λ (c * R) (c * Θ) pU = c * eitOptValueFixedPU pX V Λ R Θ pU := by
  let s : ℝ := Real.sqrt c
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  rw [eitOptValueFixedPU_def, eitOptValueFixedPU_def]
  have hset :
      {v : ℝ | ∃ L : U → X → ℝ,
        IsEITSICFeasible pX Λ (c * R) (c * Θ) pU L ∧ v = eitObjective V pU L} =
      c • {v : ℝ | ∃ L : U → X → ℝ,
        IsEITSICFeasible pX Λ R Θ pU L ∧ v = eitObjective V pU L} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨L, hfeas, rfl⟩
      let L₀ : U → X → ℝ := fun u ↦ s⁻¹ • L u
      have hL : (fun u ↦ s • L₀ u) = L := funext fun u ↦ by
        simp [L₀, smul_smul, mul_inv_cancel₀ hs_ne]
      refine ⟨eitObjective V pU L₀, ⟨L₀, ?_, rfl⟩, ?_⟩
      · have hfeas' : IsEITSICFeasible pX Λ (s ^ 2 * R) (s ^ 2 * Θ) pU (fun u ↦ s • L₀ u) := by
          rwa [hs_sq, hL]
        exact (isEITSICFeasible_smul_iff hs_ne).mp hfeas'
      · rw [← hs_sq, ← eitObjective_smul V pU L₀ s, hL]
    · rintro ⟨w, ⟨L, hfeas, rfl⟩, rfl⟩
      refine ⟨fun u ↦ s • L u, ?_, ?_⟩
      · rw [← hs_sq]
        exact (isEITSICFeasible_smul_iff hs_ne).mpr hfeas
      · rw [eitObjective_smul V pU L s, hs_sq]
  rw [hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- Positive homogeneity of the joint quadratic EIT-SIC optimum: for `c > 0`,
`eitOptValue U pX V Λ (c * R) (c * Θ) = c * eitOptValue U pX V Λ R Θ`. -/
theorem eitOptValue_smul (U : Type*) [Fintype U] [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ)
    {c : ℝ} (hc : 0 < c) (R Θ : ℝ) :
    eitOptValue U pX V Λ (c * R) (c * Θ) = c * eitOptValue U pX V Λ R Θ := by
  let s : ℝ := Real.sqrt c
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  rw [eitOptValue_def, eitOptValue_def]
  have hset :
      {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
        IsEITSICFeasible pX Λ (c * R) (c * Θ) pU L ∧ v = eitObjective V pU L} =
      c • {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
        IsEITSICFeasible pX Λ R Θ pU L ∧ v = eitObjective V pU L} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨pU, L, hfeas, rfl⟩
      let L₀ : U → X → ℝ := fun u ↦ s⁻¹ • L u
      have hL : (fun u ↦ s • L₀ u) = L := funext fun u ↦ by
        simp [L₀, smul_smul, mul_inv_cancel₀ hs_ne]
      refine ⟨eitObjective V pU L₀, ⟨pU, L₀, ?_, rfl⟩, ?_⟩
      · have hfeas' : IsEITSICFeasible pX Λ (s ^ 2 * R) (s ^ 2 * Θ) pU (fun u ↦ s • L₀ u) := by
          rwa [hs_sq, hL]
        exact (isEITSICFeasible_smul_iff hs_ne).mp hfeas'
      · rw [← hs_sq, ← eitObjective_smul V pU L₀ s, hL]
    · rintro ⟨w, ⟨pU, L, hfeas, rfl⟩, rfl⟩
      refine ⟨pU, fun u ↦ s • L u, ?_, ?_⟩
      · rw [← hs_sq]
        exact (isEITSICFeasible_smul_iff hs_ne).mpr hfeas
      · rw [eitObjective_smul V pU L s, hs_sq]
  rw [hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- Exact $\epsilon$-invariance of `approxLocalSecrecyCapacity`: for every $\epsilon \ne 0$, the
rescaling factors $\epsilon^2 / 2$ and $2 / \epsilon^2$ cancel identically, yielding
`eitOptValue U pX V Λ R Θ`. -/
theorem approxLocalSecrecyCapacity_eq_eitOptValue (U : Type*) [Fintype U] [Fintype X]
    (pX : PMF X) (V Λ : Matrix X X ℝ) {ε : ℝ} (hε : ε ≠ 0) (R Θ : ℝ) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ = eitOptValue U pX V Λ R Θ := by
  have hc : 0 < 2 / ε ^ 2 := div_pos two_pos (sq_pos_of_ne_zero hε)
  have hR : 2 * R / ε ^ 2 = (2 / ε ^ 2) * R := by ring
  have hΘ : 2 * Θ / ε ^ 2 = (2 / ε ^ 2) * Θ := by ring
  rw [approxLocalSecrecyCapacity_def, hR, hΘ, eitOptValue_smul U pX V Λ hc R Θ, ← mul_assoc]
  have hcancel : (ε ^ 2 / 2) * (2 / ε ^ 2) = 1 := by
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    field_simp [hε2]
  rw [hcancel, one_mul]

end ScaleInvariance

end Papers.arxiv_2510_13661

end

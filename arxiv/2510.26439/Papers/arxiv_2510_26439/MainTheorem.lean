module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Mengyu Luo, and Jie Zhang,
"When is the operation $\tau_{_{T,L}}$ a triangle function on $\Delta^+$?",
arXiv:2510.26439 (v2), https://arxiv.org/abs/2510.26439.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilisticMetric.Archimedean
public import PaperLib.Probability.ProbabilisticMetric.TriangleFunction

import PaperLib.Probability.ProbabilisticMetric.TriangleConvolution
import Papers.arxiv_2510_26439.Necessity
import Papers.arxiv_2510_26439.Preliminaries
import Papers.arxiv_2510_26439.Sufficiency

/-!
# Main Characterization Theorems for $\tau_{T, L}$ (`arXiv:2510.26439v2`)

This module completes the formalization of Section 3 (and resolves Problem 2.14 from Section 2)
of Hongliang Lai, Mengyu Luo, and Jie Zhang, *"When is the operation $\tau_{_{T,L}}$ a triangle
function on $\Delta^+$?"* (`arXiv:2510.26439v2`):
1. **Main Characterization Theorem (`isRawTriangleFunction_tauOp_iff`)**: given `T ∈ 𝒯` and
   `L ∈ ℒ`, the operation `tauOp T L` is a triangle function on `Δ⁺` (`IsRawTriangleFunction`) if
   and only if:
   - `(a)` `L` is a continuous t-conorm on `[0, ∞]` satisfying condition `(LCS)`;
   - `(b)` `T` is a t-norm on `[0, 1]`; and
   - `(c)` `T` is weakly left-continuous, and left-continuous whenever `L` is non-Archimedean.
2. **Bundled Triangle Function Construction (`tauTriangleFunOfConditions`)**: under conditions
   `(a)`–`(c)`, `tauOp T L` maps `Δ⁺ × Δ⁺` into `Δ⁺` and yields a bundled triangle function
   `Δ⁺ → Δ⁺ → Δ⁺`.
3. **Monoid Embeddings (`constInterior_monoid_embedding_of_isRawTriangleFunction`,
   `step_monoid_embedding_of_isRawTriangleFunction`)**: `p ↦ V_p` embeds `([0, 1], T, 1)` and
   `r ↦ ε_r` embeds `([0, ∞], L, 0)` into `(Δ⁺, τ, ε_0)` whenever `τ` realizes `tauOp T L` as a
   triangle function.
4. **Continuous Triangle Function Characterization (`isContinuousRawTriangleFunction_tauOp_iff`,
   `uniformContinuous_of_isContinuousRawTriangleFunction_tauOp`)**: given `T ∈ 𝒯` and `L ∈ ℒ`,
   `tauOp T L` is a continuous triangle function on `(Δ⁺, d_L)` if and only if `T` is a continuous
   t-norm on `[0, 1]` and `L` is a continuous t-conorm on `[0, ∞]` satisfying `(LCS)` (in which
   case `tauOp T L` is automatically uniformly continuous on `(Δ⁺, d_L) × (Δ⁺, d_L)`).
5. **Non-Vacuity and Regime-Separation Witnesses**: canonical pairs separating every regime and
   showing sharpness of each hypothesis in the main theorem and corollary.

## Main declarations

* `Papers.arxiv_2510_26439`:
  `isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_not_isArchimedean` (left-continuity of
  `T` whenever `tauOp T L` is a triangle function and `L` is non-Archimedean).
* `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_iff`: complete necessary and sufficient
  characterization of when `tauOp T L` is a triangle function on `Δ⁺`.
* `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_conditions`,
  `Papers.arxiv_2510_26439.tauTriangleFunOfConditions`,
  `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfConditions`: bundled triangle
  function on `Δ⁺` realizing `tauOp T L` under conditions `(a)`–`(c)`.
* `Papers.arxiv_2510_26439.constInterior_monoid_embedding_of_isRawTriangleFunction`,
  `Papers.arxiv_2510_26439.step_monoid_embedding_of_isRawTriangleFunction`: monoid embeddings of
  `([0, 1], T, 1)` and `([0, ∞], L, 0)` into `(Δ⁺, τ, ε_0)`.
* `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_iff`,
  `Papers.arxiv_2510_26439.uniformContinuous_of_isContinuousRawTriangleFunction_tauOp`: necessary
  and sufficient characterization of continuous triangle functions `tauOp T L` on `(Δ⁺, d_L)`.
* `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_product_tconormAdd`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_drastic_tconormLukasiewicz_and_not_cont`,
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_nilpotentMin_tconormMax_and_not_cont`,
  `Papers.arxiv_2510_26439.not_isRawTriangleFunction_tauOp_drastic_tconormMax`,
  `Papers.arxiv_2510_26439.not_isRawTriangleFunction_tauOp_tnormClosedNilpotentMin_tconormAdd`:
  joint non-vacuity and sharpness witnesses across all continuity and Archimedean regimes.

## Source correspondence

* Problem 2.14 (`main.tex`, lines 773–775): resolved by
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_iff` and
  `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_iff`.
* Theorem 3.1 (`main.tex`, lines 788–794):
  `Papers.arxiv_2510_26439.isRawTriangleFunction_tauOp_iff`,
  `Papers.arxiv_2510_26439.mapsIntoDistanceDistribution_tauOp_of_conditions`,
  `Papers.arxiv_2510_26439.tauTriangleFunOfConditions`,
  `Papers.arxiv_2510_26439.isTriangleFunction_tauTriangleFunOfConditions`, and
  `isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_not_isArchimedean`.
* Monoid embedding remark (`main.tex`, lines 1130–1131):
  `Papers.arxiv_2510_26439.constInterior_monoid_embedding_of_isRawTriangleFunction`,
  `Papers.arxiv_2510_26439.step_monoid_embedding_of_isRawTriangleFunction`.
* Corollary 3.6 (`main.tex`, lines 1132–1134):
  `Papers.arxiv_2510_26439.isContinuousRawTriangleFunction_tauOp_iff`,
  `Papers.arxiv_2510_26439.uniformContinuous_of_isContinuousRawTriangleFunction_tauOp`.
-/

public section

noncomputable section

open Set
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_26439

open ProbabilityTheory ProbabilityTheory.DistanceDistributionFun

/-! ### 1. Main Characterization Theorem for Triangle Functions $\tau_{T, L}$ -/

/-- If `T ∈ 𝒯`, `L ∈ ℒ`, `tauOp T L` is a raw triangle function on `Δ⁺`, and `L` is
non-Archimedean, then `T` is left-continuous on `(0, 1]^2`. -/
theorem isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_not_isArchimedean
    {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    (hτ : IsRawTriangleFunction (tauOp T L)) (hnotArch : ¬ IsArchimedeanTConorm L) :
    IsLeftContinuousOp T := by
  have hpartA := necessity_part_a hT hL hτ
  have hidemp : ∃ z₀ : ℝ≥0∞, 0 < z₀ ∧ z₀ < ⊤ ∧ L z₀ z₀ = z₀ := by
    by_contra hnone
    push Not at hnone
    exact hnotArch ((isArchimedeanTConorm_iff_forall_not_isIdempotentElem hpartA.1 hpartA.2.1).mpr
      fun x hx0 hxtop hId ↦ hnone x hx0 hxtop (isIdempotentElem_iff.mp hId))
  exact isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_exists_idempotent hT hL hτ hidemp

/-- **Main Characterization Theorem**: given `T ∈ 𝒯` (`IsTNormPreOp T`) and `L ∈ ℒ`
(`IsTConormPreOp L`), `tauOp T L` defines a triangle function on `Δ⁺` (`IsRawTriangleFunction`)
if and only if:
- `L` is a continuous t-conorm on `[0, ∞]` satisfying condition `(LCS)`;
- `T` is a t-norm on `[0, 1]`; and
- `T` is weakly left-continuous, and left-continuous whenever `L` is non-Archimedean. -/
theorem isRawTriangleFunction_tauOp_iff {T : I → I → I} {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hT : IsTNormPreOp T) (hL : IsTConormPreOp L) :
    IsRawTriangleFunction (tauOp T L) ↔
      (IsTConorm L ∧ Continuous (Function.uncurry L) ∧ SatisfiesLCS L) ∧
        IsTNorm T ∧
        IsWeaklyLeftContinuousOp T ∧
        (¬ IsArchimedeanTConorm L → IsLeftContinuousOp T) := by
  constructor
  · intro hτ
    have hnec := necessity_of_isRawTriangleFunction_tauOp hT hL hτ
    refine ⟨hnec.1, hnec.2.1, hnec.2.2.1, fun hnotArch ↦ ?_⟩
    exact isLeftContinuousOp_of_isRawTriangleFunction_tauOp_of_not_isArchimedean hT hL hτ hnotArch
  · rintro ⟨⟨hLc, hcL, hLCS⟩, hTn, hwlc, hlc⟩
    by_cases hArch : IsArchimedeanTConorm L
    · exact isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous hTn hLc hcL hLCS
        (Or.inl ⟨hArch, hwlc⟩)
    · exact isRawTriangleFunction_tauOp_of_archimedean_or_leftContinuous hTn hLc hcL hLCS
        (Or.inr ⟨hArch, hlc hArch⟩)

/-- Under the characterizing conditions `(a)`–`(c)`, `tauOp T L` maps `Δ⁺ × Δ⁺` into `Δ⁺`. -/
theorem mapsIntoDistanceDistribution_tauOp_of_conditions {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNorm T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L)
    (hwlc : IsWeaklyLeftContinuousOp T)
    (hlc : ¬ IsArchimedeanTConorm L → IsLeftContinuousOp T) :
    MapsIntoDistanceDistribution (tauOp T L) := by
  exact ((isRawTriangleFunction_tauOp_iff hT.toIsTNormPreOp
    (hL.isTConormPreOp_of_continuous hcL)).mpr
      ⟨⟨hL, hcL, hLCS⟩, hT, hwlc, hlc⟩).mapsIntoDistanceDistribution

/-- The bundled triangle function `Δ⁺ → Δ⁺ → Δ⁺` realizing `tauOp T L` under the characterizing
conditions `(a)`–`(c)`. -/
def tauTriangleFunOfConditions (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hT : IsTNorm T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) (hwlc : IsWeaklyLeftContinuousOp T)
    (hlc : ¬ IsArchimedeanTConorm L → IsLeftContinuousOp T) :
    DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun :=
  toTriangleOp (tauOp T L)
    (mapsIntoDistanceDistribution_tauOp_of_conditions hT hL hcL hLCS hwlc hlc)

/-- Definitional unfolding of `tauTriangleFunOfConditions`. -/
theorem tauTriangleFunOfConditions_def (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hT : IsTNorm T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) (hwlc : IsWeaklyLeftContinuousOp T)
    (hlc : ¬ IsArchimedeanTConorm L → IsLeftContinuousOp T) :
    tauTriangleFunOfConditions T L hT hL hcL hLCS hwlc hlc =
      toTriangleOp (tauOp T L)
        (mapsIntoDistanceDistribution_tauOp_of_conditions hT hL hcL hLCS hwlc hlc) := by
  rw [tauTriangleFunOfConditions]

@[simp, grind =]
theorem tauTriangleFunOfConditions_apply (T : I → I → I) (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hT : IsTNorm T) (hL : IsTConorm L) (hcL : Continuous (Function.uncurry L))
    (hLCS : SatisfiesLCS L) (hwlc : IsWeaklyLeftContinuousOp T)
    (hlc : ¬ IsArchimedeanTConorm L → IsLeftContinuousOp T)
    (f g : DistanceDistributionFun) (x : ℝ≥0∞) :
    tauTriangleFunOfConditions T L hT hL hcL hLCS hwlc hlc f g x = tauOp T L f g x := by
  rw [tauTriangleFunOfConditions_def, toTriangleOp_apply]

/-- Under the characterizing conditions `(a)`–`(c)`, `tauTriangleFunOfConditions` satisfies all
triangle-function axioms on `Δ⁺`. -/
theorem isTriangleFunction_tauTriangleFunOfConditions {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNorm T) (hL : IsTConorm L)
    (hcL : Continuous (Function.uncurry L)) (hLCS : SatisfiesLCS L)
    (hwlc : IsWeaklyLeftContinuousOp T)
    (hlc : ¬ IsArchimedeanTConorm L → IsLeftContinuousOp T) :
    IsTriangleFunction (tauTriangleFunOfConditions T L hT hL hcL hLCS hwlc hlc) := by
  rw [tauTriangleFunOfConditions_def, ← isRawTriangleFunction_iff_toTriangleOp]
  exact (isRawTriangleFunction_tauOp_iff hT.toIsTNormPreOp
    (hL.isTConormPreOp_of_continuous hcL)).mpr ⟨⟨hL, hcL, hLCS⟩, hT, hwlc, hlc⟩

/-! ### 2. Monoid Embeddings and Continuous Triangle Function Characterization -/

/-- Whenever `T ∈ 𝒯`, `L ∈ ℒ`, and `τ` realizes `tauOp T L` as a triangle function on `Δ⁺`, the
interior-constant map `p ↦ V_p` (`constInterior`) embeds `([0, 1], T, 1)` isometrically and
order-preservingly into `(Δ⁺, τ, ε_0)`. -/
theorem constInterior_monoid_embedding_of_isRawTriangleFunction {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hτ : IsTriangleFunction τ) (hτ_eq : ∀ f g x, τ f g x = tauOp T L f g x) :
    Function.Injective constInterior ∧
      Isometry constInterior ∧
      (∀ p q : I, p ≤ q ↔ constInterior p ≤ constInterior q) ∧
      constInterior 1 = step 0 ∧
      ∀ p q : I, τ (constInterior p) (constInterior q) = constInterior (T p q) := by
  have hRaw : IsRawTriangleFunction (tauOp T L) := ⟨τ, hτ, hτ_eq⟩
  refine ⟨constInterior_injective, isometry_constInterior,
    fun p q ↦ constInterior_le_constInterior_iff.symm, constInterior_one_eq_step_zero,
    fun p q ↦ ?_⟩
  ext x
  rw [hτ_eq, tauOp_constInterior_of_isRawTriangleFunction hT hL hRaw p q x]

/-- Whenever `T ∈ 𝒯`, `L ∈ ℒ`, and `τ` realizes `tauOp T L` as a triangle function on `Δ⁺`, the
unit-step map `r ↦ ε_r` (`step`) embeds `([0, ∞], L, 0)` topologically and order-reversingly
into `(Δ⁺, τ, ε_0)`. -/
theorem step_monoid_embedding_of_isRawTriangleFunction {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hτ : IsTriangleFunction τ) (hτ_eq : ∀ f g x, τ f g x = tauOp T L f g x) :
    Function.Injective step ∧
      Topology.IsEmbedding step ∧
      (∀ r s : ℝ≥0∞, r ≤ s ↔ step s ≤ step r) ∧
      τ (step 0) (step 0) = step 0 ∧
      ∀ u v : ℝ≥0∞, τ (step u) (step v) = step (L u v) := by
  have hRaw : IsRawTriangleFunction (tauOp T L) := ⟨τ, hτ, hτ_eq⟩
  refine ⟨step_injective, isEmbedding_step, fun r s ↦ step_le_step_iff.symm,
    hτ.op_step_zero (step 0), fun u v ↦ ?_⟩
  ext x
  rw [hτ_eq, tauOp_step_step_of_isRawTriangleFunction hT hL hRaw u v x]

/-- **Continuous Triangle Function Characterization**: given `T ∈ 𝒯` (`IsTNormPreOp T`) and `L ∈ ℒ`
(`IsTConormPreOp L`), `tauOp T L` defines a continuous triangle function on `(Δ⁺, d_L)` if and only
if `T` is a continuous t-norm on `[0, 1]` and `L` is a continuous t-conorm on `[0, ∞]` satisfying
condition `(LCS)`. -/
theorem isContinuousRawTriangleFunction_tauOp_iff {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNormPreOp T) (hL : IsTConormPreOp L) :
    IsContinuousRawTriangleFunction (tauOp T L) ↔
      (IsTNorm T ∧ Continuous (Function.uncurry T)) ∧
        (IsTConorm L ∧ Continuous (Function.uncurry L) ∧ SatisfiesLCS L) := by
  constructor
  · intro hcτ
    have hRaw : IsRawTriangleFunction (tauOp T L) := hcτ.isRawTriangleFunction
    have hchar := (isRawTriangleFunction_tauOp_iff hT hL).mp hRaw
    rcases hchar with ⟨⟨hLc, hcL, hLCS⟩, hTn, _, _⟩
    rcases hcτ with ⟨τ, _, hcτ_cont, hτ_eq⟩
    exact ⟨⟨hTn, continuous_of_continuous_tauOp hT hLc hcL hcτ_cont hτ_eq⟩, ⟨hLc, hcL, hLCS⟩⟩
  · rintro ⟨⟨hTn, hcT⟩, ⟨hLc, hcL, hLCS⟩⟩
    exact isContinuousRawTriangleFunction_tauOp hTn hcT hLc hcL hLCS

/-- Every continuous triangle function of the form `tauOp T L` (with `T ∈ 𝒯` and `L ∈ ℒ`) is
automatically uniformly continuous on `(Δ⁺, d_L) × (Δ⁺, d_L)`. -/
theorem uniformContinuous_of_isContinuousRawTriangleFunction_tauOp {T : I → I → I}
    {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (hT : IsTNormPreOp T) (hL : IsTConormPreOp L)
    {τ : DistanceDistributionFun → DistanceDistributionFun → DistanceDistributionFun}
    (hτ : IsTriangleFunction τ) (hcτ : Continuous (Function.uncurry τ))
    (hτ_eq : ∀ f g x, τ f g x = tauOp T L f g x) :
    UniformContinuous (Function.uncurry τ) := by
  have hcRaw : IsContinuousRawTriangleFunction (tauOp T L) := ⟨τ, hτ, hcτ, hτ_eq⟩
  obtain ⟨⟨_, hcT⟩, ⟨hLc, hcL, _⟩⟩ := (isContinuousRawTriangleFunction_tauOp_iff hT hL).mp hcRaw
  exact uniformContinuous_of_eq_tauOp hT hcT hLc hcL hτ_eq

/-! ### 3. Non-Vacuity and Regime-Separation Witnesses -/

/-- The dual Łukasiewicz t-conorm `tconormLukasiewicz` is Archimedean on `ℝ≥0∞`. -/
theorem isArchimedeanTConorm_tconormLukasiewicz : IsArchimedeanTConorm tconormLukasiewicz := by
  rw [isArchimedeanTConorm_iff_lt_diag isTConorm_tconormLukasiewicz continuous_tconormLukasiewicz]
  intro x hx0 hxtop
  rw [tconormLukasiewicz_eq]
  split_ifs with h
  · set p : ℝ := (expNegUnit x : ℝ)
    have hp_pos : 0 < p := Subtype.coe_lt_coe.mpr
      (unitInterval.pos_iff_ne_zero.mpr (expNegUnit_ne_zero_iff.mpr hxtop.ne))
    have hp_lt_one : p < 1 := Subtype.coe_lt_coe.mpr <| by
      simpa using strictAnti_expNegUnit hx0
    have hdiff_pos : 0 < p + p - 1 := sub_pos.mpr h
    have hdiff_lt_p : p + p - 1 < p := by linarith
    have hp_eq : p = Real.exp (-x.toReal) := expNegUnit_of_ne_top hxtop.ne
    have hx_eq : x.toReal = -Real.log p := by rw [hp_eq, Real.log_exp, neg_neg]
    have hlog_lt : Real.log (p + p - 1) < Real.log p := Real.log_lt_log hdiff_pos hdiff_lt_p
    have hneg_lt : x.toReal < -Real.log (p + p - 1) := by rw [hx_eq]; linarith
    have hrhs_pos : 0 < -Real.log (p + p - 1) := by
      have hp_log_neg : Real.log p < 0 := Real.log_neg hp_pos hp_lt_one
      linarith
    calc
      x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hxtop.ne).symm
      _ < ENNReal.ofReal (-Real.log (p + p - 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hneg_lt
  · exact hxtop

/-- The maximum t-conorm `tconormMax` is not Archimedean (every interior point, e.g. `1`, is
idempotent). -/
theorem not_isArchimedeanTConorm_tconormMax : ¬ IsArchimedeanTConorm tconormMax := by
  intro hArch
  have hno := (isArchimedeanTConorm_iff_forall_not_isIdempotentElem
    isTConorm_tconormMax continuous_tconormMax).mp hArch
  exact (hno 1 zero_lt_one ENNReal.one_lt_top) (by simp [tconormMax_def])

/-- Joint non-vacuity witness in the continuous Archimedean `(LS)` regime:
`(⇑TNorm.product, tconormAdd)` defines a continuous triangle function on `(Δ⁺, d_L)`. -/
theorem isContinuousRawTriangleFunction_tauOp_product_tconormAdd :
    IsContinuousRawTriangleFunction (tauOp ⇑TNorm.product tconormAdd) :=
  (isContinuousRawTriangleFunction_tauOp_iff TNorm.product.isTNorm.toIsTNormPreOp
    (isTConorm_tconormAdd.isTConormPreOp_of_continuous continuous_tconormAdd)).mpr
      ⟨⟨TNorm.product.isTNorm, TNorm.continuous_product⟩,
        ⟨isTConorm_tconormAdd, continuous_tconormAdd, satisfiesLCS_tconormAdd⟩⟩

/-- Regime-separation witness in the Archimedean non-`(LS)` / weakly left-continuous non-left-
continuous regime: `tconormLukasiewicz` is continuous Archimedean (failing `(LS)`) and
`⇑TNorm.drastic` is only weakly left-continuous (failing left-continuity), yet
`tauOp ⇑TNorm.drastic tconormLukasiewicz` is a triangle function on `Δ⁺` while failing continuity
on `(Δ⁺, d_L)`. -/
theorem isRawTriangleFunction_tauOp_drastic_tconormLukasiewicz_and_not_cont :
    IsRawTriangleFunction (tauOp ⇑TNorm.drastic tconormLukasiewicz) ∧
      ¬ IsContinuousRawTriangleFunction (tauOp ⇑TNorm.drastic tconormLukasiewicz) := by
  have hL_pre :=
    isTConorm_tconormLukasiewicz.isTConormPreOp_of_continuous continuous_tconormLukasiewicz
  refine ⟨?_, ?_⟩
  · exact (isRawTriangleFunction_tauOp_iff TNorm.drastic.isTNorm.toIsTNormPreOp hL_pre).mpr
      ⟨⟨isTConorm_tconormLukasiewicz, continuous_tconormLukasiewicz,
          satisfiesLCS_tconormLukasiewicz⟩,
        TNorm.drastic.isTNorm, isWeaklyLeftContinuousOp_drastic,
        fun hnot ↦ False.elim (hnot isArchimedeanTConorm_tconormLukasiewicz)⟩
  · intro hc
    have hcT := ((isContinuousRawTriangleFunction_tauOp_iff
      TNorm.drastic.isTNorm.toIsTNormPreOp hL_pre).mp hc).1.2
    exact not_isLeftContinuousOp_drastic
      (TNorm.drastic.isTNorm.toIsTNormPreOp.isLeftContinuousOp_of_continuous hcT)

/-- Regime-separation witness in the non-Archimedean / left-continuous non-continuous regime:
`tconormMax` is continuous non-Archimedean satisfying `(LCS)` and `⇑TNorm.nilpotentMin` is
left-continuous but not continuous, so `tauOp ⇑TNorm.nilpotentMin tconormMax` is a triangle
function on `Δ⁺` that fails continuity on `(Δ⁺, d_L)`. -/
theorem isRawTriangleFunction_tauOp_nilpotentMin_tconormMax_and_not_cont :
    IsRawTriangleFunction (tauOp ⇑TNorm.nilpotentMin tconormMax) ∧
      ¬ IsContinuousRawTriangleFunction (tauOp ⇑TNorm.nilpotentMin tconormMax) := by
  have hL_pre := isTConorm_tconormMax.isTConormPreOp_of_continuous continuous_tconormMax
  refine ⟨?_, ?_⟩
  · exact (isRawTriangleFunction_tauOp_iff TNorm.nilpotentMin.isTNorm.toIsTNormPreOp hL_pre).mpr
      ⟨⟨isTConorm_tconormMax, continuous_tconormMax, satisfiesLCS_tconormMax⟩,
        TNorm.nilpotentMin.isTNorm,
        TNorm.nilpotentMin.isTNorm.toIsTNormPreOp.isWeaklyLeftContinuousOp_of_isLeftContinuousOp
          isLeftContinuousOp_nilpotentMin,
        fun _ ↦ isLeftContinuousOp_nilpotentMin⟩
  · intro hc
    exact TNorm.not_continuous_nilpotentMin
      ((isContinuousRawTriangleFunction_tauOp_iff
        TNorm.nilpotentMin.isTNorm.toIsTNormPreOp hL_pre).mp hc).1.2

/-- Sharpness witness for part `(c)`: `⇑TNorm.drastic` is a weakly left-continuous t-norm and
`tconormMax` is a continuous `(LCS)` t-conorm, yet because `tconormMax` is non-Archimedean and
`⇑TNorm.drastic` is not left-continuous, `tauOp ⇑TNorm.drastic tconormMax` is not a triangle
function. -/
theorem not_isRawTriangleFunction_tauOp_drastic_tconormMax :
    ¬ IsRawTriangleFunction (tauOp ⇑TNorm.drastic tconormMax) := by
  intro hτ
  have hL_pre := isTConorm_tconormMax.isTConormPreOp_of_continuous continuous_tconormMax
  have hlc := ((isRawTriangleFunction_tauOp_iff
    TNorm.drastic.isTNorm.toIsTNormPreOp hL_pre).mp hτ).2.2.2
  exact not_isLeftContinuousOp_drastic (hlc not_isArchimedeanTConorm_tconormMax)

/-- Sharpness witness for weak left-continuity: `tnormClosedNilpotentMin` is a t-norm failing weak
left-continuity and `tconormAdd` is a continuous Archimedean `(LS)` t-conorm, so
`tauOp tnormClosedNilpotentMin tconormAdd` is not a triangle function on `Δ⁺`. -/
theorem not_isRawTriangleFunction_tauOp_tnormClosedNilpotentMin_tconormAdd :
    ¬ IsRawTriangleFunction (tauOp tnormClosedNilpotentMin tconormAdd) := by
  intro hτ
  have hL_pre := isTConorm_tconormAdd.isTConormPreOp_of_continuous continuous_tconormAdd
  have hwlc := ((isRawTriangleFunction_tauOp_iff
    isTNorm_tnormClosedNilpotentMin.toIsTNormPreOp hL_pre).mp hτ).2.2.1
  exact not_isWeaklyLeftContinuousOp_tnormClosedNilpotentMin hwlc

end Papers.arxiv_2510_26439

end
end

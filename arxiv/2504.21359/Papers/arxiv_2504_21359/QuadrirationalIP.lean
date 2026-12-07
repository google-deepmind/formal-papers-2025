module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21359.DistributionLimits
public import Papers.arxiv_2504_21359.PositiveTempIP
public import Papers.arxiv_2504_21359.UltraDiscreteQuadrirational

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Temperature Independence Preservation for Ultra-Discretized Quadrirational Maps

This module proves unconditionally under standard Lean axioms the zero-temperature independence
preserving (IP) properties for `F_Exp = F_{Ga,⋆}` and all six ultra-discretized quadrirational
Yang--Baxter families (`H_{I,⋆}^+`, `H_{II,⋆}^+`, `H_{III,⋆}^A`, `G_{I,⋆}`, `G_{II,⋆}`,
`H_{III,⋆}^B`) in Section 3.3 of Kondo, Nakajima, and Sasada (`arXiv:2504.21359v3`):

1. Classical `F_Exp` IP property for `sExp` and asymmetric Laplace (`AL`) distributions via
   ultra-discretization from `F_Ga`.
2. Zero-temperature IP theorems for `H_{I,⋆}^+` (`mExpB`), `H_{II,⋆}^+` (`mExpK`), and
   `H_{III,⋆}^A` (`mExpGIG`), the bundled theorem `indepFun_ultraDiscretized_quadrirational`,
   and `HasIPProperty` corollaries.
3. One-dimensional change-of-variables pushforward identities under `tropInvTheta` and `tropTheta`
   and the resulting IP theorems and `HasIPProperty` corollaries for `G_{I,⋆}`, `G_{II,⋆}`, and
   `H_{III,⋆}^B`.
4. Concrete intended-domain joint non-vacuity witnesses on `(ℝ × ℝ, μ.prod ν)` and `BBS(2, 3)`.

## Main declarations

* `Papers.arxiv_2504_21359.map_fExpMap_sExp_prod`,
  `Papers.arxiv_2504_21359.indepFun_fExpMap_sExp`,
  `Papers.arxiv_2504_21359.hasIPProperty_fExpMap`
* `Papers.arxiv_2504_21359.map_hIPlusTrop_mExpB_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIPlusTrop_mExpB`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIPlusTrop`,
  `Papers.arxiv_2504_21359.map_hIIPlusTrop_mExpK_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIIPlusTrop_mExpK`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIIPlusTrop`,
  `Papers.arxiv_2504_21359.map_hIIIATrop_mExpGIG_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIIIATrop_mExpGIG`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIIIATrop`,
  `Papers.arxiv_2504_21359.indepFun_ultraDiscretized_quadrirational`
* `Papers.arxiv_2504_21359.map_tropInvTheta_mExpBMeasure`,
  `Papers.arxiv_2504_21359.map_tropInvTheta_mExpGIGMeasure`,
  `Papers.arxiv_2504_21359.map_tropTheta_mExpKMeasure`,
  `Papers.arxiv_2504_21359.map_tropTheta_neg_mExpKMeasure`,
  `Papers.arxiv_2504_21359.map_gITrop_mExpB_prod`,
  `Papers.arxiv_2504_21359.indepFun_gITrop_mExpB`,
  `Papers.arxiv_2504_21359.hasIPProperty_gITrop`,
  `Papers.arxiv_2504_21359.map_gIITrop_mExpK_prod`,
  `Papers.arxiv_2504_21359.indepFun_gIITrop_mExpK`,
  `Papers.arxiv_2504_21359.hasIPProperty_gIITrop`,
  `Papers.arxiv_2504_21359.map_hIIIBTrop_mExpGIG_prod`,
  `Papers.arxiv_2504_21359.indepFun_hIIIBTrop_mExpGIG`,
  `Papers.arxiv_2504_21359.hasIPProperty_hIIIBTrop`
* `Papers.arxiv_2504_21359.witness_hIPlusTrop_ip`,
  `Papers.arxiv_2504_21359.witness_hIIPlusTrop_ip`,
  `Papers.arxiv_2504_21359.witness_hIIIATrop_ip`,
  `Papers.arxiv_2504_21359.witness_bbsLocalMap_reversibleYB_and_grid`

## Source correspondence

* `sigma25-084.tex`:
  Section 3.3 (`F_{Ga,⋆} = F_Exp` IP property, line 643; Theorem 3.9 `\label{thm:ip-quad}`,
  lines 679--706; Remark 3.12 change-of-variables IP property, lines 720--722).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

private lemma posRealProb_eq_of_map_val_eq {μ ν : ProbabilityMeasure PosReal}
    (h : ((μ : Measure PosReal).map Subtype.val) = ((ν : Measure PosReal).map Subtype.val)) :
    μ = ν :=
  ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_injective h)

private lemma indepFun_of_map_prod_eq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μX μY μU μV : ProbabilityMeasure ℝ}
    {mX mY mU mV : Measure ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hF : Measurable F) (hmap : (μX.prod μY).map F = μU.prod μV)
    (hmX : (μX : Measure ℝ) = mX) (hmY : (μY : Measure ℝ) = mY)
    (hmU : (μU : Measure ℝ) = mU) (hmV : (μV : Measure ℝ) = mV)
    (hindep : IndepFun X Y P) (hX : HasLaw X mX P) (hY : HasLaw Y mY P) :
    let UV := fun ω ↦ F (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) mU P ∧ HasLaw (Prod.snd ∘ UV) mV P := by
  subst hmX hmY hmU hmV
  exact indepFun_and_hasLaw_of_map_prod_eq hF hmap hindep hX hY

private lemma map_prob_eq {μ ν : ProbabilityMeasure ℝ} {f : ℝ → ℝ} {m₁ m₂ : Measure ℝ}
    (h₁ : (μ : Measure ℝ) = m₁) (h₂ : (ν : Measure ℝ) = m₂) (hm : m₁.map f = m₂) :
    μ.map f = ν :=
  ProbabilityMeasure.toMeasure_injective (by rwa [ProbabilityMeasure.toMeasure_map, h₁, h₂])

private lemma map_prob_id {μ : ProbabilityMeasure ℝ} : μ.map id = μ :=
  ProbabilityMeasure.toMeasure_injective (by simp)

private lemma map_prod_conj {μ ν μ₁ ν₁ μ₂ ν₂ μ' ν' : ProbabilityMeasure ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} {H G : ℝ × ℝ → ℝ × ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hH : Measurable H)
    (hconj : G = Prod.map g₁ g₂ ∘ H ∘ Prod.map f₁ f₂)
    (h1 : μ.map f₁ = μ₁) (h2 : ν.map f₂ = ν₁)
    (hmid : (μ₁.prod ν₁).map H = μ₂.prod ν₂)
    (h3 : μ₂.map g₁ = μ') (h4 : ν₂.map g₂ = ν') :
    (μ.prod ν).map G = μ'.prod ν' := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map, hconj,
    ← Measure.map_map (hg₁.prodMap hg₂) (hH.comp (hf₁.prodMap hf₂)),
    ← Measure.map_map hH (hf₁.prodMap hf₂),
    ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.map_prod_map μ ν hf₁ hf₂,
    h1, h2, ← ProbabilityMeasure.toMeasure_map, hmid,
    ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.map_prod_map μ₂ ν₂ hg₁ hg₂,
    h3, h4]

/-! ### 1. Classical `F_Exp = F_{Ga,⋆}` IP property via ultra-discretization -/

/-- Pushing `sExp(lam₁, a) × sExp(lam₂, a)` (`lam₁, lam₂ > 0`) forward along
`F_Exp(x, y) = (min x y, x - y)` yields `sExp(lam₁ + lam₂, a) × AL(0, lam₂, lam₁)`, deduced via
ultra-discretization from the Gamma IP property of `F_Ga`. -/
theorem map_fExpMap_sExp_prod {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) (a : ℝ) :
    ((sExpProb h1 a).prod (sExpProb h2 a)).map fExpMap =
      (sExpProb (add_pos h1 h2) a).prod
        ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 lam₂ lam₁,
          TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure h2 h1 0⟩ := by
  have h12 : 0 < lam₁ + lam₂ := add_pos h1 h2
  have hba : -((lam₁ + lam₂) / 2) < (lam₁ - lam₂) / 2 := by linarith
  have hla : (lam₁ - lam₂) / 2 < (lam₁ + lam₂) / 2 := by linarith
  have hal : IsUltraDiscretizationDist
      (betaPrimeScaledPosProb (lam₁ - lam₂) ((lam₁ + lam₂) / 2) ((lam₁ + lam₂) / 2))
      ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 lam₂ lam₁,
        TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure h2 h1 0⟩ := by
    have hbp := isUltraDiscretizationDist_betaPrime_asymmetricLaplace hba hla
    have heq : (⟨TauCeti.Probability.asymmetricLaplaceMeasure 0
        ((lam₁ + lam₂) / 2 - (lam₁ - lam₂) / 2)
        ((lam₁ + lam₂) / 2 + (lam₁ - lam₂) / 2),
        TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure
          (by linarith) (by linarith) 0⟩ : ProbabilityMeasure ℝ) =
        ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 lam₂ lam₁,
          TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure h2 h1 0⟩ := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      change TauCeti.Probability.asymmetricLaplaceMeasure 0
          ((lam₁ + lam₂) / 2 - (lam₁ - lam₂) / 2)
          ((lam₁ + lam₂) / 2 + (lam₁ - lam₂) / 2) =
        TauCeti.Probability.asymmetricLaplaceMeasure 0 lam₂ lam₁
      rw [show (lam₁ + lam₂) / 2 - (lam₁ - lam₂) / 2 = lam₂ by ring,
        show (lam₁ + lam₂) / 2 + (lam₁ - lam₂) / 2 = lam₁ by ring]
    rwa [heq] at hbp
  refine ultraDiscretization_preserves_ip_prob (fun _ _ ↦ continuous_fGaMap) ?_
    (fun K _ ↦ by
      rw [fGaMap_def, ← tropPair2_fGaRat]; exact tendstoUniformlyOn_tropPair2 fGaRat K)
    (by simpa only [neg_neg] using isUltraDiscretizationDist_ga_sExp h1 (-a))
    (by simpa only [neg_neg] using isUltraDiscretizationDist_ga_sExp h2 (-a))
    (by simpa only [neg_neg] using isUltraDiscretizationDist_ga_sExp h12 (-a)) hal
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hga : ∀ {l : ℝ} (hl : 0 < l),
      gaScaledPosProb l (-a) ε = gaPosProb (l * ε) (tropScale ε (-a)) := fun {l} hl ↦
    posRealProb_eq_of_map_val_eq (by
      rw [map_subtype_val_gaScaledPosProb hl (-a) hε,
        map_subtype_val_gaPosProb (mul_pos hl hε) (tropScale_pos ε (-a))])
  have hbp : betaPrimeScaledPosProb (lam₁ - lam₂) ((lam₁ + lam₂) / 2) ((lam₁ + lam₂) / 2) ε =
      gBePrimePosProb (lam₁ * ε - lam₂ * ε) ((lam₁ * ε + lam₂ * ε) / 2)
        ((lam₁ * ε + lam₂ * ε) / 2) 1 1 :=
    posRealProb_eq_of_map_val_eq (by
      have hbaε : -((lam₁ * ε + lam₂ * ε) / 2) < (lam₁ * ε - lam₂ * ε) / 2 := by nlinarith
      have hlaε : (lam₁ * ε - lam₂ * ε) / 2 < (lam₁ * ε + lam₂ * ε) / 2 := by nlinarith
      rw [map_subtype_val_betaPrimeScaledPosProb hba hla hε,
        map_subtype_val_gBePrimePosProb zero_lt_one zero_lt_one hbaε hlaε,
        gBePrimeMeasure_one_one_eq_betaPrimeMeasure hbaε hlaε]
      congr 1 <;> ring)
  rw [hga h1, hga h2, hga h12, add_mul lam₁ lam₂ ε, hbp]
  exact map_fGaMap_ga_prod (mul_pos h1 hε) (mul_pos h2 hε) (tropScale_pos ε (-a))

/-- Random-variable form of the classical `F_Exp` IP property: if `X ~ sExp(lam₁, a)` and
`Y ~ sExp(lam₂, a)` (`lam₁, lam₂ > 0`) are independent `ℝ`-valued random variables, then
`(U, V) = (min X Y, X - Y)` has independent coordinates with `U ~ sExp(lam₁ + lam₂, a)` and
`V ~ AL(0, lam₂, lam₁)`. -/
theorem indepFun_fExpMap_sExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) (a : ℝ)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (sExpMeasure lam₁ a) P)
    (hY : HasLaw Y (sExpMeasure lam₂ a) P) :
    let UV := fun ω ↦ fExpMap (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (sExpMeasure (lam₁ + lam₂) a) P ∧
      HasLaw (Prod.snd ∘ UV) (TauCeti.Probability.asymmetricLaplaceMeasure 0 lam₂ lam₁) P :=
  indepFun_of_map_prod_eq_real measurable_fExpMap (map_fExpMap_sExp_prod h1 h2 a)
    (coe_sExpProb h1 a) (coe_sExpProb h2 a) (coe_sExpProb (add_pos h1 h2) a) rfl hindep hX hY

/-- The piecewise-linear exponential map `F_Exp(x, y) = (min x y, x - y)` satisfies the
independence preserving property on `ℝ`. -/
theorem hasIPProperty_fExpMap : HasIPProperty fExpMap := by
  let alProb : ProbabilityMeasure ℝ :=
    ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 1 1,
      TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure
        zero_lt_one zero_lt_one 0⟩
  have hnd_al : IsNonDirac alProb := by
    have _ : NullSingletonClass (alProb : Measure ℝ) := by
      change NullSingletonClass (TauCeti.Probability.asymmetricLaplaceMeasure 0 1 1)
      rw [TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity]; infer_instance
    exact IsNonDirac.of_nullSingletonClass alProb
  rw [hasIPProperty_def]
  exact ⟨measurable_fExpMap, bijective_fExpMap,
    sExpProb zero_lt_one 0, sExpProb zero_lt_one 0,
    sExpProb (add_pos zero_lt_one zero_lt_one) 0, alProb,
    isNonDirac_sExpProb zero_lt_one 0, isNonDirac_sExpProb zero_lt_one 0,
    isNonDirac_sExpProb (add_pos zero_lt_one zero_lt_one) 0, hnd_al,
    map_fExpMap_sExp_prod zero_lt_one zero_lt_one 0⟩

/-! ### 2. Zero-temperature IP theorems for `H_{I,⋆}^+`, `H_{II,⋆}^+`, and `H_{III,⋆}^A` -/

/-- Zero-temperature `H_{I,⋆}^{+,α,β}` product-measure pushforward identity: for `α, β ∈ ℝ` and
`-min a b < lam / 2 < min a b` (which entails `0 < a` and `0 < b`), pushing
`mExpB(lam, a, b; α, 0) × mExpB(-lam, a, b; β, 0)` forward along `hIPlusTrop α β` yields
`mExpB(-lam, a, b; α, 0) × mExpB(lam, a, b; β, 0)`. -/
theorem map_hIPlusTrop_mExpB_prod (α β : ℝ) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b) :
    ((mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo)
        (lt_of_lt_of_le hhi (min_le_left a b)) α 0).prod
      (mExpBProb (by linarith [min_le_right a b] : -b < -lam / 2)
        (by linarith [min_le_left a b] : -lam / 2 < a) β 0)).map (hIPlusTrop α β) =
      (mExpBProb (by linarith [min_le_right a b] : -b < -lam / 2)
        (by linarith [min_le_left a b] : -lam / 2 < a) α 0).prod
        (mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo)
          (lt_of_lt_of_le hhi (min_le_left a b)) β 0) := by
  have hba₁ : -b < lam / 2 := lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo
  have hla₁ : lam / 2 < a := lt_of_lt_of_le hhi (min_le_left a b)
  have hba₂ : -b < -lam / 2 := by linarith [min_le_right a b]
  have hla₂ : -lam / 2 < a := by linarith [min_le_left a b]
  refine ultraDiscretization_preserves_ip_prob
    (Fs := fun ε ↦ hIPlusMap ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩)
    (fun _ _ ↦ continuous_hIPlusMap _ _) ?_
    (fun K _ ↦ by
      rw [hIPlusMap_def, hIPlusTrop_def]; exact tendstoUniformlyOn_tropParamPair hIPlusRat α β K)
    (isUltraDiscretizationDist_gBePrime hba₁ hla₁ α 0)
    (isUltraDiscretizationDist_gBePrime hba₂ hla₂ β 0)
    (isUltraDiscretizationDist_gBePrime hba₂ hla₂ α 0)
    (isUltraDiscretizationDist_gBePrime hba₁ hla₁ β 0)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hloε : -min (a * ε) (b * ε) < (lam * ε) / 2 := by
    rw [← min_mul_of_nonneg a b hε.le]; nlinarith
  have hhiε : (lam * ε) / 2 < min (a * ε) (b * ε) := by
    rw [← min_mul_of_nonneg a b hε.le]; nlinarith
  have hgb : ∀ {μ : ℝ}, -b < μ / 2 → μ / 2 < a → ∀ p : ℝ,
      gBePrimeScaledPosProb μ a b p 0 ε =
        gBePrimePosProb (μ * ε) (a * ε) (b * ε) (tropScale ε p) 1 := fun h1 h2 p ↦
    posRealProb_eq_of_map_val_eq (by
      rw [map_subtype_val_gBePrimeScaledPosProb h1 h2 p 0 hε,
        map_subtype_val_gBePrimePosProb (tropScale_pos ε p) zero_lt_one (by nlinarith)
          (by nlinarith), tropScale_zero_right])
  rw [hgb hba₁ hla₁ α, hgb hba₂ hla₂ β, hgb hba₂ hla₂ α, hgb hba₁ hla₁ β, neg_mul]
  exact map_hIPlusMap_gBePrime_prod
    ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩ hloε hhiε

/-- Random-variable independence preservation for `H_{I,⋆}^{+,α,β}`: if `X ~ mExpB(lam, a, b; α, 0)`
and `Y ~ mExpB(-lam, a, b; β, 0)` are independent `ℝ`-valued random variables with
`-min a b < lam / 2 < min a b`, then `(U, V) = H_{I,⋆}^{+,α,β}(X, Y)` has independent coordinates
with `U ~ mExpB(-lam, a, b; α, 0)` and `V ~ mExpB(lam, a, b; β, 0)`. -/
theorem indepFun_hIPlusTrop_mExpB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β : ℝ) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpBMeasure lam a b α 0) P)
    (hY : HasLaw Y (mExpBMeasure (-lam) a b β 0) P) :
    let UV := fun ω ↦ hIPlusTrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpBMeasure (-lam) a b α 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpBMeasure lam a b β 0) P :=
  indepFun_of_map_prod_eq_real (measurable_hIPlusTrop α β)
    (map_hIPlusTrop_mExpB_prod α β hlo hhi)
    (coe_mExpBProb _ _ α 0) (coe_mExpBProb _ _ β 0)
    (coe_mExpBProb _ _ α 0) (coe_mExpBProb _ _ β 0) hindep hX hY

/-- Every member `hIPlusTrop α β` of `H_{I,⋆}^+` satisfies the independence preserving property on
`ℝ`. -/
theorem hasIPProperty_hIPlusTrop (α β : ℝ) : HasIPProperty (hIPlusTrop α β) := by
  have hlo : -min (1 : ℝ) 1 < (0 : ℝ) / 2 := by norm_num
  have hhi : (0 : ℝ) / 2 < min (1 : ℝ) 1 := by norm_num
  rw [hasIPProperty_def]
  exact ⟨measurable_hIPlusTrop α β, bijective_hIPlusTrop α β, _, _, _, _,
    isNonDirac_mExpBProb _ _ α 0, isNonDirac_mExpBProb _ _ β 0,
    isNonDirac_mExpBProb _ _ α 0, isNonDirac_mExpBProb _ _ β 0,
    map_hIPlusTrop_mExpB_prod α β hlo hhi⟩

/-- Zero-temperature `H_{II,⋆}^{+,α,β}` product-measure pushforward identity: for `α, β, a ∈ ℝ` and
`-b < lam / 2 < b` (which entails `0 < b`), pushing
`mExpK(lam, a, b; α, 0) × mExpK(-lam, a, b; β, 0)` forward along `hIIPlusTrop α β` yields
`mExpK(-lam, a, b; α, 0) × mExpK(lam, a, b; β, 0)`. -/
theorem map_hIIPlusTrop_mExpK_prod (α β a : ℝ) {lam b : ℝ}
    (hlo : -b < lam / 2) (hhi : lam / 2 < b) :
    ((mExpKProb hlo a α 0).prod (mExpKProb (by linarith : -b < -lam / 2) a β 0)).map
        (hIIPlusTrop α β) =
      (mExpKProb (by linarith : -b < -lam / 2) a α 0).prod (mExpKProb hlo a β 0) := by
  have hlo_neg : -b < -lam / 2 := by linarith
  refine ultraDiscretization_preserves_ip_prob
    (Fs := fun ε ↦
      hIIPlusMap ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩)
    (fun _ _ ↦ continuous_hIIPlusMap _ _) ?_
    (fun K _ ↦ by
      rw [hIIPlusMap_def, hIIPlusTrop_def]; exact tendstoUniformlyOn_tropParamPair hIIPlusRat α β K)
    (isUltraDiscretizationDist_kummer hlo a α 0)
    (isUltraDiscretizationDist_kummer hlo_neg a β 0)
    (isUltraDiscretizationDist_kummer hlo_neg a α 0)
    (isUltraDiscretizationDist_kummer hlo a β 0)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hloε : -(b * ε) < (lam * ε) / 2 := by nlinarith
  have hhiε : (lam * ε) / 2 < b * ε := by nlinarith
  have hkm : ∀ {μ : ℝ}, -b < μ / 2 → ∀ p : ℝ, kummerScaledPosProb μ a b p 0 ε =
      kummerPosProb (μ * ε) (tropScale ε a) (b * ε) (tropScale ε p) 1 := fun hμ p ↦
    posRealProb_eq_of_map_val_eq (by
      rw [map_subtype_val_kummerScaledPosProb hμ a p 0 hε,
        map_subtype_val_kummerPosProb (tropScale_pos ε p) zero_lt_one (tropScale_pos ε a)
          (by nlinarith), tropScale_zero_right])
  rw [hkm hlo α, hkm hlo_neg β, hkm hlo_neg α, hkm hlo β, neg_mul]
  exact map_hIIPlusMap_kummer_prod
    ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩
    (tropScale_pos ε a) hloε hhiε

/-- Random-variable independence preservation for `H_{II,⋆}^{+,α,β}`: if
`X ~ mExpK(lam, a, b; α, 0)` and `Y ~ mExpK(-lam, a, b; β, 0)` are independent `ℝ`-valued random
variables with `-b < lam / 2 < b`, then `(U, V) = H_{II,⋆}^{+,α,β}(X, Y)` has independent
coordinates with `U ~ mExpK(-lam, a, b; α, 0)` and `V ~ mExpK(lam, a, b; β, 0)`. -/
theorem indepFun_hIIPlusTrop_mExpK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β a : ℝ) {lam b : ℝ}
    (hlo : -b < lam / 2) (hhi : lam / 2 < b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpKMeasure lam a b α 0) P)
    (hY : HasLaw Y (mExpKMeasure (-lam) a b β 0) P) :
    let UV := fun ω ↦ hIIPlusTrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpKMeasure (-lam) a b α 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpKMeasure lam a b β 0) P :=
  indepFun_of_map_prod_eq_real (measurable_hIIPlusTrop α β)
    (map_hIIPlusTrop_mExpK_prod α β a hlo hhi)
    (coe_mExpKProb _ a α 0) (coe_mExpKProb _ a β 0)
    (coe_mExpKProb _ a α 0) (coe_mExpKProb _ a β 0) hindep hX hY

/-- Every member `hIIPlusTrop α β` of `H_{II,⋆}^+` satisfies the independence preserving property on
`ℝ`. -/
theorem hasIPProperty_hIIPlusTrop (α β : ℝ) : HasIPProperty (hIIPlusTrop α β) := by
  have hlo : -(1 : ℝ) < (0 : ℝ) / 2 := by norm_num
  have hhi : (0 : ℝ) / 2 < (1 : ℝ) := by norm_num
  rw [hasIPProperty_def]
  exact ⟨measurable_hIIPlusTrop α β, bijective_hIIPlusTrop α β, _, _, _, _,
    isNonDirac_mExpKProb _ 0 α 0, isNonDirac_mExpKProb _ 0 β 0,
    isNonDirac_mExpKProb _ 0 α 0, isNonDirac_mExpKProb _ 0 β 0,
    map_hIIPlusTrop_mExpK_prod α β 0 hlo hhi⟩

/-- Zero-temperature `H_{III,⋆}^{A,α,β}` product-measure pushforward identity: for `α, β, lam ∈ ℝ`
and `max (-α) (-β) < a + b`, pushing `mExpGIG(lam, a, b; α, 0) × mExpGIG(-lam, a, b; β, 0)`
forward along `hIIIATrop α β` yields `mExpGIG(-lam, a, b; α, 0) × mExpGIG(lam, a, b; β, 0)`. -/
theorem map_hIIIATrop_mExpGIG_prod (α β lam : ℝ) {a b : ℝ}
    (hsum : max (-α) (-β) < a + b) :
    ((mExpGIGProb lam (by linarith [le_max_left (-α) (-β)] : 0 < a + b + α + 0)).prod
      (mExpGIGProb (-lam) (by linarith [le_max_right (-α) (-β)] : 0 < a + b + β + 0))).map
        (hIIIATrop α β) =
      (mExpGIGProb (-lam) (by linarith [le_max_left (-α) (-β)] : 0 < a + b + α + 0)).prod
        (mExpGIGProb lam (by linarith [le_max_right (-α) (-β)] : 0 < a + b + β + 0)) := by
  have hα : 0 < a + b + α + 0 := by linarith [le_max_left (-α) (-β)]
  have hβ : 0 < a + b + β + 0 := by linarith [le_max_right (-α) (-β)]
  refine ultraDiscretization_preserves_ip_prob
    (Fs := fun ε ↦
      hIIIAMap ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩)
    (fun _ _ ↦ continuous_hIIIAMap _ _) ?_
    (fun K _ ↦ by
      rw [hIIIAMap_def, hIIIATrop_def]; exact tendstoUniformlyOn_tropParamPair hIIIARat α β K)
    (isUltraDiscretizationDist_gigParam lam hα)
    (isUltraDiscretizationDist_gigParam (-lam) hβ)
    (isUltraDiscretizationDist_gigParam (-lam) hα)
    (isUltraDiscretizationDist_gigParam lam hβ)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hgig : ∀ μ p : ℝ, gigParamScaledPosProb μ a b p 0 ε =
      gigParamPosProb (μ * ε) (tropScale ε a) (tropScale ε b) (tropScale ε p) 1 := fun μ p ↦
    posRealProb_eq_of_map_val_eq (by
      rw [map_subtype_val_gigParamScaledPosProb μ a b p 0 hε,
        map_subtype_val_gigParamPosProb (μ * ε) (tropScale_pos ε p) zero_lt_one
          (tropScale_pos ε a) (tropScale_pos ε b), tropScale_zero_right])
  rw [hgig lam α, hgig (-lam) β, hgig (-lam) α, hgig lam β, neg_mul]
  exact map_hIIIAMap_gigParam_prod
    ⟨tropScale ε α, tropScale_pos ε α⟩ ⟨tropScale ε β, tropScale_pos ε β⟩
    (lam * ε) (tropScale_pos ε a) (tropScale_pos ε b)

/-- Random-variable independence preservation for `H_{III,⋆}^{A,α,β}`: if
`X ~ mExpGIG(lam, a, b; α, 0)` and `Y ~ mExpGIG(-lam, a, b; β, 0)` are independent `ℝ`-valued
random variables with `max (-α) (-β) < a + b`, then `(U, V) = H_{III,⋆}^{A,α,β}(X, Y)` has
independent coordinates with `U ~ mExpGIG(-lam, a, b; α, 0)` and
`V ~ mExpGIG(lam, a, b; β, 0)`. -/
theorem indepFun_hIIIATrop_mExpGIG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β lam : ℝ) {a b : ℝ}
    (hsum : max (-α) (-β) < a + b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpGIGMeasure lam a b α 0) P)
    (hY : HasLaw Y (mExpGIGMeasure (-lam) a b β 0) P) :
    let UV := fun ω ↦ hIIIATrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpGIGMeasure (-lam) a b α 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpGIGMeasure lam a b β 0) P :=
  indepFun_of_map_prod_eq_real (measurable_hIIIATrop α β)
    (map_hIIIATrop_mExpGIG_prod α β lam hsum)
    (coe_mExpGIGProb lam _) (coe_mExpGIGProb (-lam) _)
    (coe_mExpGIGProb (-lam) _) (coe_mExpGIGProb lam _) hindep hX hY

/-- Every member `hIIIATrop α β` of `H_{III,⋆}^A` satisfies the independence preserving property on
`ℝ`. -/
theorem hasIPProperty_hIIIATrop (α β : ℝ) : HasIPProperty (hIIIATrop α β) := by
  have hsum : max (-α) (-β) < (max (-α) (-β) + 1) + 0 := by linarith
  rw [hasIPProperty_def]
  exact ⟨measurable_hIIIATrop α β, bijective_hIIIATrop α β, _, _, _, _,
    isNonDirac_mExpGIGProb 0 _, isNonDirac_mExpGIGProb (-0) _,
    isNonDirac_mExpGIGProb (-0) _, isNonDirac_mExpGIGProb 0 _,
    map_hIIIATrop_mExpGIG_prod α β 0 hsum⟩

/-- Bundled zero-temperature independence preservation theorem for the three ultra-discretized
quadrirational families `H_{I,⋆}^+`, `H_{II,⋆}^+`, and `H_{III,⋆}^A` with their `mExpB`, `mExpK`,
and `mExpGIG` stationary marginal laws. -/
theorem indepFun_ultraDiscretized_quadrirational {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α β : ℝ) :
    (∀ {X Y : Ω → ℝ} {lam a b : ℝ},
      -min a b < lam / 2 → lam / 2 < min a b →
      IndepFun X Y P →
      HasLaw X (mExpBMeasure lam a b α 0) P →
      HasLaw Y (mExpBMeasure (-lam) a b β 0) P →
      let UV := fun ω ↦ hIPlusTrop α β (X ω, Y ω)
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
        HasLaw (Prod.fst ∘ UV) (mExpBMeasure (-lam) a b α 0) P ∧
        HasLaw (Prod.snd ∘ UV) (mExpBMeasure lam a b β 0) P) ∧
    (∀ {X Y : Ω → ℝ} {lam a b : ℝ},
      -b < lam / 2 → lam / 2 < b →
      IndepFun X Y P →
      HasLaw X (mExpKMeasure lam a b α 0) P →
      HasLaw Y (mExpKMeasure (-lam) a b β 0) P →
      let UV := fun ω ↦ hIIPlusTrop α β (X ω, Y ω)
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
        HasLaw (Prod.fst ∘ UV) (mExpKMeasure (-lam) a b α 0) P ∧
        HasLaw (Prod.snd ∘ UV) (mExpKMeasure lam a b β 0) P) ∧
    (∀ {X Y : Ω → ℝ} {lam a b : ℝ},
      max (-α) (-β) < a + b →
      IndepFun X Y P →
      HasLaw X (mExpGIGMeasure lam a b α 0) P →
      HasLaw Y (mExpGIGMeasure (-lam) a b β 0) P →
      let UV := fun ω ↦ hIIIATrop α β (X ω, Y ω)
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
        HasLaw (Prod.fst ∘ UV) (mExpGIGMeasure (-lam) a b α 0) P ∧
        HasLaw (Prod.snd ∘ UV) (mExpGIGMeasure lam a b β 0) P) :=
  ⟨fun hlo hhi hindep hX hY ↦ indepFun_hIPlusTrop_mExpB α β hlo hhi hindep hX hY,
   fun hlo hhi hindep hX hY ↦ indepFun_hIIPlusTrop_mExpK α β _ hlo hhi hindep hX hY,
   fun hsum hindep hX hY ↦ indepFun_hIIIATrop_mExpGIG α β _ hsum hindep hX hY⟩

/-! ### 3. Change-of-variables pushforwards and IP for `G_{I,⋆}`, `G_{II,⋆}`, `H_{III,⋆}^B` -/

private lemma map_volume_tropThetaEquiv (c : ℝ) :
    (volume : Measure ℝ).map (tropThetaMeasurableEquiv c) = volume := by
  have heq : (tropThetaMeasurableEquiv c : ℝ → ℝ) = fun x ↦ c + x :=
    funext fun x ↦ by rw [tropThetaMeasurableEquiv_apply, tropTheta_apply]
  rw [heq]; exact map_add_left_eq_self volume c

private lemma map_volume_tropInvThetaEquiv (α : ℝ) :
    (volume : Measure ℝ).map (tropInvThetaMeasurableEquiv α) = volume := by
  have heq : (tropInvThetaMeasurableEquiv α : ℝ → ℝ) = (fun y : ℝ ↦ -α + y) ∘ Neg.neg :=
    funext fun x ↦ by
      rw [tropInvThetaMeasurableEquiv_apply, tropInvTheta_apply, Function.comp_apply,
        sub_eq_add_neg]
  rw [heq, ← Measure.map_map (measurable_const_add (-α)) measurable_neg,
    Measure.map_neg_eq_self, map_add_left_eq_self]

private lemma map_withDensity_pdf_of_volume_preserving (e : ℝ ≃ᵐ ℝ)
    (he : (volume : Measure ℝ).map e = volume)
    {pdf₁ pdf₂ k₁ k₂ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hk₁ : Measurable k₁)
    (hpdf₁ : ∀ x, pdf₁ x = k₁ x / ∫ t, k₁ t) (hpdf₂ : ∀ x, pdf₂ x = k₂ x / ∫ t, k₂ t)
    (hker : ∀ y : ℝ, k₁ (e.symm y) = c * k₂ y) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (pdf₁ x)).map e =
      volume.withDensity fun y ↦ ENNReal.ofReal (pdf₂ y) := by
  have he_symm : (volume : Measure ℝ).map e.symm = volume := by
    calc (volume : Measure ℝ).map e.symm
        = ((volume : Measure ℝ).map e).map e.symm := by rw [he]
      _ = (volume : Measure ℝ).map (e.symm ∘ e) := Measure.map_map e.symm.measurable e.measurable
      _ = volume := by rw [show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  have hnorm : ∫ t, k₁ t = c * ∫ t, k₂ t := by
    calc ∫ t, k₁ t ∂volume
        = ∫ t, k₁ t ∂((volume : Measure ℝ).map e.symm) := by rw [he_symm]
      _ = ∫ y, k₁ (e.symm y) ∂volume := e.symm.measurableEmbedding.integral_map k₁
      _ = c * ∫ t, k₂ t ∂volume := by simp_rw [hker, integral_const_mul]
  rw [show (fun x ↦ ENNReal.ofReal (pdf₁ x)) = fun x ↦ ENNReal.ofReal (k₁ x / ∫ t, k₁ t) from
      funext fun x ↦ by rw [hpdf₁ x],
    show (fun y ↦ ENNReal.ofReal (pdf₂ y)) = fun y ↦ ENNReal.ofReal (k₂ y / ∫ t, k₂ t) from
      funext fun y ↦ by rw [hpdf₂ y]]
  ext s hs
  rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (k₁ (e.symm y) / ∫ t, k₁ t)
  have hg : Measurable g := ((hk₁.comp e.symm.measurable).div_const _).ennreal_ofReal
  calc ∫⁻ x in e ⁻¹' s, ENNReal.ofReal (k₁ x / ∫ t, k₁ t) ∂volume
      = ∫⁻ x in e ⁻¹' s, g (e x) ∂volume := by
          refine setLIntegral_congr_fun (e.measurable hs) fun x _ ↦ ?_
          dsimp only [g]; rw [e.symm_apply_apply]
    _ = ∫⁻ y in s, g y ∂((volume : Measure ℝ).map e) := (setLIntegral_map hs hg e.measurable).symm
    _ = ∫⁻ y in s, ENNReal.ofReal (k₂ y / ∫ t, k₂ t) ∂volume := by
          rw [he]
          refine setLIntegral_congr_fun hs fun y _ ↦ ?_
          dsimp only [g]; rw [hker y, hnorm, mul_div_mul_left _ _ hc.ne']

/-- Pushforward of `mExpB(lam, a, b; α, 0)` along the tropical involution
`tropInvTheta α : x ↦ -α - x` equals `mExpB(-lam, b, a; α, 0)` when `-b < lam / 2 < a`. -/
theorem map_tropInvTheta_mExpBMeasure {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a)
    (α : ℝ) :
    (mExpBMeasure lam a b α 0).map (tropInvTheta α) = mExpBMeasure (-lam) b a α 0 := by
  have hba' : -a < -lam / 2 := by linarith
  have hla' : -lam / 2 < b := by linarith
  have heq : tropInvTheta α = (tropInvThetaMeasurableEquiv α : ℝ → ℝ) :=
    funext fun x ↦ (tropInvThetaMeasurableEquiv_apply α x).symm
  rw [mExpBMeasure_def, mExpBMeasure_def, heq]
  refine map_withDensity_pdf_of_volume_preserving (tropInvThetaMeasurableEquiv α)
    (map_volume_tropInvThetaEquiv α) (Real.exp_pos (lam * α)) (measurable_mExpBKernel lam a b α 0)
    (fun x ↦ by rw [mExpBPDFReal_def, ite_eq_left ⟨hba, hla⟩, mExpBNormConst_def])
    (fun x ↦ by rw [mExpBPDFReal_def, ite_eq_left ⟨hba', hla'⟩, mExpBNormConst_def]) fun y ↦ ?_
  rw [tropInvThetaMeasurableEquiv_symm_apply, mExpBKernel_def, mExpBKernel_def, tropInvTheta_apply]
  have hexp : Real.exp (-lam * (-α - y)) = Real.exp (lam * α) * Real.exp (-(-lam) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (if -α - y < -α then Real.exp ((a + lam / 2) * (-α - y + α)) else 0) +
      (if -α < -α - y then (1 : ℝ) else 0) =
      (if y < 0 then (1 : ℝ) else 0) +
        (if 0 < y then Real.exp (-(a - -lam / 2) * (y - 0)) else 0) := by
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ (by congr 1; ring) rfl)
  have h2 : (if -α - y < 0 then (1 : ℝ) else 0) +
      (if 0 < -α - y then Real.exp (-(b - lam / 2) * (-α - y - 0)) else 0) =
      (if y < -α then Real.exp ((b + -lam / 2) * (y + α)) else 0) +
        (if -α < y then (1 : ℝ) else 0) := by
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ (by congr 1; ring) rfl)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
  rw [hexp, h1, h2]; ring

/-- Pushforward of `mExpGIG(lam, a, b; α, 0)` along the tropical involution
`tropInvTheta α : x ↦ -α - x` equals `mExpGIG(-lam, b, a; α, 0)` when `0 < a + b + α`. -/
theorem map_tropInvTheta_mExpGIGMeasure (lam : ℝ) {a b α : ℝ} (hsum : 0 < a + b + α) :
    (mExpGIGMeasure lam a b α 0).map (tropInvTheta α) = mExpGIGMeasure (-lam) b a α 0 := by
  have heq : tropInvTheta α = (tropInvThetaMeasurableEquiv α : ℝ → ℝ) :=
    funext fun x ↦ (tropInvThetaMeasurableEquiv_apply α x).symm
  have hm : Measurable (mExpGIGKernel lam a b α 0) := by
    rw [funext (mExpGIGKernel_eq_indicator lam a b α 0)]
    exact (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-lam * y)).indicator measurableSet_Ioo
  rw [mExpGIGMeasure_def, mExpGIGMeasure_def, heq]
  refine map_withDensity_pdf_of_volume_preserving (tropInvThetaMeasurableEquiv α)
    (map_volume_tropInvThetaEquiv α) (Real.exp_pos (lam * α)) hm
    (fun x ↦ by rw [mExpGIGPDFReal_def, ite_eq_left (by linarith), mExpGIGNormConst_def])
    (fun x ↦ by rw [mExpGIGPDFReal_def, ite_eq_left (by linarith), mExpGIGNormConst_def]) fun y ↦ ?_
  rw [tropInvThetaMeasurableEquiv_symm_apply, mExpGIGKernel_def, mExpGIGKernel_def,
    tropInvTheta_apply]
  have hexp : Real.exp (-lam * (-α - y)) = Real.exp (lam * α) * Real.exp (-(-lam) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (if -α - a < -α - y then (1 : ℝ) else 0) = if y < a + 0 then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  have h2 : (if -α - y < b + 0 then (1 : ℝ) else 0) = if -α - b < y then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  rw [hexp, h1, h2]; ring

private lemma map_tropTheta_mExpKMeasure_general {lam b : ℝ} (hba : -b < lam / 2)
    (a p q c : ℝ) :
    (mExpKMeasure lam a b p q).map (tropTheta c) = mExpKMeasure lam a b (p - c) (q + c) := by
  have heq : tropTheta c = (tropThetaMeasurableEquiv c : ℝ → ℝ) :=
    funext fun x ↦ (tropThetaMeasurableEquiv_apply c x).symm
  rw [mExpKMeasure_def, mExpKMeasure_def, heq]
  refine map_withDensity_pdf_of_volume_preserving (tropThetaMeasurableEquiv c)
    (map_volume_tropThetaEquiv c) (Real.exp_pos (lam * c)) (measurable_mExpKKernel lam a b p q)
    (fun x ↦ by rw [mExpKPDFReal_def, ite_eq_left hba, mExpKNormConst_def])
    (fun x ↦ by rw [mExpKPDFReal_def, ite_eq_left hba, mExpKNormConst_def]) fun y ↦ ?_
  rw [tropThetaMeasurableEquiv_symm_apply, mExpKKernel_def, mExpKKernel_def, tropTheta_apply]
  have hexp : Real.exp (-lam * (-c + y)) = Real.exp (lam * c) * Real.exp (-lam * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (if -p - a < -c + y then (1 : ℝ) else 0) = if -(p - c) - a < y then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  have h2 : (if -c + y < q then (1 : ℝ) else 0) = if y < q + c then (1 : ℝ) else 0 :=
    if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  have h3 : (if q < -c + y then Real.exp (-(b - lam / 2) * (-c + y - q)) else 0) =
      if q + c < y then Real.exp (-(b - lam / 2) * (y - (q + c))) else 0 :=
    if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ (by congr 1; ring) rfl
  rw [hexp, h1, h2, h3]; ring

/-- Pushforward of `mExpK(lam, a, b; 0, -α)` along the tropical translation
`tropTheta α : x ↦ α + x` equals `mExpK(lam, a, b; -α, 0)` when `-b < lam / 2`. -/
theorem map_tropTheta_mExpKMeasure {lam b : ℝ} (hba : -b < lam / 2) (a α : ℝ) :
    (mExpKMeasure lam a b 0 (-α)).map (tropTheta α) = mExpKMeasure lam a b (-α) 0 := by
  simpa only [zero_sub, neg_add_cancel] using map_tropTheta_mExpKMeasure_general hba a 0 (-α) α

/-- Pushforward of `mExpK(lam, a, b; -α, 0)` along the inverse tropical translation
`tropTheta (-α) : x ↦ -α + x` equals `mExpK(lam, a, b; 0, -α)` when `-b < lam / 2`. -/
theorem map_tropTheta_neg_mExpKMeasure {lam b : ℝ} (hba : -b < lam / 2) (a α : ℝ) :
    (mExpKMeasure lam a b (-α) 0).map (tropTheta (-α)) = mExpKMeasure lam a b 0 (-α) := by
  simpa only [sub_neg_eq_add, neg_add_cancel, zero_add] using
    map_tropTheta_mExpKMeasure_general hba a (-α) 0 (-α)

/-- Zero-temperature `G_{I,⋆}^{α,β}` product-measure pushforward identity deduced by tropical
change of variables from `H_{I,⋆}^{+,α,β}`: for `α, β ∈ ℝ` and `-min a b < lam / 2 < min a b`,
pushing `mExpB(lam, a, b; α, 0) × mExpB(lam, b, a; β, 0)` forward along `gITrop α β` yields
`mExpB(lam, b, a; α, 0) × mExpB(lam, a, b; β, 0)`. -/
theorem map_gITrop_mExpB_prod (α β : ℝ) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b) :
    ((mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo)
        (lt_of_lt_of_le hhi (min_le_left a b)) α 0).prod
      (mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_left a b)) hlo)
        (lt_of_lt_of_le hhi (min_le_right a b)) β 0)).map (gITrop α β) =
      (mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_left a b)) hlo)
        (lt_of_lt_of_le hhi (min_le_right a b)) α 0).prod
        (mExpBProb (lt_of_le_of_lt (neg_le_neg (min_le_right a b)) hlo)
          (lt_of_lt_of_le hhi (min_le_left a b)) β 0) := by
  have hba_ba : -a < lam / 2 := lt_of_le_of_lt (neg_le_neg (min_le_left a b)) hlo
  have hla_ba : lam / 2 < b := lt_of_lt_of_le hhi (min_le_right a b)
  have hba_neg : -b < -lam / 2 := by linarith [min_le_right a b]
  have hla_neg : -lam / 2 < a := by linarith [min_le_left a b]
  refine map_prod_conj measurable_id (measurable_tropInvTheta β)
    (measurable_tropInvTheta α) measurable_id (measurable_hIPlusTrop α β)
    (gITrop_eq_conj_hIPlusTrop α β) map_prob_id
    (map_prob_eq (coe_mExpBProb _ _ β 0) (coe_mExpBProb _ _ β 0)
      (map_tropInvTheta_mExpBMeasure hba_ba hla_ba β))
    (map_hIPlusTrop_mExpB_prod α β hlo hhi)
    (map_prob_eq (coe_mExpBProb _ _ α 0) (coe_mExpBProb _ _ α 0) (by
      simpa only [neg_neg] using map_tropInvTheta_mExpBMeasure hba_neg hla_neg α))
    map_prob_id

/-- Random-variable independence preservation for `G_{I,⋆}^{α,β}`: if `X ~ mExpB(lam, a, b; α, 0)`
and `Y ~ mExpB(lam, b, a; β, 0)` are independent `ℝ`-valued random variables with
`-min a b < lam / 2 < min a b`, then `(U, V) = G_{I,⋆}^{α,β}(X, Y)` has independent coordinates
with `U ~ mExpB(lam, b, a; α, 0)` and `V ~ mExpB(lam, a, b; β, 0)`. -/
theorem indepFun_gITrop_mExpB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β : ℝ) {lam a b : ℝ}
    (hlo : -min a b < lam / 2) (hhi : lam / 2 < min a b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpBMeasure lam a b α 0) P)
    (hY : HasLaw Y (mExpBMeasure lam b a β 0) P) :
    let UV := fun ω ↦ gITrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpBMeasure lam b a α 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpBMeasure lam a b β 0) P :=
  indepFun_of_map_prod_eq_real (measurable_gITrop α β)
    (map_gITrop_mExpB_prod α β hlo hhi)
    (coe_mExpBProb _ _ α 0) (coe_mExpBProb _ _ β 0)
    (coe_mExpBProb _ _ α 0) (coe_mExpBProb _ _ β 0) hindep hX hY

/-- Every member `gITrop α β` of `G_{I,⋆}` satisfies the independence preserving property on `ℝ`. -/
theorem hasIPProperty_gITrop (α β : ℝ) : HasIPProperty (gITrop α β) := by
  have hlo : -min (1 : ℝ) 1 < (0 : ℝ) / 2 := by norm_num
  have hhi : (0 : ℝ) / 2 < min (1 : ℝ) 1 := by norm_num
  rw [hasIPProperty_def]
  exact ⟨measurable_gITrop α β, bijective_gITrop α β, _, _, _, _,
    isNonDirac_mExpBProb _ _ α 0, isNonDirac_mExpBProb _ _ β 0,
    isNonDirac_mExpBProb _ _ α 0, isNonDirac_mExpBProb _ _ β 0,
    map_gITrop_mExpB_prod α β hlo hhi⟩

/-- Zero-temperature `G_{II,⋆}^{α,β}` product-measure pushforward identity deduced by tropical
change of variables from `H_{II,⋆}^{+,-α,-β}`: for `α, β, a ∈ ℝ` and `-b < lam / 2 < b`, pushing
`mExpK(lam, a, b; 0, -α) × mExpK(-lam, a, b; 0, -β)` forward along `gIITrop α β` yields
`mExpK(-lam, a, b; 0, -α) × mExpK(lam, a, b; 0, -β)`. -/
theorem map_gIITrop_mExpK_prod (α β a : ℝ) {lam b : ℝ}
    (hlo : -b < lam / 2) (hhi : lam / 2 < b) :
    ((mExpKProb hlo a 0 (-α)).prod (mExpKProb (by linarith : -b < -lam / 2) a 0 (-β))).map
        (gIITrop α β) =
      (mExpKProb (by linarith : -b < -lam / 2) a 0 (-α)).prod (mExpKProb hlo a 0 (-β)) := by
  have hlo_neg : -b < -lam / 2 := by linarith
  refine map_prod_conj (measurable_tropTheta α) (measurable_tropTheta β)
    (measurable_tropTheta (-α)) (measurable_tropTheta (-β)) (measurable_hIIPlusTrop (-α) (-β))
    (gIITrop_eq_conj_hIIPlusTrop α β)
    (map_prob_eq (coe_mExpKProb hlo a 0 (-α)) (coe_mExpKProb hlo a (-α) 0)
      (map_tropTheta_mExpKMeasure hlo a α))
    (map_prob_eq (coe_mExpKProb hlo_neg a 0 (-β)) (coe_mExpKProb hlo_neg a (-β) 0)
      (map_tropTheta_mExpKMeasure hlo_neg a β))
    (map_hIIPlusTrop_mExpK_prod (-α) (-β) a hlo hhi)
    (map_prob_eq (coe_mExpKProb hlo_neg a (-α) 0) (coe_mExpKProb hlo_neg a 0 (-α))
      (map_tropTheta_neg_mExpKMeasure hlo_neg a α))
    (map_prob_eq (coe_mExpKProb hlo a (-β) 0) (coe_mExpKProb hlo a 0 (-β))
      (map_tropTheta_neg_mExpKMeasure hlo a β))

/-- Random-variable independence preservation for `G_{II,⋆}^{α,β}`: if
`X ~ mExpK(lam, a, b; 0, -α)` and `Y ~ mExpK(-lam, a, b; 0, -β)` are independent `ℝ`-valued
random variables with `-b < lam / 2 < b`, then `(U, V) = G_{II,⋆}^{α,β}(X, Y)` has independent
coordinates with `U ~ mExpK(-lam, a, b; 0, -α)` and `V ~ mExpK(lam, a, b; 0, -β)`. -/
theorem indepFun_gIITrop_mExpK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β a : ℝ) {lam b : ℝ}
    (hlo : -b < lam / 2) (hhi : lam / 2 < b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpKMeasure lam a b 0 (-α)) P)
    (hY : HasLaw Y (mExpKMeasure (-lam) a b 0 (-β)) P) :
    let UV := fun ω ↦ gIITrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpKMeasure (-lam) a b 0 (-α)) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpKMeasure lam a b 0 (-β)) P :=
  indepFun_of_map_prod_eq_real (measurable_gIITrop α β)
    (map_gIITrop_mExpK_prod α β a hlo hhi)
    (coe_mExpKProb _ a 0 (-α)) (coe_mExpKProb _ a 0 (-β))
    (coe_mExpKProb _ a 0 (-α)) (coe_mExpKProb _ a 0 (-β)) hindep hX hY

/-- Every member `gIITrop α β` of `G_{II,⋆}` satisfies the independence preserving property on
`ℝ`. -/
theorem hasIPProperty_gIITrop (α β : ℝ) : HasIPProperty (gIITrop α β) := by
  have hlo : -(1 : ℝ) < (0 : ℝ) / 2 := by norm_num
  have hhi : (0 : ℝ) / 2 < (1 : ℝ) := by norm_num
  rw [hasIPProperty_def]
  exact ⟨measurable_gIITrop α β, bijective_gIITrop α β, _, _, _, _,
    isNonDirac_mExpKProb _ 0 0 (-α), isNonDirac_mExpKProb _ 0 0 (-β),
    isNonDirac_mExpKProb _ 0 0 (-α), isNonDirac_mExpKProb _ 0 0 (-β),
    map_gIITrop_mExpK_prod α β 0 hlo hhi⟩

/-- Zero-temperature `H_{III,⋆}^{B,α,β}` product-measure pushforward identity deduced by tropical
change of variables from `H_{III,⋆}^{A,α,β}`: for `α, β, lam ∈ ℝ` and `max (-α) (-β) < a + b`,
pushing `mExpGIG(lam, a, b; α, 0) × mExpGIG(lam, b, a; β, 0)` forward along `hIIIBTrop α β` yields
`mExpGIG(lam, b, a; α, 0) × mExpGIG(lam, a, b; β, 0)`. -/
theorem map_hIIIBTrop_mExpGIG_prod (α β lam : ℝ) {a b : ℝ}
    (hsum : max (-α) (-β) < a + b) :
    ((mExpGIGProb lam (by linarith [le_max_left (-α) (-β)] : 0 < a + b + α + 0)).prod
      (mExpGIGProb lam (by linarith [le_max_right (-α) (-β)] : 0 < b + a + β + 0))).map
        (hIIIBTrop α β) =
      (mExpGIGProb lam (by linarith [le_max_left (-α) (-β)] : 0 < b + a + α + 0)).prod
        (mExpGIGProb lam (by linarith [le_max_right (-α) (-β)] : 0 < a + b + β + 0)) := by
  have hα : 0 < a + b + α := by linarith [le_max_left (-α) (-β)]
  have hβ : 0 < b + a + β := by linarith [le_max_right (-α) (-β)]
  refine map_prod_conj measurable_id (measurable_tropInvTheta β)
    (measurable_tropInvTheta α) measurable_id (measurable_hIIIATrop α β)
    (hIIIBTrop_eq_conj_hIIIATrop α β) map_prob_id
    (map_prob_eq (coe_mExpGIGProb lam _) (coe_mExpGIGProb (-lam) _)
      (map_tropInvTheta_mExpGIGMeasure lam hβ))
    (map_hIIIATrop_mExpGIG_prod α β lam hsum)
    (map_prob_eq (coe_mExpGIGProb (-lam) _) (coe_mExpGIGProb lam _) (by
      simpa only [neg_neg] using map_tropInvTheta_mExpGIGMeasure (-lam) hα))
    map_prob_id

/-- Random-variable independence preservation for `H_{III,⋆}^{B,α,β}`: if
`X ~ mExpGIG(lam, a, b; α, 0)` and `Y ~ mExpGIG(lam, b, a; β, 0)` are independent `ℝ`-valued
random variables with `max (-α) (-β) < a + b`, then `(U, V) = H_{III,⋆}^{B,α,β}(X, Y)` has
independent coordinates with `U ~ mExpGIG(lam, b, a; α, 0)` and
`V ~ mExpGIG(lam, a, b; β, 0)`. -/
theorem indepFun_hIIIBTrop_mExpGIG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (α β lam : ℝ) {a b : ℝ}
    (hsum : max (-α) (-β) < a + b)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (mExpGIGMeasure lam a b α 0) P)
    (hY : HasLaw Y (mExpGIGMeasure lam b a β 0) P) :
    let UV := fun ω ↦ hIIIBTrop α β (X ω, Y ω)
    IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpGIGMeasure lam b a α 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpGIGMeasure lam a b β 0) P :=
  indepFun_of_map_prod_eq_real (measurable_hIIIBTrop α β)
    (map_hIIIBTrop_mExpGIG_prod α β lam hsum)
    (coe_mExpGIGProb lam _) (coe_mExpGIGProb lam _)
    (coe_mExpGIGProb lam _) (coe_mExpGIGProb lam _) hindep hX hY

/-- Every member `hIIIBTrop α β` of `H_{III,⋆}^B` satisfies the independence preserving property on
`ℝ`. -/
theorem hasIPProperty_hIIIBTrop (α β : ℝ) : HasIPProperty (hIIIBTrop α β) := by
  have hsum : max (-α) (-β) < (max (-α) (-β) + 1) + 0 := by linarith
  rw [hasIPProperty_def]
  exact ⟨measurable_hIIIBTrop α β, bijective_hIIIBTrop α β, _, _, _, _,
    isNonDirac_mExpGIGProb 0 _, isNonDirac_mExpGIGProb 0 _,
    isNonDirac_mExpGIGProb 0 _, isNonDirac_mExpGIGProb 0 _,
    map_hIIIBTrop_mExpGIG_prod α β 0 hsum⟩

/-! ### 4. Intended-domain joint non-vacuity witnesses -/

private lemma hasLaw_fst_prod {μ ν : ProbabilityMeasure ℝ} {m : Measure ℝ}
    (hm : (μ : Measure ℝ) = m) :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) m
      ((μ.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
  subst hm
  exact ⟨measurable_fst.aemeasurable, by
    rw [ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul]⟩

private lemma hasLaw_snd_prod {μ ν : ProbabilityMeasure ℝ} {m : Measure ℝ}
    (hm : (ν : Measure ℝ) = m) :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) m
      ((μ.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
  subst hm
  exact ⟨measurable_snd.aemeasurable, by
    rw [ProbabilityMeasure.toMeasure_prod, Measure.map_snd_prod, measure_univ, one_smul]⟩

private lemma indepFun_fst_snd_prod (μ ν : ProbabilityMeasure ℝ) :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
      ((μ.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable,
    ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, Measure.map_snd_prod,
    measure_univ, measure_univ, one_smul, one_smul]
  simp

/-- Intended-domain joint witness for `H_{I,⋆}^+` at `(α, β, lam, a, b) = (0, 1, 0, 1, 1)` on
`(ℝ × ℝ, mExpB(0, 1, 1; 0, 0) × mExpB(0, 1, 1; 1, 0))`. -/
theorem witness_hIPlusTrop_ip :
    let μ := mExpBProb (by norm_num : -(1 : ℝ) < (0 : ℝ) / 2)
      (by norm_num : (0 : ℝ) / 2 < 1) 0 0
    let ν := mExpBProb (by norm_num : -(1 : ℝ) < -(0 : ℝ) / 2)
      (by norm_num : -(0 : ℝ) / 2 < 1) 1 0
    let P : Measure (ℝ × ℝ) := (μ.prod ν : ProbabilityMeasure (ℝ × ℝ))
    let UV : ℝ × ℝ → ℝ × ℝ := fun ω ↦ hIPlusTrop 0 1 (ω.1, ω.2)
    IsNonDirac μ ∧ IsNonDirac ν ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpBMeasure 0 1 1 0 0) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpBMeasure 0 1 1 1 0) P ∧
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpBMeasure 0 1 1 0 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpBMeasure 0 1 1 1 0) P := by
  intro μ ν P UV
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpBMeasure 0 1 1 0 0) P :=
    hasLaw_fst_prod (coe_mExpBProb _ _ 0 0)
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpBMeasure (-0) 1 1 1 0) P :=
    hasLaw_snd_prod (coe_mExpBProb _ _ 1 0)
  have hIP := indepFun_hIPlusTrop_mExpB 0 1 (by norm_num) (by norm_num)
    (indepFun_fst_snd_prod μ ν) hX hY
  rw [neg_zero] at hY hIP
  exact ⟨isNonDirac_mExpBProb _ _ 0 0, isNonDirac_mExpBProb _ _ 1 0,
    indepFun_fst_snd_prod μ ν, hX, hY, hIP.1, hIP.2.1, hIP.2.2⟩

/-- Intended-domain joint witness for `H_{II,⋆}^+` at `(α, β, lam, a, b) = (0, 1, 0, 0, 1)` on
`(ℝ × ℝ, mExpK(0, 0, 1; 0, 0) × mExpK(0, 0, 1; 1, 0))`. -/
theorem witness_hIIPlusTrop_ip :
    let μ := mExpKProb (by norm_num : -(1 : ℝ) < (0 : ℝ) / 2) 0 0 0
    let ν := mExpKProb (by norm_num : -(1 : ℝ) < -(0 : ℝ) / 2) 0 1 0
    let P : Measure (ℝ × ℝ) := (μ.prod ν : ProbabilityMeasure (ℝ × ℝ))
    let UV : ℝ × ℝ → ℝ × ℝ := fun ω ↦ hIIPlusTrop 0 1 (ω.1, ω.2)
    IsNonDirac μ ∧ IsNonDirac ν ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpKMeasure 0 0 1 0 0) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpKMeasure 0 0 1 1 0) P ∧
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpKMeasure 0 0 1 0 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpKMeasure 0 0 1 1 0) P := by
  intro μ ν P UV
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpKMeasure 0 0 1 0 0) P :=
    hasLaw_fst_prod (coe_mExpKProb _ 0 0 0)
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpKMeasure (-0) 0 1 1 0) P :=
    hasLaw_snd_prod (coe_mExpKProb _ 0 1 0)
  have hIP := indepFun_hIIPlusTrop_mExpK 0 1 0 (by norm_num) (by norm_num)
    (indepFun_fst_snd_prod μ ν) hX hY
  rw [neg_zero] at hY hIP
  exact ⟨isNonDirac_mExpKProb _ 0 0 0, isNonDirac_mExpKProb _ 0 1 0,
    indepFun_fst_snd_prod μ ν, hX, hY, hIP.1, hIP.2.1, hIP.2.2⟩

/-- Intended-domain joint witness for `H_{III,⋆}^A` at `(α, β, lam, a, b) = (1, 1, 0, 0, 0)` on
`(ℝ × ℝ, mExpGIG(0, 0, 0; 1, 0) × mExpGIG(0, 0, 0; 1, 0))`. -/
theorem witness_hIIIATrop_ip :
    let μ := mExpGIGProb 0 (by norm_num : (0 : ℝ) < 0 + 0 + 1 + 0)
    let ν := mExpGIGProb (-0) (by norm_num : (0 : ℝ) < 0 + 0 + 1 + 0)
    let P : Measure (ℝ × ℝ) := (μ.prod ν : ProbabilityMeasure (ℝ × ℝ))
    let UV : ℝ × ℝ → ℝ × ℝ := fun ω ↦ hIIIATrop 1 1 (ω.1, ω.2)
    IsNonDirac μ ∧ IsNonDirac ν ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpGIGMeasure 0 0 0 1 0) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpGIGMeasure 0 0 0 1 0) P ∧
      IndepFun (Prod.fst ∘ UV) (Prod.snd ∘ UV) P ∧
      HasLaw (Prod.fst ∘ UV) (mExpGIGMeasure 0 0 0 1 0) P ∧
      HasLaw (Prod.snd ∘ UV) (mExpGIGMeasure 0 0 0 1 0) P := by
  intro μ ν P UV
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (mExpGIGMeasure 0 0 0 1 0) P :=
    hasLaw_fst_prod (coe_mExpGIGProb 0 _)
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mExpGIGMeasure (-0) 0 0 1 0) P :=
    hasLaw_snd_prod (coe_mExpGIGProb (-0) _)
  have hIP := indepFun_hIIIATrop_mExpGIG 1 1 0 (by norm_num) (indepFun_fst_snd_prod μ ν) hX hY
  rw [neg_zero] at hY hIP
  exact ⟨isNonDirac_mExpGIGProb 0 _, isNonDirac_mExpGIGProb (-0) _,
    indepFun_fst_snd_prod μ ν, hX, hY, hIP.1, hIP.2.1, hIP.2.2⟩

/-- Concrete intended-domain witness for the generalized box-ball local map `BBS(2, 3)`:
`bbsLocalMap` is a reversible Yang--Baxter family on `ℤ × ℤ`, restricts to a bijection on
`{0, 1, 2} × {0, 1, 2, 3}`, and performs the nontrivial carrier step `(2, 2) ↦ (1, 3)`. -/
theorem witness_bbsLocalMap_reversibleYB_and_grid :
    IsReversibleYangBaxter bbsLocalMap ∧
      Set.BijOn (bbsLocalMap 2 3)
        (Set.Icc (0 : ℤ) 2 ×ˢ Set.Icc (0 : ℤ) 3)
        (Set.Icc (0 : ℤ) 2 ×ˢ Set.Icc (0 : ℤ) 3) ∧
      (2, 2) ∈ Set.Icc (0 : ℤ) 2 ×ˢ Set.Icc (0 : ℤ) 3 ∧
      bbsLocalMap 2 3 (2, 2) = (1, 3) ∧
      bbsLocalMap 2 3 (2, 2) ∈ Set.Icc (0 : ℤ) 2 ×ˢ Set.Icc (0 : ℤ) 3 := by
  have hstep : bbsLocalMap 2 3 (2, 2) = (1, 3) := by rw [bbsLocalMap_apply]; norm_num
  have hin : ((2 : ℤ), (2 : ℤ)) ∈ Set.Icc (0 : ℤ) 2 ×ˢ Set.Icc (0 : ℤ) 3 := by simp
  exact ⟨isReversibleYangBaxter_bbsLocalMap, bijOn_bbsLocalMap_Icc 2 3, hin, hstep,
    bbsLocalMap_mem_Icc hin.1 hin.2⟩

end Papers.arxiv_2504_21359

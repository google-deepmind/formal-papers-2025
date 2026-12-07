module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei
   Wang, Yisen Wang, "Projection Head is Secretly an Information Bottleneck", arXiv:2503.00507
   (v2), https://arxiv.org/abs/2503.00507v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00507.Defs

/-!
# Information-Theoretic Lower and Upper Bounds on Downstream Task Performance

Formalizes the information-bottleneck lower and upper bounds on encoder downstream task mutual
information `I(Y; Z₁)` along the five-stage contrastive representation learning Markov chain
`Y → X → Z₁ → Z₂ → R` from `arXiv:2503.00507v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00507.mutualInfo_Y_Z1_eq_joint_Z1_R`,
  `Papers.arxiv_2503_00507.jointEntropy_Z1_R_ge_condEntropy_add`,
  `Papers.arxiv_2503_00507.condEntropy_Z1_R_given_Y_le`: intermediate chain-rule and
  data-processing steps for the downstream lower bound.
- `Papers.arxiv_2503_00507.downstream_lower_bound`: information-bottleneck lower bound
  `I(Z₁; R) - I(Z₁; Z₂) + I(R; Y) ≤ I(Y; Z₁)` on encoder downstream mutual information.
- `Papers.arxiv_2503_00507.toReal_mutualInfoRV_le_shannonEntropyRVReal`,
  `Papers.arxiv_2503_00507.downstream_lower_bound_id_projector`: upper bound `I(Z₁; Z₂) ≤ H(Z₁)`
  and boundary specialization `Z₂ = Z₁` without a projection head (`I(Z₁; Z₁) = H(Z₁)`).
- `Papers.arxiv_2503_00507.mutualInfo_Y_Z1_eq_joint_Z1_Z2`,
  `Papers.arxiv_2503_00507.mutualInfo_Y_joint_Z1_Z2_eq_add`,
  `Papers.arxiv_2503_00507.condMutualInfo_Y_Z1_given_Z2_le`: intermediate conditional
  mutual-information identities and bounds for the downstream upper bound.
- `Papers.arxiv_2503_00507.downstream_upper_bound`: upper bound
  `I(Y; Z₁) ≤ I(Y; Z₂) - I(Z₁; Z₂) + H(Z₁)` on encoder downstream mutual information.
- `Papers.arxiv_2503_00507.downstream_information_sandwich`: combined two-sided sandwich
  `I(Y; Z₂) ≤ I(Y; Z₁) ≤ I(Y; Z₂) + H(Z₁ ∣ Z₂)`.
- `Papers.arxiv_2503_00507.exists_nondegenerate_contrastive_flow`,
  `Papers.arxiv_2503_00507.exists_fin_five_strict_downstream_gap`: explicit finite-alphabet
  non-vacuity and strictness witnesses on `Y → X → Z₁ → Z₂ → R`.

## Source correspondence

- Downstream lower bound (`camera_ready.tex:156-175`, and Appendix A.2,
  `camera_ready.tex:545-571`): `mutualInfo_Y_Z1_eq_joint_Z1_R`,
  `jointEntropy_Z1_R_ge_condEntropy_add`, `condEntropy_Z1_R_given_Y_le`, `downstream_lower_bound`.
- Identity-projector boundary discussion (`camera_ready.tex:183`):
  `toReal_mutualInfoRV_le_shannonEntropyRVReal`, `downstream_lower_bound_id_projector`.
- Downstream upper bound (`camera_ready.tex:189-204`, and Appendix A.3,
  `camera_ready.tex:573-590`): `mutualInfo_Y_Z1_eq_joint_Z1_Z2`,
  `mutualInfo_Y_joint_Z1_Z2_eq_add`, `condMutualInfo_Y_Z1_given_Z2_le`,
  `downstream_upper_bound`, `downstream_information_sandwich`.
- Downstream comparison direction (`camera_ready.tex:865`, Appendix B.9):
  `exists_fin_five_strict_downstream_gap`.

## Formalization Notes

None on the main lower and upper bound theorems (`\label{theorem-1}` and `\label{theorem-2}`). In
Appendix B.9 (`camera_ready.tex:865`), the prose writes `$I(Y;Z_1) \leq I(Y;Z_2)$`, reversing the
data-processing inequality `I(Y; Z₂) ≤ I(Y; Z₁)` along `Y → Z₁ → Z₂`;
`downstream_information_sandwich` establishes `I(Y; Z₂) ≤ I(Y; Z₁)` and
`exists_fin_five_strict_downstream_gap` exhibits a five-stage chain with `I(Y; Z₂) < I(Y; Z₁)`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_00507

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

universe u v

/-! ### 1. Downstream lower bound and intermediate steps -/

section DownstreamLowerBound

variable {Ω : Type v} [MeasurableSpace Ω] {αY αX αZ₁ αZ₂ αR : Type u}
  [MeasurableSpace αY] [MeasurableSingletonClass αY]
  [MeasurableSpace αX] [MeasurableSingletonClass αX]
  [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
  [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
  [MeasurableSpace αR] [MeasurableSingletonClass αR]
  {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Along the contrastive information flow `Y → X → Z₁ → Z₂ → R`, conditioning on `Z₁` screens
off `R` from `Y`, so `I(Y; Z₁) = I(Y; (Z₁, R))`. -/
theorem mutualInfo_Y_Z1_eq_joint_Z1_R
    [Finite αY] [Finite αX] [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Y Z₁ P).toReal = (mutualInfoRV Y (fun ω ↦ (Z₁ ω, R ω)) P).toReal :=
  (hMC.toReal_mutualInfoRV_prod_right_eq_of_le (measurable_flowChain hY hX hZ₁ hZ₂ hR)
    (i := 0) (j := 2) (k := 4) (by decide) (by decide)).symm

omit [MeasurableSingletonClass αY] [MeasurableSingletonClass αX] in
/-- Along `Y → X → Z₁ → Z₂ → R`, the data-processing inequality `I(Z₁; R) ≤ I(Z₁; Z₂)` yields the
joint entropy lower bound `H(Z₁ ∣ Z₂) + H(R) ≤ H(Z₁, R)`. -/
theorem jointEntropy_Z1_R_ge_condEntropy_add
    [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    condEntropyRVReal Z₁ Z₂ P + shannonEntropyRVReal R P ≤
      shannonEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) P := by
  have hDPI : (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₁ Z₂ P).toReal :=
    (information_processing_of_flowChain hY hX hZ₁ hZ₂ hR hMC).1
  have hI_Z1R : (mutualInfoRV Z₁ R P).toReal =
      shannonEntropyRVReal Z₁ P + shannonEntropyRVReal R P -
        shannonEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) P :=
    toReal_mutualInfoRV_eq_add_sub_joint hZ₁.aemeasurable hR.aemeasurable
  have hI_Z1Z2 : (mutualInfoRV Z₁ Z₂ P).toReal =
      shannonEntropyRVReal Z₁ P - condEntropyRVReal Z₁ Z₂ P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable
  linarith

omit [MeasurableSingletonClass αX] [MeasurableSingletonClass αZ₂] in
/-- Chain-rule and conditioning upper bound `H((Z₁, R) ∣ Y) ≤ H(R ∣ Y) + H(Z₁ ∣ R)`. -/
theorem condEntropy_Z1_R_given_Y_le
    [Fintype αY] [Fintype αZ₁] [Fintype αR]
    (hY : Measurable Y) (hZ₁ : Measurable Z₁) (hR : Measurable R) :
    condEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) Y P ≤
      condEntropyRVReal R Y P + condEntropyRVReal Z₁ R P := by
  have hchain : condEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) Y P =
      condEntropyRVReal R Y P + condEntropyRVReal Z₁ (fun ω ↦ (R ω, Y ω)) P :=
    condEntropyRVReal_prod_left hZ₁.aemeasurable hR.aemeasurable hY.aemeasurable
  have hswap : condEntropyRVReal Z₁ (fun ω ↦ (R ω, Y ω)) P =
      condEntropyRVReal Z₁ (fun ω ↦ (Y ω, R ω)) P := by
    change condEntropyRVReal Z₁ (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, R ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
      hZ₁.aemeasurable (hY.prodMk hR).aemeasurable
  have hdrop : condEntropyRVReal Z₁ (fun ω ↦ (Y ω, R ω)) P ≤ condEntropyRVReal Z₁ R P :=
    condEntropyRVReal_prod_right_le hZ₁.aemeasurable hY.aemeasurable hR.aemeasurable
  linarith

/-- **Information-Bottleneck Lower Bound on Downstream Performance**: along the five-stage
contrastive Markov chain `Y → X → Z₁ → Z₂ → R`, the mutual information between semantic labels `Y`
and encoder features `Z₁` satisfies `I(Z₁; R) - I(Z₁; Z₂) + I(R; Y) ≤ I(Y; Z₁)`. -/
theorem downstream_lower_bound
    [Finite αY] [Finite αX] [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Z₁ R P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal +
        (mutualInfoRV R Y P).toReal ≤ (mutualInfoRV Y Z₁ P).toReal := by
  let _ := Fintype.ofFinite αY
  let _ := Fintype.ofFinite αZ₁
  let _ := Fintype.ofFinite αZ₂
  let _ := Fintype.ofFinite αR
  have hjoint : (mutualInfoRV Y Z₁ P).toReal =
      shannonEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) P -
        condEntropyRVReal (fun ω ↦ (Z₁ ω, R ω)) Y P := by
    rw [mutualInfo_Y_Z1_eq_joint_Z1_R hY hX hZ₁ hZ₂ hR hMC,
      mutualInfoRV_comm hY.aemeasurable (hZ₁.prodMk hR).aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hZ₁.prodMk hR).aemeasurable hY.aemeasurable]
  have hH_ge := jointEntropy_Z1_R_ge_condEntropy_add hY hX hZ₁ hZ₂ hR hMC
  have hH_le := condEntropy_Z1_R_given_Y_le (P := P) hY hZ₁ hR
  have hI_Z1R : (mutualInfoRV Z₁ R P).toReal =
      shannonEntropyRVReal Z₁ P - condEntropyRVReal Z₁ R P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hR.aemeasurable
  have hI_Z1Z2 : (mutualInfoRV Z₁ Z₂ P).toReal =
      shannonEntropyRVReal Z₁ P - condEntropyRVReal Z₁ Z₂ P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable
  have hI_RY : (mutualInfoRV R Y P).toReal =
      shannonEntropyRVReal R P - condEntropyRVReal R Y P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hR.aemeasurable hY.aemeasurable
  linarith

omit [MeasurableSingletonClass αY] [MeasurableSingletonClass αX] [MeasurableSingletonClass αR] in
/-- For any measurable random variables `Z₁` and `Z₂` on finite alphabets, `I(Z₁; Z₂) ≤ H(Z₁)`. -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal
    [Fintype αZ₁] [Finite αZ₂] (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    (mutualInfoRV Z₁ Z₂ P).toReal ≤ shannonEntropyRVReal Z₁ P := by
  let _ := Fintype.ofFinite αZ₂
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable]
  linarith [condEntropyRVReal_nonneg Z₁ Z₂ P]

/-- **Identity-Projector Boundary Case (`Z₂ = Z₁`)**: without a projection head (`Z₂ = Z₁`),
`I(Z₁; Z₁) = H(Z₁)` attains its maximum and the downstream lower bound specializes to
`I(Z₁; R) - H(Z₁) + I(R; Y) ≤ I(Y; Z₁)`. -/
theorem downstream_lower_bound_id_projector
    [Finite αY] [Finite αX] [Fintype αZ₁] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₁ R) P) :
    (mutualInfoRV Z₁ Z₁ P).toReal = shannonEntropyRVReal Z₁ P ∧
      (mutualInfoRV Z₁ R P).toReal - shannonEntropyRVReal Z₁ P +
        (mutualInfoRV R Y P).toReal ≤ (mutualInfoRV Y Z₁ P).toReal := by
  have hself : (mutualInfoRV Z₁ Z₁ P).toReal = shannonEntropyRVReal Z₁ P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₁.aemeasurable,
      show condEntropyRVReal Z₁ Z₁ P = condEntropyRVReal (id ∘ Z₁) Z₁ P from rfl,
      condEntropyRVReal_comp_self (g := id) measurable_id hZ₁.aemeasurable, sub_zero]
  refine ⟨hself, ?_⟩
  have hlb := downstream_lower_bound hY hX hZ₁ hZ₁ hR hMC
  rwa [hself] at hlb

end DownstreamLowerBound

/-! ### 2. Downstream upper bound, sandwich, and intermediate steps -/

section DownstreamUpperBound

variable {Ω : Type v} [MeasurableSpace Ω] {αY αX αZ₁ αZ₂ αR : Type u}
  [MeasurableSpace αY] [MeasurableSingletonClass αY]
  [MeasurableSpace αX] [MeasurableSingletonClass αX]
  [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
  [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
  [MeasurableSpace αR] [MeasurableSingletonClass αR]
  {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Along `Y → X → Z₁ → Z₂ → R`, conditioning on `Z₁` screens off `Z₂` from `Y`, so
`I(Y; Z₁) = I(Y; (Z₁, Z₂))`. -/
theorem mutualInfo_Y_Z1_eq_joint_Z1_Z2
    [Finite αY] [Finite αX] [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Y Z₁ P).toReal = (mutualInfoRV Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P).toReal :=
  (hMC.toReal_mutualInfoRV_prod_right_eq_of_le (measurable_flowChain hY hX hZ₁ hZ₂ hR)
    (i := 0) (j := 2) (k := 3) (by decide) (by decide)).symm

/-- Chain rule for mutual information decomposing `I(Y; (Z₁, Z₂)) = I(Y; Z₁ ∣ Z₂) + I(Y; Z₂)`. -/
theorem mutualInfo_Y_joint_Z1_Z2_eq_add
    [Fintype αY] [Fintype αZ₁] [Fintype αZ₂]
    (hY : Measurable Y) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    (mutualInfoRV Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P).toReal =
      condMutualInfoRVReal Y Z₁ Z₂ P + (mutualInfoRV Y Z₂ P).toReal := by
  have h1 : (mutualInfoRV Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P).toReal =
      shannonEntropyRVReal Y P - condEntropyRVReal Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable (hZ₁.prodMk hZ₂).aemeasurable
  have h2 : condMutualInfoRVReal Y Z₁ Z₂ P =
      condEntropyRVReal Y Z₂ P - condEntropyRVReal Y (fun ω ↦ (Z₁ ω, Z₂ ω)) P :=
    condMutualInfoRVReal_eq_cond_sub hY.aemeasurable hZ₁.aemeasurable hZ₂.aemeasurable
  have h3 : (mutualInfoRV Y Z₂ P).toReal =
      shannonEntropyRVReal Y P - condEntropyRVReal Y Z₂ P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY.aemeasurable hZ₂.aemeasurable
  linarith

/-- Conditional mutual information `I(Y; Z₁ ∣ Z₂)` is bounded above by the conditional entropy
`H(Z₁ ∣ Z₂)`. -/
theorem condMutualInfo_Y_Z1_given_Z2_le
    [Fintype αY] [Fintype αZ₁] [Fintype αZ₂]
    (hY : Measurable Y) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    condMutualInfoRVReal Y Z₁ Z₂ P ≤ condEntropyRVReal Z₁ Z₂ P := by
  have hcomm : condMutualInfoRVReal Y Z₁ Z₂ P = condMutualInfoRVReal Z₁ Y Z₂ P :=
    condMutualInfoRVReal_comm hY.aemeasurable hZ₁.aemeasurable hZ₂.aemeasurable
  have hsub : condMutualInfoRVReal Z₁ Y Z₂ P =
      condEntropyRVReal Z₁ Z₂ P - condEntropyRVReal Z₁ (fun ω ↦ (Y ω, Z₂ ω)) P :=
    condMutualInfoRVReal_eq_cond_sub hZ₁.aemeasurable hY.aemeasurable hZ₂.aemeasurable
  have hnonneg : 0 ≤ condEntropyRVReal Z₁ (fun ω ↦ (Y ω, Z₂ ω)) P :=
    condEntropyRVReal_nonneg _ _ P
  linarith

/-- **Information-Bottleneck Upper Bound on Downstream Performance**: along the five-stage
contrastive Markov chain `Y → X → Z₁ → Z₂ → R`, the downstream mutual information `I(Y; Z₁)`
satisfies `I(Y; Z₁) ≤ I(Y; Z₂) - I(Z₁; Z₂) + H(Z₁)`. -/
theorem downstream_upper_bound
    [Finite αY] [Finite αX] [Fintype αZ₁] [Finite αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Y Z₁ P).toReal ≤
      (mutualInfoRV Y Z₂ P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal +
        shannonEntropyRVReal Z₁ P := by
  let _ := Fintype.ofFinite αY
  let _ := Fintype.ofFinite αZ₂
  have h1 := mutualInfo_Y_Z1_eq_joint_Z1_Z2 hY hX hZ₁ hZ₂ hR hMC
  have h2 := mutualInfo_Y_joint_Z1_Z2_eq_add (P := P) hY hZ₁ hZ₂
  have h3 := condMutualInfo_Y_Z1_given_Z2_le (P := P) hY hZ₁ hZ₂
  have h4 : (mutualInfoRV Z₁ Z₂ P).toReal =
      shannonEntropyRVReal Z₁ P - condEntropyRVReal Z₁ Z₂ P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable
  linarith

/-- **Two-Sided Downstream Information Sandwich**: along `Y → X → Z₁ → Z₂ → R`, encoder
downstream mutual information `I(Y; Z₁)` is sandwiched between projector downstream mutual
information `I(Y; Z₂)` and `I(Y; Z₂) + H(Z₁ ∣ Z₂)`. -/
theorem downstream_information_sandwich
    [Finite αY] [Finite αX] [Fintype αZ₁] [Fintype αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Y Z₂ P).toReal ≤ (mutualInfoRV Y Z₁ P).toReal ∧
      (mutualInfoRV Y Z₁ P).toReal ≤ (mutualInfoRV Y Z₂ P).toReal + condEntropyRVReal Z₁ Z₂ P := by
  let _ := Fintype.ofFinite αY
  refine ⟨?_, ?_⟩
  · exact hMC.toReal_mutualInfoRV_le_left (measurable_flowChain hY hX hZ₁ hZ₂ hR)
      (i := 0) (j := 2) (k := 3) (by decide) (by decide)
  · have hub := downstream_upper_bound hY hX hZ₁ hZ₂ hR hMC
    have hI : (mutualInfoRV Z₁ Z₂ P).toReal =
        shannonEntropyRVReal Z₁ P - condEntropyRVReal Z₁ Z₂ P :=
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable
    linarith

end DownstreamUpperBound

/-! ### 3. Non-vacuity and strictness witnesses -/

section Witnesses

private abbrev Coin4 := (Bool × Bool) × (Bool × Bool)

private noncomputable def fairCoin : Measure Bool :=
  (PMF.uniformFintype Bool).toMeasure

private noncomputable def fairPair : Measure (Bool × Bool) :=
  fairCoin.prod fairCoin

private noncomputable def fairCoin4 : Measure Coin4 :=
  fairPair.prod fairPair

private instance : IsProbabilityMeasure fairCoin := by
  dsimp [fairCoin]; infer_instance

private instance : IsProbabilityMeasure fairPair := by
  dsimp [fairPair]; infer_instance

private instance : IsProbabilityMeasure fairCoin4 := by
  dsimp [fairCoin4]; infer_instance

private def witnessY : Coin4 → (Bool × Bool) × Bool := fun ω ↦ (ω.1, ω.2.1)
private def witnessX : Coin4 → Coin4 := id
private def witnessZ₁ : Coin4 → Coin4 := id
private def witnessZ₂ : Coin4 → Bool × Bool := Prod.fst
private def witnessR : Coin4 → Bool := Prod.fst ∘ Prod.fst

private lemma measurable_witnessY : Measurable witnessY :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private lemma measurable_witnessX : Measurable witnessX := measurable_id
private lemma measurable_witnessZ₁ : Measurable witnessZ₁ := measurable_id
private lemma measurable_witnessZ₂ : Measurable witnessZ₂ := measurable_fst
private lemma measurable_witnessR : Measurable witnessR := measurable_fst.comp measurable_fst

private lemma isDiscreteMarkovChain_witness :
    IsDiscreteMarkovChain
      (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR) fairCoin4 := by
  have hW := measurable_flowChain measurable_witnessY measurable_witnessX
    measurable_witnessZ₁ measurable_witnessZ₂ measurable_witnessR
  rw [isDiscreteMarkovChain_iff]
  intro k hk
  rw [blockCondIndep_iff]
  rcases k with _ | _ | _ | _ | k
  · have h0set : ((Finset.univ.filter fun j : Fin 5 ↦ j.val < 0 : Finset (Fin 5)) :
        Set (Fin 5)) = ∅ := by
      ext j
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_empty_iff_false, iff_false]
      omega
    rw [h0set, blockSigma_empty]
    exact subsigmaCondIndep_bot_right _ _ (blockSigma_le _ fun i _ ↦ hW i)
  · refine subsigmaCondIndep_of_le_left
      (blockSigma_le _ fun i _ ↦ hW i) (blockSigma_le_iff.mpr ?_)
      (blockSigma_le _ fun i _ ↦ hW i)
    rintro _ rfl
    exact show Measurable[blockSigma (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR)
        {(1 : Fin 5)}]
      (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR 1) from
        measurable_blockSigma_of_mem (Set.mem_singleton (1 : Fin 5))
  · refine subsigmaCondIndep_of_le_left
      (blockSigma_le _ fun i _ ↦ hW i) (blockSigma_le_iff.mpr ?_)
      (blockSigma_le _ fun i _ ↦ hW i)
    rintro _ rfl
    exact measurable_fst.comp (show Measurable[blockSigma
        (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR) {(2 : Fin 5)}]
      (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR 2) from
        measurable_blockSigma_of_mem (Set.mem_singleton (2 : Fin 5)))
  · refine subsigmaCondIndep_of_le_left
      (blockSigma_le _ fun i _ ↦ hW i) (blockSigma_le_iff.mpr ?_)
      (blockSigma_le _ fun i _ ↦ hW i)
    rintro _ rfl
    exact measurable_fst.comp (show Measurable[blockSigma
        (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR) {(3 : Fin 5)}]
      (flowChain witnessY witnessX witnessZ₁ witnessZ₂ witnessR 3) from
        measurable_blockSigma_of_mem (Set.mem_singleton (3 : Fin 5)))
  · omega

private lemma shannonEntropyReal_fairCoin : shannonEntropyReal fairCoin = Real.log 2 := by
  rw [fairCoin, shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
  simp only [Fintype.card_bool, Nat.cast_ofNat]

private lemma shannonEntropyReal_fairPair :
    shannonEntropyReal fairPair = 2 * Real.log 2 := by
  have hind : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[fairPair] Prod.snd :=
    indepFun_prod (μ := fairCoin) (ν := fairCoin) measurable_id measurable_id
  have hprod : shannonEntropyRVReal (fun p : Bool × Bool ↦ (p.1, p.2)) fairPair =
      shannonEntropyRVReal Prod.fst fairPair + shannonEntropyRVReal Prod.snd fairPair :=
    (shannonEntropyRVReal_prod_eq_add_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr hind
  have hfst : shannonEntropyRVReal Prod.fst fairPair = Real.log 2 := by
    rw [shannonEntropyRVReal_def, fairPair, Measure.map_fst_prod, measure_univ, one_smul,
      shannonEntropyReal_fairCoin]
  have hsnd : shannonEntropyRVReal Prod.snd fairPair = Real.log 2 := by
    rw [shannonEntropyRVReal_def, fairPair, Measure.map_snd_prod, measure_univ, one_smul,
      shannonEntropyReal_fairCoin]
  have hid : shannonEntropyRVReal (fun p : Bool × Bool ↦ (p.1, p.2)) fairPair =
      shannonEntropyReal fairPair := by
    rw [show (fun p : Bool × Bool ↦ (p.1, p.2)) = id from rfl,
      shannonEntropyRVReal_def, Measure.map_id]
  linarith

private lemma shannonEntropyRVReal_witnessZ₂ :
    shannonEntropyRVReal witnessZ₂ fairCoin4 = 2 * Real.log 2 := by
  rw [shannonEntropyRVReal_def, witnessZ₂, fairCoin4, Measure.map_fst_prod, measure_univ,
    one_smul, shannonEntropyReal_fairPair]

private lemma shannonEntropyRVReal_witnessZ₁ :
    shannonEntropyRVReal witnessZ₁ fairCoin4 = 4 * Real.log 2 := by
  have hind : (Prod.fst : Coin4 → Bool × Bool) ⟂ᵢ[fairCoin4] Prod.snd :=
    indepFun_prod (μ := fairPair) (ν := fairPair) measurable_id measurable_id
  have hprod : shannonEntropyRVReal (fun ω : Coin4 ↦ (ω.1, ω.2)) fairCoin4 =
      shannonEntropyRVReal Prod.fst fairCoin4 + shannonEntropyRVReal Prod.snd fairCoin4 :=
    (shannonEntropyRVReal_prod_eq_add_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr hind
  have hfst : shannonEntropyRVReal Prod.fst fairCoin4 = 2 * Real.log 2 :=
    shannonEntropyRVReal_witnessZ₂
  have hsnd : shannonEntropyRVReal Prod.snd fairCoin4 = 2 * Real.log 2 := by
    rw [shannonEntropyRVReal_def, fairCoin4, Measure.map_snd_prod, measure_univ, one_smul,
      shannonEntropyReal_fairPair]
  have hid : shannonEntropyRVReal (fun ω : Coin4 ↦ (ω.1, ω.2)) fairCoin4 =
      shannonEntropyRVReal witnessZ₁ fairCoin4 := rfl
  linarith

private lemma shannonEntropyRVReal_witnessY :
    shannonEntropyRVReal witnessY fairCoin4 = 3 * Real.log 2 := by
  have hind : (Prod.fst : Coin4 → Bool × Bool) ⟂ᵢ[fairCoin4]
      (fun ω : Coin4 ↦ ω.2.1) :=
    indepFun_prod (μ := fairPair) (ν := fairPair) measurable_id measurable_fst
  have hprod : shannonEntropyRVReal witnessY fairCoin4 =
      shannonEntropyRVReal Prod.fst fairCoin4 +
        shannonEntropyRVReal (fun ω : Coin4 ↦ ω.2.1) fairCoin4 :=
    (shannonEntropyRVReal_prod_eq_add_iff measurable_fst.aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mpr hind
  have hfst : shannonEntropyRVReal Prod.fst fairCoin4 = 2 * Real.log 2 :=
    shannonEntropyRVReal_witnessZ₂
  have hsnd : shannonEntropyRVReal (fun ω : Coin4 ↦ ω.2.1) fairCoin4 = Real.log 2 := by
    rw [shannonEntropyRVReal_def,
      show fairCoin4.map (fun ω : Coin4 ↦ ω.2.1) = (fairCoin4.map Prod.snd).map Prod.fst from
        (Measure.map_map measurable_fst measurable_snd).symm,
      fairCoin4, Measure.map_snd_prod, measure_univ, one_smul, fairPair, Measure.map_fst_prod,
      measure_univ, one_smul, shannonEntropyReal_fairCoin]
  linarith

private lemma shannonEntropyRVReal_witnessR :
    shannonEntropyRVReal witnessR fairCoin4 = Real.log 2 := by
  rw [shannonEntropyRVReal_def, witnessR,
    show fairCoin4.map (Prod.fst ∘ Prod.fst) = (fairCoin4.map Prod.fst).map Prod.fst from
      (Measure.map_map measurable_fst measurable_fst).symm,
    fairCoin4, Measure.map_fst_prod, measure_univ, one_smul, fairPair, Measure.map_fst_prod,
    measure_univ, one_smul, shannonEntropyReal_fairCoin]

private lemma toReal_mutualInfoRV_of_comp {Ω' α β : Type*} [MeasurableSpace Ω']
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : Ω' → α} {g : α → β} (hU : Measurable U) (hg : Measurable g) :
    (mutualInfoRV U (g ∘ U) P').toReal = shannonEntropyRVReal (g ∘ U) P' := by
  let _ := Fintype.ofFinite α
  rw [mutualInfoRV_comm hU.aemeasurable (hg.comp hU).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hg.comp hU).aemeasurable hU.aemeasurable,
    condEntropyRVReal_comp_self hg hU.aemeasurable, sub_zero]

/-- **Non-Vacuity and Strictness Witness**: there exists an explicit finite probability space
`(Ω, P)` and a five-stage discrete Markov chain `Y → X → Z₁ → Z₂ → R` with non-vanishing
downstream and contrastive information `0 < I(Y; Z₁)` and `0 < I(Z₁; R)`, strict projection
compression `I(Z₁; R) < I(Z₁; Z₂) < H(Z₁)`, and strict inequality in both the lower bound
`I(Z₁; R) - I(Z₁; Z₂) + I(R; Y) < I(Y; Z₁)` and the upper bound
`I(Y; Z₁) < I(Y; Z₂) - I(Z₁; Z₂) + H(Z₁)`. -/
theorem exists_nondegenerate_contrastive_flow :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (αY αX αZ₁ αZ₂ αR : Type)
      (_ : Fintype αY) (_ : MeasurableSpace αY) (_ : MeasurableSingletonClass αY)
      (_ : Fintype αX) (_ : MeasurableSpace αX) (_ : MeasurableSingletonClass αX)
      (_ : Fintype αZ₁) (_ : MeasurableSpace αZ₁) (_ : MeasurableSingletonClass αZ₁)
      (_ : Fintype αZ₂) (_ : MeasurableSpace αZ₂) (_ : MeasurableSingletonClass αZ₂)
      (_ : Fintype αR) (_ : MeasurableSpace αR) (_ : MeasurableSingletonClass αR)
      (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR),
      IsProbabilityMeasure P ∧
      Measurable Y ∧ Measurable X ∧ Measurable Z₁ ∧ Measurable Z₂ ∧ Measurable R ∧
      IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P ∧
      0 < (mutualInfoRV Y Z₁ P).toReal ∧
      0 < (mutualInfoRV Z₁ R P).toReal ∧
      (mutualInfoRV Z₁ R P).toReal < (mutualInfoRV Z₁ Z₂ P).toReal ∧
      (mutualInfoRV Z₁ Z₂ P).toReal < shannonEntropyRVReal Z₁ P ∧
      (mutualInfoRV Z₁ R P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal +
        (mutualInfoRV R Y P).toReal < (mutualInfoRV Y Z₁ P).toReal ∧
      (mutualInfoRV Y Z₁ P).toReal <
        (mutualInfoRV Y Z₂ P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal +
          shannonEntropyRVReal Z₁ P := by
  refine ⟨Coin4, inferInstance, fairCoin4,
    (Bool × Bool) × Bool, Coin4, Coin4, Bool × Bool, Bool,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    witnessY, witnessX, witnessZ₁, witnessZ₂, witnessR,
    inferInstance, measurable_witnessY, measurable_witnessX,
    measurable_witnessZ₁, measurable_witnessZ₂, measurable_witnessR,
    isDiscreteMarkovChain_witness, ?_⟩
  have hI_YZ1 : (mutualInfoRV witnessY witnessZ₁ fairCoin4).toReal = 3 * Real.log 2 := by
    rw [mutualInfoRV_comm measurable_witnessY.aemeasurable measurable_witnessZ₁.aemeasurable]
    exact (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessZ₁
      measurable_witnessY).trans shannonEntropyRVReal_witnessY
  have hI_YZ2 : (mutualInfoRV witnessY witnessZ₂ fairCoin4).toReal = 2 * Real.log 2 :=
    (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessY
      measurable_fst).trans shannonEntropyRVReal_witnessZ₂
  have hI_Z1Z2 : (mutualInfoRV witnessZ₁ witnessZ₂ fairCoin4).toReal = 2 * Real.log 2 :=
    (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessZ₁
      measurable_fst).trans shannonEntropyRVReal_witnessZ₂
  have hI_Z1R : (mutualInfoRV witnessZ₁ witnessR fairCoin4).toReal = Real.log 2 :=
    (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessZ₁
      (measurable_fst.comp measurable_fst)).trans shannonEntropyRVReal_witnessR
  have hI_RY : (mutualInfoRV witnessR witnessY fairCoin4).toReal = Real.log 2 := by
    rw [mutualInfoRV_comm measurable_witnessR.aemeasurable measurable_witnessY.aemeasurable]
    exact (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessY
      (measurable_fst.comp measurable_fst)).trans shannonEntropyRVReal_witnessR
  have hH_Z1 := shannonEntropyRVReal_witnessZ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Strict Downstream Information Gap Witness**: there exists an explicit five-stage discrete
Markov chain `Y → X → Z₁ → Z₂ → R` satisfying `I(Y; Z₂) < I(Y; Z₁)`, demonstrating that
discarding task-relevant features in the projection head strictly reduces downstream mutual
information from `Z₁` to `Z₂`. -/
theorem exists_fin_five_strict_downstream_gap :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (αY αX αZ₁ αZ₂ αR : Type)
      (_ : Fintype αY) (_ : MeasurableSpace αY) (_ : MeasurableSingletonClass αY)
      (_ : Fintype αX) (_ : MeasurableSpace αX) (_ : MeasurableSingletonClass αX)
      (_ : Fintype αZ₁) (_ : MeasurableSpace αZ₁) (_ : MeasurableSingletonClass αZ₁)
      (_ : Fintype αZ₂) (_ : MeasurableSpace αZ₂) (_ : MeasurableSingletonClass αZ₂)
      (_ : Fintype αR) (_ : MeasurableSpace αR) (_ : MeasurableSingletonClass αR)
      (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR),
      IsProbabilityMeasure P ∧
      Measurable Y ∧ Measurable X ∧ Measurable Z₁ ∧ Measurable Z₂ ∧ Measurable R ∧
      IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P ∧
      (mutualInfoRV Y Z₂ P).toReal < (mutualInfoRV Y Z₁ P).toReal := by
  refine ⟨Coin4, inferInstance, fairCoin4,
    (Bool × Bool) × Bool, Coin4, Coin4, Bool × Bool, Bool,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    witnessY, witnessX, witnessZ₁, witnessZ₂, witnessR,
    inferInstance, measurable_witnessY, measurable_witnessX,
    measurable_witnessZ₁, measurable_witnessZ₂, measurable_witnessR,
    isDiscreteMarkovChain_witness, ?_⟩
  have hI_YZ1 : (mutualInfoRV witnessY witnessZ₁ fairCoin4).toReal = 3 * Real.log 2 := by
    rw [mutualInfoRV_comm measurable_witnessY.aemeasurable measurable_witnessZ₁.aemeasurable]
    exact (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessZ₁
      measurable_witnessY).trans shannonEntropyRVReal_witnessY
  have hI_YZ2 : (mutualInfoRV witnessY witnessZ₂ fairCoin4).toReal = 2 * Real.log 2 :=
    (toReal_mutualInfoRV_of_comp (P' := fairCoin4) measurable_witnessY
      measurable_fst).trans shannonEntropyRVReal_witnessZ₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Witnesses

end Papers.arxiv_2503_00507

end

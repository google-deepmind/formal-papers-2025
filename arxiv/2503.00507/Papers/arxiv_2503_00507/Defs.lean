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

public import PaperLib.InformationTheory.Entropy.DataProcessing

/-!
# Contrastive Information Flow and Auxiliary Cutoff and Processing Lemmas

Formalizes the discrete Markov information-flow formulation of contrastive representation learning
and the auxiliary information-cutoff and information-processing lemmas from `arXiv:2503.00507v2`
under standard Lean axioms.

In contrastive pretraining with a projection head (`camera_ready.tex`, Section 3.1 and Figure 1),
semantic labels `Y` generate input samples `X`, the backbone encoder maps `X` to encoder features
`Z₁`, the projection head maps `Z₁` to projector features `Z₂`, and the self-supervised contrastive
objective targets `R`, forming the five-stage discrete Markov chain `Y → X → Z₁ → Z₂ → R`
(`InformationTheory.IsDiscreteMarkovChain`).

## Main declarations

- `Papers.arxiv_2503_00507.FlowSpace`, `Papers.arxiv_2503_00507.flowChain`: five-stage
  heterogeneous state family and random-variable chain `(Y, X, Z₁, Z₂, R)` indexed by `Fin 5`.
- `Papers.arxiv_2503_00507.TriFlowSpace`, `Papers.arxiv_2503_00507.triFlowChain`: three-stage
  heterogeneous state family and random-variable chain `(U₁, U₂, U₃)` indexed by `Fin 3`, together
  with subchain extraction (`isDiscreteMarkovChain_Y_Z1_R`, `isDiscreteMarkovChain_Z1_Z2_R`,
  `isDiscreteMarkovChain_Y_Z1_Z2`).
- `Papers.arxiv_2503_00507.information_cutoff`: conditional mutual information cutoff
  `I(Y; R ∣ Z₁) = 0 ∧ I(Y; Z₂ ∣ Z₁) = 0` along `Y → X → Z₁ → Z₂ → R`.
- `Papers.arxiv_2503_00507.information_processing`: data-processing bounds
  `I(Z₁; R) ≤ I(Z₁; Z₂) ∧ I(Z₁; R) ≤ I(Z₂; R)` along `Z₁ → Z₂ → R` (and along
  `Y → X → Z₁ → Z₂ → R` via `information_processing_of_flowChain`).

## Source correspondence

- Problem setups (`camera_ready.tex:134-149`): `FlowSpace`, `flowChain`,
  `TriFlowSpace`, `triFlowChain`.
- Lemma A.1 (`camera_ready.tex:503-523`): `condMutualInfo_Y_R_given_Z1_eq_zero`,
  `condMutualInfo_Y_Z2_given_Z1_eq_zero`, `information_cutoff`.
- Lemma A.2 (`camera_ready.tex:527-543`): `mutualInfo_Z1_R_Z2_eq_Z1_Z2`,
  `mutualInfo_R_Z1_Z2_eq_R_Z2`, `information_processing`, `information_processing_of_flowChain`.

## Formalization Notes

None on lemma statements (`\label{lem-1}` and `\label{lem-2}` hold unconditionally for every
finite-alphabet discrete Markov chain). In the proof prose of `\label{lem-2}`
(`camera_ready.tex:539`), `$I(Z_2; R \mid Z_1) = 0$` is a typographical slip for
`$I(R; Z_1 \mid Z_2) = 0$` used in the displayed chain on `camera_ready.tex:541`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_00507

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

universe u v

/-! ### 1. Three-stage and five-stage heterogeneous discrete Markov chains -/

section FlowCarriers

/-- Stage-indexed state space `(α₁, α₂, α₃)` for a three-stage discrete information flow
`U₁ → U₂ → U₃` allowing distinct alphabets at each stage. -/
@[expose] def TriFlowSpace (α₁ α₂ α₃ : Type u) (i : Fin 3) : Type u :=
  match i.val with
  | 0 => α₁
  | 1 => α₂
  | _ => α₃

lemma triFlowSpace_def (α₁ α₂ α₃ : Type u) (i : Fin 3) :
    TriFlowSpace α₁ α₂ α₃ i =
      match i.val with
      | 0 => α₁
      | 1 => α₂
      | _ => α₃ := rfl

@[simp] lemma triFlowSpace_zero (α₁ α₂ α₃ : Type u) : TriFlowSpace α₁ α₂ α₃ 0 = α₁ := rfl
@[simp] lemma triFlowSpace_one (α₁ α₂ α₃ : Type u) : TriFlowSpace α₁ α₂ α₃ 1 = α₂ := rfl
@[simp] lemma triFlowSpace_two (α₁ α₂ α₃ : Type u) : TriFlowSpace α₁ α₂ α₃ 2 = α₃ := rfl

/-- Finite-type instance on each stage of `TriFlowSpace`. -/
instance instFintypeTriFlowSpace {α₁ α₂ α₃ : Type u}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] (i : Fin 3) :
    Fintype (TriFlowSpace α₁ α₂ α₃ i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact inferInstanceAs (Fintype α₁)
  · exact inferInstanceAs (Fintype α₂)
  · exact inferInstanceAs (Fintype α₃)
  · omega

/-- Finite instance on each stage of `TriFlowSpace`. -/
instance instFiniteTriFlowSpace {α₁ α₂ α₃ : Type u}
    [Finite α₁] [Finite α₂] [Finite α₃] (i : Fin 3) :
    Finite (TriFlowSpace α₁ α₂ α₃ i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact inferInstanceAs (Finite α₁)
  · exact inferInstanceAs (Finite α₂)
  · exact inferInstanceAs (Finite α₃)
  · omega

/-- Measurable-space instance on each stage of `TriFlowSpace`. -/
instance instMeasurableSpaceTriFlowSpace {α₁ α₂ α₃ : Type u}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] (i : Fin 3) :
    MeasurableSpace (TriFlowSpace α₁ α₂ α₃ i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact inferInstanceAs (MeasurableSpace α₁)
  · exact inferInstanceAs (MeasurableSpace α₂)
  · exact inferInstanceAs (MeasurableSpace α₃)
  · omega

/-- Measurable-singleton instance on each stage of `TriFlowSpace`. -/
instance instMeasurableSingletonClassTriFlowSpace {α₁ α₂ α₃ : Type u}
    [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace α₃] [MeasurableSingletonClass α₃] (i : Fin 3) :
    MeasurableSingletonClass (TriFlowSpace α₁ α₂ α₃ i) := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact inferInstanceAs (MeasurableSingletonClass α₁)
  · exact inferInstanceAs (MeasurableSingletonClass α₂)
  · exact inferInstanceAs (MeasurableSingletonClass α₃)
  · omega

/-- Three-stage random-variable chain `(U₁, U₂, U₃)` indexed by `Fin 3`. -/
@[expose] def triFlowChain {Ω : Type v} {α₁ α₂ α₃ : Type u}
    (U₁ : Ω → α₁) (U₂ : Ω → α₂) (U₃ : Ω → α₃) :
    ∀ i : Fin 3, Ω → TriFlowSpace α₁ α₂ α₃ i
  | ⟨0, _⟩ => U₁
  | ⟨1, _⟩ => U₂
  | ⟨_ + 2, _⟩ => U₃

lemma triFlowChain_def {Ω : Type v} {α₁ α₂ α₃ : Type u}
    (U₁ : Ω → α₁) (U₂ : Ω → α₂) (U₃ : Ω → α₃) :
    triFlowChain U₁ U₂ U₃ = fun i ↦ match i with
      | ⟨0, _⟩ => U₁
      | ⟨1, _⟩ => U₂
      | ⟨_ + 2, _⟩ => U₃ := rfl

@[simp] lemma triFlowChain_zero {Ω : Type v} {α₁ α₂ α₃ : Type u}
    (U₁ : Ω → α₁) (U₂ : Ω → α₂) (U₃ : Ω → α₃) :
    triFlowChain U₁ U₂ U₃ 0 = U₁ := rfl

@[simp] lemma triFlowChain_one {Ω : Type v} {α₁ α₂ α₃ : Type u}
    (U₁ : Ω → α₁) (U₂ : Ω → α₂) (U₃ : Ω → α₃) :
    triFlowChain U₁ U₂ U₃ 1 = U₂ := rfl

@[simp] lemma triFlowChain_two {Ω : Type v} {α₁ α₂ α₃ : Type u}
    (U₁ : Ω → α₁) (U₂ : Ω → α₂) (U₃ : Ω → α₃) :
    triFlowChain U₁ U₂ U₃ 2 = U₃ := rfl

/-- Stagewise measurability of `triFlowChain U₁ U₂ U₃`. -/
lemma measurable_triFlowChain {Ω : Type v} [MeasurableSpace Ω] {α₁ α₂ α₃ : Type u}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    {U₁ : Ω → α₁} {U₂ : Ω → α₂} {U₃ : Ω → α₃}
    (h₁ : Measurable U₁) (h₂ : Measurable U₂) (h₃ : Measurable U₃) :
    ∀ i : Fin 3, Measurable (triFlowChain U₁ U₂ U₃ i)
  | ⟨0, _⟩ => h₁
  | ⟨1, _⟩ => h₂
  | ⟨2, _⟩ => h₃
  | ⟨_ + 3, hi⟩ => absurd hi (by omega)

/-- Stage-indexed state space `(αY, αX, αZ₁, αZ₂, αR)` for the five-stage contrastive learning
information flow `Y → X → Z₁ → Z₂ → R` (`camera_ready.tex:138`, Figure 1). -/
@[expose] def FlowSpace (αY αX αZ₁ αZ₂ αR : Type u) (i : Fin 5) : Type u :=
  match i.val with
  | 0 => αY
  | 1 => αX
  | 2 => αZ₁
  | 3 => αZ₂
  | _ => αR

lemma flowSpace_def (αY αX αZ₁ αZ₂ αR : Type u) (i : Fin 5) :
    FlowSpace αY αX αZ₁ αZ₂ αR i =
      match i.val with
      | 0 => αY
      | 1 => αX
      | 2 => αZ₁
      | 3 => αZ₂
      | _ => αR := rfl

@[simp] lemma flowSpace_zero (αY αX αZ₁ αZ₂ αR : Type u) :
    FlowSpace αY αX αZ₁ αZ₂ αR 0 = αY := rfl
@[simp] lemma flowSpace_one (αY αX αZ₁ αZ₂ αR : Type u) :
    FlowSpace αY αX αZ₁ αZ₂ αR 1 = αX := rfl
@[simp] lemma flowSpace_two (αY αX αZ₁ αZ₂ αR : Type u) :
    FlowSpace αY αX αZ₁ αZ₂ αR 2 = αZ₁ := rfl
@[simp] lemma flowSpace_three (αY αX αZ₁ αZ₂ αR : Type u) :
    FlowSpace αY αX αZ₁ αZ₂ αR 3 = αZ₂ := rfl
@[simp] lemma flowSpace_four (αY αX αZ₁ αZ₂ αR : Type u) :
    FlowSpace αY αX αZ₁ αZ₂ αR 4 = αR := rfl

/-- Finite-type instance on each stage of `FlowSpace`. -/
instance instFintypeFlowSpace {αY αX αZ₁ αZ₂ αR : Type u}
    [Fintype αY] [Fintype αX] [Fintype αZ₁] [Fintype αZ₂] [Fintype αR] (i : Fin 5) :
    Fintype (FlowSpace αY αX αZ₁ αZ₂ αR i) := by
  rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
  · exact inferInstanceAs (Fintype αY)
  · exact inferInstanceAs (Fintype αX)
  · exact inferInstanceAs (Fintype αZ₁)
  · exact inferInstanceAs (Fintype αZ₂)
  · exact inferInstanceAs (Fintype αR)
  · omega

/-- Finite instance on each stage of `FlowSpace`. -/
instance instFiniteFlowSpace {αY αX αZ₁ αZ₂ αR : Type u}
    [Finite αY] [Finite αX] [Finite αZ₁] [Finite αZ₂] [Finite αR] (i : Fin 5) :
    Finite (FlowSpace αY αX αZ₁ αZ₂ αR i) := by
  rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
  · exact inferInstanceAs (Finite αY)
  · exact inferInstanceAs (Finite αX)
  · exact inferInstanceAs (Finite αZ₁)
  · exact inferInstanceAs (Finite αZ₂)
  · exact inferInstanceAs (Finite αR)
  · omega

/-- Measurable-space instance on each stage of `FlowSpace`. -/
instance instMeasurableSpaceFlowSpace {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] [MeasurableSpace αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSpace αR] (i : Fin 5) :
    MeasurableSpace (FlowSpace αY αX αZ₁ αZ₂ αR i) := by
  rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
  · exact inferInstanceAs (MeasurableSpace αY)
  · exact inferInstanceAs (MeasurableSpace αX)
  · exact inferInstanceAs (MeasurableSpace αZ₁)
  · exact inferInstanceAs (MeasurableSpace αZ₂)
  · exact inferInstanceAs (MeasurableSpace αR)
  · omega

/-- Measurable-singleton instance on each stage of `FlowSpace`. -/
instance instMeasurableSingletonClassFlowSpace {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSingletonClass αY]
    [MeasurableSpace αX] [MeasurableSingletonClass αX]
    [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
    [MeasurableSpace αR] [MeasurableSingletonClass αR] (i : Fin 5) :
    MeasurableSingletonClass (FlowSpace αY αX αZ₁ αZ₂ αR i) := by
  rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
  · exact inferInstanceAs (MeasurableSingletonClass αY)
  · exact inferInstanceAs (MeasurableSingletonClass αX)
  · exact inferInstanceAs (MeasurableSingletonClass αZ₁)
  · exact inferInstanceAs (MeasurableSingletonClass αZ₂)
  · exact inferInstanceAs (MeasurableSingletonClass αR)
  · omega

/-- Five-stage contrastive random-variable chain `(Y, X, Z₁, Z₂, R)` indexed by `Fin 5`
(`camera_ready.tex:138`, Figure 1). -/
@[expose] def flowChain {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    ∀ i : Fin 5, Ω → FlowSpace αY αX αZ₁ αZ₂ αR i
  | ⟨0, _⟩ => Y
  | ⟨1, _⟩ => X
  | ⟨2, _⟩ => Z₁
  | ⟨3, _⟩ => Z₂
  | ⟨_ + 4, _⟩ => R

lemma flowChain_def {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R = fun i ↦ match i with
      | ⟨0, _⟩ => Y
      | ⟨1, _⟩ => X
      | ⟨2, _⟩ => Z₁
      | ⟨3, _⟩ => Z₂
      | ⟨_ + 4, _⟩ => R := rfl

@[simp] lemma flowChain_zero {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R 0 = Y := rfl

@[simp] lemma flowChain_one {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R 1 = X := rfl

@[simp] lemma flowChain_two {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R 2 = Z₁ := rfl

@[simp] lemma flowChain_three {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R 3 = Z₂ := rfl

@[simp] lemma flowChain_four {Ω : Type v} {αY αX αZ₁ αZ₂ αR : Type u}
    (Y : Ω → αY) (X : Ω → αX) (Z₁ : Ω → αZ₁) (Z₂ : Ω → αZ₂) (R : Ω → αR) :
    flowChain Y X Z₁ Z₂ R 4 = R := rfl

/-- Stagewise measurability of `flowChain Y X Z₁ Z₂ R`. -/
lemma measurable_flowChain {Ω : Type v} [MeasurableSpace Ω] {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] [MeasurableSpace αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSpace αR]
    {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R) :
    ∀ i : Fin 5, Measurable (flowChain Y X Z₁ Z₂ R i)
  | ⟨0, _⟩ => hY
  | ⟨1, _⟩ => hX
  | ⟨2, _⟩ => hZ₁
  | ⟨3, _⟩ => hZ₂
  | ⟨4, _⟩ => hR
  | ⟨_ + 5, hi⟩ => absurd hi (by omega)

end FlowCarriers

/-! ### 2. Subchain extraction from `Y → X → Z₁ → Z₂ → R` -/

section Subchains

private lemma blockSigma_singleton_eq {Ω : Type v} {n : ℕ} {α : Fin n → Type u}
    [∀ i, MeasurableSpace (α i)] (W : ∀ i : Fin n, Ω → α i) (i : Fin n) :
    blockSigma W ({i} : Set (Fin n)) = MeasurableSpace.comap (W i) inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr ?_)
    (measurable_blockSigma_of_mem (Set.mem_singleton i)).comap_le
  rintro j rfl
  exact comap_measurable (W j)

/-- A three-stage chain `triFlowChain U₁ U₂ U₃` is a discrete Markov chain under finite measure `P`
if and only if `σ(U₃)` and `σ(U₁)` are conditionally independent given `σ(U₂)`. -/
theorem isDiscreteMarkovChain_triFlowChain_iff {Ω : Type v} [MeasurableSpace Ω]
    {α₁ α₂ α₃ : Type u} [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    {U₁ : Ω → α₁} {U₂ : Ω → α₂} {U₃ : Ω → α₃} {P : Measure Ω} [IsFiniteMeasure P]
    (h₁ : Measurable U₁) :
    IsDiscreteMarkovChain (triFlowChain U₁ U₂ U₃) P ↔
      SubsigmaCondIndep (MeasurableSpace.comap U₂ inferInstance)
        (MeasurableSpace.comap U₃ inferInstance)
        (MeasurableSpace.comap U₁ inferInstance) P := by
  have h0set : ((Finset.univ.filter fun j : Fin 3 ↦ j.val < 0 : Finset (Fin 3)) : Set (Fin 3)) =
      ∅ := by
    ext j; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_empty_iff_false, iff_false]; omega
  have h1set : ((Finset.univ.filter fun j : Fin 3 ↦ j.val < 1 : Finset (Fin 3)) : Set (Fin 3)) =
      {(0 : Fin 3)} := by
    ext j; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff, Fin.ext_iff]; omega
  rw [isDiscreteMarkovChain_iff]
  refine ⟨fun h ↦ ?_, fun hCI k hk ↦ ?_⟩
  · have h1 := h 1 (by omega)
    change blockCondIndep (triFlowChain U₁ U₂ U₃) P {(2 : Fin 3)}
      ((Finset.univ.filter fun j : Fin 3 ↦ j.val < 1 : Finset (Fin 3)) : Set (Fin 3))
      {(1 : Fin 3)} at h1
    rw [blockCondIndep_iff, h1set,
      blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (1 : Fin 3),
      blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (2 : Fin 3),
      blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (0 : Fin 3)] at h1
    exact h1
  · rcases k with _ | _ | k
    · change blockCondIndep (triFlowChain U₁ U₂ U₃) P {(1 : Fin 3)}
        ((Finset.univ.filter fun j : Fin 3 ↦ j.val < 0 : Finset (Fin 3)) : Set (Fin 3))
        {(0 : Fin 3)}
      rw [blockCondIndep_iff, h0set, blockSigma_empty,
        blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (0 : Fin 3)]
      exact subsigmaCondIndep_bot_right _ _ h₁.comap_le
    · change blockCondIndep (triFlowChain U₁ U₂ U₃) P {(2 : Fin 3)}
        ((Finset.univ.filter fun j : Fin 3 ↦ j.val < 1 : Finset (Fin 3)) : Set (Fin 3))
        {(1 : Fin 3)}
      rw [blockCondIndep_iff, h1set,
        blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (1 : Fin 3),
        blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (2 : Fin 3),
        blockSigma_singleton_eq (triFlowChain U₁ U₂ U₃) (0 : Fin 3)]
      exact hCI
    · omega

/-- The five-stage contrastive chain `Y → X → Z₁ → Z₂ → R` induces the simplified three-stage
Markov subchain `Y → Z₁ → R` (`camera_ready.tex:509`). -/
theorem isDiscreteMarkovChain_Y_Z1_R {Ω : Type v} [MeasurableSpace Ω]
    {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] [MeasurableSpace αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSpace αR]
    {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    IsDiscreteMarkovChain (triFlowChain Y Z₁ R) P :=
  (isDiscreteMarkovChain_triFlowChain_iff hY).mpr
    (hMC.subsigmaCondIndep_of_ge (measurable_flowChain hY hX hZ₁ hZ₂ hR)
      (show (0 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 4 by decide))

/-- The five-stage contrastive chain `Y → X → Z₁ → Z₂ → R` induces the three-stage projector
Markov subchain `Z₁ → Z₂ → R` (`camera_ready.tex:528`). -/
theorem isDiscreteMarkovChain_Z1_Z2_R {Ω : Type v} [MeasurableSpace Ω]
    {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] [MeasurableSpace αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSpace αR]
    {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P :=
  (isDiscreteMarkovChain_triFlowChain_iff hZ₁).mpr
    (hMC.subsigmaCondIndep_of_ge (measurable_flowChain hY hX hZ₁ hZ₂ hR)
      (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide))

/-- The five-stage contrastive chain `Y → X → Z₁ → Z₂ → R` induces the three-stage downstream
Markov subchain `Y → Z₁ → Z₂`. -/
theorem isDiscreteMarkovChain_Y_Z1_Z2 {Ω : Type v} [MeasurableSpace Ω]
    {αY αX αZ₁ αZ₂ αR : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] [MeasurableSpace αZ₁]
    [MeasurableSpace αZ₂] [MeasurableSpace αR]
    {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    IsDiscreteMarkovChain (triFlowChain Y Z₁ Z₂) P :=
  (isDiscreteMarkovChain_triFlowChain_iff hY).mpr
    (hMC.subsigmaCondIndep_of_ge (measurable_flowChain hY hX hZ₁ hZ₂ hR)
      (show (0 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide))

end Subchains

/-! ### 3. Auxiliary Lemma A.1: Information cutoff -/

section InformationCutoff

variable {Ω : Type v} [MeasurableSpace Ω] {αY αX αZ₁ αZ₂ αR : Type u}
  [MeasurableSpace αY] [MeasurableSingletonClass αY]
  [MeasurableSpace αX] [MeasurableSingletonClass αX]
  [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
  [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
  [MeasurableSpace αR] [MeasurableSingletonClass αR]
  {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional mutual information `I(Y; R ∣ Z₁)` vanishes along the contrastive information flow
`Y → X → Z₁ → Z₂ → R` (`camera_ready.tex:504`). -/
theorem condMutualInfo_Y_R_given_Z1_eq_zero
    [Fintype αY] [Finite αX] [Fintype αZ₁] [Finite αZ₂] [Fintype αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    condMutualInfoRVReal Y R Z₁ P = 0 := by
  let _ := Fintype.ofFinite αX
  let _ := Fintype.ofFinite αZ₂
  exact hMC.condMutualInfoRVReal_eq_zero_of_le (measurable_flowChain hY hX hZ₁ hZ₂ hR)
    (i := 0) (j := 2) (k := 4) (by decide) (by decide)

/-- Conditional mutual information `I(Y; Z₂ ∣ Z₁)` vanishes along the contrastive information flow
`Y → X → Z₁ → Z₂ → R` (`camera_ready.tex:504`). -/
theorem condMutualInfo_Y_Z2_given_Z1_eq_zero
    [Fintype αY] [Finite αX] [Fintype αZ₁] [Fintype αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    condMutualInfoRVReal Y Z₂ Z₁ P = 0 := by
  let _ := Fintype.ofFinite αX
  let _ := Fintype.ofFinite αR
  exact hMC.condMutualInfoRVReal_eq_zero_of_le (measurable_flowChain hY hX hZ₁ hZ₂ hR)
    (i := 0) (j := 2) (k := 3) (by decide) (by decide)

/-- **Information Cutoff Lemma**: under the five-stage discrete Markov information flow
`Y → X → Z₁ → Z₂ → R`, conditioning on the encoder feature `Z₁` blocks information transmission
from `Y` to both `R` and `Z₂`, yielding `I(Y; R ∣ Z₁) = 0` and `I(Y; Z₂ ∣ Z₁) = 0`. -/
theorem information_cutoff
    [Fintype αY] [Finite αX] [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    condMutualInfoRVReal Y R Z₁ P = 0 ∧ condMutualInfoRVReal Y Z₂ Z₁ P = 0 :=
  ⟨condMutualInfo_Y_R_given_Z1_eq_zero hY hX hZ₁ hZ₂ hR hMC,
    condMutualInfo_Y_Z2_given_Z1_eq_zero hY hX hZ₁ hZ₂ hR hMC⟩

end InformationCutoff

/-! ### 4. Auxiliary Lemma A.2: Information processing -/

section InformationProcessing

variable {Ω : Type v} [MeasurableSpace Ω] {αZ₁ αZ₂ αR : Type u}
  [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
  [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
  [MeasurableSpace αR] [MeasurableSingletonClass αR]
  {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Along `Z₁ → Z₂ → R`, `I(Z₁; R ∣ Z₂) = 0` (`camera_ready.tex:539`). -/
theorem condMutualInfo_Z1_R_given_Z2_eq_zero
    [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    condMutualInfoRVReal Z₁ R Z₂ P = 0 :=
  hMC.condMutualInfoRVReal_eq_zero_of_le (measurable_triFlowChain hZ₁ hZ₂ hR)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide)

/-- Along `Z₁ → Z₂ → R`, `I(R; Z₁ ∣ Z₂) = 0` (`camera_ready.tex:541`). -/
theorem condMutualInfo_R_Z1_given_Z2_eq_zero
    [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    condMutualInfoRVReal R Z₁ Z₂ P = 0 :=
  hMC.condMutualInfoRVReal_eq_zero_of_ge (measurable_triFlowChain hZ₁ hZ₂ hR)
    (i := 2) (j := 1) (k := 0) (by decide) (by decide)

/-- Joint-target mutual information identity `I(Z₁; (R, Z₂)) = I(Z₁; Z₂)` along `Z₁ → Z₂ → R`
(`camera_ready.tex:540`). -/
theorem mutualInfo_Z1_R_Z2_eq_Z1_Z2
    [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    (mutualInfoRV Z₁ (fun ω ↦ (R ω, Z₂ ω)) P).toReal = (mutualInfoRV Z₁ Z₂ P).toReal := by
  let _ := Fintype.ofFinite αZ₁
  let _ := Fintype.ofFinite αZ₂
  let _ := Fintype.ofFinite αR
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable (hR.prodMk hZ₂).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₁.aemeasurable hZ₂.aemeasurable]
  have hcond : condEntropyRVReal Z₁ (fun ω ↦ (R ω, Z₂ ω)) P = condEntropyRVReal Z₁ Z₂ P :=
    hMC.condEntropyRVReal_left_eq_of_le (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  rw [hcond]

/-- Joint-feature mutual information identity `I(R; (Z₁, Z₂)) = I(R; Z₂)` along `Z₁ → Z₂ → R`
(`camera_ready.tex:541`). -/
theorem mutualInfo_R_Z1_Z2_eq_R_Z2
    [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    (mutualInfoRV R (fun ω ↦ (Z₁ ω, Z₂ ω)) P).toReal = (mutualInfoRV R Z₂ P).toReal := by
  let _ := Fintype.ofFinite αZ₁
  let _ := Fintype.ofFinite αZ₂
  let _ := Fintype.ofFinite αR
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hR.aemeasurable (hZ₁.prodMk hZ₂).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hR.aemeasurable hZ₂.aemeasurable]
  have hcond : condEntropyRVReal R (fun ω ↦ (Z₁ ω, Z₂ ω)) P = condEntropyRVReal R Z₂ P :=
    hMC.condEntropyRVReal_eq_of_le (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  rw [hcond]

/-- **Information Processing Lemma**: along a three-stage discrete Markov chain `Z₁ → Z₂ → R`,
both `I(Z₁; R) ≤ I(Z₁; Z₂)` and `I(Z₁; R) ≤ I(Z₂; R)` hold (`camera_ready.tex:527-543`). -/
theorem information_processing
    [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₁ Z₂ P).toReal ∧
      (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₂ R P).toReal :=
  ⟨hMC.toReal_mutualInfoRV_le_left (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    hMC.toReal_mutualInfoRV_le_right (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide)⟩

/-- `ℝ≥0∞`-valued counterpart of `information_processing` along `Z₁ → Z₂ → R`. -/
theorem mutualInfoRV_information_processing
    [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    mutualInfoRV Z₁ R P ≤ mutualInfoRV Z₁ Z₂ P ∧
      mutualInfoRV Z₁ R P ≤ mutualInfoRV Z₂ R P :=
  ⟨hMC.mutualInfoRV_le_left (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    hMC.mutualInfoRV_le_right (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide)⟩

/-- Specialization of `information_processing` to the full five-stage contrastive chain
`Y → X → Z₁ → Z₂ → R`. -/
theorem information_processing_of_flowChain {αY αX : Type u}
    [MeasurableSpace αY] [MeasurableSpace αX] {Y : Ω → αY} {X : Ω → αX}
    [Finite αZ₁] [Finite αZ₂] [Finite αR]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₁ Z₂ P).toReal ∧
      (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₂ R P).toReal :=
  information_processing hZ₁ hZ₂ hR (isDiscreteMarkovChain_Z1_Z2_R hY hX hZ₁ hZ₂ hR hMC)

end InformationProcessing

end Papers.arxiv_2503_00507

end

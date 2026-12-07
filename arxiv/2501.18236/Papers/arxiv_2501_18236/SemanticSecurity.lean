module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Matthias Frey, Ehsan Tohidi,
   Igor Bjelaković, Sławomir Stańczak, "RIS-assisted Physical Layer Security", arXiv:2501.18236
   (v1), https://arxiv.org/abs/2501.18236. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Semantic Security and Distinguishing Security for Wiretap Channels

This module formalizes discrete-time memoryless wiretap channels, randomized wiretap codes,
message-space partitions, semantic security, average and pair decoding error probabilities,
achievable secrecy rates, total-variation distinguishing security, and the quantitative
equivalence between semantic security and distinguishing security from `arXiv:2501.18236v1`
under standard Lean axioms.

## Source correspondence

In `arXiv:2501.18236v1`:
- `sections/2-Semantic_Security.tex:5-15`, Definition 1: `WiretapChannel`,
  `WiretapChannel.bobKernel_isProbabilityMeasure`, `WiretapChannel.measurable_bobKernel_apply`,
  `WiretapChannel.measurable_bobKernel_real_apply`, `WiretapChannel.bobKernel_real_mem_Icc`,
  `WiretapChannel.eveKernel_isProbabilityMeasure`, `WiretapChannel.measurable_eveKernel_apply`,
  `WiretapChannel.measurable_eveKernel_real_apply`, `WiretapChannel.eveKernel_real_mem_Icc`.
- `sections/2-Semantic_Security.tex:18-31`, Definition 2 and Eqs. (1)–(2):
  `memorylessKernel`, `WiretapCode`, `infoRate`, `randomnessRate`, `unifFinMeasure`,
  `eveCondOutput`, `msgEveJointMeasure`.
- `sections/2-Semantic_Security.tex:37-43`, Examples 2.1–2.2:
  `firstBitPartition`, `singletonPartition`.
- `sections/2-Semantic_Security.tex:47-59`, Definition 3 (Eq. (3)): `semanticAdvantage`,
  `AchievesSemanticSecurity`.
- `sections/2-Semantic_Security.tex:65-71`, Definition 4 (Eq. (4)) and
  `sections/4-Main_Results.tex:206-215`, Eqs. (41)–(42): `avgDecodingError`, `pairDecodingError`,
  `WiretapCode.ofPairDecoder`, `avgDecodingError_le_pairDecodingError`.
- `sections/2-Semantic_Security.tex:74-81`, Definition 5:
  `IsAchievableSecrecyRate`, `isAchievableSecrecyRate_zero`.
- `sections/4-Main_Results.tex:7-41`, Definitions 6–7 (Eqs. (11)–(12)) and Theorem 4.1:
  `probTvDist_eq_iSup_measurableSet`, `distinguishingAdvantage`,
  `AchievesDistinguishingSecurity`, `semanticAdvantage_le_distinguishingAdvantage`,
  `distinguishingAdvantage_le_two_mul_semanticAdvantage`,
  `distinguishingAdvantage_le_two_mul_max_tv`, `semantic_distinguishing_equivalence`,
  `isAchievableSecrecyRate_of_distinguishing`, `exists_binary_wiretap_tight_equivalence`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2501_18236

/-! ### Memoryless product Markov kernels -/

section MemorylessKernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private noncomputable def memorylessKernelAux :
    (n : ℕ) → (κ : Kernel X Y) → [IsMarkovKernel κ] →
      {η : Kernel (Fin n → X) (Fin n → Y) // IsMarkovKernel η}
  | 0, _, _ =>
      have : ∀ i : Fin 0, IsProbabilityMeasure (i.elim0 : Measure Y) := fun i ↦ i.elim0
      ⟨Kernel.const (Fin 0 → X) (Measure.pi fun i : Fin 0 ↦ i.elim0), inferInstance⟩
  | n + 1, κ, _ =>
      let ⟨η, hη⟩ := memorylessKernelAux n κ
      have := hη
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0
      ⟨Kernel.map
        (Kernel.comap κ (fun x ↦ x 0) (measurable_pi_apply 0) ×ₖ
          Kernel.comap η (fun x (j : Fin n) ↦ x j.succ)
            (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ))
        e.symm, Kernel.IsMarkovKernel.map _ e.symm.measurable⟩

/-- The $n$-fold memoryless product kernel $K^{\otimes n}$ from `Fin n → X` to `Fin n → Y`. -/
noncomputable def memorylessKernel (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ] :
    Kernel (Fin n → X) (Fin n → Y) := (memorylessKernelAux n κ).1

/-- The $n$-fold memoryless product of a Markov kernel is again a Markov kernel. -/
instance instIsMarkovKernelMemorylessKernel (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsMarkovKernel (memorylessKernel n κ) := (memorylessKernelAux n κ).2

private lemma memorylessKernel_zero (κ : Kernel X Y) [IsMarkovKernel κ] :
    memorylessKernel 0 κ = Kernel.const (Fin 0 → X) (Measure.pi fun i : Fin 0 ↦ i.elim0) := rfl

private lemma memorylessKernel_succ (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ] :
    memorylessKernel (n + 1) κ =
      Kernel.map
        (Kernel.comap κ (fun x ↦ x 0) (measurable_pi_apply 0) ×ₖ
          Kernel.comap (memorylessKernel n κ) (fun x (j : Fin n) ↦ x j.succ)
            (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0).symm := rfl

/-- Evaluating `memorylessKernel n κ` at an input word `x` yields `∏ᵢ κ (x i)`. -/
@[simp] theorem memorylessKernel_apply (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : Fin n → X) : memorylessKernel n κ x = Measure.pi (fun i ↦ κ (x i)) := by
  induction n with
  | zero => rw [memorylessKernel_zero, Kernel.const_apply]; congr 1; ext i; exact i.elim0
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) 0
      rw [memorylessKernel_succ, Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
        Kernel.comap_apply, Kernel.comap_apply, ih]
      simpa [e] using ((measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ (x i)) 0).symm
        e).map_eq

/-- Evaluating `memorylessKernel n κ x` on `Set.univ.pi A` factors as a product over coordinates. -/
theorem memorylessKernel_apply_pi (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : Fin n → X) (A : Fin n → Set Y) :
    memorylessKernel n κ x (Set.univ.pi A) = ∏ i, κ (x i) (A i) := by
  rw [memorylessKernel_apply, Measure.pi_pi]

private lemma lintegral_pi_const_prod (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin n → X, (∏ i, f i (x i)) ∂Measure.pi (fun _ : Fin n ↦ μ) =
        ∏ i, ∫⁻ t, f i t ∂μ
  | 0, _, _ => by simp
  | n + 1, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
      have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm e
      have hmeas : Measurable (fun x : Fin (n + 1) → X ↦ ∏ i, f i (x i)) :=
        Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← mp.map_eq, lintegral_map hmeas e.symm.measurable]
      have heval : ∀ p : X × (Fin n → X),
          (∏ i : Fin (n + 1), f i (e.symm p i)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        intro p; rw [Fin.prod_univ_succ]; simp [e]
      simp_rw [heval]
      have htail : Measurable (fun y : Fin n → X ↦ ∏ j : Fin n, f j.succ (y j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
        lintegral_pi_const_prod μ (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
      exact (Fin.prod_univ_succ fun k ↦ ∫⁻ t, f k t ∂μ).symm

/-- Composing `memorylessKernel n κ` with an i.i.d. product measure `μ^⊗n` yields `(κ ∘ₘ μ)^⊗n`. -/
theorem memorylessKernel_comp_pi (n : ℕ) (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    memorylessKernel n κ ∘ₘ Measure.pi (fun _ : Fin n ↦ μ) =
      Measure.pi (fun _ : Fin n ↦ κ ∘ₘ μ) := by
  symm; refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (Kernel.aemeasurable _)]
  simp_rw [memorylessKernel_apply_pi]
  rw [lintegral_pi_const_prod μ (fun i t ↦ κ t (A i)) (fun i ↦ κ.measurable_coe (hA i))]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.bind_apply (hA i) (Kernel.aemeasurable _)).symm

end MemorylessKernel

/-! ### Wiretap channels -/

/-- A discrete-time memoryless wiretap channel consisting of measurable alphabets `X`, `Y`, `Z`
and Markov transition kernels `bobKernel : Kernel X Y` and `eveKernel : Kernel X Z`. -/
structure WiretapChannel (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] where
  /-- Channel transition kernel from the legitimate transmitter (Alice) to Bob. -/
  bobKernel : Kernel X Y
  /-- Channel transition kernel from the legitimate transmitter (Alice) to Eve. -/
  eveKernel : Kernel X Z
  /-- Markov property of Alice-to-Bob transition kernel. -/
  isMarkov_bob : IsMarkovKernel bobKernel := by infer_instance
  /-- Markov property of Alice-to-Eve transition kernel. -/
  isMarkov_eve : IsMarkovKernel eveKernel := by infer_instance

attribute [instance] WiretapChannel.isMarkov_bob WiretapChannel.isMarkov_eve

section ChannelProps
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- For every input `x : X`, Bob's channel output `T.bobKernel x` is a probability measure. -/
theorem WiretapChannel.bobKernel_isProbabilityMeasure (T : WiretapChannel X Y Z) (x : X) :
    IsProbabilityMeasure (T.bobKernel x) := by
  have hM := T.isMarkov_bob
  exact @IsMarkovKernel.isProbabilityMeasure _ _ _ _ T.bobKernel hM x

/-- For every measurable event `F : Set Y`, `x ↦ T.bobKernel x F` is measurable on `X`. -/
theorem WiretapChannel.measurable_bobKernel_apply (T : WiretapChannel X Y Z) {F : Set Y}
    (hF : MeasurableSet F) : Measurable (fun x ↦ T.bobKernel x F) := T.bobKernel.measurable_coe hF

/-- For every measurable event `F : Set Y`, `x ↦ (T.bobKernel x).real F` is measurable on `X`. -/
theorem WiretapChannel.measurable_bobKernel_real_apply (T : WiretapChannel X Y Z) {F : Set Y}
    (hF : MeasurableSet F) : Measurable (fun x ↦ (T.bobKernel x).real F) :=
  ENNReal.measurable_toReal.comp (T.bobKernel.measurable_coe hF)

/-- Real transition probabilities of Bob's channel lie in `[0, 1]`. -/
theorem WiretapChannel.bobKernel_real_mem_Icc (T : WiretapChannel X Y Z) (x : X) (F : Set Y) :
    (T.bobKernel x).real F ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For every input `x : X`, Eve's channel output `T.eveKernel x` is a probability measure. -/
theorem WiretapChannel.eveKernel_isProbabilityMeasure (T : WiretapChannel X Y Z) (x : X) :
    IsProbabilityMeasure (T.eveKernel x) := by
  have hM := T.isMarkov_eve
  exact @IsMarkovKernel.isProbabilityMeasure _ _ _ _ T.eveKernel hM x

/-- For every measurable event `H : Set Z`, `x ↦ T.eveKernel x H` is measurable on `X`. -/
theorem WiretapChannel.measurable_eveKernel_apply (T : WiretapChannel X Y Z) {H : Set Z}
    (hH : MeasurableSet H) : Measurable (fun x ↦ T.eveKernel x H) := T.eveKernel.measurable_coe hH

/-- For every measurable event `H : Set Z`, `x ↦ (T.eveKernel x).real H` is measurable on `X`. -/
theorem WiretapChannel.measurable_eveKernel_real_apply (T : WiretapChannel X Y Z) {H : Set Z}
    (hH : MeasurableSet H) : Measurable (fun x ↦ (T.eveKernel x).real H) :=
  ENNReal.measurable_toReal.comp (T.eveKernel.measurable_coe hH)

/-- Real transition probabilities of Eve's channel lie in `[0, 1]`. -/
theorem WiretapChannel.eveKernel_real_mem_Icc (T : WiretapChannel X Y Z) (x : X) (H : Set Z) :
    (T.eveKernel x).real H ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

end ChannelProps

/-! ### Wiretap codes, rates, and induced eavesdropper distributions -/

/-- A blocklength-`n` wiretap code with `L` messages and `L₁` local randomness outcomes. -/
structure WiretapCode (X Y : Type*) [MeasurableSpace Y] (n L L₁ : ℕ) where
  /-- Randomized encoder mapping message `m` and local randomness `w` to a codeword in `X^n`. -/
  encode : Fin L → Fin L₁ → (Fin n → X)
  /-- Deterministic decoder mapping Bob's channel output word in `Y^n` to a message in `Fin L`. -/
  decode : (Fin n → Y) → Fin L
  /-- Measurability of the deterministic decoder. -/
  measurable_decode : Measurable decode

/-- Information rate `(log L) / n` of a blocklength-`n` code with `L` messages. -/
noncomputable def infoRate (n L : ℕ) : ℝ := Real.log (L : ℝ) / (n : ℝ)

/-- Definitional unfolding of `infoRate`. -/
theorem infoRate_def (n L : ℕ) : infoRate n L = Real.log (L : ℝ) / (n : ℝ) := by rfl

/-- At a single message `L = 1`, the information rate vanishes. -/
@[simp] theorem infoRate_one_right (n : ℕ) : infoRate n 1 = 0 := by simp [infoRate_def]

/-- For `1 ≤ L`, the information rate `infoRate n L` is nonnegative. -/
theorem infoRate_nonneg {n L : ℕ} (hL : 1 ≤ L) : 0 ≤ infoRate n L :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hL)) (Nat.cast_nonneg n)

/-- Exponentiating `n * infoRate n L` recovers `L` when `0 < n` and `0 < L`. -/
theorem exp_mul_infoRate {n L : ℕ} (hn : 0 < n) (hL : 0 < L) :
    Real.exp ((n : ℝ) * infoRate n L) = (L : ℝ) := by
  rw [infoRate_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.exp_log (Nat.cast_pos.mpr hL)]

/-- Local randomness rate `(log L₁) / n` of a wiretap code with `L₁` randomness outcomes. -/
noncomputable def randomnessRate (n L₁ : ℕ) : ℝ := Real.log (L₁ : ℝ) / (n : ℝ)

/-- Definitional unfolding of `randomnessRate`. -/
theorem randomnessRate_def (n L₁ : ℕ) : randomnessRate n L₁ = Real.log (L₁ : ℝ) / (n : ℝ) := by
  rfl

/-- At `L₁ = 1`, the randomness rate vanishes. -/
@[simp] theorem randomnessRate_one_right (n : ℕ) : randomnessRate n 1 = 0 := by
  simp [randomnessRate_def]

/-- For `1 ≤ L₁`, the randomness rate `randomnessRate n L₁` is nonnegative. -/
theorem randomnessRate_nonneg {n L₁ : ℕ} (hL₁ : 1 ≤ L₁) : 0 ≤ randomnessRate n L₁ :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hL₁)) (Nat.cast_nonneg n)

/-- Exponentiating `n * randomnessRate n L₁` recovers `L₁` when `0 < n` and `0 < L₁`. -/
theorem exp_mul_randomnessRate {n L₁ : ℕ} (hn : 0 < n) (hL₁ : 0 < L₁) :
    Real.exp ((n : ℝ) * randomnessRate n L₁) = (L₁ : ℝ) := by
  rw [randomnessRate_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.exp_log (Nat.cast_pos.mpr hL₁)]

/-- The uniform measure `(k : ℝ≥0∞)⁻¹ • Measure.count` on `Fin k`. -/
noncomputable def unifFinMeasure (k : ℕ) : Measure (Fin k) := (k : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `unifFinMeasure`. -/
theorem unifFinMeasure_def (k : ℕ) : unifFinMeasure k = (k : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- Evaluating `unifFinMeasure k` on any subset `s ⊆ Fin k`. -/
@[simp] theorem unifFinMeasure_apply (k : ℕ) (s : Set (Fin k)) :
    unifFinMeasure k s = (k : ℝ≥0∞)⁻¹ * Measure.count s := by simp [unifFinMeasure_def]

/-- Evaluating `unifFinMeasure k` on a singleton `{i}` gives `k⁻¹`. -/
theorem unifFinMeasure_singleton (k : ℕ) (i : Fin k) :
    unifFinMeasure k {i} = (k : ℝ≥0∞)⁻¹ := by simp

/-- Evaluating `(unifFinMeasure k).real` on a singleton `{i}` gives `(k : ℝ)⁻¹`. -/
@[simp] theorem unifFinMeasure_real_singleton (k : ℕ) (i : Fin k) :
    (unifFinMeasure k).real {i} = (k : ℝ)⁻¹ := by simp [measureReal_def]

/-- For nonzero `k`, `unifFinMeasure k` is a probability measure on `Fin k`. -/
instance instIsProbabilityMeasureUnifFinMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (unifFinMeasure k) where
  measure_univ := by
    rw [unifFinMeasure_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k)) (ENNReal.natCast_ne_top k)

private lemma sum_measure_singleton_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    (∑ a ∈ s, μ {a}) = μ (s : Set α) := by
  have hs : (s : Set α) = ⋃ a ∈ s, ({a} : Set α) := by ext a; simp
  rw [hs, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a)]

private lemma sum_measureReal_singleton_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    (∑ a ∈ s, μ.real {a}) = μ.real (s : Set α) := by
  simp only [measureReal_def, ← sum_measure_singleton_finset]
  exact (ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ {a}).symm

private lemma sum_measure_singleton_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) : (∑ a : α, μ {a}) = μ Set.univ := by
  rw [sum_measure_singleton_finset, Finset.coe_univ]

private lemma sum_measureReal_singleton_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    (∑ a : α, μ.real {a}) = μ.real Set.univ := by
  rw [sum_measureReal_singleton_finset, Finset.coe_univ]

section EveDistributions
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Conditional output distribution $P_{Z^n \mid m}$ at Eve given message `m`, marginalized over
local randomness `w ~ P_W`. -/
noncomputable def eveCondOutput (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (m : Fin L) :
    Measure (Fin n → Z) :=
  ∑ w : Fin L₁, P_W {w} • memorylessKernel n κ_AE (enc m w)

/-- Definitional unfolding of `eveCondOutput`. -/
theorem eveCondOutput_def (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (m : Fin L) :
    eveCondOutput κ_AE enc P_W m =
      ∑ w : Fin L₁, P_W {w} • memorylessKernel n κ_AE (enc m w) := by rfl

/-- Evaluating `eveCondOutput` on an event `A ⊆ (Fin n → Z)`. -/
@[simp] theorem eveCondOutput_apply (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (m : Fin L)
    (A : Set (Fin n → Z)) :
    eveCondOutput κ_AE enc P_W m A =
      ∑ w : Fin L₁, P_W {w} * memorylessKernel n κ_AE (enc m w) A := by
  simp [eveCondOutput_def]

/-- When `P_W` is finite, `(eveCondOutput ...).real A` expands as a finite weighted sum. -/
theorem eveCondOutput_real_apply (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) [IsFiniteMeasure P_W]
    (m : Fin L) (A : Set (Fin n → Z)) :
    (eveCondOutput κ_AE enc P_W m).real A =
      ∑ w : Fin L₁, P_W.real {w} * (memorylessKernel n κ_AE (enc m w)).real A := by
  rw [measureReal_def, eveCondOutput_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  · exact fun w _ ↦ ENNReal.mul_ne_top (measure_ne_top P_W {w}) (measure_ne_top _ A)

/-- Under uniform local randomness `unifFinMeasure L₁`, Eve's conditional output probability is
the uniform average over `w : Fin L₁`. -/
theorem eveCondOutput_unif (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L₁]
    (enc : Fin L → Fin L₁ → (Fin n → X)) (m : Fin L) (A : Set (Fin n → Z)) :
    (eveCondOutput κ_AE enc (unifFinMeasure L₁) m).real A =
      (L₁ : ℝ)⁻¹ * ∑ w : Fin L₁, (memorylessKernel n κ_AE (enc m w)).real A := by
  rw [eveCondOutput_real_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [unifFinMeasure_real_singleton]

/-- When `P_W` is a probability measure, `eveCondOutput` is a probability measure for every `m`. -/
instance instIsProbabilityMeasureEveCondOutput (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] (m : Fin L) :
    IsProbabilityMeasure (eveCondOutput κ_AE enc P_W m) where
  measure_univ := by
    rw [eveCondOutput_apply]; simp only [measure_univ, mul_one]
    rw [sum_measure_singleton_univ, measure_univ]

/-- Joint distribution $P_{M, Z^n}$ of the message `M ~ P_M` and Eve's channel output `Z^n`. -/
noncomputable def msgEveJointMeasure (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (P_M : Measure (Fin L)) :
    Measure (Fin L × (Fin n → Z)) :=
  ∑ m : Fin L, P_M {m} • (eveCondOutput κ_AE enc P_W m).map (Prod.mk m)

/-- Definitional unfolding of `msgEveJointMeasure`. -/
theorem msgEveJointMeasure_def (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (P_M : Measure (Fin L)) :
    msgEveJointMeasure κ_AE enc P_W P_M =
      ∑ m : Fin L, P_M {m} • (eveCondOutput κ_AE enc P_W m).map (Prod.mk m) := by rfl

/-- Evaluating `msgEveJointMeasure` on a measurable joint event `E ⊆ Fin L × (Fin n → Z)`. -/
theorem msgEveJointMeasure_apply (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (P_M : Measure (Fin L))
    {E : Set (Fin L × (Fin n → Z))} (hE : MeasurableSet E) :
    msgEveJointMeasure κ_AE enc P_W P_M E =
      ∑ m : Fin L, P_M {m} * eveCondOutput κ_AE enc P_W m {z | (m, z) ∈ E} := by
  have hsum : (∑ m : Fin L, P_M {m} • (eveCondOutput κ_AE enc P_W m).map (Prod.mk m)) E =
      ∑ m : Fin L, P_M {m} * ((eveCondOutput κ_AE enc P_W m).map (Prod.mk m)) E := by simp
  rw [msgEveJointMeasure_def, hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmk : Measurable (Prod.mk m : (Fin n → Z) → Fin L × (Fin n → Z)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hmk hE]; rfl

/-- Evaluating `(msgEveJointMeasure ...).real` on a measurable joint event `E`. -/
theorem msgEveJointMeasure_real_apply (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) [IsFiniteMeasure P_W]
    (P_M : Measure (Fin L)) [IsFiniteMeasure P_M]
    {E : Set (Fin L × (Fin n → Z))} (hE : MeasurableSet E) :
    (msgEveJointMeasure κ_AE enc P_W P_M).real E =
      ∑ m : Fin L, P_M.real {m} * (eveCondOutput κ_AE enc P_W m).real {z | (m, z) ∈ E} := by
  have hfin : ∀ m : Fin L, eveCondOutput κ_AE enc P_W m {z | (m, z) ∈ E} ≠ ⊤ := fun m ↦ by
    rw [eveCondOutput_apply]
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun w _ ↦
      ENNReal.mul_lt_top (measure_lt_top P_W {w}) (measure_lt_top _ _))
  rw [measureReal_def, msgEveJointMeasure_apply κ_AE enc P_W P_M hE, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  · exact fun m _ ↦ ENNReal.mul_ne_top (measure_ne_top P_M {m}) (hfin m)

/-- When `P_W` and `P_M` are probability measures, `msgEveJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMsgEveJointMeasure (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] (P_M : Measure (Fin L)) [IsProbabilityMeasure P_M] :
    IsProbabilityMeasure (msgEveJointMeasure κ_AE enc P_W P_M) where
  measure_univ := by
    rw [msgEveJointMeasure_apply κ_AE enc P_W P_M MeasurableSet.univ]
    have huniv : ∀ m : Fin L, ({z : Fin n → Z | (m, z) ∈ (Set.univ : Set _)} : Set _) =
        Set.univ := fun _ ↦ rfl
    simp_rw [huniv, measure_univ, mul_one]
    rw [sum_measure_singleton_univ, measure_univ]

end EveDistributions

/-! ### Message-space partitions for eavesdropper goals -/

private def twoPartFinpartition {α : Type*} [DecidableEq α] {u A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = u) :
    Finpartition u where
  parts := {A, B}
  supIndep := fun s hs c hc hsc ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · have hs' : s ⊆ {B} := fun t ht ↦ by
        rcases Finset.mem_insert.mp (hs ht) with rfl | hB'
        · exact (hsc ht).elim
        · exact hB'
      exact hd.mono_right ((Finset.sup_mono hs').trans_eq Finset.sup_singleton)
    · have hs' : s ⊆ {A} := fun t ht ↦ by
        rcases Finset.mem_insert.mp (hs ht) with rfl | hB'
        · exact Finset.mem_singleton_self _
        · exact (hsc (Finset.mem_singleton.mp hB' ▸ ht)).elim
      exact hd.symm.mono_right ((Finset.sup_mono hs').trans_eq Finset.sup_singleton)
  sup_parts := by simpa using hu
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hA.ne_empty.symm, hB.ne_empty.symm⟩

private def firstBitPart (k : ℕ) (b : Bool) : Finset (Fin (k + 1) → Bool) :=
  Finset.univ.filter fun x ↦ x 0 = b

private lemma firstBitPart_nonempty (k : ℕ) (b : Bool) : (firstBitPart k b).Nonempty :=
  ⟨fun _ ↦ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma firstBitPart_disjoint (k : ℕ) :
    Disjoint (firstBitPart k false) (firstBitPart k true) :=
  Finset.disjoint_left.mpr fun _ hf ht ↦ by
    have h1 := (Finset.mem_filter.mp hf).2
    have h2 := (Finset.mem_filter.mp ht).2
    rw [h1] at h2; cases h2

/-- Partition of `(k + 1)`-bit binary messages `Fin (k + 1) → Bool` into the two nonempty classes
of messages starting with `false` and messages starting with `true`. -/
def firstBitPartition (k : ℕ) : Finpartition (Finset.univ : Finset (Fin (k + 1) → Bool)) :=
  twoPartFinpartition (firstBitPart_nonempty k false) (firstBitPart_nonempty k true)
    (firstBitPart_disjoint k) (by ext x; simp [firstBitPart])

/-- The first-bit partition of `Fin (k + 1) → Bool` has exactly `2` parts. -/
@[simp] theorem card_firstBitPartition_parts (k : ℕ) :
    (firstBitPartition k).parts.card = 2 := by
  refine Finset.card_pair fun heq ↦ ?_
  obtain ⟨x, hx⟩ := firstBitPart_nonempty k false
  exact Finset.disjoint_left.mp (firstBitPart_disjoint k) hx (heq ▸ hx)

/-- Full-message reconstruction partition of a finite message space `M` into singletons `{m}`. -/
def singletonPartition (M : Type*) [Fintype M] [DecidableEq M] :
    Finpartition (Finset.univ : Finset M) := ⊥

/-- Definitional unfolding of `singletonPartition`. -/
theorem singletonPartition_def (M : Type*) [Fintype M] [DecidableEq M] :
    singletonPartition M = (⊥ : Finpartition (Finset.univ : Finset M)) := by rfl

/-- The parts of `singletonPartition M` are the singleton subsets `{m}` for `m : M`. -/
theorem singletonPartition_parts (M : Type*) [Fintype M] [DecidableEq M] :
    (singletonPartition M).parts =
      (Finset.univ : Finset M).map ⟨singleton, Finset.singleton_injective⟩ :=
  Finpartition.parts_bot _

/-- The number of parts in `singletonPartition M` equals `Fintype.card M`. -/
@[simp] theorem card_singletonPartition_parts (M : Type*) [Fintype M] [DecidableEq M] :
    (singletonPartition M).parts.card = Fintype.card M := by
  rw [singletonPartition_parts, Finset.card_map, Finset.card_univ]

/-! ### Semantic security advantage -/

section SemanticAdvantage
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

private lemma measurableSet_mem_part {n L : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin L))} {g : (Fin n → Z) → ↥P.parts}
    (hg : Measurable g) : MeasurableSet {p : Fin L × (Fin n → Z) | p.1 ∈ (g p.2).1} :=
  (measurable_fst.prodMk (hg.comp measurable_snd))
    (Set.Finite.measurableSet (Set.toFinite {q : Fin L × ↥P.parts | q.1 ∈ q.2.1}))

/-- For nonempty message spaces (`NeZero L`), the type of measurable partition-element guessing
functions `(Fin n → Z) → ↥P.parts` is nonempty. -/
instance instNonemptyMeasurablePartGuess {n L : ℕ} [NeZero L]
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    Nonempty {f : (Fin n → Z) → ↥P.parts // Measurable f} :=
  let ⟨π₀, hπ₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  ⟨⟨fun _ ↦ ⟨π₀, hπ₀⟩, measurable_const⟩⟩

/-- Eve's success probabilities across all measurable guessing strategies are bounded above by `1`
whenever `P_W` and `P_M` are probability measures. -/
theorem bddAbove_eveGuessingRange (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W]
    (P_M : Measure (Fin L)) [IsProbabilityMeasure P_M]
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    BddAbove (Set.range fun g : {f : (Fin n → Z) → ↥P.parts // Measurable f} ↦
      (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g.1 p.2).1}) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact measureReal_le_one⟩

/-- Semantic security advantage $Adv_{ss}(\mathcal{C}_n, Z^n)$, defined as the supremum over
message priors `P_M` and message-space partitions `P` of Eve's maximum guessing probability
minus the optimal prior-only guessing probability. -/
noncomputable def semanticAdvantage (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) : ℝ :=
  ⨆ (q : {μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
      Finpartition (Finset.univ : Finset (Fin L))),
    (⨆ g : {f : (Fin n → Z) → ↥q.2.parts // Measurable f},
      (msgEveJointMeasure κ_AE enc P_W q.1.1).real {p | p.1 ∈ (g.1 p.2).1}) -
      q.2.parts.sup' (q.2.parts_nonempty Finset.univ_nonempty.ne_empty)
        (fun π ↦ q.1.1.real (π : Set (Fin L)))

/-- Definitional unfolding of `semanticAdvantage`. -/
theorem semanticAdvantage_def (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L]
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) :
    semanticAdvantage κ_AE enc P_W =
      ⨆ (q : {μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
          Finpartition (Finset.univ : Finset (Fin L))),
        (⨆ g : {f : (Fin n → Z) → ↥q.2.parts // Measurable f},
          (msgEveJointMeasure κ_AE enc P_W q.1.1).real {p | p.1 ∈ (g.1 p.2).1}) -
          q.2.parts.sup' (q.2.parts_nonempty Finset.univ_nonempty.ne_empty)
            (fun π ↦ q.1.1.real (π : Set (Fin L))) := by rfl

private lemma semanticAdvantage_term_le_one (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W]
    (q : {μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
      Finpartition (Finset.univ : Finset (Fin L))) :
    (⨆ g : {f : (Fin n → Z) → ↥q.2.parts // Measurable f},
      (msgEveJointMeasure κ_AE enc P_W q.1.1).real {p | p.1 ∈ (g.1 p.2).1}) -
      q.2.parts.sup' (q.2.parts_nonempty Finset.univ_nonempty.ne_empty)
        (fun π ↦ q.1.1.real (π : Set (Fin L))) ≤ 1 := by
  rcases q with ⟨⟨P_M, hPM⟩, P⟩; have := hPM
  have h1 : (⨆ g : {f : (Fin n → Z) → ↥P.parts // Measurable f},
      (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g.1 p.2).1}) ≤ 1 :=
    ciSup_le fun _ ↦ measureReal_le_one
  obtain ⟨π₀, hπ₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  have h2 : 0 ≤ P.parts.sup' (P.parts_nonempty Finset.univ_nonempty.ne_empty)
      (fun π ↦ P_M.real (π : Set (Fin L))) :=
    measureReal_nonneg.trans
      (Finset.le_sup' (fun π : Finset (Fin L) ↦ P_M.real (π : Set (Fin L))) hπ₀)
  linarith

/-- The family of prior-and-partition semantic security advantages is bounded above by `1`. -/
theorem bddAbove_semanticAdvantageRange (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] :
    BddAbove (Set.range fun q : {μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
        Finpartition (Finset.univ : Finset (Fin L)) ↦
      (⨆ g : {f : (Fin n → Z) → ↥q.2.parts // Measurable f},
        (msgEveJointMeasure κ_AE enc P_W q.1.1).real {p | p.1 ∈ (g.1 p.2).1}) -
        q.2.parts.sup' (q.2.parts_nonempty Finset.univ_nonempty.ne_empty)
          (fun π ↦ q.1.1.real (π : Set (Fin L)))) :=
  ⟨1, by rintro _ ⟨q, rfl⟩; exact semanticAdvantage_term_le_one κ_AE enc P_W q⟩

/-- Semantic security advantage is nonnegative since Eve can ignore the channel output and always
output a most likely prior partition element. -/
theorem semanticAdvantage_nonneg (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L]
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W] :
    0 ≤ semanticAdvantage κ_AE enc P_W := by
  let P_M : Measure (Fin L) := unifFinMeasure L
  let P : Finpartition (Finset.univ : Finset (Fin L)) := ⊥
  have hne := P.parts_nonempty Finset.univ_nonempty.ne_empty
  obtain ⟨π₀, hπ₀, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun π ↦ P_M.real (π : Set (Fin L)))
  let g₀ : {f : (Fin n → Z) → ↥P.parts // Measurable f} := ⟨fun _ ↦ ⟨π₀, hπ₀⟩, measurable_const⟩
  have hg₀_eval : (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g₀.1 p.2).1} =
      P_M.real (π₀ : Set (Fin L)) := by
    rw [msgEveJointMeasure_real_apply κ_AE enc P_W P_M (measurableSet_mem_part g₀.2)]
    have hterm : ∀ m : Fin L,
        P_M.real {m} * (eveCondOutput κ_AE enc P_W m).real {z | (m, z) ∈ {p | p.1 ∈ (g₀.1 p.2).1}} =
          if m ∈ π₀ then P_M.real {m} else 0 := fun m ↦ by
      by_cases hm : m ∈ π₀
      · have hs : ({z : Fin n → Z | (m, z) ∈ {p | p.1 ∈ (g₀.1 p.2).1}} : Set _) = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ hm
        rw [hs, probReal_univ, mul_one, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      · have hs : ({z : Fin n → Z | (m, z) ∈ {p | p.1 ∈ (g₀.1 p.2).1}} : Set _) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ hm h
        rw [hs, measureReal_empty, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, sum_measureReal_singleton_finset]
  have hinner : P.parts.sup' hne (fun π ↦ P_M.real (π : Set (Fin L))) ≤
      ⨆ g : {f : (Fin n → Z) → ↥P.parts // Measurable f},
        (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g.1 p.2).1} := by
    rw [hsup, ← hg₀_eval]; exact le_ciSup (bddAbove_eveGuessingRange κ_AE enc P_W P_M P) g₀
  rw [semanticAdvantage_def]
  exact (sub_nonneg.mpr hinner).trans
    (le_ciSup (bddAbove_semanticAdvantageRange κ_AE enc P_W) (⟨P_M, inferInstance⟩, P))

/-- Semantic security advantage never exceeds `1`. -/
theorem semanticAdvantage_le_one (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L]
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W] :
    semanticAdvantage κ_AE enc P_W ≤ 1 := by
  have : Nonempty ({μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
      Finpartition (Finset.univ : Finset (Fin L))) := ⟨(⟨unifFinMeasure L, inferInstance⟩, ⊥)⟩
  rw [semanticAdvantage_def]
  exact ciSup_le (semanticAdvantage_term_le_one κ_AE enc P_W)

/-- Predicate expressing that the encoder `enc` with randomness law `P_W` achieves `δ`-semantic
security (`0 < δ` and `semanticAdvantage κ_AE enc P_W ≤ δ`). -/
def AchievesSemanticSecurity (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L]
    (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (δ : ℝ) : Prop :=
  0 < δ ∧ semanticAdvantage κ_AE enc P_W ≤ δ

/-- Characterization of `AchievesSemanticSecurity`. -/
theorem achievesSemanticSecurity_iff (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    (δ : ℝ) :
    AchievesSemanticSecurity κ_AE enc P_W δ ↔ 0 < δ ∧ semanticAdvantage κ_AE enc P_W ≤ δ :=
  Iff.rfl

end SemanticAdvantage

/-! ### Average and pair decoding error probabilities and achievable secrecy rates -/

section ReliabilityAndRate
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Average message-decoding error probability $P_{\mathcal{E}}(\mathcal{C}_n, D_n)$ over uniform
messages and uniform local randomness. -/
noncomputable def avgDecodingError (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (C : WiretapCode X Y n L L₁) : ℝ :=
  (1 / ((L : ℝ) * (L₁ : ℝ))) *
    ∑ w : Fin L₁, ∑ m : Fin L,
      (memorylessKernel n κ_AB (C.encode m w)).real {y | C.decode y ≠ m}

/-- Definitional unfolding of `avgDecodingError`. -/
theorem avgDecodingError_def (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (C : WiretapCode X Y n L L₁) :
    avgDecodingError κ_AB C =
      (1 / ((L : ℝ) * (L₁ : ℝ))) *
        ∑ w : Fin L₁, ∑ m : Fin L,
          (memorylessKernel n κ_AB (C.encode m w)).real {y | C.decode y ≠ m} := by rfl

/-- Average decoding error probability is nonnegative. -/
theorem avgDecodingError_nonneg (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (C : WiretapCode X Y n L L₁) : 0 ≤ avgDecodingError κ_AB C := by
  rw [avgDecodingError_def κ_AB C]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

private lemma uniform_double_sum_le_one {L L₁ : ℕ} {f : Fin L₁ → Fin L → ℝ}
    (hf : ∀ w m, f w m ≤ 1) : (1 / ((L : ℝ) * (L₁ : ℝ))) * (∑ w, ∑ m, f w m) ≤ 1 := by
  by_cases h0 : L = 0 ∨ L₁ = 0
  · rcases h0 with rfl | rfl <;> simp
  · push Not at h0
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
    have hL₁ : (0 : ℝ) < L₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2)
    have hsum : (∑ w : Fin L₁, ∑ m : Fin L, f w m) ≤ (L : ℝ) * (L₁ : ℝ) :=
      (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦ hf w m).trans_eq (by simp [mul_comm])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (one_div_mul_cancel (mul_ne_zero hL.ne' hL₁.ne'))

/-- Average decoding error probability is at most `1`. -/
theorem avgDecodingError_le_one (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (C : WiretapCode X Y n L L₁) : avgDecodingError κ_AB C ≤ 1 := by
  rw [avgDecodingError_def κ_AB C]
  exact uniform_double_sum_le_one fun _ _ ↦ measureReal_le_one

/-- Joint message-and-randomness decoding error probability $P_{\mathcal{E}'}(\mathcal{C}_n, D_n)$
for a pair decoder `decPair : (Fin n → Y) → Fin L × Fin L₁`. -/
noncomputable def pairDecodingError (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (decPair : (Fin n → Y) → Fin L × Fin L₁) : ℝ :=
  (1 / ((L : ℝ) * (L₁ : ℝ))) *
    ∑ w : Fin L₁, ∑ m : Fin L,
      (memorylessKernel n κ_AB (enc m w)).real {y | decPair y ≠ (m, w)}

/-- Definitional unfolding of `pairDecodingError`. -/
theorem pairDecodingError_def (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (decPair : (Fin n → Y) → Fin L × Fin L₁) :
    pairDecodingError κ_AB enc decPair =
      (1 / ((L : ℝ) * (L₁ : ℝ))) *
        ∑ w : Fin L₁, ∑ m : Fin L,
          (memorylessKernel n κ_AB (enc m w)).real {y | decPair y ≠ (m, w)} := by rfl

/-- Pair decoding error probability is nonnegative. -/
theorem pairDecodingError_nonneg (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (decPair : (Fin n → Y) → Fin L × Fin L₁) :
    0 ≤ pairDecodingError κ_AB enc decPair := by
  rw [pairDecodingError_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Pair decoding error probability is at most `1`. -/
theorem pairDecodingError_le_one (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB] {n L L₁ : ℕ}
    (enc : Fin L → Fin L₁ → (Fin n → X)) (decPair : (Fin n → Y) → Fin L × Fin L₁) :
    pairDecodingError κ_AB enc decPair ≤ 1 := by
  rw [pairDecodingError_def]; exact uniform_double_sum_le_one fun _ _ ↦ measureReal_le_one

/-- Construct a `WiretapCode` from an encoder `enc` and a measurable pair decoder `decPair` by
discarding the decoded randomness coordinate. -/
def WiretapCode.ofPairDecoder {n L L₁ : ℕ} (enc : Fin L → Fin L₁ → (Fin n → X))
    (decPair : (Fin n → Y) → Fin L × Fin L₁) (hmeas : Measurable decPair) :
    WiretapCode X Y n L L₁ :=
  ⟨enc, Prod.fst ∘ decPair, measurable_fst.comp hmeas⟩

/-- Reconstructing `m` via `Prod.fst ∘ decPair` has average decoding error at most the pair
decoding error of reconstructing `(m, w)`. -/
theorem avgDecodingError_le_pairDecodingError (κ_AB : Kernel X Y) [IsMarkovKernel κ_AB]
    {n L L₁ : ℕ} (C : WiretapCode X Y n L L₁) (decPair : (Fin n → Y) → Fin L × Fin L₁)
    (hdec : C.decode = Prod.fst ∘ decPair) :
    avgDecodingError κ_AB C ≤ pairDecodingError κ_AB C.encode decPair := by
  rw [avgDecodingError_def κ_AB C, pairDecodingError_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦ ?_)
    (by positivity)
  exact measureReal_mono fun y hy hpair ↦ hy (by rw [hdec, Function.comp_apply, hpair])

/-- Achievability of a nonnegative secrecy rate `R_s` under semantic security for a wiretap
channel `T`. -/
def IsAchievableSecrecyRate (T : WiretapChannel X Y Z) (R_s : ℝ) : Prop :=
  0 ≤ R_s ∧
    ∃ (L L₁ : ℕ → ℕ) (hL : ∀ n, NeZero (L n)) (_ : ∀ n, NeZero (L₁ n))
      (C : ∀ n, WiretapCode X Y n (L n) (L₁ n)),
      ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ ε₃ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        have := hL n
        avgDecodingError T.bobKernel (C n) < ε₁ ∧
          semanticAdvantage T.eveKernel (C n).encode (unifFinMeasure (L₁ n)) < ε₂ ∧
          infoRate n (L n) ≥ R_s - ε₃

/-- Characterization of `IsAchievableSecrecyRate`. -/
theorem isAchievableSecrecyRate_iff (T : WiretapChannel X Y Z) (R_s : ℝ) :
    IsAchievableSecrecyRate T R_s ↔
      0 ≤ R_s ∧
        ∃ (L L₁ : ℕ → ℕ) (hL : ∀ n, NeZero (L n)) (_ : ∀ n, NeZero (L₁ n))
          (C : ∀ n, WiretapCode X Y n (L n) (L₁ n)),
          ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ ε₃ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
            have := hL n
            avgDecodingError T.bobKernel (C n) < ε₁ ∧
              semanticAdvantage T.eveKernel (C n).encode (unifFinMeasure (L₁ n)) < ε₂ ∧
              infoRate n (L n) ≥ R_s - ε₃ := Iff.rfl

/-- Every achievable secrecy rate is nonnegative. -/
theorem IsAchievableSecrecyRate.nonneg {T : WiretapChannel X Y Z} {R_s : ℝ}
    (h : IsAchievableSecrecyRate T R_s) : 0 ≤ R_s := h.1

end ReliabilityAndRate

/-! ### Total variation distance, distinguishing security, and equivalence -/

/-- Event-supremum characterization of normalized total-variation distance
`probTvDist P Q = sup_{A measurable} |P(A) - Q(A)|` for probability measures. -/
theorem probTvDist_eq_iSup_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q = ⨆ (A : Set Ω) (_ : MeasurableSet A), |P.real A - Q.real A| :=
  probTvDist_eq_iSup_abs_measureReal_sub P Q

section DistinguishingEquivalence
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Distinguishing security advantage $Adv_{ds}(\mathcal{C}_n, Z^n)$, defined as the maximum over
message pairs `m₁, m₂ : Fin L` of the total-variation distance between Eve's conditional output
distributions. -/
noncomputable def distinguishingAdvantage (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) : ℝ :=
  (Finset.univ : Finset (Fin L × Fin L)).sup' Finset.univ_nonempty fun p ↦
    probTvDist (eveCondOutput κ_AE enc P_W p.1) (eveCondOutput κ_AE enc P_W p.2)

/-- Definitional unfolding of `distinguishingAdvantage`. -/
theorem distinguishingAdvantage_def (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) :
    distinguishingAdvantage κ_AE enc P_W =
      (Finset.univ : Finset (Fin L × Fin L)).sup' Finset.univ_nonempty fun p ↦
        probTvDist (eveCondOutput κ_AE enc P_W p.1) (eveCondOutput κ_AE enc P_W p.2) := by rfl

/-- Pairwise total-variation distance between conditional output laws is bounded by
`distinguishingAdvantage`. -/
theorem probTvDist_eveCondOutput_le_distinguishingAdvantage (κ_AE : Kernel X Z)
    [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X))
    (P_W : Measure (Fin L₁)) (m₁ m₂ : Fin L) :
    probTvDist (eveCondOutput κ_AE enc P_W m₁) (eveCondOutput κ_AE enc P_W m₂) ≤
      distinguishingAdvantage κ_AE enc P_W := by
  rw [distinguishingAdvantage_def]
  exact Finset.le_sup'
    (fun p : Fin L × Fin L ↦
      probTvDist (eveCondOutput κ_AE enc P_W p.1) (eveCondOutput κ_AE enc P_W p.2))
    (Finset.mem_univ (m₁, m₂))

/-- Distinguishing security advantage is nonnegative. -/
theorem distinguishingAdvantage_nonneg (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) :
    0 ≤ distinguishingAdvantage κ_AE enc P_W := by
  simpa using probTvDist_eveCondOutput_le_distinguishingAdvantage κ_AE enc P_W 0 0

/-- Distinguishing security advantage is at most `1` when `P_W` is a probability measure. -/
theorem distinguishingAdvantage_le_one (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] : distinguishingAdvantage κ_AE enc P_W ≤ 1 := by
  rw [distinguishingAdvantage_def]; exact Finset.sup'_le _ _ fun _ _ ↦ probTvDist_le_one _ _

/-- Predicate expressing that `enc` with randomness law `P_W` achieves `δ`-distinguishing
security (`0 < δ` and `distinguishingAdvantage κ_AE enc P_W ≤ δ`). -/
def AchievesDistinguishingSecurity (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE] {n L L₁ : ℕ}
    [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁)) (δ : ℝ) : Prop :=
  0 < δ ∧ distinguishingAdvantage κ_AE enc P_W ≤ δ

/-- Characterization of `AchievesDistinguishingSecurity`. -/
theorem achievesDistinguishingSecurity_iff (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    (δ : ℝ) :
    AchievesDistinguishingSecurity κ_AE enc P_W δ ↔
      0 < δ ∧ distinguishingAdvantage κ_AE enc P_W ≤ δ := Iff.rfl

private lemma sum_parts_finpartition {L : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin L))) (h : Fin L → ℝ) :
    (∑ m : Fin L, h m) = ∑ π ∈ P.parts.attach, ∑ m ∈ π.1, h m := by
  conv_lhs => rw [← P.biUnion_parts, Finset.sum_biUnion P.disjoint]
  exact (Finset.sum_attach P.parts fun t ↦ ∑ m ∈ t, h m).symm

/-- Semantic security advantage is bounded above by distinguishing security advantage:
`semanticAdvantage κ_AE enc P_W ≤ distinguishingAdvantage κ_AE enc P_W`. -/
theorem semanticAdvantage_le_distinguishingAdvantage (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] :
    semanticAdvantage κ_AE enc P_W ≤ distinguishingAdvantage κ_AE enc P_W := by
  have : Nonempty ({μ : Measure (Fin L) // IsProbabilityMeasure μ} ×
      Finpartition (Finset.univ : Finset (Fin L))) := ⟨(⟨unifFinMeasure L, inferInstance⟩, ⊥)⟩
  rw [semanticAdvantage_def]
  refine ciSup_le fun ⟨⟨P_M, hPM⟩, P⟩ ↦ ?_
  have := hPM
  let hne := P.parts_nonempty Finset.univ_nonempty.ne_empty
  let maxG := P.parts.sup' hne (fun π ↦ P_M.real (π : Set (Fin L)))
  change (⨆ g : {f : (Fin n → Z) → ↥P.parts // Measurable f},
    (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g.1 p.2).1}) - maxG ≤
    distinguishingAdvantage κ_AE enc P_W
  refine sub_le_iff_le_add'.mpr (ciSup_le fun g ↦ ?_)
  rw [msgEveJointMeasure_real_apply κ_AE enc P_W P_M (measurableSet_mem_part g.2),
    sum_parts_finpartition P]
  let Q := eveCondOutput κ_AE enc P_W 0
  have hpart_le : ∀ π : ↥P.parts,
      (∑ m ∈ π.1, P_M.real {m} *
          (eveCondOutput κ_AE enc P_W m).real {z | (m, z) ∈ {p | p.1 ∈ (g.1 p.2).1}}) ≤
        maxG * Q.real (g.1 ⁻¹' {π}) +
          P_M.real (π.1 : Set (Fin L)) * distinguishingAdvantage κ_AE enc P_W := fun π ↦ by
    have hm_le : ∀ m ∈ π.1,
        P_M.real {m} *
            (eveCondOutput κ_AE enc P_W m).real {z | (m, z) ∈ {p | p.1 ∈ (g.1 p.2).1}} ≤
          P_M.real {m} * (Q.real (g.1 ⁻¹' {π}) + distinguishingAdvantage κ_AE enc P_W) := by
      intro m hm
      have hset : ({z : Fin n → Z | (m, z) ∈ {p | p.1 ∈ (g.1 p.2).1}} : Set _) = g.1 ⁻¹' {π} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ Subtype.ext (P.eq_of_mem_parts (g.1 z).2 π.2 hz hm), fun hz ↦ ?_⟩
        change m ∈ (g.1 z).1; rw [hz]; exact hm
      rw [hset]; refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have htv := (abs_le.mp (abs_measureReal_sub_le_probTvDist (eveCondOutput κ_AE enc P_W m) Q
        (g.2 (measurableSet_singleton π)))).2
      have hds := probTvDist_eveCondOutput_le_distinguishingAdvantage κ_AE enc P_W m 0
      linarith
    have hmax : P_M.real (π.1 : Set (Fin L)) ≤ maxG :=
      Finset.le_sup' (fun t : Finset (Fin L) ↦ P_M.real (t : Set (Fin L))) π.2
    have hmul := mul_le_mul_of_nonneg_right hmax (measureReal_nonneg : 0 ≤ Q.real (g.1 ⁻¹' {π}))
    have hsum_m := (Finset.sum_le_sum hm_le).trans_eq (by
      rw [← Finset.sum_mul, sum_measureReal_singleton_finset, mul_add])
    linarith
  have hsumQ : (∑ π ∈ P.parts.attach, Q.real (g.1 ⁻¹' {π})) = 1 := by
    have huniv : (⋃ π ∈ P.parts.attach, g.1 ⁻¹' {π}) = Set.univ := by ext z; simp
    have hdisj : (P.parts.attach : Set ↥P.parts).PairwiseDisjoint (fun π ↦ g.1 ⁻¹' {π}) :=
      fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
    rw [← measureReal_biUnion_finset hdisj (fun π _ ↦ g.2 (measurableSet_singleton π)),
      huniv, probReal_univ]
  have hsumPM : (∑ π ∈ P.parts.attach, P_M.real (π.1 : Set (Fin L))) = 1 := by
    simp_rw [← sum_measureReal_singleton_finset]
    rw [← sum_parts_finpartition P, sum_measureReal_singleton_univ, probReal_univ]
  refine (Finset.sum_le_sum fun π _ ↦ hpart_le π).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumQ, hsumPM, mul_one, one_mul]

private def twoMsgPartition {L : ℕ} (m₁ m₂ : Fin L) (hne : m₁ ≠ m₂) :
    Finpartition (Finset.univ : Finset (Fin L)) :=
  twoPartFinpartition (Finset.singleton_nonempty m₁)
    ⟨m₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩⟩
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m₁ Finset.univ))
    (by simp [Finset.insert_erase (Finset.mem_univ m₁)])

private lemma eveCondOutput_real_sub_le_two_mul_semanticAdvantage (κ_AE : Kernel X Z)
    [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X))
    (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W] {m₁ m₂ : Fin L} (hne : m₁ ≠ m₂)
    {B : Set (Fin n → Z)} (hB : MeasurableSet B) :
    (eveCondOutput κ_AE enc P_W m₁).real B - (eveCondOutput κ_AE enc P_W m₂).real B ≤
      2 * semanticAdvantage κ_AE enc P_W := by
  let P_M : Measure (Fin L) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac m₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac m₂
  have hPM_prob : IsProbabilityMeasure P_M := ⟨by
    have hval : P_M Set.univ = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by simp [P_M]
    rw [hval]; exact ENNReal.add_halves 1⟩
  have := hPM_prob
  have hPM_m₁ : P_M.real {m₁} = 1 / 2 := by
    have hm : m₂ ∉ ({m₁} : Set (Fin L)) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
    simp [P_M, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton m₁), hm]
  have hPM_m₂ : P_M.real {m₂} = 1 / 2 := by
    have hm : m₁ ∉ ({m₂} : Set (Fin L)) := fun h ↦ hne (Set.mem_singleton_iff.mp h)
    simp [P_M, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton m₂), hm]
  have hPM_other : ∀ m : Fin L, m ≠ m₁ → m ≠ m₂ → P_M.real {m} = 0 := fun m hm₁ hm₂ ↦ by
    have h1 : m₁ ∉ ({m} : Set (Fin L)) := fun h ↦ hm₁ (Set.mem_singleton_iff.mp h).symm
    have h2 : m₂ ∉ ({m} : Set (Fin L)) := fun h ↦ hm₂ (Set.mem_singleton_iff.mp h).symm
    simp [P_M, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton m), h1, h2]
  let P := twoMsgPartition m₁ m₂ hne
  have hs₁_mem : ({m₁} : Finset (Fin L)) ∈ P.parts := Finset.mem_insert_self _ _
  have hs₂_mem : Finset.univ.erase m₁ ∈ P.parts :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hPM_s₁ : P_M.real (({m₁} : Finset (Fin L)) : Set (Fin L)) = 1 / 2 := by
    rw [Finset.coe_singleton, hPM_m₁]
  have hPM_s₂ : P_M.real ((Finset.univ.erase m₁ : Finset (Fin L)) : Set (Fin L)) = 1 / 2 := by
    rw [← sum_measureReal_singleton_finset,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩), hPM_m₂]
    have hzero : ∑ x ∈ (Finset.univ.erase m₁).erase m₂, P_M.real {x} = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hPM_other x
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 (Finset.mem_erase.mp hx).1
    linarith
  have hsup : P.parts.sup' (P.parts_nonempty Finset.univ_nonempty.ne_empty)
      (fun π ↦ P_M.real (π : Set (Fin L))) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun π hπ ↦ ?_)
      (hPM_s₁.symm.le.trans
        (Finset.le_sup' (fun π : Finset (Fin L) ↦ P_M.real (π : Set (Fin L))) hs₁_mem))
    rcases Finset.mem_insert.mp hπ with rfl | hπ'
    · exact hPM_s₁.le
    · rw [Finset.mem_singleton.mp hπ']; exact hPM_s₂.le
  have hg_ex : ∃ g : {f : (Fin n → Z) → ↥P.parts // Measurable f},
      (∀ z ∈ B, g.1 z = ⟨{m₁}, hs₁_mem⟩) ∧
      (∀ z ∉ B, g.1 z = ⟨Finset.univ.erase m₁, hs₂_mem⟩) := by
    classical
    exact ⟨⟨fun z ↦ if z ∈ B then ⟨{m₁}, hs₁_mem⟩ else ⟨Finset.univ.erase m₁, hs₂_mem⟩,
      Measurable.ite hB measurable_const measurable_const⟩,
      fun z hz ↦ by simp [hz], fun z hz ↦ by simp [hz]⟩
  obtain ⟨g, hg_in, hg_out⟩ := hg_ex
  have heval : (msgEveJointMeasure κ_AE enc P_W P_M).real {p | p.1 ∈ (g.1 p.2).1} =
      1 / 2 + (1 / 2) * ((eveCondOutput κ_AE enc P_W m₁).real B -
        (eveCondOutput κ_AE enc P_W m₂).real B) := by
    rw [msgEveJointMeasure_real_apply κ_AE enc P_W P_M (measurableSet_mem_part g.2),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase m₁).erase m₂,
        P_M.real {x} * (eveCondOutput κ_AE enc P_W x).real {z | (x, z) ∈ {p | p.1 ∈ (g.1 p.2).1}} =
          0 := Finset.sum_eq_zero fun x hx ↦ by
      rw [hPM_other x (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        (Finset.mem_erase.mp hx).1, zero_mul]
    have hset₁ : ({z : Fin n → Z | (m₁, z) ∈ {p | p.1 ∈ (g.1 p.2).1}} : Set _) = B := by
      ext z; by_cases hz : z ∈ B <;> [simp [hg_in z hz, hz]; simp [hg_out z hz, hz]]
    have hset₂ : ({z : Fin n → Z | (m₂, z) ∈ {p | p.1 ∈ (g.1 p.2).1}} : Set _) = Bᶜ := by
      ext z; by_cases hz : z ∈ B <;>
        [simp [hg_in z hz, hz, hne.symm]; simp [hg_out z hz, hz, hne.symm]]
    rw [hrest, add_zero, hPM_m₁, hPM_m₂, hset₁, hset₂, probReal_compl_eq_one_sub hB]; ring
  have hle₁ := le_ciSup (bddAbove_eveGuessingRange κ_AE enc P_W P_M P) g
  have hle₂ := le_ciSup (bddAbove_semanticAdvantageRange κ_AE enc P_W) (⟨P_M, hPM_prob⟩, P)
  rw [semanticAdvantage_def]; linarith

/-- Distinguishing security advantage is at most twice semantic security advantage:
`distinguishingAdvantage κ_AE enc P_W ≤ 2 * semanticAdvantage κ_AE enc P_W`. -/
theorem distinguishingAdvantage_le_two_mul_semanticAdvantage (κ_AE : Kernel X Z)
    [IsMarkovKernel κ_AE] {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X))
    (P_W : Measure (Fin L₁)) [IsProbabilityMeasure P_W] :
    distinguishingAdvantage κ_AE enc P_W ≤ 2 * semanticAdvantage κ_AE enc P_W := by
  have hss_nonneg : 0 ≤ 2 * semanticAdvantage κ_AE enc P_W :=
    mul_nonneg (by norm_num) (semanticAdvantage_nonneg κ_AE enc P_W)
  rw [distinguishingAdvantage_def]
  refine Finset.sup'_le _ _ fun ⟨m₁, m₂⟩ _ ↦ ?_
  rcases eq_or_ne m₁ m₂ with rfl | hne
  · rwa [probTvDist_self]
  · rw [probTvDist_eq_iSup_measurableSet]
    refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]
      exact abs_sub_le_iff.mpr
        ⟨eveCondOutput_real_sub_le_two_mul_semanticAdvantage κ_AE enc P_W hne hA,
         eveCondOutput_real_sub_le_two_mul_semanticAdvantage κ_AE enc P_W hne.symm hA⟩
    · simpa [hA] using hss_nonneg

/-- Triangle-inequality bound comparing `distinguishingAdvantage` against any reference
probability distribution `P'` on `Fin n → Z`. -/
theorem distinguishingAdvantage_le_two_mul_max_tv (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    (P' : Measure (Fin n → Z)) [IsProbabilityMeasure P'] :
    distinguishingAdvantage κ_AE enc P_W ≤
      2 * (Finset.univ : Finset (Fin L)).sup' Finset.univ_nonempty
        (fun m ↦ probTvDist (eveCondOutput κ_AE enc P_W m) P') := by
  let M := (Finset.univ : Finset (Fin L)).sup' Finset.univ_nonempty
    (fun m ↦ probTvDist (eveCondOutput κ_AE enc P_W m) P')
  rw [distinguishingAdvantage_def]
  refine Finset.sup'_le _ _ fun ⟨m₁, m₂⟩ _ ↦ ?_
  have htri : probTvDist (eveCondOutput κ_AE enc P_W m₁) (eveCondOutput κ_AE enc P_W m₂) ≤
      probTvDist (eveCondOutput κ_AE enc P_W m₁) P' +
        probTvDist (eveCondOutput κ_AE enc P_W m₂) P' := by
    simpa [probTvDist_comm P'] using
      probTvDist_triangle (eveCondOutput κ_AE enc P_W m₁) P' (eveCondOutput κ_AE enc P_W m₂)
  have hm₁ := Finset.le_sup' (fun m ↦ probTvDist (eveCondOutput κ_AE enc P_W m) P')
    (Finset.mem_univ m₁)
  have hm₂ := Finset.le_sup' (fun m ↦ probTvDist (eveCondOutput κ_AE enc P_W m) P')
    (Finset.mem_univ m₂)
  linarith

/-- Quantitative equivalence between semantic security and distinguishing security. -/
theorem semantic_distinguishing_equivalence (κ_AE : Kernel X Z) [IsMarkovKernel κ_AE]
    {n L L₁ : ℕ} [NeZero L] (enc : Fin L → Fin L₁ → (Fin n → X)) (P_W : Measure (Fin L₁))
    [IsProbabilityMeasure P_W] :
    semanticAdvantage κ_AE enc P_W ≤ distinguishingAdvantage κ_AE enc P_W ∧
      distinguishingAdvantage κ_AE enc P_W ≤ 2 * semanticAdvantage κ_AE enc P_W :=
  ⟨semanticAdvantage_le_distinguishingAdvantage κ_AE enc P_W,
   distinguishingAdvantage_le_two_mul_semanticAdvantage κ_AE enc P_W⟩

/-- If a sequence of wiretap codes achieves vanishing average decoding error, vanishing
distinguishing security advantage, and asymptotic rate `R_s ≥ 0`, then `R_s` is an achievable
secrecy rate under semantic security. -/
theorem isAchievableSecrecyRate_of_distinguishing (T : WiretapChannel X Y Z) {R_s : ℝ}
    (hRs : 0 ≤ R_s) {L L₁ : ℕ → ℕ} (hL : ∀ n, NeZero (L n)) (hL₁ : ∀ n, NeZero (L₁ n))
    (C : ∀ n, WiretapCode X Y n (L n) (L₁ n))
    (hach : ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ ε₃ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      have := hL n
      avgDecodingError T.bobKernel (C n) < ε₁ ∧
        distinguishingAdvantage T.eveKernel (C n).encode (unifFinMeasure (L₁ n)) < ε₂ ∧
        infoRate n (L n) ≥ R_s - ε₃) :
    IsAchievableSecrecyRate T R_s := by
  refine ⟨hRs, L, L₁, hL, hL₁, C, fun ε₁ hε₁ ε₂ hε₂ ε₃ hε₃ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hach ε₁ hε₁ ε₂ hε₂ ε₃ hε₃
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have := hL n; have := hL₁ n
  obtain ⟨h1, h2, h3⟩ := hn₀ n hn
  exact ⟨h1, (semanticAdvantage_le_distinguishingAdvantage T.eveKernel (C n).encode
    (unifFinMeasure (L₁ n))).trans_lt h2, h3⟩

/-- Secrecy rate `0` is achievable on every wiretap channel with nonempty input alphabet `X`. -/
theorem isAchievableSecrecyRate_zero [Nonempty X] (T : WiretapChannel X Y Z) :
    IsAchievableSecrecyRate T 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine isAchievableSecrecyRate_of_distinguishing (L := fun _ ↦ 1) (L₁ := fun _ ↦ 1) T le_rfl
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun _ ↦ ⟨fun _ _ _ ↦ x₀, fun _ ↦ 0, measurable_const⟩) ?_
  intro ε₁ hε₁ ε₂ hε₂ ε₃ hε₃
  refine ⟨1, fun n _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [avgDecodingError_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simpa using hε₁
  · rw [distinguishingAdvantage_def]
    refine (Finset.sup'_le _ _ fun ⟨m₁, m₂⟩ _ ↦ ?_).trans_lt hε₂
    rw [Subsingleton.elim m₁ m₂, probTvDist_self]
  · rw [infoRate_one_right]; linarith

end DistinguishingEquivalence

/-- Non-vacuity and sharpness benchmark: on a binary noiseless wiretap channel (`L = 2`),
`semanticAdvantage = 1 / 2` and `distinguishingAdvantage = 1 = 2 * semanticAdvantage`, showing
that the factor `2` in `distinguishingAdvantage_le_two_mul_semanticAdvantage` is tight. -/
theorem exists_binary_wiretap_tight_equivalence :
    ∃ (enc : Fin 2 → Fin 1 → (Fin 1 → Bool)),
      semanticAdvantage (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) = 1 / 2 ∧
        distinguishingAdvantage (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) = 1 := by
  let enc : Fin 2 → Fin 1 → (Fin 1 → Bool) := fun m _ _ ↦ decide (m = 1)
  refine ⟨enc, ?_⟩
  have hcond : ∀ m : Fin 2,
      eveCondOutput (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) m =
        Measure.dirac (enc m 0) := fun m ↦ by
    ext A hA
    rw [eveCondOutput_apply, Fin.sum_univ_one, unifFinMeasure_singleton, Nat.cast_one, inv_one,
      one_mul, memorylessKernel_apply]
    have hpi : Measure.pi (fun i : Fin 1 ↦ (Kernel.id : Kernel Bool Bool) (enc m 0 i)) =
        Measure.dirac (enc m 0) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one, Kernel.id_apply,
        Measure.dirac_apply' _ (hs 0)]
      by_cases h0 : enc m 0 0 ∈ s 0
      · have hall : enc m 0 ∈ Set.univ.pi s := fun i _ ↦ by fin_cases i; exact h0
        simp [h0, hall]
      · have hall : enc m 0 ∉ Set.univ.pi s := fun h ↦ h0 (h 0 (Set.mem_univ 0))
        simp [h0, hall]
    rw [hpi]
  have hne_cw : enc 0 0 ≠ enc 1 0 := fun h ↦ by simpa [enc] using congr_fun h 0
  have htv01 : probTvDist
      (eveCondOutput (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) 0)
      (eveCondOutput (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) 1) = 1 := by
    rw [hcond 0, hcond 1, probTvDist_dirac_left]
    have hnot : enc 1 0 ∉ ({enc 0 0} : Set (Fin 1 → Bool)) :=
      fun h ↦ hne_cw (Set.mem_singleton_iff.mp h).symm
    have hdir : (Measure.dirac (enc 1 0)) {enc 0 0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hnot]
    rw [measureReal_def, hdir, ENNReal.toReal_zero, sub_zero]
  have hds : distinguishingAdvantage (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) = 1 :=
    le_antisymm (distinguishingAdvantage_le_one _ enc (unifFinMeasure 1))
      (htv01 ▸ probTvDist_eveCondOutput_le_distinguishingAdvantage _ enc (unifFinMeasure 1) 0 1)
  have hss_le :
      semanticAdvantage (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) ≤ 1 / 2 := by
    have : Nonempty ({μ : Measure (Fin 2) // IsProbabilityMeasure μ} ×
        Finpartition (Finset.univ : Finset (Fin 2))) := ⟨(⟨unifFinMeasure 2, inferInstance⟩, ⊥)⟩
    rw [semanticAdvantage_def]
    refine ciSup_le fun ⟨⟨P_M, hPM⟩, P⟩ ↦ ?_
    have := hPM
    have h1 : (⨆ g : {f : (Fin 1 → Bool) → ↥P.parts // Measurable f},
        (msgEveJointMeasure (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1) P_M).real
          {p | p.1 ∈ (g.1 p.2).1}) ≤ 1 := ciSup_le fun _ ↦ measureReal_le_one
    obtain ⟨π₀, hπ₀, hm₀⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 2))
    obtain ⟨π₁, hπ₁, hm₁⟩ := P.exists_mem (Finset.mem_univ (1 : Fin 2))
    have hp0 := Finset.le_sup' (fun π : Finset (Fin 2) ↦ P_M.real (π : Set (Fin 2))) hπ₀
    have hp1 := Finset.le_sup' (fun π : Finset (Fin 2) ↦ P_M.real (π : Set (Fin 2))) hπ₁
    have hsum : P_M.real {(0 : Fin 2)} + P_M.real {(1 : Fin 2)} = 1 := by
      have h := sum_measureReal_singleton_univ P_M
      rwa [Fin.sum_univ_two, probReal_univ] at h
    rcases eq_or_ne π₀ π₁ with rfl | _
    · have huniv : π₀ = Finset.univ := by ext m; fin_cases m <;> simp [hm₀, hm₁]
      have hp0' : P_M.real (π₀ : Set (Fin 2)) = 1 := by rw [huniv]; simp
      linarith
    · have hle0 : P_M.real {(0 : Fin 2)} ≤ P_M.real (π₀ : Set (Fin 2)) :=
        measureReal_mono (Set.singleton_subset_iff.mpr hm₀)
      have hle1 : P_M.real {(1 : Fin 2)} ≤ P_M.real (π₁ : Set (Fin 2)) :=
        measureReal_mono (Set.singleton_subset_iff.mpr hm₁)
      linarith
  have hds_le := distinguishingAdvantage_le_two_mul_semanticAdvantage
    (Kernel.id : Kernel Bool Bool) enc (unifFinMeasure 1)
  exact ⟨by linarith, hds⟩

end Papers.arxiv_2501_18236

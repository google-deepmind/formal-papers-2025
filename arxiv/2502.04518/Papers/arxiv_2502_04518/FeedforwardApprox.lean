module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Kirsten Morris, "State
   estimator design using Jordan based long short-term memory networks", arXiv:2502.04518,
   https://arxiv.org/abs/2502.04518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04518.Defs

/-!
# Feedforward Universal Approximation Results (Section 2, Theorem 2.8 and Corollary 2.9)

This module proves under standard Lean axioms all feedforward network properties and universal
approximation results from Section 2 of Avneet Kaur and Kirsten Morris, *State estimator design
using Jordan based long short-term memory networks* (`arXiv:2502.04518`), strictly inside
`namespace Papers.arxiv_2502_04518`:

- **Matrix form and function-class inclusions (`main.tex:137–143`)**:
  `mem_singleHiddenClass_iff_ann`, `mem_singleHiddenVecClass_iff_ann`,
  `singleHiddenClass_subset_continuousFunClass`, `continuousFunClass_subset_measurableFunClass`,
  `singleHiddenClass_subset_measurableFunClass`.
- **Ky Fan metric `ρ_μ` and `μ`-equivalence (`main.tex:156–167`)**:
  `isMuEquiv_iff_ae_eq`, `rhoMu_eq_kyFanEDist_toReal`, `rhoMu_eq_zero_of_isMuEquiv`,
  `rhoMu_eq_zero_iff_isMuEquiv`.
- **Theorem 2.8 (`main.tex:169–172`)**:
  `theorem_ffnn_compact_general`, `theorem_ffnn_measure_general`, `theorem_ffnn`.
- **Corollary 2.9 (`main.tex:174–177`)**:
  `corollary_ffnn_compact_general`, `corollary_ffnn_measure_general`, `corollary_ffnn`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2502_04518

/-! ### Matrix Form and Class Inclusions (`main.tex:137–143`) -/

section ClassInclusions

/-- Matrix form equivalence (`main.tex:138`): a function `u : ℝ^n → ℝ` belongs to `Σ^n(σ)` if and
only if it is realized as `z ↦ θ · σ(W z - b)`, i.e. by a canonical
`NeuralNetwork.ANN.singleHiddenLayerZeroBias W (-b) θ`. -/
theorem mem_singleHiddenClass_iff_ann {n : ℕ} {σ : ℝ → ℝ} {u : (Fin n → ℝ) → ℝ} :
    u ∈ SingleHiddenClass n σ ↔
      ∃ (hDim : ℕ) (W : Matrix (Fin hDim) (Fin n) ℝ) (b θ : Fin hDim → ℝ),
        ∀ z : Fin n → ℝ,
          u z = (NeuralNetwork.ANN.singleHiddenLayerZeroBias W (-b) θ).realize σ z 0 := by
  rw [mem_singleHiddenClass_iff]
  constructor
  · rintro ⟨J, θ, A, hA, hu⟩
    have hA' : ∀ j : Fin J, ∃ (w : Fin n → ℝ) (b : ℝ), ∀ z, A j z = dotProduct w z - b :=
      fun j ↦ (mem_affineFunClass_iff).mp (hA j)
    choose w b hwb using hA'
    refine ⟨J, Matrix.of w, b, θ, fun z ↦ ?_⟩
    rw [hu z, NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwb j z]
    simp [Matrix.mulVec, sub_eq_add_neg]
  · rintro ⟨hDim, W, b, θ, hu⟩
    refine ⟨hDim, θ, fun j z ↦ dotProduct (W j) z - b j,
      fun j ↦ (mem_affineFunClass_iff).mpr ⟨W j, b j, fun _ ↦ rfl⟩, fun z ↦ ?_⟩
    rw [hu z, NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, sub_eq_add_neg]

/-- Matrix form equivalence for `Σ^{m, n}(σ)`: a vector-valued function `u : ℝ^m → ℝ^n` belongs to
`Σ^{m, n}(σ)` if and only if it is realized by a single shared-hidden-layer
`NeuralNetwork.ANN.singleHiddenLayerMulti W (-b) W₂`. -/
theorem mem_singleHiddenVecClass_iff_ann {m n : ℕ} {σ : ℝ → ℝ}
    {u : (Fin m → ℝ) → (Fin n → ℝ)} :
    u ∈ SingleHiddenVecClass m n σ ↔
      ∃ (hDim : ℕ) (W : Matrix (Fin hDim) (Fin m) ℝ) (b : Fin hDim → ℝ)
        (W₂ : Matrix (Fin n) (Fin hDim) ℝ),
        ∀ z : Fin m → ℝ,
          u z = (NeuralNetwork.ANN.singleHiddenLayerMulti W (-b) W₂).realize σ z := by
  rw [mem_singleHiddenVecClass_iff]
  constructor
  · intro hu
    have hcoord : ∀ l : Fin n,
        ∃ (Jl : ℕ) (Wl : Matrix (Fin Jl) (Fin m) ℝ) (bl θl : Fin Jl → ℝ),
          ∀ z : Fin m → ℝ,
            u z l = (NeuralNetwork.ANN.singleHiddenLayerZeroBias Wl (-bl) θl).realize σ z 0 :=
      fun l ↦ mem_singleHiddenClass_iff_ann.mp (hu l)
    choose Jl Wl bl θl hrep using hcoord
    let M : ℕ := Fintype.card (Σ l : Fin n, Fin (Jl l))
    let e : Fin M ≃ Σ l : Fin n, Fin (Jl l) :=
      (Fintype.equivFin (Σ l : Fin n, Fin (Jl l))).symm
    let W : Matrix (Fin M) (Fin m) ℝ := Matrix.of fun k i ↦ Wl (e k).1 (e k).2 i
    let b : Fin M → ℝ := fun k ↦ bl (e k).1 (e k).2
    let W₂ : Matrix (Fin n) (Fin M) ℝ :=
      Matrix.of fun l k ↦ if h : (e k).1 = l then θl l (h ▸ (e k).2) else 0
    refine ⟨M, W, b, W₂, fun z ↦ ?_⟩
    ext l
    rw [hrep l z, NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply,
      NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have he : e (e.symm ⟨l, r⟩) = ⟨l, r⟩ := e.apply_symm_apply ⟨l, r⟩
      have hmul : (W.mulVec z) (e.symm ⟨l, r⟩) = ((Wl l).mulVec z) r := by
        simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        generalize hp : e (e.symm ⟨l, r⟩) = p
        rw [he] at hp
        subst hp
        rfl
      rw [hmul]
      simp only [W₂, b, Pi.neg_apply, Matrix.of_apply]
      generalize hp : e (e.symm ⟨l, r⟩) = p
      rw [he] at hp
      subst hp
      simp
    · intro i _ hil
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have he : e (e.symm ⟨i, r⟩) = ⟨i, r⟩ := e.apply_symm_apply ⟨i, r⟩
      simp [W₂, he, hil]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  · rintro ⟨hDim, W, b, W₂, hu⟩ l
    rw [mem_singleHiddenClass_iff_ann]
    refine ⟨hDim, W, b, fun k ↦ W₂ l k, fun z ↦ ?_⟩
    rw [hu z, NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply,
      NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias]

/-- `main.tex:143`: for every continuous activation `σ`, `Σ^n(σ) ⊆ C^n`. -/
theorem singleHiddenClass_subset_continuousFunClass {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    SingleHiddenClass n σ ⊆ ContinuousFunClass n := by
  intro u hu
  rw [mem_continuousFunClass_iff]
  obtain ⟨hDim, W, b, θ, hrep⟩ := mem_singleHiddenClass_iff_ann.mp hu
  have hfun : u = fun z ↦
      (NeuralNetwork.ANN.singleHiddenLayerZeroBias W (-b) θ).realize σ z 0 :=
    funext hrep
  rw [hfun]
  exact (continuous_apply 0).comp
    ((NeuralNetwork.ANN.singleHiddenLayerZeroBias W (-b) θ).continuous_realize hσ)

/-- `main.tex:143`: `C^n ⊆ M^n`. -/
theorem continuousFunClass_subset_measurableFunClass (n : ℕ) :
    ContinuousFunClass n ⊆ MeasurableFunClass n := fun _ hg ↦
  (mem_measurableFunClass_iff).mpr ((mem_continuousFunClass_iff).mp hg).measurable

/-- For every Borel-measurable activation `σ`, `Σ^n(σ) ⊆ M^n`. -/
theorem singleHiddenClass_subset_measurableFunClass {n : ℕ} {σ : ℝ → ℝ} (hσ : Measurable σ) :
    SingleHiddenClass n σ ⊆ MeasurableFunClass n := by
  intro u hu
  rw [mem_measurableFunClass_iff]
  obtain ⟨hDim, W, b, θ, hrep⟩ := mem_singleHiddenClass_iff_ann.mp hu
  have hfun : u = fun z ↦ ∑ k : Fin hDim, θ k * σ ((W.mulVec z) k + (-b) k) := by
    ext z
    rw [hrep z, NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias]
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  refine measurable_const.mul (hσ.comp ?_)
  have hlin : Continuous (fun z : Fin n → ℝ ↦ (W.mulVec z) k + (-b) k) :=
    ((continuous_apply k).comp (Matrix.mulVecLin W).continuous_of_finiteDimensional).add
      continuous_const
  exact hlin.measurable

end ClassInclusions

/-! ### Ky Fan Metric `ρ_μ` and `μ`-Equivalence (`main.tex:156–167`) -/

section KyFanBridge

/-- For a probability measure `μ`, `IsMuEquiv μ g₁ g₂` holds if and only if `g₁ =ᵐ[μ] g₂`. -/
theorem isMuEquiv_iff_ae_eq {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    IsMuEquiv μ g₁ g₂ ↔ g₁ =ᵐ[μ] g₂ := by
  rw [isMuEquiv_def, Filter.EventuallyEq, ae_iff]
  have hmeas : MeasurableSet {x : Fin n → ℝ | g₁ x = g₂ x} :=
    measurableSet_eq_fun hg₁ hg₂
  have hcompl : {x : Fin n → ℝ | ¬ g₁ x = g₂ x} = {x : Fin n → ℝ | g₁ x = g₂ x}ᶜ := rfl
  rw [hcompl, measure_compl hmeas (measure_ne_top μ _), measure_univ]
  constructor
  · intro h
    rw [h, tsub_self]
  · intro h
    have hle : μ {x : Fin n → ℝ | g₁ x = g₂ x} ≤ 1 := by
      simpa [measure_univ] using
        measure_mono (μ := μ) (Set.subset_univ {x : Fin n → ℝ | g₁ x = g₂ x})
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp h)

/-- For any probability measure `μ` on `(ℝ^n, B^n)`, the Definition 2.7 metric `rhoMu μ g₁ g₂`
coincides identically with `(MeasureTheory.kyFanEDist μ g₁ g₂).toReal`. -/
theorem rhoMu_eq_kyFanEDist_toReal {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (g₁ g₂ : (Fin n → ℝ) → ℝ) :
    rhoMu μ g₁ g₂ = (kyFanEDist μ g₁ g₂).toReal := by
  rw [rhoMu_def]
  set S : Set ℝ :=
    {ε : ℝ | 0 < ε ∧ μ {x : Fin n → ℝ | ε < |g₁ x - g₂ x|} < ENNReal.ofReal ε}
  set d : ℝ := (kyFanEDist μ g₁ g₂).toReal
  have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
  have hne_top : kyFanEDist μ g₁ g₂ ≠ ∞ := kyFanEDist_ne_top μ g₁ g₂
  have hd_ofReal : ENNReal.ofReal d = kyFanEDist μ g₁ g₂ := ENNReal.ofReal_toReal hne_top
  have hS_nonempty : S.Nonempty := by
    refine ⟨2, by norm_num, ?_⟩
    have hle : μ {x : Fin n → ℝ | (2 : ℝ) < |g₁ x - g₂ x|} ≤ 1 := by
      simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ _)
    exact lt_of_le_of_lt hle (by rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]; exact
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hS_bdd : BddBelow S := ⟨0, fun ε hε ↦ hε.1.le⟩
  have hle_sInf : d ≤ sInf S := by
    refine le_csInf hS_nonempty fun ε hε ↦ ?_
    have hky_le : kyFanEDist μ g₁ g₂ ≤ ENNReal.ofReal ε := by
      rw [kyFanEDist_le_iff]
      have hset : {x : Fin n → ℝ | ENNReal.ofReal ε < edist (g₁ x) (g₂ x)} =
          {x : Fin n → ℝ | ε < |g₁ x - g₂ x|} := by
        ext x
        simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
        exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.1.le).mp h,
          fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hε.1.trans h)).mpr h⟩
      rw [hset]
      exact hε.2.le
    rw [← hd_ofReal] at hky_le
    exact (ENNReal.ofReal_le_ofReal_iff hε.1.le).mp hky_le
  have hsInf_le : sInf S ≤ d := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem : d + δ ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hsub : {x : Fin n → ℝ | d + δ < |g₁ x - g₂ x|} ⊆
          {x : Fin n → ℝ | kyFanEDist μ g₁ g₂ < edist (g₁ x) (g₂ x)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← hd_ofReal, edist_dist, Real.dist_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      calc μ {x : Fin n → ℝ | d + δ < |g₁ x - g₂ x|}
          ≤ μ {x : Fin n → ℝ | kyFanEDist μ g₁ g₂ < edist (g₁ x) (g₂ x)} := measure_mono hsub
        _ ≤ kyFanEDist μ g₁ g₂ := measure_edist_gt_le_kyFanEDist μ g₁ g₂
        _ = ENNReal.ofReal d := hd_ofReal.symm
        _ < ENNReal.ofReal (d + δ) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact csInf_le hS_bdd hmem
  exact le_antisymm hsInf_le hle_sInf

/-- `main.tex:167`: if `g₁` and `g₂` are `μ`-equivalent, then `ρ_μ(g₁, g₂) = 0`. -/
theorem rhoMu_eq_zero_of_isMuEquiv {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (heq : IsMuEquiv μ g₁ g₂) :
    rhoMu μ g₁ g₂ = 0 := by
  rw [rhoMu_eq_kyFanEDist_toReal]
  have hae : g₁ =ᵐ[μ] g₂ := (isMuEquiv_iff_ae_eq μ hg₁ hg₂).mp heq
  rw [kyFanEDist_eq_zero_iff_ae_eq.mpr hae, ENNReal.toReal_zero]

/-- Characterization: for measurable `g₁, g₂` on a probability space, `ρ_μ(g₁, g₂) = 0` iff
`g₁` and `g₂` are `μ`-equivalent. -/
theorem rhoMu_eq_zero_iff_isMuEquiv {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    rhoMu μ g₁ g₂ = 0 ↔ IsMuEquiv μ g₁ g₂ := by
  rw [rhoMu_eq_kyFanEDist_toReal, isMuEquiv_iff_ae_eq μ hg₁ hg₂,
    ENNReal.toReal_eq_zero_iff]
  have hne : kyFanEDist μ g₁ g₂ ≠ ∞ := kyFanEDist_ne_top μ g₁ g₂
  rw [kyFanEDist_eq_zero_iff_ae_eq]
  simp [hne]

end KyFanBridge

/-! ### Theorem 2.8 and Corollary 2.9 (`main.tex:169–177`) -/

section HornikTheorems

/-- Compact uniform density for any `[a, b]`-valued activation function (`a < b`). -/
theorem theorem_ffnn_compact_general {n : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) :
    IsUniformlyDenseOnCompacts (SingleHiddenClass n σ) := by
  rw [isUniformlyDenseOnCompacts_def]
  intro K hK ε hε g hg
  have hg_cont : Continuous g := (mem_continuousFunClass_iff).mp hg
  have hsq : NeuralNetwork.IsSquashingOn a b σ :=
    (isActivationFunction_iff_isSquashingOn hab σ).mp hσ
  obtain ⟨N, W₁, b₁, w₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerZeroBias_squashing_approx_compact
      hsq hK hg_cont.continuousOn (half_pos hε)
  let u : (Fin n → ℝ) → ℝ :=
    fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ z 0
  have hu_mem : u ∈ SingleHiddenClass n σ :=
    mem_singleHiddenClass_iff_ann.mpr ⟨N, W₁, -b₁, w₂, fun z ↦ by rw [neg_neg]⟩
  refine ⟨u, hu_mem, ?_, fun x hx ↦ (happrox x hx).trans (half_lt_self hε)⟩
  rw [compactSupDist_def]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [hε]
  · have hsup : sSup ((fun x ↦ |u x - g x|) '' K) ≤ ε / 2 := by
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (happrox x hx).le
    linarith

/-- Measure-metric (`ρ_μ`) density for any `[a, b]`-valued activation function (`a < b`). -/
theorem theorem_ffnn_measure_general {n : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    IsRhoMuDense μ (SingleHiddenClass n σ) := by
  rw [isRhoMuDense_def]
  intro ε hε g hg
  have hg_meas : Measurable g := (mem_measurableFunClass_iff).mp hg
  have hsq : NeuralNetwork.IsSquashingOn a b σ :=
    (isActivationFunction_iff_isSquashingOn hab σ).mp hσ
  obtain ⟨N, W₁, b₁, w₂, hky⟩ :=
    NeuralNetwork.exists_singleHiddenLayerZeroBias_squashing_kyFanEDist_lt hsq μ hg_meas hε
  let u : (Fin n → ℝ) → ℝ :=
    fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realize σ z 0
  have hu_mem : u ∈ SingleHiddenClass n σ :=
    mem_singleHiddenClass_iff_ann.mpr ⟨N, W₁, -b₁, w₂, fun z ↦ by rw [neg_neg]⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [rhoMu_eq_kyFanEDist_toReal]
  have hlt := (ENNReal.toReal_lt_toReal (kyFanEDist_ne_top μ u g) ENNReal.ofReal_ne_top).mpr hky
  rwa [ENNReal.toReal_ofReal hε.le] at hlt

/-- **Theorem 2.8 (`main.tex:169–172`)**: for any `[0, 1]`-valued
activation function `σ`, any dimension `n`, and any probability measure `μ` on `(ℝ^n, B^n)`,
`Σ^n(σ)` is uniformly dense on compact domains in `C^n` and `ρ_μ`-dense in `M^n`. -/
theorem theorem_ffnn {n : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitActivationFunction σ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    IsUniformlyDenseOnCompacts (SingleHiddenClass n σ) ∧
      IsRhoMuDense μ (SingleHiddenClass n σ) := by
  have hσ' : IsActivationFunction 0 1 σ := (isUnitActivationFunction_def σ).mp hσ
  exact ⟨theorem_ffnn_compact_general zero_lt_one hσ',
    theorem_ffnn_measure_general zero_lt_one hσ' μ⟩

/-- Vector-valued compact uniform density for any `[a, b]`-valued activation function (`a < b`). -/
theorem corollary_ffnn_compact_general {m n : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) :
    IsUniformlyDenseOnCompactsVec (SingleHiddenVecClass m n σ) := by
  rw [isUniformlyDenseOnCompactsVec_def]
  intro K hK ε hε g hg
  have hg_cont : Continuous g := (mem_continuousVecFunClass_iff).mp hg
  have hsq : NeuralNetwork.IsSquashingOn a b σ :=
    (isActivationFunction_iff_isSquashingOn hab σ).mp hσ
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_squashing_approx_compact
      hsq hK hg_cont.continuousOn (half_pos hε)
  let u : (Fin m → ℝ) → (Fin n → ℝ) :=
    fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z
  have hu_mem : u ∈ SingleHiddenVecClass m n σ :=
    mem_singleHiddenVecClass_iff_ann.mpr ⟨N, W₁, -b₁, W₂, fun z ↦ by rw [neg_neg]⟩
  have hu_pt : ∀ x ∈ K, dist (u x) (g x) ≤ ε / 2 := fun x hx ↦ by
    rw [dist_pi_le_iff (half_pos hε).le]
    intro j
    rw [Real.dist_eq]
    exact (happrox x hx j).le
  refine ⟨u, hu_mem, ?_, fun x hx ↦ (hu_pt x hx).trans_lt (half_lt_self hε)⟩
  rw [compactSupDistVec_def]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [hε]
  · have hsup : sSup ((fun x ↦ dist (u x) (g x)) '' K) ≤ ε / 2 := by
      refine csSup_le (hKne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hu_pt x hx
    linarith

/-- Vector-valued measure-metric (`ρ_μ^n`) density for any `[a, b]`-valued activation function
(`a < b`). -/
theorem corollary_ffnn_measure_general {m n : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] :
    IsRhoMuVecDense μ (SingleHiddenVecClass m n σ) := by
  rw [isRhoMuVecDense_def]
  intro ε hε g hg
  have hg_meas : Measurable g := (mem_measurableVecFunClass_iff).mp hg
  have hsq : NeuralNetwork.IsSquashingOn a b σ :=
    (isActivationFunction_iff_isSquashingOn hab σ).mp hσ
  obtain ⟨N, W₁, b₁, W₂, hky⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_squashing_sum_kyFanEDist_lt hsq μ hg_meas hε
  let u : (Fin m → ℝ) → (Fin n → ℝ) :=
    fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z
  have hu_mem : u ∈ SingleHiddenVecClass m n σ :=
    mem_singleHiddenVecClass_iff_ann.mpr ⟨N, W₁, -b₁, W₂, fun z ↦ by rw [neg_neg]⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [rhoMuVec_def]
  have hsum_eq :
      ∑ l : Fin n, rhoMu μ (fun x ↦ u x l) (fun x ↦ g x l) =
        (∑ l : Fin n, kyFanEDist μ (fun x ↦ u x l) (fun x ↦ g x l)).toReal := by
    rw [ENNReal.toReal_sum (fun l _ ↦ kyFanEDist_ne_top μ _ _)]
    refine Finset.sum_congr rfl fun l _ ↦ rhoMu_eq_kyFanEDist_toReal μ _ _
  rw [hsum_eq]
  have hsum_ne_top :
      ∑ l : Fin n, kyFanEDist μ (fun x ↦ u x l) (fun x ↦ g x l) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun l _ ↦ kyFanEDist_ne_top μ _ _
  have hlt := (ENNReal.toReal_lt_toReal hsum_ne_top ENNReal.ofReal_ne_top).mpr hky
  rwa [ENNReal.toReal_ofReal hε.le] at hlt

/-- **Corollary 2.9 (`main.tex:174–177`)**: Theorem 2.8
extends to vector-valued functions `C^{m, n}` and `M^{m, n}` via `Σ^{m, n}(σ)`, with the measure
metric replaced by `ρ_μ^n(f, g) = ∑_{l=1}^n ρ_μ(f_l, g_l)`. -/
theorem corollary_ffnn {m n : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitActivationFunction σ)
    (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] :
    IsUniformlyDenseOnCompactsVec (SingleHiddenVecClass m n σ) ∧
      IsRhoMuVecDense μ (SingleHiddenVecClass m n σ) := by
  have hσ' : IsActivationFunction 0 1 σ := (isUnitActivationFunction_def σ).mp hσ
  exact ⟨corollary_ffnn_compact_general zero_lt_one hσ',
    corollary_ffnn_measure_general zero_lt_one hσ' μ⟩

end HornikTheorems

end Papers.arxiv_2502_04518

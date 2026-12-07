module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.CosetMonogamyGame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Strategies and Achievable Winning-Probability Lower Bounds

This module constructs concrete strategies for the $(n, k)$ Quantum Coset Monogamy Game and
establishes explicit lower bounds on achievable winning probabilities:

1. **Trivial depolarizing strategy (`trivialStrategy`)**:
   - On $\mathcal{H}_B = \mathbb{C}, \mathcal{H}_C = \mathbb{C}$, Alice's channel replaces the input
     state with $\mathrm{Id}_{\mathbb{C} \otimes \mathbb{C}}$ and Bob and Charlie output fixed
     coset representatives, achieving $p_{\mathrm{win}} = 2^{-n}$ for all $k \le n$
     (`cosetGameWinProb_trivialStrategy`).
2. **Computational-basis strategy (`compBasisStrategy`)**:
   - Alice sends the $n$-qubit coset state intact to Bob
     ($\mathcal{H}_B = (\mathbb{C}^2)^{\otimes n}, \mathcal{H}_C = \mathbb{C}$), Bob measures in
     the computational basis and outputs the coset containing his outcome, and Charlie outputs a
     fixed dual coset representative, achieving $p_{\mathrm{win}} = 2^{-k}$ for all $k \le n$
     (`cosetGameWinProb_compBasisStrategy`).

## Main declarations

- `Papers.arxiv_2501_17736.trivialStrategy`,
  `Papers.arxiv_2501_17736.cosetGameWinProb_trivialStrategy`: trivial strategy achieving
  $2^{-n}$.
- `Papers.arxiv_2501_17736.compBasisStrategy`,
  `Papers.arxiv_2501_17736.cosetGameWinProb_compBasisStrategy`: computational-basis strategy
  achieving $2^{-k}$.

## Source correspondence

- `Allerton2025.tex`:
  - Section 3 & Section 6 ($R = 1/2$ lower bound $2^{-n/2}$):
    `trivialStrategy`, `cosetGameWinProb_trivialStrategy`, `compBasisStrategy`,
    `cosetGameWinProb_compBasisStrategy`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

section ConcreteStrategies

private noncomputable def partialTraceRight (R H₁ : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) : R →L[ℂ] R :=
  let b := stdOrthonormalBasis ℂ R
  let e₁ := stdOrthonormalBasis ℂ H₁
  ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
    (∑ q : Fin (Module.finrank ℂ H₁), ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ) •
      InnerProductSpace.rankOne ℂ (b i) (b j)

private lemma isPositive_partialTraceRight (R H₁ : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    {σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)} (hσ : 0 ≤ σ) :
    0 ≤ partialTraceRight R H₁ σ := by
  let b := stdOrthonormalBasis ℂ R
  let e₁ := stdOrthonormalBasis ℂ H₁
  have hinner_eq : ∀ x : R,
      ⟪partialTraceRight R H₁ σ x, x⟫_ℂ =
        ∑ q : Fin (Module.finrank ℂ H₁), ⟪σ (x ⊗ₜ[ℂ] e₁ q), x ⊗ₜ[ℂ] e₁ q⟫_ℂ := by
    intro x
    have hx : x = ∑ i : Fin (Module.finrank ℂ R), ⟪b i, x⟫_ℂ • b i := by
      conv_lhs => rw [← b.sum_repr x]
      simp_rw [b.repr_apply_apply]
    have hinner0 :
        ⟪x, partialTraceRight R H₁ σ x⟫_ℂ =
          ∑ q : Fin (Module.finrank ℂ H₁), ⟪x ⊗ₜ[ℂ] e₁ q, σ (x ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
      dsimp only [partialTraceRight]
      simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum,
        inner_smul_right]
      have hL :
          (∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
            (∑ q : Fin (Module.finrank ℂ H₁), ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ) *
              (⟪b j, x⟫_ℂ * ⟪x, b i⟫_ℂ)) =
            ∑ q : Fin (Module.finrank ℂ H₁),
              ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
                starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b j, x⟫_ℂ *
                  ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
        calc
          (∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
            (∑ q : Fin (Module.finrank ℂ H₁), ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ) *
              (⟪b j, x⟫_ℂ * ⟪x, b i⟫_ℂ))
              = ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
                  ∑ q : Fin (Module.finrank ℂ H₁),
                    starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b j, x⟫_ℂ *
                      ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  rw [inner_conj_symm x (b i)]
                  ring
          _ = ∑ i : Fin (Module.finrank ℂ R), ∑ q : Fin (Module.finrank ℂ H₁),
                ∑ j : Fin (Module.finrank ℂ R),
                  starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b j, x⟫_ℂ *
                    ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ q : Fin (Module.finrank ℂ H₁), ∑ i : Fin (Module.finrank ℂ R),
                ∑ j : Fin (Module.finrank ℂ R),
                  starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b j, x⟫_ℂ *
                    ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ :=
                Finset.sum_comm
      have hR :
          (∑ q : Fin (Module.finrank ℂ H₁), ⟪x ⊗ₜ[ℂ] e₁ q, σ (x ⊗ₜ[ℂ] e₁ q)⟫_ℂ) =
            ∑ q : Fin (Module.finrank ℂ H₁),
              ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
                starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b j, x⟫_ℂ *
                  ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq0 :
            ⟪x ⊗ₜ[ℂ] e₁ q, σ (x ⊗ₜ[ℂ] e₁ q)⟫_ℂ =
              ∑ x_1 : Fin (Module.finrank ℂ R),
                ⟪b x_1, x⟫_ℂ *
                  ∑ x_2 : Fin (Module.finrank ℂ R),
                    starRingEnd ℂ ⟪b x_2, x⟫_ℂ *
                      ⟪b x_2 ⊗ₜ[ℂ] e₁ q, σ (b x_1 ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
          conv_lhs =>
            rw [hx]
            simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul,
              sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        rw [hq0]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      exact hL.trans hR.symm
    calc
      ⟪partialTraceRight R H₁ σ x, x⟫_ℂ
          = starRingEnd ℂ ⟪x, partialTraceRight R H₁ σ x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (∑ q : Fin (Module.finrank ℂ H₁), ⟪x ⊗ₜ[ℂ] e₁ q, σ (x ⊗ₜ[ℂ] e₁ q)⟫_ℂ) :=
          congrArg (starRingEnd ℂ) hinner0
      _ = ∑ q : Fin (Module.finrank ℂ H₁), ⟪σ (x ⊗ₜ[ℂ] e₁ q), x ⊗ₜ[ℂ] e₁ q⟫_ℂ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ inner_conj_symm _ _
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [hinner_eq x]
  have hσ_pos := (ContinuousLinearMap.isPositive_iff_complex σ).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ)
  refine ⟨?_, ?_⟩
  · rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (hσ_pos (x ⊗ₜ[ℂ] e₁ q)).1
  · rw [map_sum]
    exact Finset.sum_nonneg fun q _ ↦ (hσ_pos (x ⊗ₜ[ℂ] e₁ q)).2

private lemma sum_mapL_left {A B ι : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (s : Finset ι) (f : ι → (A →L[ℂ] A))
    (T : B →L[ℂ] B) :
    TensorProduct.mapL (∑ i ∈ s, f i) T = ∑ i ∈ s, TensorProduct.mapL (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

private lemma sum_conj_clm {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : E →L[ℂ] F) (V : F →L[ℂ] E)
    (s : Finset ι) (f : ι → (E →L[ℂ] E)) :
    U ∘L (∑ i ∈ s, f i) ∘L V = ∑ i ∈ s, U ∘L f i ∘L V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ih]

private lemma sum_tensorIdLeft {H₁ H₂ ι R : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (s : Finset ι)
    (f : ι → ((R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁))) :
    tensorIdLeft Φ R (∑ i ∈ s, f i) = ∑ i ∈ s, tensorIdLeft Φ R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := tensorIdLeft_smul Φ R 0 0
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorIdLeft_add, ih]

/-- A trivial strategy on $\mathcal{H}_B = \mathbb{C}, \mathcal{H}_C = \mathbb{C}$ that replaces
Alice's state with $\mathrm{Id}_{\mathbb{C} \otimes \mathbb{C}}$ and always outputs fixed coset
representatives $(x_0, z_0)$, achieving winning probability $2^{-n}$ for all $k \le n$. -/
noncomputable def trivialStrategy (n k : ℕ) : CosetMonogamyStrategy ℂ ℂ n k :=
  let Φ0 : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] ((ℂ ⊗[ℂ] ℂ) →L[ℂ] (ℂ ⊗[ℂ] ℂ)) :=
    { toFun := fun σ ↦ (LinearMap.trace ℂ (QubitVec n) σ.toLinearMap) •
        ContinuousLinearMap.id ℂ (ℂ ⊗[ℂ] ℂ)
      map_add' := fun σ₁ σ₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun c σ ↦ by simp [map_smul, smul_smul] }
  let B0 : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ) := fun W x ↦
    if x = Classical.choose (isCosetRepSet_cosetReps W.submodule).nonempty then
      ContinuousLinearMap.id ℂ ℂ
    else 0
  let C0 : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ) := fun W z ↦
    if z = Classical.choose (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty then
      ContinuousLinearMap.id ℂ ℂ
    else 0
  { Φ := Φ0
    isChannel := by
      refine ⟨fun σ ↦ ?_, fun R _ _ _ σ hσ ↦ ?_⟩
      · change LinearMap.trace ℂ (ℂ ⊗[ℂ] ℂ)
          ((LinearMap.trace ℂ (QubitVec n) σ.toLinearMap) •
            ContinuousLinearMap.id ℂ (ℂ ⊗[ℂ] ℂ)).toLinearMap = _
        rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
        have hid_trace :
            LinearMap.trace ℂ (ℂ ⊗[ℂ] ℂ) (ContinuousLinearMap.id ℂ (ℂ ⊗[ℂ] ℂ)).toLinearMap =
              1 := by
          rw [← TensorProduct.mapL_id_id, trace_mapL]
          simp
        rw [hid_trace, mul_one]
      · let _ := FiniteDimensional.completeSpace ℂ (ℂ ⊗[ℂ] ℂ)
        have htensor_eq :
            tensorIdLeft Φ0 R σ =
              TensorProduct.mapL (partialTraceRight R (QubitVec n) σ)
                (ContinuousLinearMap.id ℂ (ℂ ⊗[ℂ] ℂ)) := by
          rw [tensorIdLeft_def]
          dsimp only [partialTraceRight]
          let b := stdOrthonormalBasis ℂ R
          let e₁ := stdOrthonormalBasis ℂ (QubitVec n)
          have hbe : ∀ i j,
              LinearMap.trace ℂ (QubitVec n) (blockEntry b σ i j).toLinearMap =
                ∑ q : Fin (Module.finrank ℂ (QubitVec n)),
                  ⟪b i ⊗ₜ[ℂ] e₁ q, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := fun i j ↦ by
            rw [LinearMap.trace_eq_sum_inner _ e₁]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            exact blockEntry_inner b σ i j (e₁ q) (e₁ q)
          rw [sum_mapL_left]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_mapL_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [Φ0]
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, hbe i j]
        rw [htensor_eq]
        exact isPositive_mapL (isPositive_partialTraceRight R (QubitVec n) hσ)
          (ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id (ℂ ⊗[ℂ] ℂ))))
    B := B0
    isPOVM_B := fun W ↦ by
      classical
      let x0 := Classical.choose (isCosetRepSet_cosetReps W.submodule).nonempty
      have hx0 : x0 ∈ cosetReps W.submodule :=
        Classical.choose_spec (isCosetRepSet_cosetReps W.submodule).nonempty
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · dsimp only [B0]
        split_ifs
        · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id ℂ))
        · exact le_rfl
      · dsimp only [B0]
        rw [Finset.sum_eq_single x0]
        · exact ite_eq_left rfl
        · intro x _ hx
          exact ite_eq_right hx
        · intro hmem
          exact False.elim (hmem hx0)
    C := C0
    isPOVM_C := fun W ↦ by
      classical
      let z0 := Classical.choose (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
      have hz0 : z0 ∈ cosetReps (dualSubmodule W.submodule) :=
        Classical.choose_spec (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
      refine ⟨fun z _ ↦ ?_, ?_⟩
      · dsimp only [C0]
        split_ifs
        · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id ℂ))
        · exact le_rfl
      · dsimp only [C0]
        rw [Finset.sum_eq_single z0]
        · exact ite_eq_left rfl
        · intro z _ hz
          exact ite_eq_right hz
        · intro hmem
          exact False.elim (hmem hz0) }

/-- The trivial strategy achieves winning probability $2^{-n}$ for all $k \le n$. -/
theorem cosetGameWinProb_trivialStrategy {n k : ℕ} (hkn : k ≤ n) :
    cosetGameWinProb (trivialStrategy n k) = ((2 : ℝ)⁻¹) ^ n := by
  classical
  rw [cosetGameWinProb_def]
  have hq_pos : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have hW : ∀ W : BinSubspace n k,
      (∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (ℂ ⊗[ℂ] ℂ)
            (TensorProduct.mapL ((trivialStrategy n k).B W x) ((trivialStrategy n k).C W z) ∘L
              (trivialStrategy n k).Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re) = 1 := by
    intro W
    let x0 := Classical.choose (isCosetRepSet_cosetReps W.submodule).nonempty
    have hx0 : x0 ∈ cosetReps W.submodule :=
      Classical.choose_spec (isCosetRepSet_cosetReps W.submodule).nonempty
    let z0 := Classical.choose (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
    have hz0 : z0 ∈ cosetReps (dualSubmodule W.submodule) :=
      Classical.choose_spec (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
    rw [Finset.sum_eq_single x0, Finset.sum_eq_single z0]
    · have hB0 : (trivialStrategy n k).B W x0 = ContinuousLinearMap.id ℂ ℂ := ite_eq_left rfl
      have hC0 : (trivialStrategy n k).C W z0 = ContinuousLinearMap.id ℂ ℂ := ite_eq_left rfl
      rw [hB0, hC0, TensorProduct.mapL_id_id, ContinuousLinearMap.id_comp]
      change (LinearMap.trace ℂ (ℂ ⊗[ℂ] ℂ)
        ((LinearMap.trace ℂ (QubitVec n)
          (InnerProductSpace.rankOne ℂ (cosetState W x0 z0) (cosetState W x0 z0)).toLinearMap) •
          ContinuousLinearMap.id ℂ (ℂ ⊗[ℂ] ℂ)).toLinearMap).re = 1
      rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, norm_cosetState,
        ContinuousLinearMap.toLinearMap_smul, map_smul, ← TensorProduct.mapL_id_id, trace_mapL]
      simp
    · intro z _ hz
      have hCz : (trivialStrategy n k).C W z = 0 := ite_eq_right hz
      rw [hCz, TensorProduct.mapL_zero_right, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.toLinearMap_zero, map_zero, Complex.zero_re]
    · intro hmem
      exact False.elim (hmem hz0)
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hBx : (trivialStrategy n k).B W x = 0 := ite_eq_right hx
      rw [hBx, TensorProduct.mapL_zero_left, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.toLinearMap_zero, map_zero, Complex.zero_re]
    · intro hmem
      exact False.elim (hmem hx0)
  simp_rw [hW]
  rw [Finset.sum_const, Finset.card_univ, card_binSubspace, nsmul_eq_mul, mul_one,
    mul_assoc, mul_comm (((2 ^ n : ℕ) : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul,
    Nat.cast_pow, Nat.cast_ofNat, inv_pow]

/-- Computational-basis strategy for the $(n, k)$ Coset Monogamy Game achieving winning
probability $2^{-k}$: Alice sends the coset state unchanged over the identity channel to Bob
($\mathcal{H}_B = (\mathbb{C}^2)^{\otimes n}, \mathcal{H}_C = \mathbb{C}$), Bob measures in the
computational basis and outputs the coset containing his outcome, and Charlie outputs a fixed
dual coset representative. -/
noncomputable def compBasisStrategy (n k : ℕ) :
    CosetMonogamyStrategy (QubitVec n) ℂ n k :=
  let Φ0 : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ]
      ((QubitVec n ⊗[ℂ] ℂ) →L[ℂ] (QubitVec n ⊗[ℂ] ℂ)) :=
    { toFun := fun σ ↦ TensorProduct.mapL σ (ContinuousLinearMap.id ℂ ℂ)
      map_add' := fun σ₁ σ₂ ↦ TensorProduct.mapL_add_left σ₁ σ₂ _
      map_smul' := fun c σ ↦ TensorProduct.mapL_smul_left c σ _ }
  let z0 : BinSubspace n k → (Fin n → ZMod 2) := fun W ↦
    Classical.choose (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
  let B0 : BinSubspace n k → (Fin n → ZMod 2) → (QubitVec n →L[ℂ] QubitVec n) :=
    fun W x ↦ ∑ u : W.submodule,
      InnerProductSpace.rankOne ℂ (compKet (x + u.1)) (compKet (x + u.1))
  let C0 : BinSubspace n k → (Fin n → ZMod 2) → (ℂ →L[ℂ] ℂ) := fun W z ↦
    if z = z0 W then ContinuousLinearMap.id ℂ ℂ else 0
  { Φ := Φ0
    isChannel := by
      refine ⟨fun σ ↦ ?_, fun R _ _ _ σ hσ ↦ ?_⟩
      · change LinearMap.trace ℂ (QubitVec n ⊗[ℂ] ℂ)
          (TensorProduct.mapL σ (ContinuousLinearMap.id ℂ ℂ)).toLinearMap = _
        rw [trace_mapL]
        simp
      · let _ := FiniteDimensional.completeSpace ℂ R
        let _ := FiniteDimensional.completeSpace ℂ (QubitVec n)
        let _ := FiniteDimensional.completeSpace ℂ (R ⊗[ℂ] QubitVec n)
        let _ := FiniteDimensional.completeSpace ℂ (QubitVec n ⊗[ℂ] ℂ)
        let _ := FiniteDimensional.completeSpace ℂ (R ⊗[ℂ] (QubitVec n ⊗[ℂ] ℂ))
        let f1 : QubitVec n →ₗ[ℂ] (QubitVec n ⊗[ℂ] ℂ) :=
          { toFun := fun q ↦ q ⊗ₜ[ℂ] (1 : ℂ)
            map_add' := fun q₁ q₂ ↦ TensorProduct.add_tmul q₁ q₂ 1
            map_smul' := fun c q ↦ by
              rw [RingHom.id_apply, TensorProduct.smul_tmul'] }
        let Llin : (R ⊗[ℂ] QubitVec n) →ₗ[ℂ] (R ⊗[ℂ] (QubitVec n ⊗[ℂ] ℂ)) :=
          LinearMap.lTensor R f1
        have hL_inner : ∀ v₁ v₂ : R ⊗[ℂ] QubitVec n, ⟪Llin v₁, Llin v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ := by
          intro v₁ v₂
          induction v₁ using TensorProduct.inductionOn with
          | tmul r₁ q₁ =>
            induction v₂ using TensorProduct.inductionOn with
            | tmul r₂ q₂ =>
              simp only [Llin, f1, LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
                TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K, norm_one]
              simp
            | add w₁ w₂ hw₁ hw₂ =>
              simp only [map_add, inner_add_right] at hw₁ hw₂ ⊢
              rw [hw₁, hw₂]
          | add u₁ u₂ hu₁ hu₂ =>
            simp only [map_add, inner_add_left] at hu₁ hu₂ ⊢
            rw [hu₁, hu₂]
        let L : (R ⊗[ℂ] QubitVec n) →ₗᵢ[ℂ] (R ⊗[ℂ] (QubitVec n ⊗[ℂ] ℂ)) :=
          Llin.isometryOfInner hL_inner
        have hL_apply : ∀ (r : R) (q : QubitVec n),
            L (r ⊗ₜ[ℂ] q) = r ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] (1 : ℂ)) :=
          fun _ _ ↦ rfl
        have hL_adj : ∀ (r : R) (q : QubitVec n) (c : ℂ),
            L.toContinuousLinearMap.adjoint (r ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] c)) = c • (r ⊗ₜ[ℂ] q) := by
          intro r q c
          refine ext_inner_left ℂ fun w ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right]
          induction w using TensorProduct.inductionOn with
          | tmul r' q' =>
            simp only [LinearIsometry.coe_toContinuousLinearMap, hL_apply,
              TensorProduct.inner_tmul, inner_smul_right, RCLike.inner_apply, map_one, mul_one]
            ring
          | add w₁ w₂ hw₁ hw₂ =>
            simp only [map_add, inner_add_left] at hw₁ hw₂ ⊢
            rw [hw₁, hw₂]
        have hstep : ∀ (A : R →L[ℂ] R) (B_op : QubitVec n →L[ℂ] QubitVec n),
            tensorIdLeft Φ0 R (TensorProduct.mapL A B_op) =
              L.toContinuousLinearMap ∘L TensorProduct.mapL A B_op ∘L
                L.toContinuousLinearMap.adjoint := by
          intro A B_op
          rw [tensorIdLeft_mapL]
          ext v
          induction v using TensorProduct.inductionOn with
          | tmul r qc =>
            induction qc using TensorProduct.inductionOn with
            | tmul q c =>
              simp only [Φ0, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.mapL_tmul,
                ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hL_adj, map_smul,
                LinearIsometry.coe_toContinuousLinearMap, hL_apply, TensorProduct.smul_tmul,
                TensorProduct.smul_tmul']
              simp
            | add qc₁ qc₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
              rw [h₁, h₂]
          | add v₁ v₂ h₁ h₂ =>
            simp only [map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
        let b := stdOrthonormalBasis ℂ R
        have hσ_decomp := eq_sum_mapL_blockEntry b σ
        have htensor_eq :
            tensorIdLeft Φ0 R σ =
              L.toContinuousLinearMap ∘L σ ∘L L.toContinuousLinearMap.adjoint := by
          conv_lhs => rw [hσ_decomp]
          conv_rhs => rw [hσ_decomp]
          rw [sum_tensorIdLeft, sum_conj_clm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_tensorIdLeft, sum_conj_clm]
          refine Finset.sum_congr rfl fun j _ ↦ hstep _ _
        rw [htensor_eq, ContinuousLinearMap.nonneg_iff_isPositive]
        exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ).conj_adjoint L.toContinuousLinearMap
    B := B0
    isPOVM_B := fun W ↦ by
      classical
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (ContinuousLinearMap.isPositive_sum Finset.univ fun u _ ↦
            InnerProductSpace.isPositive_rankOne_self _)
      · dsimp only [B0]
        rw [← sum_univ_eq_sum_cosetRepSet_sum_submodule (isCosetRepSet_cosetReps W.submodule)
          (fun y ↦ InnerProductSpace.rankOne ℂ (compKet y) (compKet y))]
        have hid := sum_rankOne_orthonormalBasis (compBasis n)
        simpa [compBasis_apply] using hid
    C := C0
    isPOVM_C := fun W ↦ by
      classical
      have hz0 : z0 W ∈ cosetReps (dualSubmodule W.submodule) :=
        Classical.choose_spec (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
      refine ⟨fun z _ ↦ ?_, ?_⟩
      · dsimp only [C0]
        split_ifs
        · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
            (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_id ℂ))
        · exact le_rfl
      · dsimp only [C0]
        rw [Finset.sum_eq_single (z0 W)]
        · exact ite_eq_left rfl
        · intro z _ hz
          exact ite_eq_right hz
        · intro hmem
          exact False.elim (hmem hz0) }

/-- The computational-basis strategy achieves winning probability $2^{-k}$ for all $k \le n$. -/
theorem cosetGameWinProb_compBasisStrategy {n k : ℕ} (hkn : k ≤ n) :
    cosetGameWinProb (compBasisStrategy n k) = ((2 : ℝ)⁻¹) ^ k := by
  classical
  rw [cosetGameWinProb_def]
  have hq_pos : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have hW : ∀ W : BinSubspace n k,
      (∑ x ∈ cosetReps W.submodule,
        ∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] ℂ)
            (TensorProduct.mapL ((compBasisStrategy n k).B W x) ((compBasisStrategy n k).C W z) ∘L
              (compBasisStrategy n k).Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re) =
        (2 ^ (n - k) : ℝ) := by
    intro W
    let z0 := Classical.choose (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
    have hz0 : z0 ∈ cosetReps (dualSubmodule W.submodule) :=
      Classical.choose_spec (isCosetRepSet_cosetReps (dualSubmodule W.submodule)).nonempty
    have hx_term : ∀ x : Fin n → ZMod 2,
        (∑ z ∈ cosetReps (dualSubmodule W.submodule),
          (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] ℂ)
            (TensorProduct.mapL ((compBasisStrategy n k).B W x) ((compBasisStrategy n k).C W z) ∘L
              (compBasisStrategy n k).Φ (InnerProductSpace.rankOne ℂ
                (cosetState W x z) (cosetState W x z))).toLinearMap).re) = 1 := by
      intro x
      rw [Finset.sum_eq_single z0]
      · have hC0 : (compBasisStrategy n k).C W z0 = ContinuousLinearMap.id ℂ ℂ := ite_eq_left rfl
        rw [hC0]
        change (LinearMap.trace ℂ (QubitVec n ⊗[ℂ] ℂ)
          (TensorProduct.mapL ((compBasisStrategy n k).B W x) (ContinuousLinearMap.id ℂ ℂ) ∘L
            TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (cosetState W x z0) (cosetState W x z0))
              (ContinuousLinearMap.id ℂ ℂ)).toLinearMap).re = 1
        rw [← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp, trace_mapL]
        have hid_tr : LinearMap.trace ℂ ℂ (ContinuousLinearMap.id ℂ ℂ).toLinearMap = 1 := by simp
        rw [hid_tr, mul_one]
        change (LinearMap.trace ℂ (QubitVec n)
          ((∑ u : W.submodule,
              InnerProductSpace.rankOne ℂ (compKet (x + u.1)) (compKet (x + u.1))) ∘L
            InnerProductSpace.rankOne ℂ (cosetState W x z0) (cosetState W x z0)).toLinearMap).re = 1
        have hsum_comp :
            ((∑ u : W.submodule,
                InnerProductSpace.rankOne ℂ (compKet (x + u.1)) (compKet (x + u.1))) ∘L
              InnerProductSpace.rankOne ℂ (cosetState W x z0) (cosetState W x z0)) =
              ∑ u : W.submodule,
                InnerProductSpace.rankOne ℂ (compKet (x + u.1)) (compKet (x + u.1)) ∘L
                  InnerProductSpace.rankOne ℂ (cosetState W x z0) (cosetState W x z0) := by
          ext ψ
          simp only [ContinuousLinearMap.comp_apply, sum_apply]
        rw [hsum_comp, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum]
        have hu_term : ∀ u : W.submodule,
            (LinearMap.trace ℂ (QubitVec n)
              (InnerProductSpace.rankOne ℂ (compKet (x + u.1)) (compKet (x + u.1)) ∘L
                InnerProductSpace.rankOne ℂ (cosetState W x z0)
                  (cosetState W x z0)).toLinearMap).re =
              ((2 ^ k : ℕ) : ℝ)⁻¹ := by
          intro u
          rw [trace_comp_rankOne, InnerProductSpace.rankOne_apply, inner_smul_right]
          have hcoeff :
              ⟪compKet (x + u.1), cosetState W x z0⟫_ℂ =
                (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1) := by
            rw [cosetState_def, inner_smul_right, inner_sum]
            simp only [inner_smul_right, inner_compKet]
            rw [Finset.sum_eq_single u]
            · simp
            · intro u' _ hu'
              rw [ite_eq_right (fun h ↦ hu' (Subtype.ext (add_left_cancel h.symm))), mul_zero]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ u))
          have hcoeff_conj :
              ⟪cosetState W x z0, compKet (x + u.1)⟫_ℂ =
                (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1) := by
            rw [← inner_conj_symm, hcoeff, map_mul, map_inv₀, Complex.conj_ofReal,
              starRingEnd_apply, star_bitPhase]
          rw [hcoeff, hcoeff_conj]
          have hprod :
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1)) *
                  ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1)) =
                ((((2 ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
            calc
              ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1)) *
                  ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z0 ⬝ᵥ u.1))
                  = ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) *
                      (bitPhase (z0 ⬝ᵥ u.1) * bitPhase (z0 ⬝ᵥ u.1)) := by ring
              _ = (((2 ^ k : ℝ)⁻¹ : ℝ) : ℂ) * 1 := by
                    rw [bitPhase_mul_self, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
                    congr 2
                    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
              _ = ((((2 ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
                    push_cast
                    ring
          rw [hprod, Complex.ofReal_re]
        simp_rw [hu_term]
        have hcardW : Fintype.card W.submodule = 2 ^ k := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, W.finrank_submodule]
        rw [Finset.sum_const, Finset.card_univ, hcardW, nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)]
      · intro z _ hz
        have hCz : (compBasisStrategy n k).C W z = 0 := ite_eq_right hz
        rw [hCz, TensorProduct.mapL_zero_right, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.toLinearMap_zero, map_zero, Complex.zero_re]
      · intro hmem
        exact False.elim (hmem hz0)
    simp_rw [hx_term]
    rw [Finset.sum_const, card_cosetReps, W.finrank_submodule, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  simp_rw [hW]
  rw [Finset.sum_const, Finset.card_univ, card_binSubspace, nsmul_eq_mul]
  have hcancel :
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          (((qBinom 2 n k : ℕ) : ℝ) * (2 ^ (n - k) : ℝ)) =
        (2 ^ (n - k) : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹) := by
    rw [mul_assoc (((qBinom 2 n k : ℕ) : ℝ)⁻¹), mul_comm ((2 ^ n : ℕ) : ℝ)⁻¹,
      ← mul_assoc (((qBinom 2 n k : ℕ) : ℝ)⁻¹),
      ← mul_assoc (((qBinom 2 n k : ℕ) : ℝ)⁻¹) ((qBinom 2 n k : ℕ) : ℝ),
      inv_mul_cancel₀ hq_pos.ne', one_mul, mul_comm]
  rw [hcancel]
  have hpow : (2 ^ (n - k) : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹) = ((2 : ℝ)⁻¹) ^ k := by
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    push_cast
    rw [hsplit, mul_inv, mul_comm (((2 : ℝ) ^ k)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, inv_pow]
  exact hpow

end ConcreteStrategies

end Papers.arxiv_2501_17736

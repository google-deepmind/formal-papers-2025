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

public import Papers.arxiv_2501_17736.ConcreteStrategies
public import Papers.arxiv_2501_17736.ProjectorNormBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Winning Probability, Hadamard–SWAP Duality, and Theorem 1

This module formalizes the optimal winning probability $p_{k, n}$, Hadamard–SWAP duality symmetry,
Theorem 1, and the $R = 1/2$ specialization of Sections 3, 4, and 6 of Schleppy and Soljanin
(`arXiv:2501.17736v2`, *Winning Rates of $(n,k)$ Quantum Coset Monogamy Games*):

1. **Optimal winning probability $p_{k, n}$ (`optCosetGameWinProb`)**:
   - Defines `achievableWinProbs n k` and `optCosetGameWinProb n k = sSup (achievableWinProbs n k)`,
     proving `cosetGameWinProb_le_optCosetGameWinProb`, explicit lower bounds
     $2^{-n} \le p_{k, n}$ (`inv_two_pow_le_optCosetGameWinProb`) and
     $2^{-k} \le p_{k, n}$ (`inv_two_pow_k_le_optCosetGameWinProb`), positivity
     (`optCosetGameWinProb_pos`), and the finite upper bound $p_{k, n} \le g(n, k)$
     (`optCosetGameWinProb_le_cosetWinBoundSum`).
2. **Hadamard–SWAP duality symmetry (`dualStrategy`, `optCosetGameWinProb_symm`)**:
   - Constructs the dual strategy on $(\mathcal{H}_C, \mathcal{H}_B)$ via $H^{\otimes n}$
     conjugation and register $\mathrm{SWAP}$, proving `cosetGameWinProb_dualStrategy` and
     $p_{n - k, n} = p_{k, n}$ (`optCosetGameWinProb_symm`).
3. **Theorem 1 (`cosetGame_winningRate_le`) and Section 6 $R = 1/2$ bounds**:
   - Proves $\omega(R) \le 2^{-\frac{1}{2} R^*}$ for all $R \in [0, 1]$
     (`cosetGame_winningRate_le`), and specializes to $2^{-k} \le p_{k, 2k} \le C \cdot 2^{-k/2}$
     (`optCosetGameWinProb_half_bounds`).

## Main declarations

- `Papers.arxiv_2501_17736.achievableWinProbs`,
  `Papers.arxiv_2501_17736.optCosetGameWinProb`,
  `Papers.arxiv_2501_17736.cosetGameWinProb_le_optCosetGameWinProb`: optimal winning probability
  $p_{k, n}$.
- `Papers.arxiv_2501_17736.dualStrategy`,
  `Papers.arxiv_2501_17736.cosetGameWinProb_dualStrategy`,
  `Papers.arxiv_2501_17736.optCosetGameWinProb_symm`: Hadamard–SWAP duality symmetry
  $p_{n - k, n} = p_{k, n}$.
- `Papers.arxiv_2501_17736.cosetGame_winningRate_le`: **Theorem 1** ($\omega(R) \le 2^{-R^*/2}$).
- `Papers.arxiv_2501_17736.optCosetGameWinProb_half_bounds`: Section 6 $R = 1/2$ bounds.

## Source correspondence

- `Allerton2025.tex`:
  - Section 3 (`\label{sec:def}`, Eq. (5) `\label{eq:2PGame}`): `achievableWinProbs`,
    `optCosetGameWinProb`, `cosetGameWinProb_le_optCosetGameWinProb`
  - Section 4 duality remark: `dualStrategy`, `cosetGameWinProb_dualStrategy`,
    `optCosetGameWinProb_symm`
  - Theorem 1: `cosetGame_winningRate_le`
  - Section 6 ($R = 1/2$ specialization): `optCosetGameWinProb_half_bounds`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder Papers.arxiv_2501_17736

namespace Papers.arxiv_2501_17736

section OptimalWinProbabilityAndDuality

/-- The set of achievable winning probabilities $p_{\mathrm{win}}(S)$ across all strategies $S$
for the $(n, k)$ Coset Monogamy Game. -/
def achievableWinProbs (n k : ℕ) : Set ℝ :=
  {p : ℝ | ∃ (H_B H_C : Type)
    (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : FiniteDimensional ℂ H_B)
    (_ : NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : FiniteDimensional ℂ H_C)
    (S : CosetMonogamyStrategy H_B H_C n k), cosetGameWinProb S = p}

theorem mem_achievableWinProbs_iff (n k : ℕ) (p : ℝ) :
    p ∈ achievableWinProbs n k ↔
      ∃ (H_B H_C : Type)
        (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : FiniteDimensional ℂ H_B)
        (_ : NormedAddCommGroup H_C) (_ : InnerProductSpace ℂ H_C) (_ : FiniteDimensional ℂ H_C)
        (S : CosetMonogamyStrategy H_B H_C n k), cosetGameWinProb S = p :=
  Iff.rfl

/-- The optimal winning probability $p_{k, n} = \sup p_{\mathrm{win}}$ for the $(n, k)$ Coset
Monogamy Game. -/
noncomputable def optCosetGameWinProb (n k : ℕ) : ℝ :=
  sSup (achievableWinProbs n k)

theorem optCosetGameWinProb_def (n k : ℕ) :
    optCosetGameWinProb n k = sSup (achievableWinProbs n k) :=
  rfl

private lemma symm_toCLM_eq_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) :
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint := by
  ext z
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (e.inner_map_eq_flip w z).symm

private lemma trace_conj_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ F
        (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap =
      LinearMap.trace ℂ E T.toLinearMap := by
  let b := stdOrthonormalBasis ℂ E
  let ob' := b.map e
  rw [LinearMap.trace_eq_sum_inner _ ob', LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ob', b.map_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  change ⟪e (b i), e (T (e.symm (e (b i))))⟫_ℂ = ⟪b i, T (b i)⟫_ℂ
  rw [LinearIsometryEquiv.symm_apply_apply, e.inner_map_map]

private lemma isPOVMOn_conj_isometry {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {s : Finset ι} {M : ι → (E →L[ℂ] E)} (hM : IsPOVMOn s M) :
    IsPOVMOn s (fun i ↦ e.toContinuousLinearEquiv.toContinuousLinearMap ∘L M i ∘L
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have he_adj := symm_toCLM_eq_adjoint e
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [he_adj, ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hM.1 i hi)).conj_adjoint
      e.toContinuousLinearEquiv.toContinuousLinearMap
  · have hsum :
        (∑ i ∈ s, e.toContinuousLinearEquiv.toContinuousLinearMap ∘L M i ∘L
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
          e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (∑ i ∈ s, M i) ∘L
            e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    rw [hsum, hM.2]
    ext v
    simp

private noncomputable def conjChannel {H₁ E F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (E →L[ℂ] E)) :
    (H₁ →L[ℂ] H₁) →ₗ[ℂ] (F →L[ℂ] F) where
  toFun σ := e.toContinuousLinearEquiv.toContinuousLinearMap ∘L Φ σ ∘L
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' σ₁ σ₂ := by
    rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' c σ := by
    rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply]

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

private lemma isQuantumChannel_conjChannel {H₁ E F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) {Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (E →L[ℂ] E)} (hΦ : IsQuantumChannel Φ) :
    IsQuantumChannel (conjChannel e Φ) := by
  have he_adj := symm_toCLM_eq_adjoint e
  refine ⟨fun σ ↦ (trace_conj_isometry e (Φ σ)).trans (hΦ.1 σ), fun R _ _ _ σ hσ ↦ ?_⟩
  let idR := ContinuousLinearMap.id ℂ R
  let U : (R ⊗[ℂ] E) →L[ℂ] (R ⊗[ℂ] F) :=
    TensorProduct.mapL idR e.toContinuousLinearEquiv.toContinuousLinearMap
  have hU_adj :
      TensorProduct.mapL idR e.symm.toContinuousLinearEquiv.toContinuousLinearMap = U.adjoint := by
    dsimp only [U]
    rw [TensorProduct.adjoint_mapL, he_adj, ContinuousLinearMap.adjoint_id]
  have hstep : ∀ (A : R →L[ℂ] R) (B_op : H₁ →L[ℂ] H₁),
      tensorIdLeft (conjChannel e Φ) R (TensorProduct.mapL A B_op) =
        U ∘L tensorIdLeft Φ R (TensorProduct.mapL A B_op) ∘L U.adjoint := by
    intro A B_op
    rw [tensorIdLeft_mapL, tensorIdLeft_mapL, ← hU_adj]
    dsimp only [U, conjChannel, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  have htensor_eq : tensorIdLeft (conjChannel e Φ) R σ = U ∘L tensorIdLeft Φ R σ ∘L U.adjoint := by
    let b := stdOrthonormalBasis ℂ R
    have hσ_decomp := eq_sum_mapL_blockEntry b σ
    have hsum3 : ∀ (f : Fin (Module.finrank ℂ R) → ((R ⊗[ℂ] E) →L[ℂ] (R ⊗[ℂ] E))),
        U ∘L (∑ i, f i) ∘L U.adjoint = ∑ i, U ∘L f i ∘L U.adjoint := by
      intro f
      ext v
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    conv_lhs => rw [hσ_decomp]
    conv_rhs => rw [hσ_decomp]
    rw [sum_tensorIdLeft, sum_tensorIdLeft, hsum3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_tensorIdLeft, sum_tensorIdLeft, hsum3]
    exact Finset.sum_congr rfl fun j _ ↦ hstep _ _
  rw [htensor_eq, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hΦ.2 R σ hσ)).conj_adjoint U

private noncomputable def transportStrategy {H_B H_C H_B0 H_C0 : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    [NormedAddCommGroup H_B0] [InnerProductSpace ℂ H_B0] [FiniteDimensional ℂ H_B0]
    [NormedAddCommGroup H_C0] [InnerProductSpace ℂ H_C0] [FiniteDimensional ℂ H_C0]
    (eB : H_B ≃ₗᵢ[ℂ] H_B0) (eC : H_C ≃ₗᵢ[ℂ] H_C0)
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) :
    CosetMonogamyStrategy H_B0 H_C0 n k :=
  let _ := FiniteDimensional.completeSpace ℂ H_B
  let _ := FiniteDimensional.completeSpace ℂ H_C
  let _ := FiniteDimensional.completeSpace ℂ H_B0
  let _ := FiniteDimensional.completeSpace ℂ H_C0
  let eBC : (H_B ⊗[ℂ] H_C) ≃ₗᵢ[ℂ] (H_B0 ⊗[ℂ] H_C0) := TensorProduct.congrIsometry eB eC
  { Φ := conjChannel eBC S.Φ
    isChannel := isQuantumChannel_conjChannel eBC S.isChannel
    B := fun W x ↦
      eB.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.B W x ∘L
        eB.symm.toContinuousLinearEquiv.toContinuousLinearMap
    isPOVM_B := fun W ↦ isPOVMOn_conj_isometry eB (S.isPOVM_B W)
    C := fun W z ↦
      eC.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.C W z ∘L
        eC.symm.toContinuousLinearEquiv.toContinuousLinearMap
    isPOVM_C := fun W ↦ isPOVMOn_conj_isometry eC (S.isPOVM_C W) }

private lemma cosetGameWinProb_transportStrategy {H_B H_C H_B0 H_C0 : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    [NormedAddCommGroup H_B0] [InnerProductSpace ℂ H_B0] [FiniteDimensional ℂ H_B0]
    [NormedAddCommGroup H_C0] [InnerProductSpace ℂ H_C0] [FiniteDimensional ℂ H_C0]
    (eB : H_B ≃ₗᵢ[ℂ] H_B0) (eC : H_C ≃ₗᵢ[ℂ] H_C0)
    {n k : ℕ} (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb (transportStrategy eB eC S) = cosetGameWinProb S := by
  let eBC : (H_B ⊗[ℂ] H_C) ≃ₗᵢ[ℂ] (H_B0 ⊗[ℂ] H_C0) := TensorProduct.congrIsometry eB eC
  rw [cosetGameWinProb_def, cosetGameWinProb_def]
  refine congrArg ((((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹) * ·) ?_
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only [transportStrategy, conjChannel, LinearMap.coe_mk, AddHom.coe_mk]
  have hconj_op :
      TensorProduct.mapL
          (eB.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.B W x ∘L
            eB.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          (eC.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.C W z ∘L
            eC.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        (eBC.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
          eBC.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        eBC.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
            S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))) ∘L
          eBC.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hmap_eBC :
        TensorProduct.mapL
            (eB.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.B W x ∘L
              eB.symm.toContinuousLinearEquiv.toContinuousLinearMap)
            (eC.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.C W z ∘L
              eC.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
          eBC.toContinuousLinearEquiv.toContinuousLinearMap =
          eBC.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            TensorProduct.mapL (S.B W x) (S.C W z) := by
      apply ContinuousLinearMap.coe_inj.mp
      apply TensorProduct.ext'
      intro b c
      simp [eBC, TensorProduct.congrIsometry_apply]
    calc
      TensorProduct.mapL
          (eB.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.B W x ∘L
            eB.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          (eC.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.C W z ∘L
            eC.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        (eBC.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
          eBC.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          = (TensorProduct.mapL
              (eB.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.B W x ∘L
                eB.symm.toContinuousLinearEquiv.toContinuousLinearMap)
              (eC.toContinuousLinearEquiv.toContinuousLinearMap ∘L S.C W z ∘L
                eC.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
              eBC.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
              S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) ∘L
              eBC.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = eBC.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (TensorProduct.mapL (S.B W x) (S.C W z) ∘L
              S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))) ∘L
            eBC.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
            rw [hmap_eBC]
            simp only [ContinuousLinearMap.comp_assoc]
  rw [hconj_op, trace_conj_isometry eBC]

/-- Every strategy's winning probability is bounded above by the optimal winning probability
$p_{k, n}$. -/
theorem cosetGameWinProb_le_optCosetGameWinProb {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb S ≤ optCosetGameWinProb n k := by
  let H_B0 := EuclideanSpace ℂ (Fin (Module.finrank ℂ H_B))
  let H_C0 := EuclideanSpace ℂ (Fin (Module.finrank ℂ H_C))
  let eB : H_B ≃ₗᵢ[ℂ] H_B0 := (stdOrthonormalBasis ℂ H_B).repr
  let eC : H_C ≃ₗᵢ[ℂ] H_C0 := (stdOrthonormalBasis ℂ H_C).repr
  have hbdd : BddAbove (achievableWinProbs n k) := by
    refine ⟨1, ?_⟩
    rintro p ⟨H_B', H_C', _, _, _, _, _, _, S', rfl⟩
    exact cosetGameWinProb_le_one hkn S'
  rw [← cosetGameWinProb_transportStrategy eB eC S]
  exact le_csSup hbdd
    ⟨H_B0, H_C0, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, transportStrategy eB eC S, rfl⟩

/-- Lower bound $2^{-n} \le p_{k, n}$ from the trivial strategy. -/
theorem inv_two_pow_le_optCosetGameWinProb {n k : ℕ} (hkn : k ≤ n) :
    ((2 : ℝ)⁻¹) ^ n ≤ optCosetGameWinProb n k := by
  have hmem : ((2 : ℝ)⁻¹) ^ n ∈ achievableWinProbs n k :=
    ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, trivialStrategy n k, cosetGameWinProb_trivialStrategy hkn⟩
  have hbdd : BddAbove (achievableWinProbs n k) := by
    refine ⟨1, ?_⟩
    rintro p ⟨H_B, H_C, _, _, _, _, _, _, S, rfl⟩
    exact cosetGameWinProb_le_one hkn S
  exact le_csSup hbdd hmem

/-- Lower bound $2^{-k} \le p_{k, n}$ from the computational-basis strategy. -/
theorem inv_two_pow_k_le_optCosetGameWinProb {n k : ℕ} (hkn : k ≤ n) :
    ((2 : ℝ)⁻¹) ^ k ≤ optCosetGameWinProb n k := by
  have hmem : ((2 : ℝ)⁻¹) ^ k ∈ achievableWinProbs n k :=
    ⟨QubitVec n, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, compBasisStrategy n k, cosetGameWinProb_compBasisStrategy hkn⟩
  have hbdd : BddAbove (achievableWinProbs n k) := by
    refine ⟨1, ?_⟩
    rintro p ⟨H_B, H_C, _, _, _, _, _, _, S, rfl⟩
    exact cosetGameWinProb_le_one hkn S
  exact le_csSup hbdd hmem

/-- Strict positivity $0 < p_{k, n}$ for all $k \le n$. -/
theorem optCosetGameWinProb_pos {n k : ℕ} (hkn : k ≤ n) :
    0 < optCosetGameWinProb n k :=
  lt_of_lt_of_le (by positivity) (inv_two_pow_le_optCosetGameWinProb hkn)

/-- Finite-$(n, k)$ upper bound $p_{k, n} \le g(n, k)$ for all $k \le n$. -/
theorem optCosetGameWinProb_le_cosetWinBoundSum {n k : ℕ} (hkn : k ≤ n) :
    optCosetGameWinProb n k ≤ cosetWinBoundSum n k := by
  refine csSup_le ?_ ?_
  · exact ⟨((2 : ℝ)⁻¹) ^ n, ℂ, ℂ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, trivialStrategy n k,
      cosetGameWinProb_trivialStrategy hkn⟩
  · rintro p ⟨H_B, H_C, _, _, _, _, _, _, S, rfl⟩
    exact cosetGameWinProb_le_cosetWinBoundSum hkn S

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

/-- Dual strategy $(\mathcal{H}_C, \mathcal{H}_B, \Phi', \mathcal{B}', \mathcal{C}')$ for the
$(n, n - k)$ Coset Monogamy Game obtained from a strategy $S$ for the $(n, k)$ game by setting
$B'_z{}^{W^\perp} = C_z^W$, $C'_x{}^{W^\perp} = B_x^W$, and
$\Phi'(X) = \mathrm{SWAP}\,\Phi(H^{\otimes n} X H^{\otimes n})\,\mathrm{SWAP}^\dagger$. -/
noncomputable def dualStrategy {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    CosetMonogamyStrategy H_C H_B n (n - k) :=
  let swap : (H_B ⊗[ℂ] H_C) ≃ₗᵢ[ℂ] (H_C ⊗[ℂ] H_B) := TensorProduct.commIsometry ℂ H_B H_C
  let H_op : QubitVec n →L[ℂ] QubitVec n := (hadamardOp n).toContinuousLinearMap
  have hH_idem : H_op ∘L H_op = ContinuousLinearMap.id ℂ (QubitVec n) :=
    ContinuousLinearMap.ext fun v ↦ hadamardOp_hadamardOp v
  let Φ' : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] ((H_C ⊗[ℂ] H_B) →L[ℂ] (H_C ⊗[ℂ] H_B)) :=
    { toFun := fun σ ↦
        swap.toContinuousLinearMap ∘L S.Φ (H_op ∘L σ ∘L H_op) ∘L swap.symm.toContinuousLinearMap
      map_add' := fun σ₁ σ₂ ↦ by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add,
          ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c σ ↦ by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul,
          RingHom.id_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] }
  { Φ := Φ'
    isChannel := by
      refine ⟨fun σ ↦ ?_, fun R _ _ _ σ hσ ↦ ?_⟩
      · have hswap_trace : ∀ T : (H_B ⊗[ℂ] H_C) →L[ℂ] (H_B ⊗[ℂ] H_C),
            LinearMap.trace ℂ (H_C ⊗[ℂ] H_B)
              (swap.toContinuousLinearMap ∘L T ∘L swap.symm.toContinuousLinearMap).toLinearMap =
              LinearMap.trace ℂ (H_B ⊗[ℂ] H_C) T.toLinearMap := by
          intro T
          let b := stdOrthonormalBasis ℂ (H_B ⊗[ℂ] H_C)
          let ob' := b.map swap
          rw [LinearMap.trace_eq_sum_inner _ ob', LinearMap.trace_eq_sum_inner _ b]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [ob', b.map_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
          change ⟪swap (b i), swap (T (swap.symm (swap (b i))))⟫_ℂ = ⟪b i, T (b i)⟫_ℂ
          rw [LinearIsometryEquiv.symm_apply_apply, swap.inner_map_map]
        change LinearMap.trace ℂ (H_C ⊗[ℂ] H_B)
          (swap.toContinuousLinearMap ∘L S.Φ (H_op ∘L σ ∘L H_op) ∘L
            swap.symm.toContinuousLinearMap).toLinearMap = _
        rw [hswap_trace, S.isChannel.1]
        have hH_trace :
            LinearMap.trace ℂ (QubitVec n) (H_op ∘L σ ∘L H_op).toLinearMap =
              LinearMap.trace ℂ (QubitVec n) σ.toLinearMap := by
          change LinearMap.trace ℂ (QubitVec n) (H_op.toLinearMap * (σ ∘L H_op).toLinearMap) = _
          rw [LinearMap.trace_mul_comm]
          change LinearMap.trace ℂ (QubitVec n) ((σ ∘L (H_op ∘L H_op)).toLinearMap) = _
          rw [hH_idem, ContinuousLinearMap.comp_id]
        exact hH_trace
      · let _ := FiniteDimensional.completeSpace ℂ H_B
        let _ := FiniteDimensional.completeSpace ℂ H_C
        let _ := FiniteDimensional.completeSpace ℂ (H_B ⊗[ℂ] H_C)
        let _ := FiniteDimensional.completeSpace ℂ (H_C ⊗[ℂ] H_B)
        let _ := FiniteDimensional.completeSpace ℂ (QubitVec n)
        let _ := FiniteDimensional.completeSpace ℂ R
        let _ := FiniteDimensional.completeSpace ℂ (R ⊗[ℂ] QubitVec n)
        let _ := FiniteDimensional.completeSpace ℂ (R ⊗[ℂ] (H_B ⊗[ℂ] H_C))
        let _ := FiniteDimensional.completeSpace ℂ (R ⊗[ℂ] (H_C ⊗[ℂ] H_B))
        let idR := ContinuousLinearMap.id ℂ R
        let U_H : (R ⊗[ℂ] QubitVec n) →L[ℂ] (R ⊗[ℂ] QubitVec n) :=
          TensorProduct.mapL idR H_op
        let U_swap : (R ⊗[ℂ] (H_B ⊗[ℂ] H_C)) →L[ℂ] (R ⊗[ℂ] (H_C ⊗[ℂ] H_B)) :=
          TensorProduct.mapL idR swap.toContinuousLinearMap
        have hswap_adj : swap.symm.toContinuousLinearMap = swap.toContinuousLinearMap.adjoint := by
          ext z
          refine ext_inner_left ℂ fun w ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right]
          exact (swap.inner_map_eq_flip w z).symm
        have hU_swap_adj :
            TensorProduct.mapL idR swap.symm.toContinuousLinearMap = U_swap.adjoint := by
          dsimp only [U_swap]
          rw [TensorProduct.adjoint_mapL, hswap_adj, ContinuousLinearMap.adjoint_id]
        have hconj1 : 0 ≤ U_H ∘L σ ∘L U_H.adjoint := by
          rw [ContinuousLinearMap.nonneg_iff_isPositive] at hσ ⊢
          exact hσ.conj_adjoint U_H
        have hU_H_adj : U_H.adjoint = U_H := by
          dsimp only [U_H, H_op]
          rw [TensorProduct.adjoint_mapL, hadamardOp_adjoint, ContinuousLinearMap.adjoint_id]
        rw [hU_H_adj] at hconj1
        have hchan := S.isChannel.2 R (U_H ∘L σ ∘L U_H) hconj1
        have htensor_eq :
            tensorIdLeft Φ' R σ =
              U_swap ∘L tensorIdLeft S.Φ R (U_H ∘L σ ∘L U_H) ∘L U_swap.adjoint := by
          let b := stdOrthonormalBasis ℂ R
          have hσ_decomp := eq_sum_mapL_blockEntry b σ
          have hstep : ∀ (A : R →L[ℂ] R) (B_op : QubitVec n →L[ℂ] QubitVec n),
              tensorIdLeft Φ' R (TensorProduct.mapL A B_op) =
                U_swap ∘L tensorIdLeft S.Φ R (U_H ∘L TensorProduct.mapL A B_op ∘L U_H) ∘L
                  U_swap.adjoint := by
            intro A B_op
            rw [tensorIdLeft_mapL]
            dsimp only [U_H]
            rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp,
              ContinuousLinearMap.comp_id, tensorIdLeft_mapL, ← hU_swap_adj]
            dsimp only [U_swap, Φ']
            rw [← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp,
              ContinuousLinearMap.comp_id]
            rfl
          conv_lhs => rw [hσ_decomp]
          conv_rhs => rw [hσ_decomp]
          rw [sum_tensorIdLeft, sum_conj_clm, sum_tensorIdLeft, sum_conj_clm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_tensorIdLeft, sum_conj_clm, sum_tensorIdLeft, sum_conj_clm]
          refine Finset.sum_congr rfl fun j _ ↦ hstep _ _
        rw [htensor_eq, ContinuousLinearMap.nonneg_iff_isPositive]
        exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hchan).conj_adjoint U_swap
    B := fun W z ↦ S.C ((dualSubspaceEquiv hkn).symm W) z
    isPOVM_B := fun W ↦ by
      have heq : cosetReps W.submodule =
          cosetReps (dualSubmodule ((dualSubspaceEquiv hkn).symm W).submodule) := by
        change cosetReps W.submodule = cosetReps (dualSubmodule (dualSubmodule W.submodule))
        rw [dualSubmodule_dualSubmodule]
      rw [heq]
      exact S.isPOVM_C ((dualSubspaceEquiv hkn).symm W)
    C := fun W x ↦ S.B ((dualSubspaceEquiv hkn).symm W) x
    isPOVM_C := fun W ↦ S.isPOVM_B ((dualSubspaceEquiv hkn).symm W) }

/-- The dual strategy achieves the exact same winning probability in the $(n, n - k)$ game as
$S$ achieves in the $(n, k)$ game. -/
theorem cosetGameWinProb_dualStrategy {H_B H_C : Type*}
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {n k : ℕ} (hkn : k ≤ n) (S : CosetMonogamyStrategy H_B H_C n k) :
    cosetGameWinProb (dualStrategy hkn S) = cosetGameWinProb S := by
  rw [cosetGameWinProb_def, cosetGameWinProb_def, qBinom_symm 2 hkn]
  congr 1
  refine (Fintype.sum_equiv (dualSubspaceEquiv hkn) _ _ fun W ↦ ?_).symm
  have hsub_eq : dualSubmodule (dualSubspaceEquiv hkn W).submodule = W.submodule :=
    dualSubmodule_dualSubmodule W.submodule
  rw [hsub_eq, Finset.sum_comm]
  have hW_eq : (dualSubspaceEquiv hkn).symm (dualSubspaceEquiv hkn W) = W :=
    (dualSubspaceEquiv hkn).symm_apply_apply W
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [dualStrategy]
  rw [hW_eq]
  let swap : (H_B ⊗[ℂ] H_C) ≃ₗᵢ[ℂ] (H_C ⊗[ℂ] H_B) := TensorProduct.commIsometry ℂ H_B H_C
  let H_op : QubitVec n →L[ℂ] QubitVec n := (hadamardOp n).toContinuousLinearMap
  have hH_idem : H_op ∘L H_op = ContinuousLinearMap.id ℂ (QubitVec n) :=
    ContinuousLinearMap.ext fun v ↦ hadamardOp_hadamardOp v
  have hconj :
      H_op ∘L
          InnerProductSpace.rankOne ℂ (cosetState (dualSubspaceEquiv hkn W) z x)
            (cosetState (dualSubspaceEquiv hkn W) z x) ∘L
          H_op =
        InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) := by
    have h1 := hadamardOp_conj_rankOne_cosetState hkn W x z
    change H_op ∘L
        InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) ∘L
        H_op =
      InnerProductSpace.rankOne ℂ (cosetState (dualSubspaceEquiv hkn W) z x)
        (cosetState (dualSubspaceEquiv hkn W) z x) at h1
    rw [← h1]
    calc
      H_op ∘L (H_op ∘L
          InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) ∘L
          H_op) ∘L H_op
          = (H_op ∘L H_op) ∘L
              InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) ∘L
              (H_op ∘L H_op) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) := by
            rw [hH_idem, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  dsimp only [H_op] at hconj
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hconj]
  let T := S.Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))
  let b := stdOrthonormalBasis ℂ (H_B ⊗[ℂ] H_C)
  let ob' := b.map swap
  have htrace_eq :
      LinearMap.trace ℂ (H_C ⊗[ℂ] H_B)
          (TensorProduct.mapL (S.C W z) (S.B W x) ∘L
            (swap.toContinuousLinearMap ∘L T ∘L swap.symm.toContinuousLinearMap)).toLinearMap =
        LinearMap.trace ℂ (H_B ⊗[ℂ] H_C)
          (TensorProduct.mapL (S.B W x) (S.C W z) ∘L T).toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ ob', LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ob', b.map_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    change ⟪swap (b i),
        TensorProduct.mapL (S.C W z) (S.B W x) (swap (T (swap.symm (swap (b i)))))⟫_ℂ =
      ⟪b i, TensorProduct.mapL (S.B W x) (S.C W z) (T (b i))⟫_ℂ
    rw [LinearIsometryEquiv.symm_apply_apply]
    have hmap_swap :
        TensorProduct.mapL (S.C W z) (S.B W x) (swap (T (b i))) =
          swap (TensorProduct.mapL (S.B W x) (S.C W z) (T (b i))) :=
      congrArg (fun f : (H_B ⊗[ℂ] H_C) →L[ℂ] (H_C ⊗[ℂ] H_B) ↦ f (T (b i)))
        (TensorProduct.mapL_comp_commIsometry (S.C W z) (S.B W x))
    rw [hmap_swap, swap.inner_map_map]
  rw [htrace_eq]

/-- Duality symmetry of the optimal winning probability:
$p_{n - k, n} = p_{k, n}$ for all $0 \le k \le n$. -/
theorem optCosetGameWinProb_symm {n k : ℕ} (hkn : k ≤ n) :
    optCosetGameWinProb n (n - k) = optCosetGameWinProb n k := by
  have hle : ∀ {a b : ℕ}, a ≤ b → optCosetGameWinProb b a ≤ optCosetGameWinProb b (b - a) := by
    intro a b hab
    refine csSup_le ?_ ?_
    · exact ⟨((2 : ℝ)⁻¹) ^ b, ℂ, ℂ, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, trivialStrategy b a,
        cosetGameWinProb_trivialStrategy hab⟩
    · rintro p ⟨H_B, H_C, _, _, _, _, _, _, S, rfl⟩
      have hbdd : BddAbove (achievableWinProbs b (b - a)) := by
        refine ⟨1, ?_⟩
        rintro q ⟨H_B', H_C', _, _, _, _, _, _, S', rfl⟩
        exact cosetGameWinProb_le_one (Nat.sub_le b a) S'
      have hmem : cosetGameWinProb S ∈ achievableWinProbs b (b - a) :=
        ⟨H_C, H_B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, dualStrategy hab S, cosetGameWinProb_dualStrategy hab S⟩
      exact le_csSup hbdd hmem
  have h1 := hle hkn
  have h2 := hle (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn] at h2
  exact le_antisymm h2 h1

/-- For every subspace rate $R \in [0, 1]$, the optimal asymptotic winning rate $\omega(R)$ of the
$(n, k)$ Quantum Coset Monogamy Game satisfies
$$\omega(R) \le 2^{-\frac{1}{2} R^*}, \qquad R^* = \min\{R, 1 - R\}.$$ -/
theorem cosetGame_winningRate_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    winningRate (fun k n ↦ optCosetGameWinProb n k) R ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * min R (1 - R)) :=
  winningRate_le (fun k n ↦ optCosetGameWinProb n k)
    (fun _ _ hkn ↦ optCosetGameWinProb_pos hkn)
    (fun _ _ hkn ↦ optCosetGameWinProb_le_cosetWinBoundSum hkn)
    hR0 hR1

/-- Specialization to $R = 1/2$ ($n = 2k$):
$$2^{-k} \le p_{k, 2k} \le C \cdot 2^{-k/2},$$
i.e., $2^{-n/2} \le p_{n/2, n} \le O(2^{-n/4})$ for $n = 2k$. -/
theorem optCosetGameWinProb_half_bounds (k : ℕ) :
    ((2 : ℝ)⁻¹) ^ k ≤ optCosetGameWinProb (2 * k) k ∧
      optCosetGameWinProb (2 * k) k ≤ cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ k := by
  have hk2 : k ≤ 2 * k := Nat.le_mul_of_pos_left k (by decide)
  refine ⟨inv_two_pow_k_le_optCosetGameWinProb hk2, ?_⟩
  · have hub := (optCosetGameWinProb_le_cosetWinBoundSum hk2).trans
      (cosetWinBoundSum_le_const_mul hk2)
    have hmin : min k (2 * k - k) = k := by
      rw [(by omega : 2 * k - k = k), min_self]
    rwa [hmin] at hub

end OptimalWinProbabilityAndDuality

end Papers.arxiv_2501_17736

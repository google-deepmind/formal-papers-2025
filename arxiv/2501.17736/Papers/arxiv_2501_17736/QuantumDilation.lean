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

public import Papers.arxiv_2501_17736.CosetStates
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Quantum States, Channels, Choi–Jamiołkowski, and Naimark Dilation

This module develops the finite-dimensional Hilbert-space quantum-information primitives used
in Sections 3 and 4 of Schleppy and Soljanin (`arXiv:2501.17736v2`):

1. **Quantum states, POVMs, PVMs, and quantum channels**:
   - `IsDensityOp ρ`: positive semidefiniteness ($0 \le \rho$) and unit trace
     ($\mathrm{Tr} \rho = 1$).
   - `IsPOVM E`: positive semidefinite effects summing to the identity.
   - `IsPVM P`: pairwise orthogonal star projections summing to the identity.
   - `tensorIdLeft Φ R`: left tensor extension $\mathrm{Id}_R \otimes \Phi$ on
     $R \otimes_{\mathbb{C}} H_1$, and `IsQuantumChannel Φ` (completely positive and
     trace-preserving linear map).
2. **Tensor-product trace and positivity identities**:
   `trace_comp_rankOne`, `trace_mapL`, `mapL_rankOne`, `isPositive_mapL`,
   `isStarProjection_mapL`, `isStarProjection_rankOne_self`, `isStarProjection_id`,
   `sum_rankOne_orthonormalBasis`.
3. **Choi–Jamiołkowski isomorphism (`choiState`, `choiJamiolkowski_coset_eq`)**:
   equivalence between the prepare-and-measure winning probability
   $\mathrm{Tr}[M \, \Phi(\ket{W_{x,z}}\bra{W_{x,z}})]$ and the tripartite state
   expectation $2^n \mathrm{Tr}[(\ket{W_{x,z}}\bra{W_{x,z}} \otimes M) \rho_\Phi]$
   (using real-valuedness of computational-basis amplitudes of coset states).
4. **Purification and multi-POVM Naimark dilation**:
   - `exists_purification`: purification of any finite-dimensional density operator $\rho$ to a
     unit pure state $\ket{\Psi}$.
   - `exists_unitary_naimark_dilation`: unitary Naimark dilation of a POVM
     $\{E_i\}_{i \in \iota}$ on $H$ to a PVM $\{\widehat{E}_i\}_{i \in \iota}$ on
     $H \otimes \mathbb{C}^d$ relative to a fixed ancilla state $\ket{0}$.

## Main declarations

- `Papers.arxiv_2501_17736.IsDensityOp`, `Papers.arxiv_2501_17736.IsPOVM`,
  `Papers.arxiv_2501_17736.IsPVM`, `Papers.arxiv_2501_17736.IsQuantumChannel`:
  finite-dimensional quantum-information predicates.
- `Papers.arxiv_2501_17736.choiState`, `Papers.arxiv_2501_17736.isDensityOp_choiState`,
  `Papers.arxiv_2501_17736.choiJamiolkowski_coset_eq`: Choi–Jamiołkowski state and expectation
  identity for coset states.
- `Papers.arxiv_2501_17736.exists_purification`: purification of finite-dimensional density
  operators.
- `Papers.arxiv_2501_17736.exists_unitary_naimark_dilation`: unitary Naimark dilation of
  finite-dimensional POVMs.

## Source correspondence

- `Allerton2025.tex`:
  - `\label{sec:prelim}` and `\label{sec:def}`: `IsDensityOp`, `IsPOVM`, `IsPVM`,
    `IsQuantumChannel`
  - `\label{sec:thm}`, Eq. (6) and Naimark/purification reduction:
    `choiState`, `choiJamiolkowski_coset_eq`, `exists_purification`,
    `exists_unitary_naimark_dilation`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct ComplexOrder

namespace Papers.arxiv_2501_17736

section BasicQuantumOperators

/-- A continuous linear operator $\rho$ on a complex Hilbert space $H$ is a density operator if it
is positive semidefinite ($0 \le \rho$) and has unit trace ($\mathrm{Tr}\,\rho = 1$). -/
def IsDensityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : H →L[ℂ] H) : Prop :=
  0 ≤ ρ ∧ LinearMap.trace ℂ H ρ.toLinearMap = 1

theorem isDensityOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : H →L[ℂ] H) :
    IsDensityOp ρ ↔ 0 ≤ ρ ∧ LinearMap.trace ℂ H ρ.toLinearMap = 1 :=
  Iff.rfl

/-- A finite family $\{E_i\}_{i \in \iota}$ of operators on $H$ is a POVM if each $E_i$ is
positive semidefinite and $\sum_{i \in \iota} E_i = \mathrm{Id}_H$. -/
def IsPOVM {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (E : ι → (H →L[ℂ] H)) : Prop :=
  (∀ i, 0 ≤ E i) ∧ ∑ i, E i = ContinuousLinearMap.id ℂ H

theorem isPOVM_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (E : ι → (H →L[ℂ] H)) :
    IsPOVM E ↔ (∀ i, 0 ≤ E i) ∧ ∑ i, E i = ContinuousLinearMap.id ℂ H :=
  Iff.rfl

/-- A finite family $\{P_i\}_{i \in \iota}$ of operators on $H$ is a PVM if each $P_i$ is an
orthogonal projection, distinct $P_i$ are mutually orthogonal ($P_i P_j = 0$ for $i \ne j$), and
$\sum_{i \in \iota} P_i = \mathrm{Id}_H$. -/
def IsPVM {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] (P : ι → (H →L[ℂ] H)) : Prop :=
  (∀ i, IsStarProjection (P i)) ∧
    (∀ i j, i ≠ j → P i ∘L P j = 0) ∧
    ∑ i, P i = ContinuousLinearMap.id ℂ H

theorem isPVM_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] (P : ι → (H →L[ℂ] H)) :
    IsPVM P ↔
      (∀ i, IsStarProjection (P i)) ∧
      (∀ i j, i ≠ j → P i ∘L P j = 0) ∧
      ∑ i, P i = ContinuousLinearMap.id ℂ H :=
  Iff.rfl

theorem IsPVM.isPOVM {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] {P : ι → (H →L[ℂ] H)} (hP : IsPVM P) : IsPOVM P :=
  ⟨fun i ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection (hP.1 i)), hP.2.2⟩

theorem opNorm_le_one_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hidem : P (P x) = P x := ContinuousLinearMap.ext_iff.mp hP.isIdempotentElem.eq x
  have h1 : ‖P x‖ ^ 2 = (⟪P x, x⟫_ℂ).re := by
    have hin : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
      calc
        ⟪P x, x⟫_ℂ = ⟪P (P x), x⟫_ℂ := by rw [hidem]
        _ = ⟪P.adjoint (P x), x⟫_ℂ := by rw [hP.isSelfAdjoint.adjoint_eq]
        _ = ⟪P x, P x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left P x (P x)
    rw [hin]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (P x)).symm
  have h2 : 0 ≤ ‖x - P x‖ ^ 2 := sq_nonneg _
  have hpyth : ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_re_symm (𝕜 := ℂ) x (P x), h1]
    simp only [RCLike.re_to_complex]
    ring
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Identity operator on a complete inner product space is an orthogonal projection. -/
theorem isStarProjection_id (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsStarProjection (ContinuousLinearMap.id ℂ H) :=
  ⟨IsIdempotentElem.one, ContinuousLinearMap.adjoint_id⟩

/-- Rank-one operator $\ket{u}\bra{u}$ on a unit vector ($\|u\| = 1$) is an orthogonal
projection. -/
theorem isStarProjection_rankOne_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ u u) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext z
    change (InnerProductSpace.rankOne ℂ u u) ((InnerProductSpace.rankOne ℂ u u) z) =
      (InnerProductSpace.rankOne ℂ u u) z
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext z
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_left,
      inner_conj_symm w u]
    ring

/-- Trace of $M \circ \ket{u}\bra{v}$ equals $\langle v \mid M u \rangle$. -/
theorem trace_comp_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (M : H →L[ℂ] H) (u v : H) :
    LinearMap.trace ℂ H (M ∘L InnerProductSpace.rankOne ℂ u v).toLinearMap = ⟪v, M u⟫_ℂ := by
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.trace_rankOne]

/-- Tensor product of two rank-one operators equals the rank-one operator of their tensor
products:
$(\ket{u_1}\bra{v_1}) \otimes (\ket{u_2}\bra{v_2}) = \ket{u_1 \otimes u_2}\bra{v_1 \otimes v_2}$. -/
theorem mapL_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u₁ v₁ : E) (u₂ v₂ : F) :
    TensorProduct.mapL (InnerProductSpace.rankOne ℂ u₁ v₁)
        (InnerProductSpace.rankOne ℂ u₂ v₂) =
      InnerProductSpace.rankOne ℂ (u₁ ⊗ₜ[ℂ] u₂) (v₁ ⊗ₜ[ℂ] v₂) := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x y
  simp only [ContinuousLinearMap.coe_coe, TensorProduct.mapL_tmul,
    InnerProductSpace.rankOne_apply, TensorProduct.inner_tmul, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul, mul_comm]

/-- Trace of a tensor product operator:
$\mathrm{Tr}(A \otimes B) = \mathrm{Tr}(A)\mathrm{Tr}(B)$. -/
theorem trace_mapL {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    LinearMap.trace ℂ (E ⊗[ℂ] F) (TensorProduct.mapL A B).toLinearMap =
      LinearMap.trace ℂ E A.toLinearMap * LinearMap.trace ℂ F B.toLinearMap := by
  let eE := stdOrthonormalBasis ℂ E
  let eF := stdOrthonormalBasis ℂ F
  let b := eE.tensorProduct eF
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ eE,
    LinearMap.trace_eq_sum_inner _ eF, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [b, OrthonormalBasis.tensorProduct_apply', ContinuousLinearMap.coe_coe,
    TensorProduct.mapL_tmul, TensorProduct.inner_tmul]

/-- Completeness of an orthonormal basis as a sum of rank-one projectors:
$\sum_i \ket{b_i}\bra{b_i} = \mathrm{Id}_E$. -/
theorem sum_rankOne_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    ∑ i : ι, InnerProductSpace.rankOne ℂ (b i) (b i) = ContinuousLinearMap.id ℂ E := by
  ext x
  simp only [sum_apply, InnerProductSpace.rankOne_apply, ContinuousLinearMap.id_apply]
  simp_rw [← b.repr_apply_apply]
  exact b.sum_repr x

/-- Tensor product of two positive semidefinite operators is positive semidefinite. -/
theorem isPositive_mapL {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ TensorProduct.mapL A B := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA hB ⊢
  obtain ⟨mA, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hA
  obtain ⟨mB, v, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hB
  have hsum :
      TensorProduct.mapL (∑ i : Fin mA, InnerProductSpace.rankOne ℂ (u i) (u i))
        (∑ j : Fin mB, InnerProductSpace.rankOne ℂ (v j) (v j)) =
        ∑ i : Fin mA, ∑ j : Fin mB,
          InnerProductSpace.rankOne ℂ (u i ⊗ₜ[ℂ] v j) (u i ⊗ₜ[ℂ] v j) := by
    have hmap_sumL : ∀ s : Finset (Fin mA),
        TensorProduct.mapL (∑ i ∈ s, InnerProductSpace.rankOne ℂ (u i) (u i))
          (∑ j : Fin mB, InnerProductSpace.rankOne ℂ (v j) (v j)) =
          ∑ i ∈ s, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (u i) (u i))
            (∑ j : Fin mB, InnerProductSpace.rankOne ℂ (v j) (v j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]
    rw [hmap_sumL]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap_sumR : ∀ s : Finset (Fin mB),
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (u i) (u i))
          (∑ j ∈ s, InnerProductSpace.rankOne ℂ (v j) (v j)) =
          ∑ j ∈ s, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (u i) (u i))
            (InnerProductSpace.rankOne ℂ (v j) (v j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]
    rw [hmap_sumR]
    refine Finset.sum_congr rfl fun j _ ↦ mapL_rankOne (u i) (u i) (v j) (v j)
  rw [hsum]
  exact ContinuousLinearMap.isPositive_sum _ fun i _ ↦
    ContinuousLinearMap.isPositive_sum _ fun j _ ↦
      InnerProductSpace.isPositive_rankOne_self _

/-- Tensor product of two orthogonal projections is an orthogonal projection. -/
theorem isStarProjection_mapL {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)] {P : E →L[ℂ] E} {Q : F →L[ℂ] F}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (TensorProduct.mapL P Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    change TensorProduct.mapL P Q * TensorProduct.mapL P Q = TensorProduct.mapL P Q
    rw [← TensorProduct.mapL_mul, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      hP.isSelfAdjoint.adjoint_eq, hQ.isSelfAdjoint.adjoint_eq]

end BasicQuantumOperators

section ChannelsAndChoiJamiolkowski

/-- Matrix block entry $(i, j)$ of an operator $\sigma \in \mathcal{L}(R \otimes_{\mathbb{C}} H_1)$
with respect to an orthonormal basis $b$ of $R$. -/
noncomputable def blockEntry {R H₁ ι : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] (b : OrthonormalBasis ι ℂ R)
    (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) (i j : ι) : H₁ →L[ℂ] H₁ :=
  let e₁ := stdOrthonormalBasis ℂ H₁
  ∑ p : Fin (Module.finrank ℂ H₁), ∑ q : Fin (Module.finrank ℂ H₁),
    ⟪b i ⊗ₜ[ℂ] e₁ p, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ •
      InnerProductSpace.rankOne ℂ (e₁ p) (e₁ q)

theorem blockEntry_inner {R H₁ ι : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] (b : OrthonormalBasis ι ℂ R)
    (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) (i j : ι) (u v : H₁) :
    ⟪u, blockEntry b σ i j v⟫_ℂ = ⟪b i ⊗ₜ[ℂ] u, σ (b j ⊗ₜ[ℂ] v)⟫_ℂ := by
  classical
  let e₁ := stdOrthonormalBasis ℂ H₁
  have hu : u = ∑ p : Fin (Module.finrank ℂ H₁), ⟪e₁ p, u⟫_ℂ • e₁ p := by
    conv_lhs => rw [← e₁.sum_repr u]
    simp_rw [e₁.repr_apply_apply]
  have hv : v = ∑ q : Fin (Module.finrank ℂ H₁), ⟪e₁ q, v⟫_ℂ • e₁ q := by
    conv_lhs => rw [← e₁.sum_repr v]
    simp_rw [e₁.repr_apply_apply]
  have hL :
      ⟪u, blockEntry b σ i j v⟫_ℂ =
        ∑ p : Fin (Module.finrank ℂ H₁), ∑ q : Fin (Module.finrank ℂ H₁),
          starRingEnd ℂ ⟪e₁ p, u⟫_ℂ * ⟪e₁ q, v⟫_ℂ *
            ⟪b i ⊗ₜ[ℂ] e₁ p, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
    dsimp only [blockEntry]
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_conj_symm u (e₁ p)]
    ring
  have hR :
      ⟪b i ⊗ₜ[ℂ] u, σ (b j ⊗ₜ[ℂ] v)⟫_ℂ =
        ∑ p : Fin (Module.finrank ℂ H₁), ∑ q : Fin (Module.finrank ℂ H₁),
          starRingEnd ℂ ⟪e₁ p, u⟫_ℂ * ⟪e₁ q, v⟫_ℂ *
            ⟪b i ⊗ₜ[ℂ] e₁ p, σ (b j ⊗ₜ[ℂ] e₁ q)⟫_ℂ := by
    conv_lhs =>
      rw [hu, hv]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  exact hL.trans hR.symm

theorem eq_sum_mapL_blockEntry {R H₁ ι : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    (b : OrthonormalBasis ι ℂ R) (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) :
    σ = ∑ i : ι, ∑ j : ι,
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b i) (b j)) (blockEntry b σ i j) := by
  classical
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x y
  refine ext_inner_left ℂ fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul r u =>
    have hr : r = ∑ i : ι, ⟪b i, r⟫_ℂ • b i := by
      conv_lhs => rw [← b.sum_repr r]
      simp_rw [b.repr_apply_apply]
    have hx : x = ∑ j : ι, ⟪b j, x⟫_ℂ • b j := by
      conv_lhs => rw [← b.sum_repr x]
      simp_rw [b.repr_apply_apply]
    have hL :
        ⟪r ⊗ₜ[ℂ] u, σ (x ⊗ₜ[ℂ] y)⟫_ℂ =
          ∑ i : ι, ∑ j : ι,
            starRingEnd ℂ ⟪b i, r⟫_ℂ * ⟪b j, x⟫_ℂ * ⟪u, blockEntry b σ i j y⟫_ℂ := by
      conv_lhs =>
        rw [hr, hx]
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul, map_sum, map_smul,
          sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← blockEntry_inner b σ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hR :
        ⟪r ⊗ₜ[ℂ] u,
            ((∑ i : ι, ∑ j : ι,
              TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b i) (b j))
                (blockEntry b σ i j)).toLinearMap) (x ⊗ₜ[ℂ] y)⟫_ℂ =
          ∑ i : ι, ∑ j : ι,
            starRingEnd ℂ ⟪b i, r⟫_ℂ * ⟪b j, x⟫_ℂ * ⟪u, blockEntry b σ i j y⟫_ℂ := by
      simp only [ContinuousLinearMap.coe_coe, sum_apply, TensorProduct.mapL_tmul,
        InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, TensorProduct.inner_tmul,
        inner_conj_symm r (b _)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hL.trans hR.symm
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [inner_add_left, hz₁, hz₂]

private lemma blockEntry_mapL {R H₁ ι : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] (b : OrthonormalBasis ι ℂ R)
    (A : R →L[ℂ] R) (B : H₁ →L[ℂ] H₁) (i j : ι) :
    blockEntry b (TensorProduct.mapL A B) i j = ⟪b i, A (b j)⟫_ℂ • B := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [blockEntry_inner, TensorProduct.mapL_tmul, TensorProduct.inner_tmul, smul_apply,
    inner_smul_right]

/-- Left tensor extension $(\mathrm{Id}_R \otimes \Phi)$ of a linear map
$\Phi : \mathcal{L}(H_1) \to \mathcal{L}(H_2)$ on $R \otimes_{\mathbb{C}} H_1$. -/
noncomputable def tensorIdLeft {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) : (R ⊗[ℂ] H₂) →L[ℂ] (R ⊗[ℂ] H₂) :=
  let b := stdOrthonormalBasis ℂ R
  ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
    TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ (blockEntry b σ i j))

theorem tensorIdLeft_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) :
    tensorIdLeft Φ R σ =
      let b := stdOrthonormalBasis ℂ R
      ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ (blockEntry b σ i j)) :=
  rfl

theorem tensorIdLeft_mapL {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : R →L[ℂ] R) (B : H₁ →L[ℂ] H₁) :
    tensorIdLeft Φ R (TensorProduct.mapL A B) = TensorProduct.mapL A (Φ B) := by
  dsimp only [tensorIdLeft]
  let b := stdOrthonormalBasis ℂ R
  have hA : A = ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
      ⟪b i, A (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j) := by
    ext r
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    have hr : r = ∑ j : Fin (Module.finrank ℂ R), ⟪b j, r⟫_ℂ • b j := by
      conv_lhs => rw [← b.sum_repr r]
      simp_rw [b.repr_apply_apply]
    have hterm : ∀ j,
        A (⟪b j, r⟫_ℂ • b j) =
          ∑ i : Fin (Module.finrank ℂ R), (⟪b i, A (b j)⟫_ℂ * ⟪b j, r⟫_ℂ) • b i := by
      intro j
      rw [map_smul]
      conv_lhs =>
        rhs
        rw [← b.sum_repr (A (b j))]
      simp_rw [b.repr_apply_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm]
    conv_lhs => rw [hr, map_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (smul_smul (⟪b i, A (b j)⟫_ℂ) (⟪b j, r⟫_ℂ) (b i)).symm
  have hsum_map :
      TensorProduct.mapL A (Φ B) =
        ∑ i : Fin (Module.finrank ℂ R), ∑ j : Fin (Module.finrank ℂ R),
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (b i) (b j))
            (⟪b i, A (b j)⟫_ℂ • Φ B) := by
    conv_lhs => rw [hA]
    have hmap_sum : ∀ s : Finset (Fin (Module.finrank ℂ R)),
        TensorProduct.mapL (∑ i ∈ s, ∑ j : Fin (Module.finrank ℂ R),
            ⟪b i, A (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ B) =
          ∑ i ∈ s, TensorProduct.mapL (∑ j : Fin (Module.finrank ℂ R),
            ⟪b i, A (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ B) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        ext
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap_sum2 : ∀ s : Finset (Fin (Module.finrank ℂ R)),
        TensorProduct.mapL (∑ j ∈ s,
            ⟪b i, A (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ B) =
          ∑ j ∈ s, TensorProduct.mapL
            (⟪b i, A (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j)) (Φ B) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        ext
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]
    rw [hmap_sum2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right]
  rw [hsum_map]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockEntry_mapL, map_smul]

theorem tensorIdLeft_add {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (σ₁ σ₂ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) :
    tensorIdLeft Φ R (σ₁ + σ₂) = tensorIdLeft Φ R σ₁ + tensorIdLeft Φ R σ₂ := by
  dsimp only [tensorIdLeft]
  have hbe : ∀ i j, blockEntry (stdOrthonormalBasis ℂ R) (σ₁ + σ₂) i j =
      blockEntry (stdOrthonormalBasis ℂ R) σ₁ i j +
        blockEntry (stdOrthonormalBasis ℂ R) σ₂ i j := fun i j ↦ by
    ext v
    refine ext_inner_left ℂ fun u ↦ ?_
    simp [blockEntry_inner, add_apply, inner_add_right]
  simp_rw [hbe, map_add, TensorProduct.mapL_add_right, Finset.sum_add_distrib]

theorem tensorIdLeft_smul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (c : ℂ) (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)) :
    tensorIdLeft Φ R (c • σ) = c • tensorIdLeft Φ R σ := by
  dsimp only [tensorIdLeft]
  have hbe : ∀ i j, blockEntry (stdOrthonormalBasis ℂ R) (c • σ) i j =
      c • blockEntry (stdOrthonormalBasis ℂ R) σ i j := fun i j ↦ by
    ext v
    refine ext_inner_left ℂ fun u ↦ ?_
    simp [blockEntry_inner, smul_apply, inner_smul_right]
  simp_rw [hbe, map_smul, TensorProduct.mapL_smul_right, Finset.smul_sum]

/-- A linear map $\Phi : \mathcal{L}(H_1) \to \mathcal{L}(H_2)$ is a quantum channel (CPTP map)
if it is trace-preserving and completely positive. -/
def IsQuantumChannel {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  (∀ σ, LinearMap.trace ℂ H₂ (Φ σ).toLinearMap = LinearMap.trace ℂ H₁ σ.toLinearMap) ∧
    (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)), 0 ≤ σ → 0 ≤ tensorIdLeft Φ R σ)

theorem isQuantumChannel_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsQuantumChannel Φ ↔
      (∀ σ, LinearMap.trace ℂ H₂ (Φ σ).toLinearMap = LinearMap.trace ℂ H₁ σ.toLinearMap) ∧
      (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (σ : (R ⊗[ℂ] H₁) →L[ℂ] (R ⊗[ℂ] H₁)), 0 ≤ σ → 0 ≤ tensorIdLeft Φ R σ) :=
  Iff.rfl

/-- The maximally entangled state
$\ket{\phi_n} = 2^{-n/2} \sum_{y \in \mathbb{F}_2^n} \ket{y} \otimes \ket{y}$ on
$(\mathbb{C}^2)^{\otimes n} \otimes (\mathbb{C}^2)^{\otimes n}$. -/
noncomputable def maxEntangledKet (n : ℕ) : QubitVec n ⊗[ℂ] QubitVec n :=
  (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ •
    ∑ y : Fin n → ZMod 2, compKet y ⊗ₜ[ℂ] compKet y

/-- The Choi–Jamiołkowski state
$\rho_\Phi = (\mathrm{Id}_A \otimes \Phi)(\ket{\phi_n}\bra{\phi_n})$ on
$(\mathbb{C}^2)^{\otimes n} \otimes H_2$. -/
noncomputable def choiState {n : ℕ} {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂]
    (Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (QubitVec n ⊗[ℂ] H₂) →L[ℂ] (QubitVec n ⊗[ℂ] H₂) :=
  tensorIdLeft Φ (QubitVec n)
    (InnerProductSpace.rankOne ℂ (maxEntangledKet n) (maxEntangledKet n))

theorem choiState_eq_sum {n : ℕ} {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂]
    (Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    choiState Φ =
      ((2 ^ n : ℂ)⁻¹) • ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
          (Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) := by
  have hsqrt_inv :
      (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ = ((2 ^ n : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hstar :
      starRingEnd ℂ (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ = (Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hrank :
      InnerProductSpace.rankOne ℂ (maxEntangledKet n) (maxEntangledKet n) =
        ((2 ^ n : ℂ)⁻¹) • ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (InnerProductSpace.rankOne ℂ (compKet y) (compKet y')) := by
    rw [maxEntangledKet]
    ext v
    simp only [smul_apply, sum_apply, InnerProductSpace.rankOne_apply, inner_smul_left, hstar]
    have hcoeff :
        ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ *
            ⟪∑ y : Fin n → ZMod 2, compKet y ⊗ₜ[ℂ] compKet y, v⟫_ℂ) •
          ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹ •
            ∑ y : Fin n → ZMod 2, compKet y ⊗ₜ[ℂ] compKet y) =
          ((2 ^ n : ℂ)⁻¹) •
            (⟪∑ y : Fin n → ZMod 2, compKet y ⊗ₜ[ℂ] compKet y, v⟫_ℂ •
              ∑ y : Fin n → ZMod 2, compKet y ⊗ₜ[ℂ] compKet y) := by
      rw [smul_smul, smul_smul, ← hsqrt_inv]
      ring_nf
    rw [hcoeff]
    clear hcoeff
    congr 1
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.mapL_tmul, InnerProductSpace.rankOne_apply, TensorProduct.inner_tmul,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, sum_inner]
      rw [Finset.sum_smul]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [mul_comm]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, inner_add_right, add_smul, Finset.sum_add_distrib]
      rw [hv₁, hv₂]
  rw [choiState, hrank, tensorIdLeft_smul]
  congr 1
  have hsum1 : ∀ s : Finset (Fin n → ZMod 2),
      tensorIdLeft Φ (QubitVec n) (∑ y ∈ s, ∑ y' : Fin n → ZMod 2,
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
          (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) =
        ∑ y ∈ s, tensorIdLeft Φ (QubitVec n) (∑ y' : Fin n → ZMod 2,
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := tensorIdLeft_smul Φ (QubitVec n) 0 0
      simp only [zero_smul] at h0
      exact h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorIdLeft_add, ih]
  rw [hsum1]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum2 : ∀ s : Finset (Fin n → ZMod 2),
      tensorIdLeft Φ (QubitVec n) (∑ y' ∈ s,
        TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
          (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) =
        ∑ y' ∈ s, tensorIdLeft Φ (QubitVec n)
          (TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := tensorIdLeft_smul Φ (QubitVec n) 0 0
      simp only [zero_smul] at h0
      exact h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorIdLeft_add, ih]
  rw [hsum2]
  refine Finset.sum_congr rfl fun y' _ ↦ tensorIdLeft_mapL Φ (QubitVec n) _ _

/-- If $\Phi$ is a quantum channel, then its Choi–Jamiołkowski state $\rho_\Phi$ is a density
operator. -/
theorem isDensityOp_choiState {n : ℕ} {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (hΦ : IsQuantumChannel Φ) : IsDensityOp (choiState Φ) := by
  refine ⟨?_, ?_⟩
  · exact hΦ.2 (QubitVec n) _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self _))
  · rw [choiState_eq_sum, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    simp only [ContinuousLinearMap.toLinearMap_sum, map_sum, trace_mapL,
      InnerProductSpace.trace_rankOne, inner_compKet, hΦ.1]
    have hsum :
        (∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          (if y' = y then (1 : ℂ) else 0) * (if y' = y then (1 : ℂ) else 0)) = (2 ^ n : ℂ) := by
      have h1 :
          (∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
            (if y' = y then (1 : ℂ) else 0) * (if y' = y then (1 : ℂ) else 0)) =
            ∑ _y : Fin n → ZMod 2, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ y))
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast
      rfl
    rw [hsum, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]

/-- Choi–Jamiołkowski expectation identity on coset states: since coset states have real
computational-basis entries,
$\mathrm{Tr}[(\ket{W_{x,z}}\bra{W_{x,z}} \otimes M)\rho_\Phi] =
2^{-n} \mathrm{Tr}[M \, \Phi(\ket{W_{x,z}}\bra{W_{x,z}})]$. -/
theorem choiJamiolkowski_coset_eq {n k : ℕ} {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (Φ : (QubitVec n →L[ℂ] QubitVec n) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (W : BinSubspace n k) (x z : Fin n → ZMod 2) (M : H₂ →L[ℂ] H₂) :
    LinearMap.trace ℂ (QubitVec n ⊗[ℂ] H₂)
        ((TensorProduct.mapL
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) M) ∘L
          choiState Φ).toLinearMap =
      (2 ^ n : ℂ)⁻¹ *
        LinearMap.trace ℂ H₂ (M ∘L Φ
          (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))).toLinearMap := by
  classical
  let c : (Fin n → ZMod 2) → ℂ := fun y ↦
    if y - x ∈ W.submodule then (Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹ * bitPhase (z ⬝ᵥ (y - x)) else 0
  have hc_real : ∀ y, starRingEnd ℂ (c y) = c y := fun y ↦ by
    dsimp only [c]
    split_ifs
    · rw [map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_apply, star_bitPhase]
    · exact map_zero (starRingEnd ℂ)
  have hket : cosetState W x z = ∑ y : Fin n → ZMod 2, c y • compKet y := by
    rw [← sum_compKet_smul (cosetState W x z)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [c]
    rw [← inner_compKet_left, cosetState_def]
    simp only [inner_smul_right, inner_sum, inner_compKet, mul_ite, mul_one, mul_zero]
    split_ifs with hyx
    · let vTarget : W.submodule := ⟨y - x, hyx⟩
      have hsum :
          (∑ u : W.submodule, if y = x + u.1 then bitPhase (z ⬝ᵥ u.1) else 0) =
            bitPhase (z ⬝ᵥ (y - x)) := by
        rw [Finset.sum_eq_single vTarget]
        · exact ite_eq_left (add_sub_cancel x y).symm
        · intro u _ hne
          exact ite_eq_right fun heq ↦ hne (Subtype.ext (eq_sub_of_add_eq' heq.symm))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ vTarget))
      rw [hsum]
    · have hsum :
          (∑ u : W.submodule, if y = x + u.1 then bitPhase (z ⬝ᵥ u.1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun heq ↦ hyx ?_
        rw [← eq_sub_of_add_eq' heq.symm]
        exact u.2
      rw [hsum, mul_zero]
  have hrank_ket :
      InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z) =
        ∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
          (c u * c v) • InnerProductSpace.rankOne ℂ (compKet u) (compKet v) := by
    rw [hket, map_sum]
    have hstep : ∀ v : Fin n → ZMod 2,
        (InnerProductSpace.rankOne ℂ (∑ u : Fin n → ZMod 2, c u • compKet u)) (c v • compKet v) =
          ∑ u : Fin n → ZMod 2,
            (c u * c v) • InnerProductSpace.rankOne ℂ (compKet u) (compKet v) := by
      intro v
      rw [ContinuousLinearMap.map_smulₛₗ, hc_real v, map_sum, sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, smul_apply, smul_smul, mul_comm]
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [choiState_eq_sum]
  let P := TensorProduct.mapL
    (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z)) M
  have hmul :
      P ∘L ((2 ^ n : ℂ)⁻¹ • ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y')))) =
        (2 ^ n : ℂ)⁻¹ • ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          P ∘L TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))) := by
    change P * ((2 ^ n : ℂ)⁻¹ • _) =
      (2 ^ n : ℂ)⁻¹ • ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
        P * TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
          (Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y')))
    rw [Algebra.mul_smul_comm]
    congr 1
    simp_rw [Finset.mul_sum]
  rw [hmul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  congr 1
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hLHS :
      (∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
        LinearMap.trace ℂ (QubitVec n ⊗[ℂ] H₂)
          (P ∘L TensorProduct.mapL (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))
            (Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y')))).toLinearMap) =
        ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          (c y * c y') *
            LinearMap.trace ℂ H₂
              (M ∘L Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))).toLinearMap := by
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [P]
    rw [← TensorProduct.mapL_comp, trace_mapL, trace_comp_rankOne,
      InnerProductSpace.rankOne_apply]
    have hinner :
        ⟪compKet y', ⟪cosetState W x z, compKet y⟫_ℂ • cosetState W x z⟫_ℂ = c y * c y' := by
      rw [inner_smul_right, ← inner_conj_symm (cosetState W x z) (compKet y), hket]
      simp only [inner_sum, inner_smul_right, inner_compKet, map_sum, map_mul, hc_real]
      rw [Finset.sum_eq_single y, Finset.sum_eq_single y']
      · simp
      · intro v _ hv
        rw [ite_eq_right hv.symm, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ y'))
      · intro u _ hu
        rw [ite_eq_right hu.symm, map_zero, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ y))
    rw [hinner]
  have hRHS :
      LinearMap.trace ℂ H₂
        (M ∘L Φ (InnerProductSpace.rankOne ℂ (cosetState W x z) (cosetState W x z))).toLinearMap =
        ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
          (c y * c y') *
            LinearMap.trace ℂ H₂
              (M ∘L Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))).toLinearMap := by
    rw [hrank_ket, map_sum]
    have hsum_in : ∀ u : Fin n → ZMod 2,
        Φ (∑ v : Fin n → ZMod 2,
            (c u * c v) • InnerProductSpace.rankOne ℂ (compKet u) (compKet v)) =
          ∑ v : Fin n → ZMod 2,
            (c u * c v) • Φ (InnerProductSpace.rankOne ℂ (compKet u) (compKet v)) := by
      intro u
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ map_smul _ _ _
    simp_rw [hsum_in]
    change LinearMap.trace ℂ H₂
      (M * ∑ u, ∑ v,
        (c u * c v) • Φ (InnerProductSpace.rankOne ℂ (compKet u) (compKet v))).toLinearMap =
      ∑ y : Fin n → ZMod 2, ∑ y' : Fin n → ZMod 2,
        (c y * c y') *
          LinearMap.trace ℂ H₂
            (M * Φ (InnerProductSpace.rankOne ℂ (compKet y) (compKet y'))).toLinearMap
    simp_rw [Finset.mul_sum, Algebra.mul_smul_comm, ContinuousLinearMap.toLinearMap_sum,
      ContinuousLinearMap.toLinearMap_smul, map_sum, map_smul, smul_eq_mul]
  exact hLHS.trans hRHS.symm

end ChannelsAndChoiJamiolkowski

section PurificationAndNaimarkDilation

/-- Purification of any finite-dimensional density operator $\rho$ on $H$: there exist
$m \in \mathbb{N}$ and a unit pure state $\ket{\Psi} \in H \otimes \mathbb{C}^m$ such that
$\mathrm{Tr}(M \rho) = \bra{\Psi} (M \otimes \mathrm{Id}) \ket{\Psi}$ for all
$M \in \mathcal{L}(H)$. -/
theorem exists_purification {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    ∃ (m : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)),
      ‖Ψ‖ = 1 ∧
      ∀ M : H →L[ℂ] H,
        LinearMap.trace ℂ H (M ∘L ρ).toLinearMap =
          ⟪Ψ, (TensorProduct.mapL M
            (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))) Ψ⟫_ℂ := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hpos
  let eE := EuclideanSpace.basisFun (Fin m) ℂ
  let Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin m) := ∑ i : Fin m, u i ⊗ₜ[ℂ] eE i
  have hexp : ∀ M : H →L[ℂ] H,
      LinearMap.trace ℂ H (M ∘L ρ).toLinearMap =
        ⟪Ψ, (TensorProduct.mapL M (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))) Ψ⟫_ℂ := by
    intro M
    have hL : LinearMap.trace ℂ H (M ∘L ρ).toLinearMap = ∑ i : Fin m, ⟪u i, M (u i)⟫_ℂ := by
      rw [hu]
      change LinearMap.trace ℂ H
        (M * ∑ i, InnerProductSpace.rankOne ℂ (u i) (u i)).toLinearMap = _
      simp_rw [Finset.mul_sum, ContinuousLinearMap.toLinearMap_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change LinearMap.trace ℂ H (M ∘L InnerProductSpace.rankOne ℂ (u i) (u i)).toLinearMap = _
      exact trace_comp_rankOne M (u i) (u i)
    have hR :
        ⟪Ψ, (TensorProduct.mapL M (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)))) Ψ⟫_ℂ =
          ∑ i : Fin m, ⟪u i, M (u i)⟫_ℂ := by
      dsimp only [Ψ]
      simp only [map_sum, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply,
        sum_inner, inner_sum, TensorProduct.inner_tmul, eE.inner_eq_ite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    exact hL.trans hR.symm
  have hnorm_sq : ‖Ψ‖ ^ 2 = 1 := by
    have h1 := hexp (ContinuousLinearMap.id ℂ H)
    rw [ContinuousLinearMap.id_comp, hρ.2, TensorProduct.mapL_id_id,
      ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖Ψ‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      exact h1.symm
    exact Complex.ofReal_inj.mp h2
  have hnorm : ‖Ψ‖ = 1 := by
    nlinarith [norm_nonneg Ψ]
  exact ⟨m, Ψ, hnorm, hexp⟩

private noncomputable def naimarkIsometry {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    {d : ℕ} (e : ι ≃ Fin d) {E : ι → (H →L[ℂ] H)} (hE : IsPOVM E) :
    H →ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
  let eAnc := EuclideanSpace.basisFun (Fin d) ℂ
  let S : ι → (H →L[ℂ] H) := fun i ↦ (E i).posSqrt
  have hS_adj : ∀ i, (S i).adjoint = S i := fun i ↦ ContinuousLinearMap.adjoint_posSqrt (E i)
  have hS_sq : ∀ i, S i ∘L S i = E i := fun i ↦
    ContinuousLinearMap.posSqrt_comp_posSqrt (hE.1 i)
  let Vlin : H →ₗ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
    { toFun := fun ϕ ↦ ∑ i : ι, (S i ϕ) ⊗ₜ[ℂ] eAnc (e i)
      map_add' := fun ϕ₁ ϕ₂ ↦ by
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c ϕ ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, TensorProduct.smul_tmul'] }
  Vlin.isometryOfInner fun ϕ₁ ϕ₂ ↦ by
    classical
    dsimp only [Vlin]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, TensorProduct.inner_tmul,
      eAnc.inner_eq_ite, e.injective.eq_iff]
    have hsum :
        (∑ x : ι, ∑ i : ι, ⟪S i ϕ₁, S x ϕ₂⟫_ℂ * if i = x then (1 : ℂ) else 0) =
          ∑ x : ι, ⟪S x ϕ₁, S x ϕ₂⟫_ℂ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left rfl, mul_one]
      · intro i _ hi
        rw [ite_eq_right hi, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ x))
    rw [hsum]
    have hE_sum : (∑ x : ι, ⟪S x ϕ₁, S x ϕ₂⟫_ℂ) = ∑ x : ι, ⟪ϕ₁, E x ϕ₂⟫_ℂ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, hS_adj x, ← ContinuousLinearMap.comp_apply,
        hS_sq x]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hE.1 x)).isSymmetric ϕ₁ ϕ₂
    rw [hE_sum, ← inner_sum]
    have hid := congrArg (fun T : H →L[ℂ] H ↦ T ϕ₂) hE.2
    simp only [sum_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid]

private lemma extend_isometry_to_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} (hd : 0 < d)
    (V : H →ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d))) :
    ∃ U : (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) ≃ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)),
      ∀ ϕ : H, U (ϕ ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin d) ℂ ⟨0, hd⟩) = V ϕ := by
  let eAnc := EuclideanSpace.basisFun (Fin d) ℂ
  let ket0 := eAnc ⟨0, hd⟩
  let eH := stdOrthonormalBasis ℂ H
  let b := eH.tensorProduct eAnc
  let j0 : Fin d := ⟨0, hd⟩
  let s : Set (Fin (Module.finrank ℂ H) × Fin d) := {p | p.2 = j0}
  let v : Fin (Module.finrank ℂ H) × Fin d → (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
    fun p ↦ V (eH p.1)
  have hv_orth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    have hp₁2 : p₁.2 = j0 := hp₁
    have hp₂2 : p₂.2 = j0 := hp₂
    simp only [Set.domRestrict_apply, v, LinearIsometry.inner_map_map, eH.inner_eq_ite]
    by_cases h1 : p₁.1 = p₂.1
    · have hp_eq : p₁ = p₂ := Prod.ext h1 (hp₁2.trans hp₂2.symm)
      have hsub : (⟨p₁, hp₁⟩ : s) = ⟨p₂, hp₂⟩ := Subtype.ext hp_eq
      rw [ite_eq_left h1, ite_eq_left hsub]
    · have hsub : (⟨p₁, hp₁⟩ : s) ≠ ⟨p₂, hp₂⟩ := fun h ↦ h1 (congrArg (fun x ↦ x.1.1) h)
      rw [ite_eq_right h1, ite_eq_right hsub]
  have hcard :
      Module.finrank ℂ (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) =
        Fintype.card (Fin (Module.finrank ℂ H) × Fin d) := by
    rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b', hb'⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) ≃ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
    b.equiv b' (Equiv.refl _)
  refine ⟨U, fun ϕ ↦ ?_⟩
  have hϕ : ϕ = ∑ k : Fin (Module.finrank ℂ H), ⟪eH k, ϕ⟫_ℂ • eH k := by
    conv_lhs => rw [← eH.sum_repr ϕ]
    simp_rw [eH.repr_apply_apply]
  conv_lhs => rw [hϕ]
  simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul, map_sum]
  conv_rhs => rw [hϕ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.tmul_smul, map_smul, map_smul]
  refine congrArg (fun z : H ⊗[ℂ] EuclideanSpace ℂ (Fin d) ↦ ⟪eH k, ϕ⟫_ℂ • z) ?_
  have hb_eq : eH k ⊗ₜ[ℂ] ket0 = b (k, j0) := by
    simp [b, ket0, j0, OrthonormalBasis.tensorProduct_apply']
  have hU_b : U (b (k, j0)) = b' (k, j0) := by simp [U]
  rw [hb_eq, hU_b]
  exact hb' (k, j0) rfl

/-- Unitary Naimark dilation of a finite-dimensional POVM $\{E_i\}_{i \in \iota}$ on $H$: given any
bijection $e : \iota \simeq \mathrm{Fin}\,d$ with $0 < d$, there exists a unitary
$U$ on $H \otimes \mathbb{C}^d$ such that conjugating the computational ancilla PVM by $U$ yields a
PVM $\{\widehat{E}_i\}_{i \in \iota}$ on $H \otimes \mathbb{C}^d$ satisfying
$\bra{\phi_1 \otimes 0} \widehat{E}_i \ket{\phi_2 \otimes 0} = \bra{\phi_1} E_i \ket{\phi_2}$ for
all $\phi_1, \phi_2 \in H$. -/
theorem exists_unitary_naimark_dilation {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {d : ℕ} [Fintype ι]
    (hd : 0 < d) (e : ι ≃ Fin d) {E : ι → (H →L[ℂ] H)} (hE : IsPOVM E) :
    ∃ U : (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) ≃ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)),
      let eAnc := EuclideanSpace.basisFun (Fin d) ℂ
      let ket0 := eAnc ⟨0, hd⟩
      let P : ι → ((H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →L[ℂ]
          (H ⊗[ℂ] EuclideanSpace ℂ (Fin d))) := fun i ↦
        U.symm.toContinuousLinearMap ∘L
          TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
            (InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i))) ∘L
          U.toContinuousLinearMap
      IsPVM P ∧
        ∀ (i : ι) (ϕ₁ ϕ₂ : H), ⟪ϕ₁ ⊗ₜ[ℂ] ket0, P i (ϕ₂ ⊗ₜ[ℂ] ket0)⟫_ℂ = ⟪ϕ₁, E i ϕ₂⟫_ℂ := by
  classical
  let eAnc := EuclideanSpace.basisFun (Fin d) ℂ
  let ket0 := eAnc ⟨0, hd⟩
  let V := naimarkIsometry e hE
  obtain ⟨U, hU_ket0⟩ := extend_isometry_to_unitary hd V
  let S : ι → (H →L[ℂ] H) := fun i ↦ (E i).posSqrt
  have hS_adj : ∀ i, (S i).adjoint = S i := fun i ↦ ContinuousLinearMap.adjoint_posSqrt (E i)
  have hS_sq : ∀ i, S i ∘L S i = E i := fun i ↦
    ContinuousLinearMap.posSqrt_comp_posSqrt (hE.1 i)
  refine ⟨U, ?_⟩
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    let Q : (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →L[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
        (InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i)))
    have hQ : IsStarProjection Q :=
      isStarProjection_mapL (isStarProjection_id H)
        (isStarProjection_rankOne_self (eAnc.orthonormal.1 (e i)))
    have hUadj : U.symm.toContinuousLinearMap = U.toContinuousLinearMap.adjoint := by
      ext z
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (U.inner_map_eq_flip w z).symm
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      change (U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap) ∘L
          (U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap) =
        U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap
      have hUU : U.toContinuousLinearMap ∘L U.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ _ := by ext z; simp
      calc
        (U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap) ∘L
            (U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap)
            = U.symm.toContinuousLinearMap ∘L Q ∘L
                (U.toContinuousLinearMap ∘L U.symm.toContinuousLinearMap) ∘L Q ∘L
                U.toContinuousLinearMap := by simp only [ContinuousLinearMap.comp_assoc]
        _ = U.symm.toContinuousLinearMap ∘L (Q ∘L Q) ∘L U.toContinuousLinearMap := by
            rw [hUU, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
        _ = U.symm.toContinuousLinearMap ∘L Q ∘L U.toContinuousLinearMap := by
            have hQQ : Q ∘L Q = Q := hQ.isIdempotentElem.eq
            rw [hQQ]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, hQ.isSelfAdjoint.adjoint_eq, hUadj,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  · intro i j hij
    let Q : ι → ((H ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →L[ℂ]
        (H ⊗[ℂ] EuclideanSpace ℂ (Fin d))) := fun k ↦
      TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
        (InnerProductSpace.rankOne ℂ (eAnc (e k)) (eAnc (e k)))
    have hQQ : Q i ∘L Q j = 0 := by
      dsimp only [Q]
      rw [← TensorProduct.mapL_comp, ContinuousLinearMap.id_comp]
      have hrank0 :
          InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i)) ∘L
            InnerProductSpace.rankOne ℂ (eAnc (e j)) (eAnc (e j)) = 0 := by
        ext z
        simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
          inner_smul_right, eAnc.inner_eq_ite, e.injective.eq_iff, ite_eq_right hij, mul_zero,
          zero_smul, zero_apply]
      rw [hrank0, TensorProduct.mapL_zero_right]
    have hUU : U.toContinuousLinearMap ∘L U.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ _ := by ext z; simp
    calc
      (U.symm.toContinuousLinearMap ∘L Q i ∘L U.toContinuousLinearMap) ∘L
          (U.symm.toContinuousLinearMap ∘L Q j ∘L U.toContinuousLinearMap)
          = U.symm.toContinuousLinearMap ∘L Q i ∘L
              (U.toContinuousLinearMap ∘L U.symm.toContinuousLinearMap) ∘L Q j ∘L
              U.toContinuousLinearMap := by simp only [ContinuousLinearMap.comp_assoc]
      _ = U.symm.toContinuousLinearMap ∘L (Q i ∘L Q j) ∘L U.toContinuousLinearMap := by
          rw [hUU, ContinuousLinearMap.id_comp]
          simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by
          rw [hQQ]
          ext z
          simp
  · have hsum_rank :
        (∑ i : ι, InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i))) =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) := by
      rw [← sum_rankOne_orthonormalBasis eAnc]
      exact Fintype.sum_equiv e
        (fun i ↦ InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i)))
        (fun k ↦ InnerProductSpace.rankOne ℂ (eAnc k) (eAnc k))
        fun i ↦ rfl
    have hsum_map :
        (∑ i : ι, TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
            (InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i)))) =
          TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
            (∑ i : ι, InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i))) := by
      symm
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, TensorProduct.mapL_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]
    change ∑ i : ι, (U.symm.toContinuousLinearMap *
        TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
          (InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i))) *
        U.toContinuousLinearMap) = _
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_map, hsum_rank, TensorProduct.mapL_id_id]
    ext z
    simp
  · intro i ϕ₁ ϕ₂
    have hUadj :
        ∀ w z : H ⊗[ℂ] EuclideanSpace ℂ (Fin d),
          ⟪w, U.symm.toContinuousLinearMap z⟫_ℂ = ⟪U w, z⟫_ℂ := fun w z ↦
      (U.inner_map_eq_flip w z).symm
    simp only [ContinuousLinearMap.comp_apply]
    rw [hUadj]
    change ⟪U (ϕ₁ ⊗ₜ[ℂ] ket0),
      (TensorProduct.mapL (ContinuousLinearMap.id ℂ H)
        (InnerProductSpace.rankOne ℂ (eAnc (e i)) (eAnc (e i))))
        (U (ϕ₂ ⊗ₜ[ℂ] ket0))⟫_ℂ = _
    rw [hU_ket0 ϕ₁, hU_ket0 ϕ₂]
    dsimp only [V, naimarkIsometry, eAnc]
    rw [LinearMap.coe_isometryOfInner]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, TensorProduct.mapL_tmul,
      ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, sum_inner, inner_sum,
      TensorProduct.inner_tmul, inner_smul_right,
      (EuclideanSpace.basisFun (Fin d) ℂ).inner_eq_ite, e.injective.eq_iff]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      rw [← ContinuousLinearMap.adjoint_inner_left, hS_adj i, ← ContinuousLinearMap.comp_apply,
        hS_sq i]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hE.1 i)).isSymmetric ϕ₁ ϕ₂
    · intro j _ hj
      simp only [ite_eq_right hj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right hj.symm, zero_mul, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

end PurificationAndNaimarkDilation

section DensityTraceBounds

/-- For a density operator $\rho$ and a positive semidefinite operator $M$ on a finite-dimensional
complex Hilbert space, $\mathrm{Tr}(M \rho)$ is real and nonnegative. -/
theorem trace_comp_densityOp_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ M : H →L[ℂ] H} (hρ : IsDensityOp ρ) (hM : 0 ≤ M) :
    (LinearMap.trace ℂ H (M ∘L ρ).toLinearMap).im = 0 ∧
      0 ≤ (LinearMap.trace ℂ H (M ∘L ρ).toLinearMap).re := by
  classical
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1)
  have hcomp :
      M ∘L (∑ r : Fin m, InnerProductSpace.rankOne ℂ (u r) (u r)) =
        ∑ r : Fin m, M ∘L InnerProductSpace.rankOne ℂ (u r) (u r) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  rw [hcomp, ContinuousLinearMap.toLinearMap_sum, map_sum]
  simp_rw [trace_comp_rankOne]
  have hpos := (ContinuousLinearMap.isPositive_iff_complex M).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hM)
  refine ⟨?_, ?_⟩
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have him : (⟪M (u r), u r⟫_ℂ).im = 0 := by
      have h1 := congrArg Complex.im (hpos (u r)).1
      simpa using h1.symm
    rw [← inner_conj_symm (u r) (M (u r)), Complex.conj_im, him, neg_zero]
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    simpa [inner_re_symm (𝕜 := ℂ)] using (hpos (u r)).2

/-- For any density operator $\rho$ and operator $M$ on a finite-dimensional complex Hilbert space,
$\mathrm{Re}\,\mathrm{Tr}(M \rho) \le \|M\|$. -/
theorem trace_comp_densityOp_re_le_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) (M : H →L[ℂ] H) :
    (LinearMap.trace ℂ H (M ∘L ρ).toLinearMap).re ≤ ‖M‖ := by
  classical
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1)
  have htr1 : (∑ r : Fin m, ‖u r‖ * ‖u r‖) = 1 := by
    have htr := congrArg Complex.re hρ.2
    rw [ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum, Complex.one_re] at htr
    refine (htr.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)).symm
    simp [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, sq]
  have hcomp :
      M ∘L (∑ r : Fin m, InnerProductSpace.rankOne ℂ (u r) (u r)) =
        ∑ r : Fin m, M ∘L InnerProductSpace.rankOne ℂ (u r) (u r) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  rw [hcomp, ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum]
  simp_rw [trace_comp_rankOne]
  calc
    ∑ r : Fin m, (⟪u r, M (u r)⟫_ℂ).re
        ≤ ∑ r : Fin m, ‖⟪u r, M (u r)⟫_ℂ‖ :=
          Finset.sum_le_sum fun r _ ↦ Complex.re_le_norm _
    _ ≤ ∑ r : Fin m, ‖u r‖ * ‖M (u r)‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_inner_le_norm _ _
    _ ≤ ∑ r : Fin m, ‖u r‖ * (‖M‖ * ‖u r‖) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (M.le_opNorm (u r)) (norm_nonneg _)
    _ = ‖M‖ * ∑ r : Fin m, ‖u r‖ * ‖u r‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ‖M‖ := by rw [htr1, mul_one]

end DensityTraceBounds

end Papers.arxiv_2501_17736

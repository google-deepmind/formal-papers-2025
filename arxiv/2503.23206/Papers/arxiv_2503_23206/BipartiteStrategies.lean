module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.Defs
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Arbitrary-State Bipartite Quantum Strategies and Schmidt-Operator Foundations

This module formalizes the full arbitrary-state bipartite quantum strategy model of Section 2.2
of Banakh, Ciardo, Kozik, and Tułowiecki, *Classical Simulation of Quantum CSP Strategies*
(`arXiv:2503.23206v1`), together with basis transpose, Schmidt operators, and the maximally
entangled lift:

1. **Arbitrary-state bipartite quantum strategies (`BipartiteQuantumStrategy`)**:
   - Alice and Bob share a normalized bipartite state vector $\psi \in H \otimes_{\mathbb{C}} H$
     ($\|\psi\| = 1$) and apply PVMs $\mathcal{A}^{(R,\mathbf{x})} \in \mathrm{PVM}_H$ on
     $Y^{\mathrm{ar}(R)}$ and $\mathcal{B}^{(x)} \in \mathrm{PVM}_H(Y)$ via Born-rule expectations
     $\langle \psi, (A^{(R,\mathbf{x})}_{\mathbf{y}} \otimes B^{(x)}_y)\psi \rangle_{\mathbb{C}}$.
2. **Operator transpose and Schmidt operator**:
   - Basis transpose `transposeOp` and `PVM.transpose`.
   - Schmidt operator `schmidtOp b ψ : H →ₗ[ℂ] H`, proving
     `inner_tensorProduct_map_eq_zero_iff_schmidtOp` and `trace_schmidtOp_adjoint_mul_self`.
3. **Maximally entangled embedding and dimension-bounded lift**:
   - `bipartiteQuantumCSP_of_homomorphic_dim_le` for any rank $1 \le r \le \dim_{\mathbb{C}}(H)$
     and `quantumCSP_subset_bipartiteQuantumCSP`.

## Main declarations

- `Papers.arxiv_2503_23206.BipartiteQuantumStrategy`
- `Papers.arxiv_2503_23206.bipartiteQuantumCSP`
- `Papers.arxiv_2503_23206.transposeOp`, `Papers.arxiv_2503_23206.PVM.transpose`
- `Papers.arxiv_2503_23206.schmidtOp`,
  `Papers.arxiv_2503_23206.inner_tensorProduct_map_eq_zero_iff_schmidtOp`,
  `Papers.arxiv_2503_23206.trace_schmidtOp_adjoint_mul_self`
- `Papers.arxiv_2503_23206.bipartiteQuantumCSP_of_homomorphic_dim_le`,
  `Papers.arxiv_2503_23206.quantumCSP_subset_bipartiteQuantumCSP`
-/

public section

open scoped InnerProductSpace ComplexOrder TensorProduct

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Arbitrary-State Bipartite Quantum Strategies -/

/-- An arbitrary-state bipartite quantum strategy for the $\mathbf{X}, \mathbf{Y}$ game over a
finite-dimensional complex Hilbert space $H$ consists of a unit state vector
$\psi \in H \otimes_{\mathbb{C}} H$ ($\|\psi\| = 1$), variable PVMs
$\mathcal{B}^{(x)} \in \mathrm{PVM}_H(Y)$ for Bob, and constraint-tuple PVMs
$\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_H(Y^{\mathrm{ar}(R)})$ for Alice. -/
structure BipartiteQuantumStrategy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ)
    [Fintype Y.Carrier] where
  /-- Shared normalized bipartite quantum state $\psi \in H \otimes_{\mathbb{C}} H$. -/
  psi : H ⊗[ℂ] H
  /-- Unit-norm condition $\|\psi\| = 1$. -/
  norm_psi : ‖psi‖ = 1
  /-- Bob's variable measurements $\mathcal{B}^{(x)} \in \mathrm{PVM}_H(Y)$. -/
  B : X.Carrier → PVM H Y.Carrier
  /-- Alice's constraint measurements
  $\mathcal{A}^{(R, \mathbf{x})} \in \mathrm{PVM}_H(Y^{\mathrm{ar}(R)})$. -/
  A : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) → PVM H (Fin (σ.arity R) → Y.Carrier)

/-- An arbitrary-state bipartite quantum strategy is winning (perfect) if for every
$R \in \sigma$ and $\mathbf{x} \in R^{\mathbf{X}}$, Alice produces no tuple outside $R^{\mathbf{Y}}$
with positive Born weight and Alice and Bob agree on every coordinate $x_i$ with probability $1$. -/
def BipartiteQuantumStrategy.IsWinning {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} {X Y : RelStructure σ} [Fintype Y.Carrier]
    (S : BipartiteQuantumStrategy H X Y) : Prop :=
  ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
    (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
      ⟪S.psi, TensorProduct.map ((S.A R x).E y) LinearMap.id S.psi⟫_ℂ = 0) ∧
    (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
      z i ≠ y →
      ⟪S.psi, TensorProduct.map ((S.A R x).E z) ((S.B (x i)).E y) S.psi⟫_ℂ = 0)

@[simp, grind =]
lemma BipartiteQuantumStrategy.isWinning_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {σ : RelSignature} {X Y : RelStructure σ}
    [Fintype Y.Carrier] (S : BipartiteQuantumStrategy H X Y) :
    S.IsWinning ↔
      ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R →
        (∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R →
          ⟪S.psi, TensorProduct.map ((S.A R x).E y) LinearMap.id S.psi⟫_ℂ = 0) ∧
        (∀ (i : Fin (σ.arity R)) (y : Y.Carrier) (z : Fin (σ.arity R) → Y.Carrier),
          z i ≠ y →
          ⟪S.psi, TensorProduct.map ((S.A R x).E z) ((S.B (x i)).E y) S.psi⟫_ℂ = 0) :=
  Iff.rfl

/-- The arbitrary-state bipartite quantum CSP $\mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y})$,
consisting of all $\sigma$-structures $\mathbf{X}$ admitting a winning `BipartiteQuantumStrategy`
over $H$. -/
def bipartiteQuantumCSP (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] : Set (RelStructure σ) :=
  {X | ∃ S : BipartiteQuantumStrategy H X Y, S.IsWinning}

@[simp, grind =]
lemma mem_bipartiteQuantumCSP_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {σ : RelSignature} (X Y : RelStructure σ) [Fintype Y.Carrier] :
    X ∈ bipartiteQuantumCSP H Y ↔ ∃ S : BipartiteQuantumStrategy H X Y, S.IsWinning :=
  Iff.rfl

/-! ## Section 2: Basis Transpose and Schmidt Operator Identities -/

section OperatorTransposeAndSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma inner_orthonormal_eq_ite {ι : Type*} [DecidableEq ι] {v : ι → H}
    (hv : Orthonormal ℂ v) (i j : ι) :
    ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact inner_self_eq_one_of_norm_eq_one (hv.1 i)
  · exact hv.2 h

/-- Basis-dependent transpose $Q^{\mathsf{T}}$ of $Q : H \to_{\mathbb{C}} H$ with respect to an
orthonormal basis $b$, satisfying
$\langle b_i, Q^{\mathsf{T}} b_j \rangle = \langle b_j, Q b_i \rangle$. -/
noncomputable def transposeOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (Q : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  b.toBasis.constr ℂ fun j => ∑ k : Fin d, ⟪b j, Q (b k)⟫_ℂ • b k

lemma transposeOp_apply_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (Q : H →ₗ[ℂ] H) (j : Fin d) :
    transposeOp b Q (b j) = ∑ k : Fin d, ⟪b j, Q (b k)⟫_ℂ • b k := by
  simp [transposeOp]

lemma inner_basis_transposeOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (Q : H →ₗ[ℂ] H) (i j : Fin d) :
    ⟪b i, transposeOp b Q (b j)⟫_ℂ = ⟪b j, Q (b i)⟫_ℂ := by
  rw [transposeOp_apply_basis, inner_sum]
  simp_rw [inner_smul_right, inner_orthonormal_eq_ite b.orthonormal]
  simp

private lemma eq_of_inner_basis_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    {T₁ T₂ : H →ₗ[ℂ] H} (h : ∀ i j : Fin d, ⟪b i, T₁ (b j)⟫_ℂ = ⟪b i, T₂ (b j)⟫_ℂ) :
    T₁ = T₂ := by
  refine b.toBasis.ext fun j => b.repr.injective ?_
  ext i
  simpa [OrthonormalBasis.repr_apply_apply] using h i j

@[simp]
lemma transposeOp_zero {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) :
    transposeOp b 0 = 0 :=
  eq_of_inner_basis_eq b fun i j => by simp [inner_basis_transposeOp]

@[simp]
lemma transposeOp_one {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) :
    transposeOp b 1 = 1 :=
  eq_of_inner_basis_eq b fun i j => by
    simp [inner_basis_transposeOp, inner_orthonormal_eq_ite b.orthonormal, eq_comm]

lemma transposeOp_add {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) (Q₁ Q₂ : H →ₗ[ℂ] H) :
    transposeOp b (Q₁ + Q₂) = transposeOp b Q₁ + transposeOp b Q₂ :=
  eq_of_inner_basis_eq b fun i j => by
    simp [inner_basis_transposeOp, inner_add_right]

lemma transposeOp_sum {d : ℕ} {ι : Type*} (b : OrthonormalBasis (Fin d) ℂ H)
    (s : Finset ι) (f : ι → (H →ₗ[ℂ] H)) :
    transposeOp b (∑ k ∈ s, f k) = ∑ k ∈ s, transposeOp b (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, transposeOp_add, ih, Finset.sum_insert ha]

lemma transposeOp_mul {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) (Q₁ Q₂ : H →ₗ[ℂ] H) :
    transposeOp b (Q₁ * Q₂) = transposeOp b Q₂ * transposeOp b Q₁ := by
  refine eq_of_inner_basis_eq b fun i j => ?_
  rw [inner_basis_transposeOp, mul_apply_eq_comp, mul_apply_eq_comp]
  have hQ₁ : Q₁ (Q₂ (b i)) = Q₁ (∑ k : Fin d, ⟪b k, Q₂ (b i)⟫_ℂ • b k) := by
    congr 1
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr (Q₂ (b i))).symm
  rw [hQ₁, map_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right]
  rw [transposeOp_apply_basis, map_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right, inner_basis_transposeOp, mul_comm]

lemma transposeOp_adjoint [FiniteDimensional ℂ H] {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (Q : H →ₗ[ℂ] H) :
    transposeOp b Q.adjoint = (transposeOp b Q).adjoint := by
  refine eq_of_inner_basis_eq b fun i j => ?_
  rw [inner_basis_transposeOp, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
    ← inner_conj_symm (Q (b j)) (b i), ← inner_conj_symm (transposeOp b Q (b i)) (b j),
    inner_basis_transposeOp]

lemma transposeOp_transposeOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) (Q : H →ₗ[ℂ] H) :
    transposeOp b (transposeOp b Q) = Q :=
  eq_of_inner_basis_eq b fun i j => by
    rw [inner_basis_transposeOp, inner_basis_transposeOp]

lemma isStarProjection_transposeOp [FiniteDimensional ℂ H] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H) {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) :
    IsStarProjection (transposeOp b Q) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · change transposeOp b Q * transposeOp b Q = transposeOp b Q
    rw [← transposeOp_mul, hQ.isIdempotentElem.eq]
  · change (transposeOp b Q).adjoint = transposeOp b Q
    rw [← transposeOp_adjoint]
    congr 1
    exact hQ.isSelfAdjoint

/-- Transpose a `PVM H U` entrywise in an orthonormal basis $b$. -/
noncomputable def PVM.transpose [FiniteDimensional ℂ H] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H) {U : Type*} [Fintype U] (P : PVM H U) : PVM H U where
  E u := transposeOp b (P.E u)
  isStarProjection u := isStarProjection_transposeOp b (P.isStarProjection u)
  mul_eq_zero _ _ huv := by
    rw [← transposeOp_mul, P.mul_eq_zero huv.symm, transposeOp_zero]
  sum_eq_one := by
    rw [← transposeOp_sum, P.sum_eq_one, transposeOp_one]

@[simp]
lemma PVM.transpose_E [FiniteDimensional ℂ H] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H) {U : Type*} [Fintype U] (P : PVM H U) (u : U) :
    (P.transpose b).E u = transposeOp b (P.E u) := by
  dsimp [PVM.transpose]

/-- The Schmidt operator $T \in \mathrm{End}_{\mathbb{C}}(H)$ associated with $\psi \in H \otimes H$
and orthonormal basis $b$, satisfying
$\langle b_i, T b_j \rangle = \langle b_i \otimes b_j, \psi \rangle$. -/
noncomputable def schmidtOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) : H →ₗ[ℂ] H :=
  b.toBasis.constr ℂ fun j => ∑ i : Fin d, ⟪b i ⊗ₜ[ℂ] b j, psi⟫_ℂ • b i

lemma schmidtOp_apply_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) (j : Fin d) :
    schmidtOp b psi (b j) = ∑ i : Fin d, ⟪b i ⊗ₜ[ℂ] b j, psi⟫_ℂ • b i := by
  simp [schmidtOp]

lemma inner_basis_schmidtOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) (i j : Fin d) :
    ⟪b i, schmidtOp b psi (b j)⟫_ℂ = ⟪b i ⊗ₜ[ℂ] b j, psi⟫_ℂ := by
  rw [schmidtOp_apply_basis, inner_sum]
  simp_rw [inner_smul_right, inner_orthonormal_eq_ite b.orthonormal]
  simp

private lemma tensorProduct_sum_repr {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) :
    psi = ∑ k : Fin d, ∑ l : Fin d, ⟪b k ⊗ₜ[ℂ] b l, psi⟫_ℂ • (b k ⊗ₜ[ℂ] b l) := by
  have h1 := ((b.tensorProduct b).sum_repr' psi).symm
  rw [Fintype.sum_prod_type] at h1
  simpa only [OrthonormalBasis.tensorProduct_apply] using h1

lemma inner_tensorProduct_map_eq_schmidtOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) (P Q : H →ₗ[ℂ] H) (i j : Fin d) :
    ⟪b i ⊗ₜ[ℂ] b j, TensorProduct.map P Q psi⟫_ℂ =
      ⟪b i, (P * schmidtOp b psi * transposeOp b Q) (b j)⟫_ℂ := by
  have hLHS :
      ⟪b i ⊗ₜ[ℂ] b j, TensorProduct.map P Q psi⟫_ℂ =
        ∑ k : Fin d, ∑ l : Fin d,
          ⟪b k ⊗ₜ[ℂ] b l, psi⟫_ℂ * (⟪b i, P (b k)⟫_ℂ * ⟪b j, Q (b l)⟫_ℂ) := by
    conv_lhs => rw [tensorProduct_sum_repr b psi]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, inner_sum, inner_smul_right,
      TensorProduct.inner_tmul]
  have hRHS :
      ⟪b i, (P * schmidtOp b psi * transposeOp b Q) (b j)⟫_ℂ =
        ∑ l : Fin d, ∑ k : Fin d,
          ⟪b j, Q (b l)⟫_ℂ * (⟪b k ⊗ₜ[ℂ] b l, psi⟫_ℂ * ⟪b i, P (b k)⟫_ℂ) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, transposeOp_apply_basis]
    simp only [map_sum, map_smul, schmidtOp_apply_basis, inner_sum, inner_smul_right,
      Finset.mul_sum]
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem tensorProduct_map_eq_zero_iff_schmidtOp {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    (psi : H ⊗[ℂ] H) (P Q : H →ₗ[ℂ] H) :
    TensorProduct.map P Q psi = 0 ↔ P * schmidtOp b psi * transposeOp b Q = 0 := by
  refine ⟨fun h => eq_of_inner_basis_eq b fun i j => ?_, fun h => ?_⟩
  · rw [← inner_tensorProduct_map_eq_schmidtOp, h, inner_zero_right, LinearMap.zero_apply,
      inner_zero_right]
  · refine (b.tensorProduct b).repr.injective ?_
    ext p
    rcases p with ⟨i, j⟩
    simp only [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.tensorProduct_apply,
      map_zero, WithLp.ofLp_zero, Pi.zero_apply]
    rw [inner_tensorProduct_map_eq_schmidtOp, h, LinearMap.zero_apply, inner_zero_right]

lemma isStarProjection_tensorProduct_map [FiniteDimensional ℂ H] {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (TensorProduct.map P Q) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · change TensorProduct.map P Q ∘ₗ TensorProduct.map P Q = TensorProduct.map P Q
    rw [← TensorProduct.map_comp]
    congr 1
    · exact hP.isIdempotentElem.eq
    · exact hQ.isIdempotentElem.eq
  · change (TensorProduct.map P Q).adjoint = TensorProduct.map P Q
    have hPa : P.adjoint = P := hP.isSelfAdjoint
    have hQa : Q.adjoint = Q := hQ.isSelfAdjoint
    rw [TensorProduct.adjoint_map, hPa, hQa]

theorem inner_tensorProduct_map_eq_zero_iff_schmidtOp [FiniteDimensional ℂ H] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H) (psi : H ⊗[ℂ] H) {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ⟪psi, TensorProduct.map P Q psi⟫_ℂ = 0 ↔ P * schmidtOp b psi * transposeOp b Q = 0 := by
  rw [← tensorProduct_map_eq_zero_iff_schmidtOp b psi P Q]
  have hPQ := isStarProjection_tensorProduct_map hP hQ
  have hsym : (TensorProduct.map P Q).IsSymmetric :=
    (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hPQ).isPositive.isSymmetric
  have hself : ⟪psi, TensorProduct.map P Q psi⟫_ℂ =
      ⟪TensorProduct.map P Q psi, TensorProduct.map P Q psi⟫_ℂ := by
    calc
      ⟪psi, TensorProduct.map P Q psi⟫_ℂ =
          ⟪psi, (TensorProduct.map P Q * TensorProduct.map P Q) psi⟫_ℂ := by
        rw [hPQ.isIdempotentElem.eq]
      _ = ⟪TensorProduct.map P Q psi, TensorProduct.map P Q psi⟫_ℂ := (hsym _ _).symm
  rw [hself, inner_self_eq_zero]

theorem trace_schmidtOp_adjoint_mul_self [FiniteDimensional ℂ H] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H) (psi : H ⊗[ℂ] H) :
    LinearMap.trace ℂ H ((schmidtOp b psi).adjoint * schmidtOp b psi) = (‖psi‖ : ℂ) ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hnorm :
      (‖psi‖ : ℂ) ^ 2 = ∑ j : Fin d, ∑ i : Fin d, (‖⟪b i ⊗ₜ[ℂ] b j, psi⟫_ℂ‖ : ℂ) ^ 2 := by
    have hsum := ((b.tensorProduct b).sum_sq_norm_inner_right psi)
    have hnorm' : ‖psi‖ ^ 2 = ∑ p : Fin d × Fin d, ‖⟪b p.1 ⊗ₜ[ℂ] b p.2, psi⟫_ℂ‖ ^ 2 := by
      simpa only [OrthonormalBasis.tensorProduct_apply'] using hsum.symm
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hnorm'
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hnorm'
    simpa [Complex.ofReal_sum] using hcast
  rw [hnorm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪b j, (schmidtOp b psi).adjoint (schmidtOp b psi (b j))⟫_ℂ = _
  rw [LinearMap.adjoint_inner_right]
  have hsch := schmidtOp_apply_basis b psi j
  rw [hsch, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, inner_smul_right, inner_orthonormal_eq_ite b.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

end OperatorTransposeAndSchmidt

/-! ## Section 3: Maximally Entangled Embed-and-Lift Theorem -/

section MaximallyEntangledLift

/-- Linear isometry $\mathbb{C}^r \hookrightarrow H$ mapping the standard basis vector $e_i$ to
an orthonormal family $v_{\mathrm{Sub}} : \mathrm{Fin}\,r \to H$. -/
noncomputable def isometryOfOrthonormal {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vSub : Fin r → H) (horth : Orthonormal ℂ vSub) :
    EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H :=
  let b0 := EuclideanSpace.basisFun (Fin r) ℂ
  LinearIsometry.mk (b0.toBasis.constr ℂ vSub) fun v => by
    have hv : v = ∑ i : Fin r, v.ofLp i • b0 i := (b0.sum_repr v).symm
    have hmap : b0.toBasis.constr ℂ vSub v = ∑ i : Fin r, v.ofLp i • vSub i := by
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]
    have hnorm : ‖∑ i : Fin r, v.ofLp i • vSub i‖ ^ 2 = ∑ i : Fin r, ‖v.ofLp i‖ ^ 2 := by
      have hinner : ⟪∑ i : Fin r, v.ofLp i • vSub i, ∑ i : Fin r, v.ofLp i • vSub i⟫_ℂ =
          ∑ i : Fin r, (‖v.ofLp i‖ : ℂ) ^ 2 := by
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_orthonormal_eq_ite horth]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [inner_self_eq_norm_sq_to_K] at hinner
      exact Complex.ofReal_injective
        (by simpa [Complex.ofReal_sum, Complex.ofReal_pow] using hinner)
    rw [hmap, ← Real.sqrt_sq (norm_nonneg _), hnorm, EuclideanSpace.norm_eq]

lemma isometryOfOrthonormal_apply_basis {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (vSub : Fin r → H) (horth : Orthonormal ℂ vSub) (i : Fin r) :
    isometryOfOrthonormal vSub horth (EuclideanSpace.basisFun (Fin r) ℂ i) = vSub i := by
  change (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.constr ℂ vSub
    ((EuclideanSpace.basisFun (Fin r) ℂ).toBasis i) = vSub i
  rw [Module.Basis.constr_basis]

private noncomputable def isometryBasisEmbed {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
    (hr : r ≤ Module.finrank ℂ H) :
    EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H :=
  isometryOfOrthonormal (fun i => b (Fin.castLE hr i))
    ⟨fun _ => b.orthonormal.1 _, fun _ _ hij => b.orthonormal.2 ((Fin.castLE_injective hr).ne hij)⟩

private noncomputable def extendOpAlongIsometry {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) (T : E →ₗ[ℂ] E) : H →ₗ[ℂ] H :=
  ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint

lemma isometry_adjoint_comp_self {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) :
    ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap = LinearMap.id := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
  exact ι.inner_map_map y x

private lemma isStarProjection_comp_isometry_adjoint {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) :
    IsStarProjection (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · change (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
      (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) = _
    calc
      (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) ∘ₗ (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) =
          ι.toLinearMap ∘ₗ (ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap) ∘ₗ
            ι.toLinearMap.adjoint := by simp only [LinearMap.comp_assoc]
      _ = ι.toLinearMap ∘ₗ LinearMap.id ∘ₗ ι.toLinearMap.adjoint := by
        rw [isometry_adjoint_comp_self ι]
      _ = ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint := by simp
  · change (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint).adjoint = _
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

private lemma isStarProjection_extendOp {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) {T : E →ₗ[ℂ] E} (hT : IsStarProjection T) :
    IsStarProjection (extendOpAlongIsometry ι T) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · change (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
      (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) = _
    calc
      (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
          (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) =
          ι.toLinearMap ∘ₗ T ∘ₗ (ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap) ∘ₗ T ∘ₗ
            ι.toLinearMap.adjoint := by simp only [LinearMap.comp_assoc]
      _ = ι.toLinearMap ∘ₗ (T ∘ₗ T) ∘ₗ ι.toLinearMap.adjoint := by
        rw [isometry_adjoint_comp_self ι, LinearMap.id_comp]
        simp only [LinearMap.comp_assoc]
      _ = ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint := by
        have hid : T ∘ₗ T = T := hT.isIdempotentElem.eq
        rw [hid]
  · change (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint).adjoint = _
    simp only [extendOpAlongIsometry, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      LinearMap.comp_assoc]
    have hTa : T.adjoint = T := hT.isSelfAdjoint
    rw [hTa]

private lemma one_sub_isometry_comp_adjoint_apply {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) (v : E) :
    (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) (ι v) = 0 := by
  rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply]
  have h1 : ι.toLinearMap.adjoint (ι v) = v :=
    LinearMap.congr_fun (isometry_adjoint_comp_self ι) v
  change ι v - ι (ι.toLinearMap.adjoint (ι v)) = 0
  rw [h1, sub_self]

private noncomputable def extendPVMAlongIsometry {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ι : E →ₗᵢ[ℂ] H) {U : Type*} [Fintype U] [DecidableEq U] (u₀ : U)
    (P : PVM E U) : PVM H U := by
  let P_rng : H →ₗ[ℂ] H := ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint
  have hP_rng : IsStarProjection P_rng := isStarProjection_comp_isometry_adjoint ι
  let Q_comp : H →ₗ[ℂ] H := 1 - P_rng
  have hQ_comp : IsStarProjection Q_comp := IsStarProjection.one_sub hP_rng
  have hmul_rng : ∀ T : E →ₗ[ℂ] E, extendOpAlongIsometry ι T * Q_comp = 0 := fun T => by
    dsimp [extendOpAlongIsometry, Q_comp, P_rng]
    rw [mul_sub, mul_one]
    have h2 : (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) *
        (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) =
        ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint := by
      change (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
        (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) = _
      calc
        (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
            (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) =
            ι.toLinearMap ∘ₗ T ∘ₗ (ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap) ∘ₗ
              ι.toLinearMap.adjoint := by simp only [LinearMap.comp_assoc]
        _ = ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint := by
          rw [isometry_adjoint_comp_self ι, LinearMap.id_comp]
    rw [h2, sub_self]
  have hcomp_mul : ∀ T : E →ₗ[ℂ] E, Q_comp * extendOpAlongIsometry ι T = 0 := fun T => by
    dsimp [extendOpAlongIsometry, Q_comp, P_rng]
    rw [sub_mul, one_mul]
    have h2 : (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) *
        (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) =
        ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint := by
      change (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
        (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) = _
      calc
        (ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
            (ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint) =
            ι.toLinearMap ∘ₗ (ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap) ∘ₗ T ∘ₗ
              ι.toLinearMap.adjoint := by simp only [LinearMap.comp_assoc]
        _ = ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap.adjoint := by
          rw [isometry_adjoint_comp_self ι, LinearMap.id_comp]
    rw [h2, sub_self]
  refine
    { E := fun u => extendOpAlongIsometry ι (P.E u) + if u = u₀ then Q_comp else 0
      isStarProjection := fun u => by
        split_ifs with hu
        · exact (isStarProjection_extendOp ι (P.isStarProjection u)).add hQ_comp (hmul_rng _)
        · simpa only [add_zero] using isStarProjection_extendOp ι (P.isStarProjection u)
      mul_eq_zero := fun u v huv => by
        have hTT : extendOpAlongIsometry ι (P.E u) * extendOpAlongIsometry ι (P.E v) = 0 := by
          change (ι.toLinearMap ∘ₗ P.E u ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
            (ι.toLinearMap ∘ₗ P.E v ∘ₗ ι.toLinearMap.adjoint) = 0
          calc
            (ι.toLinearMap ∘ₗ P.E u ∘ₗ ι.toLinearMap.adjoint) ∘ₗ
                (ι.toLinearMap ∘ₗ P.E v ∘ₗ ι.toLinearMap.adjoint) =
                ι.toLinearMap ∘ₗ P.E u ∘ₗ (ι.toLinearMap.adjoint ∘ₗ ι.toLinearMap) ∘ₗ P.E v ∘ₗ
                  ι.toLinearMap.adjoint := by simp only [LinearMap.comp_assoc]
            _ = ι.toLinearMap ∘ₗ (P.E u * P.E v) ∘ₗ ι.toLinearMap.adjoint := by
              rw [isometry_adjoint_comp_self ι, LinearMap.id_comp]
              change ι.toLinearMap ∘ₗ P.E u ∘ₗ P.E v ∘ₗ ι.toLinearMap.adjoint =
                ι.toLinearMap ∘ₗ (P.E u ∘ₗ P.E v) ∘ₗ ι.toLinearMap.adjoint
              simp only [LinearMap.comp_assoc]
            _ = 0 := by rw [P.mul_eq_zero huv, LinearMap.zero_comp, LinearMap.comp_zero]
        split_ifs with hu hv hv
        · exact absurd (hu.trans hv.symm) huv
        · simp [add_mul, hTT, hcomp_mul]
        · simp [mul_add, hTT, hmul_rng]
        · simpa using hTT
      sum_eq_one := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h => (h (Finset.mem_univ u₀)).elim]
        have hsum : ∑ u : U, extendOpAlongIsometry ι (P.E u) = P_rng := by
          ext w
          simp only [extendOpAlongIsometry, P_rng, LinearMap.sum_apply, LinearMap.comp_apply]
          rw [← map_sum, ← LinearMap.sum_apply, P.sum_eq_one, one_apply_eq_self]
        rw [hsum]
        dsimp [Q_comp]
        exact add_sub_cancel _ _ }

/-- Lifting lemma from any smaller dimension $1 \le r \le \dim_{\mathbb{C}}(H)$: if
$\mathbf{X} \to \mathbf{Y}^{\mathbb{C}^r}$, then
$\mathbf{X} \in \mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y})$. -/
theorem bipartiteQuantumCSP_of_homomorphic_dim_le
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} {X Y : RelStructure σ} [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ Module.finrank ℂ H)
    (hhom : Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin r)) Y)) :
    X ∈ bipartiteQuantumCSP H Y := by
  classical
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin r)) :=
    ⟨⟨0, WithLp.toLp 2 fun _ : Fin r => 1, fun h => by
      have h0 : (0 : ℂ) = 1 := by
        simpa using congr_arg (fun v => v.ofLp ⟨0, hr1⟩) h
      exact zero_ne_one h0⟩⟩
  obtain ⟨S₀, hS₀⟩ := (@thm_quantum_csp_is_csp (EuclideanSpace ℂ (Fin r)) _ _ _ _ X Y _ _).mpr hhom
  let bH : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H := stdOrthonormalBasis ℂ H
  let ι := isometryBasisEmbed bH hrd
  let b_r := EuclideanSpace.basisFun (Fin r) ℂ
  let c : ℂ := (1 / Real.sqrt r : ℂ)
  let psiVec : H ⊗[ℂ] H := ∑ k : Fin r, ι (b_r k) ⊗ₜ[ℂ] ι (b_r k)
  let psi : H ⊗[ℂ] H := c • psiVec
  have hnorm_sum : ‖psiVec‖ ^ 2 = (r : ℝ) := by
    have horth : Orthonormal ℂ (fun k : Fin r => ι (b_r k) ⊗ₜ[ℂ] ι (b_r k)) := by
      refine ⟨fun k => ?_, fun j k hjk => ?_⟩
      · dsimp only
        rw [TensorProduct.norm_tmul, ι.norm_map, b_r.orthonormal.1 k, mul_one]
      · dsimp only
        rw [TensorProduct.inner_tmul, ι.inner_map_map, b_r.orthonormal.2 hjk, mul_zero]
    have hinner : ⟪psiVec, psiVec⟫_ℂ = (r : ℂ) := by
      dsimp [psiVec]
      rw [sum_inner]
      simp_rw [inner_sum, inner_orthonormal_eq_ite horth]
      simp
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  have hnorm_psi : ‖psi‖ = 1 := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    dsimp [psi, c]
    rw [norm_smul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    have hsq : ‖psiVec‖ = Real.sqrt r := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sum]
    rw [hsq, one_div_mul_cancel (Real.sqrt_pos.mpr hrpos).ne']
  let B_fun : X.Carrier → PVM H Y.Carrier := fun x =>
    let _ : Nontrivial (EuclideanSpace ℂ (Fin r)) := hnt
    let y₀ : Y.Carrier := (S₀.B x).exists_ne_zero.choose
    extendPVMAlongIsometry ι y₀ ((S₀.B x).transpose b_r)
  let A_fun : (R : σ.Symbol) → (Fin (σ.arity R) → X.Carrier) →
      PVM H (Fin (σ.arity R) → Y.Carrier) := fun R x =>
    let _ : Nontrivial (EuclideanSpace ℂ (Fin r)) := hnt
    let z₀ : Fin (σ.arity R) → Y.Carrier := (S₀.A R x).exists_ne_zero.choose
    extendPVMAlongIsometry ι z₀ (S₀.A R x)
  refine ⟨⟨psi, hnorm_psi, B_fun, A_fun⟩, fun R x hx => ?_⟩
  have hS₀_spec := hS₀ R x hx
  have hinner_extend : ∀ (P Q : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r))
      (P_extra Q_extra : H →ₗ[ℂ] H),
      (∀ v : EuclideanSpace ℂ (Fin r), P_extra (ι v) = 0) →
      (∀ v : EuclideanSpace ℂ (Fin r), Q_extra (ι v) = 0) →
      ⟪psi, TensorProduct.map (extendOpAlongIsometry ι P + P_extra)
          (extendOpAlongIsometry ι Q + Q_extra) psi⟫_ℂ =
        (1 / (r : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r)) (P * transposeOp b_r Q) := by
    intro P Q P_extra Q_extra hPe hQe
    have heval : ∀ (T : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r))
        (Extra : H →ₗ[ℂ] H) (_ : ∀ v, Extra (ι v) = 0) (v : EuclideanSpace ℂ (Fin r)),
        (extendOpAlongIsometry ι T + Extra) (ι v) = ι (T v) := by
      intro T Extra hEx v
      rw [LinearMap.add_apply, hEx v, add_zero]
      dsimp [extendOpAlongIsometry]
      have h1 : ι.toLinearMap.adjoint (ι v) = v :=
        LinearMap.congr_fun (isometry_adjoint_comp_self ι) v
      change ι (T (ι.toLinearMap.adjoint (ι v))) = ι (T v)
      rw [h1]
    have hmap : TensorProduct.map (extendOpAlongIsometry ι P + P_extra)
        (extendOpAlongIsometry ι Q + Q_extra) psi =
        c • ∑ k : Fin r, ι (P (b_r k)) ⊗ₜ[ℂ] ι (Q (b_r k)) := by
      dsimp [psi, psiVec]
      rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.map_tmul, heval P P_extra hPe (b_r k), heval Q Q_extra hQe (b_r k)]
    dsimp [psi]
    rw [hmap, inner_smul_left, inner_smul_right]
    have hc : starRingEnd ℂ c * c = 1 / (r : ℂ) := by
      have hsr : ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) = (r : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg r)
      dsimp [c]
      rw [map_div₀, map_one, Complex.conj_ofReal, one_div_mul_one_div, hsr]
    rw [← mul_assoc, hc]
    congr 1
    dsimp [psiVec]
    simp_rw [sum_inner, inner_sum, TensorProduct.inner_tmul, ι.inner_map_map]
    rw [LinearMap.trace_eq_sum_inner (P * transposeOp b_r Q) b_r]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp]
    have hQ : transposeOp b_r Q (b_r j) =
        ∑ k : Fin r, ⟪b_r k, transposeOp b_r Q (b_r j)⟫_ℂ • b_r k := by
      simpa only [OrthonormalBasis.repr_apply_apply] using
        (b_r.sum_repr (transposeOp b_r Q (b_r j))).symm
    conv_rhs => rw [hQ, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [inner_basis_transposeOp, map_smul, inner_smul_right, mul_comm]
  refine ⟨fun y hy => ?_, fun i y z hzy => ?_⟩
  · have hId : (LinearMap.id : H →ₗ[ℂ] H) = extendOpAlongIsometry ι (1 : _ →ₗ[ℂ] _) +
        (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) := by
      dsimp [extendOpAlongIsometry]
      ext w
      change w = ι ((ι.toLinearMap.adjoint) w) + (w - ι ((ι.toLinearMap.adjoint) w))
      rw [add_sub_cancel]
    dsimp [A_fun, extendPVMAlongIsometry]
    rw [hId]
    have heq := hinner_extend ((S₀.A R x).E y) 1
      (if y = (let _ : Nontrivial _ := hnt; (S₀.A R x).exists_ne_zero.choose)
        then (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) else 0)
      (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint)
      (fun v => by
        split_ifs
        · exact one_sub_isometry_comp_adjoint_apply ι v
        · rfl)
      (fun v => one_sub_isometry_comp_adjoint_apply ι v)
    rw [heq, transposeOp_one, mul_one, hS₀_spec.1 y hy, mul_zero]
  · dsimp [A_fun, B_fun, extendPVMAlongIsometry]
    have heq := hinner_extend ((S₀.A R x).E z) ((PVM.transpose b_r (S₀.B (x i))).E y)
      (if z = (let _ : Nontrivial _ := hnt; (S₀.A R x).exists_ne_zero.choose)
        then (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) else 0)
      (if y = (let _ : Nontrivial _ := hnt; (S₀.B (x i)).exists_ne_zero.choose)
        then (1 - ι.toLinearMap ∘ₗ ι.toLinearMap.adjoint) else 0)
      (fun v => by
        split_ifs
        · exact one_sub_isometry_comp_adjoint_apply ι v
        · rfl)
      (fun v => by
        split_ifs
        · exact one_sub_isometry_comp_adjoint_apply ι v
        · rfl)
    change ⟪psi, _⟫_ℂ = 0
    rw [heq]
    change (1 / (r : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r))
      ((S₀.A R x).E z * transposeOp b_r (transposeOp b_r ((S₀.B (x i)).E y))) = 0
    rw [transposeOp_transposeOp, LinearMap.trace_mul_comm, hS₀_spec.2 i y z hzy, mul_zero]

private noncomputable def pvmMapLinearIsometryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) {U : Type*} [Fintype U] (P : PVM H₁ U) : PVM H₂ U where
  E u := e.toLinearMap ∘ₗ P.E u ∘ₗ e.symm.toLinearMap
  isStarProjection u := by
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · change (e.toLinearMap ∘ₗ P.E u ∘ₗ e.symm.toLinearMap) ∘ₗ
        (e.toLinearMap ∘ₗ P.E u ∘ₗ e.symm.toLinearMap) = _
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
      have hid := LinearMap.congr_fun (P.isStarProjection u).isIdempotentElem.eq (e.symm v)
      rw [mul_apply_eq_comp] at hid
      exact congrArg e hid
    · change (e.toLinearMap ∘ₗ P.E u ∘ₗ e.symm.toLinearMap).adjoint = _
      ext v
      apply ext_inner_left ℂ
      intro w
      rw [LinearMap.adjoint_inner_right, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply]
      simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      calc
        ⟪e ((P.E u) (e.symm w)), v⟫_ℂ = ⟪(P.E u) (e.symm w), e.symm v⟫_ℂ :=
          e.inner_map_eq_flip _ _
        _ = ⟪e.symm w, (P.E u) (e.symm v)⟫_ℂ := (P.isSymmetric u) _ _
        _ = ⟪e (e.symm w), e ((P.E u) (e.symm v))⟫_ℂ := (e.inner_map_map _ _).symm
        _ = ⟪w, e ((P.E u) (e.symm v))⟫_ℂ := by rw [e.apply_symm_apply]
  mul_eq_zero u₁ u₂ hu := by
    ext v
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
    have hz := LinearMap.congr_fun (P.mul_eq_zero hu) (e.symm v)
    simp only [mul_apply_eq_comp, LinearMap.zero_apply] at hz
    rw [hz, map_zero]
  sum_eq_one := by
    ext v
    simp only [LinearMap.sum_apply, one_apply_eq_self, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← map_sum, ← LinearMap.sum_apply, P.sum_eq_one, one_apply_eq_self,
      LinearIsometryEquiv.apply_symm_apply]

/-- **Maximally entangled embedding**: $\mathrm{CSP}^H(\mathbf{Y}) \subseteq
\mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y})$ for every finite $\sigma$-structure $\mathbf{Y}$ and
every finite-dimensional complex Hilbert space $H$. -/
theorem quantumCSP_subset_bipartiteQuantumCSP
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Nontrivial H] {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] :
    quantumCSP H Y ⊆ bipartiteQuantumCSP H Y := by
  classical
  intro X hX
  rw [quantumCSP_eq_CSP_quantumStructure, mem_CSP_iff] at hX
  let d := Module.finrank ℂ H
  have hd1 : 1 ≤ d := Module.finrank_pos
  rcases hX with ⟨f⟩
  let e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := (stdOrthonormalBasis ℂ H).repr
  let conjHom : Hom (quantumStructure H Y) (quantumStructure (EuclideanSpace ℂ (Fin d)) Y) :=
    { toFun := pvmMapLinearIsometryEquiv e
      map_rel' := fun R E_tuple hE => by
        rcases hE with ⟨F, hsupp, hmarg⟩
        refine ⟨pvmMapLinearIsometryEquiv e F, fun z hz => ?_, fun i y => ?_⟩
        · ext v
          simp only [pvmMapLinearIsometryEquiv, LinearMap.comp_apply, LinearMap.zero_apply,
            LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hsupp z hz, map_zero]
        · ext v
          simp only [pvmMapLinearIsometryEquiv, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
          rw [← map_sum, ← LinearMap.sum_apply, ← hmarg i y]
          rfl }
  exact bipartiteQuantumCSP_of_homomorphic_dim_le H hd1 le_rfl ⟨conjHom.comp f⟩

end MaximallyEntangledLift

end Papers.arxiv_2503_23206

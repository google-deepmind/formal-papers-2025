module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.BlockSucc
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock

/-!
# Unitary Embeddings, Elementary Quantum Gates, and Quantum Dictionaries

Formalization of unitary embeddings, elementary quantum gates, and quantum dictionaries from
Section 3.3 and Appendix B of Falcó, Falcó--Pomares, and Matthies
(`arXiv:2503.13388v5`), proved under standard Lean axioms.

## Main declarations

- `UnitaryEmbedding`: injective homomorphisms `U(M) → U(N)` (`\mathrm{Emb}(U(M), U(N))`), with
  `UnitaryEmbedding.id`, `UnitaryEmbedding.comp`, `UnitaryEmbedding.conj`, and
  `UnitaryEmbedding.reindex`.
- `elementaryQuantumGates`: elementary quantum gates `QG(N)` in `U(N)`, with
  `elementaryQuantumGates_zero_eq_empty`, `elementaryQuantumGates_one_eq_empty`, and
  `elementaryQuantumGates_two_eq_univ`.
- `IsQuantumDictionary`, `dictWordPow`, `iUnion_dictWordPow_eq_closure`,
  `IsUniversalDictionary`: quantum dictionaries `𝒟`, word powers `𝒟^{(k)}`, and universality.
- `reindexUnitary`, `upEmbSucc`, `downEmbSucc`, `upEmbedding`, `downEmbedding`,
  `exists_downEmbedding_eq_of_col_zero`, `twoLevelEquiv`, `twoLevelEmbedding`,
  `twoLevelEmbeddingThreeZeroOne`, `isQuantumDictionary_elementaryQuantumGates`.

## Source correspondence

- Section 3.3 (`arXiv:2503.13388v5`, lines 945–1012): `UnitaryEmbedding`,
  `elementaryQuantumGates`, `elementaryQuantumGates_two_eq_univ`, `IsQuantumDictionary`,
  `isQuantumDictionary_elementaryQuantumGates`, `dictWordPow`, `iUnion_dictWordPow_eq_closure`,
  `IsUniversalDictionary`.
- Appendix B (`\label{Appendix_A}`, lines 1833–1960): `upEmbedding`, `downEmbedding`,
  `exists_downEmbedding_eq_of_col_zero`, `twoLevelEmbedding`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2503_13388

/-! ### Unitary embeddings, elementary quantum gates, and quantum dictionaries -/

/-- An injective group homomorphism `U(M) → U(N)` between finite-dimensional unitary groups. -/
@[ext] structure UnitaryEmbedding (M N : ℕ) where
  /-- The underlying group homomorphism between unitary groups. -/
  toMonoidHom : Matrix.unitaryGroup (Fin M) ℂ →* Matrix.unitaryGroup (Fin N) ℂ
  /-- Injectivity of the underlying group homomorphism. -/
  injective' : Function.Injective toMonoidHom

/-- Coercion of a unitary embedding to its underlying map `U(M) → U(N)`. -/
instance instCoeFunUnitaryEmbedding {M N : ℕ} : CoeFun (UnitaryEmbedding M N)
    (fun _ => Matrix.unitaryGroup (Fin M) ℂ → Matrix.unitaryGroup (Fin N) ℂ) where
  coe emb := emb.toMonoidHom

/-- Every unitary embedding is injective as a function `U(M) → U(N)`. -/
theorem UnitaryEmbedding.injective {M N : ℕ} (emb : UnitaryEmbedding M N) :
    Function.Injective emb := by exact emb.injective'
@[simp] theorem UnitaryEmbedding.coe_mk {M N : ℕ}
    (f : Matrix.unitaryGroup (Fin M) ℂ →* Matrix.unitaryGroup (Fin N) ℂ)
    (hf : Function.Injective f) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    (UnitaryEmbedding.mk f hf : _ → _) U = f U := by rfl
@[simp] theorem UnitaryEmbedding.map_one {M N : ℕ} (emb : UnitaryEmbedding M N) : emb 1 = 1 := by
  exact emb.toMonoidHom.map_one
@[simp] theorem UnitaryEmbedding.map_mul {M N : ℕ} (emb : UnitaryEmbedding M N)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) : emb (U * V) = emb U * emb V := by
  exact emb.toMonoidHom.map_mul U V
@[simp] theorem UnitaryEmbedding.map_star {M N : ℕ} (emb : UnitaryEmbedding M N)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : emb (star U) = star (emb U) := by
  exact emb.toMonoidHom.map_inv U
@[simp] theorem UnitaryEmbedding.map_inv {M N : ℕ} (emb : UnitaryEmbedding M N)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : emb U⁻¹ = (emb U)⁻¹ := by
  exact emb.toMonoidHom.map_inv U

/-- The identity unitary embedding `U(N) → U(N)`. -/
def UnitaryEmbedding.id (N : ℕ) : UnitaryEmbedding N N := ⟨MonoidHom.id _, Function.injective_id⟩
@[simp] theorem UnitaryEmbedding.id_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    UnitaryEmbedding.id N U = U := by rfl

/-- Composition of unitary embeddings `U(M) → U(N)` and `U(N) → U(K)`. -/
def UnitaryEmbedding.comp {M N K : ℕ} (emb₂ : UnitaryEmbedding N K)
    (emb₁ : UnitaryEmbedding M N) : UnitaryEmbedding M K :=
  ⟨emb₂.toMonoidHom.comp emb₁.toMonoidHom, emb₂.injective'.comp emb₁.injective'⟩
@[simp] theorem UnitaryEmbedding.comp_apply {M N K : ℕ}
    (emb₂ : UnitaryEmbedding N K) (emb₁ : UnitaryEmbedding M N)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : emb₂.comp emb₁ U = emb₂ (emb₁ U) := by rfl

private lemma unitary_conj_mul {N : ℕ} (W A B : Matrix.unitaryGroup (Fin N) ℂ) :
    (W * A * star W) * (W * B * star W) = W * (A * B) * star W := by
  calc (W * A * star W) * (W * B * star W)
      = W * A * (star W * W) * B * star W := by simp only [mul_assoc]
    _ = W * (A * B) * star W := by rw [Unitary.star_mul_self, mul_one]; simp only [mul_assoc]

/-- Inner automorphism `U ↦ W * U * star W` on `U(N)` viewed as a unitary embedding. -/
def UnitaryEmbedding.conj {N : ℕ} (W : Matrix.unitaryGroup (Fin N) ℂ) : UnitaryEmbedding N N where
  toMonoidHom :=
    { toFun := fun U => W * U * star W, map_one' := by simp
      map_mul' := fun U V => (unitary_conj_mul W U V).symm }
  injective' := fun _ _ h => by simpa [mul_assoc] using congrArg (fun X => star W * X * W) h
@[simp] theorem UnitaryEmbedding.conj_apply {N : ℕ} (W U : Matrix.unitaryGroup (Fin N) ℂ) :
    UnitaryEmbedding.conj W U = W * U * star W := by rfl

/-- The set `QG(N)` of elementary quantum gates in `U(N)`. -/
def elementaryQuantumGates (N : ℕ) : Set (Matrix.unitaryGroup (Fin N) ℂ) :=
  {U | ∃ (V : Matrix.unitaryGroup (Fin 2) ℂ) (emb : UnitaryEmbedding 2 N), emb V = U}
theorem elementaryQuantumGates_def (N : ℕ) : elementaryQuantumGates N =
    {U | ∃ (V : Matrix.unitaryGroup (Fin 2) ℂ) (emb : UnitaryEmbedding 2 N), emb V = U} := by rfl
@[simp] theorem mem_elementaryQuantumGates_iff {N : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ} :
    U ∈ elementaryQuantumGates N ↔
      ∃ (V : Matrix.unitaryGroup (Fin 2) ℂ) (emb : UnitaryEmbedding 2 N), emb V = U := by
  exact Iff.rfl

private lemma isEmpty_unitaryEmbedding_two_of_le_one {N : ℕ} (hN : N ≤ 1) :
    IsEmpty (UnitaryEmbedding 2 N) := by
  refine ⟨fun emb => ?_⟩
  let X : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Matrix.of fun i j : Fin 2 => if i = j then 0 else 1, by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp⟩
  let Z : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Matrix.diagonal ![1, -1], by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]; intro i; fin_cases i <;>
      simp [Unitary.mem_iff]⟩
  have hcomm : ∀ A B : Matrix.unitaryGroup (Fin N) ℂ, A * B = B * A := fun A B => by
    apply Subtype.ext; ext i j; rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN with rfl | rfl
    · exact Fin.elim0 i
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.eq_zero i, Fin.eq_zero j]; exact mul_comm _ _
  have h01 := congrFun (congrFun (congrArg Subtype.val
    (emb.injective' (by rw [emb.map_mul, emb.map_mul, hcomm]) : X * Z = Z * X)) 0) 1
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at h01
  simp [X, Z] at h01; norm_num at h01

/-- There are no elementary quantum gates in `U(0)`: `QG(0) = ∅`. -/
theorem elementaryQuantumGates_zero_eq_empty : elementaryQuantumGates 0 = ∅ := by
  ext U; simp only [mem_elementaryQuantumGates_iff, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨_, emb, _⟩ => (isEmpty_unitaryEmbedding_two_of_le_one (Nat.zero_le 1)).false emb

/-- There are no elementary quantum gates in `U(1)`: `QG(1) = ∅`. -/
theorem elementaryQuantumGates_one_eq_empty : elementaryQuantumGates 1 = ∅ := by
  ext U; simp only [mem_elementaryQuantumGates_iff, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨_, emb, _⟩ => (isEmpty_unitaryEmbedding_two_of_le_one le_rfl).false emb

/-- Every unitary matrix in `U(2)` is an elementary quantum gate: `QG(2) = U(2)`. -/
theorem elementaryQuantumGates_two_eq_univ : elementaryQuantumGates 2 = Set.univ := by
  exact Set.eq_univ_of_forall fun U => mem_elementaryQuantumGates_iff.2 ⟨U, UnitaryEmbedding.id 2,
    UnitaryEmbedding.id_apply U⟩

/-- A subset `𝒟 ⊆ U(N)` is a quantum dictionary if it is nonempty and closed under adjoints. -/
def IsQuantumDictionary {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) : Prop :=
  𝒟.Nonempty ∧ star '' 𝒟 = 𝒟
@[simp] theorem isQuantumDictionary_iff {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) :
    IsQuantumDictionary 𝒟 ↔ 𝒟.Nonempty ∧ star '' 𝒟 = 𝒟 := by exact Iff.rfl

/-- The `k`-fold product set `𝒟^{(k)}` of words of length `k` from a subset `𝒟 ⊆ U(N)`. -/
def dictWordPow {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) :
    ℕ → Set (Matrix.unitaryGroup (Fin N) ℂ)
  | 0 => {1}
  | k + 1 => {W | ∃ U ∈ 𝒟, ∃ V ∈ dictWordPow 𝒟 k, U * V = W}
@[simp] theorem dictWordPow_zero {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) :
    dictWordPow 𝒟 0 = {1} := by rfl
@[simp] theorem dictWordPow_succ {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) (k : ℕ) :
    dictWordPow 𝒟 (k + 1) = {W | ∃ U ∈ 𝒟, ∃ V ∈ dictWordPow 𝒟 k, U * V = W} := by rfl

private lemma dictWordPow_mul_mem {N : ℕ} {𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)}
    {m n : ℕ} {x y : Matrix.unitaryGroup (Fin N) ℂ}
    (hx : x ∈ dictWordPow 𝒟 m) (hy : y ∈ dictWordPow 𝒟 n) : x * y ∈ dictWordPow 𝒟 (m + n) := by
  induction m generalizing x with
  | zero => obtain rfl : x = 1 := hx; simpa using hy
  | succ m ih =>
    rcases hx with ⟨U, hU, V, hV, rfl⟩
    rw [Nat.succ_add, dictWordPow_succ]
    exact ⟨U, hU, V * y, ih hV, (mul_assoc U V y).symm⟩
private lemma dictWordPow_star_mem {N : ℕ} {𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)}
    (h𝒟 : IsQuantumDictionary 𝒟) {m : ℕ} {x : Matrix.unitaryGroup (Fin N) ℂ}
    (hx : x ∈ dictWordPow 𝒟 m) : star x ∈ dictWordPow 𝒟 m := by
  induction m generalizing x with
  | zero => obtain rfl : x = 1 := hx; simp
  | succ m ih =>
    rcases hx with ⟨U, hU, V, hV, rfl⟩; rw [star_mul]
    exact dictWordPow_mul_mem (ih hV) ⟨star U, h𝒟.2 ▸ ⟨U, hU, rfl⟩, 1, rfl, mul_one _⟩

/-- For any quantum dictionary `𝒟 ⊆ U(N)`, `⟨𝒟⟩ = ⋃ k, 𝒟^{(k)}`. -/
theorem iUnion_dictWordPow_eq_closure {N : ℕ} {𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)}
    (h𝒟 : IsQuantumDictionary 𝒟) :
    (⋃ k, dictWordPow 𝒟 k) = (Subgroup.closure 𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) := by
  ext x; simp only [Set.mem_iUnion, SetLike.mem_coe]
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨k, hk⟩; induction k generalizing x with
    | zero => obtain rfl : x = 1 := hk; exact Subgroup.one_mem _
    | succ k ih =>
      rcases hk with ⟨U, hU, V, hV, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure hU) (ih V hV)
  · induction hx using Subgroup.closure_induction with
    | mem y hy => exact ⟨1, y, hy, 1, rfl, mul_one y⟩
    | one => exact ⟨0, rfl⟩
    | mul y z _ _ ihy ihz =>
      rcases ihy with ⟨m, hm⟩; rcases ihz with ⟨n, hn⟩; exact ⟨m + n, dictWordPow_mul_mem hm hn⟩
    | inv y _ ihy => rcases ihy with ⟨m, hm⟩; exact ⟨m, dictWordPow_star_mem h𝒟 hm⟩

/-- A quantum dictionary `𝒟 ⊆ U(N)` is universal if it generates `U(N)`. -/
def IsUniversalDictionary {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) : Prop :=
  IsQuantumDictionary 𝒟 ∧ Subgroup.closure 𝒟 = ⊤
@[simp] theorem isUniversalDictionary_iff {N : ℕ} (𝒟 : Set (Matrix.unitaryGroup (Fin N) ℂ)) :
    IsUniversalDictionary 𝒟 ↔ IsQuantumDictionary 𝒟 ∧ Subgroup.closure 𝒟 = ⊤ := by exact Iff.rfl

/-! ### Block embeddings `up_N`, `down_N`, and two-level embeddings `K_{ij}^{(N)}` -/

/-- Reindexing isomorphism `U(α) ≃* U(β)` induced by an equivalence `α ≃ β`. -/
def reindexUnitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : Matrix.unitaryGroup α ℂ ≃* Matrix.unitaryGroup β ℂ where
  toFun U := ⟨Matrix.reindex e e U.1, Matrix.submatrix_equiv_mem_unitary.2 U.2⟩
  invFun V := ⟨Matrix.reindex e.symm e.symm V.1, Matrix.submatrix_equiv_mem_unitary.2 V.2⟩
  left_inv _ := Subtype.ext (by ext i j; simp)
  right_inv _ := Subtype.ext (by ext i j; simp)
  map_mul' _ _ := Subtype.ext (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
@[simp] theorem reindexUnitary_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) (i j : β) :
    (reindexUnitary e U).1 i j = U.1 (e.symm i) (e.symm j) := by rfl
@[simp] theorem reindexUnitary_symm_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (V : Matrix.unitaryGroup β ℂ) (i j : α) :
    ((reindexUnitary e).symm V).1 i j = V.1 (e i) (e j) := by rfl
@[simp] theorem reindexUnitary_mulVec {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) (ψ : β → ℂ) (i : β) :
    ((reindexUnitary e U).1 *ᵥ ψ) i = (U.1 *ᵥ (ψ ∘ e)) (e.symm i) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  simp [Matrix.mulVec, dotProduct]

/-- The upper-left block embedding `U(m) → U(m + 1)`. -/
def upEmbSucc (m : ℕ) : UnitaryEmbedding m (m + 1) where
  toMonoidHom :=
    { toFun := fun U => ⟨Matrix.blockSucc U.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_blockSucc, ← Matrix.blockSucc_mul, ← Matrix.star_eq_conjTranspose,
          (Unitary.mem_iff.1 U.2).2, Matrix.blockSucc_one]⟩
      map_one' := Subtype.ext Matrix.blockSucc_one
      map_mul' := fun U V => Subtype.ext (Matrix.blockSucc_mul U.1 V.1) }
  injective' := fun _ _ h => Subtype.ext (Matrix.blockSucc_injective (congrArg Subtype.val h))
@[simp] theorem upEmbSucc_mulVec (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (v : Fin (m + 1) → ℂ) :
    (upEmbSucc m U).1 *ᵥ v = Fin.snoc (U.1 *ᵥ Fin.init v) (v (Fin.last m)) := by
  exact Matrix.blockSucc_mulVec U.1 v
theorem upEmbSucc_mulVec_snoc (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (ψ : Fin m → ℂ)
    (η : ℂ) : (upEmbSucc m U).1 *ᵥ Fin.snoc ψ η = Fin.snoc (U.1 *ᵥ ψ) η := by
  rw [upEmbSucc_mulVec, Fin.init_snoc, Fin.snoc_last]

/-- The lower-right block embedding `U(m) → U(m + 1)`. -/
def downEmbSucc (m : ℕ) : UnitaryEmbedding m (m + 1) where
  toMonoidHom :=
    { toFun := fun U => Matrix.unitaryProdBlockSucc ℂ m (1, U)
      map_one' := by change Matrix.unitaryProdBlockSucc ℂ m (1 : unitary ℂ × _) = 1; exact map_one _
      map_mul' := fun U V => by
        rw [show ((1 : unitary ℂ), U * V) = (1, U) * (1, V) by ext <;> simp]
        exact map_mul (Matrix.unitaryProdBlockSucc ℂ m) (1, U) (1, V) }
  injective' := fun _ _ h => congrArg Prod.snd (Matrix.unitaryProdBlockSucc_injective h)
@[simp] theorem downEmbSucc_mulVec (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (v : Fin (m + 1) → ℂ) : (downEmbSucc m U).1 *ᵥ v = Fin.cons (v 0) (U.1 *ᵥ Fin.tail v) := by
  ext p; refine Fin.cases ?_ (fun i => ?_) p
  · simp [downEmbSucc, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [downEmbSucc, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]
theorem downEmbSucc_mulVec_cons (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) (η : ℂ)
    (ψ : Fin m → ℂ) : (downEmbSucc m U).1 *ᵥ Fin.cons η ψ = Fin.cons η (U.1 *ᵥ ψ) := by
  rw [downEmbSucc_mulVec, Fin.cons_zero, Fin.tail_cons]

/-- Reindex a unitary embedding along a coordinate equivalence. -/
def UnitaryEmbedding.reindex {M N K : ℕ} (e : Fin N ≃ Fin K)
    (emb : UnitaryEmbedding M N) : UnitaryEmbedding M K where
  toMonoidHom := (reindexUnitary e).toMonoidHom.comp emb.toMonoidHom
  injective' := (reindexUnitary e).injective.comp emb.injective'
@[simp] theorem UnitaryEmbedding.reindex_apply {M N K : ℕ} (e : Fin N ≃ Fin K)
    (emb : UnitaryEmbedding M N) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    emb.reindex e U = reindexUnitary e (emb U) := by rfl

/-- The upper-left block embedding `up_N : U(N - 1) → U(N)` for `1 ≤ N`. -/
def upEmbedding (N : ℕ) (hN : 1 ≤ N) : UnitaryEmbedding (N - 1) N :=
  (upEmbSucc (N - 1)).reindex (finCongr (Nat.sub_add_cancel hN))
/-- The lower-right block embedding `down_N : U(N - 1) → U(N)` for `1 ≤ N`. -/
def downEmbedding (N : ℕ) (hN : 1 ≤ N) : UnitaryEmbedding (N - 1) N :=
  (downEmbSucc (N - 1)).reindex (finCongr (Nat.sub_add_cancel hN))

@[simp] theorem upEmbedding_apply {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (i j : Fin N) : (upEmbedding N hN U).1 i j =
      (upEmbSucc (N - 1) U).1 ((finCongr (Nat.sub_add_cancel hN)).symm i)
        ((finCongr (Nat.sub_add_cancel hN)).symm j) := by rfl
@[simp] theorem downEmbedding_apply {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (i j : Fin N) : (downEmbedding N hN U).1 i j =
      (downEmbSucc (N - 1) U).1 ((finCongr (Nat.sub_add_cancel hN)).symm i)
        ((finCongr (Nat.sub_add_cancel hN)).symm j) := by rfl

private lemma finCongr_symm_zero {N : ℕ} (hN : 1 ≤ N) :
    (finCongr (Nat.sub_add_cancel hN)).symm ⟨0, by omega⟩ = 0 := by ext; rfl

theorem upEmbedding_apply_lt {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (i j : Fin (N - 1)) : (upEmbedding N hN U).1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = U.1 i j := by
  exact Matrix.blockSucc_castSucc_castSucc U.1 i j
theorem upEmbedding_apply_last {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ) :
    (upEmbedding N hN U).1 ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 1 := by
  exact Matrix.blockSucc_last_last U.1
theorem upEmbedding_apply_lt_last {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (i : Fin (N - 1)) : (upEmbedding N hN U).1 ⟨i.val, by omega⟩ ⟨N - 1, by omega⟩ = 0 := by
  exact Matrix.blockSucc_castSucc_last U.1 i
theorem upEmbedding_apply_last_lt {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (j : Fin (N - 1)) : (upEmbedding N hN U).1 ⟨N - 1, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  exact Matrix.blockSucc_last_castSucc U.1 j
theorem downEmbedding_apply_zero_zero {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ) :
    (downEmbedding N hN U).1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  rw [downEmbedding_apply, finCongr_symm_zero hN]
  exact Matrix.unitaryProdBlockSucc_apply_zero_zero _
theorem downEmbedding_apply_zero_succ {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ) (j : Fin (N - 1)) :
    (downEmbedding N hN U).1 ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
  rw [downEmbedding_apply, finCongr_symm_zero hN]
  exact Matrix.unitaryProdBlockSucc_apply_zero_succ _ j
theorem downEmbedding_apply_succ_zero {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ) (i : Fin (N - 1)) :
    (downEmbedding N hN U).1 ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rw [downEmbedding_apply, finCongr_symm_zero hN]
  exact Matrix.unitaryProdBlockSucc_apply_succ_zero _ i
theorem downEmbedding_apply_succ_succ {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ) (i j : Fin (N - 1)) :
    (downEmbedding N hN U).1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = U.1 i j := by
  exact Matrix.unitaryProdBlockSucc_apply_succ_succ (1, U) i j
theorem upEmbedding_mulVec {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (ψ : Fin N → ℂ) (i : Fin N) : ((upEmbedding N hN U).1 *ᵥ ψ) i =
      if hi : i.val < N - 1 then (U.1 *ᵥ fun k : Fin (N - 1) => ψ ⟨k.val, by omega⟩) ⟨i.val, hi⟩
      else ψ i := by
  let e := finCongr (Nat.sub_add_cancel hN)
  change ((reindexUnitary e (upEmbSucc (N - 1) U)).1 *ᵥ ψ) i = _
  rw [reindexUnitary_mulVec, upEmbSucc_mulVec]; split_ifs with hi
  · rw [show e.symm i = (⟨i.val, hi⟩ : Fin (N - 1)).castSucc by ext; rfl, Fin.snoc_castSucc]; rfl
  · rw [show e.symm i = Fin.last (N - 1) by have := i.isLt; ext; dsimp [e]; omega, Fin.snoc_last]
    exact congrArg ψ (by have := i.isLt; ext; dsimp [e]; omega)
theorem downEmbedding_mulVec {N : ℕ} (hN : 1 ≤ N) (U : Matrix.unitaryGroup (Fin (N - 1)) ℂ)
    (ψ : Fin N → ℂ) (i : Fin N) : ((downEmbedding N hN U).1 *ᵥ ψ) i =
      if hi : i.val = 0 then ψ i
      else (U.1 *ᵥ fun k : Fin (N - 1) => ψ ⟨k.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩ := by
  let e := finCongr (Nat.sub_add_cancel hN)
  change ((reindexUnitary e (downEmbSucc (N - 1) U)).1 *ᵥ ψ) i = _
  rw [reindexUnitary_mulVec, downEmbSucc_mulVec]; split_ifs with hi
  · rw [show e.symm i = 0 by ext; dsimp [e]; omega, Fin.cons_zero]
    exact congrArg ψ (by ext; dsimp [e]; omega)
  · rw [show e.symm i = (⟨i.val - 1, by omega⟩ : Fin (N - 1)).succ by
        have := i.isLt; ext; dsimp [e]; omega, Fin.cons_succ]; rfl

/-- Any unitary matrix `A ∈ U(N)` (`1 ≤ N`) whose first column is `(1, 0, …, 0)^T` lies in the
image of `downEmbedding N hN`. -/
theorem exists_downEmbedding_eq_of_col_zero {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix.unitaryGroup (Fin N) ℂ} (h00 : A.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hcol : ∀ k : Fin (N - 1), A.1 ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ = 0) :
    ∃ U' : Matrix.unitaryGroup (Fin (N - 1)) ℂ, downEmbedding N hN U' = A := by
  let e := finCongr (Nat.sub_add_cancel hN)
  let B : Matrix.unitaryGroup (Fin (N - 1 + 1)) ℂ := (reindexUnitary e).symm A
  have he0 : e 0 = ⟨0, by omega⟩ := by ext; rfl
  have hBcol : ∀ k : Fin (N - 1), B.1 k.succ 0 = 0 := fun k => by
    have hk : e k.succ = ⟨k.val + 1, by omega⟩ := by ext; rfl
    change A.1 (e k.succ) (e 0) = 0; rw [hk, he0]; exact hcol k
  obtain ⟨⟨c, U'⟩, hcU⟩ := Matrix.mem_range_unitaryProdBlockSucc_iff.2 hBcol
  have hc1 : c = 1 := Subtype.ext (by
    have h00' := congrFun (congrFun (congrArg Subtype.val hcU) 0) 0
    rw [Matrix.unitaryProdBlockSucc_apply_zero_zero] at h00'
    change c.1 = A.1 (e 0) (e 0) at h00'; rwa [he0, h00] at h00')
  refine ⟨U', ?_⟩; rw [← (reindexUnitary e).apply_symm_apply A]
  exact congrArg (reindexUnitary e) (by
    change Matrix.unitaryProdBlockSucc ℂ (N - 1) (1, U') = B; rw [← hc1, hcU])

/-- Reindexing equivalence between `Fin 2 ⊕ Fin (N - 2)` and `Fin N` isolating `i < j`. -/
noncomputable def twoLevelEquiv (N : ℕ) (i j : Fin N) (hij : i < j) :
    Fin 2 ⊕ Fin (N - 2) ≃ Fin N := by
  have hij_lt : i.val < j.val := hij; have hj_lt : j.val < N := j.isLt
  let eCast : Fin ((N - 2 + 1) + 1) ≃ Fin N := finCongr (by omega)
  let i₀ : Fin (N - 2 + 1) := ⟨i.val, by omega⟩; let j' : Fin ((N - 2 + 1) + 1) := eCast.symm j
  have hi₀_lt : i₀.castSucc < j' := by
    simp only [Fin.lt_def, Fin.val_castSucc, i₀, j', eCast, finCongr_symm_apply, Fin.val_cast]
    exact hij_lt
  have h_i_eq : eCast (j'.succAbove i₀) = i := by
    rw [Fin.succAbove_of_castSucc_lt j' i₀ hi₀_lt]; ext; rfl
  have h_j_eq : eCast j' = j := eCast.apply_symm_apply j
  let f : Fin 2 ⊕ Fin (N - 2) → Fin N
    | Sum.inl 0 => i | Sum.inl 1 => j | Sum.inr k => eCast (j'.succAbove (i₀.succAbove k))
  have h_inr_ne : ∀ (a : Fin 2) (k : Fin (N - 2)), f (Sum.inl a) ≠ f (Sum.inr k) := by
    intro a k h; fin_cases a <;> dsimp only [f] at h
    · exact absurd (Fin.succAbove_right_inj.1 (eCast.injective (h_i_eq.trans h)))
        (Fin.succAbove_ne i₀ k).symm
    · exact absurd (eCast.injective (h_j_eq.trans h)) (Fin.succAbove_ne j' _).symm
  have hf_inj : Function.Injective f := by
    rintro (a | k) (b | l) h
    · fin_cases a <;> fin_cases b <;> dsimp only [f] at h
      exacts [rfl, absurd h hij.ne, absurd h hij.ne', rfl]
    · exact absurd h (h_inr_ne a l)
    · exact absurd h.symm (h_inr_ne b k)
    · congr 1; exact Fin.succAbove_right_inj.1 (Fin.succAbove_right_inj.1 (eCast.injective h))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega⟩)

private lemma twoLevelEquiv_symm_fst {N : ℕ} {i j : Fin N} (hij : i < j) :
    (twoLevelEquiv N i j hij).symm i = Sum.inl 0 := (twoLevelEquiv N i j hij).symm_apply_eq.2 rfl
private lemma twoLevelEquiv_symm_snd {N : ℕ} {i j : Fin N} (hij : i < j) :
    (twoLevelEquiv N i j hij).symm j = Sum.inl 1 := (twoLevelEquiv N i j hij).symm_apply_eq.2 rfl
private lemma twoLevelEquiv_symm_of_ne {N : ℕ} {i j p : Fin N} (hij : i < j)
    (hpi : p ≠ i) (hpj : p ≠ j) :
    ∃ k : Fin (N - 2), (twoLevelEquiv N i j hij).symm p = Sum.inr k := by
  rcases h : (twoLevelEquiv N i j hij).symm p with a | k
  · fin_cases a <;> exact absurd ((twoLevelEquiv N i j hij).symm_apply_eq.1 h) (by assumption)
  · exact ⟨k, rfl⟩

/-- The two-level unitary embedding `K_{ij}^{(N)} : U(2) → U(N)` acting by `U` on `(i, j)`. -/
noncomputable def twoLevelEmbedding (N : ℕ) (i j : Fin N) (hij : i < j) :
    UnitaryEmbedding 2 N where
  toMonoidHom := (reindexUnitary (twoLevelEquiv N i j hij)).toMonoidHom.comp
    ((Matrix.UnitaryGroup.sum (α := ℂ)).comp
      { toFun := fun U => (U, (1 : Matrix.unitaryGroup (Fin (N - 2)) ℂ))
        map_one' := rfl, map_mul' := fun U V => by ext <;> simp })
  injective' := fun _ _ h => congrArg Prod.fst
    (Matrix.UnitaryGroup.sum_injective ((reindexUnitary (twoLevelEquiv N i j hij)).injective h))

private lemma twoLevelEmbedding_apply_raw {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (p q : Fin N) :
    (twoLevelEmbedding N i j hij U).1 p q =
      Matrix.fromBlocks U.1 0 0 (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ)
        ((twoLevelEquiv N i j hij).symm p) ((twoLevelEquiv N i j hij).symm q) := by
  simp [twoLevelEmbedding, Matrix.UnitaryGroup.coe_sum]

@[simp] theorem twoLevelEmbedding_apply_fst_fst {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : (twoLevelEmbedding N i j hij U).1 i i = U.1 0 0 := by
  rw [twoLevelEmbedding_apply_raw, twoLevelEquiv_symm_fst hij]; rfl
@[simp] theorem twoLevelEmbedding_apply_fst_snd {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : (twoLevelEmbedding N i j hij U).1 i j = U.1 0 1 := by
  rw [twoLevelEmbedding_apply_raw, twoLevelEquiv_symm_fst hij, twoLevelEquiv_symm_snd hij]; rfl
@[simp] theorem twoLevelEmbedding_apply_snd_fst {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : (twoLevelEmbedding N i j hij U).1 j i = U.1 1 0 := by
  rw [twoLevelEmbedding_apply_raw, twoLevelEquiv_symm_snd hij, twoLevelEquiv_symm_fst hij]; rfl
@[simp] theorem twoLevelEmbedding_apply_snd_snd {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : (twoLevelEmbedding N i j hij U).1 j j = U.1 1 1 := by
  rw [twoLevelEmbedding_apply_raw, twoLevelEquiv_symm_snd hij]; rfl

/-- Outside the `{i, j} × {i, j}` block, `twoLevelEmbedding` agrees with the identity matrix. -/
theorem twoLevelEmbedding_apply_of_ne {N : ℕ} {i j p q : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (h : (p ≠ i ∧ p ≠ j) ∨ (q ≠ i ∧ q ≠ j)) :
    (twoLevelEmbedding N i j hij U).1 p q = if p = q then 1 else 0 := by
  have hleft : ∀ {r s : Fin N}, r ≠ i → r ≠ j →
      (twoLevelEmbedding N i j hij U).1 r s = if r = s then 1 else 0 := by
    intro r s hri hrj
    obtain ⟨k, hk⟩ := twoLevelEquiv_symm_of_ne hij hri hrj; rw [twoLevelEmbedding_apply_raw, hk]
    rcases hs : (twoLevelEquiv N i j hij).symm s with b | l
    · simp [show r ≠ s from fun h => by subst h; rw [hk] at hs; cases hs]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have hiff : k = l ↔ r = s := by
        rw [← (twoLevelEquiv N i j hij).symm.injective.eq_iff, hk, hs, Sum.inr.injEq]
      by_cases hkl : k = l <;> simp [hkl, hiff.1, mt hiff.2]
  rcases h with ⟨hpi, hpj⟩ | ⟨hqi, hqj⟩
  · exact hleft hpi hpj
  · by_cases hp : p ≠ i ∧ p ≠ j
    · exact hleft hp.1 hp.2
    · obtain ⟨l, hl⟩ := twoLevelEquiv_symm_of_ne hij hqi hqj
      rw [twoLevelEmbedding_apply_raw, hl]
      simp only [show p ≠ q from fun h => by subst h; exact hp ⟨hqi, hqj⟩, ↓reduceIte]
      push Not at hp; by_cases hpi : p = i
      · subst hpi; rw [twoLevelEquiv_symm_fst hij]; rfl
      · obtain rfl : p = j := hp hpi; rw [twoLevelEquiv_symm_snd hij]; rfl

private lemma twoLevelEmbedding_mulVec_inl {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin N → ℂ) (a : Fin 2) :
    ((twoLevelEmbedding N i j hij U).1 *ᵥ ψ) (twoLevelEquiv N i j hij (Sum.inl a)) =
      U.1 a 0 * ψ i + U.1 a 1 * ψ j := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (twoLevelEquiv N i j hij)]
  simp [twoLevelEmbedding_apply_raw, Fintype.sum_sum_type, Fin.sum_univ_two, twoLevelEquiv]

@[simp] theorem twoLevelEmbedding_mulVec_fst {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin N → ℂ) :
    ((twoLevelEmbedding N i j hij U).1 *ᵥ ψ) i = U.1 0 0 * ψ i + U.1 0 1 * ψ j := by
  exact twoLevelEmbedding_mulVec_inl hij U ψ 0
@[simp] theorem twoLevelEmbedding_mulVec_snd {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin N → ℂ) :
    ((twoLevelEmbedding N i j hij U).1 *ᵥ ψ) j = U.1 1 0 * ψ i + U.1 1 1 * ψ j := by
  exact twoLevelEmbedding_mulVec_inl hij U ψ 1

theorem twoLevelEmbedding_mulVec_of_ne {N : ℕ} {i j p : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin N → ℂ) (hpi : p ≠ i) (hpj : p ≠ j) :
    ((twoLevelEmbedding N i j hij U).1 *ᵥ ψ) p = ψ p := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
  · simp [twoLevelEmbedding_apply_of_ne hij U (Or.inl ⟨hpi, hpj⟩)]
  · intro q _ hqp; simp [twoLevelEmbedding_apply_of_ne hij U (Or.inl ⟨hpi, hpj⟩), hqp.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp
theorem twoLevelEmbedding_mulVec {N : ℕ} {i j : Fin N} (hij : i < j)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin N → ℂ) :
    (twoLevelEmbedding N i j hij U).1 *ᵥ ψ =
      Function.update (Function.update ψ i (U.1 0 0 * ψ i + U.1 0 1 * ψ j))
        j (U.1 1 0 * ψ i + U.1 1 1 * ψ j) := by
  ext p; by_cases hpj : p = j
  · subst hpj; simp
  · by_cases hpi : p = i
    · subst hpi; simp [Function.update_of_ne hpj]
    · simp [twoLevelEmbedding_mulVec_of_ne hij U ψ hpi hpj, hpj, hpi]

/-- Concrete two-level unitary embedding `K_{0,1}^{(3)} : U(2) → U(3)`. -/
noncomputable def twoLevelEmbeddingThreeZeroOne : UnitaryEmbedding 2 3 :=
  twoLevelEmbedding 3 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.2 Nat.zero_lt_one)
theorem twoLevelEmbeddingThreeZeroOne_def : twoLevelEmbeddingThreeZeroOne =
    twoLevelEmbedding 3 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.2 Nat.zero_lt_one) := by rfl
theorem twoLevelEmbeddingThreeZeroOne_apply_two (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (twoLevelEmbeddingThreeZeroOne U).1 ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
  exact twoLevelEmbedding_apply_of_ne (i := (⟨0, by omega⟩ : Fin 3)) (j := ⟨1, by omega⟩)
    (Fin.mk_lt_mk.2 Nat.zero_lt_one) U (p := ⟨2, by omega⟩) (Or.inl ⟨by simp, by simp⟩)

/-- For `2 ≤ N`, `QG(N)` forms a quantum dictionary. -/
theorem isQuantumDictionary_elementaryQuantumGates {N : ℕ} (hN : 2 ≤ N) :
    IsQuantumDictionary (elementaryQuantumGates N) := by
  let emb := twoLevelEmbedding N ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.2 Nat.zero_lt_one)
  refine ⟨⟨emb 1, mem_elementaryQuantumGates_iff.2 ⟨1, emb, rfl⟩⟩, ?_⟩
  ext U; simp only [Set.mem_image, mem_elementaryQuantumGates_iff]
  exact ⟨fun ⟨_, ⟨V, e, rfl⟩, h⟩ => ⟨star V, e, h ▸ e.map_star V⟩,
    fun ⟨V, e, h⟩ => ⟨e (star V), ⟨star V, e, rfl⟩, by rw [e.map_star, star_star, h]⟩⟩

end Papers.arxiv_2503_13388

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Papers.arxiv_2512_03333.PauliBasis

import Mathlib.Analysis.Matrix.Order

/-!
# Matrix Product Operator Density-Matrix Classes, Tensor Products, and Universal Rank Bounds

Formalizes the MPO density-matrix class, single-qubit separating
witnesses, tensor-product closure, and the constructive
universal bond-rank bound `r ≤ 2 ^ m` from
`arXiv:2512.03333v2` (`sn-article.tex` §7, L1097–1181, L1215–1258) under standard Lean axioms.

## Formalization Notes
* `sn-article.tex:1097–1118`: real-core `mpoClassReal` excludes `qubitMinusX`
  (`qubitMinusX_not_mem_mpoClassReal`); repaired via complex-core `mpoClass`.
* `sn-article.tex:1137`: open `(0, 1)` excludes `C = 1` (`qubitMinusX_not_mem_mpoClass_of_mem_Ioo`);
  repaired to `0 ≤ C₁, C₂` in `mpoClass_kronecker`.
* `sn-article.tex:1173`: omits `IsDensityMatrix`; refuted by `zero_not_mem_mpoClass` and repaired
  constructively in `mem_mpoClass_two_pow`.
-/

public section

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2512_03333

/-! ### 1. Index packing, real-core MPO class, and complex-core MPO class -/

/-- Equivalence appending two finite qubit configurations into `Fin (n₁ + n₂) → α`. -/
def finAppendEquiv (α : Type*) (n₁ n₂ : ℕ) :
    (Fin n₁ → α) × (Fin n₂ → α) ≃ (Fin (n₁ + n₂) → α) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun k ↦ z (Fin.castAdd n₂ k), fun k ↦ z (Fin.natAdd n₁ k))
  left_inv p := by ext k <;> simp
  right_inv z := by ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

/-- Definitional expansion of `finAppendEquiv`. -/
theorem finAppendEquiv_def (α : Type*) (n₁ n₂ : ℕ) (p : (Fin n₁ → α) × (Fin n₂ → α)) :
    finAppendEquiv α n₁ n₂ p = Fin.append p.1 p.2 := by rfl

@[simp, grind =] theorem finAppendEquiv_apply (α : Type*) (n₁ n₂ : ℕ)
    (p : (Fin n₁ → α) × (Fin n₂ → α)) : finAppendEquiv α n₁ n₂ p = Fin.append p.1 p.2 := by rfl

@[simp, grind =] theorem finAppendEquiv_symm_apply (α : Type*) (n₁ n₂ : ℕ)
    (z : Fin (n₁ + n₂) → α) : (finAppendEquiv α n₁ n₂).symm z =
      (fun k ↦ z (Fin.castAdd n₂ k), fun k ↦ z (Fin.natAdd n₁ k)) := by rfl

/-- Literal real-core tensor-train / MPO representation. -/
structure HasRealMPORep {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (r : Fin (n + 1) → ℕ) : Type where
  /-- Left boundary bond rank equals `1`. -/
  rank_zero : r 0 = 1
  /-- Right boundary bond rank equals `1`. -/
  rank_last : r (Fin.last n) = 1
  /-- Real tensor-train cores of shape `r_k × 4 × r_{k+1}`. -/
  cores : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ
  /-- Contracting `cores` reproduces every entry `ρ x y`. -/
  eval_eq : ∀ x y : Fin n → Fin 2, ρ x y =
    ((cores.prefixMat n le_rfl (fun k ↦ finProdFinEquiv (x k, y k))
      ⟨0, rank_zero.symm ▸ Nat.zero_lt_one⟩ ⟨0, rank_last.symm ▸ Nat.zero_lt_one⟩ : ℝ) : ℂ)

/-- Re-express `HasRealMPORep.eval_eq` via `TensorTrain.TTDecomposition.eval`. -/
theorem HasRealMPORep.eval_eq_eval {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (h : HasRealMPORep ρ r) (x y : Fin n → Fin 2) :
    ρ x y = (h.cores.eval (fun k ↦ finProdFinEquiv (x k, y k)) : ℂ) := by
  simpa [TensorTrain.TTDecomposition.eval_def] using h.eval_eq x y

/-- Literal real-core MPO density-matrix class. -/
def mpoClassReal (n R : ℕ) (C : ℝ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  { ρ | ρ.IsDensityMatrix ∧ ‖ρ‖ ≤ C ∧ ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧ r (Fin.last n) = 1 ∧
      (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧ Nonempty (HasRealMPORep ρ r) }

/-- Definitional expansion of `mpoClassReal`. -/
theorem mpoClassReal_def (n R : ℕ) (C : ℝ) : mpoClassReal n R C = { ρ | ρ.IsDensityMatrix ∧
    ‖ρ‖ ≤ C ∧ ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧ r (Fin.last n) = 1 ∧
    (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧ Nonempty (HasRealMPORep ρ r) } := by rfl

/-- Membership characterization for `mpoClassReal`. -/
@[simp] theorem mem_mpoClassReal_iff {n R : ℕ} {C : ℝ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} :
    ρ ∈ mpoClassReal n R C ↔ ρ.IsDensityMatrix ∧ ‖ρ‖ ≤ C ∧ ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧
      r (Fin.last n) = 1 ∧ (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧
      Nonempty (HasRealMPORep ρ r) := by rfl

/-- Repaired complex-core tensor-train / MPO representation (`G_k ∈ ℂ^{r_{k-1} × 2 × 2 × r_k}`). -/
structure HasMPORep {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (r : Fin (n + 1) → ℕ) : Type where
  /-- Left boundary bond rank equals `1`. -/
  rank_zero : r 0 = 1
  /-- Right boundary bond rank equals `1`. -/
  rank_last : r (Fin.last n) = 1
  /-- Complex tensor-train cores of shape `r_k × 4 × r_{k+1}`. -/
  cores : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℂ
  /-- Contracting `cores` reproduces every entry `ρ x y`. -/
  eval_eq : ∀ x y : Fin n → Fin 2, ρ x y =
    cores.prefixMat n le_rfl (fun k ↦ finProdFinEquiv (x k, y k))
      ⟨0, rank_zero.symm ▸ Nat.zero_lt_one⟩ ⟨0, rank_last.symm ▸ Nat.zero_lt_one⟩

/-- Construct `HasMPORep` using `TensorTrain.TTDecomposition.eval`. -/
def HasMPORep.ofEval {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℂ) (hr0 : r 0 = 1) (hrn : r (Fin.last n) = 1)
    (hG : ∀ x y, ρ x y = G.eval (fun k ↦ finProdFinEquiv (x k, y k))) : HasMPORep ρ r where
  rank_zero := hr0; rank_last := hrn; cores := G
  eval_eq x y := by simpa [TensorTrain.TTDecomposition.eval_def] using hG x y

/-- Re-express `HasMPORep.eval_eq` via `TensorTrain.TTDecomposition.eval`. -/
theorem HasMPORep.eval_eq_eval {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (h : HasMPORep ρ r) (x y : Fin n → Fin 2) :
    ρ x y = h.cores.eval (fun k ↦ finProdFinEquiv (x k, y k)) := by
  simpa [TensorTrain.TTDecomposition.eval_def] using h.eval_eq x y

private lemma prefixMat_map_ofReal {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (G : TensorTrain.TTDecomposition d n r ℝ) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) :
    (⟨fun p α s β ↦ (G.cores p α s β : ℂ)⟩ : TensorTrain.TTDecomposition d n r ℂ).prefixMat
        k hk i = (G.prefixMat k hk i).map Complex.ofReal := by
  induction k with
  | zero => ext α β; simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.map_apply,
      Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk)]
    ext α β; simp only [Matrix.mul_apply, Matrix.map_apply,
      TensorTrain.TTDecomposition.slice_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Embed a real-core MPO representation into a complex-core MPO representation. -/
def HasRealMPORep.toHasMPORep {n : ℕ} {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    {r : Fin (n + 1) → ℕ} (h : HasRealMPORep ρ r) : HasMPORep ρ r :=
  ⟨h.rank_zero, h.rank_last, ⟨fun p α s β ↦ (h.cores.cores p α s β : ℂ)⟩,
    fun x y ↦ by rw [prefixMat_map_ofReal, Matrix.map_apply, h.eval_eq]⟩

/-- Repaired complex-core MPO density-matrix class `mpoClass n R C`. -/
def mpoClass (n R : ℕ) (C : ℝ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  { ρ | ρ.IsDensityMatrix ∧ ‖ρ‖ ≤ C ∧ ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧ r (Fin.last n) = 1 ∧
      (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧ Nonempty (HasMPORep ρ r) }

/-- Definitional expansion of `mpoClass`. -/
theorem mpoClass_def (n R : ℕ) (C : ℝ) : mpoClass n R C = { ρ | ρ.IsDensityMatrix ∧ ‖ρ‖ ≤ C ∧
    ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧ r (Fin.last n) = 1 ∧
    (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧ Nonempty (HasMPORep ρ r) } := by rfl

/-- Membership characterization for `mpoClass`. -/
@[simp] theorem mem_mpoClass_iff {n R : ℕ} {C : ℝ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} :
    ρ ∈ mpoClass n R C ↔ ρ.IsDensityMatrix ∧ ‖ρ‖ ≤ C ∧ ∃ r : Fin (n + 1) → ℕ, r 0 = 1 ∧
      r (Fin.last n) = 1 ∧ (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ R) ∧
      Nonempty (HasMPORep ρ r) := by rfl

/-- Every real-core MPO density matrix belongs to `mpoClass`. -/
theorem mpoClassReal_subset_mpoClass (n R : ℕ) (C : ℝ) : mpoClassReal n R C ⊆ mpoClass n R C :=
  fun _ ⟨hρ, hn, r, h0, hn', hr, ⟨hrep⟩⟩ ↦ ⟨hρ, hn, r, h0, hn', hr, ⟨hrep.toHasMPORep⟩⟩

/-- Monotonicity of `mpoClass` in rank bound `R` and Frobenius-norm bound `C`. -/
theorem mpoClass_mono {n R₁ R₂ : ℕ} {C₁ C₂ : ℝ} (hR : R₁ ≤ R₂) (hC : C₁ ≤ C₂) :
    mpoClass n R₁ C₁ ⊆ mpoClass n R₂ C₂ :=
  fun _ ⟨hρ, hn, r, h0, hn', hr, ⟨hrep⟩⟩ ↦
    ⟨hρ, hn.trans hC, r, h0, hn', fun k hk0 hkn ↦ (hr k hk0 hkn).trans hR, ⟨hrep⟩⟩

/-! ### 2. Single-qubit test states `qubitMinusX`, `qubitPlusX` and Case 1 counterexample -/

private noncomputable def qubitBlochState (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((a / 2 : ℝ) : ℂ) • pauliAxis 0 + ((b / 2 : ℝ) : ℂ) • pauliAxis 1

private lemma isHermitian_qubitBlochState (a b : ℝ) : (qubitBlochState a b).IsHermitian := by
  have hs : ∀ (c : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → ((c : ℂ) • A).IsHermitian :=
    fun c {A} hA ↦ by rw [IsHermitian, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA.eq]
  exact ((hs _ isHermitian_one).add (hs _ (isHermitian_pauliAxis 0))).add
    (hs _ (isHermitian_pauliAxis 1))

private lemma trace_qubitBlochState (a b : ℝ) : (qubitBlochState a b).trace = 1 := by
  simp [qubitBlochState]

private lemma qubitBlochState_entry (a b : ℝ) (i j : Fin 2) :
    qubitBlochState a b i j = if i = j then (1 / 2 : ℂ)
      else if i = 0 then (((a : ℂ) - (b : ℂ) * I) / 2) else (((a : ℂ) + (b : ℂ) * I) / 2) := by
  fin_cases i <;> fin_cases j <;> simp [qubitBlochState, pauliAxis_zero, pauliAxis_one] <;> ring

private lemma qubitBlochState_mul_self {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    qubitBlochState a b * qubitBlochState a b = qubitBlochState a b := by
  have hsq : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, qubitBlochState_entry, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · linear_combination ((1 : ℂ) / 4) * hsq + (-(b : ℂ) ^ 2 / 4) * hI2
  · ring
  · ring
  · linear_combination ((1 : ℂ) / 4) * hsq + (-(b : ℂ) ^ 2 / 4) * hI2

private lemma isDensityMatrix_qubitBlochState {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (qubitBlochState a b).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]; refine ⟨?_, trace_qubitBlochState a b⟩
  rw [← qubitBlochState_mul_self hab, show qubitBlochState a b * qubitBlochState a b =
    (qubitBlochState a b)ᴴ * qubitBlochState a b by rw [(isHermitian_qubitBlochState a b).eq]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma frobeniusNorm_qubitBlochState {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖qubitBlochState a b‖ = 1 := by
  have hinner : ((‖qubitBlochState a b‖ ^ 2 : ℝ) : ℂ) =
      ((qubitBlochState a b)ᴴ * qubitBlochState a b).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hsq : ‖qubitBlochState a b‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    rw [hinner, (isHermitian_qubitBlochState a b).eq, qubitBlochState_mul_self hab,
      trace_qubitBlochState, Complex.ofReal_one]
  nlinarith [norm_nonneg (qubitBlochState a b)]

/-- Single-qubit state `σ(γ) = (1/2) (I - √γ X + √(1 - γ) Y)` (`sn-article.tex:1217`). -/
noncomputable def qubitMinusX (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    ((Real.sqrt γ / 2 : ℝ) : ℂ) • pauliAxis 0 + ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • pauliAxis 1

/-- Single-qubit state `ω(γ) = (1/2) (I + √γ X + √(1 - γ) Y)` (`sn-article.tex:1217`). -/
noncomputable def qubitPlusX (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((Real.sqrt γ / 2 : ℝ) : ℂ) • pauliAxis 0 + ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • pauliAxis 1

/-- Definitional expansion of `qubitMinusX`. -/
theorem qubitMinusX_def (γ : ℝ) : qubitMinusX γ =
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((Real.sqrt γ / 2 : ℝ) : ℂ) • pauliAxis 0 +
      ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • pauliAxis 1 := by rfl

/-- Definitional expansion of `qubitPlusX`. -/
theorem qubitPlusX_def (γ : ℝ) : qubitPlusX γ =
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((Real.sqrt γ / 2 : ℝ) : ℂ) • pauliAxis 0 +
      ((Real.sqrt (1 - γ) / 2 : ℝ) : ℂ) • pauliAxis 1 := by rfl

private lemma qubitMinusX_eq_bloch (γ : ℝ) :
    qubitMinusX γ = qubitBlochState (-Real.sqrt γ) (Real.sqrt (1 - γ)) := by
  simp [qubitMinusX_def, qubitBlochState, neg_div, sub_eq_add_neg]

private lemma sq_sqrt_add_sq_sqrt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (-Real.sqrt γ) ^ 2 + (Real.sqrt (1 - γ)) ^ 2 = 1 := by
  rw [neg_sq, Real.sq_sqrt hγ0, Real.sq_sqrt (sub_nonneg.mpr hγ1)]; ring

/-- `qubitMinusX γ` is Hermitian for every `γ : ℝ`. -/
theorem isHermitian_qubitMinusX (γ : ℝ) : (qubitMinusX γ).IsHermitian :=
  qubitMinusX_eq_bloch γ ▸ isHermitian_qubitBlochState _ _

/-- `qubitPlusX γ` is Hermitian for every `γ : ℝ`. -/
theorem isHermitian_qubitPlusX (γ : ℝ) : (qubitPlusX γ).IsHermitian :=
  isHermitian_qubitBlochState _ _

/-- `qubitMinusX γ` has trace `1` for every `γ : ℝ`. -/
@[simp] theorem trace_qubitMinusX (γ : ℝ) : (qubitMinusX γ).trace = 1 :=
  qubitMinusX_eq_bloch γ ▸ trace_qubitBlochState _ _

/-- `qubitPlusX γ` has trace `1` for every `γ : ℝ`. -/
@[simp] theorem trace_qubitPlusX (γ : ℝ) : (qubitPlusX γ).trace = 1 := trace_qubitBlochState _ _

/-- `qubitMinusX γ` is idempotent (`σ * σ = σ`) when `0 ≤ γ ≤ 1`. -/
theorem qubitMinusX_mul_self {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    qubitMinusX γ * qubitMinusX γ = qubitMinusX γ :=
  qubitMinusX_eq_bloch γ ▸ qubitBlochState_mul_self (sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- `qubitPlusX γ` is idempotent (`ω * ω = ω`) when `0 ≤ γ ≤ 1`. -/
theorem qubitPlusX_mul_self {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    qubitPlusX γ * qubitPlusX γ = qubitPlusX γ :=
  qubitBlochState_mul_self (by simpa using sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- `qubitMinusX γ` is a density matrix when `0 ≤ γ ≤ 1`. -/
theorem isDensityMatrix_qubitMinusX {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (qubitMinusX γ).IsDensityMatrix :=
  qubitMinusX_eq_bloch γ ▸ isDensityMatrix_qubitBlochState (sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- `qubitPlusX γ` is a density matrix when `0 ≤ γ ≤ 1`. -/
theorem isDensityMatrix_qubitPlusX {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (qubitPlusX γ).IsDensityMatrix :=
  isDensityMatrix_qubitBlochState (by simpa using sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- The Frobenius norm of `qubitMinusX γ` equals `1` for `0 ≤ γ ≤ 1`. -/
theorem frobeniusNorm_qubitMinusX {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ‖qubitMinusX γ‖ = 1 :=
  qubitMinusX_eq_bloch γ ▸ frobeniusNorm_qubitBlochState (sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- The Frobenius norm of `qubitPlusX γ` equals `1` for `0 ≤ γ ≤ 1`. -/
theorem frobeniusNorm_qubitPlusX {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ‖qubitPlusX γ‖ = 1 :=
  frobeniusNorm_qubitBlochState (by simpa using sq_sqrt_add_sq_sqrt hγ0 hγ1)

/-- Frobenius inner product of `qubitMinusX γ` and `qubitPlusX γ` equals `1 - γ`. -/
theorem frobenius_inner_qubitMinusX_qubitPlusX {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ⟪qubitMinusX γ, qubitPlusX γ⟫_ℂ = ((1 - γ : ℝ) : ℂ) := by
  have hs0 : (Real.sqrt γ : ℂ) ^ 2 = γ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
  have hs1 : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - γ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hγ1), Complex.ofReal_sub,
      Complex.ofReal_one]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_qubitMinusX γ).eq,
    qubitMinusX_eq_bloch]
  change (qubitBlochState _ _ * qubitBlochState (Real.sqrt γ) (Real.sqrt (1 - γ))).trace = _
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, qubitBlochState_entry,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring_nf; rw [hs0, hs1, hI2]; ring

private lemma piKronecker_fin_one_eq_submatrix (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker (fun _ : Fin 1 ↦ A) =
      A.submatrix (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2)) := by
  ext x y; simp [Matrix.piKronecker_apply]

/-- **Case 1 counterexample (`sn-article.tex:1106, 1217`)**: for `0 < γ < 1`, `qubitMinusX γ` does
not lie in the literal real-core MPO class `mpoClassReal 1 R 1` for any `R`. -/
theorem qubitMinusX_not_mem_mpoClassReal (R : ℕ) {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Matrix.piKronecker (fun _ : Fin 1 ↦ qubitMinusX γ) ∉ mpoClassReal 1 R 1 := by
  rintro ⟨_, _, r, _, _, _, ⟨hrep⟩⟩
  have him := congrArg Complex.im (hrep.eval_eq (fun _ ↦ 1) (fun _ ↦ 0))
  have hlhs : (Matrix.piKronecker (fun _ : Fin 1 ↦ qubitMinusX γ)
      (fun _ ↦ 1) (fun _ ↦ 0)).im = Real.sqrt (1 - γ) / 2 := by
    rw [Matrix.piKronecker_apply, Fin.prod_univ_one, qubitMinusX_eq_bloch]
    simp [qubitBlochState_entry]
  rw [hlhs, Complex.ofReal_im] at him; linarith [Real.sqrt_pos.mpr (sub_pos.mpr hγ1)]

private theorem oneQubit_mem_mpoClass (R : ℕ) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsDensityMatrix) : Matrix.piKronecker (fun _ : Fin 1 ↦ A) ∈ mpoClass 1 R 1 := by
  have hsub : (Matrix.piKronecker (fun _ : Fin 1 ↦ A)).IsDensityMatrix :=
    piKronecker_fin_one_eq_submatrix A ▸
      (Matrix.isDensityMatrix_submatrix_equiv (Equiv.funUnique (Fin 1) (Fin 2))).mpr hA
  refine ⟨hsub, frobeniusNorm_densityMatrix_le_one hsub, fun _ ↦ 1, rfl, rfl,
    fun k hk0 hk1 ↦ by omega, ⟨rfl, rfl,
      ⟨fun _ _ s _ ↦ let p := (finProdFinEquiv (m := 2) (n := 2)).symm s; A p.1 p.2⟩,
      fun x y ↦ by simp [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        Matrix.piKronecker_apply]⟩⟩

/-- `qubitMinusX γ` belongs to `mpoClass 1 r 1` for every `r : ℕ`. -/
theorem qubitMinusX_mem_mpoClass (r : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Matrix.piKronecker (fun _ : Fin 1 ↦ qubitMinusX γ) ∈ mpoClass 1 r 1 :=
  oneQubit_mem_mpoClass r (isDensityMatrix_qubitMinusX hγ0 hγ1)

/-- `qubitPlusX γ` belongs to `mpoClass 1 r 1` for every `r : ℕ`. -/
theorem qubitPlusX_mem_mpoClass (r : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Matrix.piKronecker (fun _ : Fin 1 ↦ qubitPlusX γ) ∈ mpoClass 1 r 1 :=
  oneQubit_mem_mpoClass r (isDensityMatrix_qubitPlusX hγ0 hγ1)

/-! ### 3. Tensor-product closure -/

private lemma frobeniusNorm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (A : Matrix α α ℂ) : ‖A.submatrix e e‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    exact Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦ rfl

private lemma frobeniusNorm_kronecker_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kronecker_apply, Complex.normSq_mul]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]

private def appendRank {n₁ n₂ : ℕ} (r₁ : Fin (n₁ + 1) → ℕ) (r₂ : Fin (n₂ + 1) → ℕ)
    (k : Fin (n₁ + n₂ + 1)) : ℕ :=
  if h : k.1 ≤ n₁ then r₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else r₂ ⟨k.1 - n₁, by omega⟩

private lemma appendRank_le {n₁ n₂ : ℕ} (r₁ : Fin (n₁ + 1) → ℕ) (r₂ : Fin (n₂ + 1) → ℕ)
    {k : ℕ} (hk : k ≤ n₁ + n₂) (hk1 : k ≤ n₁) :
    appendRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩ = r₁ ⟨k, Nat.lt_succ_of_le hk1⟩ := by
  simp [appendRank, hk1]

private lemma appendRank_ge {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (hr₁n : r₁ (Fin.last n₁) = 1) (hr₂0 : r₂ 0 = 1) {k : ℕ} (hk : k ≤ n₁ + n₂) (hk1 : n₁ ≤ k) :
    appendRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩ = r₂ ⟨k - n₁, by omega⟩ := by
  by_cases hkeq : k = n₁
  · subst hkeq; simp only [appendRank, le_rfl, ↓reduceDIte]
    rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
      show (⟨k - k, by omega⟩ : Fin (n₂ + 1)) = 0 from Fin.ext (by simp), hr₁n, hr₂0]
  · simp [appendRank, show ¬ k ≤ n₁ by omega]

private lemma appendRank_right {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (hr₁n : r₁ (Fin.last n₁) = 1) (hr₂0 : r₂ 0 = 1) {p : Fin (n₁ + n₂)} (hp : ¬ p.1 < n₁) :
    appendRank r₁ r₂ p.castSucc = r₂ ⟨p.1 - n₁, by omega⟩ ∧
      appendRank r₁ r₂ p.succ = r₂ (⟨p.1 - n₁, by omega⟩ : Fin n₂).succ :=
  ⟨appendRank_ge hr₁n hr₂0 p.2.le (by omega),
   (appendRank_ge hr₁n hr₂0 p.2 (by omega)).trans (congrArg r₂ (Fin.ext (by dsimp; omega)))⟩

private lemma r_zero_pos {n : ℕ} {r : Fin (n + 1) → ℕ} (hr : r 0 = 1) :
    0 < r ⟨0, Nat.zero_lt_succ n⟩ := by
  rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl, hr]; exact Nat.zero_lt_one

private lemma appendRank_zero_pos {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (hr₁0 : r₁ 0 = 1) : 0 < appendRank r₁ r₂ ⟨0, Nat.zero_lt_succ _⟩ := by
  rw [appendRank_le r₁ r₂ (Nat.zero_le _) (Nat.zero_le _)]; exact r_zero_pos hr₁0

private def appendTT {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (G₁ : TensorTrain.TTDecomposition n₁ (fun _ ↦ 4) r₁ ℂ)
    (G₂ : TensorTrain.TTDecomposition n₂ (fun _ ↦ 4) r₂ ℂ)
    (hr₁n : r₁ (Fin.last n₁) = 1) (hr₂0 : r₂ 0 = 1) :
    TensorTrain.TTDecomposition (n₁ + n₂) (fun _ ↦ 4) (appendRank r₁ r₂) ℂ where
  cores p α s β :=
    if hp : p.1 < n₁ then G₁.cores ⟨p.1, hp⟩ (Fin.cast (appendRank_le r₁ r₂ p.2.le hp.le) α) s
      (Fin.cast (appendRank_le r₁ r₂ p.2 hp) β)
    else let h := appendRank_right hr₁n hr₂0 hp
      G₂.cores ⟨p.1 - n₁, by omega⟩ (Fin.cast h.1 α) s (Fin.cast h.2 β)

private lemma cores_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℂ) {q₁ q₂ : Fin d} (hq : q₁ = q₂)
    {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.1 = a₂.1)
    {s₁ : Fin (n q₁)} {s₂ : Fin (n q₂)} (hs : s₁.1 = s₂.1)
    {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.1 = b₂.1) :
    T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
  subst hq; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]

private lemma prefixMat_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℂ) {a b : ℕ} {ha : a ≤ d} (hb : b ≤ d)
    (hab : a = b) (i : (p : Fin d) → Fin (n p))
    {α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)} {β : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} :
    T.prefixMat a ha i α β = T.prefixMat b hb i α (Fin.cast (congrArg r (Fin.ext hab)) β) := by
  subst hab; rfl

private lemma prefixMat_appendTT_left {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (G₁ : TensorTrain.TTDecomposition n₁ (fun _ ↦ 4) r₁ ℂ)
    (G₂ : TensorTrain.TTDecomposition n₂ (fun _ ↦ 4) r₂ ℂ)
    (hr₁n : r₁ (Fin.last n₁) = 1) (hr₂0 : r₂ 0 = 1) :
    ∀ (k : ℕ) (hk₁ : k ≤ n₁) (hk : k ≤ n₁ + n₂) (i : Fin (n₁ + n₂) → Fin 4)
      (α : Fin (appendRank r₁ r₂ ⟨0, Nat.zero_lt_succ _⟩))
      (β : Fin (appendRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩)),
      (appendTT G₁ G₂ hr₁n hr₂0).prefixMat k hk i α β =
        G₁.prefixMat k hk₁ (fun j ↦ i (Fin.castAdd n₂ j))
          (Fin.cast (appendRank_le r₁ r₂ (Nat.zero_le _) (Nat.zero_le _)) α)
          (Fin.cast (appendRank_le r₁ r₂ hk hk₁) β) := by
  intro k hk₁ hk i α; induction k with
  | zero => intro β; simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply,
      Fin.ext_iff, Fin.val_cast]
  | succ k ih =>
    intro β; have hk_le : k ≤ n₁ := Nat.le_of_succ_le hk₁
    simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    refine Fintype.sum_equiv (finCongr (appendRank_le r₁ r₂ (Nat.le_of_succ_le hk) hk_le))
      _ _ fun γ ↦ ?_
    rw [ih hk_le (Nat.le_of_succ_le hk) γ]
    simp only [TensorTrain.TTDecomposition.slice_apply, appendTT, show k < n₁ from hk₁, ↓reduceDIte,
      finCongr_apply]; congr 1

private lemma prefixMat_appendTT_right {n₁ n₂ : ℕ} {r₁ : Fin (n₁ + 1) → ℕ} {r₂ : Fin (n₂ + 1) → ℕ}
    (G₁ : TensorTrain.TTDecomposition n₁ (fun _ ↦ 4) r₁ ℂ)
    (G₂ : TensorTrain.TTDecomposition n₂ (fun _ ↦ 4) r₂ ℂ)
    (hr₁0 : r₁ 0 = 1) (hr₁n : r₁ (Fin.last n₁) = 1) (hr₂0 : r₂ 0 = 1) :
    ∀ (k₂ : ℕ) (hk₂ : k₂ ≤ n₂) (hk : n₁ + k₂ ≤ n₁ + n₂) (i : Fin (n₁ + n₂) → Fin 4)
      (β : Fin (appendRank r₁ r₂ ⟨n₁ + k₂, Nat.lt_succ_of_le hk⟩)),
      (appendTT G₁ G₂ hr₁n hr₂0).prefixMat (n₁ + k₂) hk i ⟨0, appendRank_zero_pos hr₁0⟩ β =
        G₁.prefixMat n₁ le_rfl (fun j ↦ i (Fin.castAdd n₂ j))
            ⟨0, r_zero_pos hr₁0⟩ ⟨0, hr₁n.symm ▸ Nat.zero_lt_one⟩ *
          G₂.prefixMat k₂ hk₂ (fun j ↦ i (Fin.natAdd n₁ j)) ⟨0, r_zero_pos hr₂0⟩
            (Fin.cast ((appendRank_ge (k := n₁ + k₂) hr₁n hr₂0 hk (Nat.le_add_right n₁ k₂)).trans
              (congrArg r₂ (Fin.ext (by dsimp; omega)))) β) := by
  intro k₂ hk₂ hk i; induction k₂ with
  | zero =>
    intro β
    have hkeq : appendRank r₁ r₂ ⟨n₁ + 0, Nat.lt_succ_of_le hk⟩ = r₂ ⟨0, Nat.zero_lt_succ n₂⟩ :=
      (appendRank_ge (k := n₁ + 0) hr₁n hr₂0 hk (Nat.le_add_right n₁ 0)).trans
        (congrArg r₂ (Fin.ext (by simp)))
    have hr2' : r₂ ⟨0, Nat.zero_lt_succ n₂⟩ = 1 := hr₂0
    have hβ0 : β.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (Fin.cast hkeq β).2 hr2')
    rw [prefixMat_congr _ (Nat.le_add_right n₁ n₂) (Nat.add_zero n₁),
      prefixMat_appendTT_left G₁ G₂ hr₁n hr₂0 n₁ le_rfl (Nat.le_add_right n₁ n₂) i
        ⟨0, appendRank_zero_pos hr₁0⟩ _,
      TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Fin.ext (by rw [Fin.val_cast, hβ0])))), mul_one]
    congr 1; exact Fin.ext hβ0
  | succ k₂ ih =>
    intro β; have hk₂_le : k₂ ≤ n₂ := Nat.le_of_succ_le hk₂
    have hk_le : n₁ + k₂ ≤ n₁ + n₂ := Nat.le_of_succ_le hk
    have hk' : (n₁ + k₂) + 1 ≤ n₁ + n₂ := by omega
    have hkeq : appendRank r₁ r₂ ⟨n₁ + k₂, Nat.lt_succ_of_le hk_le⟩ =
        r₂ ⟨k₂, Nat.lt_succ_of_le hk₂_le⟩ :=
      (appendRank_ge (k := n₁ + k₂) hr₁n hr₂0 hk_le (Nat.le_add_right n₁ k₂)).trans
        (congrArg r₂ (Fin.ext (by dsimp; omega)))
    rw [prefixMat_congr _ hk' (Nat.add_assoc n₁ k₂ 1).symm]
    simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hkeq) _ _ fun γ ↦ ?_
    rw [ih hk₂_le hk_le γ, mul_assoc]; congr 1
    simp only [TensorTrain.TTDecomposition.slice_apply, appendTT,
      show ¬ (n₁ + k₂ < n₁) by omega, ↓reduceDIte, finCongr_apply]
    refine congrArg₂ (· * ·) (congrArg _ (Fin.ext (by simp)))
      (cores_congr G₂ (Fin.ext (by dsimp; omega)) (by simp) (by simp) (by simp))

/-- **Tensor product lemma (`\label{lem: tensor product of MPS}`, `sn-article.tex:1135–1138`)**:
repaired from open `(0, 1)` to `0 ≤ C₁, C₂`, if `ρ₁ ∈ mpoClass n₁ R₁ C₁` and
`ρ₂ ∈ mpoClass n₂ R₂ C₂`, then `(ρ₁ ⊗ₖ ρ₂)` transported to `Fin (n₁ + n₂) → Fin 2` via
`finAppendEquiv` belongs to `mpoClass (n₁ + n₂) (max R₁ R₂) (C₁ * C₂)`. -/
theorem mpoClass_kronecker {n₁ n₂ R₁ R₂ : ℕ} {C₁ C₂ : ℝ} (_hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    (hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    {ρ₁ : Matrix (Fin n₁ → Fin 2) (Fin n₁ → Fin 2) ℂ}
    {ρ₂ : Matrix (Fin n₂ → Fin 2) (Fin n₂ → Fin 2) ℂ}
    (hρ₁ : ρ₁ ∈ mpoClass n₁ R₁ C₁) (hρ₂ : ρ₂ ∈ mpoClass n₂ R₂ C₂) :
    ((ρ₁ ⊗ₖ ρ₂).submatrix (finAppendEquiv (Fin 2) n₁ n₂).symm
        (finAppendEquiv (Fin 2) n₁ n₂).symm) ∈ mpoClass (n₁ + n₂) (max R₁ R₂) (C₁ * C₂) := by
  obtain ⟨hd₁, hnorm₁, r₁, hr₁0, hr₁n, hr₁_bd, ⟨hrep₁⟩⟩ := hρ₁
  obtain ⟨hd₂, hnorm₂, r₂, hr₂0, hr₂n, hr₂_bd, ⟨hrep₂⟩⟩ := hρ₂
  let e := finAppendEquiv (Fin 2) n₁ n₂
  have hdens : ((ρ₁ ⊗ₖ ρ₂).submatrix e.symm e.symm).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr
      (hd₁.posSemidef.kronecker hd₂.posSemidef), ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm fun p ↦ (ρ₁ ⊗ₖ ρ₂) p p]
    exact (Matrix.trace_kronecker ρ₁ ρ₂).trans (by rw [hd₁.trace, hd₂.trace, mul_one])
  have hr0 : appendRank r₁ r₂ 0 = 1 := by
    rw [show (0 : Fin (n₁ + n₂ + 1)) = ⟨0, Nat.zero_lt_succ _⟩ from rfl,
      appendRank_le r₁ r₂ (Nat.zero_le _) (Nat.zero_le _),
      show (⟨0, Nat.zero_lt_succ n₁⟩ : Fin (n₁ + 1)) = 0 from rfl, hr₁0]
  have hrn : appendRank r₁ r₂ (Fin.last (n₁ + n₂)) = 1 := by
    rw [Fin.last, appendRank_ge (k := n₁ + n₂) hr₁n hr₂0 le_rfl (Nat.le_add_right n₁ n₂)]
    exact (congrArg r₂ (Fin.ext (by dsimp; omega))).trans hr₂n
  have hrbd : ∀ k : Fin (n₁ + n₂ + 1), 0 < k.1 → k.1 < n₁ + n₂ →
      appendRank r₁ r₂ k ≤ max R₁ R₂ := by
    intro k hk0 hkn; by_cases hkn1 : k.1 ≤ n₁
    · rw [show k = ⟨k.1, k.2⟩ from rfl, appendRank_le r₁ r₂ (Nat.le_of_lt_succ k.2) hkn1]
      rcases eq_or_lt_of_le hkn1 with hkeq | hklt
      · rw [show (⟨k.1, Nat.lt_succ_of_le hkn1⟩ : Fin (n₁ + 1)) = Fin.last n₁ from Fin.ext hkeq,
          hr₁n]; exact le_trans hR₁ (le_max_left R₁ R₂)
      · exact (hr₁_bd ⟨k.1, Nat.lt_succ_of_le hkn1⟩ hk0 hklt).trans (le_max_left R₁ R₂)
    · rw [show k = ⟨k.1, k.2⟩ from rfl,
        appendRank_ge (k := k.1) hr₁n hr₂0 (Nat.le_of_lt_succ k.2) (by omega)]
      exact (hr₂_bd ⟨k.1 - n₁, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans
        (le_max_right R₁ R₂)
  refine ⟨hdens, (frobeniusNorm_submatrix_equiv e.symm _).symm ▸
      (frobeniusNorm_kronecker_eq ρ₁ ρ₂).symm ▸ mul_le_mul hnorm₁ hnorm₂ (norm_nonneg _) hC₁,
    appendRank r₁ r₂, hr0, hrn, hrbd, ⟨hr0, hrn, appendTT hrep₁.cores hrep₂.cores hr₁n hr₂0,
      fun x y ↦ ?_⟩⟩
  have hpref := prefixMat_appendTT_right hrep₁.cores hrep₂.cores hr₁0 hr₁n hr₂0 n₂ le_rfl le_rfl
    (fun k ↦ finProdFinEquiv (x k, y k)) ⟨0, hrn.symm ▸ Nat.zero_lt_one⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, finAppendEquiv_symm_apply]
  rw [hrep₁.eval_eq _ _, hrep₂.eval_eq _ _, hpref]; congr 1

/-- **Case 1 counterexample (`sn-article.tex:1137, 1239–1242`)**: for `0 ≤ γ ≤ 1`, any `R : ℕ`,
and any `C ∈ Set.Ioo (0 : ℝ) 1`, `σ(γ)` has Frobenius norm `1` and thus cannot belong to
`mpoClass 1 R C`, whereas `mpoClass_kronecker` (`0 ≤ C₁, C₂`) applies cleanly at `C = 1`. -/
theorem qubitMinusX_not_mem_mpoClass_of_mem_Ioo (R : ℕ) {γ C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hC : C ∈ Set.Ioo (0 : ℝ) 1) :
    Matrix.piKronecker (fun _ : Fin 1 ↦ qubitMinusX γ) ∉ mpoClass 1 R C := by
  intro hmem
  have hnorm : ‖Matrix.piKronecker (fun _ : Fin 1 ↦ qubitMinusX γ)‖ = 1 := by
    rw [piKronecker_fin_one_eq_submatrix,
      frobeniusNorm_submatrix_equiv (Equiv.funUnique (Fin 1) (Fin 2)),
      frobeniusNorm_qubitMinusX hγ0 hγ1]
  linarith [hmem.2.1, hC.2]

/-- Any `Matrix.piKronecker` product of `1`-qubit density matrices belongs to `mpoClass n r 1`
for every `r ≥ 1` via a bond-rank-`1` outer-product TT decomposition. -/
theorem piKronecker_mem_mpoClass_of_isDensityMatrix {n r : ℕ} (hr : 1 ≤ r)
    (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hf : ∀ l, (f l).IsDensityMatrix) :
    Matrix.piKronecker f ∈ mpoClass n r 1 := by
  have hdens : (Matrix.piKronecker f).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.piKronecker fun l ↦ (hf l).posSemidef, ?_⟩
    rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun l _ ↦ (hf l).trace
  refine ⟨hdens, frobeniusNorm_densityMatrix_le_one hdens, fun _ ↦ 1, rfl, rfl,
    fun _ _ _ ↦ hr, ⟨HasMPORep.ofEval (TensorTrain.TTDecomposition.ofOuterProd fun l i ↦
      let p := (finProdFinEquiv (m := 2) (n := 2)).symm i; f l p.1 p.2) rfl rfl fun x y ↦ ?_⟩⟩
  rw [TensorTrain.TTDecomposition.eval_ofOuterProd]
  simp [Matrix.outerProd_apply, Matrix.piKronecker_apply]

/-- Multi-qubit product-state membership in `mpoClass`: if each `1`-qubit factor lies in
`mpoClass 1 r 1` (`1 ≤ n`, `1 ≤ r`), then `Matrix.piKronecker f ∈ mpoClass n r 1`. -/
theorem piKronecker_oneQubit_mem_mpoClass {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ l, Matrix.piKronecker (fun _ : Fin 1 ↦ f l) ∈ mpoClass 1 r 1) :
    Matrix.piKronecker f ∈ mpoClass n r 1 := by
  refine piKronecker_mem_mpoClass_of_isDensityMatrix hr f fun l ↦ ?_
  have hsub : (Matrix.piKronecker (fun _ : Fin 1 ↦ f l)).IsDensityMatrix := (hf l).1
  rw [piKronecker_fin_one_eq_submatrix] at hsub
  exact (Matrix.isDensityMatrix_submatrix_equiv (Equiv.funUnique (Fin 1) (Fin 2))).mp hsub

/-! ### 4. Universal TT rank bound -/

/-- **Case 1 counterexample (`sn-article.tex:1173`)**: the zero matrix fails `IsDensityMatrix`
(`trace = 0 ≠ 1`), so `0 ∉ mpoClass m (2 ^ m) ‖0‖`. -/
theorem zero_not_mem_mpoClass (m : ℕ) :
    (0 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) ∉
      mpoClass m (2 ^ m) ‖(0 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)‖ := by
  intro h; have htr := h.1.trace; simp at htr

private noncomputable def tupleEquiv (k : ℕ) : (Fin k → Fin 4) ≃ Fin (4 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

private lemma tupleEquiv_symm_eq_of_val {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {α : Fin (4 ^ k₁)} {v : Fin k₂ → Fin 4} (h : α.1 = (tupleEquiv k₂ v).1) :
    (tupleEquiv k₁).symm α = v ∘ Fin.cast hk := by
  subst hk; exact (Equiv.symm_apply_eq _).mpr (Fin.ext h)

private lemma tupleEquiv_symm_eq_iff {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (α : Fin (4 ^ k₁)) (v : Fin k₂ → Fin 4) :
    (tupleEquiv k₁).symm α = v ∘ Fin.cast hk ↔ α.1 = (tupleEquiv k₂ v).1 := by
  subst hk; simp [Equiv.symm_apply_eq, Fin.ext_iff]

private def headVec {m : ℕ} (c : ℕ) (hc : c ≤ m) (i : Fin m → Fin 4) : Fin c → Fin 4 :=
  fun j ↦ i ⟨j.1, lt_of_lt_of_le j.2 hc⟩

private def tailVec {m : ℕ} (d : ℕ) (hd : d ≤ m) (i : Fin m → Fin 4) : Fin d → Fin 4 :=
  fun j ↦ i ⟨m - d + j.1, by omega⟩

private lemma min_four_pow_le_two_pow {m c : ℕ} (hc : c ≤ m) :
    min (4 ^ c) (4 ^ (m - c)) ≤ 2 ^ m := by
  have h4 : ∀ k, 4 ^ k = 2 ^ (2 * k) := fun k ↦ by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  by_cases h2 : 2 * c ≤ m
  · exact (min_le_left _ _).trans ((h4 c).symm ▸ Nat.pow_le_pow_right (by decide) h2)
  · exact (min_le_right _ _).trans ((h4 (m - c)).symm ▸ Nat.pow_le_pow_right (by decide) (by omega))

private def universalRank (m : ℕ) (c : Fin (m + 1)) : ℕ := min (4 ^ c.1) (4 ^ (m - c.1))

private lemma universalRank_zero (m : ℕ) : universalRank m 0 = 1 :=
  min_eq_left (Nat.one_le_pow m 4 (by decide))

private lemma universalRank_last (m : ℕ) : universalRank m (Fin.last m) = 1 := by
  simp only [universalRank, Fin.val_last, Nat.sub_self, pow_zero]
  exact min_eq_right (Nat.one_le_pow m 4 (by decide))

private lemma universalRank_of_le {m c : ℕ} (hc : c ≤ m) (hck : c ≤ m / 2) :
    universalRank m ⟨c, Nat.lt_succ_of_le hc⟩ = 4 ^ c :=
  min_eq_left (Nat.pow_le_pow_right (by decide) (by dsimp; omega))

private lemma universalRank_of_gt {m c : ℕ} (hc : c ≤ m) (hck : m / 2 < c) :
    universalRank m ⟨c, Nat.lt_succ_of_le hc⟩ = 4 ^ (m - c) :=
  min_eq_right (Nat.pow_le_pow_right (by decide) (by dsimp; omega))

private noncomputable def universalMidIdx {m : ℕ} (s : Fin 4)
    (a : Fin (m / 2) → Fin 4) (b : Fin (m - (m / 2 + 1)) → Fin 4) (j : Fin m) : Fin 4 :=
  if hj : j.1 < m / 2 then a ⟨j.1, hj⟩
  else if hjeq : j.1 = m / 2 then s
  else b ⟨j.1 - (m / 2 + 1), by have := j.2; omega⟩

private noncomputable def universalTT {m : ℕ} (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    TensorTrain.TTDecomposition m (fun _ ↦ 4) (universalRank m) ℂ where
  cores k α s β :=
    if hk : k.1 < m / 2 then
      have hl : universalRank m k.castSucc = 4 ^ k.1 := universalRank_of_le k.2.le hk.le
      have hr : universalRank m k.succ = 4 ^ (k.1 + 1) := universalRank_of_le k.2 hk
      if (tupleEquiv (k.1 + 1)).symm (Fin.cast hr β) =
          Fin.snoc ((tupleEquiv k.1).symm (Fin.cast hl α)) s then 1 else 0
    else if hkeq : k.1 = m / 2 then
      have hl : universalRank m k.castSucc = 4 ^ (m / 2) :=
        (universalRank_of_le k.2.le hkeq.le).trans (by rw [hkeq])
      have hr : universalRank m k.succ = 4 ^ (m - (m / 2 + 1)) := by
        rw [show k.succ = ⟨m / 2 + 1, Nat.succ_lt_succ (hkeq ▸ k.2)⟩ from Fin.ext (by simp [hkeq])]
        exact universalRank_of_gt (by omega) (by omega)
      let idx := universalMidIdx s ((tupleEquiv (m / 2)).symm (Fin.cast hl α))
        ((tupleEquiv (m - (m / 2 + 1))).symm (Fin.cast hr β))
      ρ (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (idx j)).1)
        (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (idx j)).2)
    else
      have hl : universalRank m k.castSucc = 4 ^ (m - k.1) :=
        universalRank_of_gt k.2.le (by omega)
      have hr : universalRank m k.succ = 4 ^ (m - (k.1 + 1)) :=
        universalRank_of_gt k.2 (by omega)
      if (tupleEquiv (m - k.1)).symm (Fin.cast hl α) = fun j ↦
          if hj0 : j.1 = 0 then s
          else (tupleEquiv (m - (k.1 + 1))).symm (Fin.cast hr β)
            ⟨j.1 - 1, by have := j.2; omega⟩
      then 1 else 0

private lemma suffixMat_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℂ) {a b : ℕ} {ha : a ≤ d} (hb : b ≤ d)
    (hab : a = b) (i : (p : Fin d) → Fin (n p))
    {α : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {β : Fin (r ⟨d, Nat.lt_succ_self d⟩)} :
    T.suffixMat a ha i α β = T.suffixMat b hb i (Fin.cast (congrArg r (Fin.ext hab)) α) β := by
  subst hab; rfl

private lemma prefixMat_universalTT {m : ℕ} (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ∀ (c : ℕ) (hc : c ≤ m / 2) (i : Fin m → Fin 4)
      (β : Fin (universalRank m ⟨c, Nat.lt_succ_of_le (hc.trans (Nat.div_le_self m 2))⟩)),
      (universalTT ρ).prefixMat c (hc.trans (Nat.div_le_self m 2)) i
          ⟨0, r_zero_pos (universalRank_zero m)⟩ β =
        if β.1 = (tupleEquiv c (headVec c (hc.trans (Nat.div_le_self m 2)) i)).1
        then 1 else 0 := by
  intro c hc i; induction c with
  | zero =>
    intro β; have hb : β.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq β.2 (universalRank_zero m))
    have h0 : (tupleEquiv 0 (headVec 0 (Nat.zero_le m) i)).1 = 0 := Nat.lt_one_iff.mp (by simp)
    rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Fin.ext hb.symm))),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hb.trans h0.symm)))]
  | succ c ih =>
    intro β; have hc_lt : c < m / 2 := hc; have hc_m : c < m := hc.trans (Nat.div_le_self m 2)
    let α₀ : Fin (universalRank m ⟨c, Nat.lt_succ_of_le hc_m.le⟩) :=
      Fin.cast (universalRank_of_le hc_m.le hc_lt.le).symm (tupleEquiv c (headVec c hc_m.le i))
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.sum_eq_single α₀]
    · rw [ih hc_lt.le α₀, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [α₀]))),
        one_mul, TensorTrain.TTDecomposition.slice_apply]
      simp only [universalTT, hc_lt, ↓reduceDIte]
      rw [tupleEquiv_symm_eq_of_val rfl (by simp [α₀] :
        (Fin.cast _ α₀).1 = (tupleEquiv c (headVec c hc_m.le i)).1)]
      have hsnoc : Fin.snoc (headVec c hc_m.le i ∘ Fin.cast rfl) (i ⟨c, hc_m⟩) =
          headVec (c + 1) hc_m i := by
        ext j; refine Fin.lastCases (by simp [headVec]) (fun j' ↦ by simp [headVec]) j
      rw [hsnoc]; simp only [Equiv.symm_apply_eq, Fin.ext_iff, Fin.val_cast]
    · intro α _ hne; rw [ih hc_lt.le α,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Fin.ext (by simpa [α₀] using h)))), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma suffixMat_universalTT {m : ℕ} (hm : 1 ≤ m)
    (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ∀ (d : ℕ) (hd : d ≤ m - (m / 2 + 1)) (i : Fin m → Fin 4)
      (α : Fin (universalRank m ⟨m - d, Nat.lt_succ_of_le (Nat.sub_le m d)⟩)),
      (universalTT ρ).suffixMat (m - d) (Nat.sub_le m d) i α
          ⟨0, (universalRank_last m).symm ▸ Nat.zero_lt_one⟩ =
        if α.1 = (tupleEquiv d (tailVec d (by omega) i)).1 then 1 else 0 := by
  intro d hd i; induction d with
  | zero =>
    intro α
    have h1 : universalRank m ⟨m - 0, Nat.lt_succ_of_le (Nat.sub_le m 0)⟩ = 1 :=
      (congrArg (universalRank m) (Fin.ext (by simp) : _ = Fin.last m)).trans
        (universalRank_last m)
    have ha : α.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq α.2 h1)
    have h0 : (tupleEquiv 0 (tailVec 0 (Nat.zero_le m) i)).1 = 0 := Nat.lt_one_iff.mp (by simp)
    rw [suffixMat_congr _ le_rfl (Nat.sub_zero m), TensorTrain.TTDecomposition.suffixMat_last,
      Matrix.one_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Fin.ext ha))),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (ha.trans h0.symm)))]
  | succ d ih =>
    intro α; have hk₀_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
    have hlt : m - (d + 1) < m := Nat.sub_lt_self (Nat.succ_pos d) (by omega)
    have hstep : m - (d + 1) + 1 = m - d := by omega
    have hd1 : d + 1 ≤ m := by omega
    have hrd : universalRank m ⟨m - d, Nat.lt_succ_of_le (Nat.sub_le m d)⟩ = 4 ^ d := by
      rw [universalRank_of_gt (Nat.sub_le m d) (by omega), show m - (m - d) = d by omega]
    let β₀ : Fin (universalRank m ⟨m - (d + 1) + 1, Nat.lt_succ_of_le hlt⟩) :=
      Fin.cast (congrArg (universalRank m) (Fin.ext hstep) |>.trans hrd).symm
        (tupleEquiv d (tailVec d (Nat.le_of_succ_le hd1) i))
    rw [TensorTrain.TTDecomposition.suffixMat_eq_slice_mul _ _ hlt, Matrix.mul_apply,
      Finset.sum_eq_single β₀]
    · rw [suffixMat_congr _ (Nat.sub_le m d) hstep, ih (Nat.le_of_succ_le hd),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [β₀]))), mul_one,
        TensorTrain.TTDecomposition.slice_apply]
      simp only [universalTT, show ¬ (m - (d + 1) < m / 2) by omega,
        show ¬ (m - (d + 1) = m / 2) by omega, ↓reduceDIte]
      rw [tupleEquiv_symm_eq_of_val (by omega : m - (m - (d + 1) + 1) = d) (by simp [β₀] :
        (Fin.cast _ β₀).1 = (tupleEquiv d (tailVec d (Nat.le_of_succ_le hd1) i)).1)]
      have hfn : (fun j : Fin (m - (m - (d + 1))) ↦ if hj0 : j.1 = 0 then i ⟨m - (d + 1), hlt⟩
          else (tailVec d (Nat.le_of_succ_le hd1) i ∘
              Fin.cast (by omega : m - (m - (d + 1) + 1) = d))
            ⟨j.1 - 1, by have := j.2; omega⟩) =
          tailVec (d + 1) hd1 i ∘ Fin.cast (by omega : m - (m - (d + 1)) = d + 1) := by
        funext j; dsimp only [Function.comp_apply, tailVec, Fin.cast]; split_ifs with hj0 <;>
          · refine congrArg i (Fin.ext ?_); dsimp only; omega
      rw [hfn]
      exact if_congr ((tupleEquiv_symm_eq_iff (by omega : m - (m - (d + 1)) = d + 1) _ _).trans
        (by simp only [Fin.val_cast])) rfl rfl
    · intro β _ hne; rw [suffixMat_congr _ (Nat.sub_le m d) hstep, ih (Nat.le_of_succ_le hd),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Fin.ext (by simpa [β₀] using h)))),
        mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma universalMidIdx_head_tail {m : ℕ} (hm : m / 2 < m) (i : Fin m → Fin 4) (j : Fin m) :
    universalMidIdx (i ⟨m / 2, hm⟩) (headVec (m / 2) hm.le i)
      (tailVec (m - (m / 2 + 1)) (Nat.sub_le m _) i) j = i j := by
  dsimp only [universalMidIdx]; split_ifs with hj hjk
  · rfl
  · congr 1; exact Fin.ext hjk.symm
  · dsimp only [tailVec]; congr 1; ext; dsimp; omega

private lemma universalTT_mid_core {m : ℕ} (hm : m / 2 < m)
    (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (a : Fin (m / 2) → Fin 4) (b : Fin (m - (m / 2 + 1)) → Fin 4)
    {α : Fin (universalRank m ⟨m / 2, Nat.lt_succ_of_le hm.le⟩)}
    {β : Fin (universalRank m ⟨m / 2 + 1, Nat.succ_lt_succ hm⟩)}
    (hα : α.1 = (tupleEquiv (m / 2) a).1)
    (hβ : β.1 = (tupleEquiv (m - (m / 2 + 1)) b).1) (s : Fin 4) :
    (universalTT ρ).cores ⟨m / 2, hm⟩ α s β =
      let idx := universalMidIdx s a b
      ρ (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (idx j)).1)
        (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (idx j)).2) := by
  simp only [universalTT, lt_irrefl, ↓reduceDIte]
  rw [tupleEquiv_symm_eq_of_val rfl (by simpa using hα),
    tupleEquiv_symm_eq_of_val rfl (by simpa using hβ)]; rfl

/-- **Constructive sharp repair of `\label{lem: rank bound on general TT}`
(`sn-article.tex:1171–1181`)**: every density matrix `ρ` on `m ≥ 1` qubits admits an explicit
MPO representation of bond rank `r c = min (4 ^ c) (4 ^ (m - c)) ≤ 2 ^ m` without Oseledets. -/
theorem mem_mpoClass_two_pow {m : ℕ} (hm : 1 ≤ m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ ∈ mpoClass m (2 ^ m) ‖ρ‖ := by
  have hk₀_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
  have h0pos : 0 < universalRank m ⟨0, Nat.zero_lt_succ m⟩ := r_zero_pos (universalRank_zero m)
  have hnpos : 0 < universalRank m (Fin.last m) := (universalRank_last m).symm ▸ Nat.zero_lt_one
  have : NeZero (universalRank m 0) := ⟨h0pos.ne'⟩
  have : NeZero (universalRank m (Fin.last m)) := ⟨hnpos.ne'⟩
  refine ⟨hρ, le_rfl, universalRank m, universalRank_zero m, universalRank_last m,
    fun c _ hcm ↦ min_four_pow_le_two_pow hcm.le,
    ⟨universalRank_zero m, universalRank_last m, universalTT ρ, fun x y ↦ ?_⟩⟩
  let i : Fin m → Fin 4 := fun j ↦ finProdFinEquiv (x j, y j)
  rw [show (universalTT ρ).prefixMat m le_rfl i ⟨0, h0pos⟩ ⟨0, hnpos⟩ = (universalTT ρ).eval i from
    (TensorTrain.TTDecomposition.eval_def (universalTT ρ) i).symm,
    TensorTrain.TTDecomposition.eval_eq_sum_prefix_slice_suffix (universalTT ρ) ⟨m / 2, hk₀_lt⟩ i]
  let α₀ : Fin (universalRank m ⟨m / 2, Nat.lt_succ_of_le hk₀_lt.le⟩) :=
    Fin.cast (universalRank_of_le hk₀_lt.le le_rfl).symm
      (tupleEquiv (m / 2) (headVec (m / 2) hk₀_lt.le i))
  let β₀ : Fin (universalRank m ⟨m / 2 + 1, Nat.succ_lt_succ hk₀_lt⟩) :=
    Fin.cast (universalRank_of_gt hk₀_lt (by omega)).symm
      (tupleEquiv (m - (m / 2 + 1)) (tailVec (m - (m / 2 + 1)) (Nat.sub_le m _) i))
  have hstep : m / 2 + 1 = m - (m - (m / 2 + 1)) := by omega
  rw [Finset.sum_eq_single α₀]
  · rw [Finset.sum_eq_single β₀]
    · have hp1 : (universalTT ρ).prefixMat (m / 2) hk₀_lt.le i ⟨0, h0pos⟩ α₀ = 1 := by
        simpa [α₀] using prefixMat_universalTT ρ (m / 2) le_rfl i α₀
      have hs1 : (universalTT ρ).suffixMat (m / 2 + 1) hk₀_lt i β₀ ⟨0, hnpos⟩ = 1 := by
        rw [suffixMat_congr _ (Nat.sub_le m _) hstep,
          suffixMat_universalTT hm ρ (m - (m / 2 + 1)) le_rfl i,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [β₀])))]
      rw [hp1, one_mul, hs1, mul_one, universalTT_mid_core hk₀_lt ρ
        (headVec (m / 2) hk₀_lt.le i) (tailVec (m - (m / 2 + 1)) (Nat.sub_le m _) i)
        (by simp [α₀]) (by simp [β₀]) (i ⟨m / 2, hk₀_lt⟩)]
      dsimp only; simp_rw [universalMidIdx_head_tail hk₀_lt i]
      rw [show (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (i j)).1) = x from
          funext fun j ↦ congrArg Prod.fst (Equiv.symm_apply_apply _ _),
        show (fun j ↦ ((finProdFinEquiv (m := 2) (n := 2)).symm (i j)).2) = y from
          funext fun j ↦ congrArg Prod.snd (Equiv.symm_apply_apply _ _)]
    · intro β _ hne; rw [suffixMat_congr _ (Nat.sub_le m _) hstep,
        suffixMat_universalTT hm ρ (m - (m / 2 + 1)) le_rfl i,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Fin.ext (by simpa [β₀] using h)))),
        mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro α _ hne; refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hp0 : (universalTT ρ).prefixMat (m / 2) hk₀_lt.le i ⟨0, h0pos⟩ α = 0 := by
      rw [prefixMat_universalTT ρ (m / 2) le_rfl i α,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Fin.ext (by simpa [α₀] using h))))]
    rw [hp0, zero_mul, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end Papers.arxiv_2512_03333

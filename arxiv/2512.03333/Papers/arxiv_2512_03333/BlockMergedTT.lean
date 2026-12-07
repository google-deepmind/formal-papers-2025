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

public import Papers.arxiv_2512_03333.LocalPerturbation
public import Papers.arxiv_2512_03333.TTPerturbation
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Block-Merged Tensor Trains and Sub-Chain Component Perturbation Bound

Formalizes the `{L, L + 1}` Frobenius coin partition (`mergedBlockLen`, `mergedBlockCountA`,
`mergedBlockCountB`, `exists_blockCounts_of_sq_lt`), contiguous sub-chain block merging of TT cores
(`restrictTT`, `mergeCore`, `mergedTT`, `mergedTT_eval`, `ttFrobNorm_mergedTT_eval`), and the
multi-linear sub-chain Frobenius perturbation bound (`frobenius_norm_corePhysMat_sub_mergeCore_le`,
`global_component_perturbation_bound`,
`arXiv:2512.03333v2`, `sn-article.tex` §4.4 L942–1004).

## Main declarations

* `mergedBlockLen`, `one_le_mergedBlockLen`, `le_two_pow_mergedBlockLen`,
  `sq_le_four_pow_mergedBlockLen`, `mergedBlockCountA`, `mergedBlockCountB`,
  `mergedBlockCounts_spec`, `exists_blockCounts_of_sq_lt`, `blockCount_mul_succ_le`.
* `mergedLen`, `mergedBlockLen_one_witness`, `mergedOffset`,
  `mergedRank`, `restrictRank`, `restrictTT`, `tuplePhysEquiv`, `mergeCore`, `mergedTT`,
  `blockIdxEquiv`, `mergedSiteEquiv`, `mergedTT_eval`, `ttFrobNorm_mergedTT_eval`,
  `ttFrobNorm_mergedTT_sub_eval`, `ttFrobNorm_coeffTensor`.
* `frobenius_norm_corePhysMat_mergeCore_le`, `frobenius_norm_corePhysMat_sub_mergeCore_le`,
  `global_component_perturbation_bound`.

## Source correspondence

* Frobenius coin partition (`sn-article.tex:954`) -> `mergedBlockLen`, `mergedBlockCounts_spec`,
  `exists_blockCounts_of_sq_lt`.
* Block-merged TT (`sn-article.tex:946, 954`) -> `mergedTT`, `mergedTT_eval`,
  `ttFrobNorm_mergedTT_eval`.
* `\label{eqn: global bound step 1}` (`sn-article.tex:979`) ->
  `frobenius_norm_corePhysMat_mergeCore_le`.
* `\label{eqn: global bound step 2}` (`sn-article.tex:984–998`) ->
  `frobenius_norm_corePhysMat_sub_mergeCore_le`.
* `\label{eqn: component bound 3}` (`sn-article.tex:956–1004`) ->
  `global_component_perturbation_bound`.

## Formalization Notes

* `sn-article.tex:954` sets `L = ⌈log₂ r_max⌉`, which vanishes when `r_max = 1` and degenerates
  `{L, L + 1}` block merging (`mergedBlockLen_one_witness`); repaired to
  `mergedBlockLen r_max = max 1 (Nat.clog 2 r_max)`.
-/

public section

namespace Papers.arxiv_2512_03333

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius

/-! ### 1. Private Frobenius and sub-chain helpers -/

private lemma frobenius_norm_sq_eq_sum_sq {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_mul_le {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma frobenius_norm_submatrix_equiv {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (A : Matrix I J ℝ) (e₁ : I' ≃ I) (e₂ : J' ≃ J) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  exact (e₁.sum_comp fun i ↦ ∑ j' : J', (A i (e₂ j')) ^ 2).trans
    (Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ (A i j) ^ 2)

private lemma frobenius_norm_sum_le {I J ι : Type*} [Fintype I] [Fintype J]
    (s : Finset ι) (f : ι → Matrix I J ℝ) :
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma corePhysMat_sum {rL phys rR : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin rL → Fin phys → Fin rR → ℝ) :
    corePhysMat (∑ x ∈ s, f x) = ∑ x ∈ s, corePhysMat (f x) := by
  ext i p
  simp [corePhysMat_apply, Finset.sum_apply, Matrix.sum_apply]

private lemma prefixMat_zero_apply {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (h0 : 0 ≤ d) (i : (q : Fin d) → Fin (m q))
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨0, Nat.lt_succ_of_le h0⟩)) :
    T.prefixMat 0 h0 i α β = if α.1 = β.1 then 1 else 0 := by
  let β' : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := β
  change T.prefixMat 0 h0 i α β' = if α.1 = β'.1 then 1 else 0
  rw [TensorTrain.TTDecomposition.prefixMat_zero]
  change (1 : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩))
    (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) ℝ) α β' = _
  rw [Matrix.one_apply]
  exact if_congr Fin.ext_iff rfl rfl

private lemma prefixMat_succ_apply {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (i : (q : Fin d) → Fin (m q)) (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩))
    (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    T.prefixMat (k + 1) hk i α β =
      ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        T.prefixMat k (Nat.le_of_succ_le hk) i α γ * T.cores ⟨k, hk⟩ γ (i ⟨k, hk⟩) β := by
  let β' : Fin (r (⟨k, hk⟩ : Fin d).succ) := β
  change T.prefixMat (k + 1) hk i α β' = _
  rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
  simp_rw [TensorTrain.TTDecomposition.slice_apply]
  rfl

private lemma prefixMat_cast_nat {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (i : (q : Fin d) → Fin (m q))
    {k₁ k₂ : ℕ} (heq : k₁ = k₂) (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d)
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k₁, Nat.lt_succ_of_le hk₁⟩)) :
    T.prefixMat k₁ hk₁ i α β =
      T.prefixMat k₂ hk₂ i α (Fin.cast (congrArg r (Fin.ext heq)) β) := by
  subst heq; rfl

private lemma prefixSubMat_zero_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (h0 : 0 ≤ d)
    (u : (q : {q : Fin d // q.1 < 0}) → Fin (m q.1)) :
    T.prefixSubMat 0 h0 u = 1 := rfl

private lemma prefixSubMat_succ_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d m r ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (u : (q : {q : Fin d // q.1 < k + 1}) → Fin (m q.1)) :
    T.prefixSubMat (k + 1) hk u =
      T.prefixSubMat k (Nat.le_of_succ_le hk) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) *
        T.slice ⟨k, hk⟩ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) := rfl

/-! ### 2. Block lengths and Frobenius coin partition (`sn-article.tex:946–955`) -/

section BlockPartition

/-- Block merging length `L = max 1 ⌈log₂ r_max⌉` (`sn-article.tex:954`, repaired at
`r_max = 1` so `1 ≤ L`). -/
def mergedBlockLen (r_max : ℕ) : ℕ := max 1 (Nat.clog 2 r_max)

/-- Definitional expansion of `mergedBlockLen`. -/
theorem mergedBlockLen_def (r_max : ℕ) : mergedBlockLen r_max = max 1 (Nat.clog 2 r_max) := by
  rfl

/-- `mergedBlockLen r_max` is always at least `1`. -/
theorem one_le_mergedBlockLen (r_max : ℕ) : 1 ≤ mergedBlockLen r_max :=
  le_max_left 1 (Nat.clog 2 r_max)

/-- `r_max ≤ 2 ^ mergedBlockLen r_max`. -/
theorem le_two_pow_mergedBlockLen (r_max : ℕ) : r_max ≤ 2 ^ mergedBlockLen r_max :=
  (Nat.le_pow_clog (by decide) r_max).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))

/-- `r_max ^ 2 ≤ 4 ^ mergedBlockLen r_max`, ensuring merged physical dimension `4 ^ L ≥ r_max ^ 2`
for `lemma: perturbational bound for TT` (`sn-article.tex:946`). -/
theorem sq_le_four_pow_mergedBlockLen (r_max : ℕ) : r_max ^ 2 ≤ 4 ^ mergedBlockLen r_max := by
  have h1 : r_max ^ 2 ≤ (2 ^ mergedBlockLen r_max) ^ 2 :=
    Nat.pow_le_pow_left (le_two_pow_mergedBlockLen r_max) 2
  have h4 : (2 ^ mergedBlockLen r_max) ^ 2 = 4 ^ mergedBlockLen r_max := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  exact h1.trans_eq h4

/-- Number of length-`L` blocks in the canonical `{L, L + 1}` decomposition
`n = a L + b (L + 1)`. -/
def mergedBlockCountA (n L : ℕ) : ℕ := n / L - n % L

/-- Number of length-`(L + 1)` blocks in `n = a L + b (L + 1)`. -/
def mergedBlockCountB (n L : ℕ) : ℕ := n % L

/-- When `1 ≤ L` and `L ^ 2 < n`, `a = n / L - n % L` and `b = n % L` satisfy
`a * L + b * (L + 1) = n`, `1 ≤ a`, `2 ≤ a + b`, and `(a + b) * (L + 1) ≤ 2 * n`. -/
theorem mergedBlockCounts_spec {n L : ℕ} (hL : 1 ≤ L) (hn : L ^ 2 < n) :
    let a := mergedBlockCountA n L
    let b := mergedBlockCountB n L
    a * L + b * (L + 1) = n ∧ 1 ≤ a ∧ 2 ≤ a + b ∧ (a + b) * (L + 1) ≤ 2 * n := by
  dsimp only [mergedBlockCountA, mergedBlockCountB]
  have hdiv_mod : (n / L) * L + n % L = n := by
    simpa [Nat.mul_comm] using Nat.div_add_mod n L
  have hmod : n % L < L := Nat.mod_lt n hL
  have hdiv_ge : L ≤ n / L := by
    by_contra hlt
    push Not at hlt
    have h1 : n / L + 1 ≤ L := hlt
    have h2 : (n / L) * L + L ≤ L * L := by
      calc (n / L) * L + L = (n / L + 1) * L := by ring
        _ ≤ L * L := Nat.mul_le_mul_right L h1
    have hsq : L ^ 2 = L * L := sq L
    omega
  have ha : 1 ≤ n / L - n % L := by omega
  have heq : (n / L - n % L) * L + (n % L) * (L + 1) = n := by
    have hsub : (n / L - n % L) * L + (n % L) * L = (n / L) * L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (hmod.le.trans hdiv_ge)]
    linarith
  have hn2 : 2 ≤ n := by nlinarith [hn]
  have hsum : 2 ≤ (n / L - n % L) + n % L := by
    have hadd : (n / L - n % L) + n % L = n / L := Nat.sub_add_cancel (hmod.le.trans hdiv_ge)
    rw [hadd]
    by_cases hL1 : L = 1
    · subst hL1; simp only [Nat.div_one]; exact hn2
    · have : 2 ≤ L := by omega
      exact this.trans hdiv_ge
  have hbound : ((n / L - n % L) + n % L) * (L + 1) ≤ 2 * n := by
    have hmul_eq : ((n / L - n % L) + n % L) * (L + 1) =
        ((n / L - n % L) * L + (n % L) * (L + 1)) + (n / L - n % L) := by ring
    have hle : n / L - n % L ≤ (n / L - n % L) * L := Nat.le_mul_of_pos_right _ hL
    omega
  exact ⟨heq, ha, hsum, hbound⟩

/-- Frobenius coin lemma (`sn-article.tex:954`): for `1 ≤ L` and `n > L ^ 2`, there exist
`a, b : ℕ` with `a * L + b * (L + 1) = n`, `1 ≤ a`, `2 ≤ a + b`, and `(a + b) * (L + 1) ≤ 2 * n`. -/
theorem exists_blockCounts_of_sq_lt {n L : ℕ} (hL : 1 ≤ L) (hn : L ^ 2 < n) :
    ∃ a b : ℕ, a * L + b * (L + 1) = n ∧ 1 ≤ a ∧ 2 ≤ a + b ∧ (a + b) * (L + 1) ≤ 2 * n :=
  ⟨mergedBlockCountA n L, mergedBlockCountB n L, mergedBlockCounts_spec hL hn⟩

/-- For any `{L, L + 1}` decomposition `a * L + b * (L + 1) = n` with `1 ≤ L`,
`(a + b) * (L + 1) ≤ 2 * n` and `a + b ≤ n`. -/
theorem blockCount_mul_succ_le {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n) :
    (a + b) * (L + 1) ≤ 2 * n ∧ a + b ≤ n := by
  have ha : a ≤ a * L := Nat.le_mul_of_pos_right a hL
  have hb : b ≤ b * (L + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos L)
  have h1 : (a + b) * (L + 1) = a * L + b * (L + 1) + a := by ring
  exact ⟨by omega, by omega⟩

end BlockPartition

/-! ### 3. Block-merged tensor trains (`mergedTT`) -/

section MergedTT

/-- Length of block `j : Fin (a + b)` in the `{L, L + 1}` partition: `L` for `j < a` and `L + 1`
for `a ≤ j`. -/
@[expose] def mergedLen (a b L : ℕ) (j : Fin (a + b)) : ℕ :=
  if j.1 < a then L else L + 1

@[simp, grind =]
theorem mergedLen_def (a b L : ℕ) (j : Fin (a + b)) :
    mergedLen a b L j = if j.1 < a then L else L + 1 := by rfl

/-- **Case 1 counterexample (`sn-article.tex:954`)**: when `r_max = 1`, the literal formula
`L = ⌈log₂(r_max)⌉` (`Int.ceil (Real.log 1 / Real.log 2)` and `Nat.clog 2 1`) equals `0`,
collapsing length-`L` merged blocks to zero qubits (`mergedLen a b 0 ⟨0, _⟩ = 0`), whereas
`mergedBlockLen 1 = 1` keeps every merged block non-empty. -/
theorem mergedBlockLen_one_witness :
    Int.ceil (Real.log (1 : ℝ) / Real.log 2) = 0 ∧ Nat.clog 2 1 = 0 ∧
      (∀ a b : ℕ, (ha : 0 < a) →
        mergedLen a b (Nat.clog 2 1) ⟨0, Nat.lt_of_lt_of_le ha (Nat.le_add_right a b)⟩ = 0) ∧
      mergedBlockLen 1 = 1 :=
  ⟨by simp, Nat.clog_one_right 2, fun _ _ ha ↦ by simp [mergedLen_def, Nat.clog_one_right, ha],
    by rw [mergedBlockLen_def, Nat.clog_one_right]; decide⟩

theorem one_le_mergedLen {a b L : ℕ} (hL : 1 ≤ L) (j : Fin (a + b)) :
    1 ≤ mergedLen a b L j := by
  simp only [mergedLen_def]; split_ifs <;> omega

theorem mergedLen_le_succ (a b L : ℕ) (j : Fin (a + b)) : mergedLen a b L j ≤ L + 1 := by
  simp only [mergedLen_def]; split_ifs <;> omega

/-- Starting qubit offset of cut `j : Fin (a + b + 1)` in the `{L, L + 1}` block partition. -/
@[expose] def mergedOffset (a b L : ℕ) (j : Fin (a + b + 1)) : ℕ :=
  if j.1 ≤ a then j.1 * L else a * L + (j.1 - a) * (L + 1)

theorem mergedOffset_def (a b L : ℕ) (j : Fin (a + b + 1)) :
    mergedOffset a b L j = if j.1 ≤ a then j.1 * L else a * L + (j.1 - a) * (L + 1) := by rfl

@[simp]
theorem mergedOffset_zero (a b L : ℕ) : mergedOffset a b L 0 = 0 := by
  simp [mergedOffset]

private lemma mergedOffset_of_le (a b L : ℕ) {j : Fin (a + b + 1)} (hj : j.1 ≤ a) :
    mergedOffset a b L j = j.1 * L := by
  simp only [mergedOffset, hj, ↓reduceIte]

private lemma mergedOffset_of_ge (a b L : ℕ) {j : Fin (a + b + 1)} (hj : a ≤ j.1) :
    mergedOffset a b L j = a * L + (j.1 - a) * (L + 1) := by
  simp only [mergedOffset]
  split_ifs with h
  · have heq : j.1 = a := by omega
    simp [heq]
  · rfl

theorem mergedOffset_last (a b L : ℕ) :
    mergedOffset a b L (Fin.last (a + b)) = a * L + b * (L + 1) := by
  rw [mergedOffset_of_ge a b L (by simp)]
  simp

theorem mergedOffset_succ (a b L : ℕ) (j : Fin (a + b)) :
    mergedOffset a b L j.succ = mergedOffset a b L j.castSucc + mergedLen a b L j := by
  simp only [mergedLen]
  by_cases hja : j.1 < a
  · have hj1 : j.castSucc.1 ≤ a := by simp [hja.le]
    have hj2 : j.succ.1 ≤ a := by simp; omega
    rw [mergedOffset_of_le a b L hj1, mergedOffset_of_le a b L hj2]
    simp only [Fin.val_succ, Fin.val_castSucc, hja, ↓reduceIte]; ring
  · have hj1 : a ≤ j.castSucc.1 := by simp; omega
    have hj2 : a ≤ j.succ.1 := by simp; omega
    rw [mergedOffset_of_ge a b L hj1, mergedOffset_of_ge a b L hj2]
    simp only [Fin.val_succ, Fin.val_castSucc, hja, ↓reduceIte]
    have hsub : j.1 + 1 - a = (j.1 - a) + 1 := by omega
    rw [hsub]; ring

theorem mergedOffset_le {a b L n : ℕ} (hn_eq : a * L + b * (L + 1) = n)
    (j : Fin (a + b + 1)) : mergedOffset a b L j ≤ n := by
  simp only [mergedOffset]
  split_ifs with h
  · exact (Nat.mul_le_mul_right L h).trans (by omega)
  · have hj : j.1 - a ≤ b := by have := j.2; omega
    have hmul : (j.1 - a) * (L + 1) ≤ b * (L + 1) := Nat.mul_le_mul_right (L + 1) hj
    omega

theorem mergedOffset_add_len_le {a b L n : ℕ} (hn_eq : a * L + b * (L + 1) = n)
    (j : Fin (a + b)) : mergedOffset a b L j.castSucc + mergedLen a b L j ≤ n := by
  rw [← mergedOffset_succ]
  exact mergedOffset_le hn_eq j.succ

/-- Bond rank profile of the block-merged tensor train. -/
@[expose] def mergedRank {a b L n : ℕ} (r : Fin (n + 1) → ℕ) (hn_eq : a * L + b * (L + 1) = n)
    (c : Fin (a + b + 1)) : ℕ :=
  r ⟨mergedOffset a b L c, Nat.lt_succ_of_le (mergedOffset_le hn_eq c)⟩

@[simp]
theorem mergedRank_apply {a b L n : ℕ} (r : Fin (n + 1) → ℕ) (hn_eq : a * L + b * (L + 1) = n)
    (c : Fin (a + b + 1)) :
    mergedRank r hn_eq c = r ⟨mergedOffset a b L c, Nat.lt_succ_of_le (mergedOffset_le hn_eq c)⟩ :=
  rfl

theorem mergedRank_zero {a b L n : ℕ} (r : Fin (n + 1) → ℕ) (hn_eq : a * L + b * (L + 1) = n) :
    mergedRank r hn_eq 0 = r 0 := by
  refine congrArg r (Fin.ext ?_)
  exact mergedOffset_zero a b L

theorem mergedRank_last {a b L n : ℕ} (r : Fin (n + 1) → ℕ) (hn_eq : a * L + b * (L + 1) = n) :
    mergedRank r hn_eq (Fin.last (a + b)) = r (Fin.last n) := by
  refine congrArg r (Fin.ext ?_)
  exact (mergedOffset_last a b L).trans hn_eq

instance instNeZeroMergedRankZero {a b L n : ℕ} (r : Fin (n + 1) → ℕ) [NeZero (r 0)]
    (hn_eq : a * L + b * (L + 1) = n) : NeZero (mergedRank r hn_eq 0) :=
  ⟨by rw [mergedRank_zero]; exact NeZero.ne (r 0)⟩

instance instNeZeroMergedRankLast {a b L n : ℕ} (r : Fin (n + 1) → ℕ) [NeZero (r (Fin.last n))]
    (hn_eq : a * L + b * (L + 1) = n) : NeZero (mergedRank r hn_eq (Fin.last (a + b))) :=
  ⟨by rw [mergedRank_last]; exact NeZero.ne (r (Fin.last n))⟩

/-- Bond rank profile on a contiguous sub-chain starting at `s0` of length `t`. -/
@[expose] def restrictRank {n : ℕ} (r : Fin (n + 1) → ℕ) (s0 t : ℕ) (hst : s0 + t ≤ n)
    (k : Fin (t + 1)) : ℕ :=
  r ⟨s0 + k.1, by omega⟩

@[simp]
theorem restrictRank_apply {n : ℕ} (r : Fin (n + 1) → ℕ) (s0 t : ℕ) (hst : s0 + t ≤ n)
    (k : Fin (t + 1)) : restrictRank r s0 t hst k = r ⟨s0 + k.1, by omega⟩ := rfl

/-- Contiguous sub-chain of `t` TT cores extracted from `G` starting at site `s0`. -/
def restrictTT {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (s0 t : ℕ) (hst : s0 + t ≤ n) :
    TensorTrain.TTDecomposition t (fun _ ↦ 4) (restrictRank r s0 t hst) ℝ where
  cores p α i β :=
    G.cores ⟨s0 + p.1, by omega⟩ α i
      (Fin.cast (congrArg r (Fin.ext (by dsimp [restrictRank]; omega))) β)

@[simp]
theorem restrictTT_cores_apply {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (s0 t : ℕ) (hst : s0 + t ≤ n) (p : Fin t)
    (α : Fin (restrictRank r s0 t hst p.castSucc)) (i : Fin 4)
    (β : Fin (restrictRank r s0 t hst p.succ)) :
    (restrictTT G s0 t hst).cores p α i β =
      G.cores ⟨s0 + p.1, by omega⟩ α i
        (Fin.cast (congrArg r (Fin.ext (by dsimp [restrictRank]; omega))) β) := by rfl

/-- Equivalence packing `t` single-site Pauli indices `Fin t → Fin 4` into `Fin (4 ^ t)`. -/
noncomputable def tuplePhysEquiv (t : ℕ) : (Fin t → Fin 4) ≃ Fin (4 ^ t) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Merged 3-way core obtained by contracting a length-`t` sub-chain `T`. -/
noncomputable def mergeCore {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ) :
    Fin (rSeg 0) → Fin (4 ^ t) → Fin (rSeg (Fin.last t)) → ℝ :=
  fun α s β ↦ T.prefixMat t le_rfl ((tuplePhysEquiv t).symm s) α β

@[simp]
theorem mergeCore_apply {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    (α : Fin (rSeg 0)) (s : Fin (4 ^ t)) (β : Fin (rSeg (Fin.last t))) :
    mergeCore T α s β = T.prefixMat t le_rfl ((tuplePhysEquiv t).symm s) α β := by rfl

/-- Block-merged tensor-train decomposition `(F_j)_{j = 1}^{a + b}` (`sn-article.tex:946, 954`). -/
noncomputable def mergedTT {a b L n : ℕ} (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) :
    TensorTrain.TTDecomposition (a + b) (fun j ↦ 4 ^ mergedLen a b L j) (mergedRank r hn_eq) ℝ where
  cores j α s β :=
    let s0 := mergedOffset a b L j.castSucc
    let lenJ := mergedLen a b L j
    let hle := mergedOffset_add_len_le hn_eq j
    let h0 : mergedRank r hn_eq j.castSucc = restrictRank r s0 lenJ hle 0 :=
      congrArg r (Fin.ext (by simp [s0]))
    let h1 : mergedRank r hn_eq j.succ = restrictRank r s0 lenJ hle (Fin.last lenJ) :=
      congrArg r (Fin.ext (by
        simp only [Fin.val_last, s0, lenJ]
        exact mergedOffset_succ a b L j))
    mergeCore (restrictTT G s0 lenJ hle) (Fin.cast h0 α) s (Fin.cast h1 β)

@[simp]
theorem mergedTT_cores_apply {a b L n : ℕ} (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (j : Fin (a + b)) (α : Fin (mergedRank r hn_eq j.castSucc))
    (s : Fin (4 ^ mergedLen a b L j)) (β : Fin (mergedRank r hn_eq j.succ)) :
    (mergedTT hn_eq G).cores j α s β =
      mergeCore (restrictTT G (mergedOffset a b L j.castSucc) (mergedLen a b L j)
          (mergedOffset_add_len_le hn_eq j))
        (Fin.cast (congrArg r (Fin.ext (by simp))) α) s
        (Fin.cast (congrArg r (Fin.ext (by
          simp only [Fin.val_last]
          exact mergedOffset_succ a b L j))) β) := by rfl

private lemma fin_heq_of_val_eq {m n : ℕ} (hm : m = n) {a : Fin m} {b : Fin n}
    (hv : a.1 = b.1) : HEq a b := by
  subst hm
  exact heq_of_eq (Fin.ext hv)

/-- Bijection between block-local qubit coordinates `Σ j, Fin (mergedLen a b L j)` and global
qubit indices `Fin n`. -/
def blockIdxEquiv {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n) :
    (Σ j : Fin (a + b), Fin (mergedLen a b L j)) ≃ Fin n where
  toFun p :=
    ⟨mergedOffset a b L p.1.castSucc + p.2.1,
      lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _)
        (mergedOffset_succ a b L p.1 ▸ mergedOffset_le hn_eq p.1.succ)⟩
  invFun l :=
    if hl : l.1 < a * L then
      have hj : l.1 / L < a := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_right L hle
        have := Nat.div_mul_le_self l.1 L
        omega
      ⟨⟨l.1 / L, Nat.lt_of_lt_of_le hj (Nat.le_add_right a b)⟩,
        ⟨l.1 % L, by simpa [mergedLen, hj] using Nat.mod_lt l.1 hL⟩⟩
    else
      let m := l.1 - a * L
      have hm : m < b * (L + 1) := by omega
      have hj : m / (L + 1) < b := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_right (L + 1) hle
        have := Nat.div_mul_le_self m (L + 1)
        omega
      ⟨⟨a + m / (L + 1), Nat.add_lt_add_left hj a⟩,
        ⟨m % (L + 1), by
          have hna : ¬ a + m / (L + 1) < a := Nat.not_lt.mpr (Nat.le_add_right a _)
          simpa [mergedLen, hna] using Nat.mod_lt m (Nat.succ_pos L)⟩⟩
  left_inv p := by
    rcases p with ⟨j, q⟩
    dsimp only
    by_cases hja : j.1 < a
    · have hlt : mergedOffset a b L j.castSucc + q.1 < a * L := by
        have hq : q.1 < L := by simpa [mergedLen, hja] using q.2
        rw [mergedOffset_of_le a b L hja.le]
        have hj1 : (j.1 + 1) * L ≤ a * L := Nat.mul_le_mul_right L hja
        rw [Fin.val_castSucc]
        linarith
      rw [dite_eq_left hlt]
      have hq : q.1 < L := by simpa [mergedLen, hja] using q.2
      have hdiv : (mergedOffset a b L j.castSucc + q.1) / L = j.1 := by
        rw [mergedOffset_of_le a b L hja.le, Fin.val_castSucc, add_comm, mul_comm j.1 L,
          Nat.add_mul_div_left q.1 j.1 hL, Nat.div_eq_of_lt hq, zero_add]
      have hmod : (mergedOffset a b L j.castSucc + q.1) % L = q.1 := by
        rw [mergedOffset_of_le a b L hja.le, Fin.val_castSucc, add_comm, mul_comm j.1 L,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
      exact Sigma.ext (Fin.ext hdiv)
        (fin_heq_of_val_eq (congrArg (mergedLen a b L) (Fin.ext hdiv)) hmod)
    · have hjge : a ≤ j.1 := by omega
      have hge : ¬ mergedOffset a b L j.castSucc + q.1 < a * L := by
        rw [mergedOffset_of_ge a b L hjge]; omega
      rw [dite_eq_right hge]
      have hq : q.1 < L + 1 := by simpa [mergedLen, hja] using q.2
      have hsub : a * L + (j.1 - a) * (L + 1) + q.1 - a * L = (j.1 - a) * (L + 1) + q.1 := by
        omega
      have hdiv : (mergedOffset a b L j.castSucc + q.1 - a * L) / (L + 1) = j.1 - a := by
        rw [mergedOffset_of_ge a b L hjge, Fin.val_castSucc, hsub, add_comm,
          mul_comm (j.1 - a) (L + 1), Nat.add_mul_div_left q.1 (j.1 - a) (Nat.succ_pos L),
          Nat.div_eq_of_lt hq, zero_add]
      have hmod : (mergedOffset a b L j.castSucc + q.1 - a * L) % (L + 1) = q.1 := by
        rw [mergedOffset_of_ge a b L hjge, Fin.val_castSucc, hsub, add_comm,
          mul_comm (j.1 - a) (L + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
      have hfst : a + (mergedOffset a b L j.castSucc + q.1 - a * L) / (L + 1) = j.1 := by
        rw [hdiv]; omega
      exact Sigma.ext (Fin.ext hfst)
        (fin_heq_of_val_eq (congrArg (mergedLen a b L) (Fin.ext hfst)) hmod)
  right_inv l := by
    dsimp only
    by_cases hl : l.1 < a * L
    · rw [dite_eq_left hl]
      have hj : l.1 / L < a := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_right L hle
        have := Nat.div_mul_le_self l.1 L
        omega
      refine Fin.ext ?_
      dsimp only
      rw [mergedOffset_of_le a b L (by simp [hj.le])]
      simpa [Nat.mul_comm] using Nat.div_add_mod l.1 L
    · rw [dite_eq_right hl]
      refine Fin.ext ?_
      dsimp only
      rw [mergedOffset_of_ge a b L (by simp), Fin.val_castSucc]
      dsimp only
      have hsub : a + (l.1 - a * L) / (L + 1) - a = (l.1 - a * L) / (L + 1) :=
        Nat.add_sub_cancel_left _ _
      rw [hsub, mul_comm ((l.1 - a * L) / (L + 1)) (L + 1), add_assoc,
        Nat.div_add_mod (l.1 - a * L) (L + 1)]
      exact Nat.add_sub_of_le (Nat.not_lt.mp hl)

/-- Global multi-index equivalence between merged physical modes and `Fin n → Fin 4`. -/
noncomputable def mergedSiteEquiv {a b L n : ℕ} (hL : 1 ≤ L)
    (hn_eq : a * L + b * (L + 1) = n) :
    ((j : Fin (a + b)) → Fin (4 ^ mergedLen a b L j)) ≃ (Fin n → Fin 4) where
  toFun i l :=
    let p := (blockIdxEquiv hL hn_eq).symm l
    ((tuplePhysEquiv (mergedLen a b L p.1)).symm (i p.1)) p.2
  invFun i j :=
    tuplePhysEquiv (mergedLen a b L j) fun q ↦ i (blockIdxEquiv hL hn_eq ⟨j, q⟩)
  left_inv i := by
    funext j
    dsimp only
    have hfn : (fun q : Fin (mergedLen a b L j) ↦
        let p := (blockIdxEquiv hL hn_eq).symm (blockIdxEquiv hL hn_eq ⟨j, q⟩)
        ((tuplePhysEquiv (mergedLen a b L p.1)).symm (i p.1)) p.2) =
        (tuplePhysEquiv (mergedLen a b L j)).symm (i j) := by
      funext q
      dsimp only
      rw [(blockIdxEquiv hL hn_eq).symm_apply_apply ⟨j, q⟩]
    rw [hfn, (tuplePhysEquiv _).apply_symm_apply]
  right_inv i := by
    funext l
    dsimp only
    rw [(tuplePhysEquiv _).symm_apply_apply]
    exact congrArg i ((blockIdxEquiv hL hn_eq).apply_symm_apply l)

private lemma prefixMat_mul_restrictTT_prefixMat {n : ℕ} {r : Fin (n + 1) → ℕ}
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (s0 t : ℕ) (hst : s0 + t ≤ n) (u : Fin n → Fin 4) (k : ℕ) (hk : k ≤ t)
    (α : Fin (r ⟨0, Nat.zero_lt_succ n⟩)) (γ : Fin (r ⟨s0 + k, by omega⟩)) :
    (∑ β : Fin (r ⟨s0, by omega⟩),
      G.prefixMat s0 (by omega) u α β *
        (restrictTT G s0 t hst).prefixMat k hk (fun q ↦ u ⟨s0 + q.1, by omega⟩)
          (Fin.cast (by simp [restrictRank]) β) γ) =
      G.prefixMat (s0 + k) (by omega) u α γ := by
  induction k with
  | zero =>
    have hsum :
        (∑ β : Fin (r ⟨s0, by omega⟩),
          G.prefixMat s0 (by omega) u α β *
            (restrictTT G s0 t hst).prefixMat 0 hk (fun q ↦ u ⟨s0 + q.1, by omega⟩)
              (Fin.cast (by simp [restrictRank]) β) γ) =
        ∑ β : Fin (r ⟨s0, by omega⟩),
          G.prefixMat s0 (by omega) u α β * (if β.1 = γ.1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hzero :
          (restrictTT G s0 t hst).prefixMat 0 hk (fun q ↦ u ⟨s0 + q.1, by omega⟩)
            (Fin.cast (by simp [restrictRank]) β) γ =
          if β.1 = γ.1 then (1 : ℝ) else 0 := by
        let β' : Fin (restrictRank r s0 t hst ⟨0, Nat.zero_lt_succ t⟩) :=
          Fin.cast (by simp [restrictRank]) β
        let γ' : Fin (restrictRank r s0 t hst ⟨0, Nat.lt_succ_of_le hk⟩) := γ
        change (restrictTT G s0 t hst).prefixMat 0 hk _ β' γ' = _
        rw [prefixMat_zero_apply]
        rfl
      rw [hzero]
    rw [hsum]
    let γ₀ : Fin (r ⟨s0, by omega⟩) := Fin.cast (congrArg r (Fin.ext (by simp))) γ
    rw [Finset.sum_eq_single γ₀
      (fun β _ hne ↦ by simp [show β.1 ≠ γ.1 from fun h ↦ hne (Fin.ext (by simpa [γ₀] using h))])
      (fun h ↦ False.elim (h (Finset.mem_univ γ₀)))]
    simp [γ₀]
  | succ k ih =>
    have hk_le : k ≤ t := Nat.le_of_succ_le hk
    have hswap :
        (∑ β : Fin (r ⟨s0, by omega⟩),
          G.prefixMat s0 (by omega) u α β *
            (restrictTT G s0 t hst).prefixMat (k + 1) hk (fun q ↦ u ⟨s0 + q.1, by omega⟩)
              (Fin.cast (by simp [restrictRank]) β) γ) =
        ∑ δ : Fin (r ⟨s0 + k, by omega⟩),
          (∑ β : Fin (r ⟨s0, by omega⟩),
            G.prefixMat s0 (by omega) u α β *
              (restrictTT G s0 t hst).prefixMat k hk_le (fun q ↦ u ⟨s0 + q.1, by omega⟩)
                (Fin.cast (by simp [restrictRank]) β) δ) *
            (restrictTT G s0 t hst).cores ⟨k, hk⟩ δ (u ⟨s0 + k, by omega⟩) γ := by
      have hstep : ∀ β : Fin (r ⟨s0, by omega⟩),
          (restrictTT G s0 t hst).prefixMat (k + 1) hk (fun q ↦ u ⟨s0 + q.1, by omega⟩)
            (Fin.cast (by simp [restrictRank]) β) γ =
          ∑ δ : Fin (r ⟨s0 + k, by omega⟩),
            (restrictTT G s0 t hst).prefixMat k hk_le (fun q ↦ u ⟨s0 + q.1, by omega⟩)
              (Fin.cast (by simp [restrictRank]) β) δ *
              (restrictTT G s0 t hst).cores ⟨k, hk⟩ δ (u ⟨s0 + k, by omega⟩) γ := fun β ↦ by
        let β' : Fin (restrictRank r s0 t hst ⟨0, Nat.zero_lt_succ t⟩) :=
          Fin.cast (by simp [restrictRank]) β
        let γ' : Fin (restrictRank r s0 t hst ⟨k + 1, Nat.lt_succ_of_le hk⟩) := γ
        change (restrictTT G s0 t hst).prefixMat (k + 1) hk _ β' γ' = _
        rw [prefixMat_succ_apply]
        exact (finCongr (show restrictRank r s0 t hst ⟨k, Nat.lt_succ_of_le hk_le⟩ =
          r ⟨s0 + k, by omega⟩ from rfl)).sum_comp fun δ : Fin (r ⟨s0 + k, by omega⟩) ↦
            (restrictTT G s0 t hst).prefixMat k hk_le (fun q ↦ u ⟨s0 + q.1, by omega⟩)
              (Fin.cast (by simp [restrictRank]) β) δ *
              (restrictTT G s0 t hst).cores ⟨k, hk⟩ δ (u ⟨s0 + k, by omega⟩) γ
      simp_rw [hstep, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hswap]
    have hsuc :
        G.prefixMat (s0 + (k + 1)) (by omega) u α γ =
          ∑ δ : Fin (r ⟨s0 + k, by omega⟩),
            G.prefixMat (s0 + k) (by omega) u α δ *
              G.cores ⟨s0 + k, by omega⟩ δ (u ⟨s0 + k, by omega⟩)
                (Fin.cast (congrArg r (Fin.ext (by simp; omega))) γ) := by
      have hcast :
          G.prefixMat (s0 + (k + 1)) (by omega) u α γ =
            G.prefixMat ((s0 + k) + 1) (by omega) u α
              (Fin.cast (congrArg r (Fin.ext (by simp; omega))) γ) :=
        prefixMat_cast_nat G u (by omega) (by omega) (by omega) α γ
      rw [hcast, prefixMat_succ_apply]
    rw [hsuc]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [ih hk_le δ]
    rfl

private lemma mergedRank_zero_mk {a b L n : ℕ} (r : Fin (n + 1) → ℕ)
    (hn_eq : a * L + b * (L + 1) = n) :
    mergedRank r hn_eq ⟨0, Nat.zero_lt_succ (a + b)⟩ = r ⟨0, Nat.zero_lt_succ n⟩ :=
  congrArg r (Fin.ext (mergedOffset_zero a b L))

private lemma mergedTT_prefixMat {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) :
    ∀ (j : ℕ) (hj : j ≤ a + b)
      (iBlock : (q : Fin (a + b)) → Fin (4 ^ mergedLen a b L q))
      (α : Fin (mergedRank r hn_eq ⟨0, Nat.zero_lt_succ (a + b)⟩))
      (β : Fin (mergedRank r hn_eq ⟨j, Nat.lt_succ_of_le hj⟩)),
      (mergedTT hn_eq G).prefixMat j hj iBlock α β =
        G.prefixMat (mergedOffset a b L ⟨j, Nat.lt_succ_of_le hj⟩)
          (mergedOffset_le hn_eq _) (mergedSiteEquiv hL hn_eq iBlock)
          (Fin.cast (mergedRank_zero_mk r hn_eq) α) β := by
  intro j
  induction j with
  | zero =>
    intro hj iBlock α β
    rw [prefixMat_zero_apply]
    have h0 : mergedOffset a b L ⟨0, Nat.lt_succ_of_le hj⟩ = 0 := mergedOffset_zero a b L
    rw [prefixMat_cast_nat G (mergedSiteEquiv hL hn_eq iBlock) h0
      (mergedOffset_le hn_eq _) (Nat.zero_le n) (Fin.cast (mergedRank_zero_mk r hn_eq) α) β,
      prefixMat_zero_apply]
    rfl
  | succ j ih =>
    intro hj iBlock α β
    have hj_le : j ≤ a + b := Nat.le_of_succ_le hj
    rw [prefixMat_succ_apply]
    simp_rw [ih hj_le iBlock α]
    let j' : Fin (a + b) := ⟨j, hj⟩
    let s0 := mergedOffset a b L j'.castSucc
    let lenJ := mergedLen a b L j'
    let hle := mergedOffset_add_len_le hn_eq j'
    have hstep :
        (∑ γ : Fin (mergedRank r hn_eq ⟨j, Nat.lt_succ_of_le hj_le⟩),
          G.prefixMat s0 (mergedOffset_le hn_eq j'.castSucc) (mergedSiteEquiv hL hn_eq iBlock)
              (Fin.cast (mergedRank_zero_mk r hn_eq) α) γ *
            (mergedTT hn_eq G).cores j' γ (iBlock j') β) =
        ∑ γ : Fin (r ⟨s0, Nat.lt_succ_of_le (mergedOffset_le hn_eq j'.castSucc)⟩),
          G.prefixMat s0 (by omega) (mergedSiteEquiv hL hn_eq iBlock)
              (Fin.cast (mergedRank_zero_mk r hn_eq) α) γ *
            (restrictTT G s0 lenJ hle).prefixMat lenJ le_rfl
              (fun q ↦ mergedSiteEquiv hL hn_eq iBlock ⟨s0 + q.1, by omega⟩)
              (Fin.cast (by simp [restrictRank]) γ)
              (Fin.cast (congrArg r (Fin.ext (by
                simp only [s0, lenJ]
                exact mergedOffset_succ a b L j'))) β) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      congr 1
      simp only [mergedTT, mergeCore_apply]
      congr 1
      have harg : (tuplePhysEquiv lenJ).symm (iBlock j') =
          fun q : Fin lenJ ↦ mergedSiteEquiv hL hn_eq iBlock ⟨s0 + q.1, by omega⟩ := by
        funext q
        simp only [mergedSiteEquiv, Equiv.coe_fn_mk]
        have hblk : blockIdxEquiv hL hn_eq ⟨j', q⟩ = ⟨s0 + q.1, by omega⟩ := rfl
        rw [← hblk, (blockIdxEquiv hL hn_eq).symm_apply_apply ⟨j', q⟩]
      rw [harg]
    change (∑ γ : Fin (mergedRank r hn_eq ⟨j, Nat.lt_succ_of_le hj_le⟩),
      G.prefixMat s0 (mergedOffset_le hn_eq j'.castSucc) (mergedSiteEquiv hL hn_eq iBlock)
        (Fin.cast (mergedRank_zero_mk r hn_eq) α) γ *
      (mergedTT hn_eq G).cores j' γ (iBlock j') β) = _
    rw [hstep]
    have hmul := prefixMat_mul_restrictTT_prefixMat G s0 lenJ hle
      (mergedSiteEquiv hL hn_eq iBlock) lenJ le_rfl (Fin.cast (mergedRank_zero_mk r hn_eq) α)
      (Fin.cast (congrArg r (Fin.ext (by
        simp only [s0, lenJ]
        exact mergedOffset_succ a b L j'))) β)
    refine hmul.trans ?_
    have hsuc : s0 + lenJ = mergedOffset a b L ⟨j + 1, Nat.lt_succ_of_le hj⟩ :=
      (mergedOffset_succ a b L j').symm
    exact prefixMat_cast_nat G (mergedSiteEquiv hL hn_eq iBlock) hsuc (by omega)
      (mergedOffset_le hn_eq _) (Fin.cast (mergedRank_zero_mk r hn_eq) α) _

/-- Evaluating the block-merged TT `mergedTT hn_eq G` at `iBlock` equals `G.eval` at the unpacked
multi-index `mergedSiteEquiv hL hn_eq iBlock`. -/
theorem mergedTT_eval {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    (iBlock : (j : Fin (a + b)) → Fin (4 ^ mergedLen a b L j)) :
    (mergedTT hn_eq G).eval iBlock = G.eval (mergedSiteEquiv hL hn_eq iBlock) := by
  rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.eval_def]
  let α₀ : Fin (mergedRank r hn_eq ⟨0, Nat.zero_lt_succ (a + b)⟩) :=
    ⟨0, NeZero.pos (mergedRank r hn_eq 0)⟩
  let β₀ : Fin (mergedRank r hn_eq ⟨a + b, Nat.lt_succ_self (a + b)⟩) :=
    ⟨0, NeZero.pos (mergedRank r hn_eq (Fin.last (a + b)))⟩
  have hpm := mergedTT_prefixMat hL hn_eq G (a + b) le_rfl iBlock α₀ β₀
  have hlast : mergedOffset a b L ⟨a + b, Nat.lt_succ_self (a + b)⟩ = n :=
    (mergedOffset_last a b L).trans hn_eq
  rw [hpm, prefixMat_cast_nat G (mergedSiteEquiv hL hn_eq iBlock) hlast
    (mergedOffset_le hn_eq _) le_rfl _ β₀]
  congr 1

/-- Block merging preserves the TT Frobenius norm:
`ttFrobNorm (mergedTT hn_eq G).eval = ttFrobNorm G.eval`. -/
theorem ttFrobNorm_mergedTT_eval {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (G : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) :
    ttFrobNorm (mergedTT hn_eq G).eval = ttFrobNorm G.eval := by
  refine (sq_eq_sq₀ (ttFrobNorm_nonneg _) (ttFrobNorm_nonneg _)).mp ?_
  rw [ttFrobNorm_sq_eq_sum_sq, ttFrobNorm_sq_eq_sum_sq]
  simp_rw [mergedTT_eval hL hn_eq G]
  exact (mergedSiteEquiv hL hn_eq).sum_comp fun i ↦ (G.eval i) ^ 2

/-- Block merging preserves the TT Frobenius norm of differences. -/
theorem ttFrobNorm_mergedTT_sub_eval {a b L n : ℕ} (hL : 1 ≤ L) (hn_eq : a * L + b * (L + 1) = n)
    {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (G Ghat : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ) :
    ttFrobNorm ((mergedTT hn_eq G).eval - (mergedTT hn_eq Ghat).eval) =
      ttFrobNorm (G.eval - Ghat.eval) := by
  refine (sq_eq_sq₀ (ttFrobNorm_nonneg _) (ttFrobNorm_nonneg _)).mp ?_
  rw [ttFrobNorm_sq_eq_sum_sq, ttFrobNorm_sq_eq_sum_sq]
  simp_rw [Pi.sub_apply, mergedTT_eval hL hn_eq G, mergedTT_eval hL hn_eq Ghat]
  exact (mergedSiteEquiv hL hn_eq).sum_comp fun i ↦ (G.eval i - Ghat.eval i) ^ 2

/-- The TT Frobenius norm of `coeffTensor ρ` for any Hermitian `ρ` equals `‖ρ‖`. -/
theorem ttFrobNorm_coeffTensor {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    ttFrobNorm (coeffTensor ρ) = ‖ρ‖ := by
  refine (sq_eq_sq₀ (ttFrobNorm_nonneg _) (norm_nonneg _)).mp ?_
  rw [ttFrobNorm_sq_eq_sum_sq, frobeniusNorm_sq_eq_sum_sq_coeffTensor hρ]

end MergedTT

/-! ### 4. Sub-chain Frobenius bound and `\label{eqn: component bound 3}` -/

section ComponentMergingBound

private noncomputable def segPrefixNormSq {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ) (k : ℕ) (hk : k ≤ t) : ℝ :=
  ∑ u : (q : {q : Fin t // q.1 < k}) → Fin 4, ‖T.prefixSubMat k hk u‖ ^ 2

private lemma prefixSubMat_eq_prefixMat_of_le {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    (k : ℕ) (hk : k ≤ t) (u : Fin t → Fin 4) :
    T.prefixSubMat k hk (fun q ↦ u q.1) = T.prefixMat k hk u := by
  induction k with
  | zero => rw [prefixSubMat_zero_eq, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [prefixSubMat_succ_eq, TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk)]

private lemma segPrefixNormSq_one {t : ℕ} (ht : 1 ≤ t) {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ) :
    segPrefixNormSq T 1 ht = ‖corePhysMat (T.cores ⟨0, ht⟩)‖ ^ 2 := by
  let e1 : Fin 4 ≃ ((q : {q : Fin t // q.1 < 1}) → Fin 4) :=
    { toFun := fun s _ ↦ s
      invFun := fun u ↦ u ⟨⟨0, ht⟩, Nat.zero_lt_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ funext fun ⟨⟨q, hqt⟩, hq1⟩ ↦ by
        have hq0 : q = 0 := Nat.lt_one_iff.mp hq1
        subst hq0
        rfl }
  rw [segPrefixNormSq, ← e1.sum_comp, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmat : T.prefixSubMat 1 ht (e1 s) = T.slice ⟨0, ht⟩ s := by
    rw [prefixSubMat_succ_eq, prefixSubMat_zero_eq, Matrix.one_mul]
    rfl
  rw [hmat, frobenius_norm_sq_eq_sum_sq]
  simp only [Fintype.sum_prod_type, corePhysMat_apply, TensorTrain.TTDecomposition.slice_apply]
  rfl

private lemma segPrefixNormSq_succ_le {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ) (k : ℕ) (hk : k + 1 ≤ t) :
    segPrefixNormSq T (k + 1) hk ≤
      segPrefixNormSq T k (Nat.le_of_succ_le hk) * ‖corePhysMat (T.cores ⟨k, hk⟩)‖ ^ 2 := by
  let eSucc : (((q : {q : Fin t // q.1 < k}) → Fin 4) × Fin 4) ≃
      ((q : {q : Fin t // q.1 < k + 1}) → Fin 4) :=
    { toFun := fun p q ↦ if h : q.1.1 < k then p.1 ⟨q.1, h⟩ else p.2
      invFun := fun u ↦ (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩,
        u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
      left_inv := fun ⟨u, s⟩ ↦ Prod.ext
        (funext fun ⟨q, hq⟩ ↦ dite_eq_left hq)
        (dite_eq_right (Nat.lt_irrefl k))
      right_inv := fun u ↦ funext fun ⟨⟨q, hqt⟩, hq1⟩ ↦ by
        dsimp only
        by_cases hqk : q < k
        · rw [dite_eq_left hqk]
        · have h1 : q < k + 1 := hq1
          have heq : q = k := by omega
          subst heq
          rw [dite_eq_right (Nat.lt_irrefl q)] }
  rw [segPrefixNormSq, ← eSucc.sum_comp, Fintype.sum_prod_type]
  have hstep : ∀ (u : (q : {q : Fin t // q.1 < k}) → Fin 4) (s : Fin 4),
      ‖T.prefixSubMat (k + 1) hk (eSucc (u, s))‖ ^ 2 ≤
        ‖T.prefixSubMat k (Nat.le_of_succ_le hk) u‖ ^ 2 * ‖T.slice ⟨k, hk⟩ s‖ ^ 2 := by
    intro u s
    have hmul : T.prefixSubMat (k + 1) hk (eSucc (u, s)) =
        T.prefixSubMat k (Nat.le_of_succ_le hk) u * T.slice ⟨k, hk⟩ s := by
      rw [prefixSubMat_succ_eq]
      congr 1
      · congr 1; funext ⟨q, hq⟩; exact dite_eq_left hq
      · congr 1; exact dite_eq_right (Nat.lt_irrefl k)
    rw [hmul]
    calc ‖T.prefixSubMat k (Nat.le_of_succ_le hk) u * T.slice ⟨k, hk⟩ s‖ ^ 2
        ≤ (‖T.prefixSubMat k (Nat.le_of_succ_le hk) u‖ * ‖T.slice ⟨k, hk⟩ s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le _ _) 2
      _ = ‖T.prefixSubMat k (Nat.le_of_succ_le hk) u‖ ^ 2 * ‖T.slice ⟨k, hk⟩ s‖ ^ 2 := by ring
  calc ∑ u, ∑ s, ‖T.prefixSubMat (k + 1) hk (eSucc (u, s))‖ ^ 2
      ≤ ∑ u, ∑ s, ‖T.prefixSubMat k (Nat.le_of_succ_le hk) u‖ ^ 2 * ‖T.slice ⟨k, hk⟩ s‖ ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun s _ ↦ hstep u s
    _ = segPrefixNormSq T k (Nat.le_of_succ_le hk) * ∑ s : Fin 4, ‖T.slice ⟨k, hk⟩ s‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; rfl
    _ = segPrefixNormSq T k (Nat.le_of_succ_le hk) * ‖corePhysMat (T.cores ⟨k, hk⟩)‖ ^ 2 := by
        congr 1
        rw [frobenius_norm_sq_eq_sum_sq]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
        simp [corePhysMat_apply, TensorTrain.TTDecomposition.slice_apply]

/-- Submultiplicative Frobenius norm bound for a merged sub-chain core
(`\label{eqn: global bound step 1}`, `sn-article.tex:979`). -/
theorem frobenius_norm_corePhysMat_mergeCore_le {t : ℕ} (ht : 1 ≤ t)
    {rSeg : Fin (t + 1) → ℕ} (T : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ) :
    ‖corePhysMat (mergeCore T)‖ ≤ ∏ q : Fin t, ‖corePhysMat (T.cores q)‖ := by
  have hseg : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ t),
      segPrefixNormSq T k hk ≤
        ∏ q : Fin k, ‖corePhysMat (T.cores ⟨q.1, lt_of_lt_of_le q.2 hk⟩)‖ ^ 2 := by
    intro k hk1 hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [segPrefixNormSq_one ht T, Fin.prod_univ_one]
        rfl
      · have hk_ge : 1 ≤ k := by omega
        have hstep := segPrefixNormSq_succ_le T k hk
        have ih' := ih hk_ge (Nat.le_of_succ_le hk)
        have hmul := mul_le_mul_of_nonneg_right ih' (sq_nonneg ‖corePhysMat (T.cores ⟨k, hk⟩)‖)
        refine hstep.trans (hmul.trans_eq ?_)
        rw [Fin.prod_univ_castSucc]
        rfl
  have hfull := hseg t ht le_rfl
  have hnorm_sq : ‖corePhysMat (mergeCore T)‖ ^ 2 = segPrefixNormSq T t le_rfl := by
    let eAll : (Fin t → Fin 4) ≃ ((q : {q : Fin t // q.1 < t}) → Fin 4) :=
      { toFun := fun u q ↦ u q.1
        invFun := fun u q ↦ u ⟨q, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [frobenius_norm_sq_eq_sum_sq, ← (tuplePhysEquiv t).sum_comp fun s ↦
      ∑ p : Fin (rSeg 0) × Fin (rSeg (Fin.last t)), (corePhysMat (mergeCore T) s p) ^ 2,
      segPrefixNormSq, ← eAll.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp [corePhysMat_apply, mergeCore_apply, eAll, prefixSubMat_eq_prefixMat_of_le]
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [hnorm_sq, ← Finset.prod_pow]
  exact hfull

private def hybridMaskTT {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T That : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    (S : Finset (Fin t)) : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ where
  cores q := if q ∈ S then That.cores q - T.cores q else T.cores q

private lemma prefixMat_hybridMaskTT_congr {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T That : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    (S₁ S₂ : Finset (Fin t)) (k : ℕ) (hk : k ≤ t) (u : Fin t → Fin 4)
    (hS : ∀ q : Fin t, q.1 < k → (q ∈ S₁ ↔ q ∈ S₂)) :
    (hybridMaskTT T That S₁).prefixMat k hk u = (hybridMaskTT T That S₂).prefixMat k hk u := by
  induction k with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) fun q hq ↦ hS q (Nat.lt_succ_of_lt hq)]
    congr 1
    ext α β
    simp only [TensorTrain.TTDecomposition.slice_apply, hybridMaskTT,
      hS ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma prefixMat_eq_sum_hybridMaskTT {t : ℕ} {rSeg : Fin (t + 1) → ℕ}
    (T That : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    (k : ℕ) (hk : k ≤ t) (u : Fin t → Fin 4) :
    That.prefixMat k hk u =
      ∑ S ∈ (Finset.univ.filter fun q : Fin t ↦ q.1 < k).powerset,
        (hybridMaskTT T That S).prefixMat k hk u := by
  induction k with
  | zero =>
    have hfilt : (Finset.univ.filter fun q : Fin t ↦ q.1 < 0) = ∅ := by
      ext q; simp
    rw [hfilt, Finset.powerset_empty, Finset.sum_singleton,
      TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    let pk : Fin t := ⟨k, hk⟩
    have hnot : pk ∉ Finset.univ.filter fun q : Fin t ↦ q.1 < k := by simp [pk]
    have hfilt : (Finset.univ.filter fun q : Fin t ↦ q.1 < k + 1) =
        insert pk (Finset.univ.filter fun q : Fin t ↦ q.1 < k) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, pk]
      omega
    let P := (Finset.univ.filter fun q : Fin t ↦ q.1 < k).powerset
    have hdisj : Disjoint P (P.image (insert pk)) := by
      rw [Finset.disjoint_left]
      intro S hS hSim
      rw [Finset.mem_image] at hSim
      rcases hSim with ⟨S', _, rfl⟩
      have hsub := Finset.mem_powerset.mp hS
      exact hnot (hsub (Finset.mem_insert_self pk S'))
    have him_eq :
        ∑ S ∈ P.image (insert pk), (hybridMaskTT T That S).prefixMat (k + 1) hk u =
          ∑ S ∈ P, (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
            (That.slice pk (u pk) - T.slice pk (u pk)) := by
      rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have hn1 : pk ∉ S₁ := fun h ↦ hnot (Finset.mem_powerset.mp hS₁ h)
        have hn2 : pk ∉ S₂ := fun h ↦ hnot (Finset.mem_powerset.mp hS₂ h)
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hx
        constructor <;> intro h
        · rcases hx.mp (Or.inr h) with rfl | h2
          · exact absurd h hn1
          · exact h2
        · rcases hx.mpr (Or.inr h) with rfl | h1
          · exact absurd h hn2
          · exact h1)]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [TensorTrain.TTDecomposition.prefixMat_succ]
      congr 1
      · refine prefixMat_hybridMaskTT_congr T That (insert pk S) S k (Nat.le_of_succ_le hk) u
          fun q hq ↦ ?_
        have hne : q ≠ pk := fun h ↦ by subst h; simp [pk] at hq
        simp [hne]
      · ext α β
        simp [TensorTrain.TTDecomposition.slice_apply, hybridMaskTT, pk]
    have hno_eq :
        ∑ S ∈ P, (hybridMaskTT T That S).prefixMat (k + 1) hk u =
          ∑ S ∈ P, (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
            T.slice pk (u pk) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hn : pk ∉ S := fun h ↦ hnot (Finset.mem_powerset.mp hS h)
      rw [TensorTrain.TTDecomposition.prefixMat_succ]
      congr 1
      ext α β
      simp [TensorTrain.TTDecomposition.slice_apply, hybridMaskTT, hn, pk]
    rw [hfilt, Finset.powerset_insert, Finset.sum_union hdisj, hno_eq, him_eq,
      ← Finset.sum_add_distrib]
    have hcomb :
        ∑ S ∈ P, ((hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
            T.slice pk (u pk) +
          (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
            (That.slice pk (u pk) - T.slice pk (u pk))) =
          (∑ S ∈ P, (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u) *
            That.slice pk (u pk) := by
      have hterm :
          ∑ S ∈ P, ((hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
              T.slice pk (u pk) +
            (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
              (That.slice pk (u pk) - T.slice pk (u pk))) =
          ∑ S ∈ P, (hybridMaskTT T That S).prefixMat k (Nat.le_of_succ_le hk) u *
            That.slice pk (u pk) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [← Matrix.mul_add, add_sub_cancel]
      rw [hterm]
      ext α β
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hcomb, ← ih (Nat.le_of_succ_le hk), TensorTrain.TTDecomposition.prefixMat_succ]

private lemma sum_finset_prod_ite_eq_add_pow {t : ℕ} (γ ζ : ℝ) :
    ∑ S : Finset (Fin t), (∏ q : Fin t, if q ∈ S then γ else ζ) = (γ + ζ) ^ t := by
  have h1 : ∀ S : Finset (Fin t),
      (∏ q : Fin t, if q ∈ S then γ else ζ) =
        (∏ _q ∈ S, γ) * (∏ _q ∈ Finset.univ \ S, ζ) := fun S ↦ by
    rw [Finset.prod_ite]
    congr 1 <;> congr 1 <;> ext q <;> simp
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  simp

/-- Multi-linear sub-chain Frobenius perturbation bound
(`\label{eqn: global bound step 2}`, `sn-article.tex:984–998`): for any `1 ≤ t`, `0 ≤ γ`,
`0 < ζ`, `(t : ℝ) * γ ≤ ζ`, `∀ q, ‖corePhysMat (T.cores q)‖ ≤ ζ`, and
`∀ q, ‖corePhysMat (That.cores q - T.cores q)‖ ≤ γ`,
`‖corePhysMat (mergeCore That - mergeCore T)‖ ≤ 2 * (t : ℝ) * ζ ^ (t - 1) * γ`. -/
theorem frobenius_norm_corePhysMat_sub_mergeCore_le {t : ℕ} (ht : 1 ≤ t)
    {rSeg : Fin (t + 1) → ℕ} (T That : TensorTrain.TTDecomposition t (fun _ ↦ 4) rSeg ℝ)
    {γ ζ : ℝ} (hγ : 0 ≤ γ) (hζ : 0 < ζ) (htγ : (t : ℝ) * γ ≤ ζ)
    (hT_bd : ∀ q : Fin t, ‖corePhysMat (T.cores q)‖ ≤ ζ)
    (hdiff_bd : ∀ q : Fin t, ‖corePhysMat (That.cores q - T.cores q)‖ ≤ γ) :
    ‖corePhysMat (mergeCore That - mergeCore T)‖ ≤ 2 * (t : ℝ) * ζ ^ (t - 1) * γ := by
  have hdiff_eq :
      mergeCore That - mergeCore T =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
          mergeCore (hybridMaskTT T That S) := by
    ext α s β
    simp only [Pi.sub_apply, mergeCore_apply, Finset.sum_apply]
    have hsum := prefixMat_eq_sum_hybridMaskTT T That t le_rfl ((tuplePhysEquiv t).symm s)
    have hfilt : (Finset.univ.filter fun q : Fin t ↦ q.1 < t) = Finset.univ := by
      ext q; simp
    rw [hfilt, Finset.powerset_univ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
      at hsum
    have h0 : (hybridMaskTT T That ∅).prefixMat t le_rfl ((tuplePhysEquiv t).symm s) =
        T.prefixMat t le_rfl ((tuplePhysEquiv t).symm s) :=
      prefixMat_hybridMaskTT_congr T That ∅ ∅ t le_rfl _ fun _ _ ↦ Iff.rfl
    have hmat_diff : That.prefixMat t le_rfl ((tuplePhysEquiv t).symm s) -
        T.prefixMat t le_rfl ((tuplePhysEquiv t).symm s) =
        ∑ x ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
          (hybridMaskTT T That x).prefixMat t le_rfl ((tuplePhysEquiv t).symm s) := by
      rw [h0] at hsum
      exact sub_eq_of_eq_add' hsum
    let α' : Fin (rSeg ⟨0, Nat.zero_lt_succ t⟩) := α
    let β' : Fin (rSeg ⟨t, Nat.lt_succ_of_le le_rfl⟩) := β
    have hval := congrFun₂ hmat_diff α' β'
    rw [Matrix.sub_apply, Matrix.sum_apply] at hval
    exact hval
  have hnorm_sum :
      ‖corePhysMat (mergeCore That - mergeCore T)‖ ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
          ‖corePhysMat (mergeCore (hybridMaskTT T That S))‖ := by
    rw [hdiff_eq, corePhysMat_sum]
    exact frobenius_norm_sum_le _ _
  have hterm_le : ∀ S : Finset (Fin t),
      ‖corePhysMat (mergeCore (hybridMaskTT T That S))‖ ≤
        ∏ q : Fin t, (if q ∈ S then γ else ζ) := by
    intro S
    refine (frobenius_norm_corePhysMat_mergeCore_le ht _).trans ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ ?_
    dsimp only [hybridMaskTT]
    split_ifs with hq
    · exact hdiff_bd q
    · exact hT_bd q
  have hsum_le :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
        ‖corePhysMat (mergeCore (hybridMaskTT T That S))‖) ≤ (γ + ζ) ^ t - ζ ^ t := by
    have hpow := sum_finset_prod_ite_eq_add_pow (t := t) γ ζ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)] at hpow
    have h0 : (∏ q : Fin t, if q ∈ (∅ : Finset (Fin t)) then γ else ζ) = ζ ^ t := by simp
    rw [h0] at hpow
    calc (∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
            ‖corePhysMat (mergeCore (hybridMaskTT T That S))‖)
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
            ∏ q : Fin t, (if q ∈ S then γ else ζ) :=
          Finset.sum_le_sum fun S _ ↦ hterm_le S
      _ = (γ + ζ) ^ t - ζ ^ t := by linarith
  have hexp_le : (γ + ζ) ^ t - ζ ^ t ≤ 2 * (t : ℝ) * ζ ^ (t - 1) * γ := by
    have hx0 : 0 ≤ (t : ℝ) * γ / ζ := div_nonneg (mul_nonneg (Nat.cast_nonneg t) hγ) hζ.le
    have hx1 : (t : ℝ) * γ / ζ ≤ 1 := (div_le_one hζ).mpr htγ
    have h1 : (1 + γ / ζ) ^ t ≤ Real.exp ((t : ℝ) * γ / ζ) := by
      calc (1 + γ / ζ) ^ t ≤ (Real.exp (γ / ζ)) ^ t :=
            pow_le_pow_left₀ (by positivity) (add_comm (γ / ζ) 1 ▸ Real.add_one_le_exp _) t
        _ = Real.exp ((t : ℝ) * γ / ζ) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp ((t : ℝ) * γ / ζ) ≤ 1 + 2 * ((t : ℝ) * γ / ζ) :=
      exp_le_one_add_two_mul hx0 hx1
    have hpow_eq : (γ + ζ) ^ t - ζ ^ t = ζ ^ t * ((1 + γ / ζ) ^ t - 1) := by
      rw [mul_sub, mul_one, ← mul_pow]
      congr 1
      field_simp [hζ.ne']
      ring
    have hζ_split : ζ ^ t * (2 * ((t : ℝ) * γ / ζ)) = 2 * (t : ℝ) * ζ ^ (t - 1) * γ := by
      have hζt : ζ ^ t = ζ ^ (t - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel ht]
      rw [hζt]
      field_simp [hζ.ne']
    calc (γ + ζ) ^ t - ζ ^ t = ζ ^ t * ((1 + γ / ζ) ^ t - 1) := hpow_eq
      _ ≤ ζ ^ t * (2 * ((t : ℝ) * γ / ζ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hζ.le t)
      _ = 2 * (t : ℝ) * ζ ^ (t - 1) * γ := hζ_split
  exact hnorm_sum.trans (hsum_le.trans hexp_le)

private lemma norm_corePhysMat_restrictTT_core {n : ℕ} {r : Fin (n + 1) → ℕ}
    (H : (k : Fin n) → Fin (r k.castSucc) → Fin 4 → Fin (r k.succ) → ℝ)
    (s0 t : ℕ) (hst : s0 + t ≤ n) (q : Fin t) :
    ‖corePhysMat (fun (α : Fin (restrictRank r s0 t hst q.castSucc)) i
        (β : Fin (restrictRank r s0 t hst q.succ)) ↦
      H ⟨s0 + q.1, by have := q.2; omega⟩ α i
        (Fin.cast (congrArg r (Fin.ext (by dsimp [restrictRank]; have := q.2; omega))) β))‖ =
      ‖corePhysMat (H ⟨s0 + q.1, by have := q.2; omega⟩)‖ := by
  have hq := q.2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_prod_type, corePhysMat_apply]
  let k0 : Fin n := ⟨s0 + q.1, by omega⟩
  let hq0 : restrictRank r s0 t hst q.castSucc = r k0.castSucc :=
    congrArg r (Fin.ext rfl)
  let hq1 : restrictRank r s0 t hst q.succ = r k0.succ :=
    congrArg r (Fin.ext (by dsimp [restrictRank, k0]; omega))
  have hsum1 :
      (∑ α : Fin (restrictRank r s0 t hst q.castSucc),
        ∑ β : Fin (restrictRank r s0 t hst q.succ),
          (H ⟨s0 + q.1, by omega⟩ α i
            (Fin.cast (congrArg r (Fin.ext (by dsimp [restrictRank]; omega))) β)) ^ 2) =
      ∑ α : Fin (restrictRank r s0 t hst q.castSucc),
        ∑ β : Fin (r k0.succ), (H k0 (finCongr hq0 α) i β) ^ 2 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα : finCongr hq0 α = α := Fin.ext rfl
    simp_rw [hα]
    exact (finCongr hq1).sum_comp fun β ↦ (H k0 α i β) ^ 2
  exact hsum1.trans ((finCongr hq0).sum_comp fun α ↦ ∑ β : Fin (r k0.succ), (H k0 α i β) ^ 2)

/-- **Merged-component perturbation bound
(`\label{eqn: component bound 3}`, `sn-article.tex:956–1004`)**:
if `1 ≤ L`, `a * L + b * (L + 1) = n`, `0 ≤ ε₃ ≤ c_G / (L + 1)`, and every original core satisfies
`‖TensorTrain.coreLeftMat (Ghat.cores k - G.cores k)‖ ≤ ε₃`, then each merged block core satisfies
`‖corePhysMat ((mergedTT hn_eq Ghat).cores j - (mergedTT hn_eq G).cores j)‖ ≤
2 * (L + 1) * c_G ^ L * ε₃`. -/
theorem global_component_perturbation_bound {a b L n : ℕ} (hL : 1 ≤ L)
    (hn_eq : a * L + b * (L + 1) = n) {r : Fin (n + 1) → ℕ}
    (G Ghat : TensorTrain.TTDecomposition n (fun _ ↦ 4) r ℝ)
    {ε₃ : ℝ} (hε₃0 : 0 ≤ ε₃) (hε₃_le : ε₃ ≤ localConstG G / ((L : ℝ) + 1))
    (hG_err : ∀ k : Fin n, ‖TensorTrain.coreLeftMat (Ghat.cores k - G.cores k)‖ ≤ ε₃) :
    ∀ j : Fin (a + b),
      ‖corePhysMat ((mergedTT hn_eq Ghat).cores j - (mergedTT hn_eq G).cores j)‖ ≤
        2 * ((L : ℝ) + 1) * (localConstG G) ^ L * ε₃ := by
  intro j
  let s0 := mergedOffset a b L j.castSucc
  let lenJ := mergedLen a b L j
  let hle := mergedOffset_add_len_le hn_eq j
  let T := restrictTT G s0 lenJ hle
  let That := restrictTT Ghat s0 lenJ hle
  let h0 : mergedRank r hn_eq j.castSucc = restrictRank r s0 lenJ hle 0 :=
    congrArg r (Fin.ext (by simp [s0]))
  let h1 : mergedRank r hn_eq j.succ = restrictRank r s0 lenJ hle (Fin.last lenJ) :=
    congrArg r (Fin.ext (by
      simp only [Fin.val_last, s0, lenJ]
      exact mergedOffset_succ a b L j))
  have hnorm_eq :
      ‖corePhysMat ((mergedTT hn_eq Ghat).cores j - (mergedTT hn_eq G).cores j)‖ =
        ‖corePhysMat (mergeCore That - mergeCore T)‖ := by
    have hsub :
        corePhysMat ((mergedTT hn_eq Ghat).cores j - (mergedTT hn_eq G).cores j) =
          (corePhysMat (mergeCore That - mergeCore T)).submatrix
            (Equiv.refl (Fin (4 ^ lenJ)))
            (Equiv.prodCongr (finCongr h0) (finCongr h1)) := by
      ext s ⟨α, β⟩
      simp only [corePhysMat_apply, Pi.sub_apply, Matrix.submatrix_apply, Equiv.refl_apply,
        Equiv.prodCongr_apply, mergedTT, mergeCore_apply]
      rfl
    rw [hsub]
    exact frobenius_norm_submatrix_equiv _ _ _
  have hcG1 : 1 ≤ localConstG G := one_le_localConstG G
  have hcG_pos : 0 < localConstG G := zero_lt_one.trans_le hcG1
  have hlen1 : 1 ≤ lenJ := one_le_mergedLen hL j
  have hlen_le : lenJ ≤ L + 1 := mergedLen_le_succ a b L j
  have hlen_ε : (lenJ : ℝ) * ε₃ ≤ localConstG G := by
    have h1' : (lenJ : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hlen_le
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h2' : ((L : ℝ) + 1) * ε₃ ≤ localConstG G := by
      have hmul := (le_div_iff₀ hL1_pos).mp hε₃_le
      linarith
    exact (mul_le_mul_of_nonneg_right h1' hε₃0).trans h2'
  have hT_bd : ∀ q : Fin lenJ, ‖corePhysMat (T.cores q)‖ ≤ localConstG G := fun q ↦ by
    have hq := q.2
    let k0 : Fin n := ⟨s0 + q.1, by omega⟩
    have hnorm : ‖corePhysMat (T.cores q)‖ = ‖corePhysMat (G.cores k0)‖ :=
      norm_corePhysMat_restrictTT_core G.cores s0 lenJ hle q
    rw [hnorm, frobenius_norm_corePhysMat_eq_coreLeftMat]
    exact coreNorm_le_localConstG G k0
  have hdiff_bd : ∀ q : Fin lenJ, ‖corePhysMat (That.cores q - T.cores q)‖ ≤ ε₃ := fun q ↦ by
    have hq := q.2
    let k0 : Fin n := ⟨s0 + q.1, by omega⟩
    have hnorm : ‖corePhysMat (That.cores q - T.cores q)‖ =
        ‖corePhysMat (Ghat.cores k0 - G.cores k0)‖ :=
      norm_corePhysMat_restrictTT_core (fun k ↦ Ghat.cores k - G.cores k) s0 lenJ hle q
    rw [hnorm, frobenius_norm_corePhysMat_eq_coreLeftMat]
    exact hG_err k0
  have hbound := frobenius_norm_corePhysMat_sub_mergeCore_le hlen1 T That hε₃0 hcG_pos hlen_ε
    hT_bd hdiff_bd
  have hlenR : (lenJ : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hlen_le
  have hpow_le : (localConstG G) ^ (lenJ - 1) ≤ (localConstG G) ^ L :=
    pow_le_pow_right₀ hcG1 (by omega)
  rw [hnorm_eq]
  refine hbound.trans ?_
  gcongr

end ComponentMergingBound

end Papers.arxiv_2512_03333

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Data.EReal.Lattice

/-!
# Dynamic Programming and Optimal Changepoint Partitions for Separable Fused Zero-Norms

This module formalizes prefix/concatenation Euclidean operators, forward-difference jump count,
and Subsection A.2 (`Assumption 5`, `Eq. (38)`) of Yuqia Wu, Pengcheng Wu, Yaohua
Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular
Optimization Problems* (`arXiv:2509.05765v1`).

## Main declarations

- `prefixVec`, `onesVec`, `concatPrefix`, `fusedJumpCount`, `zeroNormCount`, `boxSet`,
  `coordZeroBox`, `fusedZeroBoxReg`: Euclidean prefix/concatenation operators, forward-difference
  jump count `‖B_{[s-1][s]} y‖₀`, coordinate box zero-norm regularizer `ω_i`, and full fused
  zero-norm box regularizer `g(x) = λ₀ ‖B x‖₀ + λ ‖x‖₀ + δ_{[l, u]}(x)`.
- `separableReg`, `fusedSeparableReg`, `IsSeparableBlockProxAccessible`, `sepPrefixObj`,
  `sepOptVal`, `sepBlockObj`, `sepBlockMinVal`, `sepChangepointObj`: separable regularizer
  `ϑ(x) = ∑ᵢ ϑᵢ(xᵢ)`, block scalar proximal accessibility, prefix
  objective `h_s`, optimal value `H_ϑ(s)`, block objective, block minimum `Q(i, s)`, and
  changepoint objective `P_{ϑ,s}(i, α)`.
- `sepOptVal_eq_iInf_sepChangepointObj`, `exists_isMin_sepPrefixObj_and_sepChangepointObj`,
  `sepChangepointObj_isMin_iff_concat_isMin`: dynamic-programming recurrence and minimizer
  correspondence for general separable fused zero-norm problems.
- `IsChangepointPartition`, `exists_changepointPartition`, `sepOptVal_eq_sum_sepBlockMinVal`,
  `mem_highOrderProxOp_of_changepointPartition`,
  `subsingleton_highOrderProxOp_of_unique_partition`,
  `highOrderProxOp_eq_singleton_of_unique_partition`: optimal changepoint partitions
  (`Eq. (38)`), telescoped optimal-value decomposition, global proximal-point assembly,
  and single-valuedness under partition and block uniqueness.

## Source correspondence

- Coordinatewise box zero-norm decomposition `Eq. (34)`
  (`Final_version.tex:1146-1158`).
- Assumption 5 and dynamic programming (`Final_version.tex:1291-1317`).
- Optimal changepoint partitioning `Eq. (38)` (`Final_version.tex:1318-1333`).

## Source clarifications

None (note minor notational shifts in `Final_version.tex:1322-1332`: `\lambda` for `\lambda_0`,
`Q(k_t) = P(1, k_t)` for `H(k_t) = Q(0, k_t)`, and all `m` blocks in the uniqueness remark).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Prefix Vectors, Concatenation, and Forward-Difference Jump Counts -/

section PrefixAndJumps

/-- Prefix vector `z_{1:s} ∈ ℝˢ` extracted from `z ∈ ℝⁿ` for `s ≤ n`. -/
def prefixVec {n : ℕ} (s : ℕ) (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun j : Fin s ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩

theorem prefixVec_def {n : ℕ} (s : ℕ) (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    prefixVec s hs z = WithLp.toLp 2 fun j : Fin s ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ := by
  rfl

@[simp, grind =]
theorem prefixVec_apply {n : ℕ} (s : ℕ) (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n)) (j : Fin s) :
    prefixVec s hs z j = z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ := by rfl

@[simp]
theorem prefixVec_self {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : prefixVec n le_rfl z = z := by
  ext j; rfl

/-- All-ones Euclidean vector `1 ∈ ℝᵐ`. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ)

theorem onesVec_def (m : ℕ) : onesVec m = WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem onesVec_apply (m : ℕ) (j : Fin m) : onesVec m j = 1 := by rfl

/-- Concatenation `(v; w) ∈ ℝˢ` of a prefix `v ∈ ℝⁱ` and suffix `w ∈ ℝˢ⁻ⁱ` (`i ≤ s`). -/
def concatPrefix {i s : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (w : EuclideanSpace ℝ (Fin (s - i))) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun j : Fin s ↦ if hj : j.1 < i then v ⟨j.1, hj⟩ else w ⟨j.1 - i, by omega⟩

theorem concatPrefix_def {i s : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (w : EuclideanSpace ℝ (Fin (s - i))) :
    concatPrefix hi v w = WithLp.toLp 2 fun j : Fin s ↦
      if hj : j.1 < i then v ⟨j.1, hj⟩ else w ⟨j.1 - i, by omega⟩ := by rfl

@[simp, grind =]
theorem concatPrefix_apply_lt {i s : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (w : EuclideanSpace ℝ (Fin (s - i))) {j : Fin s} (hj : j.1 < i) :
    concatPrefix hi v w j = v ⟨j.1, hj⟩ := by simp [concatPrefix, hj]

@[simp, grind =]
theorem concatPrefix_apply_ge {i s : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (w : EuclideanSpace ℝ (Fin (s - i))) {j : Fin s} (hj : i ≤ j.1) :
    concatPrefix hi v w j = w ⟨j.1 - i, by omega⟩ := by
  have hnot : ¬ j.1 < i := by omega
  simp [concatPrefix, hnot]

/-- Forward-difference jump count `‖B_{[s-1][s]} y‖₀`, counting indices `j < s - 1` where
`y_j ≠ y_{j+1}` (taking value `0` when `s ≤ 1`, matching `B_{[0][1]} = 0`). -/
noncomputable def fusedJumpCount {s : ℕ} (y : EuclideanSpace ℝ (Fin s)) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (s - 1) ↦
    y ⟨j.1, by omega⟩ ≠ y ⟨j.1 + 1, by omega⟩).card

theorem fusedJumpCount_def {s : ℕ} (y : EuclideanSpace ℝ (Fin s)) :
    fusedJumpCount y = (by
      classical
      exact (Finset.univ.filter fun j : Fin (s - 1) ↦
        y ⟨j.1, by omega⟩ ≠ y ⟨j.1 + 1, by omega⟩).card) := by rfl

@[simp]
theorem fusedJumpCount_of_le_one {s : ℕ} (hs : s ≤ 1) (y : EuclideanSpace ℝ (Fin s)) :
    fusedJumpCount y = 0 := by
  classical
  rw [fusedJumpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _; have := j.isLt; omega

/-- Coordinate zero-norm `‖x‖₀ = |{i : x_i ≠ 0}|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def zeroNormCount {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card

theorem zeroNormCount_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    zeroNormCount x =
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card) := by rfl

/-- Coordinatewise box `[l, u] = {x ∈ ℝⁿ | ∀ i, x_i ∈ [l_i, u_i]}`. -/
def boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (l i) (u i)}

theorem boxSet_def {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) :
    boxSet l u = {x | ∀ i : Fin n, x i ∈ Set.Icc (l i) (u i)} := by rfl

@[grind =]
theorem mem_boxSet_iff {n : ℕ} {l u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet l u ↔ ∀ i : Fin n, x i ∈ Set.Icc (l i) (u i) := by rfl

/-- Scalar box zero-norm regularizer `ω_i(α) = λ |α|₀ + δ_{[l_i, u_i]}(α)`. -/
noncomputable def coordZeroBox (lam l_i u_i α : ℝ) : EReal :=
  (if α = 0 then (0 : EReal) else (lam : EReal)) + charIndicator (Set.Icc l_i u_i) α

theorem coordZeroBox_def (lam l_i u_i : ℝ) :
    coordZeroBox lam l_i u_i = fun α ↦
      (if α = 0 then (0 : EReal) else (lam : EReal)) + charIndicator (Set.Icc l_i u_i) α := by rfl

@[simp, grind =]
theorem coordZeroBox_apply (lam l_i u_i α : ℝ) :
    coordZeroBox lam l_i u_i α =
      (if α = 0 then (0 : EReal) else (lam : EReal)) + charIndicator (Set.Icc l_i u_i) α := by rfl

/-- Fused zero-norm plus box regularizer `g(x) = λ₀ ‖B x‖₀ + λ ‖x‖₀ + δ_{[l, u]}(x)`. -/
noncomputable def fusedZeroBoxReg {n : ℕ} (lam₀ lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam₀ * (fusedJumpCount x : ℝ) + lam * (zeroNormCount x : ℝ) : ℝ) : EReal) +
    charIndicator (boxSet l u) x

theorem fusedZeroBoxReg_def {n : ℕ} (lam₀ lam : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    fusedZeroBoxReg lam₀ lam l u = fun x ↦
      ((lam₀ * (fusedJumpCount x : ℝ) + lam * (zeroNormCount x : ℝ) : ℝ) : EReal) +
        charIndicator (boxSet l u) x := by rfl

@[simp, grind =]
theorem fusedZeroBoxReg_apply {n : ℕ} (lam₀ lam : ℝ) (l u x : EuclideanSpace ℝ (Fin n)) :
    fusedZeroBoxReg lam₀ lam l u x =
      ((lam₀ * (fusedJumpCount x : ℝ) + lam * (zeroNormCount x : ℝ) : ℝ) : EReal) +
        charIndicator (boxSet l u) x := by rfl

theorem coordZeroBox_ne_bot (lam l_i u_i α : ℝ) : coordZeroBox lam l_i u_i α ≠ ⊥ := by
  rw [coordZeroBox_apply]; intro h; rcases EReal.add_eq_bot_iff.1 h with h1 | h2
  · split_ifs at h1 <;> exact EReal.coe_ne_bot _ h1
  · exact charIndicator_ne_bot _ _ h2

theorem coordZeroBox_eq_top_iff {lam l_i u_i α : ℝ} :
    coordZeroBox lam l_i u_i α = ⊤ ↔ α ∉ Set.Icc l_i u_i := by
  rw [coordZeroBox_apply]; by_cases hα : α ∈ Set.Icc l_i u_i
  · simp only [charIndicator_of_mem hα, add_zero, hα, not_true_eq_false, iff_false]
    split_ifs <;> exact EReal.coe_ne_top _
  · simp only [charIndicator_of_notMem hα, hα, not_false_eq_true, iff_true]
    split_ifs <;> exact EReal.coe_add_top _

theorem coordZeroBox_of_mem {lam l_i u_i α : ℝ} (hα : α ∈ Set.Icc l_i u_i) :
    coordZeroBox lam l_i u_i α = ((if α = 0 then (0 : ℝ) else lam : ℝ) : EReal) := by
  rw [coordZeroBox_apply, charIndicator_of_mem hα, add_zero]; split_ifs <;> rfl

/-- Finite sum of extended reals avoiding `⊥` cannot equal `⊥`. -/
theorem ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; intro h; rcases EReal.add_eq_bot_iff.1 h with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) h2

/-- Addition in `EReal` of two values avoiding `⊥` equals `⊤` iff one summand is `⊤`. -/
theorem ereal_add_eq_top_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  cases a using EReal.rec with
  | bot => contradiction
  | top => simp [EReal.top_add_of_ne_bot hb]
  | coe r => simp [EReal.coe_add_eq_top_iff]

/-- Finite sum of extended reals avoiding `⊥` equals `⊤` iff some summand equals `⊤`. -/
theorem ereal_sum_eq_top_iff {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      ereal_add_eq_top_of_ne_bot (hf a (Finset.mem_insert_self a s)) (ereal_sum_ne_bot s hfs),
      ih hfs, Finset.exists_mem_insert]

/-- Coercion from `ℝ` to `EReal` commutes with finite sums. -/
theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Coordinatewise decomposition `λ ‖x‖₀ + δ_{[l, u]}(x) = ∑ᵢ ωᵢ(xᵢ)`. -/
theorem zeroNorm_add_box_eq_sum_coordZeroBox {n : ℕ} (lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    ((lam * (zeroNormCount x : ℝ) : ℝ) : EReal) + charIndicator (boxSet l u) x =
      ∑ i : Fin n, coordZeroBox lam (l i) (u i) (x i) := by
  classical
  by_cases hx : x ∈ boxSet l u
  · rw [charIndicator_of_mem hx, add_zero]
    have hsum : ∑ i : Fin n, coordZeroBox lam (l i) (u i) (x i) =
        ∑ i : Fin n, ((if x i = 0 then (0 : ℝ) else lam : ℝ) : EReal) :=
      Finset.sum_congr rfl fun i _ ↦ coordZeroBox_of_mem (hx i)
    rw [hsum, ← ereal_coe_sum]; congr 1; rw [zeroNormCount_def]
    have hreal : ∑ i : Fin n, (if x i = 0 then (0 : ℝ) else lam) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0), lam := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
    rw [hreal, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [charIndicator_of_notMem hx, EReal.coe_add_top]; symm
    rw [ereal_sum_eq_top_iff (fun i _ ↦ coordZeroBox_ne_bot _ _ _ _)]
    rw [mem_boxSet_iff] at hx; push Not at hx
    obtain ⟨i, hi⟩ := hx; exact ⟨i, Finset.mem_univ i, coordZeroBox_eq_top_iff.2 hi⟩

private theorem norm_sq_sub_prefixVec {n s : ℕ} (hs : s ≤ n) (z : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin s)) :
    ‖y - prefixVec s hs z‖ ^ 2 =
      ∑ j : Fin s, (y j - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem fin_sum_split_Ici {M : Type*} [AddCommMonoid M] {s : ℕ} (i : Fin s)
    (f : Fin s → M) :
    ∑ j : Fin s, f j =
      (∑ j : Fin i.1, f ⟨j.1, Nat.lt_trans j.isLt i.isLt⟩) + ∑ j ∈ Finset.Ici i, f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s ↦ j.1 < i.1)]; congr 1
  · refine Finset.sum_bij (fun (j : Fin s) hj ↦ (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin i.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b _ ↦ ⟨⟨b.1, Nat.lt_trans b.isLt i.isLt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  · congr 1; ext j; simp

private theorem fusedJumpCount_smul_onesVec (s : ℕ) (α : ℝ) :
    fusedJumpCount (α • onesVec s) = 0 := by
  classical
  rw [fusedJumpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; simp

/-- Concatenating a length-`0` prefix with a constant suffix `α • 1` yields `α • 1`. -/
theorem concatPrefix_zero_smul_onesVec {s : ℕ} {i : Fin s} (hi0 : i.1 = 0)
    (v : EuclideanSpace ℝ (Fin i.1)) (α : ℝ) :
    concatPrefix i.isLt.le v (α • onesVec (s - i.1)) = α • onesVec s := by
  ext j; simp [concatPrefix_apply_ge i.isLt.le v _ (show i.1 ≤ j.1 by omega)]

private theorem fusedJumpCount_concatPrefix_const {i s : ℕ} (hi0 : 0 < i) (his : i < s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    fusedJumpCount (concatPrefix his.le v (α • onesVec (s - i))) =
      fusedJumpCount v + if v ⟨i - 1, by omega⟩ ≠ α then 1 else 0 := by
  classical
  let y := concatPrefix his.le v (α • onesVec (s - i))
  have hy_lt : ∀ (k : ℕ) (hk : k < s) (hki : k < i), y ⟨k, hk⟩ = v ⟨k, hki⟩ :=
    fun k hk hki ↦ by simp [y, concatPrefix, hki]
  have hy_ge : ∀ (k : ℕ) (hk : k < s), i ≤ k → y ⟨k, hk⟩ = α :=
    fun k hk hik ↦ by simp [y, concatPrefix, show ¬ k < i by omega]
  let S : Finset (Fin (s - 1)) := Finset.univ.filter fun j : Fin (s - 1) ↦
    y ⟨j.1, by omega⟩ ≠ y ⟨j.1 + 1, by omega⟩
  have hcard : S.card = (S.filter fun j : Fin (s - 1) ↦ j.1 < i - 1).card +
      (S.filter fun j : Fin (s - 1) ↦ ¬ j.1 < i - 1).card := by
    simpa using (Finset.sum_filter_add_sum_filter_not S (fun j : Fin (s - 1) ↦ j.1 < i - 1)
      (fun _ ↦ (1 : ℕ))).symm
  rw [fusedJumpCount_def]; change S.card = _; rw [hcard]; congr 1
  · rw [fusedJumpCount_def]
    refine Finset.card_bij
      (fun (j : Fin (s - 1)) hj ↦ (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin (i - 1)))
      (fun j hj ↦ ?_) (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)) ?_
    · obtain ⟨hjS, _⟩ := Finset.mem_filter.1 hj
      have hjv := (Finset.mem_filter.1 hjS).2
      rw [hy_lt j.1 (by omega) (by omega), hy_lt (j.1 + 1) (by omega) (by omega)] at hjv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hjv⟩
    · intro b hb; have hbv := (Finset.mem_filter.1 hb).2
      refine ⟨⟨b.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        b.isLt⟩, Fin.ext rfl⟩
      simpa [hy_lt b.1 (by omega) (by omega), hy_lt (b.1 + 1) (by omega) (by omega)] using hbv
  · let j₀ : Fin (s - 1) := ⟨i - 1, by omega⟩
    have hflt : S.filter (fun j : Fin (s - 1) ↦ ¬ j.1 < i - 1) =
        if v ⟨i - 1, by omega⟩ ≠ α then {j₀} else ∅ := by
      ext j; simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      by_cases hjeq : j.1 = i - 1
      · have hj_eq_j₀ : j = j₀ := Fin.ext hjeq; subst hj_eq_j₀
        rw [hy_lt (i - 1) (by omega) (by omega), hy_ge (i - 1 + 1) (by omega) (by omega)]
        have hnot : ¬ j₀.1 < i - 1 := by dsimp [j₀]; omega
        by_cases hv : v ⟨i - 1, by omega⟩ ≠ α <;> simp [hv, hnot]
      · constructor
        · rintro ⟨hne, hge⟩; have := j.isLt
          exact False.elim (hne ((hy_ge j.1 (by omega) (by omega)).trans
            (hy_ge (j.1 + 1) (by omega) (by omega)).symm))
        · intro hm; split_ifs at hm with hv
          · exact False.elim (hjeq (congrArg Fin.val (Finset.mem_singleton.1 hm)))
          · exact False.elim (Finset.notMem_empty _ hm)
    rw [hflt]; split_ifs <;> simp

/-- Every nonempty Euclidean vector splits into a prefix and a maximal constant final run
`y = (y_{1:i}; y_s • 1)` with `y_{i} ≠ y_s` whenever `0 < i`. -/
theorem exists_last_const_run {s : ℕ} (hs : 1 ≤ s) (y : EuclideanSpace ℝ (Fin s)) :
    ∃ i : Fin s,
      y = concatPrefix i.isLt.le (prefixVec i.1 i.isLt.le y)
        (y ⟨s - 1, by omega⟩ • onesVec (s - i.1)) ∧
      ∀ _ : 0 < i.1, y ⟨i.1 - 1, by omega⟩ ≠ y ⟨s - 1, by omega⟩ := by
  classical
  let α := y ⟨s - 1, by omega⟩
  let A : Finset (Fin s) := Finset.univ.filter fun k : Fin s ↦ ∀ j : Fin s, k ≤ j → y j = α
  have hlast : (⟨s - 1, by omega⟩ : Fin s) ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _,
    fun j hj ↦ by rw [(Fin.ext (le_antisymm (Nat.le_sub_one_of_lt j.isLt)
      (Fin.le_iff_val_le_val.1 hj)) : j = ⟨s - 1, by omega⟩)]⟩
  let i : Fin s := A.min' ⟨_, hlast⟩
  have hi_const : ∀ j : Fin s, i ≤ j → y j = α :=
    (Finset.mem_filter.1 (Finset.min'_mem A ⟨_, hlast⟩)).2
  refine ⟨i, ?_, fun h0 hEq ↦ ?_⟩
  · ext j; by_cases hj : j.1 < i.1
    · simp [concatPrefix_apply_lt i.isLt.le _ _ hj]
    · have hge : i.1 ≤ j.1 := Nat.not_lt.1 hj
      simp [concatPrefix_apply_ge i.isLt.le _ _ hge, hi_const j (Fin.le_iff_val_le_val.2 hge), α]
  · let i' : Fin s := ⟨i.1 - 1, by omega⟩
    have hi'A : i' ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj ↦ by
      have hjv : i.1 - 1 ≤ j.1 := Fin.le_iff_val_le_val.1 hj
      by_cases hjeq : j.1 = i.1 - 1
      · rw [(Fin.ext hjeq : j = i')]; exact hEq
      · exact hi_const j (Fin.le_iff_val_le_val.2 (by omega))⟩
    have : i.1 ≤ i.1 - 1 := Fin.le_iff_val_le_val.1 (Finset.min'_le A i' hi'A)
    omega

end PrefixAndJumps

/-! ### General Separable Fused-Jump Dynamic Programming Carriers -/

section SeparableDP

/-- Separable coordinate regularizer `ϑ(x) = ∑ᵢ ϑᵢ(xᵢ)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def separableReg {n : ℕ} (ϑ : Fin n → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal := ∑ i : Fin n, ϑ i (x i)

theorem separableReg_def {n : ℕ} (ϑ : Fin n → ℝ → EReal) :
    separableReg ϑ = fun x ↦ ∑ i : Fin n, ϑ i (x i) := by rfl

@[simp, grind =]
theorem separableReg_apply {n : ℕ} (ϑ : Fin n → ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    separableReg ϑ x = ∑ i : Fin n, ϑ i (x i) := by rfl

/-- Fused zero-norm plus separable regularizer `λ₀ ‖B x‖₀ + ϑ(x)`. -/
noncomputable def fusedSeparableReg {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam₀ * (fusedJumpCount x : ℝ) : ℝ) : EReal) + separableReg ϑ x

theorem fusedSeparableReg_def {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal) :
    fusedSeparableReg lam₀ ϑ =
      fun x ↦ ((lam₀ * (fusedJumpCount x : ℝ) : ℝ) : EReal) + separableReg ϑ x := by rfl

@[simp, grind =]
theorem fusedSeparableReg_apply {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    fusedSeparableReg lam₀ ϑ x =
      ((lam₀ * (fusedJumpCount x : ℝ) : ℝ) : EReal) + separableReg ϑ x := by rfl

/-- Block scalar proximal accessibility of a separable family `ϑ` (`\overline{ℝ}`-valued
coordinate functions whose contiguous block sums `∑_{i=j}^k ϑᵢ` have nonempty scalar proximal
mappings for all `γ > 0` and `β ∈ ℝ`). -/
def IsSeparableBlockProxAccessible {n : ℕ} (ϑ : Fin n → ℝ → EReal) : Prop :=
  (∀ i : Fin n, ∀ α : ℝ, ϑ i α ≠ ⊥) ∧
    ∀ j k : Fin n, j ≤ k → ∀ γ > (0 : ℝ), ∀ β : ℝ,
      (highOrderProxOp (fun α : ℝ ↦ ∑ i ∈ Finset.Icc j k, ϑ i α) 2 γ β).Nonempty

theorem isSeparableBlockProxAccessible_def {n : ℕ} (ϑ : Fin n → ℝ → EReal) :
    IsSeparableBlockProxAccessible ϑ =
      ((∀ i : Fin n, ∀ α : ℝ, ϑ i α ≠ ⊥) ∧
        ∀ j k : Fin n, j ≤ k → ∀ γ > (0 : ℝ), ∀ β : ℝ,
          (highOrderProxOp (fun α : ℝ ↦ ∑ i ∈ Finset.Icc j k, ϑ i α) 2 γ β).Nonempty) := by rfl

@[grind =]
theorem isSeparableBlockProxAccessible_iff {n : ℕ} {ϑ : Fin n → ℝ → EReal} :
    IsSeparableBlockProxAccessible ϑ ↔
      (∀ i : Fin n, ∀ α : ℝ, ϑ i α ≠ ⊥) ∧
        ∀ j k : Fin n, j ≤ k → ∀ γ > (0 : ℝ), ∀ β : ℝ,
          (highOrderProxOp (fun α : ℝ ↦ ∑ i ∈ Finset.Icc j k, ϑ i α) 2 γ β).Nonempty := by rfl

/-- Prefix objective `h_s(y; z_{1:s}) = (1/2) ‖y - z_{1:s}‖² + λ₀ ‖B_{[s-1][s]} y‖₀ + ∑ⱼ ϑⱼ(yⱼ)`.
-/
noncomputable def sepPrefixObj {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
    ∑ j : Fin s, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ (y j)

theorem sepPrefixObj_def {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) :
    sepPrefixObj lam₀ ϑ z s hs = fun y ↦
      (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
        ∑ j : Fin s, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ (y j) := by rfl

@[simp, grind =]
theorem sepPrefixObj_apply {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) :
    sepPrefixObj lam₀ ϑ z s hs y =
      (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
        ∑ j : Fin s, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ (y j) := by rfl

/-- Optimal prefix value `H_ϑ(s)` with boundary convention `H_ϑ(0) = -λ₀`. -/
noncomputable def sepOptVal {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) : EReal :=
  if s = 0 then ((-lam₀ : ℝ) : EReal)
  else ⨅ y : EuclideanSpace ℝ (Fin s), sepPrefixObj lam₀ ϑ z s hs y

theorem sepOptVal_def {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) :
    sepOptVal lam₀ ϑ z s hs =
      if s = 0 then ((-lam₀ : ℝ) : EReal)
      else ⨅ y : EuclideanSpace ℝ (Fin s), sepPrefixObj lam₀ ϑ z s hs y := by rfl

@[simp]
theorem sepOptVal_zero {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepOptVal lam₀ ϑ z 0 (Nat.zero_le n) = ((-lam₀ : ℝ) : EReal) := by simp [sepOptVal]

theorem sepOptVal_of_pos {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ n) :
    sepOptVal lam₀ ϑ z s hs = ⨅ y : EuclideanSpace ℝ (Fin s), sepPrefixObj lam₀ ϑ z s hs y := by
  have hne : s ≠ 0 := by omega
  simp [sepOptVal, hne]

/-- Scalar constant-block objective `(1/2) ∑_{j=i}^{s-1} (α - z_j)² + ∑_{j=i}^{s-1} ϑ_j(α)`. -/
noncomputable def sepBlockObj {n : ℕ} (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) : EReal :=
  (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
      (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
    ∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α

theorem sepBlockObj_def {n : ℕ} (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) :
    sepBlockObj ϑ z s hs i = fun α ↦
      (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
          (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
        ∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α := by rfl

@[simp, grind =]
theorem sepBlockObj_apply {n : ℕ} (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    sepBlockObj ϑ z s hs i α =
      (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
          (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
        ∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α := by rfl

/-- Optimal constant-block cost `Q(i, s) = inf_α sepBlockObj ϑ z s hs i α`. -/
noncomputable def sepBlockMinVal {n : ℕ} (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) : EReal := ⨅ α : ℝ, sepBlockObj ϑ z s hs i α

theorem sepBlockMinVal_def {n : ℕ} (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) :
    sepBlockMinVal ϑ z s hs i = ⨅ α : ℝ, sepBlockObj ϑ z s hs i α := by rfl

/-- Candidate changepoint objective `P_{ϑ,s}(i, α) = H_ϑ(i) + sepBlockObj(i, s, α) + λ₀`. -/
noncomputable def sepChangepointObj {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) : EReal :=
  sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) +
    (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
        (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
    (∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α) + (lam₀ : EReal)

theorem sepChangepointObj_def {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) :
    sepChangepointObj lam₀ ϑ z s hs = fun i α ↦
      sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) +
        (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
            (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
        (∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α) + (lam₀ : EReal) := by rfl

@[simp, grind =]
theorem sepChangepointObj_apply {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    sepChangepointObj lam₀ ϑ z s hs i α =
      sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) +
        (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
            (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
        (∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α) + (lam₀ : EReal) := by rfl

theorem sepChangepointObj_eq_add_sepBlockObj {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    sepChangepointObj lam₀ ϑ z s hs i α =
      sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) + sepBlockObj ϑ z s hs i α +
        (lam₀ : EReal) := by rw [sepChangepointObj_apply, sepBlockObj_apply]; ac_rfl

/-- Full-dimension equivalence `sepPrefixObj ... n le_rfl x = highOrderProxObj ... 2 1 z x`. -/
theorem sepPrefixObj_eq_highOrderProxObj {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z x : EuclideanSpace ℝ (Fin n)) :
    sepPrefixObj lam₀ ϑ z n le_rfl x = highOrderProxObj (fusedSeparableReg lam₀ ϑ) 2 1 z x := by
  rw [sepPrefixObj_apply, highOrderProxObj_apply, fusedSeparableReg_apply, separableReg_apply,
    prefixVec_self]
  have hnorm : ‖z - x‖ ^ (2 : ℝ) / (2 * 1) = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
    rw [Real.rpow_two, norm_sub_rev]; ring
  have hsum : ∑ j : Fin n, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt le_rfl⟩ (x j) =
      ∑ i : Fin n, ϑ i (x i) := rfl
  rw [hnorm, hsum, EReal.coe_add]; ac_rfl

private theorem sepBlockObj_eq_highOrderProxObj_add_const {n : ℕ} (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ n) (i : Fin s) :
    let m : ℝ := ((Finset.Ici i).card : ℝ)
    let β : ℝ := (∑ j ∈ Finset.Ici i, z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) / m
    let c₀ : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
      (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2
    let φ : ℝ → EReal := fun α ↦
      ∑ k ∈ Finset.Icc (⟨i.1, Nat.lt_of_lt_of_le i.isLt hs⟩ : Fin n)
        ⟨s - 1, by have := i.isLt; omega⟩, ϑ k α
    0 < 1 / m ∧
      ∀ α : ℝ, sepBlockObj ϑ z s hs i α = highOrderProxObj φ 2 (1 / m) β α + (c₀ : EReal) := by
  have hne_set : (Finset.Ici i).Nonempty := ⟨i, Finset.mem_Ici.2 le_rfl⟩
  have hm_pos : (0 : ℝ) < ((Finset.Ici i).card : ℝ) := Nat.cast_pos.2 hne_set.card_pos
  have hm_ne : ((Finset.Ici i).card : ℝ) ≠ 0 := hm_pos.ne'
  refine ⟨div_pos one_pos hm_pos, fun α ↦ ?_⟩
  let m : ℝ := ((Finset.Ici i).card : ℝ)
  let β : ℝ := (∑ j ∈ Finset.Ici i, z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) / m
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
    (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2
  have hsum_θ : ∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α =
      ∑ k ∈ Finset.Icc (⟨i.1, Nat.lt_of_lt_of_le i.isLt hs⟩ : Fin n)
        ⟨s - 1, by have := i.isLt; omega⟩, ϑ k α := by
    refine Finset.sum_bij (fun (j : Fin s) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ : Fin n))
      (fun j hj ↦ ?_) (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b hb ↦ by
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.1 hb
        have hb1' : i.1 ≤ b.1 := Fin.le_iff_val_le_val.1 hb1
        have hb2' : b.1 ≤ s - 1 := Fin.le_iff_val_le_val.1 hb2
        exact ⟨⟨b.1, by have := i.isLt; omega⟩,
          Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 hb1'), Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    have hij : i.1 ≤ j.1 := Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hj)
    exact Finset.mem_Icc.2 ⟨Fin.le_iff_val_le_val.2 hij,
      Fin.le_iff_val_le_val.2 (by simp; have := j.isLt; omega)⟩
  have hquad : (1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
        (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 =
      ‖β - α‖ ^ (2 : ℝ) / (2 * (1 / m)) + c₀ := by
    have hsq_split : ∑ j ∈ Finset.Ici i, (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 =
        ∑ j ∈ Finset.Ici i, ((α - β) ^ 2 + 2 * (α - β) *
          (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) +
          (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin_zero : ∑ j ∈ Finset.Ici i, (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [β, m]; rw [mul_div_cancel₀ _ hm_ne, sub_self]
    have hmid :
        ∑ j ∈ Finset.Ici i, 2 * (α - β) * (β - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) = 0 := by
      rw [← Finset.mul_sum, hlin_zero, mul_zero]
    rw [hsq_split, Finset.sum_add_distrib, Finset.sum_add_distrib, hmid, add_zero,
      Finset.sum_const, nsmul_eq_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    dsimp [c₀, m]; field_simp [hm_ne]; ring
  rw [sepBlockObj_apply, hsum_θ, hquad, highOrderProxObj_apply, EReal.coe_add]
  dsimp [m, β, c₀]; ac_rfl

/-- Under block scalar proximal accessibility, `sepBlockObj ϑ z s hs i` avoids `⊥`. -/
theorem sepBlockObj_ne_bot {n : ℕ} {ϑ : Fin n → ℝ → EReal}
    (hϑ : IsSeparableBlockProxAccessible ϑ) (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ n)
    (i : Fin s) (α : ℝ) : sepBlockObj ϑ z s hs i α ≠ ⊥ := by
  rw [sepBlockObj_apply]; intro hbot; rcases EReal.add_eq_bot_iff.1 hbot with h1 | h2
  · exact EReal.coe_ne_bot _ h1
  · exact ereal_sum_ne_bot _ (fun j _ ↦ hϑ.1 _ _) h2

/-- Attainment and finiteness of a scalar minimizer for `sepBlockObj ϑ z s hs i`. -/
theorem exists_isMin_sepBlockObj {n : ℕ} {ϑ : Fin n → ℝ → EReal}
    (hϑ : IsSeparableBlockProxAccessible ϑ) (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ n)
    (i : Fin s) :
    ∃ αStar : ℝ, sepBlockObj ϑ z s hs i αStar ≠ ⊥ ∧ sepBlockObj ϑ z s hs i αStar ≠ ⊤ ∧
      IsMinOn (sepBlockObj ϑ z s hs i) Set.univ αStar := by
  obtain ⟨hγ, hEq⟩ := sepBlockObj_eq_highOrderProxObj_add_const ϑ z hs i
  have hik : (⟨i.1, Nat.lt_of_lt_of_le i.isLt hs⟩ : Fin n) ≤ ⟨s - 1, by have := i.isLt; omega⟩ :=
    Fin.le_iff_val_le_val.2 (by simp; have := i.isLt; omega)
  obtain ⟨αStar, hmem⟩ := hϑ.2 _ _ hik _ hγ _
  have hmin := isMinOn_highOrderProxObj_of_mem_highOrderProxOp hmem
  refine ⟨αStar, sepBlockObj_ne_bot hϑ z hs i αStar, ?_, isMinOn_univ_iff.2 fun α ↦ ?_⟩
  · rw [hEq αStar]; exact EReal.add_ne_top (hmem.2.2.symm ▸ hmem.2.1) (EReal.coe_ne_top _)
  · rw [hEq αStar, hEq α]; exact add_le_add_left (isMinOn_univ_iff.1 hmin α) _

/-- Any global minimizer of `sepBlockObj ϑ z s hs i` attains `sepBlockMinVal ϑ z s hs i`. -/
theorem sepBlockMinVal_eq_of_isMinOn {n : ℕ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {s : ℕ} {hs : s ≤ n} {i : Fin s} {α : ℝ}
    (hmin : IsMinOn (sepBlockObj ϑ z s hs i) Set.univ α) :
    sepBlockObj ϑ z s hs i α = sepBlockMinVal ϑ z s hs i := by
  rw [sepBlockMinVal_def]; exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hmin)) (iInf_le _ α)

/-- `sepBlockMinVal ϑ z s hs i` is neither `⊥` nor `⊤` under block scalar accessibility. -/
theorem sepBlockMinVal_ne_bot_and_ne_top {n : ℕ} {ϑ : Fin n → ℝ → EReal}
    (hϑ : IsSeparableBlockProxAccessible ϑ) (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ n)
    (i : Fin s) :
    sepBlockMinVal ϑ z s hs i ≠ ⊥ ∧ sepBlockMinVal ϑ z s hs i ≠ ⊤ := by
  obtain ⟨αStar, hbot, htop, hmin⟩ := exists_isMin_sepBlockObj hϑ z hs i
  rw [← sepBlockMinVal_eq_of_isMinOn hmin]; exact ⟨hbot, htop⟩

/-- Constant vector `α • 1` on prefix `[0, s)` has `sepPrefixObj` equal to `sepChangepointObj`
at changepoint `i = 0`. -/
theorem sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero {n : ℕ} (lam₀ : ℝ)
    (ϑ : Fin n → ℝ → EReal) (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ n)
    (α : ℝ) :
    sepPrefixObj lam₀ ϑ z s hs (α • onesVec s) =
      sepChangepointObj lam₀ ϑ z s hs ⟨0, hs0⟩ α := by
  have hIci : Finset.Ici (⟨0, hs0⟩ : Fin s) = Finset.univ := by
    ext j; simp [Fin.le_iff_val_le_val]
  rw [sepChangepointObj_eq_add_sepBlockObj, sepOptVal_zero, sepBlockObj_apply, hIci,
    sepPrefixObj_apply, fusedJumpCount_smul_onesVec, norm_sq_sub_prefixVec]
  simp only [Nat.cast_zero, mul_zero, add_zero, PiLp.smul_apply, onesVec_apply, smul_eq_mul,
    mul_one]
  set X : EReal := (((1 / 2 : ℝ) * ∑ j : Fin s,
      (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
    ∑ j : Fin s, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α
  rw [add_assoc, add_comm X (lam₀ : EReal), ← add_assoc, ← EReal.coe_add, neg_add_cancel,
    EReal.coe_zero, zero_add]

/-- Splitting `sepPrefixObj` on `(v; α • 1)` at an interior index `0 < i < s`. -/
theorem sepPrefixObj_concatPrefix_split {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ n) {i : Fin s} (hi0 : 0 < i.1)
    (v : EuclideanSpace ℝ (Fin i.1)) (α : ℝ) :
    let cJump : ℝ := if v ⟨i.1 - 1, by omega⟩ ≠ α then lam₀ else 0
    sepPrefixObj lam₀ ϑ z s hs (concatPrefix i.isLt.le v (α • onesVec (s - i.1))) =
      sepPrefixObj lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) v +
        sepBlockObj ϑ z s hs i α + (cJump : EReal) := by
  intro cJump; let y := concatPrefix i.isLt.le v (α • onesVec (s - i.1))
  have hy_lt : ∀ j : Fin i.1, y ⟨j.1, Nat.lt_trans j.isLt i.isLt⟩ = v j := fun j ↦
    concatPrefix_apply_lt i.isLt.le v _ j.isLt
  have hy_ge : ∀ j ∈ Finset.Ici i, y j = α := fun j hj ↦ by
    simp [y, concatPrefix_apply_ge i.isLt.le v _ (Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hj))]
  have hsq : ‖y - prefixVec s hs z‖ ^ 2 =
      ‖v - prefixVec i.1 (Nat.le_trans i.isLt.le hs) z‖ ^ 2 +
        ∑ j ∈ Finset.Ici i, (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 := by
    rw [norm_sq_sub_prefixVec hs z y, norm_sq_sub_prefixVec _ z v, fin_sum_split_Ici i]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_lt j]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [hy_ge j hj]
  have hθ : ∑ j : Fin s, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ (y j) =
      (∑ j : Fin i.1, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans i.isLt.le hs)⟩ (v j)) +
        ∑ j ∈ Finset.Ici i, ϑ ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ α := by
    rw [fin_sum_split_Ici i]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hy_lt j)
    · exact Finset.sum_congr rfl fun j hj ↦ congrArg _ (hy_ge j hj)
  have hjump : lam₀ * (fusedJumpCount y : ℝ) = lam₀ * (fusedJumpCount v : ℝ) + cJump := by
    dsimp [y, cJump]; rw [fusedJumpCount_concatPrefix_const hi0 i.isLt v α, Nat.cast_add, mul_add]
    split_ifs <;> simp
  have hreal : (1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) =
      ((1 / 2 : ℝ) * ‖v - prefixVec i.1 (Nat.le_trans i.isLt.le hs) z‖ ^ 2 +
        lam₀ * (fusedJumpCount v : ℝ)) +
      ((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i, (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2) +
      cJump := by rw [hsq, hjump]; ring
  rw [sepPrefixObj_apply, hreal, hθ, EReal.coe_add, EReal.coe_add, sepPrefixObj_apply,
    sepBlockObj_apply]; ac_rfl

private theorem sep_dp_induction {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) {ϑ : Fin n → ℝ → EReal}
    (hϑ : IsSeparableBlockProxAccessible ϑ) (z : EuclideanSpace ℝ (Fin n)) :
    ∀ s : ℕ, ∀ hs : s ≤ n,
      (sepOptVal lam₀ ϑ z s hs ≠ ⊥ ∧ sepOptVal lam₀ ϑ z s hs ≠ ⊤) ∧
      (∀ _ : 1 ≤ s, (∃ yStar : EuclideanSpace ℝ (Fin s),
          sepPrefixObj lam₀ ϑ z s hs yStar = sepOptVal lam₀ ϑ z s hs) ∧
        sepOptVal lam₀ ϑ z s hs = ⨅ (i : Fin s) (α : ℝ), sepChangepointObj lam₀ ϑ z s hs i α ∧
        ∃ p : Fin s × ℝ,
          sepChangepointObj lam₀ ϑ z s hs p.1 p.2 = sepOptVal lam₀ ϑ z s hs) := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs; by_cases hs0 : s = 0
    · subst hs0; refine ⟨⟨by simp, by simp⟩, fun h1 ↦ by omega⟩
    · have hs1 : 1 ≤ s := by omega
      have hle_P : ∀ (i : Fin s) (α : ℝ),
          sepOptVal lam₀ ϑ z s hs ≤ sepChangepointObj lam₀ ϑ z s hs i α ∧
            ∃ y : EuclideanSpace ℝ (Fin s),
              sepPrefixObj lam₀ ϑ z s hs y ≤ sepChangepointObj lam₀ ϑ z s hs i α := by
        intro i α; by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hs1⟩ := Fin.ext hi0; subst hi_eq
          have hEq := sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero lam₀ ϑ z hs1 hs α
          rw [sepOptVal_of_pos _ _ _ hs1 hs]
          exact ⟨(iInf_le _ (α • onesVec s)).trans hEq.le, α • onesVec s, hEq.le⟩
        · have hi_pos : 0 < i.1 := by omega
          obtain ⟨_, hpos_i⟩ := ih i.1 i.isLt (Nat.le_trans i.isLt.le hs)
          obtain ⟨⟨vStar, hvStar⟩, _, _⟩ := hpos_i hi_pos
          let y := concatPrefix i.isLt.le vStar (α • onesVec (s - i.1))
          have hsplit := sepPrefixObj_concatPrefix_split lam₀ ϑ z hs hi_pos vStar α
          have hc : ((if vStar ⟨i.1 - 1, by omega⟩ ≠ α then lam₀ else 0 : ℝ) : EReal) ≤
              (lam₀ : EReal) := by split_ifs <;> simp [hlam₀]
          have hy_le : sepPrefixObj lam₀ ϑ z s hs y ≤ sepChangepointObj lam₀ ϑ z s hs i α := by
            rw [hsplit, hvStar, sepChangepointObj_eq_add_sepBlockObj]; exact add_le_add_right hc _
          rw [sepOptVal_of_pos _ _ _ hs1 hs]
          exact ⟨(iInf_le _ y).trans hy_le, y, hy_le⟩
      have hM_le : (⨅ (i : Fin s) (α : ℝ), sepChangepointObj lam₀ ϑ z s hs i α) ≤
          sepOptVal lam₀ ϑ z s hs := by
        rw [sepOptVal_of_pos _ _ _ hs1 hs]; refine le_iInf fun y ↦ ?_
        obtain ⟨i, hy_eq, hjump_ne⟩ := exists_last_const_run hs1 y
        let α := y ⟨s - 1, by omega⟩; refine ((iInf_le _ i).trans (iInf_le _ α)).trans ?_
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hs1⟩ := Fin.ext hi0
          have hy_ones : y = α • onesVec s := hy_eq ▸ concatPrefix_zero_smul_onesVec hi0 _ α
          rw [hy_ones, hi_eq]
          rw [sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero lam₀ ϑ z hs1 hs α]
        · have hi_pos : 0 < i.1 := by omega
          have hne_prev : (prefixVec i.1 i.isLt.le y) ⟨i.1 - 1, by omega⟩ ≠ α := by
            simpa [α] using hjump_ne hi_pos
          have hsplit := sepPrefixObj_concatPrefix_split lam₀ ϑ z hs hi_pos
            (prefixVec i.1 i.isLt.le y) α
          rw [← hy_eq] at hsplit
          rw [hsplit, ite_eq_left_iff.2 (fun h ↦ False.elim (h hne_prev)),
            sepChangepointObj_eq_add_sepBlockObj]
          have hv_ge : sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) ≤
              sepPrefixObj lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs)
                (prefixVec i.1 i.isLt.le y) := by
            rw [sepOptVal_of_pos _ _ _ hi_pos]; exact iInf_le _ _
          exact add_le_add_left (add_le_add_left hv_ge _) _
      have hEq_opt : sepOptVal lam₀ ϑ z s hs =
          ⨅ (i : Fin s) (α : ℝ), sepChangepointObj lam₀ ϑ z s hs i α :=
        le_antisymm (le_iInf fun i ↦ le_iInf fun α ↦ (hle_P i α).1) hM_le
      have hfin_i : ∀ i : Fin s, ∃ αStar : ℝ,
          sepChangepointObj lam₀ ϑ z s hs i αStar ≠ ⊥ ∧
          sepChangepointObj lam₀ ϑ z s hs i αStar ≠ ⊤ ∧
          ∀ α : ℝ, sepChangepointObj lam₀ ϑ z s hs i αStar ≤
            sepChangepointObj lam₀ ϑ z s hs i α := by
        intro i; obtain ⟨⟨hi_bot, hi_top⟩, _⟩ := ih i.1 i.isLt (Nat.le_trans i.isLt.le hs)
        obtain ⟨αStar, hb_bot, hb_top, hb_min⟩ := exists_isMin_sepBlockObj hϑ z hs i
        refine ⟨αStar, ?_, ?_, fun α ↦ ?_⟩
        · rw [sepChangepointObj_eq_add_sepBlockObj]; intro hbot
          rcases EReal.add_eq_bot_iff.1 hbot with h1 | h2
          · rcases EReal.add_eq_bot_iff.1 h1 with h1a | h1b
            · exact hi_bot h1a
            · exact hb_bot h1b
          · exact EReal.coe_ne_bot _ h2
        · rw [sepChangepointObj_eq_add_sepBlockObj]
          exact EReal.add_ne_top (EReal.add_ne_top hi_top hb_top) (EReal.coe_ne_top _)
        · rw [sepChangepointObj_eq_add_sepBlockObj, sepChangepointObj_eq_add_sepBlockObj]
          exact add_le_add_left (add_le_add_right (isMinOn_univ_iff.1 hb_min α) _) _
      classical
      choose αChoice hα_bot hα_top hα_min using hfin_i
      obtain ⟨iStar, _, hiStar_min⟩ := Finset.exists_min_image Finset.univ
        (fun i ↦ sepChangepointObj lam₀ ϑ z s hs i (αChoice i)) ⟨⟨0, hs1⟩, Finset.mem_univ _⟩
      have hp_eq : sepChangepointObj lam₀ ϑ z s hs iStar (αChoice iStar) =
          sepOptVal lam₀ ϑ z s hs := by
        rw [hEq_opt]
        exact le_antisymm (le_iInf fun i ↦ le_iInf fun α ↦
          (hiStar_min i (Finset.mem_univ i)).trans (hα_min i α))
          ((iInf_le _ iStar).trans (iInf_le _ (αChoice iStar)))
      obtain ⟨yStar, hyStar_le⟩ := (hle_P iStar (αChoice iStar)).2
      have hyStar_eq : sepPrefixObj lam₀ ϑ z s hs yStar = sepOptVal lam₀ ϑ z s hs := by
        refine le_antisymm (hyStar_le.trans hp_eq.le) ?_
        rw [sepOptVal_of_pos _ _ _ hs1 hs]; exact iInf_le _ yStar
      exact ⟨⟨hp_eq ▸ hα_bot iStar, hp_eq ▸ hα_top iStar⟩, fun _ ↦
        ⟨⟨yStar, hyStar_eq⟩, hEq_opt, ⟨(iStar, αChoice iStar), hp_eq⟩⟩⟩

/-- Optimal prefix value `H_ϑ(s)` is finite (`≠ ⊥` and `≠ ⊤`) under `0 ≤ lam₀` and block
scalar proximal accessibility. -/
theorem sepOptVal_ne_bot_and_ne_top {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℕ) (hs : s ≤ n) :
    sepOptVal lam₀ ϑ z s hs ≠ ⊥ ∧ sepOptVal lam₀ ϑ z s hs ≠ ⊤ :=
  (sep_dp_induction hlam₀ hϑ z s hs).1

/-- Dynamic-programming recurrence `H_ϑ(s) = inf_{i < s, α ∈ ℝ} P_{ϑ,s}(i, α)` under block scalar
proximal accessibility. -/
theorem sepOptVal_eq_iInf_sepChangepointObj {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    sepOptVal lam₀ ϑ z s hs = ⨅ (i : Fin s) (α : ℝ), sepChangepointObj lam₀ ϑ z s hs i α :=
  ((sep_dp_induction hlam₀ hϑ z s hs).2 hs1).2.1

/-- Attainment of `H_ϑ(s)` and `P_{ϑ,s}` under block scalar proximal accessibility. -/
theorem exists_isMin_sepPrefixObj_and_sepChangepointObj {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    sepOptVal lam₀ ϑ z s hs ≠ ⊥ ∧ sepOptVal lam₀ ϑ z s hs ≠ ⊤ ∧
      (∃ yStar : EuclideanSpace ℝ (Fin s),
        IsMinOn (sepPrefixObj lam₀ ϑ z s hs) Set.univ yStar ∧
          sepPrefixObj lam₀ ϑ z s hs yStar = sepOptVal lam₀ ϑ z s hs) ∧
      (∃ p : Fin s × ℝ,
        IsMinOn (fun q : Fin s × ℝ ↦ sepChangepointObj lam₀ ϑ z s hs q.1 q.2) Set.univ p ∧
          sepChangepointObj lam₀ ϑ z s hs p.1 p.2 = sepOptVal lam₀ ϑ z s hs) := by
  obtain ⟨⟨hbot, htop⟩, hpos⟩ := sep_dp_induction hlam₀ hϑ z s hs
  obtain ⟨⟨yStar, hyStar⟩, hEq, ⟨p, hp⟩⟩ := hpos hs1
  exact ⟨hbot, htop, ⟨yStar, isMinOn_univ_iff.2 fun y ↦ by
      rw [hyStar, sepOptVal_of_pos _ _ _ hs1 hs]; exact iInf_le _ y, hyStar⟩,
    ⟨p, isMinOn_univ_iff.2 fun q ↦ by
      rw [hp, hEq]; exact (iInf_le _ q.1).trans (iInf_le _ q.2), hp⟩⟩

/-- Minimizer correspondence between `P_{ϑ,s}(i, α)` and concatenated prefix solutions
`(y_{1:i}; α 1)` when `0 < lam₀` and `ϑ` is block scalar accessible. -/
theorem sepChangepointObj_isMin_iff_concat_isMin {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (i : Fin s) (α : ℝ) (yPrev : EuclideanSpace ℝ (Fin i.1))
    (hyPrev : ∀ _ : 1 ≤ i.1, IsMinOn (sepPrefixObj lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs))
      Set.univ yPrev) :
    IsMinOn (fun q : Fin s × ℝ ↦ sepChangepointObj lam₀ ϑ z s hs q.1 q.2) Set.univ (i, α) ↔
      IsMinOn (sepPrefixObj lam₀ ϑ z s hs) Set.univ
        (concatPrefix i.isLt.le yPrev (α • onesVec (s - i.1))) ∧
        (∀ _ : 0 < i.1, yPrev ⟨i.1 - 1, by omega⟩ ≠ α) := by
  obtain ⟨hHs_bot, hHs_top, _, ⟨p₀, _, hp₀⟩⟩ :=
    exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀.le hϑ z hs1 hs
  have hM : (⨅ q : Fin s × ℝ, sepChangepointObj lam₀ ϑ z s hs q.1 q.2) =
      sepOptVal lam₀ ϑ z s hs := by
    rw [sepOptVal_eq_iInf_sepChangepointObj hlam₀.le hϑ z hs1 hs]
    exact le_antisymm (le_iInf fun i' ↦ le_iInf fun α' ↦ iInf_le _ (i', α'))
      (le_iInf fun q ↦ (iInf_le _ q.1).trans (iInf_le _ q.2))
  have hminP_iff : IsMinOn (fun q : Fin s × ℝ ↦ sepChangepointObj lam₀ ϑ z s hs q.1 q.2)
      Set.univ (i, α) ↔ sepChangepointObj lam₀ ϑ z s hs i α = sepOptVal lam₀ ϑ z s hs := by
    rw [isMinOn_univ_iff]
    exact ⟨fun hle ↦ le_antisymm ((hle p₀).trans hp₀.le) (hM ▸ iInf_le _ (i, α)),
      fun hEq q ↦ by rw [hEq, ← hM]; exact iInf_le _ q⟩
  let yStar := concatPrefix i.isLt.le yPrev (α • onesVec (s - i.1))
  have hminH_iff : IsMinOn (sepPrefixObj lam₀ ϑ z s hs) Set.univ yStar ↔
      sepPrefixObj lam₀ ϑ z s hs yStar = sepOptVal lam₀ ϑ z s hs := by
    rw [isMinOn_univ_iff, sepOptVal_of_pos _ _ _ hs1 hs]
    exact ⟨fun h ↦ le_antisymm (le_iInf h) (iInf_le _ yStar), fun h y ↦ h.le.trans (iInf_le _ y)⟩
  rw [hminP_iff, hminH_iff]; by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hs1⟩ := Fin.ext hi0
    have hy_ones : yStar = α • onesVec s := concatPrefix_zero_smul_onesVec hi0 yPrev α
    have hlhs : sepChangepointObj lam₀ ϑ z s hs i α =
        sepPrefixObj lam₀ ϑ z s hs (α • onesVec s) := by
      rw [hi_eq, sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero lam₀ ϑ z hs1 hs α]
    rw [hy_ones, hlhs]; exact ⟨fun h ↦ ⟨h, fun hpos ↦ by omega⟩, fun h ↦ h.1⟩
  · have hi_pos : 0 < i.1 := by omega
    have hyPrev_eq : sepPrefixObj lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) yPrev =
        sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) := by
      rw [sepOptVal_of_pos _ _ _ hi_pos]
      exact le_antisymm (le_iInf (isMinOn_univ_iff.1 (hyPrev hi_pos))) (iInf_le _ yPrev)
    have hsplit := sepPrefixObj_concatPrefix_split lam₀ ϑ z hs hi_pos yPrev α
    change sepPrefixObj lam₀ ϑ z s hs yStar = _ at hsplit; rw [hyPrev_eq] at hsplit; constructor
    · intro hP_eq
      have hc_le : ((if yPrev ⟨i.1 - 1, by omega⟩ ≠ α then lam₀ else 0 : ℝ) : EReal) ≤
          (lam₀ : EReal) := by split_ifs <;> simp [hlam₀.le]
      have hy_eq : sepPrefixObj lam₀ ϑ z s hs yStar = sepOptVal lam₀ ϑ z s hs := by
        refine le_antisymm ?_ (by rw [sepOptVal_of_pos _ _ _ hs1 hs]; exact iInf_le _ _)
        rw [hsplit, ← hP_eq, sepChangepointObj_eq_add_sepBlockObj]; exact add_le_add_right hc_le _
      refine ⟨hy_eq, fun _ hEq_val ↦ ?_⟩
      let A := sepOptVal lam₀ ϑ z i.1 (Nat.le_trans i.isLt.le hs) + sepBlockObj ϑ z s hs i α
      have hA_eq : A + ((0 : ℝ) : EReal) = A + (lam₀ : EReal) := by
        have h0 : ((if yPrev ⟨i.1 - 1, by omega⟩ ≠ α then lam₀ else 0 : ℝ) : EReal) =
            ((0 : ℝ) : EReal) := by rw [ite_eq_right_iff.2 (fun h ↦ False.elim (h hEq_val))]
        have h1 : A + ((0 : ℝ) : EReal) = sepPrefixObj lam₀ ϑ z s hs yStar := by rw [hsplit, ← h0]
        rw [h1, hy_eq, ← hP_eq, sepChangepointObj_eq_add_sepBlockObj]
      have hA_top : A ≠ ⊤ := fun htop ↦ hHs_top (hP_eq ▸ by
        rw [sepChangepointObj_eq_add_sepBlockObj]; change A + (lam₀ : EReal) = ⊤
        rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
      have hA_bot : A ≠ ⊥ := fun hbot ↦ hHs_bot (hP_eq ▸ by
        rw [sepChangepointObj_eq_add_sepBlockObj]; change A + (lam₀ : EReal) = ⊥
        rw [hbot, EReal.bot_add])
      rw [← EReal.coe_toReal hA_top hA_bot, EReal.coe_add_eq_coe_add_iff,
        EReal.coe_eq_coe_iff] at hA_eq; linarith
    · rintro ⟨hy_eq, hne⟩
      rw [← hy_eq, hsplit, ite_eq_left_iff.2 (fun h ↦ False.elim (h (hne hi_pos))),
        sepChangepointObj_eq_add_sepBlockObj]

end SeparableDP

/-! ### Optimal Changepoint Partitions (`Eq. (38)`) -/

section SeparableChangepointPartition

/-- Optimal decreasing changepoint partition `n = cp 0 > cp 1 > ... > cp m = 0` achieving the
DP recurrence `Eq. (38)`: `H(cp r) = H(cp (r+1)) + Q(cp (r+1), cp r) + λ₀` for
intermediate steps and `H(cp (m-1)) = Q(0, cp (m-1))` (using `H(0) = -λ₀`). -/
def IsChangepointPartition {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (m : ℕ) (cp : Fin (m + 1) → ℕ) : Prop :=
  cp 0 = n ∧ cp (Fin.last m) = 0 ∧
    ∀ r : Fin m, ∃ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
      sepOptVal lam₀ ϑ z (cp r.castSucc) hs =
        sepOptVal lam₀ ϑ z (cp r.succ) (Nat.le_trans hi.le hs) +
          sepBlockMinVal ϑ z (cp r.castSucc) hs ⟨cp r.succ, hi⟩ + (lam₀ : EReal)

theorem isChangepointPartition_def {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) (m : ℕ) (cp : Fin (m + 1) → ℕ) :
    IsChangepointPartition lam₀ ϑ z m cp =
      (cp 0 = n ∧ cp (Fin.last m) = 0 ∧
        ∀ r : Fin m, ∃ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
          sepOptVal lam₀ ϑ z (cp r.castSucc) hs =
            sepOptVal lam₀ ϑ z (cp r.succ) (Nat.le_trans hi.le hs) +
              sepBlockMinVal ϑ z (cp r.castSucc) hs ⟨cp r.succ, hi⟩ + (lam₀ : EReal)) := by rfl

@[grind =]
theorem isChangepointPartition_iff {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ} :
    IsChangepointPartition lam₀ ϑ z m cp ↔
      cp 0 = n ∧ cp (Fin.last m) = 0 ∧
        ∀ r : Fin m, ∃ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
          sepOptVal lam₀ ϑ z (cp r.castSucc) hs =
            sepOptVal lam₀ ϑ z (cp r.succ) (Nat.le_trans hi.le hs) +
              sepBlockMinVal ϑ z (cp r.castSucc) hs ⟨cp r.succ, hi⟩ + (lam₀ : EReal) := by rfl

private theorem antitone_of_succ_lt {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hstep : ∀ r : Fin m, cp r.succ < cp r.castSucc) : Antitone cp := by
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ b : Fin (m + 1), a ≤ b → b.1 = a.1 + d → cp b ≤ cp a := by
    intro d; induction d with
    | zero => intro b _ hd; exact (Fin.ext (by omega) : b = a) ▸ le_rfl
    | succ d ih =>
      intro b _ hd; let b' : Fin m := ⟨a.1 + d, by have := b.isLt; omega⟩
      exact ((Fin.ext (by dsimp [b']; omega) : b = b'.succ) ▸ (hstep b').le).trans
        (ih b'.castSucc (Fin.le_iff_val_le_val.2 (by dsimp [b']; omega)) rfl)
  exact hrec (b.1 - a.1) b hab (by have := Fin.le_iff_val_le_val.1 hab; omega)

/-- Along a changepoint partition, `cp (r + 1) < cp r` for every block index `r : Fin m`. -/
theorem IsChangepointPartition.succ_lt_castSucc {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) (r : Fin m) : cp r.succ < cp r.castSucc :=
  (hP.2.2 r).choose_spec.choose

/-- Changepoints are nonincreasing in the chain index: `a ≤ b → cp b ≤ cp a`. -/
theorem IsChangepointPartition.antitone {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) : Antitone cp :=
  antitone_of_succ_lt hP.succ_lt_castSucc

/-- Every changepoint in an optimal partition lies in `[0, n]`. -/
theorem IsChangepointPartition.le_n {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) (k : Fin (m + 1)) : cp k ≤ n :=
  hP.1 ▸ hP.antitone (Fin.zero_le k)

/-- Any optimal changepoint partition for `1 ≤ n` has at least one block (`1 ≤ m`). -/
theorem IsChangepointPartition.one_le_m {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) (hn : 1 ≤ n) : 1 ≤ m := by
  by_contra hm; have hm0 : m = 0 := by omega
  subst hm0; have h1 := hP.1; have h2 : cp 0 = 0 := by simpa [Fin.last] using hP.2.1
  omega

/-- Dynamic-programming equality for block `r : Fin m` of an optimal changepoint partition. -/
theorem IsChangepointPartition.rec_eq {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) (r : Fin m) :
    sepOptVal lam₀ ϑ z (cp r.castSucc) (hP.le_n r.castSucc) =
      sepOptVal lam₀ ϑ z (cp r.succ) (hP.le_n r.succ) +
        sepBlockMinVal ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
          ⟨cp r.succ, hP.succ_lt_castSucc r⟩ + (lam₀ : EReal) :=
  (hP.2.2 r).choose_spec.choose_spec

private theorem sepOptVal_congr {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hEq : s₁ = s₂) : sepOptVal lam₀ ϑ z s₁ hs₁ = sepOptVal lam₀ ϑ z s₂ hs₂ := by subst hEq; rfl

private theorem sepPrefixObj_congr {n : ℕ} (lam₀ : ℝ) (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hEq : s₁ = s₂) (x : EuclideanSpace ℝ (Fin n)) :
    sepPrefixObj lam₀ ϑ z s₁ hs₁ (prefixVec s₁ hs₁ x) =
      sepPrefixObj lam₀ ϑ z s₂ hs₂ (prefixVec s₂ hs₂ x) := by subst hEq; rfl

private theorem sepBlockMinVal_congr {n : ℕ} (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hs_eq : s₁ = s₂) {i₁ : Fin s₁} {i₂ : Fin s₂} (hi_eq : i₁.1 = i₂.1) :
    sepBlockMinVal ϑ z s₁ hs₁ i₁ = sepBlockMinVal ϑ z s₂ hs₂ i₂ := by
  subst hs_eq; have hi : i₁ = i₂ := Fin.ext hi_eq; subst hi; rfl

private theorem isMinOn_sepBlockObj_congr {n : ℕ} (ϑ : Fin n → ℝ → EReal)
    (z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hs_eq : s₁ = s₂) {i₁ : Fin s₁} {i₂ : Fin s₂} (hi_eq : i₁.1 = i₂.1) (α : ℝ) :
    IsMinOn (sepBlockObj ϑ z s₁ hs₁ i₁) Set.univ α ↔
      IsMinOn (sepBlockObj ϑ z s₂ hs₂ i₂) Set.univ α := by
  subst hs_eq; have hi : i₁ = i₂ := Fin.ext hi_eq; subst hi; rfl

/-- Final-block specialization of `Eq. (38)`: `H(cp (m - 1)) = Q(0, cp (m - 1))`. -/
theorem IsChangepointPartition.eq_sepBlockMinVal_of_last {n : ℕ} {lam₀ : ℝ}
    {ϑ : Fin n → ℝ → EReal} {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) {r : Fin m} (hr : r.1 + 1 = m) :
    sepOptVal lam₀ ϑ z (cp r.castSucc) (hP.le_n r.castSucc) =
      sepBlockMinVal ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
        ⟨0, Nat.zero_lt_of_lt (hP.succ_lt_castSucc r)⟩ := by
  have hcp0 : cp r.succ = 0 := (Fin.ext hr : r.succ = Fin.last m) ▸ hP.2.1
  have hOpt0 : sepOptVal lam₀ ϑ z (cp r.succ) (hP.le_n r.succ) = ((-lam₀ : ℝ) : EReal) :=
    (sepOptVal_congr lam₀ ϑ z _ (Nat.zero_le n) hcp0).trans (sepOptVal_zero lam₀ ϑ z)
  have hblk_eq := sepBlockMinVal_congr ϑ z (hP.le_n r.castSucc) (hP.le_n r.castSucc) rfl
    (i₁ := ⟨cp r.succ, hP.succ_lt_castSucc r⟩)
    (i₂ := ⟨0, Nat.zero_lt_of_lt (hP.succ_lt_castSucc r)⟩) hcp0
  rw [hP.rec_eq r, hOpt0, hblk_eq]
  set Q := sepBlockMinVal ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
    ⟨0, Nat.zero_lt_of_lt (hP.succ_lt_castSucc r)⟩
  rw [add_assoc, add_comm Q (lam₀ : EReal), ← add_assoc, ← EReal.coe_add, neg_add_cancel,
    EReal.coe_zero, zero_add]

/-- Every coordinate `j : Fin n` belongs to a unique interval `[cp r.succ, cp r.castSucc)`. -/
theorem IsChangepointPartition.existsUnique_block {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) (j : Fin n) :
    ∃! r : Fin m, cp r.succ ≤ j.1 ∧ j.1 < cp r.castSucc := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ j.1 < cp k
  have h0_mem : (0 : Fin (m + 1)) ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1.symm ▸ j.isLt⟩
  let kMax : Fin (m + 1) := S.max' ⟨0, h0_mem⟩
  have hkMax_lt_val : j.1 < cp kMax :=
    (Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0_mem⟩)).2
  have hkMax_lt_m : kMax.1 < m := by
    by_contra hge
    have hlast : kMax = Fin.last m := Fin.ext (by have := kMax.isLt; rw [Fin.val_last]; omega)
    rw [hlast, hP.2.1] at hkMax_lt_val; omega
  let r₀ : Fin m := ⟨kMax.1, hkMax_lt_m⟩
  have hr₀_cast : r₀.castSucc = kMax := Fin.ext rfl
  have hnot_succ : ¬ j.1 < cp r₀.succ := fun hlt ↦ by
    have hle_val : r₀.succ.1 ≤ kMax.1 := Fin.le_iff_val_le_val.1
      (Finset.le_max' S r₀.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
    change kMax.1 + 1 ≤ kMax.1 at hle_val; omega
  refine ⟨r₀, ⟨Nat.not_lt.1 hnot_succ, hr₀_cast ▸ hkMax_lt_val⟩, fun r ⟨hr1, hr2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hP.antitone (Fin.le_iff_val_le_val.2 (show r.succ.1 ≤ r₀.castSucc.1 from hlt))
    have : j.1 < cp r₀.castSucc := hr₀_cast ▸ hkMax_lt_val; omega
  · have := hP.antitone (Fin.le_iff_val_le_val.2 (show r₀.succ.1 ≤ r.castSucc.1 from hgt))
    have := Nat.not_lt.1 hnot_succ; omega

private theorem sepOptVal_eq_sum_aux {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} :
    ∀ (m : ℕ), 1 ≤ m → ∀ (cp : Fin (m + 1) → ℕ)
      (hle : ∀ k : Fin (m + 1), cp k ≤ n) (hlt : ∀ r : Fin m, cp r.succ < cp r.castSucc),
      cp (Fin.last m) = 0 →
      (∀ r : Fin m,
        sepOptVal lam₀ ϑ z (cp r.castSucc) (hle r.castSucc) =
          sepOptVal lam₀ ϑ z (cp r.succ) (hle r.succ) +
            sepBlockMinVal ϑ z (cp r.castSucc) (hle r.castSucc) ⟨cp r.succ, hlt r⟩ +
            (lam₀ : EReal)) →
      sepOptVal lam₀ ϑ z (cp 0) (hle 0) =
        (∑ r : Fin m,
          sepBlockMinVal ϑ z (cp r.castSucc) (hle r.castSucc) ⟨cp r.succ, hlt r⟩) +
          ((((m - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal) := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ cp hle hlt hlast hrec
    have hrec0 : sepOptVal lam₀ ϑ z (cp 0) (hle 0) =
        sepOptVal lam₀ ϑ z (cp (0 : Fin (m + 1)).succ) (hle (0 : Fin (m + 1)).succ) +
          sepBlockMinVal ϑ z (cp (0 : Fin (m + 1)).castSucc) (hle (0 : Fin (m + 1)).castSucc)
            ⟨cp (0 : Fin (m + 1)).succ, hlt 0⟩ + (lam₀ : EReal) := by
      simpa only [Fin.castSucc_zero] using hrec 0
    by_cases hm0 : m = 0
    · subst hm0
      have hOpt0 : sepOptVal lam₀ ϑ z (cp (0 : Fin 1).succ) (hle (0 : Fin 1).succ) =
          ((-lam₀ : ℝ) : EReal) :=
        (sepOptVal_congr lam₀ ϑ z _ (Nat.zero_le n) hlast).trans (sepOptVal_zero lam₀ ϑ z)
      rw [hrec0, hOpt0, Fin.sum_univ_one]
      set Q := sepBlockMinVal ϑ z (cp (0 : Fin 1).castSucc) (hle (0 : Fin 1).castSucc)
        ⟨cp (0 : Fin 1).succ, hlt 0⟩
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, EReal.coe_zero, add_zero]
      rw [add_assoc, add_comm Q (lam₀ : EReal), ← add_assoc, ← EReal.coe_add, neg_add_cancel,
        EReal.coe_zero, zero_add]
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1 (cp ∘ Fin.succ) (fun k ↦ hle k.succ) (fun r ↦ hlt r.succ) hlast
        (fun r ↦ hrec r.succ)
      have hcoe : ((((m - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal) + (lam₀ : EReal) =
          ((((m + 1 - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal) := by
        rw [← EReal.coe_add, Nat.add_sub_cancel, Nat.cast_sub hm1, Nat.cast_one]; congr 1; ring
      rw [hrec0, Fin.sum_univ_succ]
      have ih' : sepOptVal lam₀ ϑ z (cp (0 : Fin (m + 1)).succ) (hle (0 : Fin (m + 1)).succ) =
          (∑ r : Fin m, sepBlockMinVal ϑ z (cp r.succ.castSucc) (hle r.succ.castSucc)
            ⟨cp r.succ.succ, hlt r.succ⟩) + ((((m - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal) := hih
      rw [ih']
      set Q0 := sepBlockMinVal ϑ z (cp (0 : Fin (m + 1)).castSucc)
        (hle (0 : Fin (m + 1)).castSucc) ⟨cp (0 : Fin (m + 1)).succ, hlt 0⟩
      set S := ∑ r : Fin m, sepBlockMinVal ϑ z (cp r.succ.castSucc) (hle r.succ.castSucc)
        ⟨cp r.succ.succ, hlt r.succ⟩
      change (S + ((((m - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal)) + Q0 + (lam₀ : EReal) =
        Q0 + S + ((((m + 1 - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal)
      rw [← hcoe]; ac_rfl

/-- Telescoped optimal-value formula `H(n) = ∑ r, Q(cp (r+1), cp r) + (m - 1) λ₀` along any
optimal changepoint partition (`1 ≤ n`). -/
theorem sepOptVal_eq_sum_sepBlockMinVal {n : ℕ} {lam₀ : ℝ} {ϑ : Fin n → ℝ → EReal}
    {z : EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) :
    sepOptVal lam₀ ϑ z n le_rfl =
      (∑ r : Fin m,
        sepBlockMinVal ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
          ⟨cp r.succ, hP.succ_lt_castSucc r⟩) +
        ((((m - 1 : ℕ) : ℝ) * lam₀ : ℝ) : EReal) := by
  have h := sepOptVal_eq_sum_aux m (hP.one_le_m hn) cp hP.le_n
    hP.succ_lt_castSucc hP.2.1 hP.rec_eq
  rwa [sepOptVal_congr lam₀ ϑ z (hP.le_n 0) le_rfl hP.1] at h

private theorem sepPrefixObj_eq_sepOptVal_aux {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} {z : EuclideanSpace ℝ (Fin n)} :
    ∀ (m : ℕ), 1 ≤ m → ∀ (cp : Fin (m + 1) → ℕ)
      (hle : ∀ k : Fin (m + 1), cp k ≤ n) (hlt : ∀ r : Fin m, cp r.succ < cp r.castSucc),
      cp (Fin.last m) = 0 →
      (∀ r : Fin m,
        sepOptVal lam₀ ϑ z (cp r.castSucc) (hle r.castSucc) =
          sepOptVal lam₀ ϑ z (cp r.succ) (hle r.succ) +
            sepBlockMinVal ϑ z (cp r.castSucc) (hle r.castSucc) ⟨cp r.succ, hlt r⟩ +
            (lam₀ : EReal)) →
      ∀ (vStar : Fin m → ℝ),
      (∀ r : Fin m, IsMinOn (sepBlockObj ϑ z (cp r.castSucc) (hle r.castSucc)
        ⟨cp r.succ, hlt r⟩) Set.univ (vStar r)) →
      ∀ (xStar : EuclideanSpace ℝ (Fin n)),
      (∀ r : Fin m, ∀ j : Fin n, cp r.succ ≤ j.1 → j.1 < cp r.castSucc →
        xStar j = vStar r) →
      sepPrefixObj lam₀ ϑ z (cp 0) (hle 0) (prefixVec (cp 0) (hle 0) xStar) =
        sepOptVal lam₀ ϑ z (cp 0) (hle 0) := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ cp hle hlt hlast hrec vStar hvStar xStar hxStar
    have hlt0 : cp (0 : Fin (m + 1)).succ < cp 0 := by simpa only [Fin.castSucc_zero] using hlt 0
    have hpos0 : 1 ≤ cp 0 := by omega
    have hrec0 : sepOptVal lam₀ ϑ z (cp 0) (hle 0) =
        sepOptVal lam₀ ϑ z (cp (0 : Fin (m + 1)).succ) (hle (0 : Fin (m + 1)).succ) +
          sepBlockMinVal ϑ z (cp (0 : Fin (m + 1)).castSucc) (hle (0 : Fin (m + 1)).castSucc)
            ⟨cp (0 : Fin (m + 1)).succ, hlt 0⟩ + (lam₀ : EReal) := by
      simpa only [Fin.castSucc_zero] using hrec 0
    by_cases hm0 : m = 0
    · subst hm0; have hcp1 : cp (0 : Fin 1).succ = 0 := hlast
      have hones : prefixVec (cp 0) (hle 0) xStar = vStar 0 • onesVec (cp 0) := by
        ext j; rw [prefixVec_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
        exact hxStar 0 ⟨j.1, Nat.lt_of_lt_of_le j.isLt (hle 0)⟩ (by omega) j.isLt
      have hopt0 : sepOptVal lam₀ ϑ z 0 (Nat.zero_le n) =
          sepOptVal lam₀ ϑ z (cp (0 : Fin 1).succ) (hle (0 : Fin 1).succ) :=
        sepOptVal_congr lam₀ ϑ z _ _ hcp1.symm
      have hblk' : sepBlockObj ϑ z (cp 0) (hle 0) ⟨0, hpos0⟩ (vStar 0) =
          sepBlockMinVal ϑ z (cp (0 : Fin 1).castSucc) (hle (0 : Fin 1).castSucc)
            ⟨cp (0 : Fin 1).succ, hlt 0⟩ := by
        rw [← sepBlockMinVal_eq_of_isMinOn (hvStar 0)]
        rw [(Fin.ext hcp1.symm : (⟨0, hpos0⟩ : Fin (cp 0)) = ⟨cp (0 : Fin 1).succ, hlt0⟩)]; rfl
      rw [hones, sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero lam₀ ϑ z hpos0 (hle 0),
        sepChangepointObj_eq_add_sepBlockObj, hrec0, hblk', hopt0]
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1 (cp ∘ Fin.succ) (fun k ↦ hle k.succ) (fun r ↦ hlt r.succ) hlast
        (fun r ↦ hrec r.succ) (vStar ∘ Fin.succ) (fun r ↦ hvStar r.succ) xStar
        (fun r j hj1 hj2 ↦ hxStar r.succ j hj1 hj2)
      have hsucc_pos : 0 < cp (0 : Fin (m + 1)).succ := by
        let r1 : Fin (m + 1) := ⟨1, by omega⟩
        have hlt1 : cp r1.succ < cp (0 : Fin (m + 1)).succ := hlt r1
        have hle1 : cp (Fin.last (m + 1)) ≤ cp r1.succ := antitone_of_succ_lt hlt
          (Fin.le_iff_val_le_val.2 (by rw [Fin.val_last]; change 1 + 1 ≤ m + 1; omega))
        rw [hlast] at hle1; omega
      have hcat : prefixVec (cp 0) (hle 0) xStar =
          concatPrefix hlt0.le (prefixVec (cp (0 : Fin (m + 1)).succ) (hle _) xStar)
            (vStar 0 • onesVec (cp 0 - cp (0 : Fin (m + 1)).succ)) := by
        ext j; by_cases hj : j.1 < cp (0 : Fin (m + 1)).succ
        · rw [concatPrefix_apply_lt hlt0.le _ _ hj, prefixVec_apply, prefixVec_apply]
        · have hge : cp (0 : Fin (m + 1)).succ ≤ j.1 := Nat.not_lt.1 hj
          rw [concatPrefix_apply_ge hlt0.le _ _ hge, prefixVec_apply, PiLp.smul_apply,
            onesVec_apply, smul_eq_mul, mul_one]
          exact hxStar 0 ⟨j.1, Nat.lt_of_lt_of_le j.isLt (hle 0)⟩ hge j.isLt
      have hsplit := sepPrefixObj_concatPrefix_split lam₀ ϑ z (hle 0)
        (i := ⟨cp (0 : Fin (m + 1)).succ, hlt0⟩) hsucc_pos
        (prefixVec (cp (0 : Fin (m + 1)).succ) (hle _) xStar) (vStar 0)
      rw [← hcat] at hsplit
      have hblk0 : sepBlockObj ϑ z (cp 0) (hle 0) ⟨cp (0 : Fin (m + 1)).succ, hlt0⟩ (vStar 0) =
          sepBlockMinVal ϑ z (cp (0 : Fin (m + 1)).castSucc) (hle (0 : Fin (m + 1)).castSucc)
            ⟨cp (0 : Fin (m + 1)).succ, hlt 0⟩ := sepBlockMinVal_eq_of_isMinOn (hvStar 0)
      have hih' : sepPrefixObj lam₀ ϑ z (cp (0 : Fin (m + 1)).succ)
          (hle (0 : Fin (m + 1)).succ)
          (prefixVec (cp (0 : Fin (m + 1)).succ) (hle (0 : Fin (m + 1)).succ) xStar) =
          sepOptVal lam₀ ϑ z (cp (0 : Fin (m + 1)).succ) (hle (0 : Fin (m + 1)).succ) := hih
      have hle_opt : sepPrefixObj lam₀ ϑ z (cp 0) (hle 0) (prefixVec (cp 0) (hle 0) xStar) ≤
          sepOptVal lam₀ ϑ z (cp 0) (hle 0) := by
        rw [hsplit, hih', hblk0, hrec0]; refine add_le_add_right ?_ _
        split_ifs <;> simp [hlam₀]
      exact le_antisymm hle_opt (by rw [sepOptVal_of_pos _ _ _ hpos0]; exact iInf_le _ _)

/-- Assembling scalar block minimizers along any optimal changepoint partition yields a global
proximal point `xStar ∈ highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z`. -/
theorem mem_highOrderProxOp_of_changepointPartition {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    {z : EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp) {vStar : Fin m → ℝ}
    (hvStar : ∀ r : Fin m, IsMinOn (sepBlockObj ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
      ⟨cp r.succ, hP.succ_lt_castSucc r⟩) Set.univ (vStar r))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : ∀ r : Fin m, ∀ j : Fin n, cp r.succ ≤ j.1 → j.1 < cp r.castSucc →
      xStar j = vStar r) :
    xStar ∈ highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z := by
  have h0_eq := sepPrefixObj_eq_sepOptVal_aux hlam₀ m (hP.one_le_m hn) cp hP.le_n
    hP.succ_lt_castSucc hP.2.1 hP.rec_eq vStar hvStar xStar hxStar
  have hx_eq : sepPrefixObj lam₀ ϑ z n le_rfl xStar = sepOptVal lam₀ ϑ z n le_rfl := by
    rw [← prefixVec_self xStar, sepPrefixObj_congr lam₀ ϑ z le_rfl (hP.le_n 0) hP.1.symm, h0_eq,
      sepOptVal_congr lam₀ ϑ z (hP.le_n 0) le_rfl hP.1]
  obtain ⟨hbot, htop⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hϑ z n le_rfl
  have hmin : IsMinOn (highOrderProxObj (fusedSeparableReg lam₀ ϑ) 2 1 z) Set.univ xStar := by
    refine isMinOn_univ_iff.2 fun y ↦ ?_
    rw [← sepPrefixObj_eq_highOrderProxObj, ← sepPrefixObj_eq_highOrderProxObj, hx_eq,
      sepOptVal_of_pos _ _ _ hn le_rfl]; exact iInf_le _ y
  exact mem_highOrderProxOp_of_isMinOn
    (by rw [← sepPrefixObj_eq_highOrderProxObj, hx_eq]; exact hbot)
    (by rw [← sepPrefixObj_eq_highOrderProxObj, hx_eq]; exact htop) hmin

private theorem exists_partition_of_sepPrefixObj_eq {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ s : ℕ, ∀ hs : s ≤ n, ∀ y : EuclideanSpace ℝ (Fin s),
      (∀ _ : 1 ≤ s, sepPrefixObj lam₀ ϑ z s hs y = sepOptVal lam₀ ϑ z s hs) →
      ∃ (m : ℕ) (cp : Fin (m + 1) → ℕ) (α : Fin m → ℝ),
        cp 0 = s ∧ cp (Fin.last m) = 0 ∧
        ∀ r : Fin m, ∃ (hrs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
          sepOptVal lam₀ ϑ z (cp r.castSucc) hrs =
            sepOptVal lam₀ ϑ z (cp r.succ) (Nat.le_trans hi.le hrs) +
              sepBlockMinVal ϑ z (cp r.castSucc) hrs ⟨cp r.succ, hi⟩ + (lam₀ : EReal) ∧
          IsMinOn (sepBlockObj ϑ z (cp r.castSucc) hrs ⟨cp r.succ, hi⟩) Set.univ (α r) ∧
          ∀ j : Fin s, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → y j = α r := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs y hy_opt; by_cases hs0 : s = 0
    · subst hs0; exact ⟨0, fun _ ↦ 0, Fin.elim0, rfl, rfl, fun r ↦ r.elim0⟩
    · have hs1 : 1 ≤ s := by omega
      have hy_eq := hy_opt hs1
      obtain ⟨i, hy_cat, hy_jump⟩ := exists_last_const_run hs1 y
      let val : ℝ := y ⟨s - 1, by omega⟩
      have hi_n : i.1 ≤ n := Nat.le_trans i.isLt.le hs
      obtain ⟨hHi_bot, hHi_top⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hϑ z i.1 hi_n
      obtain ⟨hQi_bot, hQi_top⟩ := sepBlockMinVal_ne_bot_and_ne_top hϑ z hs i
      obtain ⟨α₀, _, _, hα₀_min⟩ := exists_isMin_sepBlockObj hϑ z hs i
      have hHs_le : sepOptVal lam₀ ϑ z s hs ≤
          sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockMinVal ϑ z s hs i + (lam₀ : EReal) := by
        rw [← sepBlockMinVal_eq_of_isMinOn hα₀_min, ← sepChangepointObj_eq_add_sepBlockObj,
          sepOptVal_eq_iInf_sepChangepointObj hlam₀ hϑ z hs1 hs]
        exact (iInf_le _ i).trans (iInf_le _ α₀)
      have hstep_data : sepOptVal lam₀ ϑ z s hs =
            sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockMinVal ϑ z s hs i + (lam₀ : EReal) ∧
          IsMinOn (sepBlockObj ϑ z s hs i) Set.univ val ∧
          (∀ _ : 1 ≤ i.1, sepPrefixObj lam₀ ϑ z i.1 hi_n (prefixVec i.1 i.isLt.le y) =
            sepOptVal lam₀ ϑ z i.1 hi_n) := by
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hs1⟩ := Fin.ext hi0
          have hy_ones : y = val • onesVec s :=
            hy_cat ▸ hi_eq ▸ concatPrefix_zero_smul_onesVec rfl _ val
          have hP_eq : sepOptVal lam₀ ϑ z s hs =
              sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockObj ϑ z s hs i val + (lam₀ : EReal) := by
            rw [← hy_eq, hy_ones,
              sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero lam₀ ϑ z hs1 hs,
              sepChangepointObj_eq_add_sepBlockObj,
              sepOptVal_congr lam₀ ϑ z (Nat.zero_le n) hi_n hi0.symm]
            congr 2; exact congrArg (sepBlockObj ϑ z s hs · val) hi_eq.symm
          have hle_blk : sepBlockMinVal ϑ z s hs i ≤ sepBlockObj ϑ z s hs i val := iInf_le _ val
          have hsum_eq := le_antisymm hHs_le (by rw [hP_eq]; gcongr)
          have hcancel : sepBlockMinVal ϑ z s hs i = sepBlockObj ϑ z s hs i val := by
            have h1 := hsum_eq.symm.trans hP_eq
            rw [← EReal.coe_toReal hHi_top hHi_bot, add_assoc, add_assoc] at h1
            exact (EReal.add_coe_eq_add_coe_iff lam₀).1 ((EReal.coe_add_eq_coe_add_iff _).1 h1)
          refine ⟨hsum_eq, isMinOn_univ_iff.2 fun α' ↦ ?_, fun h1 ↦ by omega⟩
          rw [← hcancel]; exact iInf_le _ α'
        · have hi_pos : 0 < i.1 := by omega
          have hne_prev : (prefixVec i.1 i.isLt.le y) ⟨i.1 - 1, by omega⟩ ≠ val := by
            simpa [val] using hy_jump hi_pos
          have hsplit := sepPrefixObj_concatPrefix_split lam₀ ϑ z hs hi_pos
            (prefixVec i.1 i.isLt.le y) val
          rw [← hy_cat, ite_eq_left_iff.2 (fun h ↦ False.elim (h hne_prev)), hy_eq] at hsplit
          have hv_ge : sepOptVal lam₀ ϑ z i.1 hi_n ≤
              sepPrefixObj lam₀ ϑ z i.1 hi_n (prefixVec i.1 i.isLt.le y) := by
            rw [sepOptVal_of_pos _ _ _ hi_pos]; exact iInf_le _ _
          have hq_ge : sepBlockMinVal ϑ z s hs i ≤ sepBlockObj ϑ z s hs i val := iInf_le _ val
          have hsum_eq := le_antisymm hHs_le (by rw [hsplit]; gcongr)
          have hab_eq : sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockMinVal ϑ z s hs i =
              sepPrefixObj lam₀ ϑ z i.1 hi_n (prefixVec i.1 i.isLt.le y) +
                sepBlockObj ϑ z s hs i val :=
            (EReal.add_coe_eq_add_coe_iff lam₀).1 (hsum_eq.symm.trans hsplit)
          have ha_eq : sepOptVal lam₀ ϑ z i.1 hi_n =
              sepPrefixObj lam₀ ϑ z i.1 hi_n (prefixVec i.1 i.isLt.le y) := by
            have hsq : sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockMinVal ϑ z s hs i =
                sepPrefixObj lam₀ ϑ z i.1 hi_n (prefixVec i.1 i.isLt.le y) +
                  sepBlockMinVal ϑ z s hs i := le_antisymm (by gcongr) (by rw [hab_eq]; gcongr)
            rw [← EReal.coe_toReal hQi_top hQi_bot] at hsq
            exact (EReal.add_coe_eq_add_coe_iff _).1 hsq
          have hb_eq : sepBlockMinVal ϑ z s hs i = sepBlockObj ϑ z s hs i val := by
            have hsq : sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockMinVal ϑ z s hs i =
                sepOptVal lam₀ ϑ z i.1 hi_n + sepBlockObj ϑ z s hs i val :=
              le_antisymm (by gcongr) (by rw [hab_eq, ← ha_eq])
            rw [← EReal.coe_toReal hHi_top hHi_bot] at hsq
            exact (EReal.coe_add_eq_coe_add_iff _).1 hsq
          refine ⟨hsum_eq, isMinOn_univ_iff.2 fun α' ↦ ?_, fun _ ↦ ha_eq.symm⟩
          rw [← hb_eq]; exact iInf_le _ α'
      obtain ⟨hrec_eq, hmin_blk, hprev_opt⟩ := hstep_data
      obtain ⟨m', cp', α', hcp'0, hcp'last, hstep'⟩ :=
        ih i.1 i.isLt hi_n (prefixVec i.1 i.isLt.le y) hprev_opt
      let cp : Fin (m' + 2) → ℕ := Fin.cases (motive := fun _ ↦ ℕ) s cp'
      let α : Fin (m' + 1) → ℝ := Fin.cases (motive := fun _ ↦ ℝ) val α'
      refine ⟨m' + 1, cp, α, rfl, by simpa [cp, Fin.last] using hcp'last, fun r ↦ ?_⟩
      refine Fin.cases (motive := fun r ↦
          ∃ (hrs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
            sepOptVal lam₀ ϑ z (cp r.castSucc) hrs =
              sepOptVal lam₀ ϑ z (cp r.succ) (Nat.le_trans hi.le hrs) +
                sepBlockMinVal ϑ z (cp r.castSucc) hrs ⟨cp r.succ, hi⟩ + (lam₀ : EReal) ∧
            IsMinOn (sepBlockObj ϑ z (cp r.castSucc) hrs ⟨cp r.succ, hi⟩) Set.univ (α r) ∧
            ∀ j : Fin s, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → y j = α r) ?_ (fun r' ↦ ?_) r
      · have hcp0_val : cp (0 : Fin (m' + 1)).castSucc = s := rfl
        have hsucc0 : cp (0 : Fin (m' + 1)).succ = i.1 := hcp'0
        refine ⟨hcp0_val.symm ▸ hs, by rw [hcp0_val, hsucc0]; exact i.isLt, ?_, ?_,
            fun j hj1 _ ↦ ?_⟩
        · rw [sepOptVal_congr lam₀ ϑ z _ hs hcp0_val, sepOptVal_congr lam₀ ϑ z _ hi_n hsucc0,
            sepBlockMinVal_congr ϑ z _ hs hcp0_val hsucc0, hrec_eq]
        · rw [(rfl : α 0 = val), isMinOn_sepBlockObj_congr ϑ z _ hs hcp0_val hsucc0]
          exact hmin_blk
        · rw [hy_cat, concatPrefix_apply_ge i.isLt.le _ _ (hsucc0 ▸ hj1), PiLp.smul_apply,
            onesVec_apply, smul_eq_mul, mul_one]; rfl
      · obtain ⟨hrs', hi', hrec', hmin', hj'⟩ := hstep' r'
        have hle_i : cp' r'.castSucc ≤ i.1 :=
          hcp'0 ▸ (antitone_of_succ_lt fun b ↦ (hstep' b).2.1) (Fin.zero_le r'.castSucc)
        exact ⟨hrs', hi', hrec', hmin', fun j hj1 hj2 ↦
          hj' ⟨j.1, Nat.lt_of_lt_of_le hj2 hle_i⟩ hj1 hj2⟩

/-- Existence of an optimal changepoint partition for any `z ∈ ℝⁿ` (`1 ≤ n`) under `0 ≤ lam₀`
and block scalar proximal accessibility (`Eq. (38)`). -/
theorem exists_changepointPartition {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    (z : EuclideanSpace ℝ (Fin n)) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (cp : Fin (m + 1) → ℕ), IsChangepointPartition lam₀ ϑ z m cp := by
  obtain ⟨_, _, ⟨yStar, _, hyStar⟩, _⟩ :=
    exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀ hϑ z hn le_rfl
  obtain ⟨m, cp, _, h0, hlast, hstep⟩ :=
    exists_partition_of_sepPrefixObj_eq hlam₀ hϑ z n le_rfl yStar (fun _ ↦ hyStar)
  exact ⟨m, cp, h0, hlast, fun r ↦ ⟨(hstep r).1, (hstep r).2.1, (hstep r).2.2.1⟩⟩

/-- For `0 < lam₀`, uniqueness of the optimal changepoint partition and of each block minimizer
implies that `highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z` is a subsingleton. -/
theorem subsingleton_highOrderProxOp_of_unique_partition {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    {z : EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp)
    (huniq_cp : ∀ (m' : ℕ) (cp' : Fin (m' + 1) → ℕ), IsChangepointPartition lam₀ ϑ z m' cp' →
        ∃ hm : m' = m, ∀ k : Fin (m' + 1), cp' k = cp ⟨k.1, by omega⟩)
    (huniq_blk : ∀ r : Fin m, {α : ℝ | IsMinOn (sepBlockObj ϑ z (cp r.castSucc)
        (hP.le_n r.castSucc) ⟨cp r.succ, hP.succ_lt_castSucc r⟩) Set.univ α}.Subsingleton) :
    (highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z).Subsingleton := by
  have extract : ∀ x ∈ highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z,
      ∀ r : Fin m, ∃ α_r : ℝ, IsMinOn (sepBlockObj ϑ z (cp r.castSucc) (hP.le_n r.castSucc)
          ⟨cp r.succ, hP.succ_lt_castSucc r⟩) Set.univ α_r ∧
        ∀ j : Fin n, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → x j = α_r := by
    intro x hx r; have hmin_x := isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx
    have hx_opt : sepPrefixObj lam₀ ϑ z n le_rfl x = sepOptVal lam₀ ϑ z n le_rfl := by
      rw [sepOptVal_of_pos _ _ _ hn le_rfl]; refine le_antisymm (le_iInf fun w ↦ ?_) (iInf_le _ x)
      rw [sepPrefixObj_eq_highOrderProxObj, sepPrefixObj_eq_highOrderProxObj]
      exact isMinOn_univ_iff.1 hmin_x w
    obtain ⟨m', cp', α', h0', hlast', hstep'⟩ :=
      exists_partition_of_sepPrefixObj_eq hlam₀.le hϑ z n le_rfl x (fun _ ↦ hx_opt)
    obtain ⟨hm_eq, hcp_eq⟩ := huniq_cp m' cp'
      ⟨h0', hlast', fun r' ↦ ⟨(hstep' r').1, (hstep' r').2.1, (hstep' r').2.2.1⟩⟩
    subst hm_eq; obtain ⟨hrs', _, _, hmin', hj'⟩ := hstep' r
    exact ⟨α' r, (isMinOn_sepBlockObj_congr ϑ z hrs' (hP.le_n r.castSucc) (hcp_eq r.castSucc)
      (hcp_eq r.succ) (α' r)).1 hmin',
      fun j hj1 hj2 ↦ hj' j ((hcp_eq r.succ) ▸ hj1) ((hcp_eq r.castSucc) ▸ hj2)⟩
  intro x₁ hx₁ x₂ hx₂; ext j; obtain ⟨r, ⟨hj1, hj2⟩, _⟩ := hP.existsUnique_block j
  obtain ⟨α₁, hmin₁, hx₁_eq⟩ := extract x₁ hx₁ r
  obtain ⟨α₂, hmin₂, hx₂_eq⟩ := extract x₂ hx₂ r
  rw [hx₁_eq j hj1 hj2, hx₂_eq j hj1 hj2, huniq_blk r hmin₁ hmin₂]

/-- Under the uniqueness hypotheses of `subsingleton_highOrderProxOp_of_unique_partition`, the
proximal mapping `highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z` is a singleton `{xStar}`. -/
theorem highOrderProxOp_eq_singleton_of_unique_partition {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ϑ : Fin n → ℝ → EReal} (hϑ : IsSeparableBlockProxAccessible ϑ)
    {z : EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ}
    (hP : IsChangepointPartition lam₀ ϑ z m cp)
    (huniq_cp : ∀ (m' : ℕ) (cp' : Fin (m' + 1) → ℕ), IsChangepointPartition lam₀ ϑ z m' cp' →
        ∃ hm : m' = m, ∀ k : Fin (m' + 1), cp' k = cp ⟨k.1, by omega⟩)
    (huniq_blk : ∀ r : Fin m, {α : ℝ | IsMinOn (sepBlockObj ϑ z (cp r.castSucc)
        (hP.le_n r.castSucc) ⟨cp r.succ, hP.succ_lt_castSucc r⟩) Set.univ α}.Subsingleton) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z = {xStar} := by
  classical
  have hblk_ex : ∀ r : Fin m, ∃ α_r : ℝ, IsMinOn (sepBlockObj ϑ z (cp r.castSucc)
      (hP.le_n r.castSucc) ⟨cp r.succ, hP.succ_lt_castSucc r⟩) Set.univ α_r := fun r ↦ by
    obtain ⟨α_r, _, _, hmin⟩ :=
      exists_isMin_sepBlockObj hϑ z (hP.le_n r.castSucc) ⟨cp r.succ, hP.succ_lt_castSucc r⟩
    exact ⟨α_r, hmin⟩
  choose vStar hvStar using hblk_ex
  let xStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ vStar (hP.existsUnique_block j).exists.choose
  have hxStar_mem : xStar ∈ highOrderProxOp (fusedSeparableReg lam₀ ϑ) 2 1 z :=
    mem_highOrderProxOp_of_changepointPartition hlam₀.le hϑ hn hP hvStar fun r j hj1 hj2 ↦
      congrArg vStar ((hP.existsUnique_block j).unique
        (hP.existsUnique_block j).exists.choose_spec ⟨hj1, hj2⟩)
  exact ⟨xStar, (subsingleton_highOrderProxOp_of_unique_partition hlam₀ hϑ hn hP huniq_cp
    huniq_blk).eq_singleton_of_mem hxStar_mem⟩

end SeparableChangepointPartition

end Papers.arxiv_2509_05765

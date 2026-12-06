module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye, Yisheng Song, "Positive Definiteness
   of $4$th Order $3$-Dimensional Symmetric Tensors with entries $-1$, $0$, $1$",
   arXiv:2503.03127 (v1), https://arxiv.org/abs/2503.03127v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.JuryInners
public import PaperLib.Algebra.Polynomial.MonicQuarticPositivity
public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import PaperLib.LinearAlgebra.StructuredTensor.Quartic

/-!
# Preliminaries for 4th-Order 3-Dimensional Symmetric `{-1, 0, 1}` Tensors

Formalization of Section 2 (`\label{def1}` as `def1_psd` and `def1_pd`, Lemmas
`\label{lem:21}`–`\label{lem:26}` including `lem2_1`, `lem2_2_psd`, `lem2_2_pd`, `lem2_3_psd`,
`lem2_3_pd`, `lem2_4_psd`, `lem2_4_pd`, `lem2_5`, and `lem2_6`, and `\eqref{4-2homo}` as
`eq_4_2homo`) and the opening necessary conditions (`\eqref{eq:2}` as `eq2` and `\eqref{eq:3}` as
`eq3`) of Li Ye and Yisheng Song (`arXiv:2503.03127v1`), together with symmetry, permutation,
sign-flip, and positivity-verification tools over canonical `PaperLib` cubic tensors.
-/

@[expose] public section

namespace Papers.arxiv_2503_03127

open CubicTensor

/-! ### Private arithmetic and sign helpers -/

private lemma prod_signVec :
    ∀ {k : ℕ} (f : Fin k → ℝ), (∀ a : Fin k, f a = -1 ∨ f a = 1) →
      (∏ a : Fin k, f a) = -1 ∨ (∏ a : Fin k, f a) = 1
  | 0, _, _ => Or.inr (by simp)
  | _ + 1, f, hf => by
    rw [Fin.prod_univ_succ]
    rcases hf 0 with h0 | h0 <;>
      rcases prod_signVec (fun a ↦ f a.succ) (fun a ↦ hf a.succ) with h1 | h1
    · exact Or.inr (by norm_num [h0, h1])
    · exact Or.inl (by norm_num [h0, h1])
    · exact Or.inl (by norm_num [h0, h1])
    · exact Or.inr (by norm_num [h0, h1])

private lemma pow_even_eq_one_of_sq_eq_one {m : ℕ} (hm : Even m) {a : ℝ} (ha : a ^ 2 = 1) :
    a ^ m = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [← two_mul, pow_mul, ha, one_pow]

/-! ### Sets `E_{m,n}` and `\hat{E}_{m,n}` and structural invariance -/

section EntrySets

variable {m n : ℕ}

/-- The set `\mathcal{E}_{m,n}` of `m`th-order `n`-dimensional symmetric tensors whose entries
all lie in `{-1, 0, 1}`. -/
def InSetE (T : CubicTensor m n ℝ) : Prop :=
  T.IsSymmetric ∧ ∀ idx : Fin m → Fin n, T idx = -1 ∨ T idx = 0 ∨ T idx = 1

theorem inSetE_def (T : CubicTensor m n ℝ) :
    InSetE T = (T.IsSymmetric ∧ ∀ idx : Fin m → Fin n, T idx = -1 ∨ T idx = 0 ∨ T idx = 1) :=
  rfl

@[simp]
theorem inSetE_iff (T : CubicTensor m n ℝ) :
    InSetE T ↔ T.IsSymmetric ∧ ∀ idx : Fin m → Fin n, T idx = -1 ∨ T idx = 0 ∨ T idx = 1 :=
  Iff.rfl

/-- A tensor in `InSetE` is symmetric. -/
theorem InSetE.isSymmetric {T : CubicTensor m n ℝ} (hT : InSetE T) : T.IsSymmetric := hT.1

/-- Every entry of `T ∈ \mathcal{E}_{m,n}` lies in `{-1, 0, 1}`. -/
theorem InSetE.entry_mem {T : CubicTensor m n ℝ} (hT : InSetE T) (idx : Fin m → Fin n) :
    T idx = -1 ∨ T idx = 0 ∨ T idx = 1 := hT.2 idx

/-- Every entry of `T ∈ \mathcal{E}_{m,n}` satisfies `|T idx| ≤ 1`. -/
theorem InSetE.abs_le_one {T : CubicTensor m n ℝ} (hT : InSetE T) (idx : Fin m → Fin n) :
    |T idx| ≤ 1 := by
  rcases hT.2 idx with h | h | h <;> norm_num [h]

/-- If an entry of `T ∈ \mathcal{E}_{m,n}` is nonzero, it is `-1` or `1`. -/
theorem InSetE.eq_neg_one_or_one_of_ne_zero {T : CubicTensor m n ℝ} (hT : InSetE T)
    {idx : Fin m → Fin n} (hne : T idx ≠ 0) : T idx = -1 ∨ T idx = 1 := by
  rcases hT.2 idx with h | h | h
  · exact Or.inl h
  · exact absurd h hne
  · exact Or.inr h

/-- If an entry of `T ∈ \mathcal{E}_{m,n}` is nonzero, its square is `1`. -/
theorem InSetE.sq_eq_one_of_ne_zero {T : CubicTensor m n ℝ} (hT : InSetE T)
    {idx : Fin m → Fin n} (hne : T idx ≠ 0) : T idx ^ 2 = 1 := by
  rcases hT.eq_neg_one_or_one_of_ne_zero hne with h | h <;> norm_num [h]

/-- The set `\widehat{\mathcal{E}}_{m,n} ⊂ \mathcal{E}_{m,n}` of symmetric `{-1, 0, 1}` tensors
whose diagonal entries are all `1`. -/
def InHatSetE (T : CubicTensor m n ℝ) : Prop :=
  InSetE T ∧ ∀ i : Fin n, T (fun _ ↦ i) = 1

theorem inHatSetE_def (T : CubicTensor m n ℝ) :
    InHatSetE T = (InSetE T ∧ ∀ i : Fin n, T (fun _ ↦ i) = 1) := rfl

@[simp]
theorem inHatSetE_iff (T : CubicTensor m n ℝ) :
    InHatSetE T ↔ InSetE T ∧ ∀ i : Fin n, T (fun _ ↦ i) = 1 := Iff.rfl

/-- Inclusion `\widehat{\mathcal{E}}_{m,n} ⊂ \mathcal{E}_{m,n}`. -/
theorem InHatSetE.inSetE {T : CubicTensor m n ℝ} (hT : InHatSetE T) : InSetE T := hT.1

/-- Symmetry of tensors in `\widehat{\mathcal{E}}_{m,n}`. -/
theorem InHatSetE.isSymmetric {T : CubicTensor m n ℝ} (hT : InHatSetE T) : T.IsSymmetric :=
  hT.1.isSymmetric

/-- Every diagonal entry of `T ∈ \widehat{\mathcal{E}}_{m,n}` equals `1`. -/
theorem InHatSetE.diag_eq_one {T : CubicTensor m n ℝ} (hT : InHatSetE T) (i : Fin n) :
    T (fun _ ↦ i) = 1 := hT.2 i

/-- Every entry of `T ∈ \widehat{\mathcal{E}}_{m,n}` lies in `{-1, 0, 1}`. -/
theorem InHatSetE.entry_mem {T : CubicTensor m n ℝ} (hT : InHatSetE T) (idx : Fin m → Fin n) :
    T idx = -1 ∨ T idx = 0 ∨ T idx = 1 := hT.1.entry_mem idx

/-- Every coordinate subtensor of `T ∈ \mathcal{E}_{m,n}` lies in `\mathcal{E}_{m,k}`. -/
theorem InSetE.subtensor {k : ℕ} {T : CubicTensor m n ℝ} (hT : InSetE T) (f : Fin k → Fin n) :
    InSetE (T.subtensor f) :=
  ⟨hT.isSymmetric.subtensor f, fun idx ↦ hT.entry_mem (f ∘ idx)⟩

/-- Every `2`-dimensional subtensor of `T ∈ \mathcal{E}_{m,n}` lies in `\mathcal{E}_{m,2}`. -/
theorem InSetE.subtensor₂ {T : CubicTensor m n ℝ} (hT : InSetE T) (i j : Fin n) :
    InSetE (T.subtensor₂ i j) := hT.subtensor ![i, j]

/-- Every `2`-dimensional subtensor of `T ∈ \widehat{\mathcal{E}}_{m,n}` lies in
`\widehat{\mathcal{E}}_{m,2}`. -/
theorem InHatSetE.subtensor₂ {T : CubicTensor m n ℝ} (hT : InHatSetE T) (i j : Fin n) :
    InHatSetE (T.subtensor₂ i j) := by
  refine ⟨hT.inSetE.subtensor₂ i j, fun a ↦ ?_⟩
  rw [subtensor₂_apply, show (![i, j] ∘ fun _ : Fin m ↦ a) = (fun _ ↦ ![i, j] a) from rfl]
  exact hT.diag_eq_one _

/-- Reindexing by a coordinate permutation preserves `InSetE`. -/
theorem InSetE.reindex {T : CubicTensor m n ℝ} (hT : InSetE T) (σ : Equiv.Perm (Fin n)) :
    InSetE (T.reindex σ) :=
  ⟨hT.isSymmetric.reindex σ, fun idx ↦ hT.entry_mem (σ ∘ idx)⟩

/-- Reindexing by a coordinate permutation preserves `InHatSetE`. -/
theorem InHatSetE.reindex {T : CubicTensor m n ℝ} (hT : InHatSetE T) (σ : Equiv.Perm (Fin n)) :
    InHatSetE (T.reindex σ) := by
  refine ⟨hT.inSetE.reindex σ, fun i ↦ ?_⟩
  rw [reindex_apply, show (σ ∘ fun _ : Fin m ↦ i) = (fun _ ↦ σ i) from rfl]
  exact hT.diag_eq_one (σ i)

/-- A sign vector has every entry in `{-1, 1}`. -/
def IsSignVec (s : Fin n → ℝ) : Prop := ∀ i : Fin n, s i = -1 ∨ s i = 1

theorem isSignVec_def (s : Fin n → ℝ) : IsSignVec s = (∀ i : Fin n, s i = -1 ∨ s i = 1) := rfl

@[simp]
theorem isSignVec_iff (s : Fin n → ℝ) : IsSignVec s ↔ ∀ i : Fin n, s i = -1 ∨ s i = 1 := Iff.rfl

/-- Every entry of a sign vector is nonzero. -/
theorem IsSignVec.ne_zero {s : Fin n → ℝ} (hs : IsSignVec s) (i : Fin n) : s i ≠ 0 := by
  rcases hs i with h | h <;> norm_num [h]

/-- Every entry of a sign vector squares to `1`. -/
theorem IsSignVec.sq_eq_one {s : Fin n → ℝ} (hs : IsSignVec s) (i : Fin n) : s i ^ 2 = 1 := by
  rcases hs i with h | h <;> norm_num [h]

/-- Sign-flipping by a sign vector preserves `InSetE`. -/
theorem InSetE.signFlip {T : CubicTensor m n ℝ} (hT : InSetE T) {s : Fin n → ℝ}
    (hs : IsSignVec s) : InSetE (T.signFlip s) := by
  refine ⟨hT.isSymmetric.signFlip s, fun idx ↦ ?_⟩
  rw [signFlip_apply]
  rcases prod_signVec (fun k ↦ s (idx k)) (fun k ↦ hs (idx k)) with hp | hp <;>
    rcases hT.entry_mem idx with h | h | h
  · exact Or.inr (Or.inr (by norm_num [h, hp]))
  · exact Or.inr (Or.inl (by norm_num [h, hp]))
  · exact Or.inl (by norm_num [h, hp])
  · exact Or.inl (by norm_num [h, hp])
  · exact Or.inr (Or.inl (by norm_num [h, hp]))
  · exact Or.inr (Or.inr (by norm_num [h, hp]))

/-- Sign-flipping by a sign vector preserves `InHatSetE` in even orders. -/
theorem InHatSetE.signFlip (hm : Even m) {T : CubicTensor m n ℝ} (hT : InHatSetE T)
    {s : Fin n → ℝ} (hs : IsSignVec s) : InHatSetE (T.signFlip s) := by
  refine ⟨hT.inSetE.signFlip hs, fun i ↦ ?_⟩
  rw [signFlip_apply, hT.diag_eq_one i, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_even_eq_one_of_sq_eq_one hm (hs.sq_eq_one i), one_mul]

/-- Nonzero sign-flip preserves and reflects positive semidefiniteness. -/
theorem isPosSemidef_signFlip_iff_of_isSignVec (T : CubicTensor m n ℝ) {s : Fin n → ℝ}
    (hs : IsSignVec s) : (T.signFlip s).IsPosSemidef ↔ T.IsPosSemidef :=
  CubicTensor.isPosSemidef_signFlip_iff hs.ne_zero

/-- Nonzero sign-flip preserves and reflects positive definiteness. -/
theorem isPosDef_signFlip_iff_of_isSignVec (T : CubicTensor m n ℝ) {s : Fin n → ℝ}
    (hs : IsSignVec s) : (T.signFlip s).IsPosDef ↔ T.IsPosDef :=
  CubicTensor.isPosDef_signFlip_iff hs.ne_zero

end EntrySets

/-! ### 4-mode symmetry, `Fin 3` permutation, and evaluation helpers -/

section FourModeSymmetry

variable {n : ℕ} {R : Type*}

private lemma symm_perm_four {T : CubicTensor 4 n R} (hT : T.IsSymmetric)
    (idx jdx : Fin 4 → Fin n) (π : Equiv.Perm (Fin 4)) (h : idx ∘ π = jdx) : T jdx = T idx := by
  rw [← h]; exact hT π idx

/-- Constant 4-index entry equals diagonal evaluation. -/
theorem diag_eq_apply_const (T : CubicTensor 4 n R) (i : Fin n) :
    T ![i, i, i, i] = T (fun _ ↦ i) :=
  congrArg T (funext fun k ↦ by fin_cases k <;> rfl)

/-- Symmetry `t_{jjii} = t_{iijj}` for symmetric 4th-order tensors. -/
theorem symm_iijj {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j : Fin n) :
    T ![j, j, i, i] = T ![i, i, j, j] :=
  symm_perm_four hT ![i, i, j, j] ![j, j, i, i]
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
    (funext fun k ↦ by fin_cases k <;> rfl)

/-- Symmetry `t_{ijjj} = t_{jjji}` for symmetric 4th-order tensors. -/
theorem symm_ijjj {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j : Fin n) :
    T ![i, j, j, j] = T ![j, j, j, i] :=
  symm_perm_four hT ![j, j, j, i] ![i, j, j, j] (Equiv.swap (0 : Fin 4) 3)
    (funext fun k ↦ by fin_cases k <;> rfl)

/-- Symmetry `t_{iikj} = t_{iijk}` for symmetric 4th-order tensors. -/
theorem symm_iijk {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j k : Fin n) :
    T ![i, i, k, j] = T ![i, i, j, k] :=
  symm_perm_four hT ![i, i, j, k] ![i, i, k, j] (Equiv.swap (2 : Fin 4) 3)
    (funext fun a ↦ by fin_cases a <;> rfl)

/-- Symmetry `t_{jjik} = t_{ijjk}` for symmetric 4th-order tensors. -/
theorem symm_ijjk {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j k : Fin n) :
    T ![j, j, i, k] = T ![i, j, j, k] :=
  symm_perm_four hT ![i, j, j, k] ![j, j, i, k] (Equiv.swap (0 : Fin 4) 2)
    (funext fun a ↦ by fin_cases a <;> rfl)

/-- Symmetry `t_{kkij} = t_{ijkk}` for symmetric 4th-order tensors. -/
theorem symm_ijkk {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j k : Fin n) :
    T ![k, k, i, j] = T ![i, j, k, k] :=
  symm_perm_four hT ![i, j, k, k] ![k, k, i, j]
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)
    (funext fun a ↦ by fin_cases a <;> rfl)

/-- Symmetry `t_{ikjj} = t_{ijjk}` for symmetric 4th-order tensors. -/
theorem symm_ikjj {T : CubicTensor 4 n R} (hT : T.IsSymmetric) (i j k : Fin n) :
    T ![i, k, j, j] = T ![i, j, j, k] :=
  symm_perm_four hT ![i, j, j, k] ![i, k, j, j] (Equiv.swap (1 : Fin 4) 3)
    (funext fun a ↦ by fin_cases a <;> rfl)

/-- Reindexing an explicit 4-tuple of indices. -/
theorem reindex_four_apply (T : CubicTensor 4 n R) (σ : Equiv.Perm (Fin n)) (a b c d : Fin n) :
    T.reindex σ ![a, b, c, d] = T ![σ a, σ b, σ c, σ d] := by
  rw [reindex_apply]
  congr 1; funext k; fin_cases k <;> rfl

/-- Sign-flipping an explicit 4-tuple of indices. -/
theorem signFlip_four_apply (T : CubicTensor 4 n ℝ) (s : Fin n → ℝ) (a b c d : Fin n) :
    T.signFlip s ![a, b, c, d] = T ![a, b, c, d] * (s a * s b * s c * s d) := by
  rw [signFlip_apply, Fin.prod_univ_four]
  simp [mul_assoc]

/-- Coordinate permutation on `Fin 3` mapping `0 ↦ i`, `1 ↦ j`, `2 ↦ k` for distinct `i, j, k`. -/
def permFin3 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Equiv.Perm (Fin 3) where
  toFun := ![i, j, k]
  invFun a := if a = i then 0 else if a = j then 1 else 2
  left_inv a := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> simp_all
  right_inv a := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> simp_all

@[simp]
theorem permFin3_zero (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    permFin3 i j k hij hjk hik 0 = i := rfl

@[simp]
theorem permFin3_one (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    permFin3 i j k hij hjk hik 1 = j := rfl

@[simp]
theorem permFin3_two (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    permFin3 i j k hij hjk hik 2 = k := rfl

/-- Constructive sign vector on `Fin 3` with entries `s₀, s₁, s₂ ∈ {-1, 1}`. -/
theorem isSignVec_vec3 {s₀ s₁ s₂ : ℝ} (h₀ : s₀ = -1 ∨ s₀ = 1) (h₁ : s₁ = -1 ∨ s₁ = 1)
    (h₂ : s₂ = -1 ∨ s₂ = 1) : IsSignVec ![s₀, s₁, s₂] := by
  intro a; fin_cases a <;> assumption

end FourModeSymmetry

/-! ### Paper Preliminaries (`def1`, `lem:21`--`lem:26`, `eq:2`--`eq:3`) -/

section PaperPreliminaries

/-- Definition `\label{def1}`(a): an even-order symmetric tensor is positive semidefinite iff
`0 ≤ T.homogForm x` for all `x`. -/
theorem def1_psd {m n : ℕ} (T : CubicTensor m n ℝ) :
    T.IsPosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ T.homogForm x :=
  CubicTensor.isPosSemidef_iff T

/-- Definition `\label{def1}`(b): an even-order symmetric tensor is positive definite iff
`0 < T.homogForm x` for all `x ≠ 0`. -/
theorem def1_pd {m n : ℕ} (T : CubicTensor m n ℝ) :
    T.IsPosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < T.homogForm x :=
  CubicTensor.isPosDef_iff T

/-- Lemma `\label{lem:21}`: for `0 < n`, a 4th-order tensor `T : CubicTensor 4 n ℝ` is positive
definite iff `T x^4 = 0 ⇒ x = 0` and there exists `y ≠ 0` with `T y^4 > 0`
(generalizing `\mathcal{S}_{4,n}`). -/
theorem lem2_1 {n : ℕ} (hn : 0 < n) {T : CubicTensor 4 n ℝ} :
    T.IsPosDef ↔
      (∀ x : Fin n → ℝ, T.homogForm x = 0 → x = 0) ∧
        ∃ y : Fin n → ℝ, y ≠ 0 ∧ 0 < T.homogForm y := by
  rw [CubicTensor.isPosDef_iff_eq_zero_of_homogForm_eq_zero_and_exists_pos
    (by decide : Even 4) (by decide : 0 < 4) hn T]
  refine ⟨fun ⟨hz, y, hy⟩ ↦ ⟨hz, y, fun e ↦ ?_, hy⟩, fun ⟨hz, y, _, hy⟩ ↦ ⟨hz, y, hy⟩⟩
  subst e
  rw [homogForm_zero (by decide : 0 < 4) T] at hy
  exact lt_irrefl 0 hy

/-- Equation `\eqref{4-2homo}`: expansion of `T x^4` for `T ∈ \mathcal{S}_{4,2}`. -/
theorem eq_4_2homo {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (x : Fin 2 → ℝ) :
    T.homogForm x =
      T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        T ![1, 1, 1, 1] * x 1 ^ 4 :=
  CubicTensor.homogForm_four_two hT x

/-- Lemma `\label{lem:22}`(i): positive semidefiniteness criterion for `T ∈ \mathcal{S}_{4,2}`
with `|t_{ijkl}| ≤ 1` and `t_{1111} = t_{2222} = 1`. -/
theorem lem2_2_psd {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| ≤ 1) :
    T.IsPosSemidef ↔
      -1 / 3 ≤ T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] ≤ 1 ∧
        (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * T ![0, 0, 1, 1] + 2 ∧
        27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
          T ![0, 0, 1, 1] ^ 3 - T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 ≤
          (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3 :=
  CubicTensor.isPosSemidef_four_two_iff_of_abs_le_one hT h0 h1 habs

/-- Lemma `\label{lem:22}`(ii): positive definiteness criterion for `T ∈ \mathcal{S}_{4,2}`
with `|t_{ijkl}| ≤ 1` and `t_{1111} = t_{2222} = 1`. -/
theorem lem2_2_pd {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| ≤ 1) :
    T.IsPosDef ↔
      (1 / 3 ≤ T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] < 1 ∧
        2 * T ![0, 0, 0, 1] ^ 2 + 1 = 3 * T ![0, 0, 1, 1] ∧
        T ![0, 0, 0, 1] = T ![0, 1, 1, 1]) ∨
      (-1 / 3 < T ![0, 0, 1, 1] ∧ T ![0, 0, 1, 1] ≤ 1 ∧
        (T ![0, 0, 0, 1] - T ![0, 1, 1, 1]) ^ 2 ≤ 6 * T ![0, 0, 1, 1] + 2 ∧
        27 * (T ![0, 0, 1, 1] + 2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
          T ![0, 0, 1, 1] ^ 3 - T ![0, 1, 1, 1] ^ 2 - T ![0, 0, 0, 1] ^ 2) ^ 2 <
          (1 - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] + 3 * T ![0, 0, 1, 1] ^ 2) ^ 3) :=
  CubicTensor.isPosDef_four_two_iff_of_abs_le_one hT h0 h1 habs

/-- Lemma `\label{lem:23}`(i): positive semidefiniteness for `T ∈ \widehat{\mathcal{E}}_{4,2}`. -/
theorem lem2_3_psd {T : CubicTensor 4 2 ℝ} (hT : InHatSetE T) :
    T.IsPosSemidef ↔
      (T ![0, 0, 1, 1] = 0 ∧ T ![0, 0, 0, 1] = 0 ∧ T ![0, 1, 1, 1] = 0) ∨
        T ![0, 0, 1, 1] = 1 := by
  have h0 : T ![0, 0, 0, 0] = 1 := by
    rw [diag_eq_apply_const T 0]; exact hT.diag_eq_one 0
  have h1 : T ![1, 1, 1, 1] = 1 := by
    rw [diag_eq_apply_const T 1]; exact hT.diag_eq_one 1
  rw [lem2_2_psd hT.isSymmetric h0 h1 hT.inSetE.abs_le_one]
  rcases hT.entry_mem ![0, 0, 1, 1] with h2 | h2 | h2 <;>
    rcases hT.entry_mem ![0, 0, 0, 1] with h3 | h3 | h3 <;>
    rcases hT.entry_mem ![0, 1, 1, 1] with h4 | h4 | h4 <;>
    simp only [h2, h3, h4] <;> norm_num

/-- Lemma `\label{lem:23}`(ii): positive definiteness for `T ∈ \widehat{\mathcal{E}}_{4,2}`. -/
theorem lem2_3_pd {T : CubicTensor 4 2 ℝ} (hT : InHatSetE T) :
    T.IsPosDef ↔
      (T ![0, 0, 1, 1] = 0 ∧ T ![0, 0, 0, 1] = 0 ∧ T ![0, 1, 1, 1] = 0) ∨
        (T ![0, 0, 1, 1] = 1 ∧
          (T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = 0 ∨
            T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1)) := by
  have h0 : T ![0, 0, 0, 0] = 1 := by
    rw [diag_eq_apply_const T 0]; exact hT.diag_eq_one 0
  have h1 : T ![1, 1, 1, 1] = 1 := by
    rw [diag_eq_apply_const T 1]; exact hT.diag_eq_one 1
  rw [lem2_2_pd hT.isSymmetric h0 h1 hT.inSetE.abs_le_one]
  rcases hT.entry_mem ![0, 0, 1, 1] with h2 | h2 | h2 <;>
    rcases hT.entry_mem ![0, 0, 0, 1] with h3 | h3 | h3 <;>
    rcases hT.entry_mem ![0, 1, 1, 1] with h4 | h4 | h4 <;>
    simp only [h2, h3, h4] <;> norm_num

/-- Lemma `\label{lem:24}`(i): positive semidefiniteness for `T ∈ \mathcal{S}_{4,2}` with
`|t_{ijkl}| = 1` and `t_{1111} = t_{2222} = 1`. -/
theorem lem2_4_psd {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| = 1) :
    T.IsPosSemidef ↔ T ![0, 0, 1, 1] = 1 := by
  have hle : ∀ idx : Fin 4 → Fin 2, |T idx| ≤ 1 := fun idx ↦ (habs idx).le
  rw [lem2_2_psd hT h0 h1 hle]
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 0, 1, 1]) with h2 | h2 <;>
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 0, 0, 1]) with h3 | h3 <;>
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 1, 1, 1]) with h4 | h4 <;>
    simp only [h2, h3, h4] <;> norm_num

/-- Lemma `\label{lem:24}`(ii): positive definiteness for `T ∈ \mathcal{S}_{4,2}` with
`|t_{ijkl}| = 1` and `t_{1111} = t_{2222} = 1`. -/
theorem lem2_4_pd {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |T idx| = 1) :
    T.IsPosDef ↔ T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 0, 1] * T ![0, 1, 1, 1] = -1 := by
  have hle : ∀ idx : Fin 4 → Fin 2, |T idx| ≤ 1 := fun idx ↦ (habs idx).le
  rw [lem2_2_pd hT h0 h1 hle]
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 0, 1, 1]) with h2 | h2 <;>
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 0, 0, 1]) with h3 | h3 <;>
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp (habs ![0, 1, 1, 1]) with h4 | h4 <;>
    simp only [h2, h3, h4] <;> norm_num

/-- Lemma `\label{lem:25}`: Jury inner determinant real-root count over real closed fields. -/
theorem lem2_5 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {p : Polynomial K} {m : ℕ} (hm : 0 < m)
    (hdeg : p.natDegree = m) (hlc : 0 < p.coeff m)
    (hne : ∀ k, k < m → PaperLib.Polynomial.juryInnerDet p m k ≠ 0) :
    (p.roots.toFinset.card : ℤ) =
      ((PaperLib.Polynomial.juryAltDetList p m).signVariations : ℤ) -
        (PaperLib.Polynomial.juryDetList p m).signVariations :=
  PaperLib.Polynomial.card_roots_toFinset_eq_sub_signVariations_juryInnerDet_of_isRealClosed
    hm hdeg hlc hne

/-- Lemma `\label{lem:26}`: zero-diagonal necessary condition for 4th-order PSD symmetric
tensors (`t_{iiii} = 0 ⇒ t_{iiij} = 0 ∧ 0 ≤ t_{iijj}`). -/
theorem lem2_6 {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric) (hpsd : T.IsPosSemidef)
    {i j : Fin n} (hdiag : T (fun _ ↦ i) = 0) :
    T ![i, i, i, j] = 0 ∧ 0 ≤ T ![i, i, j, j] :=
  hT.eq_zero_and_nonneg_of_diag_eq_zero_of_isPosSemidef hpsd hdiag

/-- Equation `\eqref{eq:2}`: 2D subtensor necessary condition for PSD tensors in
`\widehat{\mathcal{E}}_{4,3}` (holding for all `i, j : Fin 3`, generalizing `i ≠ j`). -/
theorem eq2 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpsd : T.IsPosSemidef)
    {i j : Fin 3} :
    (T ![i, i, j, j] = 0 ∧ T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0) ∨
      T ![i, i, j, j] = 1 := by
  have hsub_psd : (T.subtensor₂ i j).IsPosSemidef := hpsd.subtensor₂ i j
  have hsub_in : InHatSetE (T.subtensor₂ i j) := hT.subtensor₂ i j
  have h23 := (lem2_3_psd hsub_in).mp hsub_psd
  have h01 : (T.subtensor₂ i j) ![0, 0, 1, 1] = T ![i, i, j, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h001 : (T.subtensor₂ i j) ![0, 0, 0, 1] = T ![i, i, i, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h111 : (T.subtensor₂ i j) ![0, 1, 1, 1] = T ![i, j, j, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  simpa only [h01, h001, h111] using h23

/-- Equation `\eqref{eq:3}`: 2D subtensor necessary condition for PD tensors in
`\widehat{\mathcal{E}}_{4,3}`. -/
theorem eq3 {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T) (hpd : T.IsPosDef)
    {i j : Fin 3} (hij : i ≠ j) :
    (T ![i, i, j, j] = 0 ∧ T ![i, i, i, j] = 0 ∧ T ![i, j, j, j] = 0) ∨
      (T ![i, i, j, j] = 1 ∧
        (T ![i, i, i, j] * T ![i, j, j, j] = 0 ∨
          T ![i, i, i, j] * T ![i, j, j, j] = -1)) := by
  have hsub_pd : (T.subtensor₂ i j).IsPosDef := hpd.subtensor₂ hij
  have hsub_in : InHatSetE (T.subtensor₂ i j) := hT.subtensor₂ i j
  have h23 := (lem2_3_pd hsub_in).mp hsub_pd
  have h01 : (T.subtensor₂ i j) ![0, 0, 1, 1] = T ![i, i, j, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h001 : (T.subtensor₂ i j) ![0, 0, 0, 1] = T ![i, i, i, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  have h111 : (T.subtensor₂ i j) ![0, 1, 1, 1] = T ![i, j, j, j] :=
    congrArg T (funext fun k ↦ by fin_cases k <;> rfl)
  simpa only [h01, h001, h111] using h23

end PaperPreliminaries

/-! ### 3D quartic evaluation, witness refutation, and positivity certificates -/

section EvalAndPositivity

/-- Explicit 15-term evaluation of `T.homogForm` at `![x₀, x₁, x₂]` for `T ∈ \mathcal{S}_{4,3}`. -/
theorem homogForm_three_eval {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) (x₀ x₁ x₂ : ℝ) :
    T.homogForm ![x₀, x₁, x₂] =
      T ![0, 0, 0, 0] * x₀ ^ 4 + T ![1, 1, 1, 1] * x₁ ^ 4 + T ![2, 2, 2, 2] * x₂ ^ 4 +
        4 * T ![0, 0, 0, 1] * x₀ ^ 3 * x₁ + 4 * T ![0, 0, 0, 2] * x₀ ^ 3 * x₂ +
        4 * T ![0, 1, 1, 1] * x₀ * x₁ ^ 3 + 4 * T ![1, 1, 1, 2] * x₁ ^ 3 * x₂ +
        4 * T ![0, 2, 2, 2] * x₀ * x₂ ^ 3 + 4 * T ![1, 2, 2, 2] * x₁ * x₂ ^ 3 +
        6 * T ![0, 0, 1, 1] * x₀ ^ 2 * x₁ ^ 2 + 6 * T ![0, 0, 2, 2] * x₀ ^ 2 * x₂ ^ 2 +
        6 * T ![1, 1, 2, 2] * x₁ ^ 2 * x₂ ^ 2 +
        12 * T ![0, 0, 1, 2] * x₀ ^ 2 * x₁ * x₂ +
        12 * T ![0, 1, 1, 2] * x₀ * x₁ ^ 2 * x₂ +
        12 * T ![0, 1, 2, 2] * x₀ * x₁ * x₂ ^ 2 := by
  rw [CubicTensor.homogForm_four_three hT ![x₀, x₁, x₂]]
  rfl

/-- Evaluating `T.homogForm` at a general `x : Fin 3 → ℝ` via `(x 0, x 1, x 2)`. -/
theorem homogForm_three_eq (T : CubicTensor 4 3 ℝ) (x : Fin 3 → ℝ) :
    T.homogForm x = T.homogForm ![x 0, x 1, x 2] := by
  congr 1; funext k; fin_cases k <;> rfl

/-- Refute positive semidefiniteness from a strictly negative form evaluation. -/
theorem not_isPosSemidef_of_homogForm_neg {n : ℕ} {T : CubicTensor 4 n ℝ} {x : Fin n → ℝ}
    (hx : T.homogForm x < 0) : ¬ T.IsPosSemidef := fun hpsd ↦
  (not_le_of_gt hx) (hpsd x)

/-- Refute positive definiteness from a nonpositive form evaluation at a nonzero vector. -/
theorem not_isPosDef_of_homogForm_nonpos {n : ℕ} {T : CubicTensor 4 n ℝ} {x : Fin n → ℝ}
    (hne : x ≠ 0) (hx : T.homogForm x ≤ 0) : ¬ T.IsPosDef := fun hpd ↦
  (not_lt_of_ge hx) (hpd x hne)

/-- Refute positive definiteness from a strictly negative form evaluation (no `x ≠ 0` needed). -/
theorem not_isPosDef_of_homogForm_neg {n : ℕ} {T : CubicTensor 4 n ℝ} {x : Fin n → ℝ}
    (hx : T.homogForm x < 0) : ¬ T.IsPosDef := fun hpd ↦
  not_isPosSemidef_of_homogForm_neg hx (hpd.isPosSemidef (by decide : 0 < 4))

/-- Nonzero witness helper for `![a, b, c] : Fin 3 → ℝ` when `a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0`. -/
theorem vec3_ne_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
  intro e
  rcases h with ha | hb | hc
  · exact ha (by simpa using congrFun e 0)
  · exact hb (by simpa using congrFun e 1)
  · exact hc (by simpa using congrFun e 2)

/-- Establish `T.IsPosDef` for `T : CubicTensor 4 n ℝ` from an explicit strictly positive
quartic-diagonal lower bound `c * ∑ i, x i ^ 4 ≤ D * T.homogForm x`. -/
theorem isPosDef_of_homogForm_ge_pow4 {n : ℕ} {T : CubicTensor 4 n ℝ} {c D : ℝ} (hc : 0 < c)
    (hD : 0 < D) (hbound : ∀ x : Fin n → ℝ, c * ∑ i : Fin n, x i ^ 4 ≤ D * T.homogForm x) :
    T.IsPosDef := by
  intro x hx
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hpow4 : 0 < ∑ i : Fin n, x i ^ 4 :=
    Finset.sum_pos' (fun i _ ↦ by positivity)
      ⟨i₀, Finset.mem_univ i₀, by
        have hs : 0 < x i₀ ^ 2 := sq_pos_iff.mpr hi₀
        exact (pow_pos hs 2).trans_eq (by ring)⟩
  have hmul : 0 < D * T.homogForm x := lt_of_lt_of_le (mul_pos hc hpow4) (hbound x)
  exact pos_of_mul_pos_right hmul hD.le

/-- Establish `T.IsPosDef` from `c * ∑ i, x i ^ 4 ≤ T.homogForm x` with `0 < c`. -/
theorem isPosDef_of_pow4_le_homogForm {n : ℕ} {T : CubicTensor 4 n ℝ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : Fin n → ℝ, c * ∑ i : Fin n, x i ^ 4 ≤ T.homogForm x) :
    T.IsPosDef :=
  isPosDef_of_homogForm_ge_pow4 hc zero_lt_one (fun x ↦ by simpa only [one_mul] using hbound x)

/-- Reindexing then sign-flipping preserves `InSetE`. -/
theorem InSetE.reindex_signFlip {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    (σ : Equiv.Perm (Fin 3)) {s : Fin 3 → ℝ} (hs : IsSignVec s) :
    InSetE ((T.reindex σ).signFlip s) :=
  (hT.reindex σ).signFlip hs

/-- Reindexing then sign-flipping preserves `InHatSetE` for order-4 tensors. -/
theorem InHatSetE.reindex_signFlip {T : CubicTensor 4 3 ℝ} (hT : InHatSetE T)
    (σ : Equiv.Perm (Fin 3)) {s : Fin 3 → ℝ} (hs : IsSignVec s) :
    InHatSetE ((T.reindex σ).signFlip s) :=
  (hT.reindex σ).signFlip (by decide : Even 4) hs

/-- Positive semidefiniteness transfers back from `(T.reindex σ).signFlip s` to `T`. -/
theorem isPosSemidef_of_signFlip_reindex {m n : ℕ} {T : CubicTensor m n ℝ}
    (σ : Equiv.Perm (Fin n)) {s : Fin n → ℝ} (hs : IsSignVec s)
    (h : ((T.reindex σ).signFlip s).IsPosSemidef) : T.IsPosSemidef := by
  rwa [← CubicTensor.isPosSemidef_reindex_iff T σ,
    ← isPosSemidef_signFlip_iff_of_isSignVec _ hs]

/-- Positive definiteness transfers back from `(T.reindex σ).signFlip s` to `T`. -/
theorem isPosDef_of_signFlip_reindex {m n : ℕ} {T : CubicTensor m n ℝ}
    (σ : Equiv.Perm (Fin n)) {s : Fin n → ℝ} (hs : IsSignVec s)
    (h : ((T.reindex σ).signFlip s).IsPosDef) : T.IsPosDef := by
  rwa [← CubicTensor.isPosDef_reindex_iff T σ,
    ← isPosDef_signFlip_iff_of_isSignVec _ hs]

/-- Refute `T.IsPosSemidef` via a strictly negative evaluation on `(T.reindex σ).signFlip s`. -/
theorem not_isPosSemidef_of_signFlip_reindex {T : CubicTensor 4 3 ℝ} (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℝ) {x : Fin 3 → ℝ}
    (hx : ((T.reindex σ).signFlip s).homogForm x < 0) : ¬ T.IsPosSemidef := fun hpsd ↦
  not_isPosSemidef_of_homogForm_neg hx
    (((CubicTensor.isPosSemidef_reindex_iff T σ).mpr hpsd).signFlip s)

/-- Refute `T.IsPosDef` via a strictly negative evaluation on `(T.reindex σ).signFlip s`. -/
theorem not_isPosDef_of_signFlip_reindex {T : CubicTensor 4 3 ℝ} (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℝ) {x : Fin 3 → ℝ}
    (hx : ((T.reindex σ).signFlip s).homogForm x < 0) : ¬ T.IsPosDef := fun hpd ↦
  not_isPosSemidef_of_signFlip_reindex σ s hx (hpd.isPosSemidef (by decide : 0 < 4))

/-- Any PSD tensor in `\mathcal{E}_{4,3}` with `T ![i, i, i, i] = 0` satisfies
`T ![i, i, i, j] = 0` and `T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1` for `i ≠ j`. -/
theorem eq_zero_and_zero_or_one_of_diag_eq_zero {T : CubicTensor 4 3 ℝ} (hT : InSetE T)
    (hpsd : T.IsPosSemidef) {i j : Fin 3} (hdiag : T (fun _ ↦ i) = 0) :
    T ![i, i, i, j] = 0 ∧ (T ![i, i, j, j] = 0 ∨ T ![i, i, j, j] = 1) := by
  obtain ⟨h0, hnn⟩ := lem2_6 hT.isSymmetric hpsd hdiag
  refine ⟨h0, ?_⟩
  rcases hT.entry_mem ![i, i, j, j] with h | h | h
  · linarith
  · exact Or.inl h
  · exact Or.inr h

end EvalAndPositivity

end Papers.arxiv_2503_03127

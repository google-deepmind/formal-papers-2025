module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ray Li, Nikhil Shagrithaya, "Near-Optimal
   List-Recovery of Linear Code Families", arXiv:2502.13877 (v2),
   https://arxiv.org/abs/2502.13877. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2502_13877.Preliminaries
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Section 5: Any Linear Code Needs Output List Size `ℓ ^ Ω(R / ε)`

This module formalizes Section 5 (`\label{sec:list-rec-impossibility}`, `main.tex` lines 353–406)
and Theorem 1.3 (`\label{thm:lb}`, `main.tex` lines 146–149) of Ray Li and Nikhil Shagrithaya,
*"Near-Optimal List-Recovery of Linear Code Families"* (`arXiv:2502.13877v2`):

* **Footnote 2 (`main.tex` line 387)**: For `k > 2 * R ^ 2 / ε ^ 2`, `k' = ⌈(ε / R) * k⌉₊`, and
  `m = (k - 1) / (k' + 1)`, we have `⌊R / ε⌋₊ ≤ m + 1` (`footnote_2_exponent_ge_floor`).
* **Theorem 5.1 & Theorem 1.3 (`\label{thm:lb-1}`, `main.tex` lines 146–149
  and 355–390)**: Over an arbitrary field `F`, using Gaussian elimination to an information set `s`
  (`TauCeti.IsInformationSet`) and rank-nullity on `m = (k - 1) / (k' + 1)` disjoint coordinate
  blocks of size `k' + 1` against `k'` parity coordinates `s' ⊆ sᶜ`, we construct `m + 1` codewords
  `w₀, …, wₘ ∈ C` with triangular witness coordinates on `s` and pairwise disjoint supports on
  `s ∪ s'`, yielding `ℓ ^ (m + 1)` distinct codewords inside a single `(1 - R - ε, ℓ)`-list-recovery
  ball (`theorem_5_1_exists_listRecoveryBall_encard_ge`,
  `theorem_5_1_exists_listRecoveryBall_ncard_ge`). Consequently, any `(1 - R - ε, ℓ, L)`-list-
  recoverable linear code satisfies `ℓ ^ (m + 1) ≥ ℓ ^ ⌊R / ε⌋₊` and `L ≥ ℓ ^ (m + 1)`
  (`theorem_5_1_list_size_ge`, `theorem_1_3_main_lb`, `theorem_5_1_of_hasRate`,
  `theorem_1_3_main_lb_infinite`, `theorem_5_1_nonvacuous_ell_two_rat`).
* **Sharpness at `ℓ = 1` (`reedSolomonCode_isListRecoverable_one_one`,
  `counterexample_theorem_5_1_strict_at_ell_eq_one`, `counterexample_theorem_5_1_strict_zmod_13`,
  `counterexample_theorem_5_1_strict_rat`)**: At `ℓ = 1` (list-decoding), every Reed–Solomon code
  `TauCeti.reedSolomonCode α k` over any field with `n + k ≤ 2 * ⌈(R + ε) * n⌉₊` is
  `(1 - R - ε, 1, 1)`-list-recoverable by unique decoding (`L = 1 = 1 ^ ⌊R / ε⌋₊`), matching
  Section 1 (`main.tex` line 155, `"for list-decoding (ℓ = 1), our lower bound is trivial
  (L ≥ 1)"`) and showing that the inequality in Theorem 5.1 is non-strict `L ≥ ℓ ^ ⌊R / ε⌋₊`
  rather than `L > ℓ ^ ⌊R / ε⌋₊` under Definition 2.1 (`|B_ρ(S₁, …, Sₙ) ∩ C| ≤ L`).
* **Proposition 5.2 (`\label{pr:lb}`, `main.tex` lines 394–405)**: For any linear code `C` of
  dimension `k` over an arbitrary field `F` containing a subset of size `ℓ ≥ 1`, taking the first
  `m = ⌈(1 - R) * ℓ / ε⌉₊ - 1` columns of the systematic generator matrix and distributing input
  lists of exact size `ℓ` evenly across the `n - k` non-information coordinates yields a
  `(1 - R - ε)`-radius `ℓ`-list-recovery ball containing `m` linearly independent codewords of `C`
  (`proposition_5_2_linearIndependent_in_listRecoveryBall`, `proposition_5_2_of_hasRate`,
  `proposition_5_2_nonvacuous_zmod_13`, `proposition_5_2_nonvacuous_ell_one_rat`).
-/

public section

namespace Papers.arxiv_2502_13877

open Set Finset InformationTheory

/-! ### Footnote 2: Algebraic Lower Bound on the Block Count `m + 1` -/

section Footnote2

/-- Footnote 2 (`main.tex` line 387): for `0 < R`, `0 < ε`, `1 ≤ k`, `k' = ⌈(ε / R) * (k : ℝ)⌉₊`,
and `m = (k - 1) / (k' + 1)`, if `2 * R ^ 2 / ε ^ 2 < (k : ℝ)`, then `⌊R / ε⌋₊ ≤ m + 1`. -/
theorem footnote_2_exponent_ge_floor {k k' m : ℕ} {R ε : ℝ}
    (hR0 : 0 < R) (hε0 : 0 < ε) (hk1 : 1 ≤ k)
    (hk' : k' = ⌈(ε / R) * (k : ℝ)⌉₊)
    (hm : m = (k - 1) / (k' + 1))
    (hk_large : 2 * R ^ 2 / ε ^ 2 < (k : ℝ)) :
    ⌊R / ε⌋₊ ≤ m + 1 := by
  have hm1_eq : m + 1 = (k + k') / (k' + 1) := by
    rw [hm]
    have hsub : k - 1 + (k' + 1) = k + k' := by omega
    rw [← hsub, Nat.add_div_right _ (Nat.succ_pos k')]
  by_cases hRε : R ≤ ε
  · have hdiv_le : R / ε ≤ 1 := (div_le_one hε0).mpr hRε
    have hfloor_le : ⌊R / ε⌋₊ ≤ 1 := by
      have : ⌊R / ε⌋₊ ≤ ⌊(1 : ℝ)⌋₊ := Nat.floor_mono hdiv_le
      simpa using this
    omega
  · push Not at hRε
    have h_ceil_lt : (k' : ℝ) < (ε / R) * (k : ℝ) + 1 := by
      rw [hk']
      exact Nat.ceil_lt_add_one (by positivity)
    have h_ratio : R / ε ≤ ((k : ℝ) + (k' : ℝ)) / ((k' : ℝ) + 1) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have h1 : (R - ε) * (k' : ℝ) ≤ (R - ε) * ((ε / R) * (k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h_ceil_lt.le (by linarith)
      have h2 : (R - ε) * ((ε / R) * (k : ℝ) + 1) =
          ε * (k : ℝ) - (ε ^ 2 / R) * (k : ℝ) + R - ε := by
        field_simp [hR0.ne']
        ring
      have h3 : 2 * R < (ε ^ 2 / R) * (k : ℝ) := by
        have hmul := (div_lt_iff₀ (sq_pos_of_pos hε0)).mp hk_large
        have : 2 * R * R < (k : ℝ) * ε ^ 2 := by linarith
        rw [div_mul_eq_mul_div, lt_div_iff₀ hR0]
        linarith
      linarith
    have h_div_lt_succ :
        ((k : ℝ) + (k' : ℝ)) / ((k' : ℝ) + 1) < ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have hnat : k + k' < (m + 1 + 1) * (k' + 1) := by
        rw [hm1_eq]
        have hmod := Nat.div_add_mod (k + k') (k' + 1)
        have hlt := Nat.mod_lt (k + k') (Nat.succ_pos k')
        nlinarith
      have hreal : ((k + k' : ℕ) : ℝ) < (((m + 1 + 1) * (k' + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith
    have h_floor_le_real : (⌊R / ε⌋₊ : ℝ) ≤ R / ε := Nat.floor_le (by positivity)
    have h_floor_lt_real : (⌊R / ε⌋₊ : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by
      push_cast at h_div_lt_succ ⊢
      linarith
    have h_floor_lt_nat : ⌊R / ε⌋₊ < m + 1 + 1 := by exact_mod_cast h_floor_lt_real
    omega

end Footnote2

/-! ### Theorem 5.1 and Theorem 1.3: Exponential List-Size Lower Bound for Any Linear Code -/

section Theorem51

/-- Equivalence between `s.toFinset` and `s` for any finite set `s : Set α`. -/
private def toFinsetEquiv {α : Type*} (s : Set α) [Fintype s] : s.toFinset ≃ s where
  toFun x := ⟨x.1, Set.mem_toFinset.mp x.2⟩
  invFun x := ⟨x.1, Set.mem_toFinset.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Embedding the `i`-th block of size `k' + 1` into `Fin k` when `m = (k - 1) / (k' + 1)` and
`1 ≤ k`. -/
private def blockIndex {k k' m : ℕ} (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1))
    (i : Fin m) (t : Fin (k' + 1)) : Fin k :=
  ⟨i.1 * (k' + 1) + t.1, by
    have hi : i.1 + 1 ≤ m := i.2
    have hm_le : m * (k' + 1) ≤ k - 1 := by
      rw [hm]
      exact Nat.div_mul_le_self (k - 1) (k' + 1)
    have h1 : i.1 * (k' + 1) + t.1 < (i.1 + 1) * (k' + 1) := by
      calc
        i.1 * (k' + 1) + t.1 < i.1 * (k' + 1) + (k' + 1) :=
          Nat.add_lt_add_left t.2 _
        _ = (i.1 + 1) * (k' + 1) := by ring
    have h2 : (i.1 + 1) * (k' + 1) ≤ m * (k' + 1) :=
      Nat.mul_le_mul_right (k' + 1) hi
    omega⟩

private lemma blockIndex_injective {k k' m : ℕ} (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1))
    (i : Fin m) : Function.Injective (blockIndex hk1 hm i) := by
  intro t₁ t₂ h
  have hval : i.1 * (k' + 1) + t₁.1 = i.1 * (k' + 1) + t₂.1 := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hval)

private lemma blockIndex_ne_of_ne {k k' m : ℕ} (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1))
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (t₁ t₂ : Fin (k' + 1)) :
    blockIndex hk1 hm i₁ t₁ ≠ blockIndex hk1 hm i₂ t₂ := by
  intro h
  have hval : i₁.1 * (k' + 1) + t₁.1 = i₂.1 * (k' + 1) + t₂.1 := congrArg Fin.val h
  have hdiv₁ : (i₁.1 * (k' + 1) + t₁.1) / (k' + 1) = i₁.1 := by
    rw [mul_comm i₁.1 (k' + 1), Nat.mul_add_div (Nat.succ_pos k'),
      Nat.div_eq_of_lt t₁.2, add_zero]
  have hdiv₂ : (i₂.1 * (k' + 1) + t₂.1) / (k' + 1) = i₂.1 := by
    rw [mul_comm i₂.1 (k' + 1), Nat.mul_add_div (Nat.succ_pos k'),
      Nat.div_eq_of_lt t₂.2, add_zero]
  rw [hval, hdiv₂] at hdiv₁
  exact hne (Fin.ext hdiv₁.symm)

private lemma blockIndex_lt_pred {k k' m : ℕ} (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1))
    (i : Fin m) (t : Fin (k' + 1)) :
    (blockIndex hk1 hm i t).1 < k - 1 := by
  dsimp [blockIndex]
  have hi : i.1 + 1 ≤ m := i.2
  have hm_le : m * (k' + 1) ≤ k - 1 := by
    rw [hm]
    exact Nat.div_mul_le_self (k - 1) (k' + 1)
  have h1 : i.1 * (k' + 1) + t.1 < (i.1 + 1) * (k' + 1) := by
    calc
      i.1 * (k' + 1) + t.1 < i.1 * (k' + 1) + (k' + 1) := Nat.add_lt_add_left t.2 _
      _ = (i.1 + 1) * (k' + 1) := by ring
  have h2 : (i.1 + 1) * (k' + 1) ≤ m * (k' + 1) := Nat.mul_le_mul_right (k' + 1) hi
  omega

/-- Linear embedding of `Fin (k' + 1) → F` into `Fin k → F` supported on the `i`-th block. -/
private def blockExtendLinear {F : Type*} [Semiring F] {k k' m : ℕ}
    (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1)) (i : Fin m) :
    (Fin (k' + 1) → F) →ₗ[F] (Fin k → F) where
  toFun z idx :=
    ∑ t : Fin (k' + 1), if idx = blockIndex hk1 hm i t then z t else 0
  map_add' z₁ z₂ := by
    ext idx
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  map_smul' c z := by
    ext idx
    simp [Finset.mul_sum]

private lemma blockExtendLinear_apply_blockIndex {F : Type*} [Semiring F] {k k' m : ℕ}
    (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1)) (i : Fin m)
    (z : Fin (k' + 1) → F) (t : Fin (k' + 1)) :
    blockExtendLinear hk1 hm i z (blockIndex hk1 hm i t) = z t := by
  dsimp [blockExtendLinear]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    have hne : blockIndex hk1 hm i t ≠ blockIndex hk1 hm i t' :=
      fun h ↦ ht' (blockIndex_injective hk1 hm i h.symm)
    simp [hne]
  · intro ht
    exact (ht (Finset.mem_univ t)).elim

private lemma blockExtendLinear_apply_eq_zero_of_forall_ne {F : Type*} [Semiring F] {k k' m : ℕ}
    (hk1 : 1 ≤ k) (hm : m = (k - 1) / (k' + 1)) (i : Fin m)
    (z : Fin (k' + 1) → F) (idx : Fin k)
    (h : ∀ t : Fin (k' + 1), idx ≠ blockIndex hk1 hm i t) :
    blockExtendLinear hk1 hm i z idx = 0 := by
  dsimp [blockExtendLinear]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp [h t]

/-- Rank-nullity existence step (`main.tex` line 379): for any linear map
`T : (Fin (k' + 1) → F) →ₗ[F] (s' → F)` with `Fintype.card s' = k'`, there exists a nonzero vector
`z : Fin (k' + 1) → F` such that `T z = 0`. -/
private lemma exists_ne_zero_ker_of_card_eq {F : Type*} [Field F] {s' : Type*} [Fintype s']
    {k' : ℕ} (hs' : Fintype.card s' = k')
    (T : (Fin (k' + 1) → F) →ₗ[F] (s' → F)) :
    ∃ z : Fin (k' + 1) → F, z ≠ 0 ∧ T z = 0 := by
  have hdom : Module.finrank F (Fin (k' + 1) → F) = k' + 1 := by
    simp
  have hcod : Module.finrank F (s' → F) = k' := by
    simp [hs']
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hrange_le : Module.finrank F (LinearMap.range T) ≤ k' :=
    (Submodule.finrank_le (LinearMap.range T)).trans_eq hcod
  have hker_pos : 0 < Module.finrank F (LinearMap.ker T) := by omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  exact ⟨z, hz_ne, LinearMap.mem_ker.mp hz_mem⟩

private lemma exists_finset_superset_card_eq_of_exists
    {α : Type*} {S₀ A : Finset α} {ℓ : ℕ}
    (hS₀ : S₀.card ≤ ℓ) (hA : A.card = ℓ) :
    ∃ T : Finset α, S₀ ⊆ T ∧ T.card = ℓ := by
  classical
  have hle : ℓ - S₀.card ≤ (A \ S₀).card := by
    have hsub : A ⊆ S₀ ∪ (A \ S₀) := fun a ha ↦ by
      by_cases ha0 : a ∈ S₀
      · exact Finset.mem_union_left _ ha0
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, ha0⟩)
    have hcard : ℓ ≤ (S₀ ∪ (A \ S₀)).card := hA ▸ Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right] at hcard
    omega
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hle
  have hdisj : Disjoint S₀ B := Disjoint.mono_right hBA disjoint_sdiff_self_right
  refine ⟨S₀ ∪ B, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

/-- Core constructive lower-bound lemma for Theorem 5.1 (`main.tex` lines 360–388) over an
arbitrary field `F`: for any linear code `C : TauCeti.LinearCode F (Fin n)` of dimension `k ≥ 1`
with a subset `A ⊆ F` of size `ℓ`, `k + k' ≤ n`, `⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k'`, and
`m = (k - 1) / (k' + 1)`, there exist input lists `S : Fin n → Finset F` of exact size `ℓ` such
that `((ℓ ^ (m + 1) : ℕ) : ℕ∞) ≤ ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S).encard`.
-/
theorem theorem_5_1_exists_listRecoveryBall_encard_ge
    {F : Type*} [Field F] [DecidableEq F]
    {n k k' m ℓ : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hk1 : 1 ≤ k)
    (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hkk'_le_n : k + k' ≤ n)
    (hagr : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k')
    (hm : m = (k - 1) / (k' + 1)) :
    ∃ S : Fin n → Finset F,
      (∀ j : Fin n, (S j).card = ℓ) ∧
      ((ℓ ^ (m + 1) : ℕ) : ℕ∞) ≤
        ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S).encard := by
  classical
  -- Step 1: Information set `s` of size `k` and disjoint parity subset `s'` of size `k'`.
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hs_card : s.toFinset.card = k := by
    rw [← Set.ncard_eq_toFinset_card', hs.ncard_eq_finrank, hdim]
  have hsc_card : k' ≤ (s.toFinsetᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
    omega
  obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hsc_card
  have hdisj : Disjoint s.toFinset s' :=
    Finset.disjoint_left.mpr fun j hj_s hj_s' ↦
      (Finset.mem_compl.mp (hs'_sub hj_s')) hj_s
  -- Coordinate parameterization `es : Fin k ≃ s` and systematic encoder `φ : (Fin k → F) ≃ₗ[F] C`.
  let es : Fin k ≃ s :=
    (s.toFinset.equivFinOfCardEq hs_card).symm.trans (toFinsetEquiv s)
  let φ : (Fin k → F) ≃ₗ[F] C :=
    (LinearEquiv.funCongrLeft F F es.symm).trans hs.equiv.symm
  have hφ_apply : ∀ (y : Fin k → F) (idx : Fin k),
      (φ y : Fin n → F) (es idx).1 = y idx := by
    intro y idx
    simp [φ]
  -- Restriction linear map `π_s' : C →ₗ[F] (s' → F)`.
  let π_s' : C →ₗ[F] (s' → F) :=
    { toFun := fun c j ↦ (c : Fin n → F) j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Step 2: By rank-nullity, for each block `i : Fin m`, construct `z_i ≠ 0` in the kernel of
  -- `π_s' ∘ₗ φ.toLinearMap ∘ₗ blockExtendLinear hk1 hm i`.
  have hex_z : ∀ i : Fin m,
      ∃ z : Fin (k' + 1) → F, z ≠ 0 ∧
        π_s' (φ (blockExtendLinear hk1 hm i z)) = 0 := by
    intro i
    let T : (Fin (k' + 1) → F) →ₗ[F] (s' → F) :=
      π_s'.comp (φ.toLinearMap.comp (blockExtendLinear hk1 hm i))
    have hs'_fintype : Fintype.card s' = k' := by simpa using hs'_card
    exact exists_ne_zero_ker_of_card_eq hs'_fintype T
  choose z hz_ne hz_ker using hex_z
  have hex_t : ∀ i : Fin m, ∃ t : Fin (k' + 1), z i t ≠ 0 := by
    intro i
    by_contra! hzero
    exact hz_ne i (funext hzero)
  choose t_wit ht_wit using hex_t
  -- Define the `m + 1` codewords `w : Fin (m + 1) → C` and their witness coordinates
  -- `p : Fin (m + 1) → Fin n`.
  let idx_last : Fin k := ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  let w : Fin (m + 1) → C :=
    Fin.lastCases (φ (Pi.single idx_last 1))
      (fun i : Fin m ↦ φ (blockExtendLinear hk1 hm i (z i)))
  let p_idx : Fin (m + 1) → Fin k :=
    Fin.lastCases idx_last (fun i : Fin m ↦ blockIndex hk1 hm i (t_wit i))
  let p : Fin (m + 1) → Fin n := fun a ↦ (es (p_idx a)).1
  -- Verify diagonal witness property: `(w a : Fin n → F) (p a) ≠ 0` and
  -- `(w b : Fin n → F) (p a) = 0` for `b ≠ a`.
  have hw_diag : ∀ a : Fin (m + 1), (w a : Fin n → F) (p a) ≠ 0 := by
    refine Fin.lastCases ?_ ?_
    · dsimp [w, p, p_idx]
      rw [Fin.lastCases_last, Fin.lastCases_last, hφ_apply]
      simp
    · intro i
      dsimp [w, p, p_idx]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hφ_apply,
        blockExtendLinear_apply_blockIndex]
      exact ht_wit i
  have hw_offdiag : ∀ a b : Fin (m + 1), b ≠ a → (w b : Fin n → F) (p a) = 0 := by
    refine Fin.lastCases ?_ ?_
    · refine Fin.lastCases ?_ ?_
      · intro hne
        exact (hne rfl).elim
      · intro i _
        dsimp [w, p, p_idx]
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hφ_apply]
        refine blockExtendLinear_apply_eq_zero_of_forall_ne hk1 hm i (z i) idx_last fun t ↦ ?_
        intro hEq
        have hlt := blockIndex_lt_pred hk1 hm i t
        have hval : k - 1 = (blockIndex hk1 hm i t).1 := congrArg Fin.val hEq
        omega
    · intro i
      refine Fin.lastCases ?_ ?_
      · intro _
        dsimp [w, p, p_idx]
        rw [Fin.lastCases_last, Fin.lastCases_castSucc, hφ_apply, Pi.single_eq_of_ne]
        intro hEq
        have hlt := blockIndex_lt_pred hk1 hm i (t_wit i)
        have hval : (blockIndex hk1 hm i (t_wit i)).1 = k - 1 := congrArg Fin.val hEq
        omega
      · intro i' hne
        have hne' : i' ≠ i := fun h ↦ hne (congrArg Fin.castSucc h)
        dsimp [w, p, p_idx]
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hφ_apply]
        refine blockExtendLinear_apply_eq_zero_of_forall_ne hk1 hm i' (z i')
          (blockIndex hk1 hm i (t_wit i)) fun t ↦ ?_
        exact blockIndex_ne_of_ne hk1 hm hne'.symm (t_wit i) t
  -- Verify pairwise disjoint supports on `s.toFinset ∪ s'`.
  have hw_disjoint_support :
      ∀ j ∈ s.toFinset ∪ s', ∃ a : Fin (m + 1), ∀ b : Fin (m + 1), b ≠ a →
        (w b : Fin n → F) j = 0 := by
    intro j hj
    rcases Finset.mem_union.mp hj with hjs | hjs'
    · have hjs_set : j ∈ s := Set.mem_toFinset.mp hjs
      let idx : Fin k := es.symm ⟨j, hjs_set⟩
      have hj_eq : (es idx).1 = j := by
        dsimp [idx]
        rw [Equiv.apply_symm_apply]
      by_cases hex : ∃ (i : Fin m) (t : Fin (k' + 1)), idx = blockIndex hk1 hm i t
      · rcases hex with ⟨i, t, hidx⟩
        refine ⟨i.castSucc, ?_⟩
        refine Fin.lastCases ?_ ?_
        · intro _
          dsimp [w]
          rw [Fin.lastCases_last, ← hj_eq, hφ_apply, Pi.single_eq_of_ne]
          intro hEq
          have hlt := blockIndex_lt_pred hk1 hm i t
          have hval : idx.1 = k - 1 := congrArg Fin.val hEq
          have hval2 : idx.1 = (blockIndex hk1 hm i t).1 := congrArg Fin.val hidx
          omega
        · intro i' hne
          have hne' : i' ≠ i := fun h ↦ hne (congrArg Fin.castSucc h)
          dsimp [w]
          rw [Fin.lastCases_castSucc, ← hj_eq, hφ_apply]
          refine blockExtendLinear_apply_eq_zero_of_forall_ne hk1 hm i' (z i') idx fun t' ↦ ?_
          rw [hidx]
          exact blockIndex_ne_of_ne hk1 hm hne'.symm t t'
      · push Not at hex
        refine ⟨Fin.last m, ?_⟩
        refine Fin.lastCases ?_ ?_
        · intro hne
          exact (hne rfl).elim
        · intro i _
          dsimp [w]
          rw [Fin.lastCases_castSucc, ← hj_eq, hφ_apply]
          exact blockExtendLinear_apply_eq_zero_of_forall_ne hk1 hm i (z i) idx (hex i)
    · refine ⟨Fin.last m, ?_⟩
      refine Fin.lastCases ?_ ?_
      · intro hne
        exact (hne rfl).elim
      · intro i _
        dsimp [w]
        rw [Fin.lastCases_castSucc]
        have hker := congrFun (hz_ker i) ⟨j, hjs'⟩
        simpa [π_s'] using hker
  choose a_owner ha_owner using hw_disjoint_support
  -- Step 3: Fix `A : Finset F` of cardinality `ℓ` and construct input lists `S₀` of size `≤ ℓ`,
  -- then extend each `S₀ j` to `S j` of exact size `ℓ`.
  obtain ⟨A, hA_card⟩ := hℓF
  let S₀ : Fin n → Finset F := fun j ↦
    if hj : j ∈ s.toFinset ∪ s' then
      A.image (fun β : F ↦ β * (w (a_owner j hj) : Fin n → F) j)
    else
      ∅
  have hS₀_card : ∀ j : Fin n, (S₀ j).card ≤ ℓ := by
    intro j
    dsimp [S₀]
    split_ifs with hj
    · exact Finset.card_image_le.trans (le_of_eq hA_card)
    · exact Nat.zero_le ℓ
  have hex_S : ∀ j : Fin n, ∃ T : Finset F, S₀ j ⊆ T ∧ T.card = ℓ :=
    fun j ↦ exists_finset_superset_card_eq_of_exists (hS₀_card j) hA_card
  choose S hS₀_sub hS_card using hex_S
  let c : (Fin (m + 1) → A) → (Fin n → F) := fun r ↦
    ∑ a : Fin (m + 1), (r a : F) • (w a : Fin n → F)
  have hc_mem_code : ∀ r : Fin (m + 1) → A, c r ∈ (C : Set (Fin n → F)) := by
    intro r
    dsimp [c]
    exact Submodule.sum_mem C fun a _ ↦ Submodule.smul_mem C (r a : F) (w a).2
  have hc_eval_owner : ∀ (r : Fin (m + 1) → A) (j : Fin n) (hj : j ∈ s.toFinset ∪ s'),
      c r j = (r (a_owner j hj) : F) * (w (a_owner j hj) : Fin n → F) j := by
    intro r j hj
    dsimp [c]
    rw [Finset.sum_apply, Finset.sum_eq_single (a_owner j hj)]
    · simp
    · intro b _ hb
      simp [ha_owner j hj b hb]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hc_mem_ball : ∀ r : Fin (m + 1) → A, c r ∈ listRecoveryBall (1 - R - ε) S := by
    intro r
    rw [InformationTheory.mem_listRecoveryBall]
    have hsub : s.toFinset ∪ s' ⊆ agr (c r) S := by
      intro j hj
      rw [InformationTheory.mem_agreementFinset]
      apply hS₀_sub j
      simp only [S₀, hj, ↓reduceDIte, hc_eval_owner r j hj]
      exact Finset.mem_image_of_mem _ (r (a_owner j hj)).2
    have hcard_union : (s.toFinset ∪ s').card = k + k' := by
      rw [Finset.card_union_of_disjoint hdisj, hs_card, hs'_card]
    have hcard_le : k + k' ≤ (agr (c r) S).card := by
      rw [← hcard_union]
      exact Finset.card_le_card hsub
    have hceil_le : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ (agr (c r) S).card :=
      hagr.trans hcard_le
    have hreal_le :
        (1 - (1 - R - ε)) * (n : ℝ) ≤ (⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    rw [Fintype.card_fin]
    exact hreal_le.trans (by exact_mod_cast hceil_le)
  have hc_inj : Function.Injective c := by
    intro r₁ r₂ hEq
    funext a
    have heval : c r₁ (p a) = c r₂ (p a) := congrFun hEq (p a)
    have hsum : ∀ r : Fin (m + 1) → A,
        c r (p a) = (r a : F) * (w a : Fin n → F) (p a) := by
      intro r
      dsimp [c]
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [hw_offdiag a b hb]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hsum r₁, hsum r₂] at heval
    exact Subtype.ext (mul_right_cancel₀ (hw_diag a) heval)
  refine ⟨S, hS_card, ?_⟩
  have hrange_sub :
      Set.range c ⊆ (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S := by
    rintro _ ⟨r, rfl⟩
    exact ⟨hc_mem_code r, hc_mem_ball r⟩
  have hcard_dom : Fintype.card (Fin (m + 1) → A) = ℓ ^ (m + 1) := by
    simp [Fintype.card_fin, Fintype.card_coe, hA_card]
  have hrange_encard : (Set.range c).encard = ((ℓ ^ (m + 1) : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, hc_inj.encard_image, Set.encard_univ,
      ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcard_dom]
  rw [← hrange_encard]
  exact Set.encard_le_encard hrange_sub

/-- Finite-field `Set.ncard` specialization of `theorem_5_1_exists_listRecoveryBall_encard_ge`.
-/
theorem theorem_5_1_exists_listRecoveryBall_ncard_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k k' m ℓ : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hk1 : 1 ≤ k)
    (hℓ_le_q : ℓ ≤ Fintype.card F)
    (hkk'_le_n : k + k' ≤ n)
    (hagr : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k')
    (hm : m = (k - 1) / (k' + 1)) :
    ∃ S : Fin n → Finset F,
      (∀ j : Fin n, (S j).card = ℓ) ∧
      ℓ ^ (m + 1) ≤ ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S).ncard := by
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq hℓ_le_q
  obtain ⟨S, hS_card, hball⟩ :=
    theorem_5_1_exists_listRecoveryBall_encard_ge C hdim hk1 ⟨A, hA_card⟩ hkk'_le_n hagr hm
  refine ⟨S, hS_card, ?_⟩
  have hfin : ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S).Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq] at hball
  exact Nat.cast_le.mp hball

-- Theorem 5.1 (`\label{thm:lb-1}`, `main.tex` lines 355–390) & Theorem 1.3.
/-- Repaired sharp statement of Theorem 5.1 (`\label{thm:lb-1}`, `main.tex` lines 355–390) and
Theorem 1.3 (`\label{thm:lb}`, `main.tex` lines 146–149) over an arbitrary field `F`:
let `0 < R`, `0 < ε`, `1 ≤ k`, `k' = ⌈(ε / R) * (k : ℝ)⌉₊`, and `m = (k - 1) / (k' + 1)`.
For any linear code `C : TauCeti.LinearCode F (Fin n)` of dimension `k` over a field `F`
containing a subset of size `ℓ`, with `k + k' ≤ n`, `⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k'`,
and `2 * R ^ 2 / ε ^ 2 < (k : ℝ)`, if `C` is `(1 - R - ε, ℓ, L)`-list-recoverable, then
`ℓ ^ ⌊R / ε⌋₊ ≤ ℓ ^ (m + 1)` and `ℓ ^ (m + 1) ≤ L` (in particular, `ℓ ^ ⌊R / ε⌋₊ ≤ L`). -/
theorem theorem_5_1_list_size_ge
    {F : Type*} [Field F] [DecidableEq F]
    {n k k' m ℓ L : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hk' : k' = ⌈(ε / R) * (k : ℝ)⌉₊)
    (hm : m = (k - 1) / (k' + 1))
    (hkk'_le_n : k + k' ≤ n)
    (hagr : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k')
    (hk_large : 2 * R ^ 2 / ε ^ 2 < (k : ℝ))
    (hrec : IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) :
    ℓ ^ ⌊R / ε⌋₊ ≤ ℓ ^ (m + 1) ∧ ℓ ^ (m + 1) ≤ L := by
  have hexp : ⌊R / ε⌋₊ ≤ m + 1 :=
    footnote_2_exponent_ge_floor hR0 hε0 hk1 hk' hm hk_large
  obtain ⟨S, hS_card, hball⟩ :=
    theorem_5_1_exists_listRecoveryBall_encard_ge C hdim hk1 hℓF hkk'_le_n hagr hm
  have hle_L : ((C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S).encard ≤ L :=
    InformationTheory.isListRecoverable_iff.mp hrec S hS_card
  exact ⟨Nat.pow_le_pow_right hℓ hexp, Nat.cast_le.mp (hball.trans hle_L)⟩

/-- Theorem 1.3 (`\label{thm:lb}`, `main.tex` lines 146–149) over an arbitrary field `F`:
under the hypotheses of Theorem 5.1, every `(1 - R - ε, ℓ, L)`-list-recoverable linear code `C`
of dimension `k` satisfies `ℓ ^ ⌊R / ε⌋₊ ≤ L`. -/
theorem theorem_1_3_main_lb
    {F : Type*} [Field F] [DecidableEq F]
    {n k k' m ℓ L : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hk1 : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hk' : k' = ⌈(ε / R) * (k : ℝ)⌉₊)
    (hm : m = (k - 1) / (k' + 1))
    (hkk'_le_n : k + k' ≤ n)
    (hagr : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k')
    (hk_large : 2 * R ^ 2 / ε ^ 2 < (k : ℝ))
    (hrec : IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) :
    ℓ ^ ⌊R / ε⌋₊ ≤ L := by
  have h := theorem_5_1_list_size_ge C hdim hR0 hε0 hk1 hℓ hℓF hk' hm hkk'_le_n hagr hk_large
    hrec
  exact h.1.trans h.2

/-- Literal `HasRate` + large-`n` form of Theorem 5.1 (`\label{thm:lb-1}`, `main.tex`
lines 355–390) over an arbitrary field `F` containing a subset of cardinality `ℓ ≥ 1`: if `C`
has rate `R ∈ (0, 1)`, `0 < ε` with `R + ε ≤ 1`, `2 * R / ε ^ 2 < (n : ℝ)`, and `C` is
`(1 - R - ε, ℓ, L)`-list-recoverable, then `ℓ ^ ⌊R / ε⌋₊ ≤ L`. -/
theorem theorem_5_1_of_hasRate
    {F : Type*} [Field F] [DecidableEq F]
    {n ℓ L : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hC : HasRate C R)
    (hε0 : 0 < ε) (hRε : R + ε ≤ 1)
    (hℓ : 1 ≤ ℓ) (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hn_large : 2 * R / ε ^ 2 < (n : ℝ))
    (hrec : IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) :
    ℓ ^ ⌊R / ε⌋₊ ≤ L := by
  obtain ⟨hR0, -, hrate_eq⟩ := hasRate_iff.mp hC
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 : codeRate C = 0 := by simp [codeRate_def]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let k : ℕ := Module.finrank F C
  have hk_eq : (k : ℝ) = R * (n : ℝ) := by
    have hrate : (k : ℝ) / (n : ℝ) = R := by
      simpa [codeRate_def, k, Fintype.card_fin] using hrate_eq
    exact (div_eq_iff hn_pos.ne').mp hrate
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by
    rw [hk_eq]
    exact mul_pos hR0 hn_pos
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hk_pos_real
  have hk_large : 2 * R ^ 2 / ε ^ 2 < (k : ℝ) := by
    rw [hk_eq]
    have h := mul_lt_mul_of_pos_left hn_large hR0
    linarith [show R * (2 * R / ε ^ 2) = 2 * R ^ 2 / ε ^ 2 by ring]
  let k' : ℕ := ⌈(ε / R) * (k : ℝ)⌉₊
  have hk'_eq : k' = ⌈ε * (n : ℝ)⌉₊ := by
    dsimp [k']
    rw [hk_eq]
    congr 1
    field_simp [hR0.ne']
  have hkk'_eq_ceil : k + k' = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ := by
    rw [hk'_eq]
    have h1 : (1 - (1 - R - ε)) * (n : ℝ) = ε * (n : ℝ) + (k : ℝ) := by
      rw [hk_eq]
      ring
    rw [h1, Nat.ceil_add_natCast (by positivity), add_comm]
  have hkk'_le_n : k + k' ≤ n := by
    rw [hkk'_eq_ceil]
    refine Nat.ceil_le.mpr ?_
    have hle : (1 - (1 - R - ε)) * (n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    simpa using hle
  exact theorem_1_3_main_lb C rfl hR0 hε0 hk1 hℓ hℓF rfl rfl hkk'_le_n
    (le_of_eq hkk'_eq_ceil.symm) hk_large hrec

/-- Theorem 1.3 (`\label{thm:lb}`, `main.tex` lines 146–149) over an arbitrary infinite field `F`:
no alphabet-size condition is needed since `F` contains finite subsets of arbitrary size `ℓ`. -/
theorem theorem_1_3_main_lb_infinite
    {F : Type*} [Field F] [Infinite F] [DecidableEq F]
    {n ℓ L : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hC : HasRate C R)
    (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hℓ : 1 ≤ ℓ)
    (hn_large : 2 * R / ε ^ 2 < (n : ℝ))
    (hrec : IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) :
    ℓ ^ ⌊R / ε⌋₊ ≤ L :=
  theorem_5_1_of_hasRate C hC hε0 hRε.le hℓ (Infinite.exists_subset_card_eq F ℓ) hn_large hrec

end Theorem51

/-! ### Sharpness at `ℓ = 1` on Reed–Solomon Codes (Unique Decoding Regime) -/

section SharpnessAtEllEqOne

/-- Every Reed–Solomon code `TauCeti.reedSolomonCode α k` over an arbitrary field `F` with
injective evaluation points `α : Fin n → F`, `1 ≤ k ≤ n`, and
`n + k ≤ 2 * ⌈(1 - ρ) * (n : ℝ)⌉₊` is `(ρ, 1, 1)`-list-recoverable (`L = 1`). -/
theorem reedSolomonCode_isListRecoverable_one_one
    {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} {ρ : ℝ} {α : Fin n → F}
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hρ : n + k ≤ 2 * ⌈(1 - ρ) * (n : ℝ)⌉₊) :
    IsListRecoverable (TauCeti.reedSolomonCode α k : Set (Fin n → F)) ρ 1 1 := by
  refine InformationTheory.isListRecoverable_iff.mpr ?_
  intro S hS
  rw [Nat.cast_one]
  refine Set.encard_le_one_iff_subsingleton.mpr ?_
  rintro c₁ ⟨hc₁_code, hc₁_ball⟩ c₂ ⟨hc₂_code, hc₂_ball⟩
  rw [InformationTheory.mem_listRecoveryBall, Fintype.card_fin] at hc₁_ball hc₂_ball
  let A₁ : Finset (Fin n) := agr c₁ S
  let A₂ : Finset (Fin n) := agr c₂ S
  have hA₁_ge : ⌈(1 - ρ) * (n : ℝ)⌉₊ ≤ A₁.card := Nat.ceil_le.mpr hc₁_ball
  have hA₂_ge : ⌈(1 - ρ) * (n : ℝ)⌉₊ ≤ A₂.card := Nat.ceil_le.mpr hc₂_ball
  have h_union : (A₁ ∪ A₂).card ≤ n := by
    simpa using Finset.card_le_univ (A₁ ∪ A₂)
  have h_inter_add : (A₁ ∩ A₂).card + (A₁ ∪ A₂).card = A₁.card + A₂.card :=
    Finset.card_inter_add_card_union A₁ A₂
  have h_inter_ge : k ≤ (A₁ ∩ A₂).card := by omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq h_inter_ge
  have hMDS : TauCeti.IsMDS (TauCeti.reedSolomonCode α k) :=
    TauCeti.isMDS_reedSolomonCode hα hk1 (by simpa using hkn)
  have hne_bot : TauCeti.reedSolomonCode α k ≠ ⊥ := by
    intro hbot
    have hfin := TauCeti.finrank_reedSolomonCode hα (by simpa using hkn)
    rw [hbot, finrank_bot] at hfin
    omega
  have hfin : Module.finrank F (TauCeti.reedSolomonCode α k) = k :=
    TauCeti.finrank_reedSolomonCode hα (by simpa using hkn)
  have hI_ncard : (I : Set (Fin n)).ncard = Module.finrank F (TauCeti.reedSolomonCode α k) := by
    rw [Set.ncard_coe_finset, hI_card, hfin]
  have hInfo : TauCeti.IsInformationSet (TauCeti.reedSolomonCode α k) (I : Set (Fin n)) :=
    (TauCeti.isMDS_iff_forall_isInformationSet hne_bot).mp hMDS (I : Set (Fin n)) hI_ncard
  have h_agree_I : ∀ j : (I : Set (Fin n)),
      hInfo.equiv ⟨c₁, hc₁_code⟩ j = hInfo.equiv ⟨c₂, hc₂_code⟩ j := by
    intro j
    simp only [TauCeti.IsInformationSet.equiv_apply]
    have hj_inter : j.1 ∈ A₁ ∩ A₂ := hI_sub j.2
    have hj₁ : c₁ j.1 ∈ S j.1 :=
      InformationTheory.mem_agreementFinset.mp (Finset.mem_of_mem_inter_left hj_inter)
    have hj₂ : c₂ j.1 ∈ S j.1 :=
      InformationTheory.mem_agreementFinset.mp (Finset.mem_of_mem_inter_right hj_inter)
    have hcard_le : (S j.1).card ≤ 1 := (hS j.1).le
    exact Finset.card_le_one_iff.mp hcard_le hj₁ hj₂
  have hc₁_eq_c₂ : (⟨c₁, hc₁_code⟩ : TauCeti.reedSolomonCode α k) = ⟨c₂, hc₂_code⟩ :=
    hInfo.equiv.injective (funext h_agree_I)
  exact congrArg Subtype.val hc₁_eq_c₂

/-- For every `n = 4 * m_blocks ≥ 12` and every field `F` with injective evaluation points
`α : Fin n → F`, the Reed–Solomon code `C = TauCeti.reedSolomonCode α m_blocks` of rate
`R = 1 / 4` with `ε = 1 / 2` and `ℓ = 1` satisfies all hypotheses of Theorem 5.1
(`HasRate C R`, `2 * R / ε ^ 2 < n`, `1 ≤ k`, `2 * R ^ 2 / ε ^ 2 < k`, `k + k' ≤ n`,
`⌈(1 - (1 - R - ε)) * n⌉₊ ≤ k + k'`, and `(1 - R - ε, 1, 1)`-list-recoverability with `L = 1`),
attaining equality `L = 1 = ℓ ^ ⌊R / ε⌋₊` and refuting `L > ℓ ^ ⌊R / ε⌋₊` at `ℓ = 1`. -/
theorem counterexample_theorem_5_1_strict_at_ell_eq_one
    {F : Type*} [Field F] [DecidableEq F]
    {m_blocks : ℕ} (hm_blocks : 3 ≤ m_blocks)
    {α : Fin (4 * m_blocks) → F} (hα : Function.Injective α) :
    let n : ℕ := 4 * m_blocks
    let k : ℕ := m_blocks
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let k' : ℕ := ⌈(ε / R) * (k : ℝ)⌉₊
    let ℓ : ℕ := 1
    let L : ℕ := 1
    let C : TauCeti.LinearCode F (Fin n) := TauCeti.reedSolomonCode α k
    Module.finrank F C = k ∧
      HasRate C R ∧
      0 < R ∧ 0 < ε ∧ R + ε < 1 ∧
      1 ≤ k ∧ 1 ≤ ℓ ∧ (∃ A : Finset F, A.card = ℓ) ∧
      2 * R / ε ^ 2 < (n : ℝ) ∧
      k + k' ≤ n ∧
      ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ k + k' ∧
      2 * R ^ 2 / ε ^ 2 < (k : ℝ) ∧
      IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L ∧
      ¬ (ℓ ^ ⌊R / ε⌋₊ < L) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m_blocks : ℝ) := by positivity
  have hfin : Module.finrank F (TauCeti.reedSolomonCode α m_blocks) = m_blocks :=
    TauCeti.finrank_reedSolomonCode hα (by simp; omega)
  have hR : (1 / 4 : ℝ) = (m_blocks : ℝ) / ((4 * m_blocks : ℕ) : ℝ) := by
    push_cast
    field_simp [hm_pos.ne']
  have hC : HasRate (TauCeti.reedSolomonCode α m_blocks) (1 / 4 : ℝ) :=
    hasRate_iff.mpr
      ⟨by norm_num, by norm_num, by rw [codeRate_def, hfin, Fintype.card_fin]; exact hR.symm⟩
  have hk' : ⌈((1 / 2 : ℝ) / (1 / 4 : ℝ)) * (m_blocks : ℝ)⌉₊ = 2 * m_blocks := by
    have : ((1 / 2 : ℝ) / (1 / 4 : ℝ)) * (m_blocks : ℝ) = ((2 * m_blocks : ℕ) : ℝ) := by
      push_cast
      ring
    rw [this, Nat.ceil_natCast]
  have hceil_agr :
      ⌈(1 - (1 - (1 / 4 : ℝ) - (1 / 2 : ℝ))) * ((4 * m_blocks : ℕ) : ℝ)⌉₊ = 3 * m_blocks := by
    have : (1 - (1 - (1 / 4 : ℝ) - (1 / 2 : ℝ))) * ((4 * m_blocks : ℕ) : ℝ) =
        ((3 * m_blocks : ℕ) : ℝ) := by
      push_cast
      ring
    rw [this, Nat.ceil_natCast]
  have hn_large : 2 * (1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2 < ((4 * m_blocks : ℕ) : ℝ) := by
    have hm3 : (3 : ℝ) ≤ (m_blocks : ℝ) := by exact_mod_cast hm_blocks
    push_cast
    linarith
  have hlarge : 2 * (1 / 4 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2 < (m_blocks : ℝ) := by
    have hm3 : (3 : ℝ) ≤ (m_blocks : ℝ) := by exact_mod_cast hm_blocks
    linarith
  have hrec :
      IsListRecoverable
        (TauCeti.reedSolomonCode α m_blocks : Set (Fin (4 * m_blocks) → F))
        (1 - (1 / 4 : ℝ) - (1 / 2 : ℝ)) 1 1 := by
    refine reedSolomonCode_isListRecoverable_one_one hα (by omega) (by omega) ?_
    rw [hceil_agr]
    omega
  refine ⟨hfin, hC, by norm_num, by norm_num, by norm_num, by omega, le_rfl,
    ⟨({0} : Finset F), by simp⟩, hn_large, ?_, ?_, hlarge, hrec, ?_⟩
  · rw [hk']
    omega
  · rw [hceil_agr, hk']
    omega
  · simp

/-- Zero-hypothesis counterexample to the strict inequality `L > ℓ ^ ⌊R / ε⌋₊` in Theorem 5.1 at
`ℓ = 1` over `ZMod 13` (`n = 12`, `k = 3`, `R = 1/4`, `ε = 1/2`). -/
theorem counterexample_theorem_5_1_strict_zmod_13 :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let α : Fin 12 → ZMod 13 := fun i ↦ (i.1 : ZMod 13)
    let C : TauCeti.LinearCode (ZMod 13) (Fin 12) := TauCeti.reedSolomonCode α 3
    HasRate C (1 / 4 : ℝ) ∧
      2 * (1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2 < (12 : ℝ) ∧
      IsListRecoverable (C : Set (Fin 12 → ZMod 13)) (1 - (1 / 4 : ℝ) - (1 / 2 : ℝ)) 1 1 ∧
      ¬ (1 ^ ⌊(1 / 4 : ℝ) / (1 / 2 : ℝ)⌋₊ < 1) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let α : Fin 12 → ZMod 13 := fun i ↦ (i.1 : ZMod 13)
  have hα : Function.Injective α := by
    intro i j h
    have hi : i.1 < 13 := by omega
    have hj : j.1 < 13 := by omega
    have hval := congrArg ZMod.val h
    simp only [α, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext hval
  have h := counterexample_theorem_5_1_strict_at_ell_eq_one (F := ZMod 13) (m_blocks := 3)
    (by omega) hα
  exact ⟨h.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Zero-hypothesis counterexample to the strict inequality `L > ℓ ^ ⌊R / ε⌋₊` in Theorem 5.1 at
`ℓ = 1` over `ℚ` (`n = 12`, `k = 3`, `R = 1/4`, `ε = 1/2`). -/
theorem counterexample_theorem_5_1_strict_rat :
    let α : Fin 12 → ℚ := fun i ↦ (i.1 : ℚ)
    let C : TauCeti.LinearCode ℚ (Fin 12) := TauCeti.reedSolomonCode α 3
    HasRate C (1 / 4 : ℝ) ∧
      2 * (1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2 < (12 : ℝ) ∧
      IsListRecoverable (C : Set (Fin 12 → ℚ)) (1 - (1 / 4 : ℝ) - (1 / 2 : ℝ)) 1 1 ∧
      ¬ (1 ^ ⌊(1 / 4 : ℝ) / (1 / 2 : ℝ)⌋₊ < 1) := by
  let α : Fin 12 → ℚ := fun i ↦ (i.1 : ℚ)
  have hα : Function.Injective α := fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  have h := counterexample_theorem_5_1_strict_at_ell_eq_one (F := ℚ) (m_blocks := 3) (by omega) hα
  exact ⟨h.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Joint non-vacuity witness for Theorem 5.1 / Theorem 1.3 with nontrivial `ℓ = 2` over `ℚ`
(`n = 36`, `k = 9`, `R = 1/4`, `ε = 1/8`): any `(1 - 1/4 - 1/8, 2, L)`-list-recoverable code
satisfies `4 = 2 ^ ⌊R / ε⌋₊ ≤ L`. -/
theorem theorem_5_1_nonvacuous_ell_two_rat :
    let α : Fin 36 → ℚ := fun i ↦ (i.1 : ℚ)
    let C : TauCeti.LinearCode ℚ (Fin 36) := TauCeti.reedSolomonCode α 9
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 8
    HasRate C R ∧
      0 < ε ∧ R + ε < 1 ∧ 2 * R / ε ^ 2 < (36 : ℝ) ∧
      ∀ L : ℕ, IsListRecoverable (C : Set (Fin 36 → ℚ)) (1 - R - ε) 2 L → 4 ≤ L := by
  dsimp only
  let α : Fin 36 → ℚ := fun i ↦ (i.1 : ℚ)
  have hα : Function.Injective α := fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  have hfin : Module.finrank ℚ (TauCeti.reedSolomonCode α 9) = 9 :=
    TauCeti.finrank_reedSolomonCode hα (by simp)
  have hC : HasRate (TauCeti.reedSolomonCode α 9) (1 / 4 : ℝ) := by
    refine hasRate_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    rw [codeRate_def, hfin, Fintype.card_fin]
    norm_num
  refine ⟨hC, by norm_num, by norm_num, by norm_num, fun L hrec ↦ ?_⟩
  have hlb := theorem_5_1_of_hasRate (TauCeti.reedSolomonCode α 9) hC (by norm_num) (by norm_num)
    (by omega) ⟨({0, 1} : Finset ℚ), by decide⟩ (by norm_num) hrec
  have hexp : ⌊(1 / 4 : ℝ) / (1 / 8 : ℝ)⌋₊ = 2 := by
    have : (1 / 4 : ℝ) / (1 / 8 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [hexp] at hlb
  simpa using hlb

end SharpnessAtEllEqOne

/-! ### Proposition 5.2: Linearly Independent Codewords in a List-Recovery Ball -/

section Proposition52

/-- In the parameter regime of Proposition 5.2 (`0 < ε`, `R + ε < 1`, `1 ≤ ℓ`, and
`m = ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1`), we always have `ℓ ≤ m`. -/
theorem ell_le_sub_one_ceil_of_add_lt_one {m ℓ : ℕ} {R ε : ℝ}
    (hε0 : 0 < ε) (hRε : R + ε < 1) (hℓ1 : 1 ≤ ℓ)
    (hm : m = ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1) :
    ℓ ≤ m := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hlt : (ℓ : ℝ) < (1 - R) * (ℓ : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith
  have hceil_lt : (ℓ : ℝ) < (⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ : ℝ) :=
    hlt.trans_le (Nat.le_ceil _)
  have hnat_lt : ℓ < ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ := by exact_mod_cast hceil_lt
  omega

-- Proposition 5.2 (`\label{pr:lb}`, `main.tex` lines 394–405).
/-- Proposition 5.2 (`\label{pr:lb}`, `main.tex` lines 394–405): let `C` be a linear code in
`Fin n → F` of dimension `k` over an arbitrary field `F` containing a subset of cardinality `ℓ`.
For any `1 ≤ ℓ ≤ m ≤ k` (in particular, `m = ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1` when `0 < ε` and
`R + ε < 1`), if
`⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ (if ℓ = 1 then k - 1 else k) + ((n - k) * ℓ) / m`,
then there exist input lists `S : Fin n → Finset F` with `∀ j, (S j).card = ℓ` and an
`F`-linearly independent family `v : Fin m → (Fin n → F)` such that for every `r : Fin m`,
`v r ∈ (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S`. -/
theorem proposition_5_2_linearIndependent_in_listRecoveryBall
    {F : Type*} [Field F] [DecidableEq F]
    {n k m ℓ : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hℓ1 : 1 ≤ ℓ) (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hℓm : ℓ ≤ m) (hmk : m ≤ k)
    (hagr :
      ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤
        (if ℓ = 1 then k - 1 else k) + ((n - k) * ℓ) / m) :
    ∃ (S : Fin n → Finset F) (v : Fin m → (Fin n → F)),
      (∀ j : Fin n, (S j).card = ℓ) ∧
      LinearIndependent F v ∧
      ∀ r : Fin m, v r ∈ (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨A, hA_card⟩ := hℓF
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hs_card : s.toFinset.card = k := by
    rw [← Set.ncard_eq_toFinset_card', hs.ncard_eq_finrank, hdim]
  have hsc_card : (s.toFinsetᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
  let es : Fin k ≃ s :=
    (s.toFinset.equivFinOfCardEq hs_card).symm.trans (toFinsetEquiv s)
  let ec : (s.toFinsetᶜ : Finset (Fin n)) ≃ Fin (n - k) :=
    (s.toFinsetᶜ : Finset (Fin n)).equivFinOfCardEq hsc_card
  let φ : (Fin k → F) ≃ₗ[F] C :=
    (LinearEquiv.funCongrLeft F F es.symm).trans hs.equiv.symm
  have hφ_apply : ∀ (y : Fin k → F) (idx : Fin k),
      (φ y : Fin n → F) (es idx).1 = y idx := by
    intro y idx
    simp [φ]
  let emb_m : Fin m ↪ Fin k := Fin.castLEEmb hmk
  let v_code : Fin m → C := fun r ↦ φ (Pi.single (emb_m r) 1)
  let v : Fin m → (Fin n → F) := fun r ↦ (v_code r : Fin n → F)
  have hv_mem_code : ∀ r : Fin m, v r ∈ (C : Set (Fin n → F)) := fun r ↦ (v_code r).2
  have hv_li : LinearIndependent F v := by
    have hli_single :
        LinearIndependent F (fun r : Fin m ↦ (Pi.single (emb_m r) (1 : F) : Fin k → F)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg r
      have heval := congrFun hg (emb_m r)
      simpa [Finset.sum_apply, Pi.single_apply, emb_m.injective.eq_iff] using heval
    have hli_code : LinearIndependent F v_code :=
      φ.toLinearMap.linearIndependent_iff (LinearEquiv.ker φ) |>.mpr hli_single
    exact C.subtype.linearIndependent_iff C.ker_subtype |>.mpr hli_code
  -- Construct initial input lists `S₀ : Fin n → Finset F` of size `≤ ℓ`, then extend to `ℓ`.
  let S₀ : Fin n → Finset F := fun j ↦
    if hjs : j ∈ s.toFinset then
      if ℓ = 1 then ({0} : Finset F) else ({0, 1} : Finset F)
    else
      let u : Fin (n - k) := ec ⟨j, Finset.mem_compl.mpr hjs⟩
      Finset.univ.image
        (fun a : Fin ℓ ↦ v ⟨(u.1 * ℓ + a.1) % m, Nat.mod_lt _ hm1⟩ j)
  have hS₀_card : ∀ j : Fin n, (S₀ j).card ≤ ℓ := by
    intro j
    dsimp [S₀]
    split_ifs with hjs h1
    · simp [h1]
    · have h2 : 2 ≤ ℓ := by omega
      exact Finset.card_le_two.trans h2
    · exact Finset.card_image_le.trans (by simp)
  have hex_S : ∀ j : Fin n, ∃ T : Finset F, S₀ j ⊆ T ∧ T.card = ℓ :=
    fun j ↦ exists_finset_superset_card_eq_of_exists (hS₀_card j) hA_card
  choose S hS₀_sub hS_card using hex_S
  -- Set of information-set coordinates where `v r` agrees with `S`.
  let s_agr : Fin m → Finset (Fin n) := fun r ↦
    if ℓ = 1 then s.toFinset.erase (es (emb_m r)).1 else s.toFinset
  have hs_agr_sub : ∀ r : Fin m, s_agr r ⊆ s.toFinset := by
    intro r
    dsimp [s_agr]
    split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have hs_agr_card : ∀ r : Fin m, (s_agr r).card = if ℓ = 1 then k - 1 else k := by
    intro r
    dsimp [s_agr]
    split_ifs
    · have hmem : (es (emb_m r)).1 ∈ s.toFinset :=
        Set.mem_toFinset.mpr (es (emb_m r)).2
      rw [Finset.card_erase_of_mem hmem, hs_card]
    · exact hs_card
  have hv_agree_s : ∀ r : Fin m, s_agr r ⊆ agr (v r) S := by
    intro r j hj
    rw [InformationTheory.mem_agreementFinset]
    have hjs : j ∈ s.toFinset := hs_agr_sub r hj
    have hjs_set : j ∈ s := Set.mem_toFinset.mp hjs
    let idx : Fin k := es.symm ⟨j, hjs_set⟩
    have hj_eq : (es idx).1 = j := by
      dsimp [idx]
      rw [Equiv.apply_symm_apply]
    have heval : v r j = (Pi.single (emb_m r) (1 : F) : Fin k → F) idx := by
      dsimp [v, v_code]
      rw [← hj_eq, hφ_apply]
    apply hS₀_sub j
    dsimp [S₀]
    simp only [hjs, ↓reduceDIte]
    by_cases h1 : ℓ = 1
    · simp only [h1, ↓reduceIte]
      have hne_coord : j ≠ (es (emb_m r)).1 := by
        dsimp [s_agr] at hj
        simp only [h1, ↓reduceIte] at hj
        exact (Finset.mem_erase.mp hj).1
      have hne_idx : idx ≠ emb_m r := by
        intro hEq
        exact hne_coord (by rw [← hj_eq, hEq])
      rw [heval, Pi.single_eq_of_ne hne_idx]
      simp
    · simp only [h1, ↓reduceIte, heval]
      by_cases hEq : idx = emb_m r
      · simp [hEq]
      · simp [Pi.single_eq_of_ne hEq]
  -- Count agreements of `v r` on `s.toFinsetᶜ`.
  have hv_mem_ball : ∀ r : Fin m, v r ∈ listRecoveryBall (1 - R - ε) S := by
    intro r
    rw [InformationTheory.mem_listRecoveryBall, Fintype.card_fin]
    set t : ℕ := ((n - k) * ℓ) / m
    have h_z_lt : ∀ q' : Fin t, q'.1 * m + r.1 < (n - k) * ℓ := by
      intro q'
      have hq' : q'.1 + 1 ≤ t := q'.2
      have htm : t * m ≤ (n - k) * ℓ := Nat.div_mul_le_self ((n - k) * ℓ) m
      calc
        q'.1 * m + r.1 < q'.1 * m + m := Nat.add_lt_add_left r.2 _
        _ = (q'.1 + 1) * m := by ring
        _ ≤ t * m := Nat.mul_le_mul_right m hq'
        _ ≤ (n - k) * ℓ := htm
    let u_of : Fin t → Fin (n - k) := fun q' ↦
      ⟨(q'.1 * m + r.1) / ℓ, Nat.div_lt_of_lt_mul (by linarith [h_z_lt q'])⟩
    let j_of : Fin t → Fin n := fun q' ↦ (ec.symm (u_of q')).1
    have hj_of_not_mem_s : ∀ q' : Fin t, j_of q' ∉ s.toFinset := by
      intro q'
      exact Finset.mem_compl.mp (ec.symm (u_of q')).2
    have hj_of_mem_agr : ∀ q' : Fin t, j_of q' ∈ agr (v r) S := by
      intro q'
      rw [InformationTheory.mem_agreementFinset]
      apply hS₀_sub (j_of q')
      have hnot := hj_of_not_mem_s q'
      simp only [S₀, hnot, ↓reduceDIte]
      have hec_eq : ec ⟨j_of q', Finset.mem_compl.mpr (hj_of_not_mem_s q')⟩ = u_of q' := by
        dsimp [j_of]
        exact ec.apply_symm_apply (u_of q')
      rw [hec_eq]
      let a_q' : Fin ℓ := ⟨(q'.1 * m + r.1) % ℓ, Nat.mod_lt _ hℓ1⟩
      have hmod_eq : ((u_of q').1 * ℓ + a_q'.1) % m = r.1 := by
        dsimp [u_of, a_q']
        have hdiv_mod : ((q'.1 * m + r.1) / ℓ) * ℓ + (q'.1 * m + r.1) % ℓ = q'.1 * m + r.1 := by
          rw [mul_comm _ ℓ, Nat.div_add_mod]
        rw [hdiv_mod, mul_comm q'.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hfin_eq : (⟨((u_of q').1 * ℓ + a_q'.1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = r :=
        Fin.ext hmod_eq
      exact Finset.mem_image.mpr ⟨a_q', Finset.mem_univ a_q', by rw [hfin_eq]⟩
    have hj_of_inj : Function.Injective j_of := by
      intro q₁ q₂ hEq
      have hu_eq : u_of q₁ = u_of q₂ :=
        ec.symm.injective (Subtype.ext hEq)
      have hdiv_eq : (q₁.1 * m + r.1) / ℓ = (q₂.1 * m + r.1) / ℓ :=
        congrArg Fin.val hu_eq
      have h_strict : ∀ {a b : ℕ}, a < b → (a * m + r.1) / ℓ < (b * m + r.1) / ℓ := by
        intro a b hab
        have hab1 : a + 1 ≤ b := hab
        have hle : a * m + r.1 + ℓ ≤ b * m + r.1 := by
          calc
            a * m + r.1 + ℓ ≤ a * m + r.1 + m := Nat.add_le_add_left hℓm _
            _ = (a + 1) * m + r.1 := by ring
            _ ≤ b * m + r.1 := Nat.add_le_add_right (Nat.mul_le_mul_right m hab1) r.1
        have hdiv_le : (a * m + r.1) / ℓ + 1 ≤ (b * m + r.1) / ℓ := by
          rw [← Nat.add_div_right (a * m + r.1) hℓ1]
          exact Nat.div_le_div_right hle
        omega
      rcases lt_trichotomy q₁.1 q₂.1 with hlt | hval | hgt
      · exact (ne_of_lt (h_strict hlt) hdiv_eq).elim
      · exact Fin.ext hval
      · exact (ne_of_gt (h_strict hgt) hdiv_eq).elim
    let T_comp : Finset (Fin n) := Finset.univ.image j_of
    have hT_card : T_comp.card = t := by
      dsimp [T_comp]
      rw [Finset.card_image_of_injective _ hj_of_inj, Finset.card_univ, Fintype.card_fin]
    have hdisj_T : Disjoint (s_agr r) T_comp := by
      rw [Finset.disjoint_right]
      intro j hjT
      rcases Finset.mem_image.mp hjT with ⟨q', _, rfl⟩
      intro hj_agr
      exact hj_of_not_mem_s q' (hs_agr_sub r hj_agr)
    have hsub_union : s_agr r ∪ T_comp ⊆ agr (v r) S := by
      intro j hj
      rcases Finset.mem_union.mp hj with hjs | hjT
      · exact hv_agree_s r hjs
      · rcases Finset.mem_image.mp hjT with ⟨q', _, rfl⟩
        exact hj_of_mem_agr q'
    have hcard_union : (s_agr r ∪ T_comp).card = (if ℓ = 1 then k - 1 else k) + t := by
      rw [Finset.card_union_of_disjoint hdisj_T, hs_agr_card r, hT_card]
    have hagr_ge : (if ℓ = 1 then k - 1 else k) + t ≤ (agr (v r) S).card := by
      rw [← hcard_union]
      exact Finset.card_le_card hsub_union
    have hceil_le : ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤ (agr (v r) S).card :=
      hagr.trans hagr_ge
    have hreal_le :
        (1 - (1 - R - ε)) * (n : ℝ) ≤ (⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ : ℝ) :=
      Nat.le_ceil _
    exact hreal_le.trans (by exact_mod_cast hceil_le)
  exact ⟨S, v, hS_card, hv_li, fun r ↦ ⟨hv_mem_code r, hv_mem_ball r⟩⟩

/-- Literal `HasRate` + large-`n` form of Proposition 5.2 (`\label{pr:lb}`, `main.tex`
lines 394–405): for any linear code `C : TauCeti.LinearCode F (Fin n)` of rate `R ∈ (0, 1)` over
a field `F` containing a subset of cardinality `ℓ ≥ 1`, if `0 < ε` with `R + ε < 1`,
`m = ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1`, `(m : ℝ) / R ≤ n`, and
`2 / ((1 - R) * (ℓ : ℝ) / (m : ℝ) - ε) ≤ n`, then there exists a `(1 - R - ε)`-radius
`ℓ`-list-recovery ball containing `m` linearly independent codewords of `C`. -/
theorem proposition_5_2_of_hasRate
    {F : Type*} [Field F] [DecidableEq F]
    {n m ℓ : ℕ} {R ε : ℝ}
    (C : TauCeti.LinearCode F (Fin n))
    (hC : HasRate C R)
    (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hℓ1 : 1 ≤ ℓ) (hℓF : ∃ A : Finset F, A.card = ℓ)
    (hm : m = ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1)
    (hn_mk : (m : ℝ) / R ≤ (n : ℝ))
    (hn_gap : 2 / ((1 - R) * (ℓ : ℝ) / (m : ℝ) - ε) ≤ (n : ℝ)) :
    ∃ (S : Fin n → Finset F) (v : Fin m → (Fin n → F)),
      (∀ j : Fin n, (S j).card = ℓ) ∧
      LinearIndependent F v ∧
      ∀ r : Fin m, v r ∈ (C : Set (Fin n → F)) ∩ listRecoveryBall (1 - R - ε) S := by
  have hℓm : ℓ ≤ m := ell_le_sub_one_ceil_of_add_lt_one hε0 hRε hℓ1 hm
  have hm1 : 1 ≤ m := hℓ1.trans hℓm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨hR0, -, hrate_eq⟩ := hasRate_iff.mp hC
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 : codeRate C = 0 := by simp [codeRate_def]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let k : ℕ := Module.finrank F C
  have hk_eq : (k : ℝ) = R * (n : ℝ) := by
    have hrate : (k : ℝ) / (n : ℝ) = R := by
      simpa [codeRate_def, k, Fintype.card_fin] using hrate_eq
    exact (div_eq_iff hn_pos.ne').mp hrate
  have hmk : m ≤ k := by
    have hm_le_real : (m : ℝ) ≤ (k : ℝ) := by
      rw [hk_eq]
      exact ((div_le_iff₀ hR0).mp hn_mk).trans_eq (mul_comm _ _)
    exact_mod_cast hm_le_real
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hkn : k ≤ n := by
    have hle : Module.finrank F C ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le C
    simpa [k] using hle
  have hm_lt : (m : ℝ) < (1 - R) * (ℓ : ℝ) / ε := by
    have hpos_ceil : 1 ≤ ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ := by omega
    have hceil_lt : (⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ : ℝ) < (1 - R) * (ℓ : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hε0.le)
    have hm_cast : (m : ℝ) + 1 = (⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ : ℝ) := by
      rw [hm]
      exact_mod_cast Nat.sub_add_cancel hpos_ceil
    linarith
  have hδ_pos : 0 < (1 - R) * (ℓ : ℝ) / (m : ℝ) - ε := by
    have hmε : (m : ℝ) * ε < (1 - R) * (ℓ : ℝ) := (lt_div_iff₀ hε0).mp hm_lt
    have h1 : ε < (1 - R) * (ℓ : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr (by linarith)
    linarith
  have hdiv_gt :
      (((n - k) * ℓ : ℕ) : ℝ) / (m : ℝ) - 1 < ((((n - k) * ℓ) / m : ℕ) : ℝ) := by
    have hlt_nat : (n - k) * ℓ < (((n - k) * ℓ) / m + 1) * m := by
      rw [mul_comm (((n - k) * ℓ) / m + 1) m]
      exact Nat.lt_mul_div_succ ((n - k) * ℓ) hm1
    have hlt_real :
        (((n - k) * ℓ : ℕ) : ℝ) < ((((n - k) * ℓ) / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
      have hcast :
          (((n - k) * ℓ : ℕ) : ℝ) < ((((n - k) * ℓ) / m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hlt_nat
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith
    have hlt_div : (((n - k) * ℓ : ℕ) : ℝ) / (m : ℝ) < ((((n - k) * ℓ) / m : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hm_pos]
      linarith
    linarith
  have hn_k_cast : (((n - k) * ℓ : ℕ) : ℝ) = (1 - R) * (n : ℝ) * (ℓ : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hkn, hk_eq]
    ring
  have hif_ge : (k : ℝ) - 1 ≤ ((if ℓ = 1 then k - 1 else k : ℕ) : ℝ) := by
    split_ifs
    · rw [Nat.cast_sub hk1, Nat.cast_one]
    · linarith
  have hgap2 : 2 ≤ ((1 - R) * (ℓ : ℝ) / (m : ℝ) - ε) * (n : ℝ) :=
    ((div_le_iff₀ hδ_pos).mp hn_gap).trans_eq (mul_comm _ _)
  have hlt_agr :
      (1 - (1 - R - ε)) * (n : ℝ) <
        (((if ℓ = 1 then k - 1 else k) + ((n - k) * ℓ) / m : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    rw [hn_k_cast] at hdiv_gt
    have hcomb :
        (R + ε) * (n : ℝ) ≤
          (R * (n : ℝ) - 1) + ((1 - R) * (n : ℝ) * (ℓ : ℝ) / (m : ℝ) - 1) := by
      nlinarith [show (1 - R) * (n : ℝ) * (ℓ : ℝ) / (m : ℝ) =
        ((1 - R) * (ℓ : ℝ) / (m : ℝ)) * (n : ℝ) by ring]
    have h1 : (1 - (1 - R - ε)) * (n : ℝ) = (R + ε) * (n : ℝ) := by ring
    linarith [h1, hif_ge, hk_eq, hdiv_gt, hcomb]
  have hagr :
      ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊ ≤
        (if ℓ = 1 then k - 1 else k) + ((n - k) * ℓ) / m :=
    Nat.ceil_le.mpr hlt_agr.le
  exact proposition_5_2_linearIndependent_in_listRecoveryBall
    C rfl hℓ1 hℓF hℓm hmk hagr

/-- Joint non-vacuity witness for Proposition 5.2 (`F = ZMod 13`, `R = 1/4`, `ε = 1/2`, `ℓ = 2`,
`m = 2`, `n = 12`, `k = 3`, Reed–Solomon code `TauCeti.reedSolomonCode α 3`). -/
theorem proposition_5_2_nonvacuous_zmod_13 :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let F := ZMod 13
    let α : Fin 12 → F := fun i ↦ (i.1 : F)
    let C : TauCeti.LinearCode F (Fin 12) := TauCeti.reedSolomonCode α 3
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let ℓ : ℕ := 2
    let m : ℕ := ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1
    HasRate C R ∧ m = 2 ∧
      ∃ (S : Fin 12 → Finset F) (v : Fin m → (Fin 12 → F)),
        (∀ j : Fin 12, (S j).card = ℓ) ∧
        LinearIndependent F v ∧
        ∀ r : Fin m, v r ∈ (C : Set (Fin 12 → F)) ∩ listRecoveryBall (1 - R - ε) S := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  dsimp only
  let α : Fin 12 → ZMod 13 := fun i ↦ (i.1 : ZMod 13)
  have hα : Function.Injective α := by
    intro i j h
    have hi : i.1 < 13 := by omega
    have hj : j.1 < 13 := by omega
    have hval := congrArg ZMod.val h
    simp only [α, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext hval
  have hfin : Module.finrank (ZMod 13) (TauCeti.reedSolomonCode α 3) = 3 :=
    TauCeti.finrank_reedSolomonCode hα (by simp)
  have hC : HasRate (TauCeti.reedSolomonCode α 3) (1 / 4 : ℝ) := by
    refine hasRate_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    rw [codeRate_def, hfin, Fintype.card_fin]
    norm_num
  have hm_eq : ⌈(1 - (1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ)⌉₊ - 1 = 2 := by
    have h3 : (1 - (1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Nat.ceil_natCast]
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (by simp : 2 ≤ Fintype.card (ZMod 13))
  refine ⟨hC, hm_eq, ?_⟩
  exact proposition_5_2_of_hasRate (TauCeti.reedSolomonCode α 3) hC (by norm_num) (by norm_num)
    (by omega) ⟨A, hA⟩ rfl (by rw [hm_eq]; norm_num) (by rw [hm_eq]; norm_num)

/-- Joint non-vacuity witness for Proposition 5.2 in the `ℓ = 1` case over `ℚ` (`R = 1/4`,
`ε = 1/4`, `ℓ = 1`, `m = 2`, `n = 24`, `k = 6`). -/
theorem proposition_5_2_nonvacuous_ell_one_rat :
    let α : Fin 24 → ℚ := fun i ↦ (i.1 : ℚ)
    let C : TauCeti.LinearCode ℚ (Fin 24) := TauCeti.reedSolomonCode α 6
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 4
    let ℓ : ℕ := 1
    let m : ℕ := ⌈(1 - R) * (ℓ : ℝ) / ε⌉₊ - 1
    HasRate C R ∧ m = 2 ∧
      ∃ (S : Fin 24 → Finset ℚ) (v : Fin m → (Fin 24 → ℚ)),
        (∀ j : Fin 24, (S j).card = ℓ) ∧
        LinearIndependent ℚ v ∧
        ∀ r : Fin m, v r ∈ (C : Set (Fin 24 → ℚ)) ∩ listRecoveryBall (1 - R - ε) S := by
  dsimp only
  let α : Fin 24 → ℚ := fun i ↦ (i.1 : ℚ)
  have hα : Function.Injective α := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  have hfin : Module.finrank ℚ (TauCeti.reedSolomonCode α 6) = 6 :=
    TauCeti.finrank_reedSolomonCode hα (by simp)
  have hC : HasRate (TauCeti.reedSolomonCode α 6) (1 / 4 : ℝ) := by
    refine hasRate_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
    rw [codeRate_def, hfin, Fintype.card_fin]
    norm_num
  have hm_eq : ⌈(1 - (1 / 4 : ℝ)) * ((1 : ℕ) : ℝ) / (1 / 4 : ℝ)⌉₊ - 1 = 2 := by
    have h3 : (1 - (1 / 4 : ℝ)) * ((1 : ℕ) : ℝ) / (1 / 4 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Nat.ceil_natCast]
  refine ⟨hC, hm_eq, ?_⟩
  exact proposition_5_2_of_hasRate (TauCeti.reedSolomonCode α 6) hC (by norm_num) (by norm_num)
    le_rfl ⟨({0} : Finset ℚ), by simp⟩ rfl (by rw [hm_eq]; norm_num) (by rw [hm_eq]; norm_num)

end Proposition52

end Papers.arxiv_2502_13877

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Optimum 1-Step
   Majority-Logic Decoding of Binary Reed-Muller Codes", arXiv:2508.08736 (v3),
   https://arxiv.org/abs/2508.08736. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2508_08736.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery Sets of Binary Reed–Muller Codes

This module formalizes Section 4 of Hoang Ly and Emina Soljanin, *"Optimum 1-Step Majority-Logic
Decoding of Binary Reed–Muller Codes"* (`arXiv:2508.08736v3`): Reed's coset partition for highest-
order symbols (Theorem 3), the canonical `2^ℓ`-element kernel subspace recovery set for an order-`ℓ`
message symbol (Theorem 4), the uniqueness and `2^(r+1) - 2^ℓ` size lower bound for all other
minimal recovery sets (Theorem 5), the exact enumeration and `1`-design property of all
`(r+1)`-subspace complement recovery sets (Theorem 6), and the `ℓ = r` specialization (Remark 2).

## Main declarations

- `Papers.arxiv_2508_08736.rmKernelSubmodule`, `Papers.arxiv_2508_08736.rmKernelFinset`: the
  `ℓ`-dimensional linear subspace `𝒮` of coordinates supported inside `S` and its `Finset`.
- `Papers.arxiv_2508_08736.rmCosetFlatFinset`, `Papers.arxiv_2508_08736.thm_reed_decoding`:
  Reed's partition of `Fin m → ZMod 2` into `2^(m - r)` disjoint minimal recovery `r`-flats for an
  order-`r` message symbol (Theorem 3).
- `Papers.arxiv_2508_08736.recovery_set_kernel`: Theorem 4 (kernel recovery set of size `2^ℓ`
  containing `0`).
- `Papers.arxiv_2508_08736.recovery_set_size_lower_bound`,
  `Papers.arxiv_2508_08736.recovery_set_size_lt`,
  `Papers.arxiv_2508_08736.recovery_set_size_eq_lower_bound`: Theorem 5.
- `Papers.arxiv_2508_08736.rmPetalSubspaces`, `Papers.arxiv_2508_08736.rmPetalFinset`,
  `Papers.arxiv_2508_08736.rmPetalFamily`,
  `Papers.arxiv_2508_08736.mem_rmPetalFamily_iff_isMinimalRecoverySet`,
  `Papers.arxiv_2508_08736.rmPetalDesignBlocks`,
  `Papers.arxiv_2508_08736.recovery_set_count_and_design`: Theorem 6.
- `Papers.arxiv_2508_08736.remark_one_reed_specialization`: Remark 2 at `ℓ = r`.

## Source correspondence

- `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`, Section 4):
  - Theorem 3: `rmCosetFlatFinset`, `thm_reed_decoding`.
  - Theorem 4: `rmKernelSubmodule`, `rmKernelFinset`, `recovery_set_kernel`.
  - Theorem 5: `recovery_set_size_lower_bound`, `recovery_set_size_lt`,
    `recovery_set_size_eq_lower_bound` (for the `ℓ = r` sharp bound `2^r ≤ R.card` and the
    `RM(1, 3)` witness, see `README.md#formalization-notes` and `Examples.lean`).
  - Theorem 6: `rmPetalSubspaces`, `rmPetalFinset`, `rmPetalFamily`,
    `mem_rmPetalFamily_iff_isMinimalRecoverySet`, `rmPetalDesignBlocks`,
    `recovery_set_count_and_design` (at `ℓ = r`, `rmPetalFamily` counts the `qBinom 2 (m - r) 1`
    minimal recovery sets of size `2^r` other than `rmKernelFinset S.1`; see
    `README.md#formalization-notes`).
  - Remark 2: `remark_one_reed_specialization`.
-/

public section

namespace Papers.arxiv_2508_08736

/-! ### 1. Kernel subspace recovery set (Theorem 4) -/

section KernelRecoverySet

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma zmod2_vec_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 := by
  ext a
  rcases zmod2_eq_zero_or_one (v a) with h | h
  · simp only [Pi.add_apply, Pi.zero_apply, h]; decide
  · simp only [Pi.add_apply, Pi.zero_apply, h]; decide

/-- The `ℓ`-dimensional linear subspace `𝒮 ≤ Fin m → ZMod 2` consisting of vectors vanishing outside
`S : Finset (Fin m)`. -/
def rmKernelSubmodule {m : ℕ} (S : Finset (Fin m)) : Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {x | ∀ j ∉ S, x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx j hj := by simp [hx j hj]

/-- Definitional carrier formula for `rmKernelSubmodule`. -/
theorem rmKernelSubmodule_def {m : ℕ} (S : Finset (Fin m)) :
    (rmKernelSubmodule S : Set (Fin m → ZMod 2)) = {x | ∀ j ∉ S, x j = 0} := (rfl)

/-- Membership criterion for `rmKernelSubmodule`. -/
@[simp, grind =]
theorem mem_rmKernelSubmodule_iff {m : ℕ} {S : Finset (Fin m)} {x : Fin m → ZMod 2} :
    x ∈ rmKernelSubmodule S ↔ ∀ j ∉ S, x j = 0 := Iff.rfl

/-- As sets, `rmKernelSubmodule S` equals the coordinate-zero flat `TauCeti.coordZeroFlat Sᶜ`. -/
theorem coe_rmKernelSubmodule_eq_coordZeroFlat {m : ℕ} (S : Finset (Fin m)) :
    (rmKernelSubmodule S : Set (Fin m → ZMod 2)) =
      (TauCeti.coordZeroFlat Sᶜ : Set (Fin m → ZMod 2)) := by
  ext x
  simp

/-- `rmKernelSubmodule S` is the direction of `TauCeti.coordZeroFlat Sᶜ`. -/
theorem rmKernelSubmodule_eq_direction_coordZeroFlat {m : ℕ} (S : Finset (Fin m)) :
    rmKernelSubmodule S = (TauCeti.coordZeroFlat Sᶜ).direction := by
  ext x
  have hz : (0 : Fin m → ZMod 2) ∈ TauCeti.coordZeroFlat Sᶜ := fun _ _ ↦ rfl
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hz]
  simp

/-- The dimension of `rmKernelSubmodule S` equals `S.card`. -/
@[simp]
theorem finrank_rmKernelSubmodule {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank (ZMod 2) (rmKernelSubmodule S) = S.card := by
  rw [rmKernelSubmodule_eq_direction_coordZeroFlat, TauCeti.finrank_direction_coordZeroFlat,
    Finset.card_compl, Fintype.card_fin]
  have hle : S.card ≤ m := by
    simpa using Finset.card_le_univ S
  omega

/-- Finite point set corresponding to `rmKernelSubmodule S`. -/
noncomputable def rmKernelFinset {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m → ZMod 2) :=
  let _ := Classical.decPred fun x : Fin m → ZMod 2 ↦ x ∈ rmKernelSubmodule S
  Finset.univ.filter fun x ↦ x ∈ rmKernelSubmodule S

/-- Definitional formula for `rmKernelFinset`. -/
theorem rmKernelFinset_def {m : ℕ} (S : Finset (Fin m)) :
    rmKernelFinset S =
      (let _ := Classical.decPred fun x : Fin m → ZMod 2 ↦ x ∈ rmKernelSubmodule S
       Finset.univ.filter fun x ↦ x ∈ rmKernelSubmodule S) := (rfl)

/-- Membership criterion for `rmKernelFinset`. -/
@[simp, grind =]
theorem mem_rmKernelFinset_iff {m : ℕ} {S : Finset (Fin m)} {x : Fin m → ZMod 2} :
    x ∈ rmKernelFinset S ↔ ∀ j ∉ S, x j = 0 := by
  classical
  simp [rmKernelFinset_def]

/-- The origin `0` always belongs to `rmKernelFinset S`. -/
theorem zero_mem_rmKernelFinset {m : ℕ} (S : Finset (Fin m)) :
    (0 : Fin m → ZMod 2) ∈ rmKernelFinset S := by
  simp

/-- Coercion of `rmKernelFinset S` to a set equals `(rmKernelSubmodule S : Set _)`. -/
theorem coe_rmKernelFinset {m : ℕ} (S : Finset (Fin m)) :
    (rmKernelFinset S : Set (Fin m → ZMod 2)) = (rmKernelSubmodule S : Set (Fin m → ZMod 2)) := by
  ext x; simp

/-- Cardinality of `rmKernelFinset S` is `2 ^ S.card`. -/
@[simp]
theorem card_rmKernelFinset {m : ℕ} (S : Finset (Fin m)) :
    (rmKernelFinset S).card = 2 ^ S.card := by
  have hnc : (rmKernelFinset S : Set (Fin m → ZMod 2)).ncard = 2 ^ S.card := by
    rw [coe_rmKernelFinset, coe_rmKernelSubmodule_eq_coordZeroFlat,
      TauCeti.ncard_affineSubspace_eq_pow_finrank_direction
        (L := TauCeti.coordZeroFlat Sᶜ) (TauCeti.coordAffineSubspace_nonempty _ _),
      TauCeti.finrank_direction_coordZeroFlat, Finset.card_compl, Fintype.card_fin]
    have hle : S.card ≤ m := by
      simpa using Finset.card_le_univ S
    congr 1; omega
  simpa [Set.ncard_coe_finset] using hnc

private lemma dotProduct_flatIndicator_finset_self {ι : Type*} [Fintype ι]
    (f : ι → ZMod 2) (R : Finset ι) :
    ∑ x ∈ R, f x = f ⬝ᵥ TauCeti.flatIndicator (ZMod 2) (R : Set ι) := by
  classical
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
  have h1 : (∑ x ∈ Finset.univ.filter (· ∈ R),
      f x * TauCeti.flatIndicator (ZMod 2) (R : Set ι) x) = ∑ x ∈ R, f x := by
    have hf : Finset.univ.filter (· ∈ R) = R := by ext x; simp
    rw [hf]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [TauCeti.flatIndicator_of_mem (Finset.mem_coe.mpr hx), mul_one]
  have h2 : (∑ x ∈ Finset.univ.filter (· ∉ R),
      f x * TauCeti.flatIndicator (ZMod 2) (R : Set ι) x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [TauCeti.flatIndicator_of_notMem (Finset.mem_filter.mp hx).2, mul_zero]
  rw [h1, h2, add_zero]

private lemma disjoint_compl_and_union_compl_iff {m : ℕ} (T S : Finset (Fin m)) :
    (Disjoint T Sᶜ ∧ T ∪ Sᶜ = Finset.univ) ↔ T = S := by
  constructor
  · rintro ⟨hd, hu⟩
    ext j
    constructor
    · intro hjT
      by_contra hjS
      exact Finset.disjoint_left.mp hd hjT (Finset.mem_compl.mpr hjS)
    · intro hjS
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ j) with hjT | hjc
      · exact hjT
      · exact False.elim (Finset.mem_compl.mp hjc hjS)
  · rintro rfl
    exact ⟨disjoint_compl_right, Finset.union_compl _⟩

/-- The columns of `rmGenMatrix r m` indexed by `rmKernelFinset S.1` sum to `Pi.single S 1`. -/
theorem sum_col_rmGenMatrix_rmKernelFinset {r m : ℕ}
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    ∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x = Pi.single S 1 := by
  rw [sum_col_rmGenMatrix_eq_single_iff]
  intro T
  rw [dotProduct_flatIndicator_finset_self]
  have hcoe : (rmKernelFinset S.1 : Set (Fin m → ZMod 2)) =
      (TauCeti.coordZeroFlat S.1ᶜ : Set (Fin m → ZMod 2)) := by
    rw [coe_rmKernelFinset, coe_rmKernelSubmodule_eq_coordZeroFlat]
  rw [hcoe, dotProduct_rmSubsetMonomial_coordZeroFlat]
  simp only [disjoint_compl_and_union_compl_iff T.1 S.1]
  by_cases hTS : T = S
  · simp [hTS]
  · have hval : T.1 ≠ S.1 := fun h ↦ hTS (Subtype.ext h)
    simp [hTS, hval]

/-- `rmKernelFinset S.1` is a recovery set for `S` in `rmGenMatrix r m`. -/
theorem isRecoverySet_rmKernelFinset {r m : ℕ} (S : {S : Finset (Fin m) // S.card ≤ r}) :
    TauCeti.IsRecoverySet (rmGenMatrix r m) S (rmKernelFinset S.1) :=
  TauCeti.isRecoverySet_of_sum_col_eq (sum_col_rmGenMatrix_rmKernelFinset S)

private lemma symmDiff_sum_col_eq_zero {r m : ℕ} {S : {S : Finset (Fin m) // S.card ≤ r}}
    {R₁ R₂ : Finset (Fin m → ZMod 2)}
    (hR₁ : ∑ x ∈ R₁, (rmGenMatrix r m).col x = Pi.single S 1)
    (hR₂ : ∑ x ∈ R₂, (rmGenMatrix r m).col x = Pi.single S 1) :
    ∑ x ∈ symmDiff R₁ R₂, (rmGenMatrix r m).col x = 0 := by
  classical
  have hdisj : Disjoint (R₁ \ R₂) (R₂ \ R₁) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have hsum : (∑ x ∈ symmDiff R₁ R₂, (rmGenMatrix r m).col x) =
      (∑ x ∈ R₁, (rmGenMatrix r m).col x) + ∑ x ∈ R₂, (rmGenMatrix r m).col x := by
    rw [Finset.symmDiff_def, Finset.sum_union hdisj]
    have h1 : (∑ x ∈ R₁ \ R₂, (rmGenMatrix r m).col x) +
        ∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x = ∑ x ∈ R₁, (rmGenMatrix r m).col x := by
      rw [← show R₁ \ (R₁ ∩ R₂) = R₁ \ R₂ by ext x; simp,
        Finset.sum_sdiff Finset.inter_subset_left]
    have h2 : (∑ x ∈ R₂ \ R₁, (rmGenMatrix r m).col x) +
        ∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x = ∑ x ∈ R₂, (rmGenMatrix r m).col x := by
      rw [← show R₂ \ (R₁ ∩ R₂) = R₂ \ R₁ by ext x; simp,
        Finset.sum_sdiff Finset.inter_subset_right]
    calc (∑ x ∈ R₁ \ R₂, (rmGenMatrix r m).col x) + ∑ x ∈ R₂ \ R₁, (rmGenMatrix r m).col x
        = (∑ x ∈ R₁ \ R₂, (rmGenMatrix r m).col x) + ∑ x ∈ R₂ \ R₁, (rmGenMatrix r m).col x +
            (∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x +
              ∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x) := by
          rw [zmod2_vec_add_self, add_zero]
      _ = ((∑ x ∈ R₁ \ R₂, (rmGenMatrix r m).col x) + ∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x) +
            ((∑ x ∈ R₂ \ R₁, (rmGenMatrix r m).col x) +
              ∑ x ∈ R₁ ∩ R₂, (rmGenMatrix r m).col x) := by ac_rfl
      _ = (∑ x ∈ R₁, (rmGenMatrix r m).col x) + ∑ x ∈ R₂, (rmGenMatrix r m).col x := by
          rw [h1, h2]
  rw [hsum, hR₁, hR₂, zmod2_vec_add_self]

private lemma two_pow_succ_le_card_symmDiff {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} {R₁ R₂ : Finset (Fin m → ZMod 2)} (hne : R₁ ≠ R₂)
    (hR₁ : ∑ x ∈ R₁, (rmGenMatrix r m).col x = Pi.single S 1)
    (hR₂ : ∑ x ∈ R₂, (rmGenMatrix r m).col x = Pi.single S 1) :
    2 ^ (r + 1) ≤ (symmDiff R₁ R₂).card := by
  let D : Finset (Fin m → ZMod 2) := symmDiff R₁ R₂
  have hcol0 : ∑ x ∈ D, (rmGenMatrix r m).col x = 0 := symmDiff_sum_col_eq_zero hR₁ hR₂
  have hdual : TauCeti.flatIndicator (ZMod 2) (D : Set (Fin m → ZMod 2)) ∈
      Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :=
    (mem_euclideanDual_reedMullerCode_iff_sum_col_eq_zero r m D).mpr hcol0
  have hnonempty : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x
    by_contra hiff
    have hx : x ∈ D := by
      simp only [D, Finset.mem_symmDiff]
      tauto
    rw [hemp] at hx
    exact Finset.notMem_empty x hx
  rcases hnonempty with ⟨x₀, hx₀⟩
  have hnz : TauCeti.flatIndicator (ZMod 2) (D : Set (Fin m → ZMod 2)) ≠ 0 := by
    intro hz
    have hpt := congrFun hz x₀
    rw [TauCeti.flatIndicator_of_mem (Finset.mem_coe.mpr hx₀)] at hpt
    exact one_ne_zero hpt
  have hmin := Set.hammingMinDist_le_hammingNorm
    (Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)).zero_mem hdual hnz
  rw [hammingMinDist_euclideanDual_reedMullerCode_binary hrm, TauCeti.hammingNorm_flatIndicator,
    Set.ncard_coe_finset] at hmin
  exact hmin

private lemma isMinimal_of_sum_col_of_card_le {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} {R : Finset (Fin m → ZMod 2)}
    (hsum : ∑ x ∈ R, (rmGenMatrix r m).col x = Pi.single S 1) (hcard : R.card ≤ 2 ^ r) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S R := by
  rw [TauCeti.isMinimalRecoverySet_iff]
  refine ⟨TauCeti.isRecoverySet_of_sum_col_eq hsum, fun R' hR'ss hR' ↦ ?_⟩
  obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
  have hR''ss : R'' ⊂ R := lt_of_le_of_lt hR''sub hR'ss
  have hne : R'' ≠ R := ne_of_lt hR''ss
  have hsymm_ge := two_pow_succ_le_card_symmDiff hrm hne hR''min.sum_col_eq hsum
  have hsymm_eq : symmDiff R'' R = R \ R'' := by
    rw [symmDiff_eq_sup_sdiff_inf]
    change (R'' ∪ R) \ (R'' ∩ R) = R \ R''
    rw [Finset.union_eq_right.mpr hR''ss.le, Finset.inter_eq_left.mpr hR''ss.le]
  have hlt : (R \ R'').card < R.card := by
    rw [Finset.card_sdiff_of_subset hR''ss.le]
    have hpos : 0 < R''.card := Finset.card_pos.mpr hR''min.nonempty
    have hle : R''.card ≤ R.card := Finset.card_le_card hR''ss.le
    omega
  have hpow2 : 2 ^ r < 2 ^ (r + 1) := by
    rw [pow_succ']
    have : 0 < 2 ^ r := Nat.pow_pos (by omega)
    omega
  rw [hsymm_eq] at hsymm_ge
  omega

/-- For `r + 1 ≤ m`, `rmKernelFinset S.1` is a minimal recovery set for `S`. -/
theorem isMinimalRecoverySet_rmKernelFinset {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (rmKernelFinset S.1) :=
  isMinimal_of_sum_col_of_card_le hrm (sum_col_rmGenMatrix_rmKernelFinset S)
    (by rw [card_rmKernelFinset]; exact Nat.pow_le_pow_right (by omega) S.2)

/-- **Theorem 4**: for `r + 1 ≤ m` and any message symbol `S` of order
`S.1.card`, `rmKernelFinset S.1` contains `0`, has cardinality `2 ^ S.1.card`, recovers `a S` by
summation, is a minimal recovery set, and coincides with the `S.1.card`-dimensional linear subspace
`rmKernelSubmodule S.1`. -/
theorem recovery_set_kernel {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    (0 : Fin m → ZMod 2) ∈ rmKernelFinset S.1 ∧
      (rmKernelFinset S.1).card = 2 ^ S.1.card ∧
      (∀ a : {T : Finset (Fin m) // T.card ≤ r} → ZMod 2,
        ∑ x ∈ rmKernelFinset S.1, rmEncode r m a x = a S) ∧
      TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (rmKernelFinset S.1) ∧
      (rmKernelFinset S.1 : Set (Fin m → ZMod 2)) = (rmKernelSubmodule S.1 : Set _) ∧
      Module.finrank (ZMod 2) (rmKernelSubmodule S.1) = S.1.card :=
  ⟨zero_mem_rmKernelFinset S.1, card_rmKernelFinset S.1,
    fun a ↦ sum_rmEncode_eq_of_sum_col_eq a (sum_col_rmGenMatrix_rmKernelFinset S),
    isMinimalRecoverySet_rmKernelFinset hrm S, coe_rmKernelFinset S.1,
    finrank_rmKernelSubmodule S.1⟩

end KernelRecoverySet

/-! ### 2. Reed's decoding partition (Theorem 3) -/

section ReedDecoding

/-- Lifting map embedding `b : {j : Fin m // j ∉ S} → ZMod 2` into `Fin m → ZMod 2` by setting
coordinates in `S` to `0`. -/
def rmCosetLift {m : ℕ} (S : Finset (Fin m)) (b : {j : Fin m // j ∉ S} → ZMod 2) :
    Fin m → ZMod 2 :=
  fun j ↦ if hj : j ∈ S then 0 else b ⟨j, hj⟩

/-- Definitional formula for `rmCosetLift`. -/
theorem rmCosetLift_def {m : ℕ} (S : Finset (Fin m)) (b : {j : Fin m // j ∉ S} → ZMod 2) :
    rmCosetLift S b = fun j ↦ if hj : j ∈ S then 0 else b ⟨j, hj⟩ := (rfl)

/-- Evaluation of `rmCosetLift` on coordinates outside `S`. -/
@[simp]
theorem rmCosetLift_apply_of_notMem {m : ℕ} (S : Finset (Fin m))
    (b : {j : Fin m // j ∉ S} → ZMod 2) {j : Fin m} (hj : j ∉ S) :
    rmCosetLift S b j = b ⟨j, hj⟩ := by
  simp [rmCosetLift_def, hj]

/-- The affine coset of `rmKernelSubmodule S` determined by `b : {j : Fin m // j ∉ S} → ZMod 2`. -/
def rmCosetFlatFinset {m : ℕ} (S : Finset (Fin m)) (b : {j : Fin m // j ∉ S} → ZMod 2) :
    Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun x ↦ ∀ j (hj : j ∉ S), x j = b ⟨j, hj⟩

/-- Definitional formula for `rmCosetFlatFinset`. -/
theorem rmCosetFlatFinset_def {m : ℕ} (S : Finset (Fin m))
    (b : {j : Fin m // j ∉ S} → ZMod 2) :
    rmCosetFlatFinset S b = Finset.univ.filter fun x ↦ ∀ j (hj : j ∉ S), x j = b ⟨j, hj⟩ := (rfl)

/-- Membership criterion for `rmCosetFlatFinset`. -/
@[simp, grind =]
theorem mem_rmCosetFlatFinset_iff {m : ℕ} {S : Finset (Fin m)}
    {b : {j : Fin m // j ∉ S} → ZMod 2} {x : Fin m → ZMod 2} :
    x ∈ rmCosetFlatFinset S b ↔ ∀ j (hj : j ∉ S), x j = b ⟨j, hj⟩ := by
  simp [rmCosetFlatFinset_def]

/-- As sets, `rmCosetFlatFinset S b` coincides with
`TauCeti.coordAffineSubspace Sᶜ (rmCosetLift S b)`. -/
theorem coe_rmCosetFlatFinset {m : ℕ} (S : Finset (Fin m))
    (b : {j : Fin m // j ∉ S} → ZMod 2) :
    (rmCosetFlatFinset S b : Set (Fin m → ZMod 2)) =
      (TauCeti.coordAffineSubspace Sᶜ (rmCosetLift S b) : Set (Fin m → ZMod 2)) := by
  ext x
  simp only [SetLike.mem_coe, mem_rmCosetFlatFinset_iff, TauCeti.mem_coordAffineSubspace_iff,
    Finset.mem_compl]
  exact ⟨fun h j hj ↦ (h j hj).trans (rmCosetLift_apply_of_notMem S b hj).symm,
    fun h j hj ↦ (h j hj).trans (rmCosetLift_apply_of_notMem S b hj)⟩

/-- At `b = 0`, `rmCosetFlatFinset S 0` is `rmKernelFinset S`. -/
@[simp]
theorem rmCosetFlatFinset_zero {m : ℕ} (S : Finset (Fin m)) :
    rmCosetFlatFinset S 0 = rmKernelFinset S := by
  ext x; simp

/-- Every coset flat `rmCosetFlatFinset S b` has cardinality `2 ^ S.card`. -/
@[simp]
theorem card_rmCosetFlatFinset {m : ℕ} (S : Finset (Fin m))
    (b : {j : Fin m // j ∉ S} → ZMod 2) :
    (rmCosetFlatFinset S b).card = 2 ^ S.card := by
  have hnc : (rmCosetFlatFinset S b : Set (Fin m → ZMod 2)).ncard = 2 ^ S.card := by
    rw [coe_rmCosetFlatFinset,
      TauCeti.ncard_affineSubspace_eq_pow_finrank_direction
        (L := TauCeti.coordAffineSubspace Sᶜ (rmCosetLift S b))
        (TauCeti.coordAffineSubspace_nonempty _ _),
      TauCeti.finrank_direction_coordAffineSubspace, Finset.card_compl, Fintype.card_fin]
    have hle : S.card ≤ m := by
      simpa using Finset.card_le_univ S
    congr 1; omega
  simpa [Set.ncard_coe_finset] using hnc

/-- Distinct cosets `rmCosetFlatFinset S b₁` and `rmCosetFlatFinset S b₂` are disjoint. -/
theorem pairwiseDisjoint_rmCosetFlatFinset {m : ℕ} (S : Finset (Fin m)) :
    Pairwise fun b₁ b₂ ↦ Disjoint (rmCosetFlatFinset S b₁) (rmCosetFlatFinset S b₂) := by
  intro b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext ⟨j, hj⟩
  exact ((mem_rmCosetFlatFinset_iff.mp hx₁) j hj).symm.trans
    ((mem_rmCosetFlatFinset_iff.mp hx₂) j hj)

/-- The cosets `rmCosetFlatFinset S b` cover `Finset.univ`. -/
theorem biUnion_rmCosetFlatFinset {m : ℕ} (S : Finset (Fin m)) :
    Finset.univ.biUnion (rmCosetFlatFinset S) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rmCosetFlatFinset_iff]
  exact ⟨fun ⟨b, _⟩ ↦ trivial, fun _ ↦ ⟨fun j ↦ x j.1, fun _ _ ↦ rfl⟩⟩

/-- Every coset flat of a top-order subset `S.1.card = r` has columns summing to `Pi.single S 1`. -/
theorem sum_col_rmGenMatrix_rmCosetFlatFinset {r m : ℕ}
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card = r)
    (b : {j : Fin m // j ∉ S.1} → ZMod 2) :
    ∑ x ∈ rmCosetFlatFinset S.1 b, (rmGenMatrix r m).col x = Pi.single S 1 := by
  rw [sum_col_rmGenMatrix_eq_single_iff]
  intro T
  rw [dotProduct_flatIndicator_finset_self, coe_rmCosetFlatFinset,
    rmSubsetMonomial_eq_flatIndicator]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    rw [TauCeti.dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff]
    refine ⟨fun j hj ↦ ?_, Finset.union_compl _⟩
    rcases Finset.mem_inter.mp hj with ⟨hj1, hj2⟩
    exact False.elim (Finset.mem_compl.mp hj2 hj1)
  · simp only [hTS, ↓reduceIte]
    have hval : T.1 ≠ S.1 := fun h ↦ hTS (Subtype.ext h)
    have hnot : ¬ T.1 ∪ S.1ᶜ = Finset.univ := by
      intro huniv
      have hsub : S.1 ⊆ T.1 := fun j hjS ↦ by
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ j) with hjT | hjc
        · exact hjT
        · exact False.elim (Finset.mem_compl.mp hjc hjS)
      exact hval (Finset.eq_of_subset_of_card_le hsub (by rw [hSr]; exact T.2)).symm
    have hdot_ne : TauCeti.flatIndicator (ZMod 2) (TauCeti.coordOneFlat T.1 : Set _) ⬝ᵥ
        TauCeti.flatIndicator (ZMod 2)
          (TauCeti.coordAffineSubspace S.1ᶜ (rmCosetLift S.1 b) : Set (Fin m → ZMod 2)) ≠ 1 :=
      fun hdot ↦ hnot
        ((TauCeti.dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff
          T.1 S.1ᶜ (rmCosetLift S.1 b)).mp hdot).2
    rcases zmod2_eq_zero_or_one _ with h0 | h1
    · exact h0
    · exact False.elim (hdot_ne h1)

/-- For `r + 1 ≤ m` and `S.1.card = r`, every coset flat `rmCosetFlatFinset S.1 b` is a minimal
recovery set for `S`. -/
theorem isMinimalRecoverySet_rmCosetFlatFinset {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card = r)
    (b : {j : Fin m // j ∉ S.1} → ZMod 2) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (rmCosetFlatFinset S.1 b) :=
  isMinimal_of_sum_col_of_card_le hrm (sum_col_rmGenMatrix_rmCosetFlatFinset hSr b)
    (by rw [card_rmCosetFlatFinset, hSr])

/-- **Theorem 3**: for `r + 1 ≤ m` and any highest-order symbol `S`
(`S.1.card = r`), the cosets `rmCosetFlatFinset S.1 b` partition `Fin m → ZMod 2` into `2 ^ (m - r)`
pairwise disjoint affine `r`-flats of size `2 ^ r`, each recovering `a S` and forming a minimal
recovery set, with `rmCosetFlatFinset S.1 0 = rmKernelFinset S.1`. -/
theorem thm_reed_decoding {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card = r) :
    Fintype.card ({j : Fin m // j ∉ S.1} → ZMod 2) = 2 ^ (m - r) ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (rmCosetFlatFinset S.1 b₁) (rmCosetFlatFinset S.1 b₂)) ∧
      Finset.univ.biUnion (rmCosetFlatFinset S.1) = Finset.univ ∧
      rmCosetFlatFinset S.1 0 = rmKernelFinset S.1 ∧
      ∀ b : {j : Fin m // j ∉ S.1} → ZMod 2,
        (rmCosetFlatFinset S.1 b).card = 2 ^ r ∧
          (rmCosetFlatFinset S.1 b : Set (Fin m → ZMod 2)) =
            (TauCeti.coordAffineSubspace S.1ᶜ (rmCosetLift S.1 b) : Set (Fin m → ZMod 2)) ∧
          Module.finrank (ZMod 2) (TauCeti.coordAffineSubspace S.1ᶜ (rmCosetLift S.1 b)).direction =
            r ∧
          (∀ a : {T : Finset (Fin m) // T.card ≤ r} → ZMod 2,
            ∑ x ∈ rmCosetFlatFinset S.1 b, rmEncode r m a x = a S) ∧
          TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (rmCosetFlatFinset S.1 b) := by
  refine ⟨?_, pairwiseDisjoint_rmCosetFlatFinset S.1, biUnion_rmCosetFlatFinset S.1,
    rmCosetFlatFinset_zero S.1, fun b ↦ ?_⟩
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin, hSr]
  · refine ⟨by rw [card_rmCosetFlatFinset, hSr], coe_rmCosetFlatFinset S.1 b, ?_,
      fun a ↦ sum_rmEncode_eq_of_sum_col_eq a (sum_col_rmGenMatrix_rmCosetFlatFinset hSr b),
      isMinimalRecoverySet_rmCosetFlatFinset hrm hSr b⟩
    rw [TauCeti.finrank_direction_coordAffineSubspace, Finset.card_compl, Fintype.card_fin, hSr]
    omega

end ReedDecoding

/-! ### 3. Recovery set sizes (Theorem 5) -/

section RecoverySetSize

/-- For `r + 1 ≤ m`, any minimal recovery set `R ≠ rmKernelFinset S.1` for `S` has cardinality at
least `2 ^ (r + 1) - 2 ^ S.1.card`. -/
theorem recovery_set_size_lower_bound {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} {R : Finset (Fin m → ZMod 2)}
    (hR : TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S R) (hne : R ≠ rmKernelFinset S.1) :
    2 ^ (r + 1) - 2 ^ S.1.card ≤ R.card := by
  have hsymm := two_pow_succ_le_card_symmDiff hrm hne hR.sum_col_eq
    (sum_col_rmGenMatrix_rmKernelFinset S)
  have hsymm_le : (symmDiff R (rmKernelFinset S.1)).card ≤
      R.card + (rmKernelFinset S.1).card := by
    rw [Finset.symmDiff_def]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_le_card Finset.sdiff_subset))
  rw [card_rmKernelFinset] at hsymm_le
  omega

/-- **Theorem 5 (`ℓ < r`)**: for `r + 1 ≤ m` and `S.1.card < r`,
`rmKernelFinset S.1` is the unique minimal recovery set for `S` of cardinality strictly less than
`2 ^ r`; every other minimal recovery set has cardinality at least `2 ^ (r + 1) - 2 ^ S.1.card`
(and in particular strictly greater than `2 ^ r`). -/
theorem recovery_set_size_lt {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card < r)
    {R : Finset (Fin m → ZMod 2)} (hR : TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S R) :
    (R.card < 2 ^ r → R = rmKernelFinset S.1) ∧
      (R ≠ rmKernelFinset S.1 → 2 ^ (r + 1) - 2 ^ S.1.card ≤ R.card ∧ 2 ^ r < R.card) := by
  have hpow_le : 2 ^ S.1.card ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hpow_r1 : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add, show 2 ^ 2 = 4 by decide, mul_comm]
  have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by omega)
  refine ⟨fun hlt ↦ ?_, fun hne ↦ ?_⟩
  · by_contra hne
    have hlb := recovery_set_size_lower_bound hrm hR hne
    omega
  · have hlb := recovery_set_size_lower_bound hrm hR hne
    exact ⟨hlb, by omega⟩

/-- **Theorem 5 (`ℓ = r` sharp lower bound)**: for `r + 1 ≤ m` and
`S.1.card = r`, every minimal recovery set `R` for `S` has size at least `2 ^ r`, with equality
for `rmKernelFinset S.1` and all nontrivial coset flats (while `Examples.lean` exhibits an
overlapping minimal recovery set of size `4 > 2` in `RM(1, 3)`). -/
theorem recovery_set_size_eq_lower_bound {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card = r)
    {R : Finset (Fin m → ZMod 2)} (hR : TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S R) :
    2 ^ r ≤ R.card := by
  by_cases hne : R = rmKernelFinset S.1
  · rw [hne, card_rmKernelFinset, hSr]
  · have hlb := recovery_set_size_lower_bound hrm hR hne
    rw [hSr, pow_succ'] at hlb
    omega

end RecoverySetSize

/-! ### 4. Enumeration, characterization, and 1-design (Theorem 6, Remark 2) -/

section RecoverySetCount

/-- All `(r + 1)`-dimensional linear subspaces of `Fin m → ZMod 2` containing
`rmKernelSubmodule S`. -/
noncomputable def rmPetalSubspaces (r : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    Finset (Submodule (ZMod 2) (Fin m → ZMod 2)) :=
  let _ := Classical.decPred fun F : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
    rmKernelSubmodule S ≤ F ∧ Module.finrank (ZMod 2) F = r + 1
  Finset.univ.filter fun F ↦ rmKernelSubmodule S ≤ F ∧ Module.finrank (ZMod 2) F = r + 1

/-- Definitional formula for `rmPetalSubspaces`. -/
theorem rmPetalSubspaces_def (r : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    rmPetalSubspaces r S =
      (let _ := Classical.decPred fun F : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
        rmKernelSubmodule S ≤ F ∧ Module.finrank (ZMod 2) F = r + 1
       Finset.univ.filter fun F ↦ rmKernelSubmodule S ≤ F ∧ Module.finrank (ZMod 2) F = r + 1) :=
  (rfl)

/-- Membership criterion for `rmPetalSubspaces`. -/
@[simp, grind =]
theorem mem_rmPetalSubspaces_iff {r m : ℕ} {S : Finset (Fin m)}
    {F : Submodule (ZMod 2) (Fin m → ZMod 2)} :
    F ∈ rmPetalSubspaces r S ↔ rmKernelSubmodule S ≤ F ∧ Module.finrank (ZMod 2) F = r + 1 := by
  classical
  simp [rmPetalSubspaces_def]

/-- The complement `(F : Set _) \ (rmKernelSubmodule S : Set _)` as a `Finset`. -/
noncomputable def rmPetalFinset {m : ℕ} (S : Finset (Fin m))
    (F : Submodule (ZMod 2) (Fin m → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  let _ := Classical.decPred fun x : Fin m → ZMod 2 ↦ x ∈ F
  (Finset.univ.filter fun x ↦ x ∈ F) \ rmKernelFinset S

/-- Definitional formula for `rmPetalFinset`. -/
theorem rmPetalFinset_def {m : ℕ} (S : Finset (Fin m))
    (F : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    rmPetalFinset S F =
      (let _ := Classical.decPred fun x : Fin m → ZMod 2 ↦ x ∈ F
       (Finset.univ.filter fun x ↦ x ∈ F) \ rmKernelFinset S) := (rfl)

/-- Membership criterion for `rmPetalFinset`. -/
@[simp, grind =]
theorem mem_rmPetalFinset_iff {m : ℕ} {S : Finset (Fin m)}
    {F : Submodule (ZMod 2) (Fin m → ZMod 2)} {x : Fin m → ZMod 2} :
    x ∈ rmPetalFinset S F ↔ x ∈ F ∧ x ∉ rmKernelFinset S := by
  classical
  simp [rmPetalFinset_def]

/-- Every `rmPetalFinset S F` is disjoint from `rmKernelFinset S`. -/
theorem disjoint_rmPetalFinset {m : ℕ} (S : Finset (Fin m))
    (F : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Disjoint (rmPetalFinset S F) (rmKernelFinset S) := by
  rw [Finset.disjoint_left]
  intro x hx
  exact (mem_rmPetalFinset_iff.mp hx).2

/-- On subspaces `F` containing `rmKernelSubmodule S`, `rmPetalFinset S` is injective. -/
theorem rmPetalFinset_injOn (r : ℕ) {m : ℕ} (S : Finset (Fin m)) :
    Set.InjOn (rmPetalFinset S)
      (rmPetalSubspaces r S : Set (Submodule (ZMod 2) (Fin m → ZMod 2))) := by
  intro F₁ hF₁ F₂ hF₂ heq
  have h₁ := (mem_rmPetalSubspaces_iff.mp hF₁).1
  have h₂ := (mem_rmPetalSubspaces_iff.mp hF₂).1
  ext x
  have hmem : x ∈ rmPetalFinset S F₁ ↔ x ∈ rmPetalFinset S F₂ := by rw [heq]
  simp only [mem_rmPetalFinset_iff] at hmem
  by_cases hxS : x ∈ rmKernelFinset S
  · have hxsub : x ∈ rmKernelSubmodule S := by
      simpa only [mem_rmKernelFinset_iff, mem_rmKernelSubmodule_iff] using hxS
    exact ⟨fun _ ↦ h₂ hxsub, fun _ ↦ h₁ hxsub⟩
  · exact ⟨fun hx₁ ↦ (hmem.mp ⟨hx₁, hxS⟩).1, fun hx₂ ↦ (hmem.mpr ⟨hx₂, hxS⟩).1⟩

/-- The cardinality of `rmPetalSubspaces r S` is `qBinom 2 (m - S.card) (r + 1 - S.card)`. -/
theorem card_rmPetalSubspaces {r m : ℕ} {S : Finset (Fin m)} (hSr : S.card ≤ r + 1) :
    (rmPetalSubspaces r S).card = qBinom 2 (m - S.card) (r + 1 - S.card) := by
  classical
  have heq : rmPetalSubspaces r S =
      Finset.univ.filter (fun F : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
        rmKernelSubmodule S ≤ F ∧ F ≤ ⊤ ∧
          Module.finrank (ZMod 2) F = Module.finrank (ZMod 2) (rmKernelSubmodule S) +
            (r + 1 - S.card)) := by
    ext F
    simp only [mem_rmPetalSubspaces_iff, Finset.mem_filter, Finset.mem_univ, true_and, le_top,
      finrank_rmKernelSubmodule]
    exact ⟨fun ⟨hSF, hdim⟩ ↦ ⟨hSF, by omega⟩, fun ⟨hSF, hdim⟩ ↦ ⟨hSF, by omega⟩⟩
  rw [heq, Submodule.card_le_and_le_and_finrank_eq (u := rmKernelSubmodule S) (a := ⊤)
    le_top (r + 1 - S.card), ZMod.card, finrank_top, Module.finrank_fin_fun,
    finrank_rmKernelSubmodule]

/-- Cardinality of `rmPetalFinset S F` for `F ∈ rmPetalSubspaces r S` is
`2 ^ (r + 1) - 2 ^ S.card`. -/
theorem card_rmPetalFinset {r m : ℕ} {S : Finset (Fin m)}
    {F : Submodule (ZMod 2) (Fin m → ZMod 2)} (hF : F ∈ rmPetalSubspaces r S) :
    (rmPetalFinset S F).card = 2 ^ (r + 1) - 2 ^ S.card := by
  classical
  obtain ⟨hSF, hdim⟩ := mem_rmPetalSubspaces_iff.mp hF
  have hsub : rmKernelFinset S ⊆ Finset.univ.filter fun x ↦ x ∈ F := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hSF (mem_rmKernelFinset_iff.mp hx)
  have hcardF : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ x ∈ F).card = 2 ^ (r + 1) := by
    have hcoe : ((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ x ∈ F : Finset _) :
        Set (Fin m → ZMod 2)) = (F : Set (Fin m → ZMod 2)) := by
      ext x; simp
    have hnc : (F : Set (Fin m → ZMod 2)).ncard = 2 ^ (r + 1) := by
      rw [← Nat.card_coe_set_eq]
      exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)).trans
        (by rw [Nat.card_zmod, hdim])
    rw [← Set.ncard_coe_finset, hcoe, hnc]
  have hrw : rmPetalFinset S F = (Finset.univ.filter fun x ↦ x ∈ F) \ rmKernelFinset S := by
    rw [rmPetalFinset_def]
  rw [hrw, Finset.card_sdiff_of_subset hsub, hcardF, card_rmKernelFinset]

/-- The family of `(r + 1)`-subspace complement recovery sets for symbol `S`. -/
noncomputable def rmPetalFamily (r m : ℕ) (S : Finset (Fin m)) :
    Finset (Finset (Fin m → ZMod 2)) :=
  (rmPetalSubspaces r S).image (rmPetalFinset S)

/-- Definitional formula for `rmPetalFamily`. -/
theorem rmPetalFamily_def (r m : ℕ) (S : Finset (Fin m)) :
    rmPetalFamily r m S = (rmPetalSubspaces r S).image (rmPetalFinset S) := (rfl)

/-- Membership criterion for `rmPetalFamily`. -/
@[simp, grind =]
theorem mem_rmPetalFamily_iff {r m : ℕ} {S : Finset (Fin m)} {T : Finset (Fin m → ZMod 2)} :
    T ∈ rmPetalFamily r m S ↔
      ∃ F ∈ rmPetalSubspaces r S, rmPetalFinset S F = T := by
  simp [rmPetalFamily_def]

/-- Exact cardinality of `rmPetalFamily r m S`. -/
theorem card_rmPetalFamily {r m : ℕ} {S : Finset (Fin m)} (hSr : S.card ≤ r + 1) :
    (rmPetalFamily r m S).card = qBinom 2 (m - S.card) (r + 1 - S.card) := by
  rw [rmPetalFamily_def, Finset.card_image_of_injOn (rmPetalFinset_injOn r S),
    card_rmPetalSubspaces hSr]

/-- Columns of `rmGenMatrix r m` over `rmPetalFinset S.1 F` sum to `Pi.single S 1`. -/
theorem sum_col_rmGenMatrix_rmPetalFinset {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} {F : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hF : F ∈ rmPetalSubspaces r S.1) :
    ∑ x ∈ rmPetalFinset S.1 F, (rmGenMatrix r m).col x = Pi.single S 1 := by
  classical
  obtain ⟨hSF, hdim⟩ := mem_rmPetalSubspaces_iff.mp hF
  let Ffin : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ x ∈ F
  have hF_dual : TauCeti.flatIndicator (ZMod 2) (Ffin : Set (Fin m → ZMod 2)) ∈
      Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) := by
    rw [euclideanDual_reedMullerCode_binary hrm]
    let L : AffineSubspace (ZMod 2) (Fin m → ZMod 2) := AffineSubspace.mk' 0 F
    have hcoe : (Ffin : Set (Fin m → ZMod 2)) = (L : Set (Fin m → ZMod 2)) := by
      ext x
      simp [Ffin, L]
    rw [hcoe]
    refine TauCeti.flatIndicator_mem_reedMullerCode_of_finrank (r := m - r - 1) (m := m)
      (by omega) ⟨0, by simp [L]⟩ ?_
    rw [AffineSubspace.direction_mk', hdim]
    omega
  have hsumF : ∑ x ∈ Ffin, (rmGenMatrix r m).col x = 0 :=
    (mem_euclideanDual_reedMullerCode_iff_sum_col_eq_zero r m Ffin).mp hF_dual
  have hsub : rmKernelFinset S.1 ⊆ Ffin := fun x hx ↦ by
    simp only [Ffin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hSF (mem_rmKernelFinset_iff.mp hx)
  have hpet : rmPetalFinset S.1 F = Ffin \ rmKernelFinset S.1 := by
    rw [rmPetalFinset_def]
  have hadd : (∑ x ∈ rmPetalFinset S.1 F, (rmGenMatrix r m).col x) +
      ∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x = 0 := by
    rw [hpet, Finset.sum_sdiff hsub, hsumF]
  have hker := sum_col_rmGenMatrix_rmKernelFinset S
  calc ∑ x ∈ rmPetalFinset S.1 F, (rmGenMatrix r m).col x
      = (∑ x ∈ rmPetalFinset S.1 F, (rmGenMatrix r m).col x) +
          (∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x +
            ∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x) := by
          rw [zmod2_vec_add_self, add_zero]
    _ = ((∑ x ∈ rmPetalFinset S.1 F, (rmGenMatrix r m).col x) +
          ∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x) +
          ∑ x ∈ rmKernelFinset S.1, (rmGenMatrix r m).col x := by ac_rfl
    _ = Pi.single S 1 := by rw [hadd, zero_add, hker]

/-- Every `T ∈ rmPetalFamily r m S.1` is a minimal recovery set for `S`. -/
theorem isMinimalRecoverySet_rmPetalFinset {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} {F : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hF : F ∈ rmPetalSubspaces r S.1) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (rmPetalFinset S.1 F) := by
  rw [TauCeti.isMinimalRecoverySet_iff]
  refine ⟨TauCeti.isRecoverySet_of_sum_col_eq (sum_col_rmGenMatrix_rmPetalFinset hrm hF),
    fun R' hR'ss hR' ↦ ?_⟩
  obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
  have hR''ss : R'' ⊂ rmPetalFinset S.1 F := lt_of_le_of_lt hR''sub hR'ss
  have hne_ker : R'' ≠ rmKernelFinset S.1 := by
    intro heq
    have h0 : (0 : Fin m → ZMod 2) ∈ R'' := heq ▸ zero_mem_rmKernelFinset S.1
    exact Finset.disjoint_left.mp (disjoint_rmPetalFinset S.1 F) (hR''ss.le h0)
      (zero_mem_rmKernelFinset S.1)
  have hlb := recovery_set_size_lower_bound hrm hR''min hne_ker
  have hlt := Finset.card_lt_card hR''ss
  have hcard := card_rmPetalFinset hF
  omega

/-- **Theorem 6 (exact characterization)**: for `r + 1 ≤ m` and `S` with
`S.1.card ≤ r`, a `Finset` `T` is a minimal recovery set for `S` different from `rmKernelFinset S.1`
of cardinality `2 ^ (r + 1) - 2 ^ S.1.card` if and only if `T ∈ rmPetalFamily r m S.1`. -/
theorem mem_rmPetalFamily_iff_isMinimalRecoverySet {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (T : Finset (Fin m → ZMod 2)) :
    (T ≠ rmKernelFinset S.1 ∧ TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S T ∧
        T.card = 2 ^ (r + 1) - 2 ^ S.1.card) ↔
      T ∈ rmPetalFamily r m S.1 := by
  constructor
  · rintro ⟨hne, hmin, hcard⟩
    have hpow_le : 2 ^ S.1.card ≤ 2 ^ (r + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le S.2)
    have hdisj : Disjoint T (rmKernelFinset S.1) := by
      by_contra hnot
      rw [Finset.not_disjoint_iff] at hnot
      rcases hnot with ⟨x, hxT, hxK⟩
      have hinter_pos : 0 < (T ∩ rmKernelFinset S.1).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxK⟩⟩
      have hsymm := two_pow_succ_le_card_symmDiff hrm hne hmin.sum_col_eq
        (sum_col_rmGenMatrix_rmKernelFinset S)
      have hsymm_card : (symmDiff T (rmKernelFinset S.1)).card +
          2 * (T ∩ rmKernelFinset S.1).card = T.card + (rmKernelFinset S.1).card := by
        rw [Finset.symmDiff_def]
        have hdisj12 : Disjoint (T \ rmKernelFinset S.1) (rmKernelFinset S.1 \ T) :=
          Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
            (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
        have hc1 := Finset.card_sdiff_add_card_inter T (rmKernelFinset S.1)
        have hc2 := Finset.card_sdiff_add_card_inter (rmKernelFinset S.1) T
        rw [Finset.inter_comm] at hc2
        rw [Finset.card_union_of_disjoint hdisj12]
        omega
      rw [hcard, card_rmKernelFinset] at hsymm_card
      omega
    let D : Finset (Fin m → ZMod 2) := symmDiff T (rmKernelFinset S.1)
    have hsymm_eq : D = T ∪ rmKernelFinset S.1 := by
      dsimp only [D]
      rw [Finset.symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
        Finset.sdiff_eq_self_of_disjoint hdisj.symm]
    have hsymm_card : D.card = 2 ^ (r + 1) := by
      rw [hsymm_eq, Finset.card_union_of_disjoint hdisj, hcard, card_rmKernelFinset]
      omega
    have hdual : TauCeti.flatIndicator (ZMod 2) (D : Set (Fin m → ZMod 2)) ∈
        TauCeti.reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
      rw [← euclideanDual_reedMullerCode_binary hrm,
        mem_euclideanDual_reedMullerCode_iff_sum_col_eq_zero]
      exact symmDiff_sum_col_eq_zero hmin.sum_col_eq (sum_col_rmGenMatrix_rmKernelFinset S)
    have hnorm : hammingNorm (TauCeti.flatIndicator (ZMod 2) (D : Set (Fin m → ZMod 2))) =
        2 ^ (m - (m - r - 1)) := by
      rw [TauCeti.hammingNorm_flatIndicator, Set.ncard_coe_finset, hsymm_card]
      congr 1; omega
    obtain ⟨L, hLne, hLdim, hLeq⟩ :=
      (minWeightCodewords_reedMullerCode_iff (r := m - r - 1) (m := m) (by omega) _).mp
        ⟨hdual, hnorm⟩
    have hset_eq : (D : Set (Fin m → ZMod 2)) = (L : Set (Fin m → ZMod 2)) :=
      TauCeti.flatIndicator_injective (ZMod 2) (Fin m → ZMod 2) hLeq
    have h0_mem : (0 : Fin m → ZMod 2) ∈ L := by
      rw [← SetLike.mem_coe, ← hset_eq, Finset.mem_coe, hsymm_eq, Finset.mem_union]
      exact Or.inr (zero_mem_rmKernelFinset S.1)
    let F : Submodule (ZMod 2) (Fin m → ZMod 2) := L.direction
    have hF_set : (F : Set (Fin m → ZMod 2)) = (L : Set (Fin m → ZMod 2)) := by
      ext x
      rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction _ h0_mem]
      simp [vadd_eq_add]
    have hF_mem : F ∈ rmPetalSubspaces r S.1 := by
      rw [mem_rmPetalSubspaces_iff]
      refine ⟨fun x hx ↦ ?_, by dsimp only [F]; rw [hLdim]; omega⟩
      have hx' : x ∈ (D : Set (Fin m → ZMod 2)) := by
        rw [Finset.mem_coe, hsymm_eq, Finset.mem_union]
        exact Or.inr (by simpa using hx)
      rwa [hset_eq, ← hF_set] at hx'
    refine mem_rmPetalFamily_iff.mpr ⟨F, hF_mem, ?_⟩
    ext x
    rw [mem_rmPetalFinset_iff, ← SetLike.mem_coe, hF_set, ← hset_eq, Finset.mem_coe, hsymm_eq,
      Finset.mem_union]
    constructor
    · rintro ⟨hxT | hxK, hxnot⟩
      · exact hxT
      · exact False.elim (hxnot hxK)
    · intro hxT
      exact ⟨Or.inl hxT, Finset.disjoint_left.mp hdisj hxT⟩
  · intro hT
    obtain ⟨F, hF, rfl⟩ := mem_rmPetalFamily_iff.mp hT
    refine ⟨?_, isMinimalRecoverySet_rmPetalFinset hrm hF, card_rmPetalFinset hF⟩
    intro heq
    have h0 : (0 : Fin m → ZMod 2) ∈ rmPetalFinset S.1 F := heq ▸ zero_mem_rmKernelFinset S.1
    exact (mem_rmPetalFinset_iff.mp h0).2 (zero_mem_rmKernelFinset S.1)

/-- Point-incidence count: every `x ∉ rmKernelFinset S` belongs to exactly
`qBinom 2 (m - S.card - 1) (r - S.card)` recovery sets in `rmPetalFamily r m S`. -/
theorem card_rmPetalFamily_filter_mem {r m : ℕ} {S : Finset (Fin m)} (hSr : S.card ≤ r)
    {x : Fin m → ZMod 2} (hx : x ∉ rmKernelFinset S) :
    ((rmPetalFamily r m S).filter fun T ↦ x ∈ T).card =
      qBinom 2 (m - S.card - 1) (r - S.card) := by
  classical
  have hx_sub : x ∉ rmKernelSubmodule S := by
    simpa [mem_rmKernelFinset_iff, mem_rmKernelSubmodule_iff] using hx
  let u : Submodule (ZMod 2) (Fin m → ZMod 2) := rmKernelSubmodule S ⊔ ZMod 2 ∙ x
  have hu_dim : Module.finrank (ZMod 2) u = S.card + 1 := by
    have hinf : rmKernelSubmodule S ⊓ ZMod 2 ∙ x = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvS, hvx⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvx
      rcases hvx with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hvS
        exact False.elim (hx_sub hvS)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (rmKernelSubmodule S) (ZMod 2 ∙ x)
    have hline : Module.finrank (ZMod 2) (ZMod 2 ∙ x) = 1 :=
      finrank_span_singleton (fun h0 ↦ hx_sub (h0 ▸ (rmKernelSubmodule S).zero_mem))
    rw [hinf, finrank_bot, add_zero, finrank_rmKernelSubmodule, hline] at hmod
    exact hmod
  let subF := Finset.univ.filter fun F : Submodule (ZMod 2) (Fin m → ZMod 2) ↦
    u ≤ F ∧ F ≤ ⊤ ∧ Module.finrank (ZMod 2) F = Module.finrank (ZMod 2) u + (r - S.card)
  have himg : (rmPetalFamily r m S).filter (fun T ↦ x ∈ T) = subF.image (rmPetalFinset S) := by
    ext T
    simp only [Finset.mem_filter, mem_rmPetalFamily_iff, mem_rmPetalSubspaces_iff,
      Finset.mem_image, Finset.mem_univ, true_and, subF]
    constructor
    · rintro ⟨⟨F, ⟨hSF, hFdim⟩, rfl⟩, hxT⟩
      have hxF : x ∈ F := (mem_rmPetalFinset_iff.mp hxT).1
      refine ⟨F, ⟨sup_le hSF (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxF)), le_top,
        by rw [hu_dim, hFdim]; omega⟩, rfl⟩
    · rintro ⟨F, ⟨huF, _, hFdim⟩, rfl⟩
      have hSF : rmKernelSubmodule S ≤ F := le_sup_left.trans huF
      have hxF : x ∈ F := (le_sup_right.trans huF) (Submodule.mem_span_singleton_self x)
      refine ⟨⟨F, ⟨hSF, by rw [hu_dim] at hFdim; omega⟩, rfl⟩,
        mem_rmPetalFinset_iff.mpr ⟨hxF, hx⟩⟩
  have hinj : Set.InjOn (rmPetalFinset S) (subF : Set (Submodule (ZMod 2) (Fin m → ZMod 2))) := by
    intro F₁ hF₁ F₂ hF₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, subF] at hF₁ hF₂
    refine rmPetalFinset_injOn r S ?_ ?_ heq
    · exact Finset.mem_coe.mpr (mem_rmPetalSubspaces_iff.mpr
        ⟨le_sup_left.trans hF₁.1, by rw [hu_dim] at hF₁; omega⟩)
    · exact Finset.mem_coe.mpr (mem_rmPetalSubspaces_iff.mpr
        ⟨le_sup_left.trans hF₂.1, by rw [hu_dim] at hF₂; omega⟩)
  rw [himg, Finset.card_image_of_injOn hinj,
    Submodule.card_le_and_le_and_finrank_eq (u := u) (a := ⊤) le_top (r - S.card),
    ZMod.card, finrank_top, Module.finrank_fin_fun, hu_dim]
  congr 1

/-- Blocks of the `1`-design on `{x : Fin m → ZMod 2 // x ∉ rmKernelFinset S}` formed by
`rmPetalFamily r m S`. -/
noncomputable def rmPetalDesignBlocks (r m : ℕ) (S : Finset (Fin m)) :
    Finset (Finset {x : Fin m → ZMod 2 // x ∉ rmKernelFinset S}) :=
  (rmPetalFamily r m S).image fun T ↦ Finset.univ.filter fun p ↦ p.1 ∈ T

/-- Definitional formula for `rmPetalDesignBlocks`. -/
theorem rmPetalDesignBlocks_def (r m : ℕ) (S : Finset (Fin m)) :
    rmPetalDesignBlocks r m S =
      (rmPetalFamily r m S).image fun T ↦ Finset.univ.filter fun p ↦ p.1 ∈ T := (rfl)

/-- **Theorem 6**: for `r + 1 ≤ m` and `S.1.card ≤ r`, there are exactly
`qBinom 2 (m - S.1.card) (r + 1 - S.1.card)` minimal recovery sets for `S` of cardinality
`2 ^ (r + 1) - 2 ^ S.1.card` distinct from `rmKernelFinset S.1`, each disjoint from
`rmKernelFinset S.1`, each coordinate outside `rmKernelFinset S.1` lies in
`qBinom 2 (m - S.1.card - 1) (r - S.1.card)` of them, and their restrictions form a `1`-design on
`{x // x ∉ rmKernelFinset S.1}`. -/
theorem recovery_set_count_and_design {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    (rmPetalFamily r m S.1).card = qBinom 2 (m - S.1.card) (r + 1 - S.1.card) ∧
      (∀ T ∈ rmPetalFamily r m S.1,
        TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S T ∧
          T.card = 2 ^ (r + 1) - 2 ^ S.1.card ∧ Disjoint T (rmKernelFinset S.1)) ∧
      (∀ x ∉ rmKernelFinset S.1,
        ((rmPetalFamily r m S.1).filter fun T ↦ x ∈ T).card =
          qBinom 2 (m - S.1.card - 1) (r - S.1.card)) ∧
      (rmPetalDesignBlocks r m S.1).IsTDesign 1 (2 ^ m - 2 ^ S.1.card)
        (2 ^ (r + 1) - 2 ^ S.1.card) (qBinom 2 (m - S.1.card - 1) (r - S.1.card)) := by
  classical
  refine ⟨card_rmPetalFamily (Nat.le_succ_of_le S.2), fun T hT ↦ ?_,
    fun x hx ↦ card_rmPetalFamily_filter_mem S.2 hx, ?_⟩
  · have hchar := (mem_rmPetalFamily_iff_isMinimalRecoverySet hrm T).mpr hT
    obtain ⟨F, _, rfl⟩ := mem_rmPetalFamily_iff.mp hT
    exact ⟨hchar.2.1, hchar.2.2, disjoint_rmPetalFinset S.1 F⟩
  · rw [Finset.isTDesign_iff]
    let toBlock : Finset (Fin m → ZMod 2) →
        Finset {x : Fin m → ZMod 2 // x ∉ rmKernelFinset S.1} :=
      fun T ↦ Finset.univ.filter fun p ↦ p.1 ∈ T
    have hinjOn : Set.InjOn toBlock (rmPetalFamily r m S.1 : Set _) := by
      intro T₁ hT₁ T₂ hT₂ heq
      obtain ⟨F₁, _, rfl⟩ := mem_rmPetalFamily_iff.mp hT₁
      obtain ⟨F₂, _, rfl⟩ := mem_rmPetalFamily_iff.mp hT₂
      ext x
      by_cases hx : x ∈ rmKernelFinset S.1
      · have h1 := Finset.disjoint_right.mp (disjoint_rmPetalFinset S.1 F₁) hx
        have h2 := Finset.disjoint_right.mp (disjoint_rmPetalFinset S.1 F₂) hx
        exact ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩
      · have hmem : (⟨x, hx⟩ : {x // x ∉ rmKernelFinset S.1}) ∈ toBlock (rmPetalFinset S.1 F₁) ↔
            (⟨x, hx⟩ : {x // x ∉ rmKernelFinset S.1}) ∈ toBlock (rmPetalFinset S.1 F₂) := by
          rw [heq]
        simpa [toBlock] using hmem
    refine ⟨?_, Nat.qBinom_pos 2 (by omega), ?_, ?_⟩
    · rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, card_rmKernelFinset]
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨T, hT, rfl⟩
      obtain ⟨F, hF, rfl⟩ := mem_rmPetalFamily_iff.mp hT
      have hcard_bij : (Finset.univ.filter fun p : {x // x ∉ rmKernelFinset S.1} ↦
          p.1 ∈ rmPetalFinset S.1 F).card = (rmPetalFinset S.1 F).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ hp; exact Subtype.ext hp
        · intro x hx
          have hx_not : x ∉ rmKernelFinset S.1 :=
            Finset.disjoint_left.mp (disjoint_rmPetalFinset S.1 F) hx
          exact ⟨⟨x, hx_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      rw [hcard_bij, card_rmPetalFinset hF]
    · intro A hA
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA
      subst hp
      have hfilter : (rmPetalDesignBlocks r m S.1).filter ({p} ⊆ ·) =
          ((rmPetalFamily r m S.1).filter fun T ↦ p.1 ∈ T).image toBlock := by
        ext β
        simp only [Finset.mem_filter, Finset.singleton_subset_iff, rmPetalDesignBlocks_def,
          Finset.mem_image, toBlock]
        constructor
        · rintro ⟨⟨T, hT, rfl⟩, hpT⟩
          exact ⟨T, ⟨hT, (Finset.mem_filter.mp hpT).2⟩, rfl⟩
        · rintro ⟨T, ⟨hT, hpT⟩, rfl⟩
          exact ⟨⟨T, hT, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpT⟩⟩
      rw [hfilter, Finset.card_image_of_injOn (hinjOn.mono (Finset.filter_subset _ _)),
        card_rmPetalFamily_filter_mem S.2 p.2]

/-- **Remark 2**: when `S.1.card = r` (with `r + 1 ≤ m`), `rmPetalFamily r m S.1` has cardinality
`2 ^ (m - r) - 1`, every coordinate outside `rmKernelFinset S.1` lies in exactly `1` petal, and
the petals are pairwise disjoint (corresponding to the `2 ^ (m - r) - 1` nontrivial affine cosets
`rmCosetFlatFinset S.1 b` for `b ≠ 0`). -/
theorem remark_one_reed_specialization {r m : ℕ} (hrm : r + 1 ≤ m)
    {S : {S : Finset (Fin m) // S.card ≤ r}} (hSr : S.1.card = r) :
    (rmPetalFamily r m S.1).card = 2 ^ (m - r) - 1 ∧
      (∀ x ∉ rmKernelFinset S.1, ((rmPetalFamily r m S.1).filter fun T ↦ x ∈ T).card = 1) ∧
      (rmPetalFamily r m S.1 : Set (Finset (Fin m → ZMod 2))).Pairwise Disjoint ∧
      ∀ b : {j : Fin m // j ∉ S.1} → ZMod 2, b ≠ 0 →
        rmCosetFlatFinset S.1 b ∈ rmPetalFamily r m S.1 := by
  have hq1 : qBinom 2 (m - r) (r + 1 - r) = 2 ^ (m - r) - 1 := by
    rw [show r + 1 - r = 1 by omega]
    have hmul := qBinom_one_right_mul_sub_one 2 (m - r)
    simpa using hmul
  have hcount := recovery_set_count_and_design hrm S
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcount.1, hSr, hq1]
  · intro x hx
    have hfx := hcount.2.2.1 x hx
    rw [hSr, Nat.sub_self, qBinom_zero_right] at hfx
    exact hfx
  · intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx_not : x ∉ rmKernelFinset S.1 := by
      obtain ⟨F₁, _, rfl⟩ := mem_rmPetalFamily_iff.mp (Finset.mem_coe.mp hT₁)
      exact Finset.disjoint_left.mp (disjoint_rmPetalFinset S.1 F₁) hx₁
    have hcard1 := hcount.2.2.1 x hx_not
    rw [hSr, Nat.sub_self, qBinom_zero_right] at hcard1
    have hsub : ({T₁, T₂} : Finset _) ⊆ (rmPetalFamily r m S.1).filter fun T ↦ x ∈ T := by
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hT₁, hx₁⟩
      · rw [Finset.mem_singleton] at hT'
        subst hT'
        exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hT₂, hx₂⟩
    have hpair : ({T₁, T₂} : Finset _).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_card hsub
    omega
  · intro b hb0
    rw [← mem_rmPetalFamily_iff_isMinimalRecoverySet hrm]
    refine ⟨?_, isMinimalRecoverySet_rmCosetFlatFinset hrm hSr b, ?_⟩
    · intro heq
      have hdisj := pairwiseDisjoint_rmCosetFlatFinset S.1 hb0
      dsimp only at hdisj
      rw [heq, rmCosetFlatFinset_zero] at hdisj
      have hne : (rmKernelFinset S.1).Nonempty := ⟨0, zero_mem_rmKernelFinset S.1⟩
      exact Finset.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne) hdisj
    · rw [card_rmCosetFlatFinset, hSr, pow_succ']
      omega

end RecoverySetCount

end Papers.arxiv_2508_08736

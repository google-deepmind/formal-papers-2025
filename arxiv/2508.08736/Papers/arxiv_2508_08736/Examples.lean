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

public import Papers.arxiv_2508_08736.Decoder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Examples, Flower Geometry, and Boundary-Case Witnesses

This module formalizes the paper's explicit coding-theoretic examples (Section 3 Equation (6),
Section 3 Table 2, Section 4 Example 1 / Figure 1, and Section 5 Example 2) as well as the
`RM(1, 3)`
boundary-case witnesses supporting `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2508_08736.rm12Pt`, `Papers.arxiv_2508_08736.rm12Pair`,
  `Papers.arxiv_2508_08736.rm12Pair_isMinimalRecoverySet`,
  `Papers.arxiv_2508_08736.rm12Pair_erasure_limit`: explicit paired recovery sets for
  `a_0, a_2, a_1` in `RM(1, 2)` (Section 3, Equation (6)) and erasure checks.
- `Papers.arxiv_2508_08736.pt`: Section 3, Table 2 indexing `P₁..P₁₆` of `Fin 4 → ZMod 2`.
- `Papers.arxiv_2508_08736.rm24Kernel`, `Papers.arxiv_2508_08736.rm24Petal`,
  `Papers.arxiv_2508_08736.rm24_flower_properties`: the kernel `𝒮 = {P₁, P₂}` and the seven
  size-6 recovery petals `S₁..S₇` for `a₁` in `RM(2, 4)`, matching Section 4 Example 1 and
  Figure 1 (including `S₁ ∩ S₂ = {P₃, P₄}`).
- `Papers.arxiv_2508_08736.rm24_two_error_failure_a1`,
  `Papers.arxiv_2508_08736.rm24_four_erasure_blocking_and_three_unblocked`: formal verification
  of Section 5 Example 2 on `RM(2, 4)` (2-error failure at `{P₃, P₅}`, 4-erasure blocking at
  `{P₁, P₃, P₅, P₇}`, and correctability of every `≤ 3`-erasure pattern).
- `Papers.arxiv_2508_08736.rm13_nonoptimal_minimal_recovery_set`,
  `Papers.arxiv_2508_08736.rm13_count_minimal_recovery_sets_size_two`: `RM(1, 3)` (`r = ℓ = 1`)
  witnesses showing an overlapping minimal recovery set of size `4 > 2` (Section 4, Theorem 5
  `ℓ = r` boundary case) and `4` size-`2` minimal recovery sets total (Section 4, Theorem 6).

## Source correspondence

- `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`):
  - Section 3, Equation (6): `rm12Pt`, `rm12Pair`, `rm12Pair_isMinimalRecoverySet`,
    `rm12Pair_erasure_limit`.
  - Section 3, Table 2 and Section 4, Example 1 / Figure 1: `pt`, `rm24Kernel`, `rm24Petal`,
    `rm24_flower_properties`.
  - Section 5, Example 2: `rm24_two_error_failure_a1`,
    `rm24_four_erasure_blocking_and_three_unblocked`.
  - Section 4, Theorem 5 and Theorem 6 (`ℓ = r` boundary-case witnesses):
    `rm13_nonoptimal_minimal_recovery_set`, `rm13_count_minimal_recovery_sets_size_two` (see
    `README.md#formalization-notes`, and `RM15Bound.lean` for Theorem 2 / Proposition 1 on
    `RM(1, 5)`).
-/

public section

namespace Papers.arxiv_2508_08736

private lemma eq_empty_or_singleton_fin {m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ 1) :
    S = ∅ ∨ ∃ i, S = {i} := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · exact Or.inr (Finset.card_eq_one.mp h1)

/-! ### 1. First-order `RM(1, 2)` paired 1S-MLD (Section 3, Equation (6)) -/

section RM12Example

/-- Coordinate points `x₁, x₂, x₃, x₄` of `EG(2, 2)` matching the columns of `G_{RM(1, 2)}` in
Equation (6): `x₁ = (0,0)`, `x₂ = (0,1)`, `x₃ = (1,0)`, `x₄ = (1,1)`. -/
def rm12Pt : Fin 4 → (Fin 2 → ZMod 2)
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 1]

/-- Paired recovery sets `(R₀, R₁)` from Equation (6) for message symbols `a_0`
(`∅`), `a_2` (`{0}`), and `a_1` (`{1}`): `{x₁}` & `{x₂, x₃, x₄}`, `{x₁, x₃}` & `{x₂, x₄}`,
`{x₁, x₂}` & `{x₃, x₄}`. -/
def rm12Pair : {S : Finset (Fin 2) // S.card ≤ 1} → Bool → Finset (Fin 2 → ZMod 2)
  | ⟨S, _⟩, b =>
    if S = ∅ then if b then {rm12Pt 1, rm12Pt 2, rm12Pt 3} else {rm12Pt 0}
    else if S = {0} then if b then {rm12Pt 1, rm12Pt 3} else {rm12Pt 0, rm12Pt 2}
    else if b then {rm12Pt 2, rm12Pt 3} else {rm12Pt 0, rm12Pt 1}

private lemma sum_col_rmGenMatrix_eq_single_decide {r m : ℕ}
    (R : Finset (Fin m → ZMod 2)) (S : {S : Finset (Fin m) // S.card ≤ r})
    (h : ∀ T : Finset (Fin m), T.card ≤ r →
      (∑ x ∈ R, ∏ j ∈ T, x j) = if T = S.1 then 1 else 0) :
    ∑ x ∈ R, (rmGenMatrix r m).col x = Pi.single S 1 := by
  rw [sum_col_rmGenMatrix_eq_single_iff]
  intro T
  have hT := h T.1 T.2
  simp only [rmSubsetMonomial_apply]
  by_cases hTS : T = S
  · subst hTS; simpa using hT
  · have hval : T.1 ≠ S.1 := fun hEq ↦ hTS (Subtype.ext hEq)
    simpa [hTS, hval] using hT

private lemma not_recovery_subset_of_decide {r m : ℕ}
    {R : Finset (Fin m → ZMod 2)} {S : {S : Finset (Fin m) // S.card ≤ r}}
    (h : ∀ R'' : Finset (Fin m → ZMod 2), R'' ⊂ R →
      ∃ T : Finset (Fin m), T.card ≤ r ∧
        (∑ x ∈ R'', ∏ j ∈ T, x j) ≠ if T = S.1 then 1 else 0) :
    ∀ R' ⊂ R, ¬ TauCeti.IsRecoverySet (rmGenMatrix r m) S R' := by
  intro R' hR'ss hR'
  obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
  have hlt : R'' ⊂ R := lt_of_le_of_lt hR''sub hR'ss
  obtain ⟨T, hTr, hTne⟩ := h R'' hlt
  have hsum := (sum_col_rmGenMatrix_eq_single_iff r m R'' S).mp hR''min.sum_col_eq ⟨T, hTr⟩
  simp only [rmSubsetMonomial_apply] at hsum
  by_cases hTS : T = S.1
  · simp only [↓reduceIte, hTS] at hsum hTne
    exact hTne hsum
  · have hNe : (⟨T, hTr⟩ : {U : Finset (Fin m) // U.card ≤ r}) ≠ S := fun heq ↦
      hTS (congrArg Subtype.val heq)
    simp only [hNe, ↓reduceIte, hTS] at hsum hTne
    exact hTne hsum

/-- Each set in `rm12Pair` for `a_0, a_2, a_1` is a minimal recovery set for `S` in `RM(1, 2)`. -/
theorem rm12Pair_isMinimalRecoverySet (S : {S : Finset (Fin 2) // S.card ≤ 1}) (b : Bool) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix 1 2) S (rm12Pair S b) := by
  have hall : ∀ (S : Finset (Fin 2)) (hS : S.card ≤ 1) (b : Bool),
      TauCeti.IsMinimalRecoverySet (rmGenMatrix 1 2) ⟨S, hS⟩ (rm12Pair ⟨S, hS⟩ b) := by
    intro S₀ hS₀ b₀
    rw [TauCeti.isMinimalRecoverySet_iff]
    refine ⟨TauCeti.isRecoverySet_of_sum_col_eq
        (sum_col_rmGenMatrix_eq_single_decide _ _ (by decide +revert)),
      not_recovery_subset_of_decide (by decide +revert)⟩
  exact hall S.1 S.2 b

/-- In Equation (6), every single-coordinate erasure in `RM(1, 2)` (`d_min - 1 = 1`)
leaves at least one set in `rm12Pair S` unerased. -/
theorem rm12Pair_erasure_limit (S : {S : Finset (Fin 2) // S.card ≤ 1})
    (x₀ : Fin 2 → ZMod 2) :
    ∃ b : Bool, x₀ ∉ rm12Pair S b := by
  have hall : ∀ (S₀ : Finset (Fin 2)) (hS₀ : S₀.card ≤ 1) (x₀ : Fin 2 → ZMod 2),
      ∃ b : Bool, x₀ ∉ rm12Pair ⟨S₀, hS₀⟩ b := by
    decide
  exact hall S.1 S.2 x₀

end RM12Example

/-! ### 2. Section 3 Table 2, Section 4 Example 1 and Figure 1, and Section 5 Example 2 (`RM(2,
4)`) -/

section RM24Example

/-- Section 3 Table 2 indexing `P₁..P₁₆` (`0..15` in 0-based `Fin 16`) of `EG(4, 2)`:
`P_{k+1}` has coordinate vector `(v_4, v_3, v_2, v_1)` equal to the big-endian 4-bit binary
expansion of `k`. -/
def pt (i : Fin 16) : Fin 4 → ZMod 2 :=
  fun j ↦ if (i.1 / 2 ^ (3 - j.1)) % 2 = 1 then 1 else 0

/-- The indexing `pt : Fin 16 → (Fin 4 → ZMod 2)` is a bijection onto `Fin 4 → ZMod 2`. -/
theorem pt_bijective : Function.Bijective pt := by
  have hinj : Function.Injective pt := by decide
  exact (Fintype.bijective_iff_injective_and_card pt).mpr ⟨hinj, by simp⟩

/-- The message symbol `a_1` in Example 1 (`S = {3}`, selecting variable `v_1 = t_4`). -/
def rm24SymA1 : {S : Finset (Fin 4) // S.card ≤ 2} := ⟨{3}, by decide⟩

/-- The kernel recovery set `S = {P₁, P₂}` for `a_1` in Example 1. -/
def rm24Kernel : Finset (Fin 4 → ZMod 2) := {pt 0, pt 1}

/-- The seven size-6 petal recovery sets `S₁..S₇` (`0..6`) for `a_1` in Example 1. -/
def rm24Petal : Fin 7 → Finset (Fin 4 → ZMod 2)
  | 0 => {pt 2, pt 3, pt 4, pt 5, pt 6, pt 7}
  | 1 => {pt 2, pt 3, pt 8, pt 9, pt 10, pt 11}
  | 2 => {pt 4, pt 5, pt 8, pt 9, pt 12, pt 13}
  | 3 => {pt 4, pt 5, pt 10, pt 11, pt 14, pt 15}
  | 4 => {pt 2, pt 3, pt 12, pt 13, pt 14, pt 15}
  | 5 => {pt 6, pt 7, pt 8, pt 9, pt 14, pt 15}
  | 6 => {pt 6, pt 7, pt 10, pt 11, pt 12, pt 13}

/-- Exact correspondence between `{P₁, P₂}`/`rm24Petal` and `rmKernelFinset`/`rmPetalFamily` for
`RM(2, 4)` and symbol `a_1`, matching Example 1 and Figure 1 (including `S₁ ∩ S₂ = {P₃, P₄}` and
`1`-design incidence `3`). -/
theorem rm24_flower_properties :
    rm24Kernel = rmKernelFinset rm24SymA1.1 ∧
      rm24Kernel.card = 2 ∧
      (Finset.univ.image rm24Petal).card = 7 ∧
      (∀ k : Fin 7, rm24Petal k ∈ rmPetalFamily 2 4 rm24SymA1.1) ∧
      (Finset.univ.image rm24Petal = rmPetalFamily 2 4 rm24SymA1.1) ∧
      (∀ k : Fin 7, (rm24Petal k).card = 6) ∧
      (rm24Petal 0 ∩ rm24Petal 1 = {pt 2, pt 3}) ∧
      (∀ x : Fin 4 → ZMod 2, x ∉ rm24Kernel →
        (Finset.univ.filter fun k : Fin 7 ↦ x ∈ rm24Petal k).card = 3) := by
  have hker : rm24Kernel = rmKernelFinset rm24SymA1.1 := by
    ext x
    rw [mem_rmKernelFinset_iff]
    revert x; decide
  have hker_card : rm24Kernel.card = 2 := by decide
  have himg_card : (Finset.univ.image rm24Petal).card = 7 := by decide
  have hpet6 : ∀ k : Fin 7, (rm24Petal k).card = 6 := by decide
  have hnot0 : ∀ k : Fin 7, (0 : Fin 4 → ZMod 2) ∉ rm24Petal k := by decide
  have hmem : ∀ k : Fin 7, rm24Petal k ∈ rmPetalFamily 2 4 rm24SymA1.1 := by
    have hall : ∀ k : Fin 7, TauCeti.IsRecoverySet (rmGenMatrix 2 4) rm24SymA1 (rm24Petal k) :=
      fun k ↦ TauCeti.isRecoverySet_of_sum_col_eq
        (sum_col_rmGenMatrix_eq_single_decide _ _ (by revert k; decide))
    intro k
    rw [← mem_rmPetalFamily_iff_isMinimalRecoverySet (r := 2) (m := 4) (by omega)
      (S := rm24SymA1)]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hker]; revert k; decide
    · rw [TauCeti.isMinimalRecoverySet_iff]
      refine ⟨hall k, fun R' hR'ss hR' ↦ ?_⟩
      obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
      have hlt : R'' ⊂ rm24Petal k := lt_of_le_of_lt hR''sub hR'ss
      have hcardR'' : R''.card < 6 := by
        have hk6 : (rm24Petal k).card = 6 := hpet6 k
        linarith [Finset.card_lt_card hlt]
      have hne : R'' ≠ rmKernelFinset rm24SymA1.1 := by
        intro heq
        have h0 : (0 : Fin 4 → ZMod 2) ∈ rm24Petal k :=
          hlt.le (heq ▸ zero_mem_rmKernelFinset _)
        exact hnot0 k h0
      have hlb := recovery_set_size_lower_bound (r := 2) (m := 4) (by omega)
        (S := rm24SymA1) hR''min hne
      change 2 ^ (2 + 1) - 2 ^ 1 ≤ R''.card at hlb
      omega
    · have hc := hpet6 k
      change (rm24Petal k).card = 2 ^ 3 - 2 ^ 1
      omega
  have himg_eq : Finset.univ.image rm24Petal = rmPetalFamily 2 4 rm24SymA1.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      rcases Finset.mem_image.mp hT with ⟨k, _, rfl⟩
      exact hmem k
    · have hc : (rmPetalFamily 2 4 rm24SymA1.1).card = 7 := by
        rw [card_rmPetalFamily (by decide)]
        change qBinom (2 : ℕ) 3 2 = 7
        rw [← show 3 - 1 = 2 by rfl, qBinom_symm (2 : ℕ) (by omega : 1 ≤ 3)]
        exact qBinom_two_three_one
      rw [hc, himg_card]
  have hinter01 : rm24Petal 0 ∩ rm24Petal 1 = {pt 2, pt 3} := by decide
  have hinc : ∀ x : Fin 4 → ZMod 2, x ∉ rm24Kernel →
      (Finset.univ.filter fun k : Fin 7 ↦ x ∈ rm24Petal k).card = 3 := by
    decide
  exact ⟨hker, hker_card, himg_card, hmem, himg_eq, hpet6, hinter01, hinc⟩

/-- Helper: Box 1 majority vote for `rm24SymA1` on `RM(2, 4)` coincides with the majority vote
over the `1 + 7 = 8` explicit sets `{rm24Kernel} ∪ {rm24Petal 0..6}`. -/
private lemma rmOneStepErrorMLD_rm24_a1_eq (y : (Fin 4 → ZMod 2) → ZMod 2) :
    rmOneStepErrorMLD 2 4 y rm24SymA1 =
      majorityBit (fun opt : Option (Fin 7) ↦
        match opt with
        | none => ∑ x ∈ rm24Kernel, y x
        | some k => ∑ x ∈ rm24Petal k, y x) := by
  classical
  have hfl := rm24_flower_properties
  have hker := hfl.1
  have himg := hfl.2.2.2.2.1
  have hinj : Function.Injective rm24Petal := by
    intro k₁ k₂ heq
    by_contra hne
    have hsub : (Finset.univ.erase k₂).image rm24Petal = Finset.univ.image rm24Petal := by
      ext T; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
        true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k = k₂
        · subst hk; exact ⟨k₁, hne, heq⟩
        · exact ⟨k, hk, rfl⟩
    have hcard := congrArg Finset.card hsub
    have hle : ((Finset.univ.erase k₂).image rm24Petal).card ≤ 6 := by
      calc ((Finset.univ.erase k₂).image rm24Petal).card
          ≤ (Finset.univ.erase k₂).card := Finset.card_image_le
        _ = 6 := by simp
    linarith [hfl.2.2.1]
  have hbij : ∀ F : rmPetalSubspaces 2 rm24SymA1.1,
      ∃! k : Fin 7, rm24Petal k = rmPetalFinset rm24SymA1.1 F.1 := by
    intro F
    have hT : rmPetalFinset rm24SymA1.1 F.1 ∈ Finset.univ.image rm24Petal := by
      rw [himg]
      exact mem_rmPetalFamily_iff.mpr ⟨F.1, F.2, rfl⟩
    rcases Finset.mem_image.mp hT with ⟨k, _, hk⟩
    exact ⟨k, hk, fun k' hk' ↦ hinj (hk'.trans hk.symm)⟩
  let eSub : rmPetalSubspaces 2 rm24SymA1.1 ≃ Fin 7 :=
    { toFun := fun F ↦ Classical.choose (hbij F)
      invFun := fun k ↦
        let hT : rm24Petal k ∈ rmPetalFamily 2 4 rm24SymA1.1 :=
          himg ▸ Finset.mem_image_of_mem rm24Petal (Finset.mem_univ k)
        ⟨Classical.choose (mem_rmPetalFamily_iff.mp hT),
          (Classical.choose_spec (mem_rmPetalFamily_iff.mp hT)).1⟩
      left_inv := fun F ↦ by
        dsimp only
        set k := Classical.choose (hbij F)
        have hk : rm24Petal k = rmPetalFinset rm24SymA1.1 F.1 :=
          (Classical.choose_spec (hbij F)).1
        have hT : rm24Petal k ∈ rmPetalFamily 2 4 rm24SymA1.1 :=
          himg ▸ Finset.mem_image_of_mem rm24Petal (Finset.mem_univ k)
        have hspec := Classical.choose_spec (mem_rmPetalFamily_iff.mp hT)
        exact Subtype.ext (rmPetalFinset_injOn 2 rm24SymA1.1 hspec.1 F.2 (hspec.2.trans hk))
      right_inv := fun k ↦ by
        dsimp only
        have hT : rm24Petal k ∈ rmPetalFamily 2 4 rm24SymA1.1 :=
          himg ▸ Finset.mem_image_of_mem rm24Petal (Finset.mem_univ k)
        have hspec := Classical.choose_spec (mem_rmPetalFamily_iff.mp hT)
        apply hinj
        exact (Classical.choose_spec
          (hbij ⟨Classical.choose (mem_rmPetalFamily_iff.mp hT), hspec.1⟩)).1.trans hspec.2 }
  let e : Option (rmPetalSubspaces 2 rm24SymA1.1) ≃ Option (Fin 7) := Equiv.optionCongr eSub
  have hvotes : ∀ opt : Option (rmPetalSubspaces 2 rm24SymA1.1),
      (∑ x ∈ boxRecoveryFamily 2 4 rm24SymA1 opt, y x) =
        match e opt with
        | none => ∑ x ∈ rm24Kernel, y x
        | some k => ∑ x ∈ rm24Petal k, y x := by
    rintro (_ | F)
    · rw [boxRecoveryFamily_none, hker]
      rfl
    · rw [boxRecoveryFamily_some]
      have he : e (some F) = some (eSub F) := rfl
      rw [he]
      have hk : rm24Petal (eSub F) = rmPetalFinset rm24SymA1.1 F.1 :=
        (Classical.choose_spec (hbij F)).1
      dsimp only
      rw [hk]
  rw [rmOneStepErrorMLD_def, oneStepMLDSymbol_def]
  simp_rw [hvotes, majorityBit_def, Fintype.card_congr e]
  have hcardFilt :
      (Finset.univ.filter fun opt : Option (rmPetalSubspaces 2 rm24SymA1.1) ↦
          (match e opt with
            | none => ∑ x ∈ rm24Kernel, y x
            | some k => ∑ x ∈ rm24Petal k, y x) = 1).card =
        (Finset.univ.filter fun b : Option (Fin 7) ↦
          (match b with
            | none => ∑ x ∈ rm24Kernel, y x
            | some k => ∑ x ∈ rm24Petal k, y x) = 1).card := by
    refine Finset.card_bij (fun opt _ ↦ e opt) ?_ ?_ ?_
    · intro opt hopt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hopt).2⟩
    · intro opt₁ _ opt₂ _ heq
      exact e.injective heq
    · intro b hb
      refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
      simpa using (Finset.mem_filter.mp hb).2
  rw [hcardFilt]

/-- Section 5 (Example 2) `RM(2, 4)` 2-error example: for message `a₁ = 1` (all other
message symbols `0`), two errors at `P₃` (`pt 2`) and `P₅` (`pt 4`) affect five distinct petals
(`S₁` twice, leaving its vote at `1`, and `S₂, S₃, S₄, S₅` once each, flipping their `4` votes
from `1` to `0`), producing a `4`–`4` tie that `majorityBit` breaks to `0 ≠ 1`, causing
`rmOneStepErrorMLD 2 4 y rm24SymA1` to fail. -/
theorem rm24_two_error_failure_a1 :
    let a : {S : Finset (Fin 4) // S.card ≤ 2} → ZMod 2 := fun S ↦ if S = rm24SymA1 then 1 else 0
    let y : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦
      if x = pt 2 ∨ x = pt 4 then rmEncode 2 4 a x + 1 else rmEncode 2 4 a x
    hammingDist y (rmEncode 2 4 a) = 2 ∧ rmOneStepErrorMLD 2 4 y rm24SymA1 ≠ a rm24SymA1 := by
  intro a y
  have hdist : hammingDist y (rmEncode 2 4 a) = 2 := by
    have hf : (Finset.univ.filter fun x ↦ y x ≠ rmEncode 2 4 a x) = {pt 2, pt 4} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, y]
      by_cases h24 : x = pt 2 ∨ x = pt 4
      · simp [h24]
      · simp [h24]
    rw [hammingDist, hf]
    decide
  refine ⟨hdist, ?_⟩
  rw [rmOneStepErrorMLD_rm24_a1_eq]
  have ha1 : a rm24SymA1 = 1 := rfl
  rw [ha1]
  have henc : ∀ x, rmEncode 2 4 a x = x 3 := by
    intro x
    rw [rmEncode_apply, Finset.sum_eq_single rm24SymA1]
    · simp [a, rm24SymA1]
    · intro S _ hS; simp [a, hS]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hzero : majorityBit (fun opt : Option (Fin 7) ↦
      match opt with
      | none => ∑ x ∈ rm24Kernel, y x
      | some k => ∑ x ∈ rm24Petal k, y x) = 0 := by
    refine majorityBit_eq_zero_of_two_mul_card_one_le ?_
    have hk : (∑ x ∈ rm24Kernel, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 1 ∧
        (∑ x ∈ rm24Petal 0, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 1 ∧
        (∑ x ∈ rm24Petal 1, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 0 ∧
        (∑ x ∈ rm24Petal 2, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 0 ∧
        (∑ x ∈ rm24Petal 3, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 0 ∧
        (∑ x ∈ rm24Petal 4, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 0 ∧
        (∑ x ∈ rm24Petal 5, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 1 ∧
        (∑ x ∈ rm24Petal 6, if x = pt 2 ∨ x = pt 4 then x 3 + 1 else x 3) = 1 := by
      decide
    have hsub : (Finset.univ.filter fun opt : Option (Fin 7) ↦
        (match opt with
          | none => ∑ x ∈ rm24Kernel, y x
          | some k => ∑ x ∈ rm24Petal k, y x) = 1) ⊆ {none, some 0, some 5, some 6} := by
      intro opt hopt
      have hval := (Finset.mem_filter.mp hopt).2
      simp only [y, henc] at hval
      rcases opt with _ | k
      · simp
      · fin_cases k
        · simp
        · exact False.elim (by simp [hk.2.2.1] at hval)
        · exact False.elim (by simp [hk.2.2.2.1] at hval)
        · exact False.elim (by simp [hk.2.2.2.2.1] at hval)
        · exact False.elim (by simp [hk.2.2.2.2.2.1] at hval)
        · simp
        · simp
    have hcard : (Finset.univ.filter fun opt : Option (Fin 7) ↦
        (match opt with
          | none => ∑ x ∈ rm24Kernel, y x
          | some k => ∑ x ∈ rm24Petal k, y x) = 1).card ≤ 4 :=
      (Finset.card_le_card hsub).trans (by decide)
    have hcard8 : Fintype.card (Option (Fin 7)) = 8 := by decide
    omega
  rw [hzero]
  decide

/-- Section 5 (Example 2) `RM(2, 4)` erasure example: `{P₁, P₃, P₅, P₇}` (size `4 = d_min`)
blocks all `8` recovery sets in `boxRecoveryFamily 2 4 rm24SymA1`, whereas every erasure set of
size at most `3 = d_min - 1` leaves at least one recovery set unblocked. -/
theorem rm24_four_erasure_blocking_and_three_unblocked :
    let T4 : Finset (Fin 4 → ZMod 2) := {pt 0, pt 2, pt 4, pt 6}
    T4.card = 4 ∧
      (∀ b : Option (rmPetalSubspaces 2 rm24SymA1.1),
        (boxRecoveryFamily 2 4 rm24SymA1 b ∩ T4).Nonempty) ∧
      (∀ T : Finset (Fin 4 → ZMod 2), T.card ≤ 3 →
        ∃ b : Option (rmPetalSubspaces 2 rm24SymA1.1),
          Disjoint (boxRecoveryFamily 2 4 rm24SymA1 b) T) := by
  intro T4
  have hfl := rm24_flower_properties
  have hker := hfl.1
  have himg := hfl.2.2.2.2.1
  refine ⟨by decide, fun b ↦ ?_, fun T hT ↦ ?_⟩
  · rcases b with _ | F
    · rw [boxRecoveryFamily_none, ← hker]
      exact ⟨pt 0, by decide⟩
    · have hmem : rmPetalFinset rm24SymA1.1 F.1 ∈ Finset.univ.image rm24Petal := by
        rw [himg]
        exact mem_rmPetalFamily_iff.mpr ⟨F.1, F.2, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      rw [boxRecoveryFamily_some, ← hk]
      fin_cases k <;> decide
  · let y : (Fin 4 → ZMod 2) → Option (ZMod 2) := fun x ↦ if x ∈ T then none else some 0
    have her : (erasedCoords y).ncard ≤ 2 ^ (4 - 2) - 1 := by
      have hset : erasedCoords y = (T : Set (Fin 4 → ZMod 2)) := by
        ext x; simp [erasedCoords_def, y]
      rw [hset, Set.ncard_coe_finset]
      omega
    obtain ⟨b, hb⟩ :=
      exists_unblocked_boxRecoveryFamily (r := 2) (m := 4) (by omega) rm24SymA1 y her
    refine ⟨b, Finset.disjoint_left.mpr fun x hxR hxT ↦ ?_⟩
    have hsome := hb x hxR
    simp [y, hxT] at hsome

end RM24Example

/-! ### 3. `RM(1, 3)` witnesses (Section 4, Theorem 5 & Theorem 6 at `ℓ = r`) -/

section RM13Counterexample

/-- In `RM(1, 3)` (`r = 1`, `m = 3`), consider the order-1 symbol `a_1` (`S = {0}`), for which
`rmKernelFinset S.1 = {000, 100}` has size `2^1 = 2`. The `4`-element set
`T = {100, 110, 101, 011}` is an `IsMinimalRecoverySet` for `a_1` of cardinality `4 > 2`. -/
theorem rm13_nonoptimal_minimal_recovery_set :
    let S : {S : Finset (Fin 3) // S.card ≤ 1} := ⟨{0}, by decide⟩
    let T : Finset (Fin 3 → ZMod 2) :=
      {![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}
    S.1.card = 1 ∧
      T.card = 4 ∧
      TauCeti.IsMinimalRecoverySet (rmGenMatrix 1 3) S T := by
  intro S T
  refine ⟨by decide, by decide, ?_⟩
  rw [TauCeti.isMinimalRecoverySet_iff]
  refine ⟨TauCeti.isRecoverySet_of_sum_col_eq
      (sum_col_rmGenMatrix_eq_single_decide T S (by decide)), fun R' hR'ss hR' ↦ ?_⟩
  obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
  have hlt : R'' ⊂ T := lt_of_le_of_lt hR''sub hR'ss
  have hsum := (sum_col_rmGenMatrix_eq_single_iff 1 3 R'' S).mp hR''min.sum_col_eq
  have h0 := hsum ⟨∅, by decide⟩
  have h1 := hsum ⟨{0}, by decide⟩
  have h2 := hsum ⟨{1}, by decide⟩
  have h3 := hsum ⟨{2}, by decide⟩
  have h0ne : (⟨∅, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
    have : (∅ : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
    simp at this
  have h2ne : (⟨{1}, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
    have : ({1} : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
    simp only [Finset.singleton_inj] at this
    exact absurd this (by decide)
  have h3ne : (⟨{2}, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
    have : ({2} : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
    simp only [Finset.singleton_inj] at this
    exact absurd this (by decide)
  simp only [rmSubsetMonomial_apply, Finset.prod_empty,
    ite_eq_right_iff.mpr fun h ↦ absurd h h0ne] at h0
  simp only [rmSubsetMonomial_apply, Finset.prod_singleton] at h1
  simp only [rmSubsetMonomial_apply, Finset.prod_singleton,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2ne] at h2
  simp only [rmSubsetMonomial_apply, Finset.prod_singleton,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3ne] at h3
  let v0 : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v1 : Fin 3 → ZMod 2 := ![1, 1, 0]
  let v2 : Fin 3 → ZMod 2 := ![1, 0, 1]
  let v3 : Fin 3 → ZMod 2 := ![0, 1, 1]
  let mkSub (b0 b1 b2 b3 : Bool) : Finset (Fin 3 → ZMod 2) :=
    (if b0 then {v0} else ∅) ∪ (if b1 then {v1} else ∅) ∪
      (if b2 then {v2} else ∅) ∪ (if b3 then {v3} else ∅)
  let b0 := decide (v0 ∈ R'')
  let b1 := decide (v1 ∈ R'')
  let b2 := decide (v2 ∈ R'')
  let b3 := decide (v3 ∈ R'')
  have hR''eq : R'' = mkSub b0 b1 b2 b3 := by
    ext x
    constructor
    · intro hx
      have hxT : x ∈ T := hlt.1 hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl | rfl
      · have hb : b0 = true := decide_eq_true hx
        simp [mkSub, hb, v0]
      · have hb : b1 = true := decide_eq_true hx
        simp [mkSub, hb, v1]
      · have hb : b2 = true := decide_eq_true hx
        simp [mkSub, hb, v2]
      · have hb : b3 = true := decide_eq_true hx
        simp [mkSub, hb, v3]
    · intro hx
      simp only [mkSub, Finset.mem_union] at hx
      rcases hx with ((hx0 | hx1) | hx2) | hx3
      · by_cases hb : b0 = true
        · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hx0
          subst hx0; exact of_decide_eq_true hb
        · simp [hb] at hx0
      · by_cases hb : b1 = true
        · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hx1
          subst hx1; exact of_decide_eq_true hb
        · simp [hb] at hx1
      · by_cases hb : b2 = true
        · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hx2
          subst hx2; exact of_decide_eq_true hb
        · simp [hb] at hx2
      · by_cases hb : b3 = true
        · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hx3
          subst hx3; exact of_decide_eq_true hb
        · simp [hb] at hx3
  have hnotall : ¬ (b0 && b1 && b2 && b3) := by
    intro hall
    simp only [Bool.and_eq_true, b0, b1, b2, b3, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩
    apply hlt.2
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hbad : ∀ c0 c1 c2 c3 : Bool, ¬ (c0 && c1 && c2 && c3) →
      ¬ ((∑ x ∈ mkSub c0 c1 c2 c3, (1 : ZMod 2)) = 0 ∧
         (∑ x ∈ mkSub c0 c1 c2 c3, x 0) = 1 ∧
         (∑ x ∈ mkSub c0 c1 c2 c3, x 1) = 0 ∧
         (∑ x ∈ mkSub c0 c1 c2 c3, x 2) = 0) := by
    decide
  rw [hR''eq] at h0 h1 h2 h3
  exact hbad b0 b1 b2 b3 hnotall ⟨h0, h1, h2, h3⟩

/-- In `RM(1, 3)` (`r = ℓ = 1`), there are `4` total minimal recovery sets of size `2` (`{000, 100}`
plus the `3` affine coset complements `{010, 110}`, `{001, 101}`, `{011, 111}`), corresponding to
`1 + qBinom 2 (3 - 1) 1 = 1 + 3 = 4`. -/
theorem rm13_count_minimal_recovery_sets_size_two :
    let S : {S : Finset (Fin 3) // S.card ≤ 1} := ⟨{0}, by decide⟩
    {R : Finset (Fin 3 → ZMod 2) |
      R.card = 2 ∧ TauCeti.IsMinimalRecoverySet (rmGenMatrix 1 3) S R}.ncard = 4 := by
  intro S
  have hset_eq : {R : Finset (Fin 3 → ZMod 2) |
      R.card = 2 ∧ TauCeti.IsMinimalRecoverySet (rmGenMatrix 1 3) S R} =
      ((Finset.univ.filter fun R : Finset (Fin 3 → ZMod 2) ↦
        R.card = 2 ∧ ∑ x ∈ R, (rmGenMatrix 1 3).col x = Pi.single S 1) :
        Set (Finset (Fin 3 → ZMod 2))) := by
    ext R
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      and_congr_right_iff]
    intro hcard
    refine ⟨fun hmin ↦ hmin.sum_col_eq, fun hsum ↦ ?_⟩
    rw [TauCeti.isMinimalRecoverySet_iff]
    refine ⟨TauCeti.isRecoverySet_of_sum_col_eq hsum, fun R' hR'ss hR' ↦ ?_⟩
    obtain ⟨R'', hR''sub, hR''min⟩ := TauCeti.exists_subset_isMinimalRecoverySet hR'
    have hlt2 : R''.card < 2 := by
      have := lt_of_le_of_lt (Finset.card_le_card hR''sub) (Finset.card_lt_card hR'ss)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : R''.card ≤ 1) with h0c | h1c
    · have h0 := hR''min.sum_col_eq
      rw [Finset.card_eq_zero.mp h0c, Finset.sum_empty] at h0
      have hS := congrFun h0 S
      simp at hS
    · rcases Finset.card_eq_one.mp h1c with ⟨x, hx⟩
      have h1 := hR''min.sum_col_eq
      rw [hx, Finset.sum_singleton] at h1
      have h0 := congrFun h1 ⟨∅, by decide⟩
      have hne : (⟨∅, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
        have : (∅ : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
        simp at this
      simp only [Matrix.col_apply, rmGenMatrix_apply, rmSubsetMonomial_apply, Finset.prod_empty,
        Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
      exact absurd h0 (by decide)
  rw [hset_eq, Set.ncard_coe_finset]
  have hrew : (Finset.univ.filter fun R : Finset (Fin 3 → ZMod 2) ↦
      R.card = 2 ∧ ∑ x ∈ R, (rmGenMatrix 1 3).col x = Pi.single S 1) =
      Finset.univ.filter fun R : Finset (Fin 3 → ZMod 2) ↦
        R.card = 2 ∧ (∑ x ∈ R, (1 : ZMod 2)) = 0 ∧ (∑ x ∈ R, x 0) = 1 ∧
          (∑ x ∈ R, x 1) = 0 ∧ (∑ x ∈ R, x 2) = 0 := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    rw [sum_col_rmGenMatrix_eq_single_iff]
    constructor
    · intro h
      have h0 := h ⟨∅, by decide⟩
      have ha := h ⟨{0}, by decide⟩
      have hb := h ⟨{1}, by decide⟩
      have hc := h ⟨{2}, by decide⟩
      have h0ne : (⟨∅, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
        have : (∅ : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
        simp at this
      have h1ne : (⟨{1}, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
        have : ({1} : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
        simp only [Finset.singleton_inj] at this
        exact absurd this (by decide)
      have h2ne : (⟨{2}, by decide⟩ : {U : Finset (Fin 3) // U.card ≤ 1}) ≠ S := fun hEq ↦ by
        have : ({2} : Finset (Fin 3)) = {0} := congrArg Subtype.val hEq
        simp only [Finset.singleton_inj] at this
        exact absurd this (by decide)
      simp only [rmSubsetMonomial_apply, Finset.prod_empty,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0ne] at h0
      simp only [rmSubsetMonomial_apply, Finset.prod_singleton] at ha
      simp only [rmSubsetMonomial_apply, Finset.prod_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1ne] at hb
      simp only [rmSubsetMonomial_apply, Finset.prod_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2ne] at hc
      exact ⟨h0, ha, hb, hc⟩
    · rintro ⟨h0, ha, hb, hc⟩ T
      rcases eq_empty_or_singleton_fin T.2 with hT | ⟨i, hT⟩
      · have hne : T ≠ S := by
          intro heq
          have : T.1 = {0} := congrArg Subtype.val heq
          rw [hT] at this
          simp at this
        simp only [rmSubsetMonomial_apply, hT, Finset.prod_empty,
          ite_eq_right_iff.mpr fun hEq ↦ False.elim (hne hEq)]
        exact h0
      · fin_cases i
        · have hTS : T = S := Subtype.ext hT
          simp only [rmSubsetMonomial_apply, hT, Finset.prod_singleton,
            ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hTS)]
          exact ha
        · have hTS : T ≠ S := by
            intro heq
            have : T.1 = {0} := congrArg Subtype.val heq
            rw [hT] at this
            simp only [Finset.singleton_inj] at this
            exact absurd this (by decide)
          simp only [rmSubsetMonomial_apply, hT, Finset.prod_singleton,
            ite_eq_right_iff.mpr fun hEq ↦ False.elim (hTS hEq)]
          exact hb
        · have hTS : T ≠ S := by
            intro heq
            have : T.1 = {0} := congrArg Subtype.val heq
            rw [hT] at this
            simp only [Finset.singleton_inj] at this
            exact absurd this (by decide)
          simp only [rmSubsetMonomial_apply, hT, Finset.prod_singleton,
            ite_eq_right_iff.mpr fun hEq ↦ False.elim (hTS hEq)]
          exact hc
  rw [hrew]
  decide

end RM13Counterexample

end Papers.arxiv_2508_08736

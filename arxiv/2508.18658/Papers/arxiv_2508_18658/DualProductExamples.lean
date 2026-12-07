module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.DualProduct

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Concrete Shuffle Enumerations and $(1, 2)$-Dual Product Examples

This module formalizes in Lean with standard axioms the explicit enumerations of
$\mathrm{Sh}(1, 2)$, $\mathrm{Sh}(2, 2)$, and $\mathrm{QSh}(1, 2)$, together with the complete
$(1, 2)$-shuffle matrix sets and undeformed dual product $\star$ examples (`examproduct1`,
`examproduct2`, and their expansions) and a formal disproof of the non-representable matrix printed
in $\mathcal{FM}_{(123)}$. See `DualProductTwoTwoExamples` and `QuasiShuffleExamples` for the
$(2, 2)$-shuffle and quasi-shuffle examples.

## Main declarations

- `Papers.«arxiv-2508.18658».perm123`, `perm213`, `perm312`, `shuffles_one_two`: explicit
  enumeration of $\mathrm{Sh}(1, 2)$.
- `Papers.«arxiv-2508.18658».perm1234`, `perm1324`, `perm1423`, `perm2314`, `perm2413`,
  `perm3412`, `shuffles_two_two`: explicit enumeration of $\mathrm{Sh}(2, 2)$.
- `Papers.«arxiv-2508.18658».qshZero12`, `qshOne12`, `univ_quasiShuffle_one_two`: explicit
  enumeration of $\mathrm{QSh}(1, 2)$.
- `Papers.«arxiv-2508.18658».example_shuffleMatrices_one_two_omega`,
  `example_dualMul_leafΩ_graft_leafΩ`: explicit $(1, 2)$-shuffle sets and $7$-term expansion for
  $\bullet_\alpha \star B_\beta^+(\bullet_\gamma)$, plus refutation of the non-representable
  matrix printed in the second term of $\mathcal{FM}_{(123)}$.
- `Papers.«arxiv-2508.18658».example_shuffleMatrices_one_two_leafX`,
  `example_dualMul_leafX_graft_leafΩ`: explicit $(1, 2)$-shuffle sets and $5$-term expansion for
  $\bullet_x \star B_\beta^+(\bullet_\gamma)$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.5, Example 2.19 (lines 1376–1456) and Example 2.23
    (lines 1712–1719): `example_shuffleMatrices_one_two_omega`, `example_dualMul_leafΩ_graft_leafΩ`.
  - Section 2.5, Example 2.20 (lines 1458–1528) and Example 2.23
    (lines 1720–1725): `example_shuffleMatrices_one_two_leafX`, `example_dualMul_leafX_graft_leafΩ`.

## Formalization notes

All compiled source discrepancies below refer to `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):

1. Example 2.19 (line 1405): the second matrix in
   $\mathcal{FM}_{(123)}(A, B)$ prints row `1` as `(\alpha, =, r, h)`, violating `rightR_right`
   (forbidden triple `(r, h, h)`), whereas $M(\bullet_\alpha B_\beta^+(\bullet_\gamma))$ has
   `(\alpha, =, r, r)`.
2. Example 2.20 (line 1502): prints `\sigma=(311)` as a typo for
   `\sigma=(312)`.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Concrete Shuffle Enumerations and Matrix Helpers -/

section ConcreteShuffles

/-- `(1, 2)`-shuffle `(123)` on `Fin (1 + 2)`. -/
@[expose] def perm123 : Equiv.Perm (Fin (1 + 2)) := 1

/-- `(1, 2)`-shuffle `(213)` on `Fin (1 + 2)` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
@[expose] def perm213 : Equiv.Perm (Fin (1 + 2)) where
  toFun i := match i.1 with | 0 => 1 | 1 => 0 | _ => 2
  invFun i := match i.1 with | 0 => 1 | 1 => 0 | _ => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `(1, 2)`-shuffle `(312)` on `Fin (1 + 2)` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
@[expose] def perm312 : Equiv.Perm (Fin (1 + 2)) where
  toFun i := match i.1 with | 0 => 2 | 1 => 0 | _ => 1
  invFun i := match i.1 with | 0 => 1 | 1 => 2 | _ => 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Proof that `perm123` is a `(1, 2)`-shuffle. -/
theorem isShuffle_perm123 : IsShuffle 1 2 perm123 :=
  ⟨fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide),
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide⟩

/-- Proof that `perm213` is a `(1, 2)`-shuffle. -/
theorem isShuffle_perm213 : IsShuffle 1 2 perm213 :=
  ⟨fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide),
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide⟩

/-- Proof that `perm312` is a `(1, 2)`-shuffle. -/
theorem isShuffle_perm312 : IsShuffle 1 2 perm312 :=
  ⟨fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide),
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide⟩

private lemma perm123_ne_perm213 : perm123 ≠ perm213 :=
  fun h ↦ by cases DFunLike.congr_fun h 0
private lemma perm123_ne_perm312 : perm123 ≠ perm312 :=
  fun h ↦ by cases DFunLike.congr_fun h 0
private lemma perm213_ne_perm312 : perm213 ≠ perm312 :=
  fun h ↦ by cases DFunLike.congr_fun h 0

/-- Explicit enumeration of the three `(1, 2)`-shuffles `shuffles 1 2`. -/
theorem shuffles_one_two : shuffles 1 2 = {perm123, perm213, perm312} := by
  refine (Finset.eq_of_subset_of_card_le (fun σ hσ ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rw [mem_shuffles_iff]
    rcases hσ with rfl | rfl | rfl
    · exact isShuffle_perm123
    · exact isShuffle_perm213
    · exact isShuffle_perm312
  · rw [Finset.card_insert_of_notMem (by simp [perm123_ne_perm213, perm123_ne_perm312]),
      Finset.card_insert_of_notMem (by simp [perm213_ne_perm312]),
      Finset.card_singleton, card_shuffles]
    decide

/-- `(2, 2)`-shuffle `(1234)` on `Fin (2 + 2)`. -/
@[expose] def perm1234 : Equiv.Perm (Fin (2 + 2)) := 1

/-- `(2, 2)`-shuffle `(1324)` on `Fin (2 + 2)` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
@[expose] def perm1324 : Equiv.Perm (Fin (2 + 2)) where
  toFun i := match i.1 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  invFun i := match i.1 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `(2, 2)`-shuffle `(1423)` on `Fin (2 + 2)` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 2`). -/
@[expose] def perm1423 : Equiv.Perm (Fin (2 + 2)) where
  toFun i := match i.1 with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  invFun i := match i.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `(2, 2)`-shuffle `(2314)` on `Fin (2 + 2)` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`). -/
@[expose] def perm2314 : Equiv.Perm (Fin (2 + 2)) where
  toFun i := match i.1 with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3
  invFun i := match i.1 with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `(2, 2)`-shuffle `(2413)` on `Fin (2 + 2)` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
@[expose] def perm2413 : Equiv.Perm (Fin (2 + 2)) where
  toFun i := match i.1 with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  invFun i := match i.1 with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `(2, 2)`-shuffle `(3412)` on `Fin (2 + 2)` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1`). -/
@[expose] def perm3412 : Equiv.Perm (Fin (2 + 2)) where
  toFun i := match i.1 with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  invFun i := match i.1 with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma shuffles_two_two_aux :
    {perm1234, perm1324, perm1423, perm2314, perm2413, perm3412} ⊆ shuffles 2 2 := by
  intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rw [mem_shuffles_iff]
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide⟩

/-- Explicit enumeration of the six `(2, 2)`-shuffles `shuffles 2 2`. -/
theorem shuffles_two_two :
    shuffles 2 2 = {perm1234, perm1324, perm1423, perm2314, perm2413, perm3412} := by
  refine (Finset.eq_of_subset_of_card_le shuffles_two_two_aux ?_).symm
  have h1 : perm1234 ∉ ({perm1324, perm1423, perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;> [exact absurd (congrArg (· 1) h) (by decide);
      exact absurd (congrArg (· 1) h) (by decide); exact absurd (congrArg (· 0) h) (by decide);
      exact absurd (congrArg (· 0) h) (by decide); exact absurd (congrArg (· 0) h) (by decide)]
  have h2 : perm1324 ∉ ({perm1423, perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> [exact absurd (congrArg (· 1) h) (by decide);
      exact absurd (congrArg (· 0) h) (by decide); exact absurd (congrArg (· 0) h) (by decide);
      exact absurd (congrArg (· 0) h) (by decide)]
  have h3 : perm1423 ∉ ({perm2314, perm2413, perm3412} :
      Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact absurd (congrArg (· 0) h) (by decide)
  have h4 : perm2314 ∉ ({perm2413, perm3412} : Finset (Equiv.Perm (Fin (2 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> [exact absurd (congrArg (· 1) h) (by decide);
      exact absurd (congrArg (· 0) h) (by decide)]
  have h5 : perm2413 ≠ perm3412 := fun h ↦ absurd (congrArg (· 0) h) (by decide)
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem (by simp [h5]), Finset.card_singleton, card_shuffles]
  decide

/-- Proof that `perm1234` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm1234 : IsShuffle 2 2 perm1234 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proof that `perm1324` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm1324 : IsShuffle 2 2 perm1324 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proof that `perm1423` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm1423 : IsShuffle 2 2 perm1423 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proof that `perm2314` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm2314 : IsShuffle 2 2 perm2314 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proof that `perm2413` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm2413 : IsShuffle 2 2 perm2413 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proof that `perm3412` is a `(2, 2)`-shuffle. -/
theorem isShuffle_perm3412 : IsShuffle 2 2 perm3412 := by
  rw [← mem_shuffles_iff, shuffles_two_two]; simp

/-- Proper `(1, 2)`-quasi-shuffle collapsing vertex `0` of `F` onto vertex `0` of `G` (`0 ↦ 0,
1 ↦ 0, 2 ↦ 1`). -/
@[expose] def qshZero12 : QuasiShuffle 1 2 :=
  ⟨2, ⟨fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | _ => 1,
    fun y ↦ by fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩],
    fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide),
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b; all_goals first | exact absurd hab (by decide) | decide⟩⟩

/-- Proper `(1, 2)`-quasi-shuffle collapsing vertex `0` of `F` onto vertex `1` of `G` (`0 ↦ 1,
1 ↦ 0, 2 ↦ 1`). -/
@[expose] def qshOne12 : QuasiShuffle 1 2 :=
  ⟨2, ⟨fun i ↦ match i.1 with | 0 => 1 | 1 => 0 | _ => 1,
    fun y ↦ by fin_cases y <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩],
    fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (by decide),
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b; all_goals first | exact absurd hab (by decide) | decide⟩⟩

/-- Explicit enumeration of all five `(1, 2)`-quasi-shuffles `QuasiShuffle 1 2`. -/
theorem univ_quasiShuffle_one_two :
    (Finset.univ : Finset (QuasiShuffle 1 2)) =
      {QuasiShuffle.ofShuffle perm123 isShuffle_perm123,
        QuasiShuffle.ofShuffle perm213 isShuffle_perm213,
        QuasiShuffle.ofShuffle perm312 isShuffle_perm312, qshZero12, qshOne12} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases σ with ⟨n, f, hf_surj, hf₁, hf₂⟩
  have hle : n ≤ 3 := QuasiShuffle.fst_le ⟨n, f, hf_surj, hf₁, hf₂⟩
  have hge : 2 ≤ n := QuasiShuffle.max_le_fst ⟨n, f, hf_surj, hf₁, hf₂⟩
  have hn : n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl
  · have h12 : f 1 < f 2 := hf₂ (by decide : (0 : Fin 2) < 1)
    have hf1 : f 1 = 0 := by
      have := (f 1).2; have := (f 2).2; have hlt : (f 1).1 < (f 2).1 := h12
      exact Fin.ext (by omega)
    have hf2' : f 2 = 1 := by
      have := (f 1).2; have := (f 2).2; have hlt : (f 1).1 < (f 2).1 := h12
      exact Fin.ext (by omega)
    have h0 : f 0 = 0 ∨ f 0 = 1 := by
      generalize hz : f 0 = z
      fin_cases z <;> simp
    rcases h0 with h0 | h0
    · right; right; right; left
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ by
        fin_cases i <;> [exact h0; exact hf1; exact hf2'])))
    · right; right; right; right
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ by
        fin_cases i <;> [exact h0; exact hf1; exact hf2'])))
  · have hbij : Function.Bijective (f : Fin (1 + 2) → Fin (1 + 2)) :=
      (QuasiShuffle.fst_eq_add_iff_bijective ⟨3, f, hf_surj, hf₁, hf₂⟩).mp rfl
    let p : Equiv.Perm (Fin (1 + 2)) := Equiv.ofBijective (f : Fin (1 + 2) → Fin (1 + 2)) hbij
    have hp : p ∈ shuffles 1 2 := mem_shuffles_iff.mpr ⟨hf₁, hf₂⟩
    rw [shuffles_one_two, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    have hof : (⟨3, ⟨f, hf_surj, hf₁, hf₂⟩⟩ : QuasiShuffle 1 2) =
        QuasiShuffle.ofShuffle p ⟨hf₁, hf₂⟩ := rfl
    rw [hof]
    rcases hp with hp | hp | hp
    · left
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦
        congrArg (fun q : Equiv.Perm (Fin (1 + 2)) ↦ q i) hp)))
    · right; left
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦
        congrArg (fun q : Equiv.Perm (Fin (1 + 2)) ↦ q i) hp)))
    · right; right; left
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦
        congrArg (fun q : Equiv.Perm (Fin (1 + 2)) ↦ q i) hp)))

private def relTuple3 {X Ω : Type*} (C : ForestRepMatrixN X Ω (1 + 2)) :
    ForestRelSym × ForestRelSym × ForestRelSym :=
  (relAt C 0 1, relAt C 0 2, relAt C 1 2)

private lemma ext_relTuple3 {X Ω : Type*} {C₁ C₂ : ForestRepMatrixN X Ω (1 + 2)}
    (hd : ∀ i : Fin (1 + 2), decorAt C₁ i = decorAt C₂ i)
    (hr : relTuple3 C₁ = relTuple3 C₂) : C₁ = C₂ := by
  refine ForestRepMatrixN.ext_decorAt_relAt hd fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (relAt_diag C₁ _).trans (relAt_diag C₂ _).symm
    | exact (relAt_of_gt C₁ (by decide)).trans (relAt_of_gt C₂ (by decide)).symm
    | exact congrArg Prod.fst hr
    | exact congrArg (fun p ↦ p.2.1) hr
    | exact congrArg (fun p ↦ p.2.2) hr

/-- Upper-triangular `6`-tuple of relation symbols of a `4 × 5` forest matrix. -/
@[expose] def relTuple4 {X Ω : Type*} (C : ForestRepMatrixN X Ω (2 + 2)) :
    ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym × ForestRelSym :=
  (relAt C 0 1, relAt C 0 2, relAt C 0 3, relAt C 1 2, relAt C 1 3, relAt C 2 3)

/-- Two `4 × 5` forest-representable matrices agree iff they have equal decorations and equal
upper-triangular `relTuple4` signatures. -/
theorem ext_relTuple4 {X Ω : Type*} {C₁ C₂ : ForestRepMatrixN X Ω (2 + 2)}
    (hd : ∀ i : Fin (2 + 2), decorAt C₁ i = decorAt C₂ i)
    (hr : relTuple4 C₁ = relTuple4 C₂) : C₁ = C₂ := by
  refine ForestRepMatrixN.ext_decorAt_relAt hd fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (relAt_diag C₁ _).trans (relAt_diag C₂ _).symm
    | exact (relAt_of_gt C₁ (by decide)).trans (relAt_of_gt C₂ (by decide)).symm
    | exact congrArg Prod.fst hr
    | exact congrArg (fun p ↦ p.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.2.1) hr
    | exact congrArg (fun p ↦ p.2.2.2.2.2) hr

/-- Transitivity of `relAt` symbol `.ancH` along `i < j < k`. -/
theorem relAt_ancH_trans {X Ω : Type*} {n : ℕ} (C : ForestRepMatrixN X Ω n)
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h₁ : relAt C i j = .ancH) (h₂ : relAt C j k = .ancH) : relAt C i k = .ancH :=
  (relAt_eq_iff C i k .ancH).mpr (C.2.ancH_trans hij hjk
    ((relAt_eq_iff C i j .ancH).mp h₁) ((relAt_eq_iff C j k .ancH).mp h₂))

/-- Right-propagation of `relAt` symbol `.rightR` along `i < j < k`. -/
theorem relAt_rightR_right {X Ω : Type*} {n : ℕ} (C : ForestRepMatrixN X Ω n)
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h₁ : relAt C i j = .rightR) : relAt C i k = .rightR :=
  (relAt_eq_iff C i k .rightR).mpr
    (C.2.rightR_right hij hjk ((relAt_eq_iff C i j .rightR).mp h₁))

/-- Row-`i` `X`-leaf decoration forces `relAt C i j = .rightR` for every `i < j`. -/
theorem relAt_leafX_rightR {X Ω : Type*} {n : ℕ} (C : ForestRepMatrixN X Ω n)
    {i j : Fin n} {x : X} (hx : decorAt C i = .inl x) (hij : i < j) :
    relAt C i j = .rightR :=
  (relAt_eq_iff C i j .rightR).mpr
    (C.2.leafX_rightR ((decorAt_eq_iff C i (.inl x)).mp hx) hij)

private lemma match_decorAt_left {X Ω : Type*} {k l : ℕ} {σ : Equiv.Perm (Fin (k + l))}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {C : ForestRepMatrixN X Ω (k + l)}
    (hC : IsShuffleMatrixMatch σ A B C) (i : Fin k) :
    decorAt C (σ (Fin.castAdd l i)) = decorAt A i :=
  (decorAt_eq_iff C _ _).mpr ((hC.1 i).trans (inl_decorAt A i).symm)

private lemma match_decorAt_right {X Ω : Type*} {k l : ℕ} {σ : Equiv.Perm (Fin (k + l))}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {C : ForestRepMatrixN X Ω (k + l)}
    (hC : IsShuffleMatrixMatch σ A B C) (j : Fin l) :
    decorAt C (σ (Fin.natAdd k j)) = decorAt B j :=
  (decorAt_eq_iff C _ _).mpr ((hC.2.1 j).trans (inl_decorAt B j).symm)

private lemma match_relAt_left {X Ω : Type*} {k l : ℕ} {σ : Equiv.Perm (Fin (k + l))}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {C : ForestRepMatrixN X Ω (k + l)}
    (hC : IsShuffleMatrixMatch σ A B C) (i j : Fin k) :
    relAt C (σ (Fin.castAdd l i)) (σ (Fin.castAdd l j)) = relAt A i j :=
  (relAt_eq_iff C _ _ _).mpr ((hC.2.2.1 i j).trans (inr_relAt A i j).symm)

private lemma match_relAt_right {X Ω : Type*} {k l : ℕ} {σ : Equiv.Perm (Fin (k + l))}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {C : ForestRepMatrixN X Ω (k + l)}
    (hC : IsShuffleMatrixMatch σ A B C) (i j : Fin l) :
    relAt C (σ (Fin.natAdd k i)) (σ (Fin.natAdd k j)) = relAt B i j :=
  (relAt_eq_iff C _ _ _).mpr ((hC.2.2.2 i j).trans (inr_relAt B i j).symm)

/-- Membership in `(1, 2)`-shuffle matrix sets `shuffleMatrices σ A B` in terms of `decorAt` and
`relAt`. -/
theorem mem_shuffleMatrices_one_two_iff {X Ω : Type*} {σ : Equiv.Perm (Fin (1 + 2))}
    (hσ : IsShuffle 1 2 σ) {A : ForestRepMatrixN X Ω 1} {B : ForestRepMatrixN X Ω 2}
    {C : ForestRepMatrixN X Ω (1 + 2)} :
    C ∈ shuffleMatrices σ A B ↔
      decorAt C (σ 0) = decorAt A 0 ∧
      decorAt C (σ 1) = decorAt B 0 ∧
      decorAt C (σ 2) = decorAt B 1 ∧
      relAt C (σ 1) (σ 2) = relAt B 0 1 := by
  have h12 : σ (1 : Fin (1 + 2)) < σ (2 : Fin (1 + 2)) := hσ.2 (by decide : (0 : Fin 2) < 1)
  rw [mem_shuffleMatrices_iff]
  constructor
  · intro hC
    exact ⟨match_decorAt_left hC 0, match_decorAt_right hC 0,
      match_decorAt_right hC 1, match_relAt_right hC 0 1⟩
  · rintro ⟨hd0, hd1, hd2, hr12⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      change C.1 (σ 0) 0 = A.1 0 0
      rw [← inl_decorAt C, hd0, inl_decorAt]
    · fin_cases j
      · change C.1 (σ 1) 0 = B.1 0 0
        rw [← inl_decorAt C, hd1, inl_decorAt]
      · change C.1 (σ 2) 0 = B.1 1 0
        rw [← inl_decorAt C, hd2, inl_decorAt]
    · fin_cases i; fin_cases j
      change C.1 (σ 0) (σ 0).succ = A.1 0 (0 : Fin 1).succ
      rw [← inr_relAt C, ← inr_relAt A, relAt_diag, relAt_diag]
    · fin_cases i <;> fin_cases j
      · change C.1 (σ 1) (σ 1).succ = B.1 0 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, relAt_diag, relAt_diag]
      · change C.1 (σ 1) (σ 2).succ = B.1 0 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, hr12]
      · change C.1 (σ 2) (σ 1).succ = B.1 1 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B,
          relAt_of_gt C h12, relAt_of_gt B (by decide : (0 : Fin 2) < 1)]
      · change C.1 (σ 2) (σ 2).succ = B.1 1 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, relAt_diag, relAt_diag]

/-- Membership in `(2, 2)`-shuffle matrix sets `shuffleMatrices σ A B` in terms of `decorAt` and
`relAt`. -/
theorem mem_shuffleMatrices_two_two_iff {X Ω : Type*} {σ : Equiv.Perm (Fin (2 + 2))}
    (hσ : IsShuffle 2 2 σ) {A : ForestRepMatrixN X Ω 2} {B : ForestRepMatrixN X Ω 2}
    {C : ForestRepMatrixN X Ω (2 + 2)} :
    C ∈ shuffleMatrices σ A B ↔
      decorAt C (σ 0) = decorAt A 0 ∧
      decorAt C (σ 1) = decorAt A 1 ∧
      decorAt C (σ 2) = decorAt B 0 ∧
      decorAt C (σ 3) = decorAt B 1 ∧
      relAt C (σ 0) (σ 1) = relAt A 0 1 ∧
      relAt C (σ 2) (σ 3) = relAt B 0 1 := by
  have h01 : σ (0 : Fin (2 + 2)) < σ (1 : Fin (2 + 2)) := hσ.1 (by decide : (0 : Fin 2) < 1)
  have h23 : σ (2 : Fin (2 + 2)) < σ (3 : Fin (2 + 2)) := hσ.2 (by decide : (0 : Fin 2) < 1)
  rw [mem_shuffleMatrices_iff]
  constructor
  · intro hC
    exact ⟨match_decorAt_left hC 0, match_decorAt_left hC 1,
      match_decorAt_right hC 0, match_decorAt_right hC 1,
      match_relAt_left hC 0 1, match_relAt_right hC 0 1⟩
  · rintro ⟨hd0, hd1, hd2, hd3, hr01, hr23⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      · change C.1 (σ 0) 0 = A.1 0 0
        rw [← inl_decorAt C, hd0, inl_decorAt]
      · change C.1 (σ 1) 0 = A.1 1 0
        rw [← inl_decorAt C, hd1, inl_decorAt]
    · fin_cases j
      · change C.1 (σ 2) 0 = B.1 0 0
        rw [← inl_decorAt C, hd2, inl_decorAt]
      · change C.1 (σ 3) 0 = B.1 1 0
        rw [← inl_decorAt C, hd3, inl_decorAt]
    · fin_cases i <;> fin_cases j
      · change C.1 (σ 0) (σ 0).succ = A.1 0 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt A, relAt_diag, relAt_diag]
      · change C.1 (σ 0) (σ 1).succ = A.1 0 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt A, hr01]
      · change C.1 (σ 1) (σ 0).succ = A.1 1 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt A,
          relAt_of_gt C h01, relAt_of_gt A (by decide : (0 : Fin 2) < 1)]
      · change C.1 (σ 1) (σ 1).succ = A.1 1 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt A, relAt_diag, relAt_diag]
    · fin_cases i <;> fin_cases j
      · change C.1 (σ 2) (σ 2).succ = B.1 0 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, relAt_diag, relAt_diag]
      · change C.1 (σ 2) (σ 3).succ = B.1 0 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, hr23]
      · change C.1 (σ 3) (σ 2).succ = B.1 1 (0 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B,
          relAt_of_gt C h23, relAt_of_gt B (by decide : (0 : Fin 2) < 1)]
      · change C.1 (σ 3) (σ 3).succ = B.1 1 (1 : Fin 2).succ
        rw [← inr_relAt C, ← inr_relAt B, relAt_diag, relAt_diag]

/-- On embedded shuffles `QuasiShuffle.ofShuffle σ hσ`, `quasiShuffleMatrices` coincides with
`shuffleMatrices σ A B`. -/
theorem quasiShuffleMatrices_ofShuffle {X Ω : Type*} {k l : ℕ}
    (σ : Equiv.Perm (Fin (k + l))) (hσ : IsShuffle k l σ)
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l) :
    (quasiShuffleMatrices (QuasiShuffle.ofShuffle σ hσ) A B :
      Finset (ForestRepMatrixN X Ω (k + l))) = shuffleMatrices σ A B := by
  ext C
  refine (mem_quasiShuffleMatrices_iff (σ := QuasiShuffle.ofShuffle σ hσ) (C := C)).trans ?_
  refine Iff.trans ?_ (mem_shuffleMatrices_iff (σ := σ) (C := C)).symm
  refine ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄, ?_⟩⟩
  intro i j hij
  have h := congrArg Fin.val (σ.injective hij)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

/-- Reindexes a shuffle-matrix sum along weight equalities `k = k'` and `l = l'`. -/
theorem sum_shuffles_castWeight {X Ω R : Type*} [CommSemiring R] (μ : R)
    {k l k' l' : ℕ} (hk : k = k') (hl : l = l')
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l) :
    (∑ σ ∈ shuffles k l, ∑ C ∈ shuffleMatrices σ A B,
        basisForest R μ (ofForestMatrixN C)) =
      ∑ σ ∈ shuffles k' l',
        ∑ C ∈ shuffleMatrices σ (A.castWeight hk) (B.castWeight hl),
          basisForest R μ (ofForestMatrixN C) := by
  subst hk hl
  simp only [ForestRepMatrixN.castWeight_rfl]

/-- Reindexes a quasi-shuffle-matrix sum along weight equalities `k = k'` and `l = l'`. -/
theorem sum_quasiShuffles_castWeight {X Ω R : Type*} [CommSemiring R] (μ : R)
    {k l k' l' : ℕ} (hk : k = k') (hl : l = l')
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l) :
    (∑ σ : QuasiShuffle k l, ∑ C ∈ quasiShuffleMatrices σ A B,
        μ ^ (k + l - σ.1) • basisForest R μ (ofForestMatrixN C)) =
      ∑ σ : QuasiShuffle k' l',
        ∑ C ∈ quasiShuffleMatrices σ (A.castWeight hk) (B.castWeight hl),
          μ ^ (k' + l' - σ.1) • basisForest R μ (ofForestMatrixN C) := by
  subst hk hl
  simp only [ForestRepMatrixN.castWeight_rfl]

/-- Distinct `relAt A i j ≠ relAt B i j` entries separate forest-representable matrices `A ≠ B`.
-/
theorem ne_of_relAt_ne {X Ω : Type*} {n : ℕ} {A B : ForestRepMatrixN X Ω n}
    (i j : Fin n) (r₁ r₂ : ForestRelSym)
    (h₁ : relAt A i j = r₁) (h₂ : relAt B i j = r₂) (hne : r₁ ≠ r₂) : A ≠ B :=
  fun h ↦ hne (h₁ ▸ h₂ ▸ congrArg (fun M ↦ relAt M i j) h)

end ConcreteShuffles

/-! ### 2. First Dual Product Example (`leafΩForest α ⋆ graftForest β (leafΩForest γ)`) -/

section FirstDualProductExample

/-- Explicit verification of the `(1, 2)`-shuffle matrix sets for
`F = leafΩForest α` and `G = graftForest β (leafΩForest γ)` (`2 + 2 + 3 = 7` matrices), plus
refutation of the non-representable `(r, h, h)` matrix printed in the second term of `(123)`. -/
theorem example_shuffleMatrices_one_two_omega {X Ω : Type*} (α β γ : Ω) :
    let F : DecoratedForest X Ω := leafΩForest α
    let G : DecoratedForest X Ω := graftForest β (leafΩForest γ)
    let A : ForestRepMatrixN X Ω 1 := (toForestMatrixN F).castWeight (by simp [F])
    let B : ForestRepMatrixN X Ω 2 := (toForestMatrixN G).castWeight (by simp [G])
    let H₁ : DecoratedForest X Ω := graftForest α (graftForest β (leafΩForest γ))
    let H₂ : DecoratedForest X Ω := leafΩForest α * graftForest β (leafΩForest γ)
    let H₃ : DecoratedForest X Ω := graftForest β (graftForest α (leafΩForest γ))
    let H₄ : DecoratedForest X Ω := graftForest β (leafΩForest α * leafΩForest γ)
    let H₅ : DecoratedForest X Ω := graftForest β (graftForest γ (leafΩForest α))
    let H₆ : DecoratedForest X Ω := graftForest β (leafΩForest γ * leafΩForest α)
    let H₇ : DecoratedForest X Ω := graftForest β (leafΩForest γ) * leafΩForest α
    let bad123 : RawForestMatrix X Ω 3 := Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => .inl (.inr α)
      | 0, 1 => .inr .eqSym
      | 0, 2 => .inr .rightR
      | 0, 3 => .inr .ancH
      | 1, 0 => .inl (.inr β)
      | 1, 1 => .inr .zero
      | 1, 2 => .inr .eqSym
      | 1, 3 => .inr .ancH
      | 2, 0 => .inl (.inr γ)
      | 2, 1 => .inr .zero
      | 2, 2 => .inr .zero
      | _, _ => .inr .eqSym
    (shuffleMatrices perm123 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁]),
        (toForestMatrixN H₂).castWeight (by simp [H₂])} ∧
    (shuffleMatrices perm213 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₃).castWeight (by simp [H₃]),
        (toForestMatrixN H₄).castWeight (by simp [H₄])} ∧
    (shuffleMatrices perm312 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₅).castWeight (by simp [H₅]),
        (toForestMatrixN H₆).castWeight (by simp [H₆]),
        (toForestMatrixN H₇).castWeight (by simp [H₇])} ∧
    ¬ IsForestRepresentable bad123 := by
  intro F G A B H₁ H₂ H₃ H₄ H₅ H₆ H₇ bad123
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm123,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr12⟩
      have hd0' : decorAt C 0 = .inr α := hd0
      have hd1' : decorAt C 1 = .inr β := hd1
      have hd2' : decorAt C 2 = .inr γ := hd2
      have hr12' : relAt C 1 2 = .ancH := hr12
      rcases relAt_of_lt C (by decide : (0 : Fin 3) < 1) with h01 | h01 <;>
        rcases relAt_of_lt C (by decide : (0 : Fin 3) < 2) with h02 | h02
      · left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd1' | exact hd2') ?_
        simp only [relTuple3, h01, h02, hr12']; rfl
      · exfalso
        have h := relAt_ancH_trans C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) h01 hr12'
        rw [h02] at h; cases h
      · exfalso
        have h := relAt_rightR_right C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) h01
        rw [h02] at h; cases h
      · right; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd1' | exact hd2') ?_
        simp only [relTuple3, h01, h02, hr12']; rfl
    · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm213,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr02⟩
      have hd0' : decorAt C 1 = .inr α := hd0
      have hd1' : decorAt C 0 = .inr β := hd1
      have hd2' : decorAt C 2 = .inr γ := hd2
      have hr02' : relAt C 0 2 = .ancH := hr02
      rcases relAt_of_lt C (by decide : (0 : Fin 3) < 1) with h01 | h01 <;>
        rcases relAt_of_lt C (by decide : (1 : Fin 3) < 2) with h12 | h12
      · left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd0' | exact hd2') ?_
        simp only [relTuple3, h01, hr02', h12]; rfl
      · right; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd0' | exact hd2') ?_
        simp only [relTuple3, h01, hr02', h12]; rfl
      · exfalso
        have h := relAt_rightR_right C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) h01
        rw [hr02'] at h; cases h
      · exfalso
        have h := relAt_rightR_right C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) h01
        rw [hr02'] at h; cases h
    · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm312,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr01⟩
      have hd0' : decorAt C 2 = .inr α := hd0
      have hd1' : decorAt C 0 = .inr β := hd1
      have hd2' : decorAt C 1 = .inr γ := hd2
      have hr01' : relAt C 0 1 = .ancH := hr01
      rcases relAt_of_lt C (by decide : (0 : Fin 3) < 2) with h02 | h02 <;>
        rcases relAt_of_lt C (by decide : (1 : Fin 3) < 2) with h12 | h12
      · left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
      · right; left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
      · exfalso
        have h := relAt_ancH_trans C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) hr01' h12
        rw [h02] at h; cases h
      · right; right; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
    · rintro (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hrep
    have h := hrep.rightR_right (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2) rfl
    cases h

private lemma sum_eq_of_coe_1 {α M : Type*} [AddCommMonoid M]
    {s : Finset α} {f : α → M} {a₁ : α} (hs : (s : Set α) = {a₁}) :
    ∑ x ∈ s, f x = f a₁ := by
  classical
  have hs' : s = {a₁} := by
    ext x; simpa only [Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_singleton] using
      Set.ext_iff.mp hs x
  rw [hs', Finset.sum_singleton]

private lemma sum_eq_of_coe_2 {α M : Type*} [AddCommMonoid M]
    {s : Finset α} {f : α → M} {a₁ a₂ : α} (hs : (s : Set α) = {a₁, a₂}) (h12 : a₁ ≠ a₂) :
    ∑ x ∈ s, f x = f a₁ + f a₂ := by
  classical
  have hs' : s = {a₁, a₂} := by
    ext x
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs x
  rw [hs', Finset.sum_pair h12]

private lemma sum_eq_of_coe_3 {α M : Type*} [AddCommMonoid M]
    {s : Finset α} {f : α → M} {a₁ a₂ a₃ : α}
    (hs : (s : Set α) = {a₁, a₂, a₃}) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∑ x ∈ s, f x = f a₁ + f a₂ + f a₃ := by
  classical
  have hs' : s = {a₁, a₂, a₃} := by
    ext x
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton] using Set.ext_iff.mp hs x
  rw [hs', Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]

private lemma sum_shuffles_one_two_add {M : Type*} [AddCommMonoid M]
    (g : Equiv.Perm (Fin (1 + 2)) → M) :
    ∑ σ ∈ shuffles 1 2, g σ = g perm123 + g perm213 + g perm312 := by
  have h1 : perm123 ∉ ({perm213, perm312} : Finset (Equiv.Perm (Fin (1 + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, perm123_ne_perm213, perm123_ne_perm312,
      or_self, not_false_eq_true]
  rw [shuffles_one_two, Finset.sum_insert h1, Finset.sum_pair perm213_ne_perm312, add_assoc]

private noncomputable def sumShuffle {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (σ : Equiv.Perm (Fin (k + l))) : MoerdijkBialg R (0 : R) X Ω :=
  ∑ C ∈ shuffleMatrices σ A B, basisForest R (0 : R) (ofForestMatrixN C)

private lemma sumShuffle_eq_sum_coe_1 {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : Equiv.Perm (Fin (k + l))}
    {C₁ : ForestRepMatrixN X Ω (k + l)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (k + l))) = {C₁}) :
    sumShuffle A B σ = basisForest R (0 : R) (ofForestMatrixN C₁) :=
  sum_eq_of_coe_1 hs

private lemma sumShuffle_eq_sum_coe_2 {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : Equiv.Perm (Fin (k + l))}
    {C₁ C₂ : ForestRepMatrixN X Ω (k + l)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (k + l))) = {C₁, C₂})
    (h12 : C₁ ≠ C₂) :
    sumShuffle A B σ =
      basisForest R (0 : R) (ofForestMatrixN C₁) + basisForest R (0 : R) (ofForestMatrixN C₂) :=
  sum_eq_of_coe_2 hs h12

private lemma sumShuffle_eq_sum_coe_3 {R X Ω : Type*} [CommSemiring R] {k l : ℕ}
    {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l} {σ : Equiv.Perm (Fin (k + l))}
    {C₁ C₂ C₃ : ForestRepMatrixN X Ω (k + l)}
    (hs : (shuffleMatrices σ A B : Set (ForestRepMatrixN X Ω (k + l))) = {C₁, C₂, C₃})
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) :
    sumShuffle A B σ =
      basisForest R (0 : R) (ofForestMatrixN C₁) + basisForest R (0 : R) (ofForestMatrixN C₂) +
        basisForest R (0 : R) (ofForestMatrixN C₃) :=
  sum_eq_of_coe_3 hs h12 h13 h23

private lemma dualMul_basisForest_eq_sum_shuffles_one_two (R : Type*) [CommSemiring R]
    {X Ω : Type*} {F G : DecoratedForest X Ω} (hF : F.weight = 1) (hG : G.weight = 2) :
    dualMul R (basisForest R (0 : R) F) (basisForest R (0 : R) G) =
      sumShuffle (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm123 +
      sumShuffle (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm213 +
      sumShuffle (R := R) ((toForestMatrixN F).castWeight hF)
          ((toForestMatrixN G).castWeight hG) perm312 := by
  rw [dualMul_basisForest_eq_sum_shuffles, sum_shuffles_castWeight (0 : R) hF hG]
  exact sum_shuffles_one_two_add
    (sumShuffle (R := R) ((toForestMatrixN F).castWeight hF) ((toForestMatrixN G).castWeight hG))

/-- Explicit `7`-term expansion of `leafΩForest α ⋆ graftForest β (leafΩForest γ)`. -/
theorem example_dualMul_leafΩ_graft_leafΩ (R : Type*) [CommSemiring R] {X Ω : Type*}
    (α β γ : Ω) :
    dualMul R (basisForest R (0 : R) (leafΩForest (X := X) α))
        (basisForest R (0 : R) (graftForest β (leafΩForest γ))) =
      basisForest R (0 : R) (graftForest α (graftForest β (leafΩForest γ))) +
      basisForest R (0 : R) (leafΩForest α * graftForest β (leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (graftForest α (leafΩForest γ))) +
      basisForest R (0 : R) (graftForest β (leafΩForest α * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafΩForest α))) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafΩForest α)) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ) * leafΩForest α) := by
  have ⟨hs1, hs2, hs3, _⟩ := example_shuffleMatrices_one_two_omega (X := X) α β γ
  rw [dualMul_basisForest_eq_sum_shuffles_one_two R
      (show (leafΩForest (X := X) α).weight = 1 by simp)
      (show (graftForest β (leafΩForest (X := X) γ)).weight = 2 by simp),
    sumShuffle_eq_sum_coe_2 hs1 (ne_of_relAt_ne 0 1 .ancH .rightR rfl rfl (by decide)),
    sumShuffle_eq_sum_coe_2 hs2 (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide)),
    sumShuffle_eq_sum_coe_3 hs3
      (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
      (ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide))
      (ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide))]
  simp only [ofForestMatrixN_castWeight, ofForestMatrixN_toForestMatrixN]
  abel

end FirstDualProductExample

/-! ### 3. Second Dual Product Example (`leafXForest x ⋆ graftForest β (leafΩForest γ)`) -/

section SecondDualProductExample

/-- Explicit verification of the `(1, 2)`-shuffle matrix sets for
`F = leafXForest x` and `G = graftForest β (leafΩForest γ)` (`1 + 1 + 3 = 5` matrices). -/
theorem example_shuffleMatrices_one_two_leafX {X Ω : Type*} (x : X) (β γ : Ω) :
    let F : DecoratedForest X Ω := leafXForest x
    let G : DecoratedForest X Ω := graftForest β (leafΩForest γ)
    let A : ForestRepMatrixN X Ω 1 := (toForestMatrixN F).castWeight (by simp [F])
    let B : ForestRepMatrixN X Ω 2 := (toForestMatrixN G).castWeight (by simp [G])
    let H₁ : DecoratedForest X Ω := leafXForest x * graftForest β (leafΩForest γ)
    let H₂ : DecoratedForest X Ω := graftForest β (leafXForest x * leafΩForest γ)
    let H₃ : DecoratedForest X Ω := graftForest β (graftForest γ (leafXForest x))
    let H₄ : DecoratedForest X Ω := graftForest β (leafΩForest γ * leafXForest x)
    let H₅ : DecoratedForest X Ω := graftForest β (leafΩForest γ) * leafXForest x
    (shuffleMatrices perm123 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₁).castWeight (by simp [H₁])} ∧
    (shuffleMatrices perm213 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₂).castWeight (by simp [H₂])} ∧
    (shuffleMatrices perm312 A B : Set (ForestRepMatrixN X Ω (1 + 2))) =
      {(toForestMatrixN H₃).castWeight (by simp [H₃]),
        (toForestMatrixN H₄).castWeight (by simp [H₄]),
        (toForestMatrixN H₅).castWeight (by simp [H₅])} := by
  intro F G A B H₁ H₂ H₃ H₄ H₅
  refine ⟨?_, ?_, ?_⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm123,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr12⟩
      have hd0' : decorAt C 0 = .inl x := hd0
      have hd1' : decorAt C 1 = .inr β := hd1
      have hd2' : decorAt C 2 = .inr γ := hd2
      have hr12' : relAt C 1 2 = .ancH := hr12
      have h01 : relAt C 0 1 = .rightR :=
        relAt_leafX_rightR C hd0' (by decide : (0 : Fin (1 + 2)) < 1)
      have h02 : relAt C 0 2 = .rightR :=
        relAt_leafX_rightR C hd0' (by decide : (0 : Fin (1 + 2)) < 2)
      refine ext_relTuple3
        (fun i ↦ by fin_cases i <;> first | exact hd0' | exact hd1' | exact hd2') ?_
      simp only [relTuple3, h01, h02, hr12']; rfl
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm213,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr02⟩
      have hd0' : decorAt C 1 = .inl x := hd0
      have hd1' : decorAt C 0 = .inr β := hd1
      have hd2' : decorAt C 2 = .inr γ := hd2
      have hr02' : relAt C 0 2 = .ancH := hr02
      have h12 : relAt C 1 2 = .rightR :=
        relAt_leafX_rightR C hd0' (by decide : (1 : Fin (1 + 2)) < 2)
      have h01 : relAt C 0 1 = .ancH := by
        rcases relAt_of_lt C (by decide : (0 : Fin (1 + 2)) < 1) with h | h
        · exact h
        · exfalso
          have hbad := relAt_rightR_right C (by decide : (0 : Fin (1 + 2)) < 1)
            (by decide : (1 : Fin (1 + 2)) < 2) h
          rw [hr02'] at hbad; cases hbad
      refine ext_relTuple3
        (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd0' | exact hd2') ?_
      simp only [relTuple3, h01, hr02', h12]; rfl
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · ext C
    simp only [Finset.mem_coe, mem_shuffleMatrices_one_two_iff isShuffle_perm312,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd0, hd1, hd2, hr01⟩
      have hd0' : decorAt C 2 = .inl x := hd0
      have hd1' : decorAt C 0 = .inr β := hd1
      have hd2' : decorAt C 1 = .inr γ := hd2
      have hr01' : relAt C 0 1 = .ancH := hr01
      rcases relAt_of_lt C (by decide : (0 : Fin (1 + 2)) < 2) with h02 | h02 <;>
        rcases relAt_of_lt C (by decide : (1 : Fin (1 + 2)) < 2) with h12 | h12
      · left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
      · right; left; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
      · exfalso
        have h := relAt_ancH_trans C (by decide : (0 : Fin (1 + 2)) < 1)
          (by decide : (1 : Fin (1 + 2)) < 2) hr01' h12
        rw [h02] at h; cases h
      · right; right; refine ext_relTuple3
          (fun i ↦ by fin_cases i <;> first | exact hd1' | exact hd2' | exact hd0') ?_
        simp only [relTuple3, hr01', h02, h12]; rfl
    · rintro (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit `5`-term expansion of `jX R 0 x ⋆ graftForest β (leafΩForest γ)`. -/
theorem example_dualMul_leafX_graft_leafΩ (R : Type*) [CommSemiring R] {X Ω : Type*}
    (x : X) (β γ : Ω) :
    dualMul R (jX R (0 : R) x) (basisForest R (0 : R) (graftForest β (leafΩForest γ))) =
      basisForest R (0 : R) (leafXForest x * graftForest β (leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (leafXForest x * leafΩForest γ)) +
      basisForest R (0 : R) (graftForest β (graftForest γ (leafXForest x))) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ * leafXForest x)) +
      basisForest R (0 : R) (graftForest β (leafΩForest γ) * leafXForest x) := by
  have ⟨hs1, hs2, hs3⟩ := example_shuffleMatrices_one_two_leafX (X := X) x β γ
  rw [jX_def, dualMul_basisForest_eq_sum_shuffles_one_two R
      (show (leafXForest (Ω := Ω) x).weight = 1 by simp)
      (show (graftForest β (leafΩForest (X := X) γ)).weight = 2 by simp),
    sumShuffle_eq_sum_coe_1 hs1,
    sumShuffle_eq_sum_coe_1 hs2,
    sumShuffle_eq_sum_coe_3 hs3
      (ne_of_relAt_ne 1 2 .ancH .rightR rfl rfl (by decide))
      (ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide))
      (ne_of_relAt_ne 0 2 .ancH .rightR rfl rfl (by decide))]
  simp only [ofForestMatrixN_castWeight, ofForestMatrixN_toForestMatrixN]
  abel

end SecondDualProductExample

end Papers.arxiv_2508_18658

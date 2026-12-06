module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.TransitionOperator

/-!
# Lower and Upper Reachability for Imprecise Markov Chains

This module formalizes upper reachability and the four literature definitions `(LR0)`, `(LR1)`,
`(LR2)`, and `(LR3)` of lower reachability for imprecise Markov chains on finite state spaces. We
prove the characterization of upper reachability via single homogeneous transition matrices in
convex sets, the equivalence `(LR0) ⇔ (LR1)` on credal Markov sets together with the closedness of
the complement of the stabilized backward-reachability sequence under an extreme transition matrix,
the implication chain `(LR3) ⇒ (LR2) ⇒ (LR1) ⇔ (LR0)`, concrete `Fin 4` and `Fin 3` credal
counterexamples separating `(LR0)` from `(LR2)` and `(LR2)` from `(LR3)`, and the four-way
equivalence of `(LR0)`, `(LR1)`, `(LR2)`, and `(LR3)` when the target set `D` is closed.

## Main declarations

- `Papers.«arxiv-2512.16696».UpperReaches`,
  `Papers.«arxiv-2512.16696».upperReaches_iff_exists_mem_pow_pos`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.upperReaches_iff_exists_mem_pow_pos`: upper
  reachability and its single-matrix power characterization under convexity.
- `Papers.«arxiv-2512.16696».LowerReachesLR0`, `Papers.«arxiv-2512.16696».lrSeq`,
  `Papers.«arxiv-2512.16696».lrStopIndex`, `Papers.«arxiv-2512.16696».LowerReachesLR1`,
  `Papers.«arxiv-2512.16696».LowerReachesLR2`, `Papers.«arxiv-2512.16696».LowerReachesLR3`: the four
  definitions of lower reachability and the monotone finitely-stabilizing set sequence `lrSeq`.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_extremePoints_compl_lrSeq_closed`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesLR1`: extreme-point
  witness closing the complement of `lrSeq` and the equivalence `(LR0) ⇔ (LR1)`.
- `Papers.«arxiv-2512.16696».LowerReachesLR3.lowerReachesLR2`,
  `Papers.«arxiv-2512.16696».LowerReachesLR2.lowerReachesLR0`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerReachesLR2_imp_lowerReachesLR1`: forward
  implication chain `(LR3) ⇒ (LR2) ⇒ (LR1) ⇔ (LR0)`.
- `Papers.«arxiv-2512.16696».lr0NotLr2Matrix`, `Papers.«arxiv-2512.16696».lr0NotLr2Credal`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_lr0NotLr2Credal`,
  `Papers.«arxiv-2512.16696».lowerReachesLR0_lr0NotLr2Credal`,
  `Papers.«arxiv-2512.16696».not_lowerReachesLR2_lr0NotLr2Credal`: four-state credal Markov set
  separating `(LR0)` from `(LR2)`.
- `Papers.«arxiv-2512.16696».crisisMatrix`, `Papers.«arxiv-2512.16696».crisisCredal`,
  `Papers.«arxiv-2512.16696».isCredalMarkovSet_crisisCredal`,
  `Papers.«arxiv-2512.16696».lowerReachesLR2_crisisCredal`,
  `Papers.«arxiv-2512.16696».not_lowerReachesLR3_crisisCredal`: three-state credal Markov set
  separating `(LR2)` from `(LR3)`.
- `Papers.«arxiv-2512.16696».IsClosedTarget`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.tfae_lowerReaches_of_isClosedTarget`: equivalence of
  all four lower-reachability conditions when `D` is closed under every transition matrix in `𝒯`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{subsec:reachability}`,
  lines 629–859):
  - `\label{def:uppereach}` (lines 637–645): `UpperReaches`,
    `upperReaches_iff_exists_mem_pow_pos`,
    `IsCredalMarkovSet.upperReaches_iff_exists_mem_pow_pos`.
  - `\label{def:lowereach}` and `(LR1)`–`(LR3)` (lines 646–659): `LowerReachesLR0`, `lrSeq`,
    `lrStopIndex`, `LowerReachesLR1`, `LowerReachesLR2`, `LowerReachesLR3`.
  - Equivalence of `(LR0)` and `(LR1)` (lines 668–732):
    `IsCredalMarkovSet.exists_mem_extremePoints_compl_lrSeq_closed`,
    `IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesLR1`.
  - Implication chain (line 735): `LowerReachesLR3.lowerReachesLR2`,
    `LowerReachesLR2.lowerReachesLR0`, `IsCredalMarkovSet.lowerReachesLR2_imp_lowerReachesLR1`.
  - Four-state example `(LR0) ⇏ (LR2)` (lines 738–783): `lr0NotLr2Matrix`, `lr0NotLr2Credal`,
    `isCredalMarkovSet_lr0NotLr2Credal`, `lowerReachesLR0_lr0NotLr2Credal`,
    `not_lowerReachesLR2_lr0NotLr2Credal`.
  - `\label{ex:crisis}` (lines 784–843): `crisisMatrix`, `crisisCredal`,
    `isCredalMarkovSet_crisisCredal`, `crisisMatrix_zero_pow_six_eq_zero`,
    `crisisMatrix_one_pow_six_eq_zero`, `crisisMatrix_pow_five_pos`,
    `lowerReachesLR2_crisisCredal`, `lowerTransOp_iterate_crisisCredal_eq_zero`,
    `not_lowerReachesLR3_crisisCredal`.
  - Equivalence under closed target set (lines 845–858): `IsClosedTarget`,
    `IsCredalMarkovSet.tfae_lowerReaches_of_isClosedTarget`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open Set
open scoped Matrix Papers.arxiv_2512_16696

/-! ### Upper Reachability and Convex Single-Matrix Characterization -/

section UpperReachabilityDefs

variable {X : Type*} [Fintype X]

/-- A target set `D ⊆ X` is upper reachable from `x` with respect to `𝒯` if
`((upperTransOp 𝒯)^[n] (D.indicator 1)) x > 0` for some `n : ℕ`. -/
def UpperReaches (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) : Prop :=
  ∃ n : ℕ, 0 < ((upperTransOp 𝒯)^[n] (D.indicator 1)) x

theorem upperReaches_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) :
    UpperReaches 𝒯 D x ↔ ∃ n : ℕ, 0 < ((upperTransOp 𝒯)^[n] (D.indicator 1)) x := Iff.rfl

@[simp, grind =]
theorem upperReaches_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    UpperReaches 𝒯 D x ↔ ∃ n : ℕ, 0 < ((upperTransOp 𝒯)^[n] (D.indicator 1)) x := Iff.rfl

end UpperReachabilityDefs

section MatrixEntryMono

variable {X : Type*} [Fintype X]

private lemma mul_entry_le_of_nonneg {A A' B B' : Matrix X X ℝ}
    (hA₀ : ∀ u v, 0 ≤ A u v) (hB₀ : ∀ u v, 0 ≤ B u v)
    (hA : ∀ u v, A u v ≤ A' u v) (hB : ∀ u v, B u v ≤ B' u v) (u v : X) :
    (A * B) u v ≤ (A' * B') u v := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hA'₀ : 0 ≤ A' u w := (hA₀ u w).trans (hA u w)
  exact mul_le_mul (hA u w) (hB w v) (hB₀ w v) hA'₀

end MatrixEntryMono

section UpperReachabilityConvex

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma list_prod_nonneg {L : List (Matrix X X ℝ)}
    (hL : ∀ M ∈ L, ∀ u v, 0 ≤ M u v) :
    ∀ u v, 0 ≤ L.prod u v := by
  induction L with
  | nil =>
    intro u v
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons M L ih =>
    intro u v
    simp only [List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (hL M List.mem_cons_self u w) ?_
    exact ih (fun N hN ↦ hL N (List.mem_cons_of_mem M hN)) w v

private lemma smul_list_prod_entry_le_pow {L : List (Matrix X X ℝ)} {T : Matrix X X ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hL₀ : ∀ M ∈ L, ∀ u v, 0 ≤ M u v)
    (hL_le : ∀ M ∈ L, ∀ u v, c * M u v ≤ T u v) :
    ∀ u v, c ^ L.length * L.prod u v ≤ (T ^ L.length) u v := by
  induction L with
  | nil => intro u v; simp
  | cons M L ih =>
    intro u v
    simp only [List.length_cons, pow_succ', List.prod_cons]
    have hL₀' : ∀ N ∈ L, ∀ a b, 0 ≤ N a b := fun N hN ↦ hL₀ N (List.mem_cons_of_mem M hN)
    have hL_le' : ∀ N ∈ L, ∀ a b, c * N a b ≤ T a b :=
      fun N hN ↦ hL_le N (List.mem_cons_of_mem M hN)
    have hprod₀ := list_prod_nonneg hL₀'
    have h₁ : c ^ (L.length + 1) * (M * L.prod) u v =
        ((c • M) * (c ^ L.length • L.prod)) u v := by
      simp only [pow_succ', Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [pow_succ'] at h₁; rw [h₁]
    exact mul_entry_le_of_nonneg
      (fun a b ↦ mul_nonneg hc (hL₀ M List.mem_cons_self a b))
      (fun a b ↦ mul_nonneg (pow_nonneg hc _) (hprod₀ a b))
      (hL_le M List.mem_cons_self) (ih hL₀' hL_le') u v

private lemma exists_list_prod_pos_of_upperTransOp_iterate_pos {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) {g : X → ℝ} (hg : 0 ≤ g) :
    ∀ (n : ℕ) (x : X), 0 < ((upperTransOp 𝒯)^[n] g) x →
      ∃ L : List (Matrix X X ℝ), L.length = n ∧ (∀ M ∈ L, M ∈ 𝒯) ∧ 0 < (L.prod *ᵥ g) x := by
  intro n
  induction n with
  | zero => intro x hx; exact ⟨[], rfl, by simp, by simpa using hx⟩
  | succ n ih =>
    intro x hx
    have hneX : Nonempty X := ⟨x⟩
    rw [Function.iterate_succ', Function.comp_apply, upperTransOp_apply] at hx
    have hUpper : IsUpperTransitionOp (upperTransOp 𝒯) := isUpperTransitionOp_upperTransOp h𝒯 hne
    let h := (upperTransOp 𝒯)^[n] g
    have hh_nonneg : 0 ≤ h := (hUpper.iterate n).nonneg_of_nonneg hg
    have hbdd := bddAbove_image_mulVec_of_subset_rowStochastic h𝒯 h x
    obtain ⟨ _, ⟨T₁, hT₁, rfl⟩, hT₁_pos⟩ :=
      (lt_csSup_iff hbdd (hne.image _)).mp hx
    have hex_y : ∃ y ∈ Finset.univ, 0 < T₁ x y * h y := by
      by_contra! hle
      have hsum_le : ∑ y : X, T₁ x y * h y ≤ 0 := Finset.sum_nonpos hle
      exact (not_lt_of_ge hsum_le) hT₁_pos
    obtain ⟨y, -, hy_pos⟩ := hex_y
    have hT₁_nonneg : ∀ a b, 0 ≤ T₁ a b :=
      fun a b ↦ Matrix.nonneg_of_mem_rowStochastic (h𝒯 hT₁)
    have hy_h_pos : 0 < h y := by
      by_contra hle
      have hhy : h y ≤ 0 := not_lt.mp hle
      have hmul_le : T₁ x y * h y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hT₁_nonneg x y) hhy
      exact (not_lt_of_ge hmul_le) hy_pos
    have hT₁xy_pos : 0 < T₁ x y :=
      pos_of_mul_pos_left hy_pos (hh_nonneg y)
    obtain ⟨L, hL_len, hL_mem, hL_pos⟩ := ih y hy_h_pos
    refine ⟨T₁ :: L, by simp [hL_len], ?_, ?_⟩
    · intro M hM
      rcases List.mem_cons.mp hM with rfl | hML
      · exact hT₁
      · exact hL_mem M hML
    · simp only [List.prod_cons, ← Matrix.mulVec_mulVec]
      have hLg_nonneg : 0 ≤ L.prod *ᵥ g := fun z ↦ by
        refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ (hg w)
        exact list_prod_nonneg
          (fun M hM a b ↦ Matrix.nonneg_of_mem_rowStochastic (h𝒯 (hL_mem M hM))) z w
      have hterm : T₁ x y * (L.prod *ᵥ g) y ≤ (T₁ *ᵥ (L.prod *ᵥ g)) x := by
        refine Finset.single_le_sum (fun z _ ↦ mul_nonneg (hT₁_nonneg x z) (hLg_nonneg z)) ?_
        exact Finset.mem_univ y
      exact lt_of_lt_of_le (mul_pos hT₁xy_pos hL_pos) hterm

private lemma mulVec_pow_le_upperTransOp_iterate {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (g : X → ℝ) (n : ℕ) (x : X) :
    ((T ^ n) *ᵥ g) x ≤ ((upperTransOp 𝒯)^[n] g) x := by
  have hneX : Nonempty X := ⟨x⟩
  have hU : IsUpperTransitionOp (upperTransOp 𝒯) := isUpperTransitionOp_upperTransOp h𝒯 ⟨T, hT⟩
  have hiter : ∀ k : ℕ, (T ^ k) *ᵥ g ≤ (upperTransOp 𝒯)^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Function.iterate_succ', Function.comp_apply]
      exact (mulVec_le_upperTransOp h𝒯 hT _).trans (hU.mono ih)
  exact hiter n x

/-- For a nonempty convex set `𝒯` of row-stochastic matrices, `D` is upper reachable from `x` if
and only if there exist `n : ℕ` and `T ∈ 𝒯` with `((T ^ n) *ᵥ D.indicator 1) x > 0`. -/
theorem upperReaches_iff_exists_mem_pow_pos {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) (hconv : Convex ℝ 𝒯)
    {D : Set X} {x : X} :
    UpperReaches 𝒯 D x ↔
      ∃ (n : ℕ) (T : Matrix X X ℝ), T ∈ 𝒯 ∧ 0 < ((T ^ n) *ᵥ D.indicator 1) x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hg : (0 : X → ℝ) ≤ D.indicator 1 :=
      fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
    rcases n with _ | m
    · obtain ⟨T₀, hT₀⟩ := hne
      exact ⟨0, T₀, hT₀, by simpa using hn⟩
    · obtain ⟨L, hL_len, hL_mem, hL_pos⟩ :=
        exists_list_prod_pos_of_upperTransOp_iterate_pos h𝒯 hne hg (m + 1) x hn
      let k := L.length
      have hk_eq : k = m + 1 := hL_len
      let c : ℝ := (k : ℝ)⁻¹
      have hk_pos : (0 : ℝ) < k := by
        rw [hk_eq]
        exact Nat.cast_pos.mpr (Nat.succ_pos m)
      have hc_pos : 0 < c := inv_pos.mpr hk_pos
      let T : Matrix X X ℝ := ∑ i : Fin k, c • L.get i
      have hT_mem : T ∈ 𝒯 := by
        refine hconv.sum_mem (fun _ _ ↦ hc_pos.le) ?_ (fun i _ ↦ hL_mem _ (List.get_mem L i))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hk_pos.ne'
      have hL₀ : ∀ N ∈ L, ∀ u v, 0 ≤ N u v :=
        fun N hN u v ↦ Matrix.nonneg_of_mem_rowStochastic (h𝒯 (hL_mem N hN))
      have hL_le : ∀ N ∈ L, ∀ u v, c * N u v ≤ T u v := by
        intro N hN u v
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hN
        simp only [T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.single_le_sum (f := fun j : Fin k ↦ c * (L.get j) u v)
          (fun j _ ↦ mul_nonneg hc_pos.le ?_) (Finset.mem_univ i)
        exact Matrix.nonneg_of_mem_rowStochastic (h𝒯 (hL_mem _ (List.get_mem L j)))
      have hpow_le := smul_list_prod_entry_le_pow hc_pos.le hL₀ hL_le
      refine ⟨k, T, hT_mem, ?_⟩
      have hmul_le : c ^ k * (L.prod *ᵥ D.indicator 1) x ≤ ((T ^ k) *ᵥ D.indicator 1) x := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow_le x y) (hg y)
      exact lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) hL_pos) hmul_le
  · rintro ⟨n, T, hT, hpos⟩
    exact ⟨n, lt_of_lt_of_le hpos (mulVec_pow_le_upperTransOp_iterate h𝒯 hT _ n x)⟩

/-- On a credal Markov set `𝒯`, `D` is upper reachable from `x` if and only if there exist `n : ℕ`
and `T ∈ 𝒯` such that `((T ^ n) *ᵥ D.indicator 1) x > 0`. -/
theorem IsCredalMarkovSet.upperReaches_iff_exists_mem_pow_pos {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {D : Set X} {x : X} :
    UpperReaches 𝒯 D x ↔ ∃ (n : ℕ) (T : Matrix X X ℝ), T ∈ 𝒯 ∧ 0 < ((T ^ n) *ᵥ D.indicator 1) x :=
  Papers.arxiv_2512_16696.upperReaches_iff_exists_mem_pow_pos h𝒯.subset_rowStochastic h𝒯.nonempty
    h𝒯.convex

end UpperReachabilityConvex

/-! ### Lower Reachability Definitions `(LR0)`, `(LR1)`, `(LR2)`, and `(LR3)` -/

section LowerReachabilitySeq

variable {X : Type*} [Fintype X]

/-- The monotone backward lower-reachability sequence `(D_k)_{k ∈ ℕ}` starting at `D_0 = D` with
`D_{k + 1} = D_k ∪ {z ∈ D_kᶜ | lowerTransOp 𝒯 (D_k.indicator 1) z > 0}`. -/
noncomputable def lrSeq (𝒯 : Set (Matrix X X ℝ)) (D : Set X) : ℕ → Set X
  | 0 => D
  | k + 1 => lrSeq 𝒯 D k ∪ {z ∈ (lrSeq 𝒯 D k)ᶜ | 0 < lowerTransOp 𝒯 ((lrSeq 𝒯 D k).indicator 1) z}

@[simp, grind =]
theorem lrSeq_zero (𝒯 : Set (Matrix X X ℝ)) (D : Set X) : lrSeq 𝒯 D 0 = D := rfl

theorem lrSeq_succ (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (k : ℕ) :
    lrSeq 𝒯 D (k + 1) =
      lrSeq 𝒯 D k ∪ {z ∈ (lrSeq 𝒯 D k)ᶜ | 0 < lowerTransOp 𝒯 ((lrSeq 𝒯 D k).indicator 1) z} := rfl

theorem mem_lrSeq_succ_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {k : ℕ} {x : X} :
    x ∈ lrSeq 𝒯 D (k + 1) ↔
      x ∈ lrSeq 𝒯 D k ∨ 0 < lowerTransOp 𝒯 ((lrSeq 𝒯 D k).indicator 1) x := by
  rw [lrSeq_succ, mem_union, mem_sep_iff, mem_compl_iff]
  by_cases hx : x ∈ lrSeq 𝒯 D k <;> simp [hx]

/-- The sequence `lrSeq 𝒯 D` is monotone with respect to set inclusion. -/
theorem lrSeq_mono (𝒯 : Set (Matrix X X ℝ)) (D : Set X) : Monotone (lrSeq 𝒯 D) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

/-- On a finite state space `X`, `lrSeq 𝒯 D` stabilizes at some index `k ≤ Fintype.card X`. -/
theorem exists_lrSeq_eq_succ (𝒯 : Set (Matrix X X ℝ)) (D : Set X) :
    ∃ k ≤ Fintype.card X, lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1) := by
  classical
  by_contra! hne
  have hcard_lt : ∀ k ≤ Fintype.card X,
      (lrSeq 𝒯 D k).toFinset.card < (lrSeq 𝒯 D (k + 1)).toFinset.card := by
    intro k hk
    refine Finset.card_lt_card ?_
    rw [Set.toFinset_ssubset_toFinset]
    exact ssubset_of_subset_of_ne (lrSeq_mono 𝒯 D (Nat.le_succ k)) (hne k hk)
  have hge : ∀ m ≤ Fintype.card X + 1, m ≤ (lrSeq 𝒯 D m).toFinset.card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm_le : m ≤ Fintype.card X := Nat.le_of_succ_le_succ hm
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hm)) (hcard_lt m hm_le))
  have hbound : (lrSeq 𝒯 D (Fintype.card X + 1)).toFinset.card ≤ Fintype.card X :=
    Finset.card_le_univ _
  have hcontra := (hge (Fintype.card X + 1) le_rfl).trans hbound
  omega

/-- The first stabilization index `k*` at which `lrSeq 𝒯 D k* = lrSeq 𝒯 D (k* + 1)`. -/
noncomputable def lrStopIndex (𝒯 : Set (Matrix X X ℝ)) (D : Set X) : ℕ :=
  let _ := Classical.decPred fun k ↦ lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1)
  Nat.find (let ⟨k, _, hk⟩ := exists_lrSeq_eq_succ 𝒯 D; ⟨k, hk⟩)

theorem lrStopIndex_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) :
    lrStopIndex 𝒯 D =
      (let _ := Classical.decPred fun k ↦ lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1)
       Nat.find (let ⟨k, _, hk⟩ := exists_lrSeq_eq_succ 𝒯 D; ⟨k, hk⟩)) :=
  rfl

/-- At `lrStopIndex 𝒯 D`, the sequence `lrSeq 𝒯 D` satisfies `lrSeq 𝒯 D k* = lrSeq 𝒯 D (k* + 1)`. -/
theorem lrSeq_lrStopIndex_eq_succ (𝒯 : Set (Matrix X X ℝ)) (D : Set X) :
    lrSeq 𝒯 D (lrStopIndex 𝒯 D) = lrSeq 𝒯 D (lrStopIndex 𝒯 D + 1) := by
  classical
  exact @Nat.find_spec (fun k ↦ lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1)) _
    (let ⟨k, _, hk⟩ := exists_lrSeq_eq_succ 𝒯 D; ⟨k, hk⟩)

/-- Any index `k` with `lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1)` is at least `lrStopIndex 𝒯 D`. -/
theorem lrStopIndex_le_of_eq_succ {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {k : ℕ}
    (hk : lrSeq 𝒯 D k = lrSeq 𝒯 D (k + 1)) :
    lrStopIndex 𝒯 D ≤ k := by
  classical
  exact @Nat.find_min' (fun m ↦ lrSeq 𝒯 D m = lrSeq 𝒯 D (m + 1)) _
    (let ⟨m, _, hm⟩ := exists_lrSeq_eq_succ 𝒯 D; ⟨m, hm⟩) k hk

/-- The stabilization index `lrStopIndex 𝒯 D` is bounded by `Fintype.card X`. -/
theorem lrStopIndex_le_card (𝒯 : Set (Matrix X X ℝ)) (D : Set X) :
    lrStopIndex 𝒯 D ≤ Fintype.card X := by
  obtain ⟨k, hk_le, hk_eq⟩ := exists_lrSeq_eq_succ 𝒯 D
  exact (lrStopIndex_le_of_eq_succ hk_eq).trans hk_le

/-- Once `lrSeq 𝒯 D` reaches `lrStopIndex 𝒯 D`, all subsequent terms remain equal to
`lrSeq 𝒯 D (lrStopIndex 𝒯 D)`. -/
theorem lrSeq_eq_of_ge_lrStopIndex {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {m : ℕ}
    (hm : lrStopIndex 𝒯 D ≤ m) :
    lrSeq 𝒯 D m = lrSeq 𝒯 D (lrStopIndex 𝒯 D) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, lrSeq_succ, ih, ← lrSeq_succ, ← lrSeq_lrStopIndex_eq_succ]

/-- Lower reachability `(LR1)`: `x` belongs to the stabilized set
`lrSeq 𝒯 D (lrStopIndex 𝒯 D)`. -/
def LowerReachesLR1 (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) : Prop :=
  x ∈ lrSeq 𝒯 D (lrStopIndex 𝒯 D)

theorem lowerReachesLR1_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) :
    LowerReachesLR1 𝒯 D x ↔ x ∈ lrSeq 𝒯 D (lrStopIndex 𝒯 D) := Iff.rfl

@[simp, grind =]
theorem lowerReachesLR1_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    LowerReachesLR1 𝒯 D x ↔ x ∈ lrSeq 𝒯 D (lrStopIndex 𝒯 D) := Iff.rfl

/-- `LowerReachesLR1 𝒯 D x` holds if and only if `x ∈ lrSeq 𝒯 D k` for some `k : ℕ`. -/
theorem lowerReachesLR1_iff_exists_mem_lrSeq {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    LowerReachesLR1 𝒯 D x ↔ ∃ k : ℕ, x ∈ lrSeq 𝒯 D k := by
  rw [lowerReachesLR1_iff]
  refine ⟨fun hx ↦ ⟨lrStopIndex 𝒯 D, hx⟩, ?_⟩
  rintro ⟨k, hx⟩
  rcases le_total k (lrStopIndex 𝒯 D) with hk | hk
  · exact lrSeq_mono 𝒯 D hk hx
  · rwa [← lrSeq_eq_of_ge_lrStopIndex hk]

/-- Lower reachability `(LR3)`: there exists `n : ℕ` with
`((lowerTransOp 𝒯)^[n] (D.indicator 1)) x > 0`. -/
def LowerReachesLR3 (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) : Prop :=
  ∃ n : ℕ, 0 < ((lowerTransOp 𝒯)^[n] (D.indicator 1)) x

theorem lowerReachesLR3_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) :
    LowerReachesLR3 𝒯 D x ↔ ∃ n : ℕ, 0 < ((lowerTransOp 𝒯)^[n] (D.indicator 1)) x := Iff.rfl

@[simp, grind =]
theorem lowerReachesLR3_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    LowerReachesLR3 𝒯 D x ↔ ∃ n : ℕ, 0 < ((lowerTransOp 𝒯)^[n] (D.indicator 1)) x := Iff.rfl

end LowerReachabilitySeq

section LowerReachabilityMatrixPow

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Lower reachability `(LR0)`: for every `T ∈ 𝒯`, there exists `n : ℕ` such that
`((T ^ n) *ᵥ D.indicator 1) x > 0`. -/
def LowerReachesLR0 (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) : Prop :=
  ∀ T ∈ 𝒯, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ D.indicator 1) x

theorem lowerReachesLR0_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) :
    LowerReachesLR0 𝒯 D x ↔ ∀ T ∈ 𝒯, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ D.indicator 1) x := Iff.rfl

@[simp, grind =]
theorem lowerReachesLR0_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    LowerReachesLR0 𝒯 D x ↔ ∀ T ∈ 𝒯, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ D.indicator 1) x := Iff.rfl

/-- Lower reachability `(LR2)`: there exists a uniform step count `n : ℕ` such that
`((T ^ n) *ᵥ D.indicator 1) x > 0` for all `T ∈ 𝒯`. -/
def LowerReachesLR2 (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) : Prop :=
  ∃ n : ℕ, ∀ T ∈ 𝒯, 0 < ((T ^ n) *ᵥ D.indicator 1) x

theorem lowerReachesLR2_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) (x : X) :
    LowerReachesLR2 𝒯 D x ↔ ∃ n : ℕ, ∀ T ∈ 𝒯, 0 < ((T ^ n) *ᵥ D.indicator 1) x := Iff.rfl

@[simp, grind =]
theorem lowerReachesLR2_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X} :
    LowerReachesLR2 𝒯 D x ↔ ∃ n : ℕ, ∀ T ∈ 𝒯, 0 < ((T ^ n) *ᵥ D.indicator 1) x := Iff.rfl

/-! ### Equivalence of `(LR0)` and `(LR1)` and Implication Chain -/

/-- On a credal Markov set `𝒯`, for `S = lrSeq 𝒯 D (lrStopIndex 𝒯 D)`, there exists an extreme
point `T* ∈ 𝒯.extremePoints ℝ` under which `Sᶜ` has zero one-step transition mass into `S` and zero
`n`-step hitting mass in `D` for all `n : ℕ`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_compl_lrSeq_closed
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (D : Set X) :
    ∃ T ∈ 𝒯.extremePoints ℝ,
      (∀ z ∉ lrSeq 𝒯 D (lrStopIndex 𝒯 D),
        (T *ᵥ (lrSeq 𝒯 D (lrStopIndex 𝒯 D)).indicator 1) z = 0) ∧
      (∀ z ∉ lrSeq 𝒯 D (lrStopIndex 𝒯 D), ∀ n : ℕ, ((T ^ n) *ᵥ D.indicator 1) z = 0) := by
  let S := lrSeq 𝒯 D (lrStopIndex 𝒯 D)
  obtain ⟨T, hT_ext, hT_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp (S.indicator 1)
  have hT_stoch : T ∈ Matrix.rowStochastic ℝ X :=
    h𝒯.subset_rowStochastic (extremePoints_subset hT_ext)
  have hT_nonneg : ∀ a b, 0 ≤ T a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hT_stoch
  have hS_ind_nonneg : (0 : X → ℝ) ≤ S.indicator 1 :=
    fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
  have hone : ∀ z ∉ S, (T *ᵥ S.indicator 1) z = 0 := by
    intro z hz
    have hz_not_succ : z ∉ lrSeq 𝒯 D (lrStopIndex 𝒯 D + 1) := by
      rwa [← lrSeq_lrStopIndex_eq_succ]
    have hle_zero : lowerTransOp 𝒯 (S.indicator 1) z ≤ 0 := by
      by_contra hlt
      exact hz_not_succ (mem_lrSeq_succ_iff.mpr (Or.inr (not_le.mp hlt)))
    have hge_zero : 0 ≤ (T *ᵥ S.indicator 1) z :=
      Matrix.nonneg_mulVec_of_mem_rowStochastic hT_stoch hS_ind_nonneg z
    rw [congr_fun hT_eq z] at hge_zero ⊢
    exact le_antisymm hle_zero hge_zero
  have hT_zero : ∀ z ∉ S, ∀ w ∈ S, T z w = 0 := by
    intro z hz w hw
    have hsum := hone z hz
    simp only [Matrix.mulVec, dotProduct] at hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ mul_nonneg (hT_nonneg z u) (hS_ind_nonneg u))).mp hsum w (Finset.mem_univ w)
    simpa [Set.indicator_of_mem hw] using hall
  have hpow_S : ∀ (n : ℕ) (z : X), z ∉ S → ((T ^ n) *ᵥ S.indicator 1) z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simp [Set.indicator_of_notMem hz]
    | succ n ih =>
      intro z hz
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ S
      · simp [hT_zero z hz w hw]
      · have hw_zero : ((T ^ n) *ᵥ S.indicator 1) w = 0 := ih w hw
        exact mul_eq_zero_of_right (T z w) hw_zero
  refine ⟨T, hT_ext, hone, fun z hz n ↦ ?_⟩
  have hD_sub_S : D ⊆ S := by
    simpa [S] using lrSeq_mono 𝒯 D (Nat.zero_le (lrStopIndex 𝒯 D))
  have hD_le_S : (D.indicator 1 : X → ℝ) ≤ S.indicator 1 :=
    Set.indicator_le_indicator_of_subset hD_sub_S (fun _ ↦ zero_le_one)
  have hTn_stoch : T ^ n ∈ Matrix.rowStochastic ℝ X := (Matrix.rowStochastic ℝ X).pow_mem hT_stoch n
  have hD_nonneg : 0 ≤ ((T ^ n) *ᵥ D.indicator 1) z :=
    Matrix.nonneg_mulVec_of_mem_rowStochastic hTn_stoch
      (fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) z
  have hle : ((T ^ n) *ᵥ D.indicator 1) z ≤ ((T ^ n) *ᵥ S.indicator 1) z := by
    have hsub := Matrix.nonneg_mulVec_of_mem_rowStochastic hTn_stoch (sub_nonneg.mpr hD_le_S) z
    rw [Matrix.mulVec_sub, Pi.sub_apply] at hsub
    linarith
  rw [hpow_S n z hz] at hle
  exact le_antisymm hle hD_nonneg

private lemma exists_pow_pos_of_mem_lrSeq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {D : Set X} :
    ∀ (k : ℕ) {x : X}, x ∈ lrSeq 𝒯 D k → ∀ T ∈ 𝒯, ∃ n ≤ k, 0 < ((T ^ n) *ᵥ D.indicator 1) x := by
  intro k
  induction k with
  | zero =>
    intro x hx T _
    rw [lrSeq_zero] at hx
    exact ⟨0, le_rfl, by simp [hx]⟩
  | succ k ih =>
    intro x hx T hT
    rcases mem_lrSeq_succ_iff.mp hx with hxk | hpos
    · obtain ⟨n, hn_le, hn_pos⟩ := ih hxk T hT
      exact ⟨n, hn_le.trans (Nat.le_succ k), hn_pos⟩
    · have hT_stoch := h𝒯 hT
      have hT_nonneg : ∀ a b, 0 ≤ T a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hT_stoch
      have hpos_T : 0 < (T *ᵥ (lrSeq 𝒯 D k).indicator 1) x :=
        lt_of_lt_of_le hpos (lowerTransOp_le_mulVec h𝒯 hT _ x)
      have hex_w : ∃ w ∈ Finset.univ, 0 < T x w * (lrSeq 𝒯 D k).indicator 1 w := by
        by_contra! hle
        exact (not_lt_of_ge (Finset.sum_nonpos hle)) hpos_T
      obtain ⟨w, -, hw_pos⟩ := hex_w
      have hw_mem : w ∈ lrSeq 𝒯 D k := by
        by_contra hw_not
        simp [Set.indicator_of_notMem hw_not] at hw_pos
      have hTxw_pos : 0 < T x w := by
        simpa [Set.indicator_of_mem hw_mem] using hw_pos
      obtain ⟨m, hm_le, hm_pos⟩ := ih hw_mem T hT
      refine ⟨m + 1, Nat.succ_le_succ hm_le, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hTm_stoch : T ^ m ∈ Matrix.rowStochastic ℝ X :=
        (Matrix.rowStochastic ℝ X).pow_mem hT_stoch m
      have hTm_nonneg : 0 ≤ (T ^ m) *ᵥ D.indicator 1 :=
        Matrix.nonneg_mulVec_of_mem_rowStochastic hTm_stoch
          (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
      have hterm : T x w * ((T ^ m) *ᵥ D.indicator 1) w ≤ (T *ᵥ ((T ^ m) *ᵥ D.indicator 1)) x :=
        Finset.single_le_sum (fun u _ ↦ mul_nonneg (hT_nonneg x u) (hTm_nonneg u))
          (Finset.mem_univ w)
      exact lt_of_lt_of_le (mul_pos hTxw_pos hm_pos) hterm

/-- On a credal Markov set `𝒯`, definitions `(LR0)` and `(LR1)` of lower reachability are
equivalent. -/
theorem IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesLR1 {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {D : Set X} {x : X} :
    LowerReachesLR0 𝒯 D x ↔ LowerReachesLR1 𝒯 D x := by
  refine ⟨fun hLR0 ↦ ?_, fun hLR1 T hT ↦ ?_⟩
  · rw [lowerReachesLR1_iff]
    by_contra hx_not
    obtain ⟨T, hT_ext, -, hT_zero⟩ := h𝒯.exists_mem_extremePoints_compl_lrSeq_closed D
    obtain ⟨n, hn_pos⟩ := hLR0 T (extremePoints_subset hT_ext)
    rw [hT_zero x hx_not n] at hn_pos
    exact lt_irrefl 0 hn_pos
  · obtain ⟨n, _, hn_pos⟩ :=
      exists_pow_pos_of_mem_lrSeq h𝒯.subset_rowStochastic (lrStopIndex 𝒯 D) hLR1 T hT
    exact ⟨n, hn_pos⟩

/-- For any set `𝒯` of row-stochastic matrices, `(LR3)` implies `(LR2)`. -/
theorem LowerReachesLR3.lowerReachesLR2 {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {D : Set X} {x : X} (h : LowerReachesLR3 𝒯 D x) :
    LowerReachesLR2 𝒯 D x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun T hT ↦ ?_⟩
  have hneX : Nonempty X := ⟨x⟩
  have hL : IsLowerTransitionOp (lowerTransOp 𝒯) := isLowerTransitionOp_lowerTransOp h𝒯 ⟨T, hT⟩
  have hle : ∀ k : ℕ, (lowerTransOp 𝒯)^[k] (D.indicator 1) ≤ (T ^ k) *ᵥ D.indicator 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Function.comp_apply, pow_succ', ← Matrix.mulVec_mulVec]
      exact (hL.mono ih).trans (lowerTransOp_le_mulVec h𝒯 hT _)
  exact lt_of_lt_of_le hn (hle n x)

/-- Lower reachability `(LR2)` implies `(LR0)`. -/
theorem LowerReachesLR2.lowerReachesLR0 {𝒯 : Set (Matrix X X ℝ)} {D : Set X} {x : X}
    (h : LowerReachesLR2 𝒯 D x) : LowerReachesLR0 𝒯 D x :=
  let ⟨n, hn⟩ := h; fun T hT ↦ ⟨n, hn T hT⟩

/-- On a credal Markov set `𝒯`, `(LR2)` implies `(LR1)`. -/
theorem IsCredalMarkovSet.lowerReachesLR2_imp_lowerReachesLR1 {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {D : Set X} {x : X} (h : LowerReachesLR2 𝒯 D x) :
    LowerReachesLR1 𝒯 D x := h𝒯.lowerReachesLR0_iff_lowerReachesLR1.mp h.lowerReachesLR0

/-- On a nonempty set `𝒯` of row-stochastic matrices, lower reachability `(LR0)` implies upper
reachability. -/
theorem LowerReachesLR0.upperReaches {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) {D : Set X} {x : X}
    (h : LowerReachesLR0 𝒯 D x) : UpperReaches 𝒯 D x := by
  obtain ⟨T, hT⟩ := hne
  obtain ⟨n, hn⟩ := h T hT
  exact ⟨n, lt_of_lt_of_le hn (mulVec_pow_le_upperTransOp_iterate h𝒯 hT _ n x)⟩

end LowerReachabilityMatrixPow

/-! ### Four-State Counterexample Separating `(LR0)` and `(LR2)` -/

section CounterexampleLR0NotLR2

private lemma mulVec_singleton_indicator_one {X : Type*} [Fintype X]
    (M : Matrix X X ℝ) (y x : X) :
    (M *ᵥ ({y} : Set X).indicator 1) x = M x y := by
  classical
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Parameterized `4 × 4` transition matrix on `Fin 4` separating `(LR0)` from `(LR2)`: from state
`0`, the chain moves to `1` with probability `p` and directly to target `2` with probability
`1 - p`, while `1 → 2 → 3` and `3 → 3` deterministically. -/
def lr0NotLr2Matrix (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then p else if j = 2 then 1 - p else 0)
    else if i = 1 then (if j = 2 then 1 else 0)
    else if j = 3 then 1 else 0

/-- The credal Markov set `{lr0NotLr2Matrix p | p ∈ [0, 1]}` on `Fin 4`. -/
def lr0NotLr2Credal : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  lr0NotLr2Matrix '' Set.Icc 0 1

theorem lr0NotLr2Matrix_def (p : ℝ) :
    lr0NotLr2Matrix p =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then p else if j = 2 then 1 - p else 0)
        else if i = 1 then (if j = 2 then 1 else 0)
        else if j = 3 then 1 else 0 := rfl

theorem lr0NotLr2Credal_def : lr0NotLr2Credal = lr0NotLr2Matrix '' Set.Icc 0 1 := rfl

/-- The family `lr0NotLr2Credal` is a credal Markov set on `Fin 4`. -/
theorem isCredalMarkovSet_lr0NotLr2Credal : IsCredalMarkovSet lr0NotLr2Credal := by
  refine ⟨?_, (nonempty_Icc.mpr zero_le_one).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp₀, hp₁⟩, rfl⟩
    rw [SetLike.mem_coe, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [lr0NotLr2Matrix] <;> linarith
    · fin_cases i <;> simp [lr0NotLr2Matrix, Fin.sum_univ_four]
  · refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    dsimp only [lr0NotLr2Matrix, Matrix.of_apply]
    split_ifs <;> fun_prop
  · rintro _ ⟨p, ⟨hp₀, hp₁⟩, rfl⟩ _ ⟨q, ⟨hq₀, hq₁⟩, rfl⟩ a b ha hb hab
    refine ⟨a * p + b * q, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lr0NotLr2Matrix] <;> linarith
  · intro F hF
    obtain ⟨p₀, hp₀, hF₀⟩ := hF 0
    refine ⟨p₀, hp₀, ?_⟩
    ext x y
    by_cases hx : x = 0
    · subst hx
      simpa using congr_fun (congr_fun hF₀ 0) y
    · obtain ⟨px, -, hFx⟩ := hF x
      have hrow : lr0NotLr2Matrix px x y = lr0NotLr2Matrix p₀ x y := by
        simp [lr0NotLr2Matrix, hx]
      simp only [Matrix.of_apply]
      rw [← congr_fun (congr_fun hFx x) y, hrow]

/-- Under `lr0NotLr2Credal`, target `{2}` is lower reachable from `0` in sense `(LR0)`. -/
theorem lowerReachesLR0_lr0NotLr2Credal : LowerReachesLR0 lr0NotLr2Credal {2} 0 := by
  rintro _ ⟨p, ⟨hp₀, hp₁⟩, rfl⟩
  by_cases hp : p < 1
  · refine ⟨1, ?_⟩
    rw [pow_one, mulVec_singleton_indicator_one]
    simp only [lr0NotLr2Matrix, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    linarith
  · have hp_eq : p = 1 := le_antisymm hp₁ (not_lt.mp hp)
    subst hp_eq
    refine ⟨2, ?_⟩
    rw [mulVec_singleton_indicator_one]
    simp [lr0NotLr2Matrix, sq, Matrix.mul_apply, Fin.sum_univ_four]

/-- Under `lr0NotLr2Credal`, target `{2}` is not lower reachable from `0` in sense `(LR2)`. -/
theorem not_lowerReachesLR2_lr0NotLr2Credal : ¬ LowerReachesLR2 lr0NotLr2Credal {2} 0 := by
  rintro ⟨n, hn⟩
  have hT₀_mem : lr0NotLr2Matrix 0 ∈ lr0NotLr2Credal :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hT₁_mem : lr0NotLr2Matrix 1 ∈ lr0NotLr2Credal :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rcases n with _ | _ | m
  · have h := hn (lr0NotLr2Matrix 0) hT₀_mem
    rw [pow_zero, mulVec_singleton_indicator_one] at h
    simp at h
  · have h := hn (lr0NotLr2Matrix 1) hT₁_mem
    rw [pow_one, mulVec_singleton_indicator_one] at h
    simp [lr0NotLr2Matrix] at h
  · have h₃ : ∀ (k : ℕ) (j : Fin 4),
        (lr0NotLr2Matrix 0 ^ k) 3 j = if j = 3 then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro j
        fin_cases j <;> simp
      | succ k ih =>
        intro j
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
        simp only [ih]
        fin_cases j <;> simp [lr0NotLr2Matrix]
    have h₂ : ∀ j : Fin 4, (lr0NotLr2Matrix 0 ^ 2) 0 j = if j = 3 then 1 else 0 := by
      intro j
      fin_cases j <;> simp [lr0NotLr2Matrix, sq, Matrix.mul_apply, Fin.sum_univ_four]
    have hzero : (lr0NotLr2Matrix 0 ^ (m + 2)) 0 2 = 0 := by
      rw [Nat.add_comm m 2, pow_add, Matrix.mul_apply, Fin.sum_univ_four]
      simp [h₂, h₃]
    have h := hn (lr0NotLr2Matrix 0) hT₀_mem
    rw [mulVec_singleton_indicator_one, hzero] at h
    exact lt_irrefl 0 h

end CounterexampleLR0NotLR2

/-! ### Three-State Counterexample Separating `(LR2)` and `(LR3)` -/

section CounterexampleCrisis

/-- Parameterized `3 × 3` transition matrix on `Fin 3` separating `(LR2)` from `(LR3)`: from state
`0`, the chain moves to `1` with probability `1 - q` and to `2` with probability `q`, while
`1 → 2` and `2 → 0` deterministically. -/
def crisisMatrix (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 - q else if j = 2 then q else 0)
    else if i = 1 then (if j = 2 then 1 else 0)
    else if j = 0 then 1 else 0

/-- The credal Markov set `{crisisMatrix q | q ∈ [0, 1]}` on `Fin 3`. -/
def crisisCredal : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  crisisMatrix '' Set.Icc 0 1

theorem crisisMatrix_def (q : ℝ) :
    crisisMatrix q =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 1 - q else if j = 2 then q else 0)
        else if i = 1 then (if j = 2 then 1 else 0)
        else if j = 0 then 1 else 0 := rfl

theorem crisisCredal_def : crisisCredal = crisisMatrix '' Set.Icc 0 1 := rfl

/-- The family `crisisCredal` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_crisisCredal : IsCredalMarkovSet crisisCredal := by
  refine ⟨?_, (nonempty_Icc.mpr zero_le_one).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨q, ⟨hq₀, hq₁⟩, rfl⟩
    rw [SetLike.mem_coe, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [crisisMatrix] <;> linarith
    · fin_cases i <;> simp [crisisMatrix, Fin.sum_univ_three]
  · refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    dsimp only [crisisMatrix, Matrix.of_apply]
    split_ifs <;> fun_prop
  · rintro _ ⟨p, ⟨hp₀, hp₁⟩, rfl⟩ _ ⟨q, ⟨hq₀, hq₁⟩, rfl⟩ a b ha hb hab
    refine ⟨a * p + b * q, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crisisMatrix] <;> linarith
  · intro F hF
    obtain ⟨q₀, hq₀, hF₀⟩ := hF 0
    refine ⟨q₀, hq₀, ?_⟩
    ext x y
    by_cases hx : x = 0
    · subst hx
      simpa using congr_fun (congr_fun hF₀ 0) y
    · obtain ⟨qx, -, hFx⟩ := hF x
      have hrow : crisisMatrix qx x y = crisisMatrix q₀ x y := by simp [crisisMatrix, hx]
      simp only [Matrix.of_apply]
      rw [← congr_fun (congr_fun hFx x) y, hrow]

/-- At `q = 0`, `crisisMatrix 0` is the `3`-cycle `0 → 1 → 2 → 0`, so its sixth power returns to
`0` and satisfies `(crisisMatrix 0 ^ 6) 0 2 = 0`. -/
theorem crisisMatrix_zero_pow_six_eq_zero : (crisisMatrix 0 ^ 6) 0 2 = 0 := by
  have h₃ : crisisMatrix 0 ^ 3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crisisMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have h₆ : crisisMatrix 0 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h₃, one_pow]
  simp [h₆]

/-- At `q = 1`, `crisisMatrix 1` alternates `0 ↔ 2` from state `0`, so its sixth power returns to
`0` and satisfies `(crisisMatrix 1 ^ 6) 0 2 = 0`. -/
theorem crisisMatrix_one_pow_six_eq_zero : (crisisMatrix 1 ^ 6) 0 2 = 0 := by
  have h₂ : ∀ j : Fin 3, (crisisMatrix 1 ^ 2) 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [crisisMatrix, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have h₄ : ∀ j : Fin 3, (crisisMatrix 1 ^ 4) 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [h₂]
  rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Matrix.mul_apply, Fin.sum_univ_three]
  simp [h₄, h₂]

private lemma crisisMatrix_pow_five_zero_two (q : ℝ) :
    (crisisMatrix q ^ 5) 0 2 = (1 - q) ^ 2 + q ^ 3 := by
  have h₂ : ∀ i : Fin 3, (crisisMatrix q ^ 2) i 2 =
      if i = 0 then 1 - q else if i = 1 then 0 else q := fun i ↦ by
    fin_cases i <;> simp [crisisMatrix, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have h₃ : ∀ i : Fin 3, (crisisMatrix q ^ 3) i 2 =
      if i = 0 then q ^ 2 else if i = 1 then q else 1 - q := fun i ↦ by
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    simp only [h₂]
    (fin_cases i <;> simp [crisisMatrix]); ring
  have h₄ : ∀ i : Fin 3, (crisisMatrix q ^ 4) i 2 =
      if i = 0 then 2 * q * (1 - q) else if i = 1 then 1 - q else q ^ 2 := fun i ↦ by
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    simp only [h₃]
    (fin_cases i <;> simp [crisisMatrix]); ring
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
  simp only [h₄]
  simp [crisisMatrix]
  ring

/-- For every `q ∈ [0, 1]`, `(crisisMatrix q ^ 5) 0 2 = (1 - q)^2 + q^3 > 0`. -/
theorem crisisMatrix_pow_five_pos :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 < (crisisMatrix q ^ 5) 0 2 := by
  rintro q ⟨hq₀, _⟩
  rw [crisisMatrix_pow_five_zero_two]
  rcases eq_or_lt_of_le hq₀ with rfl | hq_pos
  · norm_num
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hq_pos 3)

/-- Under `crisisCredal`, target `{2}` is lower reachable from `0` in sense `(LR2)` (with uniform
step count `n = 5`). -/
theorem lowerReachesLR2_crisisCredal : LowerReachesLR2 crisisCredal {2} 0 := by
  refine ⟨5, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [mulVec_singleton_indicator_one]
  exact crisisMatrix_pow_five_pos q hq

/-- For every `n : ℕ`, iterating the lower transition operator of `crisisCredal` on the target
indicator `({2} : Set (Fin 3)).indicator 1` yields `0` at state `0`. -/
theorem lowerTransOp_iterate_crisisCredal_eq_zero (n : ℕ) :
    ((lowerTransOp crisisCredal)^[n] (({2} : Set (Fin 3)).indicator 1)) 0 = 0 := by
  have hC := isCredalMarkovSet_crisisCredal
  have hL : IsLowerTransitionOp (lowerTransOp crisisCredal) :=
    isLowerTransitionOp_lowerTransOp hC.subset_rowStochastic hC.nonempty
  let f : Fin 3 → ℝ := ({2} : Set (Fin 3)).indicator 1
  have hf_nonneg : 0 ≤ f := fun i ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i
  have hS₀ : crisisMatrix 0 ∈ crisisCredal := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hS₁ : crisisMatrix 1 ∈ crisisCredal := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  let e₁ : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hg₁_le : lowerTransOp crisisCredal f ≤ e₁ := by
    refine (lowerTransOp_le_mulVec hC.subset_rowStochastic hS₀ f).trans ?_
    intro i
    rw [mulVec_singleton_indicator_one]
    fin_cases i <;> simp [crisisMatrix, e₁]
  have hg₂_zero : (lowerTransOp crisisCredal)^[2] f = 0 := by
    refine le_antisymm ?_ ((hL.iterate 2).nonneg_of_nonneg hf_nonneg)
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one]
    refine (hL.mono hg₁_le).trans ?_
    refine (lowerTransOp_le_mulVec hC.subset_rowStochastic hS₁ e₁).trans ?_
    intro i
    fin_cases i <;> simp [crisisMatrix, e₁, Matrix.mulVec, dotProduct]
  rcases n with _ | _ | m
  · simp
  · refine le_antisymm ?_ (hL.nonneg_of_nonneg hf_nonneg 0)
    exact (hg₁_le 0).trans (by simp [e₁])
  · have hm : (lowerTransOp crisisCredal)^[m + 2] f = 0 := by
      rw [Function.iterate_add_apply, hg₂_zero, (hL.iterate m).map_zero]
    exact congr_fun hm 0

/-- Under `crisisCredal`, target `{2}` is not lower reachable from `0` in sense `(LR3)`. -/
theorem not_lowerReachesLR3_crisisCredal : ¬ LowerReachesLR3 crisisCredal {2} 0 := by
  rintro ⟨n, hn⟩
  rw [lowerTransOp_iterate_crisisCredal_eq_zero n] at hn
  exact lt_irrefl 0 hn

end CounterexampleCrisis

/-! ### Equivalence of `(LR0)`–`(LR3)` Under a Closed Target Set -/

section ClosedTarget

variable {X : Type*}

/-- A set of states `D ⊆ X` is closed under `𝒯` if no transition matrix `T ∈ 𝒯` assigns positive
transition probability from any state in `D` to any state outside `D`. -/
def IsClosedTarget (𝒯 : Set (Matrix X X ℝ)) (D : Set X) : Prop :=
  ∀ T ∈ 𝒯, ∀ x ∈ D, ∀ y ∉ D, T x y = 0

theorem isClosedTarget_def (𝒯 : Set (Matrix X X ℝ)) (D : Set X) :
    IsClosedTarget 𝒯 D ↔ ∀ T ∈ 𝒯, ∀ x ∈ D, ∀ y ∉ D, T x y = 0 := Iff.rfl

@[simp, grind =]
theorem isClosedTarget_iff {𝒯 : Set (Matrix X X ℝ)} {D : Set X} :
    IsClosedTarget 𝒯 D ↔ ∀ T ∈ 𝒯, ∀ x ∈ D, ∀ y ∉ D, T x y = 0 := Iff.rfl

end ClosedTarget

section ClosedTargetTFAE

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma indicator_le_lowerTransOp_of_isClosedTarget {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) {D : Set X}
    (hClosed : IsClosedTarget 𝒯 D) :
    D.indicator 1 ≤ lowerTransOp 𝒯 (D.indicator 1) := by
  intro z
  rw [lowerTransOp_apply]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨T, hT, rfl⟩
  dsimp only
  have hT_stoch := h𝒯 hT
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    have hsum : (T *ᵥ D.indicator 1) z = ∑ y : X, T z y := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ D
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, hClosed T hT z hz y hy]
    rw [hsum, Matrix.sum_row_of_mem_rowStochastic hT_stoch z]
  · rw [Set.indicator_of_notMem hz]
    exact Matrix.nonneg_mulVec_of_mem_rowStochastic hT_stoch
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) z

private lemma lowerTransOp_iterate_pos_of_mem_lrSeq_of_isClosedTarget {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) {D : Set X}
    (hClosed : IsClosedTarget 𝒯 D) :
    ∀ (k : ℕ) {z : X}, z ∈ lrSeq 𝒯 D k →
      0 < ((lowerTransOp 𝒯)^[k] (D.indicator 1)) z := by
  classical
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [lrSeq_zero] at hz
    simp [hz]
  | succ k ih =>
    intro z hz
    have hneX : Nonempty X := ⟨z⟩
    let L := lowerTransOp 𝒯
    let f : X → ℝ := D.indicator 1
    have hL : IsLowerTransitionOp L := isLowerTransitionOp_lowerTransOp h𝒯 hne
    have hf_le_Lf : f ≤ L f := indicator_le_lowerTransOp_of_isClosedTarget h𝒯 hne hClosed
    have hiter_mono : L^[k] f ≤ L^[k + 1] f := by
      rw [Function.iterate_succ]
      exact (hL.iterate k).mono hf_le_Lf
    rcases mem_lrSeq_succ_iff.mp hz with hzk | hpos
    · exact lt_of_lt_of_le (ih hzk) (hiter_mono z)
    · have hSk_ne : (lrSeq 𝒯 D k).toFinset.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty, Set.toFinset_eq_empty] at hEmpty
        have hzero : (lrSeq 𝒯 D k).indicator (1 : X → ℝ) = 0 := by
          ext w
          simp [hEmpty]
        change 0 < L ((lrSeq 𝒯 D k).indicator 1) z at hpos
        rw [hzero, hL.map_zero] at hpos
        exact lt_irrefl 0 hpos
      let ε := (lrSeq 𝒯 D k).toFinset.inf' hSk_ne (L^[k] f)
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        exact ih (Set.mem_toFinset.mp hw)
      have hSk_le : ε • (lrSeq 𝒯 D k).indicator (1 : X → ℝ) ≤ L^[k] f := by
        intro w
        by_cases hw : w ∈ lrSeq 𝒯 D k
        · rw [Pi.smul_apply, Set.indicator_of_mem hw, Pi.one_apply, smul_eq_mul, mul_one]
          exact Finset.inf'_le (L^[k] f) (Set.mem_toFinset.mpr hw)
        · simp only [Pi.smul_apply, Set.indicator_of_notMem hw, smul_zero]
          exact (hL.iterate k).nonneg_of_nonneg
            (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u) w
      have hL_le : ε * L ((lrSeq 𝒯 D k).indicator 1) z ≤ (L^[k + 1] f) z := by
        have hm := hL.mono hSk_le z
        rw [hL.map_pos_smul hε_pos, Pi.smul_apply, smul_eq_mul] at hm
        rwa [Function.iterate_succ_apply']
      exact lt_of_lt_of_le (mul_pos hε_pos hpos) hL_le

/-- On a credal Markov set `𝒯`, if the target set `D` is closed under `𝒯`, then all four lower
reachability definitions `(LR0)`, `(LR1)`, `(LR2)`, and `(LR3)` are equivalent. -/
theorem IsCredalMarkovSet.tfae_lowerReaches_of_isClosedTarget {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {D : Set X} (hClosed : IsClosedTarget 𝒯 D) (x : X) :
    List.TFAE
      [LowerReachesLR0 𝒯 D x, LowerReachesLR1 𝒯 D x,
       LowerReachesLR2 𝒯 D x, LowerReachesLR3 𝒯 D x] := by
  tfae_have 1 → 2 := h𝒯.lowerReachesLR0_iff_lowerReachesLR1.mp
  tfae_have 2 → 4 := fun hLR1 ↦
    ⟨lrStopIndex 𝒯 D,
      lowerTransOp_iterate_pos_of_mem_lrSeq_of_isClosedTarget
        h𝒯.subset_rowStochastic h𝒯.nonempty hClosed (lrStopIndex 𝒯 D) hLR1⟩
  tfae_have 4 → 3 := LowerReachesLR3.lowerReachesLR2 h𝒯.subset_rowStochastic
  tfae_have 3 → 1 := LowerReachesLR2.lowerReachesLR0
  tfae_finish

end ClosedTargetTFAE

end Papers.arxiv_2512_16696

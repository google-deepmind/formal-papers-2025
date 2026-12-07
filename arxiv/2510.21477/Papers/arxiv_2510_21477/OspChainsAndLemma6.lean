module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21477.EvenSl2Triple

/-!
# Odd Partner $f$, Lemma 6, and Alternating-Parity Chains for Odd-Block Representatives

Formalization of the odd partner $f := [F, e]$, Lemma 6 (`[H, e] = e ↔ d.IsOddBlockType`), and
the explicit column/row alternating-parity Jordan chains of a Jenkins–Nakano representative
`jnMatrix K d` under `d.IsOddBlockType`, from Section 4.1 and Section 4.2 of Junseo Ko,
*Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*,
`arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.jnOddF`: the odd partner $f := [F, e]$ of `jnMatrix K d`.
- `Papers.arxiv_2510_21477.lemma6_commutator_iff`,
  `Papers.arxiv_2510_21477.lemma6_iff`: Lemma 6 (`[jnH K d, jnMatrix K d] = jnMatrix K d ↔
  d.IsOddBlockType`).
- `Papers.arxiv_2510_21477.colChainIdx`, `Papers.arxiv_2510_21477.rowChainIdx`: standard-basis
  index sequences of length `2 * d.k _ + 1` attached to columns of $C_{r_1}$ and rows of $R_{r_2}$.
- `Papers.arxiv_2510_21477.jnMatrix_mulVec_colChainIdx`,
  `Papers.arxiv_2510_21477.jnMatrix_mulVec_rowChainIdx`,
  `Papers.arxiv_2510_21477.exists_chainIdx_of_isOddBlockType`: action of `jnMatrix K d` on the
  odd-length chains and standard-basis exhaustion under `d.IsOddBlockType`.

## Source correspondence

- `main.tex` (Section 4.1, lines 878, 918–1125,
  and Section 4.2, lines 1480–1521).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra LieAlgebra Matrix

section OddPartnerF

variable (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)

/-- Odd partner $f := [F, e] = F e - e F \in \mathfrak{gl}(m|n)_{\bar{1}}$ of `jnMatrix K d`
(`main.tex` lines 878 and 908). -/
def jnOddF : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
  jnF K d * jnMatrix K d - jnMatrix K d * jnF K d

/-- Definitional unfolding of `jnOddF K d`. -/
theorem jnOddF_def : jnOddF K d = jnF K d * jnMatrix K d - jnMatrix K d * jnF K d := by
  rfl

/-- `jnOddF K d` is an odd matrix in $\mathfrak{gl}(m|n)$. -/
theorem jnOddF_mem_odd : jnOddF K d ∈ blockMatrixGrading K (Fin m) (Fin n) 1 := by
  have hbr : (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket
      (jnF K d) (jnMatrix K d) = jnOddF K d := by
    rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
        (jnF_mem_even K d) (jnMatrix_mem_odd d),
      supercommutator_zero_left, jnOddF_def]
  rw [← hbr]
  let _ := ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))
  simpa only [zero_add] using
    bracket_mem_grading (ℒ := blockMatrixGrading K (Fin m) (Fin n))
      (jnF_mem_even K d) (jnMatrix_mem_odd d)

/-- Identification of `jnOddF K d` with the Lie superbracket `[jnF K d, jnMatrix K d]`. -/
theorem jnOddF_eq_superbracket :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnF K d) (jnMatrix K d) =
      jnOddF K d := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnF_mem_even K d) (jnMatrix_mem_odd d),
    supercommutator_zero_left, jnOddF_def]

end OddPartnerF

section Lemma6

private def jnHDiag (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n) :
    Fin m ⊕ Fin n → K :=
  Sum.elim (fun a ↦ jnH1DDiag K d a + jnH1IDiag K d a)
    (fun b ↦ jnH2DDiag K d b - jnH2IDiag K d b)

private lemma jnH_eq_diagonal (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n) :
    jnH K d = Matrix.diagonal (jnHDiag K d) := by
  ext (a | a) (b | b) <;> simp [jnH_def, jnHDiag, Matrix.diagonal_apply]

private lemma diag_comm_apply {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]
    (v : α → K) (M : Matrix α α K) (x y : α) :
    (Matrix.diagonal v * M - M * Matrix.diagonal v) x y = (v x - v y) * M x y := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

private lemma cast_fin_val_osp {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

private lemma col_add_row_ind_eq_one (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsOddBlockType) (i : Fin d.t) :
    (if ∃ p : Fin d.r₁, d.colBlock p = i then (1 : K) else 0) +
      (if ∃ q : Fin d.r₂, d.rowBlock q = i then 1 else 0) = 1 := by
  rcases (d.isOddBlockType_iff.mp hd).1 i with ⟨hc, hnr⟩ | ⟨hnc, hr⟩
  · simp only [Set.mem_range] at hc hnr
    simp [hc, hnr]
  · simp only [Set.mem_range] at hnc hr
    simp [hnc, hr]

/-- If `d.IsOddBlockType` holds, `[jnH K d, jnMatrix K d] = jnMatrix K d` over any commutative
ring `K`. -/
theorem jnH_commutator_eq_of_isOddBlockType (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsOddBlockType) :
    jnH K d * jnMatrix K d - jnMatrix K d * jnH K d = jnMatrix K d := by
  ext (a | a) (b | b)
  · rw [jnH_eq_diagonal, diag_comm_apply]; simp [jnMatrix_def]
  · rw [jnH_eq_diagonal, diag_comm_apply]
    simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply]
    split_ifs with h
    · obtain ⟨ha, hab⟩ := h
      have hb : b.1 < d.r := hab ▸ ha
      simp only [jnHDiag, Sum.elim_inl, Sum.elim_inr, jnH1DDiag_apply, jnH1IDiag_apply,
        jnH2DDiag_apply, jnH2IDiag_apply, ha, hb, ↓reduceDIte, mul_one]
      rw [congrArg d.sigmaEquiv.symm (Fin.ext hab.symm : (⟨b.1, hb⟩ : Fin d.r) = ⟨a.1, ha⟩)]
      have hsum := col_add_row_ind_eq_one K hd (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
      linear_combination hsum
    · simp
  · rw [jnH_eq_diagonal, diag_comm_apply]
    simp only [jnMatrix_def, Matrix.fromBlocks_apply₂₁, jnLower_apply]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      by_cases hb : b.1 < d.r
      · simp only [hb, ↓reduceDIte, Matrix.blockDiagonal'_apply]
        split_ifs with hblk
        · rw [jordanBlockMatrix_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
          split_ifs with hstep
          · simp only [jnHDiag, Sum.elim_inr, Sum.elim_inl, jnH2DDiag_apply, jnH2IDiag_apply,
              jnH1DDiag_apply, jnH1IDiag_apply, ha, hb, ↓reduceDIte, hblk, ← hstep, mul_one]
            have hsum := col_add_row_ind_eq_one K hd (d.sigmaEquiv.symm ⟨b.1, hb⟩).1
            push_cast; linear_combination -hsum
          · simp
        · simp
      · simp only [hb, ↓reduceDIte]
        by_cases hb1 : b.1 < d.r + d.r₁
        · simp only [hb1, ↓reduceDIte]
          by_cases hcol : (⟨a.1, ha⟩ : Fin d.r) = d.iCol ⟨b.1 - d.r, by omega⟩
          · simp only [hcol, ↓reduceIte]
            let p : Fin d.r₁ := ⟨b.1 - d.r, by omega⟩
            have hsym : d.sigmaEquiv.symm ⟨a.1, ha⟩ =
                ⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1,
                  Nat.sub_lt (d.hk_pos _) Nat.zero_lt_one⟩⟩ := by
              rw [hcol, JenkinsNakanoData.sigmaEquiv_symm_iCol]
            have hc : ∃ p' : Fin d.r₁, d.colBlock p' = d.colBlock p := ⟨p, rfl⟩
            have hnr : ¬ ∃ q : Fin d.r₂, d.rowBlock q = d.colBlock p := by
              rcases (d.isOddBlockType_iff.mp hd).1 (d.colBlock p) with ⟨_, hnr⟩ | ⟨hnc, _⟩
              · simpa [Set.mem_range] using hnr
              · simp [Set.mem_range] at hnc
            simp only [jnHDiag, Sum.elim_inr, Sum.elim_inl, jnH2DDiag_apply, jnH2IDiag_apply,
              jnH1DDiag_apply, jnH1IDiag_apply, ha, hb, hb1, ↓reduceDIte, mul_one]
            rw [hsym]
            simp only [hnr, ↓reduceIte]
            dsimp only [p]
            rw [Nat.cast_sub (d.hk_pos (d.colBlock ⟨b.1 - d.r, by omega⟩))]
            push_cast; ring
          · simp [hcol]
        · simp [hb1]
    · simp only [ha, ↓reduceDIte]
      by_cases ha2 : a.1 < d.r + d.r₂
      · simp only [ha2, ↓reduceDIte]
        by_cases hb : b.1 < d.r
        · simp only [hb, ↓reduceDIte]
          by_cases hrow : (⟨b.1, hb⟩ : Fin d.r) = d.jRow ⟨a.1 - d.r, by omega⟩
          · simp only [hrow, ↓reduceIte]
            let q : Fin d.r₂ := ⟨a.1 - d.r, by omega⟩
            have hsym : d.sigmaEquiv.symm ⟨b.1, hb⟩ = ⟨d.rowBlock q, ⟨0, d.hk_pos _⟩⟩ := by
              rw [hrow, JenkinsNakanoData.sigmaEquiv_symm_jRow]
            have hr : ∃ q' : Fin d.r₂, d.rowBlock q' = d.rowBlock q := ⟨q, rfl⟩
            have hnc : ¬ ∃ p : Fin d.r₁, d.colBlock p = d.rowBlock q := by
              rcases (d.isOddBlockType_iff.mp hd).1 (d.rowBlock q) with ⟨_, hnr⟩ | ⟨hnc, _⟩
              · simp [Set.mem_range] at hnr
              · simpa [Set.mem_range] using hnc
            simp only [jnHDiag, Sum.elim_inr, Sum.elim_inl, jnH2DDiag_apply, jnH2IDiag_apply,
              jnH1DDiag_apply, jnH1IDiag_apply, ha, ha2, hb, ↓reduceDIte, mul_one]
            rw [hsym]
            simp only [hnc, ↓reduceIte]
            dsimp only [q]
            push_cast; ring
          · simp [hrow]
        · simp [hb]
      · have hs0 : d.s = 0 := (d.isOddBlockType_iff.mp hd).2
        have hnot : ¬ (a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
            a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁)) := by omega
        simp [ha2, hnot]
  · rw [jnH_eq_diagonal, diag_comm_apply]; simp [jnMatrix_def]

/-- **Lemma 6 (Commutator form)** (`main.tex`, lines 918–925):
over any nontrivial commutative ring `K`, `jnH K d * jnMatrix K d - jnMatrix K d * jnH K d =
jnMatrix K d` holds if and only if `d.IsOddBlockType`. -/
theorem lemma6_commutator_iff (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ}
    (d : JenkinsNakanoData m n) :
    jnH K d * jnMatrix K d - jnMatrix K d * jnH K d = jnMatrix K d ↔ d.IsOddBlockType := by
  refine ⟨fun hHe ↦ d.isOddBlockType_iff.mpr ⟨fun i ↦ ?_, ?_⟩,
    jnH_commutator_eq_of_isOddBlockType K⟩
  · let idx := d.sigmaEquiv ⟨i, ⟨0, d.hk_pos i⟩⟩
    let a : Fin m := ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩
    let b : Fin n := ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩
    have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inl a) (Sum.inr b)) hHe
    rw [jnH_eq_diagonal, diag_comm_apply] at hval
    have ha : a.1 < d.r := idx.isLt
    have hb : b.1 < d.r := idx.isLt
    have hab : a.1 = b.1 := rfl
    have hsym_a : d.sigmaEquiv.symm ⟨a.1, ha⟩ = ⟨i, ⟨0, d.hk_pos i⟩⟩ :=
      d.sigmaEquiv.symm_apply_apply _
    have hsym_b : d.sigmaEquiv.symm ⟨b.1, hb⟩ = ⟨i, ⟨0, d.hk_pos i⟩⟩ :=
      d.sigmaEquiv.symm_apply_apply _
    simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply, hab, and_self,
      ↓reduceIte, mul_one, jnHDiag, Sum.elim_inl, Sum.elim_inr, jnH1DDiag_apply, jnH1IDiag_apply,
      jnH2DDiag_apply, jnH2IDiag_apply, hb, ↓reduceDIte, hsym_b] at hval
    by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i <;>
      by_cases hr : ∃ q : Fin d.r₂, d.rowBlock q = i
    · exfalso
      simp only [hc, hr, ↓reduceIte] at hval
      have h10 : (1 : K) = 0 := by linear_combination hval
      exact one_ne_zero h10
    · exact Or.inl ⟨by simpa [Set.mem_range] using hc, by simpa [Set.mem_range] using hr⟩
    · exact Or.inr ⟨by simpa [Set.mem_range] using hc, by simpa [Set.mem_range] using hr⟩
    · exfalso
      simp only [hc, hr, ↓reduceIte] at hval
      have h01 : (0 : K) = 1 := by linear_combination hval
      exact zero_ne_one h01
  · by_contra hs
    have hs_pos : 0 < d.s := Nat.pos_of_ne_zero hs
    have hr_sum : d.r = ∑ i : Fin d.t, d.k i := by
      have hc := Fintype.card_congr d.sigmaEquiv
      simp only [Fintype.card_sigma, Fintype.card_fin] at hc
      exact hc.symm
    have han : d.r + d.r₂ < n := by
      have := d.hn; rw [← hr_sum] at this; omega
    have hbm : d.r + d.r₁ < m := by
      have := d.hm; rw [← hr_sum] at this; omega
    let a : Fin n := ⟨d.r + d.r₂, han⟩
    let b : Fin m := ⟨d.r + d.r₁, hbm⟩
    have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
      M (Sum.inr a) (Sum.inl b)) hHe
    rw [jnH_eq_diagonal, diag_comm_apply] at hval
    have ha1 : ¬ a.1 < d.r := by simp [a]
    have ha2 : ¬ a.1 < d.r + d.r₂ := by simp [a]
    have hb1 : ¬ b.1 < d.r := by simp [b]
    have hb2 : ¬ b.1 < d.r + d.r₁ := by simp [b]
    have hIs : a.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ b.1 ∧ b.1 < d.r + d.r₁ + d.s ∧
        a.1 - (d.r + d.r₂) = b.1 - (d.r + d.r₁) := by
      simp [a, b, hs_pos]
    simp [jnMatrix_def, jnLower_apply, ha1, ha2, hb1, hb2, hIs, jnHDiag,
      jnH2DDiag_apply, jnH2IDiag_apply, jnH1DDiag_apply, jnH1IDiag_apply] at hval

/-- **Lemma 6** (`main.tex`, lines 918–925):
over any nontrivial commutative ring `K`, `[jnH K d, jnMatrix K d] = jnMatrix K d` in
$\mathfrak{gl}(m|n)$ holds if and only if `d.IsOddBlockType`. -/
theorem lemma6_iff (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ} (d : JenkinsNakanoData m n) :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket (jnH K d) (jnMatrix K d) =
      jnMatrix K d ↔ d.IsOddBlockType := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnH_mem_even K d) (jnMatrix_mem_odd d),
    supercommutator_zero_left]
  exact lemma6_commutator_iff K d

end Lemma6

section OddBlockChains

private lemma cast_fin_val_chain {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

private lemma sigma_fin_ext_chain {α : Type*} {f : α → ℕ} {x y : Σ a : α, Fin (f a)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
  dsimp only at h1 h2; subst h1; exact congrArg (Sigma.mk a) (Fin.ext h2)

/-- Ordered standard-basis indices of the odd-length chain (`2 * d.k (d.colBlock p) + 1`)
associated to the $p$-th column of $C_{r_1}$ (`main.tex` lines 1480–1487). -/
@[expose] def colChainIdx {m n : ℕ} (d : JenkinsNakanoData m n) (p : Fin d.r₁)
    (t : Fin (2 * d.k (d.colBlock p) + 1)) : Fin m ⊕ Fin n :=
  if ht0 : t.1 = 0 then
    .inl ⟨d.r + p.1, lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩
  else
    let i := d.colBlock p
    let u := (t.1 - 1) / 2
    let pos : Fin (d.k i) := ⟨d.k i - 1 - u, by have := t.isLt; dsimp only [i, u]; omega⟩
    let idx := d.sigmaEquiv ⟨i, pos⟩
    if t.1 % 2 = 1 then
      .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩
    else
      .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩

/-- Explicit formula for `colChainIdx d p t`. -/
theorem colChainIdx_def {m n : ℕ} (d : JenkinsNakanoData m n) (p : Fin d.r₁)
    (t : Fin (2 * d.k (d.colBlock p) + 1)) :
    colChainIdx d p t =
      if ht0 : t.1 = 0 then
        .inl ⟨d.r + p.1, lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩
      else
        let i := d.colBlock p
        let u := (t.1 - 1) / 2
        let pos : Fin (d.k i) := ⟨d.k i - 1 - u, by have := t.isLt; dsimp only [i, u]; omega⟩
        let idx := d.sigmaEquiv ⟨i, pos⟩
        if t.1 % 2 = 1 then
          .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩
        else
          .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := rfl

/-- Ordered standard-basis indices of the odd-length chain (`2 * d.k (d.rowBlock q) + 1`)
associated to the $q$-th row of $R_{r_2}$ (`main.tex` lines 1488–1503). -/
@[expose] def rowChainIdx {m n : ℕ} (d : JenkinsNakanoData m n) (q : Fin d.r₂)
    (t : Fin (2 * d.k (d.rowBlock q) + 1)) : Fin m ⊕ Fin n :=
  let j := d.rowBlock q
  if ht : t.1 < 2 * d.k j then
    let u := t.1 / 2
    let pos : Fin (d.k j) := ⟨d.k j - 1 - u, by omega⟩
    let idx := d.sigmaEquiv ⟨j, pos⟩
    if t.1 % 2 = 0 then
      .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩
    else
      .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩
  else
    .inr ⟨d.r + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩

/-- Explicit formula for `rowChainIdx d q t`. -/
theorem rowChainIdx_def {m n : ℕ} (d : JenkinsNakanoData m n) (q : Fin d.r₂)
    (t : Fin (2 * d.k (d.rowBlock q) + 1)) :
    rowChainIdx d q t =
      let j := d.rowBlock q
      if ht : t.1 < 2 * d.k j then
        let u := t.1 / 2
        let pos : Fin (d.k j) := ⟨d.k j - 1 - u, by omega⟩
        let idx := d.sigmaEquiv ⟨j, pos⟩
        if t.1 % 2 = 0 then
          .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩
        else
          .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩
      else
        .inr ⟨d.r + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩ := rfl

private lemma mulVec_single_eq_single_iff {α K : Type*} [Fintype α] [DecidableEq α] [Semiring K]
    (M : Matrix α α K) (x y : α) (c : K) :
    (∀ w : α, M w x = if w = y then c else 0) →
      M *ᵥ Pi.single x (1 : K) = c • Pi.single y (1 : K) := fun h ↦ by
  ext w
  rw [Matrix.mulVec_single_one, Matrix.col_apply, h w, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma mulVec_single_eq_zero {α K : Type*} [Fintype α] [DecidableEq α] [Semiring K]
    (M : Matrix α α K) (x : α) (h : ∀ w : α, M w x = 0) :
    M *ᵥ Pi.single x (1 : K) = 0 := by
  ext w; rw [Matrix.mulVec_single_one, Matrix.col_apply, h w, Pi.zero_apply]

private lemma jnMatrix_col_inl_block (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hs : d.s = 0) (i : Fin d.t) (pos : Fin (d.k i)) :
    let idx := d.sigmaEquiv ⟨i, pos⟩
    let a : Fin m := ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩
    ∀ w : Fin m ⊕ Fin n, jnMatrix K d w (.inl a) =
      if hp : 0 < pos.1 then
        let idx' := d.sigmaEquiv ⟨i, ⟨pos.1 - 1, by omega⟩⟩
        if w = .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ then 1 else 0
      else
        match Classical.dec (∃ q : Fin d.r₂, d.rowBlock q = i) with
        | isTrue hr =>
          if w = .inr ⟨d.r + hr.choose.1,
              lt_of_lt_of_le (Nat.add_lt_add_left hr.choose.isLt d.r) d.r_add_r₂_le_n⟩ then 1
          else 0
        | isFalse _ => 0 := by
  intro idx a w
  have ha : a.1 < d.r := idx.isLt
  have has : d.sigmaEquiv.symm ⟨a.1, ha⟩ = ⟨i, pos⟩ := d.sigmaEquiv.symm_apply_apply _
  rcases w with w | w
  · simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    by_cases hp : 0 < pos.1
    · simp [hp]
    · simp only [hp, ↓reduceDIte]
      cases Classical.dec (∃ q : Fin d.r₂, d.rowBlock q = i) <;> simp
  · simp only [jnMatrix_def, Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ↓reduceDIte]
    by_cases hp : 0 < pos.1
    · simp only [hp, ↓reduceDIte]
      let idx' := d.sigmaEquiv ⟨i, ⟨pos.1 - 1, by omega⟩⟩
      let b₀ : Fin n := ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩
      by_cases hw : w.1 < d.r
      · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, has]
        by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
        · simp only [hblk, ↓reduceDIte]
          rw [jordanBlockMatrix_apply, cast_fin_val_chain (congrArg d.k hblk.symm)]
          have hiff : ((d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 + 1 = pos.1) ↔
              (Sum.inr w : Fin m ⊕ Fin n) = Sum.inr b₀ := by
            rw [Sum.inr.injEq]
            refine ⟨fun hstep ↦ Fin.ext ?_, fun heq ↦ ?_⟩
            · have hsig : d.sigmaEquiv.symm ⟨w.1, hw⟩ = ⟨i, ⟨pos.1 - 1, by omega⟩⟩ :=
                sigma_fin_ext_chain hblk (by dsimp only; omega)
              simpa [b₀, idx'] using congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
            · have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                Fin.ext (by simpa [b₀] using congrArg Fin.val heq)
              have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
              dsimp only [idx'] at h2
              rw [Equiv.symm_apply_apply] at h2
              change (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 = pos.1 - 1 at h2; omega
          dsimp only [b₀, idx'] at hiff
          simp only [hiff]
        · simp only [hblk, ↓reduceDIte]
          have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inr b₀ := fun h ↦ by
            have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
              Fin.ext (by simpa [b₀] using congrArg Fin.val (Sum.inr.inj h))
            have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
            dsimp only [idx'] at h2
            rw [Equiv.symm_apply_apply] at h2
            exact hblk h2
          dsimp only [b₀, idx'] at hne
          simp [hne]
      · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inr b₀ := fun h ↦ hw <| by
          have hv := congrArg Fin.val (Sum.inr.inj h)
          dsimp only [b₀] at hv; rw [hv]; exact idx'.isLt
        dsimp only [b₀, idx'] at hne
        simp only [hw, ↓reduceDIte, hne, ↓reduceIte]
        by_cases hw2 : w.1 < d.r + d.r₂
        · simp only [hw2, ↓reduceDIte]
          have hnr : (⟨a.1, ha⟩ : Fin d.r) ≠ d.jRow ⟨w.1 - d.r, by omega⟩ := fun heq ↦ by
            have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) heq
            rw [has, JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
            dsimp only at h1; omega
          simp [hnr]
        · have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧ a.1 < d.r + d.r₁ + d.s ∧
              w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
          simp [hw2, hnot]
    · simp only [hp, ↓reduceDIte]
      have hpos0 : pos.1 = 0 := by omega
      cases hdec : Classical.dec (∃ q : Fin d.r₂, d.rowBlock q = i) with
      | isTrue hr =>
        dsimp only
        let b₀ : Fin n := ⟨d.r + hr.choose.1,
          lt_of_lt_of_le (Nat.add_lt_add_left hr.choose.isLt d.r) d.r_add_r₂_le_n⟩
        by_cases hw : w.1 < d.r
        · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inr b₀ := fun h ↦ by
            have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only [b₀] at hv; omega
          dsimp only [b₀] at hne
          simp only [hw, ↓reduceDIte, hne, ↓reduceIte, Matrix.blockDiagonal'_apply, has]
          by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
          · simp only [hblk, ↓reduceDIte]
            rw [jordanBlockMatrix_apply, cast_fin_val_chain (congrArg d.k hblk.symm)]
            simp [hpos0]
          · simp [hblk]
        · simp only [hw, ↓reduceDIte]
          by_cases hw2 : w.1 < d.r + d.r₂
          · simp only [hw2, ↓reduceDIte]
            have hiff : ((⟨a.1, ha⟩ : Fin d.r) = d.jRow ⟨w.1 - d.r, by omega⟩) ↔
                (Sum.inr w : Fin m ⊕ Fin n) = Sum.inr b₀ := by
              rw [Sum.inr.injEq]
              refine ⟨fun heq ↦ Fin.ext ?_, fun heq ↦ ?_⟩
              · have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
                rw [has, JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
                have hq := d.rowBlock.injective (h1.symm.trans hr.choose_spec.symm)
                have hv := congrArg Fin.val hq; dsimp only [b₀] at *; omega
              · apply d.sigmaEquiv.symm.injective
                rw [has, JenkinsNakanoData.sigmaEquiv_symm_jRow]
                have hv : w.1 = d.r + hr.choose.1 := congrArg Fin.val heq
                have hq : (⟨w.1 - d.r, by omega⟩ : Fin d.r₂) = hr.choose :=
                  Fin.ext (by dsimp only; omega)
                rw [hq, hr.choose_spec]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hpos0))
            dsimp only [b₀] at hiff
            simp only [hiff]
          · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inr b₀ := fun h ↦ hw2 <| by
              have hv : w.1 = d.r + hr.choose.1 := congrArg Fin.val (Sum.inr.inj h)
              have hlt := hr.choose.isLt; omega
            dsimp only [b₀] at hne
            have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
            simp [hw2, hne, hnot]
      | isFalse hnr =>
        dsimp only
        by_cases hw : w.1 < d.r
        · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, has]
          by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
          · simp only [hblk, ↓reduceDIte]
            rw [jordanBlockMatrix_apply, cast_fin_val_chain (congrArg d.k hblk.symm)]
            simp [hpos0]
          · simp [hblk]
        · simp only [hw, ↓reduceDIte]
          by_cases hw2 : w.1 < d.r + d.r₂
          · simp only [hw2, ↓reduceDIte]
            have hne : (⟨a.1, ha⟩ : Fin d.r) ≠ d.jRow ⟨w.1 - d.r, by omega⟩ := fun heq ↦ by
              have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
              rw [has, JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
              exact hnr ⟨⟨w.1 - d.r, by omega⟩, h1.symm⟩
            simp [hne]
          · have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
            simp [hw2, hnot]

/-- Action of `jnMatrix K d` on `colChainIdx d p` when `¬ d.IsRowBlock (d.colBlock p)` and
`d.s = 0`. -/
theorem jnMatrix_mulVec_colChainIdx (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hs : d.s = 0) (p : Fin d.r₁)
    (hnr : ¬ d.IsRowBlock (d.colBlock p))
    (t : Fin (2 * d.k (d.colBlock p) + 1)) :
    jnMatrix K d *ᵥ Pi.single (colChainIdx d p t) (1 : K) =
      if ht : t.1 + 1 < 2 * d.k (d.colBlock p) + 1 then
        Pi.single (colChainIdx d p ⟨t.1 + 1, ht⟩) (1 : K)
      else 0 := by
  let i := d.colBlock p
  by_cases ht0 : t.1 = 0
  · have hlt : t.1 + 1 < 2 * d.k (d.colBlock p) + 1 := by
      have := d.hk_pos (d.colBlock p); omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have h0 : colChainIdx d p t =
        .inl ⟨d.r + p.1, lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩ := by
      simp [colChainIdx, ht0]
    have h1 : colChainIdx d p ⟨t.1 + 1, hlt⟩ =
        .inr ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1, Nat.sub_lt (d.hk_pos i) Nat.zero_lt_one⟩⟩).1,
          lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_n⟩ := by
      simp [colChainIdx, ht0, i]
    rw [h0, h1]
    refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
    rcases w with w | w
    · simp [jnMatrix_def]
    · simp only [jnMatrix_def, Matrix.fromBlocks_apply₂₁, jnLower_apply,
        show ¬ d.r + p.1 < d.r by omega, show d.r + p.1 < d.r + d.r₁ by omega, ↓reduceDIte]
      by_cases hw : w.1 < d.r
      · simp only [hw, ↓reduceDIte, Sum.inr.injEq,
          show (⟨d.r + p.1 - d.r, by omega⟩ : Fin d.r₁) = p from Fin.ext (by dsimp only; omega)]
        have hic : d.iCol p =
            d.sigmaEquiv ⟨i, ⟨d.k i - 1, Nat.sub_lt (d.hk_pos i) Nat.zero_lt_one⟩⟩ :=
          d.sigmaEquiv.symm.injective
            (by rw [JenkinsNakanoData.sigmaEquiv_symm_iCol, Equiv.symm_apply_apply])
        rw [hic]
        simp only [Fin.ext_iff]
      · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
            .inr ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1, Nat.sub_lt (d.hk_pos i) Nat.zero_lt_one⟩⟩).1,
              lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_n⟩ := fun h ↦ hw <| by
          have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; rw [hv]
          exact (d.sigmaEquiv _).isLt
        simp only [hw, ↓reduceDIte, hne, ↓reduceIte]
        by_cases hw2 : w.1 < d.r + d.r₂
        · simp [hw2]
        · simp [hw2]
  · let u := (t.1 - 1) / 2
    let pos : Fin (d.k i) := ⟨d.k i - 1 - u, by have := t.isLt; dsimp only [i, u]; omega⟩
    let idx := d.sigmaEquiv ⟨i, pos⟩
    by_cases hodd : t.1 % 2 = 1
    · have hlt : t.1 + 1 < 2 * d.k (d.colBlock p) + 1 := by have := t.isLt; omega
      have h_cur : colChainIdx d p t = .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩ := by
        simp [colChainIdx, ht0, hodd, idx, pos, u, i]
      have h_nxt : colChainIdx d p ⟨t.1 + 1, hlt⟩ =
          .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        have hne0 : t.1 + 1 ≠ 0 := by omega
        have hnodd : (t.1 + 1) % 2 ≠ 1 := by omega
        have hdiv : (t.1 + 1 - 1) / 2 = u := by dsimp only [u]; omega
        simp only [colChainIdx, hne0, ↓reduceDIte, hnodd, ↓reduceIte, Sum.inl.injEq]
        apply Fin.ext
        have hpair : (⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1 - (t.1 + 1 - 1) / 2,
            by have := t.isLt; omega⟩⟩ : Σ a, Fin (d.k a)) = ⟨i, pos⟩ :=
          sigma_fin_ext_chain rfl (by dsimp only [pos, i]; rw [hdiv])
        exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
      rw [dite_eq_left_of_eq_true (eq_true hlt), h_cur, h_nxt]
      refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
      rcases w with w | w
      · simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply, Sum.inl.injEq,
          Fin.ext_iff]
        by_cases hw : w.1 = idx.1
        · simp [hw, idx.isLt]
        · simp [hw]
      · simp [jnMatrix_def]
    · have heven : t.1 % 2 = 0 := by omega
      have h_cur : colChainIdx d p t = .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        simp [colChainIdx, ht0, hodd, idx, pos, u, i]
      rw [h_cur]
      by_cases hlt : t.1 + 1 < 2 * d.k (d.colBlock p) + 1
      · have hp_pos : 0 < pos.1 := by dsimp only [pos, i, u]; omega
        let idx' := d.sigmaEquiv ⟨i, ⟨pos.1 - 1, by omega⟩⟩
        have h_nxt : colChainIdx d p ⟨t.1 + 1, hlt⟩ =
            .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
          have hne0 : t.1 + 1 ≠ 0 := by omega
          have hodd' : (t.1 + 1) % 2 = 1 := by omega
          have hdiv : (t.1 + 1 - 1) / 2 = u + 1 := by dsimp only [u]; omega
          have hsub : d.k i - 1 - (u + 1) = pos.1 - 1 := by dsimp only [pos]; omega
          simp only [colChainIdx, hne0, ↓reduceDIte, hodd', ↓reduceIte, Sum.inr.injEq]
          apply Fin.ext
          have hpair : (⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1 - (t.1 + 1 - 1) / 2,
              by have := t.isLt; omega⟩⟩ : Σ a, Fin (d.k a)) = ⟨i, ⟨pos.1 - 1, by omega⟩⟩ :=
            sigma_fin_ext_chain rfl (by dsimp only [i]; rw [hdiv, hsub])
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        rw [dite_eq_left_of_eq_true (eq_true hlt), h_nxt]
        refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
        have hcol := jnMatrix_col_inl_block K hs i pos w
        simpa only [idx, hp_pos, ↓reduceDIte] using hcol
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]
        have hnp : ¬ 0 < pos.1 := by have := t.isLt; dsimp only [pos, i, u]; omega
        have hnr' : ¬ ∃ q : Fin d.r₂, d.rowBlock q = i := by
          simpa [JenkinsNakanoData.isRowBlock_iff, Set.mem_range] using hnr
        refine mulVec_single_eq_zero _ _ fun w ↦ ?_
        have hcol := jnMatrix_col_inl_block K hs i pos w
        simp only [hnp, ↓reduceDIte] at hcol
        rw [hcol]
        cases hdec : Classical.dec (∃ q : Fin d.r₂, d.rowBlock q = i) with
        | isTrue hr => exact absurd hr hnr'
        | isFalse _ => rfl

/-- Action of `jnMatrix K d` on `rowChainIdx d q` when `d.s = 0`. -/
theorem jnMatrix_mulVec_rowChainIdx (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hs : d.s = 0) (q : Fin d.r₂)
    (t : Fin (2 * d.k (d.rowBlock q) + 1)) :
    jnMatrix K d *ᵥ Pi.single (rowChainIdx d q t) (1 : K) =
      if ht : t.1 + 1 < 2 * d.k (d.rowBlock q) + 1 then
        Pi.single (rowChainIdx d q ⟨t.1 + 1, ht⟩) (1 : K)
      else 0 := by
  let j := d.rowBlock q
  by_cases ht2k : t.1 < 2 * d.k (d.rowBlock q)
  · have hlt : t.1 + 1 < 2 * d.k (d.rowBlock q) + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    let u := t.1 / 2
    let pos : Fin (d.k j) := ⟨d.k j - 1 - u, by dsimp only [j, u]; omega⟩
    let idx := d.sigmaEquiv ⟨j, pos⟩
    by_cases heven : t.1 % 2 = 0
    · have h_cur : rowChainIdx d q t = .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩ := by
        simp [rowChainIdx, ht2k, heven, idx, pos, u, j]
      have hlt' : t.1 + 1 < 2 * d.k (d.rowBlock q) := by omega
      have h_nxt : rowChainIdx d q ⟨t.1 + 1, hlt⟩ =
          .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        have hneven : (t.1 + 1) % 2 ≠ 0 := by omega
        have hdiv : (t.1 + 1) / 2 = u := by dsimp only [u]; omega
        simp only [rowChainIdx, hlt', ↓reduceDIte, hneven, ↓reduceIte, Sum.inl.injEq]
        apply Fin.ext
        have hpair : (⟨d.rowBlock q, ⟨d.k (d.rowBlock q) - 1 - (t.1 + 1) / 2,
            by omega⟩⟩ : Σ a, Fin (d.k a)) = ⟨j, pos⟩ :=
          sigma_fin_ext_chain rfl (by dsimp only [pos, j]; rw [hdiv])
        exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
      rw [h_cur, h_nxt]
      refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
      rcases w with w | w
      · simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply, Sum.inl.injEq,
          Fin.ext_iff]
        by_cases hw : w.1 = idx.1
        · simp [hw, idx.isLt]
        · simp [hw]
      · simp [jnMatrix_def]
    · have hodd : t.1 % 2 = 1 := by omega
      have h_cur : rowChainIdx d q t = .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        simp [rowChainIdx, ht2k, heven, idx, pos, u, j]
      rw [h_cur]
      by_cases hlt' : t.1 + 1 < 2 * d.k (d.rowBlock q)
      · have hp_pos : 0 < pos.1 := by dsimp only [pos, j, u]; omega
        let idx' := d.sigmaEquiv ⟨j, ⟨pos.1 - 1, by omega⟩⟩
        have h_nxt : rowChainIdx d q ⟨t.1 + 1, hlt⟩ =
            .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
          have hev' : (t.1 + 1) % 2 = 0 := by omega
          have hdiv : (t.1 + 1) / 2 = u + 1 := by dsimp only [u]; omega
          have hsub : d.k j - 1 - (u + 1) = pos.1 - 1 := by dsimp only [pos]; omega
          simp only [rowChainIdx, hlt', ↓reduceDIte, hev', ↓reduceIte, Sum.inr.injEq]
          apply Fin.ext
          have hpair : (⟨d.rowBlock q, ⟨d.k (d.rowBlock q) - 1 - (t.1 + 1) / 2,
              by omega⟩⟩ : Σ a, Fin (d.k a)) = ⟨j, ⟨pos.1 - 1, by omega⟩⟩ :=
            sigma_fin_ext_chain rfl (by dsimp only [j]; rw [hdiv, hsub])
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        rw [h_nxt]
        refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
        have hcol := jnMatrix_col_inl_block K hs j pos w
        simpa only [idx, hp_pos, ↓reduceDIte] using hcol
      · have hnp : ¬ 0 < pos.1 := by dsimp only [pos, j, u]; omega
        have h_nxt : rowChainIdx d q ⟨t.1 + 1, hlt⟩ =
            .inr ⟨d.r + q.1,
              lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩ := by
          simp [rowChainIdx, hlt']
        rw [h_nxt]
        refine (mulVec_single_eq_single_iff _ _ _ 1 fun w ↦ ?_).trans (one_smul K _)
        have hcol := jnMatrix_col_inl_block K hs j pos w
        simp only [hnp, ↓reduceDIte] at hcol
        rw [hcol]
        cases hdec : Classical.dec (∃ q' : Fin d.r₂, d.rowBlock q' = j) with
        | isTrue hr =>
          have hq : hr.choose = q := d.rowBlock.injective hr.choose_spec
          dsimp only; simp only [hq]
        | isFalse hnr => exact absurd ⟨q, rfl⟩ hnr
  · have htop : ¬ t.1 + 1 < 2 * d.k (d.rowBlock q) + 1 := by have := t.isLt; omega
    rw [dite_eq_right_of_eq_false (eq_false htop)]
    have h_cur : rowChainIdx d q t =
        .inr ⟨d.r + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩ := by
      simp [rowChainIdx, ht2k]
    rw [h_cur]
    refine mulVec_single_eq_zero _ _ fun w ↦ ?_
    rcases w with w | w
    · simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply]
      have hne : ¬ (w.1 < d.r ∧ w.1 = d.r + q.1) := by omega
      simp [hne]
    · simp [jnMatrix_def]

/-- Under `d.IsOddBlockType`, every standard basis index in `Fin m ⊕ Fin n` belongs to a
`colChainIdx`, a `rowChainIdx`, or the zero-acting tail (`a ≥ r + r₁` / `b ≥ r + r₂`). -/
theorem exists_chainIdx_of_isOddBlockType {m n : ℕ} {d : JenkinsNakanoData m n}
    (hd : d.IsOddBlockType) (x : Fin m ⊕ Fin n) :
    (∃ (p : Fin d.r₁) (t : Fin (2 * d.k (d.colBlock p) + 1)), x = colChainIdx d p t) ∨
      (∃ (q : Fin d.r₂) (t : Fin (2 * d.k (d.rowBlock q) + 1)), x = rowChainIdx d q t) ∨
      (∃ a : Fin m, d.r + d.r₁ ≤ a.1 ∧ x = .inl a) ∨
      (∃ b : Fin n, d.r + d.r₂ ≤ b.1 ∧ x = .inr b) := by
  rcases x with a | b
  · by_cases ha : a.1 < d.r
    · let ij := d.sigmaEquiv.symm ⟨a.1, ha⟩
      let u := d.k ij.1 - 1 - ij.2.1
      rcases (d.isOddBlockType_iff.mp hd).1 ij.1 with ⟨⟨p, hp⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩
      · left
        have ht_lt : 2 * u + 2 < 2 * d.k (d.colBlock p) + 1 := by
          rw [hp]; have := ij.2.isLt; dsimp [u]; omega
        refine ⟨p, ⟨2 * u + 2, ht_lt⟩, ?_⟩
        have hne0 : 2 * u + 2 ≠ 0 := by omega
        have hnodd : (2 * u + 2) % 2 ≠ 1 := by omega
        have hdiv : (2 * u + 2 - 1) / 2 = u := by omega
        simp only [colChainIdx, hne0, ↓reduceDIte, hnodd, ↓reduceIte, hdiv, Sum.inl.injEq]
        apply Fin.ext
        have hpair : (⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1 - u, by rw [hp]; omega⟩⟩ :
            Σ r, Fin (d.k r)) = ij :=
          sigma_fin_ext_chain hp (by dsimp only [u]; rw [hp]; have := ij.2.isLt; omega)
        have hsig := congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simpa [ij] using hsig.symm
      · right; left
        have ht_lt : 2 * u + 1 < 2 * d.k (d.rowBlock q) := by
          rw [hq]; have := ij.2.isLt; dsimp [u]; omega
        refine ⟨q, ⟨2 * u + 1, by omega⟩, ?_⟩
        have hnev : (2 * u + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * u + 1) / 2 = u := by omega
        simp only [rowChainIdx, ht_lt, ↓reduceDIte, hnev, ↓reduceIte, hdiv, Sum.inl.injEq]
        apply Fin.ext
        have hpair : (⟨d.rowBlock q, ⟨d.k (d.rowBlock q) - 1 - u, by rw [hq]; omega⟩⟩ :
            Σ r, Fin (d.k r)) = ij :=
          sigma_fin_ext_chain hq (by dsimp only [u]; rw [hq]; have := ij.2.isLt; omega)
        have hsig := congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simpa [ij] using hsig.symm
    · by_cases ha1 : a.1 < d.r + d.r₁
      · left
        let p : Fin d.r₁ := ⟨a.1 - d.r, by omega⟩
        refine ⟨p, ⟨0, by omega⟩, ?_⟩
        simp only [colChainIdx, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by dsimp [p]; omega)
      · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, rfl⟩))
  · by_cases hb : b.1 < d.r
    · let ij := d.sigmaEquiv.symm ⟨b.1, hb⟩
      let u := d.k ij.1 - 1 - ij.2.1
      rcases (d.isOddBlockType_iff.mp hd).1 ij.1 with ⟨⟨p, hp⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩
      · left
        have ht_lt : 2 * u + 1 < 2 * d.k (d.colBlock p) + 1 := by
          rw [hp]; have := ij.2.isLt; dsimp [u]; omega
        refine ⟨p, ⟨2 * u + 1, ht_lt⟩, ?_⟩
        have hne0 : 2 * u + 1 ≠ 0 := by omega
        have hodd : (2 * u + 1) % 2 = 1 := by omega
        have hdiv : (2 * u + 1 - 1) / 2 = u := by omega
        simp only [colChainIdx, hne0, ↓reduceDIte, hodd, ↓reduceIte, hdiv, Sum.inr.injEq]
        apply Fin.ext
        have hpair : (⟨d.colBlock p, ⟨d.k (d.colBlock p) - 1 - u, by rw [hp]; omega⟩⟩ :
            Σ r, Fin (d.k r)) = ij :=
          sigma_fin_ext_chain hp (by dsimp only [u]; rw [hp]; have := ij.2.isLt; omega)
        have hsig := congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simpa [ij] using hsig.symm
      · right; left
        have ht_lt : 2 * u < 2 * d.k (d.rowBlock q) := by
          rw [hq]; have := ij.2.isLt; dsimp [u]; omega
        refine ⟨q, ⟨2 * u, by omega⟩, ?_⟩
        have hev : (2 * u) % 2 = 0 := by omega
        have hdiv : (2 * u) / 2 = u := by omega
        simp only [rowChainIdx, ht_lt, ↓reduceDIte, hev, ↓reduceIte, hdiv, Sum.inr.injEq]
        apply Fin.ext
        have hpair : (⟨d.rowBlock q, ⟨d.k (d.rowBlock q) - 1 - u, by rw [hq]; omega⟩⟩ :
            Σ r, Fin (d.k r)) = ij :=
          sigma_fin_ext_chain hq (by dsimp only [u]; rw [hq]; have := ij.2.isLt; omega)
        have hsig := congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simpa [ij] using hsig.symm
    · by_cases hb2 : b.1 < d.r + d.r₂
      · right; left
        let q : Fin d.r₂ := ⟨b.1 - d.r, by omega⟩
        refine ⟨q, ⟨2 * d.k (d.rowBlock q), by omega⟩, ?_⟩
        simp only [rowChainIdx, lt_irrefl, ↓reduceDIte, Sum.inr.injEq]
        exact Fin.ext (by dsimp [q]; omega)
      · exact Or.inr (Or.inr (Or.inr ⟨b, by omega, rfl⟩))

end OddBlockChains

end Papers.arxiv_2510_21477

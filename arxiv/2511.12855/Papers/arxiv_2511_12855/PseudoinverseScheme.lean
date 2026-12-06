module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12855.HermitianSolver
public import Papers.arxiv_2511_12855.LURankDecomposition

/-!
# Compact In-Place Pseudoinverse Scheme for $A^+ B$

This module formalizes the six-step compact in-place scheme for computing $A^+ B$ from the
factored form $PA = LU$ in Section 1.1 of Marc Stromberg, *Compact Schemes for $A^+B$, $A^+AB$ and
$AA^+B$* (`arXiv:2511.12855v2`), under standard Lean axioms over any scalar field
`{𝕜 : Type*} [RCLike 𝕜]`.

Given `A₀ : Matrix (Fin m) (Fin n) 𝕜`, a row norm `rowNorm : AddGroupNorm (Fin n → 𝕜)`, and
`B : Matrix (Fin m) (Fin p) 𝕜`, let `st := luFactor rowNorm A₀`, `r := st.rankCount`,
`ρ := luRowEmb rowNorm A₀`, and `γ := luColOrderEmb rowNorm A₀`. The six-step algorithm computes
$A_0^+ B = U^* (U U^*)^{-1} (L^* L)^{-1} L^* P B$ in place inside the working arrays `st.mat` and
`B`:

1. `pinvStep1`: overwrites rows `ρ i` (`0 ≤ i < r`) of `B` in place with `C = Lᴴ * P * B`.
2. `pinvStep2`: overwrites the indexed lower triangle `(ρ j, γ i)` (`i ≤ j`) of `st.mat` in place
   with the lower triangle of `Lᴴ * L` while preserving the stored entries of `U`.
3. `pinvStep3`: applies `hfsFactor` and `hfsSolve` (`Algorithm HFS`) to compute
   `D = (Lᴴ * L)⁻¹ * C` in rows `ρ` of `B`, still preserving `U`.
4. `pinvStep4`: overwrites `(ρ j, γ i)` (`i ≤ j`) of the working matrix in place with the lower
   triangle of `U * Uᴴ` while preserving `U`.
5. `pinvStep5`: applies `hfsFactor` and `hfsSolve` a second time to compute
   `F = (U * Uᴴ)⁻¹ * D` in rows `ρ` of `B`, preserving `U`.
6. `pinvStep6`: accumulates `G = Uᴴ * F` from `F` in rows `ρ` of `B` and the stored super-pivot
   entries of `U`, proving `compactPinvMul rowNorm A₀ B = A₀.pinv * B` unconditionally.

## Main declarations

* `Papers.«arxiv-2511.12855».pinvStep1`, `Papers.«arxiv-2511.12855».pinvStep1_apply_rho`,
  `Papers.«arxiv-2511.12855».pinvStep1_apply_of_not_mem_range`: Step 1 in-place computation of
  $L^* P B$.
* `Papers.«arxiv-2511.12855».pinvStep2`, `Papers.«arxiv-2511.12855».pinvStep2_apply_lower`,
  `Papers.«arxiv-2511.12855».pinvStep2_preserves_upper`: repaired Step 2 in-place lower triangle
  of $L^* L$.
* `Papers.«arxiv-2511.12855».pinvStep2Verbatim`,
  `Papers.«arxiv-2511.12855».pinvStep2Verbatim_real_eq`,
  `Papers.«arxiv-2511.12855».exists_complex_verbatim_step2_counterexample`: verbatim Step 2
  formula, equivalence over `ℝ`, and concrete `2 × 2` complex counterexample.
* `Papers.«arxiv-2511.12855».pinvStep3`, `Papers.«arxiv-2511.12855».pinvStep3_apply_rho`:
  Step 3 in-place solve $(L^* L)^{-1} L^* P B$.
* `Papers.«arxiv-2511.12855».pinvStep4`, `Papers.«arxiv-2511.12855».pinvStep4_apply_lower`,
  `Papers.«arxiv-2511.12855».pinvStep4_preserves_upper`: Step 4 in-place lower triangle of
  $U U^*$.
* `Papers.«arxiv-2511.12855».pinvStep5`, `Papers.«arxiv-2511.12855».pinvStep5_apply_rho`:
  Step 5 in-place solve $(U U^*)^{-1} (L^* L)^{-1} L^* P B$.
* `Papers.«arxiv-2511.12855».pinvStep6`, `Papers.«arxiv-2511.12855».compactPinvMul`,
  `Papers.«arxiv-2511.12855».compactPinvMul_eq_pinv_mul`: Step 6 product $U^* F$ and main
  end-to-end correctness theorem `compactPinvMul rowNorm A₀ B = A₀.pinv * B`.

## Source correspondence

* Section 1.1, Step 1 (`(1.1)`–`(1.2)`, `compact.tex` lines 187–194):
  `pinvStep1Col`, `pinvStep1`, `pinvStep1_apply_rho`, `pinvStep1_apply_of_not_mem_range`.
* Section 1.1, Step 2 (`(1.3)`, `compact.tex` lines 196–199):
  `pinvStep2`, `pinvStep2_apply_lower`, `pinvStep2_preserves_upper`, `pinvStep2Verbatim`.
* Section 1.1, Step 3 (`Algorithm HFS`, `compact.tex` lines 201–237):
  `pinvStep3`, `pinvStep3_apply_rho`.
* Section 1.1, Step 4 (`(1.10)`, `compact.tex` lines 241–247):
  `pinvStep4`, `pinvStep4_apply_lower`, `pinvStep4_preserves_upper`.
* Section 1.1, Step 5 (`compact.tex` lines 249–250):
  `pinvStep5`, `pinvStep5_apply_rho`.
* Section 1.1, Step 6 (`(1.11)`, `compact.tex` lines 252–260):
  `pinvStep6`, `compactPinvMul`, `compactPinvMul_eq_pinv_mul`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-! ### 1. Generic sequential lower-triangle in-place update combinator -/

section LowerTriCombinator

variable {𝕜 : Type*}

/-- Inner row sweep `j = i, ..., i + t - 1` overwriting `M (ρ j) (γ i)` by `f acc i j`. -/
@[nolint defsWithUnderscore]
def lowerTriInner {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (f : Matrix (Fin m) (Fin n) 𝕜 → Fin r → Fin r → 𝕜) (i : Fin r) (t : ℕ) (ht : t ≤ r - i.val)
    (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl t (fun acc (d : Fin t) ↦
    let j : Fin r := ⟨i.val + d.val, by omega⟩
    hfsUpdate acc (ρ j) (γ i) (f acc i j)) M

/-- Outer column sweep `i = 0, ..., t - 1` applying `lowerTriInner` across `j = i, ..., r - 1`. -/
@[nolint defsWithUnderscore]
def lowerTriOuter {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (f : Matrix (Fin m) (Fin n) 𝕜 → Fin r → Fin r → 𝕜) (t : ℕ) (ht : t ≤ r)
    (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl t (fun acc (i : Fin t) ↦
    let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
    lowerTriInner ρ γ f i' (r - i'.val) le_rfl acc) M

private theorem lowerTriInner_spec {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (f : Matrix (Fin m) (Fin n) 𝕜 → Fin r → Fin r → 𝕜) (i : Fin r)
    (hf : ∀ (j : Fin r) (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜), i ≤ j →
      (∀ s c, (¬ ∃ (j' : Fin r), i ≤ j' ∧ j' < j ∧ s = ρ j' ∧ c = γ i) → M₁ s c = M₂ s c) →
      f M₁ i j = f M₂ i j)
    (t : ℕ) (ht : t ≤ r - i.val) (M : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ s c, (¬ ∃ (j : Fin r), i ≤ j ∧ j.val < i.val + t ∧ s = ρ j ∧ c = γ i) →
      lowerTriInner ρ γ f i t ht M s c = M s c) ∧
    (∀ (j : Fin r), i ≤ j → j.val < i.val + t →
      lowerTriInner ρ γ f i t ht M (ρ j) (γ i) = f M i j) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _ ↦ rfl, fun j hij hlt ↦ by omega⟩
  | succ t ih =>
    have ht' : t ≤ r - i.val := Nat.le_of_succ_le ht
    obtain ⟨ih_frame, ih_val⟩ := ih ht'
    let j_cur : Fin r := ⟨i.val + t, by omega⟩
    have hij_cur : i ≤ j_cur := by simp [j_cur, Fin.le_def]
    have hfold : lowerTriInner ρ γ f i (t + 1) ht M =
        hfsUpdate (lowerTriInner ρ γ f i t ht' M) (ρ j_cur) (γ i)
          (f (lowerTriInner ρ γ f i t ht' M) i j_cur) := by
      dsimp only [lowerTriInner]; rw [Fin.foldl_succ_last]; rfl
    refine ⟨fun s c hnot ↦ ?_, fun j hij hlt ↦ ?_⟩
    · rw [hfold, hfsUpdate_of_ne]
      · exact ih_frame s c fun ⟨j, hij, hjlt, hs, hc⟩ ↦
          hnot ⟨j, hij, by omega, hs, hc⟩
      · by_contra hcon; rw [not_or, not_not, not_not] at hcon
        exact hnot ⟨j_cur, hij_cur, by simp [j_cur], hcon.1, hcon.2⟩
    · rw [hfold]; by_cases hj_eq : j = j_cur
      · subst hj_eq; rw [hfsUpdate_self]
        exact hf j_cur _ M hij_cur fun s c hnot ↦
          ih_frame s c fun ⟨j', hij', hj'lt, hs, hc⟩ ↦ hnot ⟨j', hij', hj'lt, hs, hc⟩
      · rw [hfsUpdate_of_row_ne _ _ _ _ (ρ.injective.ne hj_eq)]
        have hj_ne : j.val ≠ i.val + t := fun hv ↦ hj_eq (Fin.ext hv)
        exact ih_val j hij (by omega)

private theorem lowerTriOuter_spec {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (f : Matrix (Fin m) (Fin n) 𝕜 → Fin r → Fin r → 𝕜)
    (hf : ∀ (i j : Fin r) (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜), i ≤ j →
      (∀ s c,
        (¬ ∃ (i' j' : Fin r), i' ≤ j' ∧ (i' < i ∨ (i' = i ∧ j' < j)) ∧ s = ρ j' ∧ c = γ i') →
        M₁ s c = M₂ s c) →
      f M₁ i j = f M₂ i j)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ s c, (¬ ∃ (i j : Fin r), i ≤ j ∧ s = ρ j ∧ c = γ i) →
      lowerTriOuter ρ γ f r le_rfl A s c = A s c) ∧
    (∀ (i j : Fin r), i ≤ j → lowerTriOuter ρ γ f r le_rfl A (ρ j) (γ i) = f A i j) := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      (∀ s c, (¬ ∃ (i j : Fin r), i.val < t ∧ i ≤ j ∧ s = ρ j ∧ c = γ i) →
        lowerTriOuter ρ γ f t ht A s c = A s c) ∧
      (∀ (i j : Fin r), i.val < t → i ≤ j →
        lowerTriOuter ρ γ f t ht A (ρ j) (γ i) = f A i j) := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ _ _ ↦ rfl, fun _ _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      have ht' : t ≤ r := Nat.le_of_succ_le ht
      obtain ⟨ih_frame, ih_val⟩ := ih ht'
      let i_cur : Fin r := ⟨t, ht⟩
      have hfold : lowerTriOuter ρ γ f (t + 1) ht A =
          lowerTriInner ρ γ f i_cur (r - i_cur.val) le_rfl (lowerTriOuter ρ γ f t ht' A) := by
        dsimp only [lowerTriOuter]; rw [Fin.foldl_succ_last]; rfl
      obtain ⟨in_frame, in_val⟩ := lowerTriInner_spec ρ γ f i_cur
        (fun j M₁ M₂ hij hM ↦ hf i_cur j M₁ M₂ hij fun s c hnot ↦
          hM s c fun ⟨j', hij', hj'lt, hs, hc⟩ ↦
            hnot ⟨i_cur, j', hij', Or.inr ⟨rfl, hj'lt⟩, hs, hc⟩)
        (r - i_cur.val) le_rfl (lowerTriOuter ρ γ f t ht' A)
      refine ⟨fun s c hnot ↦ ?_, fun i j hi hij ↦ ?_⟩
      · rw [hfold, in_frame s c fun ⟨j, hij, _, hs, hc⟩ ↦
          hnot ⟨i_cur, j, Nat.lt_succ_self t, hij, hs, hc⟩]
        exact ih_frame s c fun ⟨i, j, hi, hij, hs, hc⟩ ↦
          hnot ⟨i, j, Nat.lt_succ_of_lt hi, hij, hs, hc⟩
      · rw [hfold]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
        · rw [in_frame (ρ j) (γ i) fun ⟨j', _, _, _, hcol⟩ ↦
              (ne_of_lt hlt) (congrArg Fin.val (γ.injective hcol)),
            ih_val i j hlt hij]
        · have hi_eq : i = i_cur := Fin.ext hval
          subst hi_eq; rw [in_val j hij (by omega)]
          exact hf i_cur j _ A hij fun s c hnot ↦ ih_frame s c fun ⟨i', j', hi', hi'j', hs, hc⟩ ↦
            hnot ⟨i', j', hi'j', Or.inl hi', hs, hc⟩
  obtain ⟨hframe, hval⟩ := h_inv r le_rfl
  exact ⟨fun s c hnot ↦ hframe s c fun ⟨i, j, _, hij, hs, hc⟩ ↦ hnot ⟨i, j, hij, hs, hc⟩,
    fun i j hij ↦ hval i j i.isLt hij⟩

end LowerTriCombinator

/-! ### 2. Step 1: In-place calculation of $C = L^* P B$ (`(1.2)`) -/

section Step1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Single-column Step 1 in-place update on column `q`, overwriting `B (st_rho ⟨i, _⟩) q` for
`0 ≤ i < r` by `∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
star (A_mat (st_rho k) (γ i)) * B (st_rho k) q`. -/
@[nolint defsWithUnderscore]
def pinvStep1Col {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜) (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) (q : Fin p) (B : Matrix (Fin m) (Fin p) 𝕜) : Matrix (Fin m) (Fin p) 𝕜 :=
  Fin.foldl r (fun acc (i : Fin r) ↦
    if hrm : r ≤ m then
      let s : Fin m := st_rho (Fin.castLE hrm i)
      let val : 𝕜 := ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
        star (A_mat (st_rho k) (γ i)) * acc (st_rho k) q
      hfsUpdate acc s q val
    else acc) B

/-- Full-matrix Step 1 in-place update across all columns `0 ≤ q < p`, overwriting rows `ρ i`
(`0 ≤ i < r`) of `B` with `Lᴴ * P * B`. -/
@[nolint defsWithUnderscore]
def pinvStep1 {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜) (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) (B : Matrix (Fin m) (Fin p) 𝕜) : Matrix (Fin m) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ pinvStep1Col A_mat st_rho γ q acc) B

/-- Definitional unfolding of `pinvStep1`. -/
theorem pinvStep1_def {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜) (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) (B : Matrix (Fin m) (Fin p) 𝕜) :
    pinvStep1 A_mat st_rho γ B = Fin.foldl p (fun acc q ↦ pinvStep1Col A_mat st_rho γ q acc) B :=
  by rfl

private theorem pinvStep1Col_spec {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜)
    (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n) (q : Fin p)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    (∀ s q', ((∀ (hrm : r ≤ m), s ∉ Set.range fun i : Fin r ↦ st_rho (Fin.castLE hrm i)) ∨
        q' ≠ q) → pinvStep1Col A_mat st_rho γ q B s q' = B s q') ∧
    (∀ B₂ : Matrix (Fin m) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
      ∀ s, pinvStep1Col A_mat st_rho γ q B s q = pinvStep1Col A_mat st_rho γ q B₂ s q) ∧
    (∀ (hrm : r ≤ m) (i : Fin r),
      pinvStep1Col A_mat st_rho γ q B (st_rho (Fin.castLE hrm i)) q =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
          star (A_mat (st_rho k) (γ i)) * B (st_rho k) q) := by
  by_cases hrm : r ≤ m
  · have h_inv : ∀ (t : ℕ) (ht : t ≤ r), ∃ F : Matrix (Fin m) (Fin p) 𝕜,
        Fin.foldl t (fun acc (i : Fin t) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          hfsUpdate acc (st_rho (Fin.castLE hrm i')) q
            (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i'.val ≤ k.val),
              star (A_mat (st_rho k) (γ i')) * acc (st_rho k) q)) B = F ∧
        (∀ s q', ((¬ ∃ i : Fin r, i.val < t ∧ s = st_rho (Fin.castLE hrm i)) ∨ q' ≠ q) →
          F s q' = B s q') ∧
        (∀ B₂ : Matrix (Fin m) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
          ∀ s, Fin.foldl t (fun acc (i : Fin t) ↦
            let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
            hfsUpdate acc (st_rho (Fin.castLE hrm i')) q
              (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i'.val ≤ k.val),
                star (A_mat (st_rho k) (γ i')) * acc (st_rho k) q)) B₂ s q = F s q) ∧
        (∀ i : Fin r, i.val < t → F (st_rho (Fin.castLE hrm i)) q =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
            star (A_mat (st_rho k) (γ i)) * B (st_rho k) q) := by
      intro t ht; induction t with
      | zero =>
        exact ⟨B, rfl, fun _ _ _ ↦ rfl, fun _ hB s ↦ (hB s).symm,
          fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      | succ t ih =>
        obtain ⟨F, hF, ih_frame, ih_congr, ih_val⟩ := ih (Nat.le_of_succ_le ht)
        let i_t : Fin r := ⟨t, ht⟩
        let s_t : Fin m := st_rho (Fin.castLE hrm i_t)
        let F' := hfsUpdate F s_t q
          (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i_t.val ≤ k.val),
            star (A_mat (st_rho k) (γ i_t)) * F (st_rho k) q)
        have hfold : Fin.foldl (t + 1) (fun acc (i : Fin (t + 1)) ↦
            let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
            hfsUpdate acc (st_rho (Fin.castLE hrm i')) q
              (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i'.val ≤ k.val),
                star (A_mat (st_rho k) (γ i')) * acc (st_rho k) q)) B = F' := by
          dsimp only [F', s_t, i_t]
          rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last, hF]
        refine ⟨F', hfold, fun s q' hne ↦ ?_, fun B₂ hB s ↦ ?_, fun i hi ↦ ?_⟩
        · dsimp only [F']; rw [hfsUpdate_of_ne]
          · exact ih_frame s q' (hne.imp_left fun hs ⟨i, hi, hs_eq⟩ ↦
              hs ⟨i, Nat.lt_succ_of_lt hi, hs_eq⟩)
          · exact hne.imp_left fun hs hst ↦ hs ⟨i_t, Nat.lt_succ_self t, hst⟩
        · rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
          dsimp only [F', s_t, i_t]
          have hprev := ih_congr B₂ hB
          by_cases hs : s = st_rho (Fin.castLE hrm ⟨t, ht⟩)
          · subst hs; simp only [hfsUpdate_self]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hprev (st_rho k)]
          · simp only [hfsUpdate_of_row_ne _ _ _ _ hs, hprev s]
        · dsimp only [F']; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
          · have hne_row : st_rho (Fin.castLE hrm i) ≠ s_t := fun heq ↦
              (Nat.ne_of_lt hlt) (congrArg Fin.val (st_rho.injective heq))
            rw [hfsUpdate_of_row_ne _ _ _ _ hne_row, ih_val i hlt]
          · have hi_eq : i = i_t := Fin.ext hval
            subst hi_eq; rw [hfsUpdate_self]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_ge : i_t.val ≤ k.val := (Finset.mem_filter.mp hk).2
            congr 1
            refine ih_frame (st_rho k) q (Or.inl ?_)
            rintro ⟨j, hjlt, hjk⟩
            have hv : k.val = j.val := congrArg Fin.val (st_rho.injective hjk)
            omega
    obtain ⟨F, hF, hframe, hcongr, hval⟩ := h_inv r le_rfl
    have heq_col : ∀ M, pinvStep1Col A_mat st_rho γ q M =
        Fin.foldl r (fun acc (i : Fin r) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le le_rfl⟩
          hfsUpdate acc (st_rho (Fin.castLE hrm i')) q
            (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i'.val ≤ k.val),
              star (A_mat (st_rho k) (γ i')) * acc (st_rho k) q)) M := by
      intro M; dsimp only [pinvStep1Col]; congr 1; funext acc i; simp [hrm]
    refine ⟨fun s q' hne ↦ ?_, fun B₂ hB s ↦ ?_, fun _ i ↦ ?_⟩
    · rw [heq_col B, hF]
      exact hframe s q' (hne.imp_left fun hs ⟨i, _, hs_eq⟩ ↦ hs hrm ⟨i, hs_eq.symm⟩)
    · rw [heq_col B, heq_col B₂, hF]; exact (hcongr B₂ hB s).symm
    · rw [heq_col B, hF]; exact hval i i.isLt
  · have heq_id : ∀ M, pinvStep1Col A_mat st_rho γ q M = M := by
      intro M; dsimp only [pinvStep1Col]
      have hstep : ∀ (t : ℕ) (ht : t ≤ r),
          Fin.foldl t (fun acc (i : Fin t) ↦
            if hrm' : r ≤ m then
              hfsUpdate acc (st_rho (Fin.castLE hrm' ⟨i.val, i.isLt.trans_le ht⟩)) q
                (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
                  star (A_mat (st_rho k) (γ ⟨i.val, i.isLt.trans_le ht⟩)) * acc (st_rho k) q)
            else acc) M = M := by
        intro t ht; induction t with
        | zero => rfl
        | succ t ih =>
          rw [Fin.foldl_succ_last, dite_eq_right_iff.mpr fun h ↦ absurd h hrm]
          simp only [Fin.val_castSucc]; exact ih (Nat.le_of_succ_le ht)
      exact hstep r le_rfl
    exact ⟨fun _ _ _ ↦ by rw [heq_id], fun _ hB s ↦ by rw [heq_id, heq_id, hB s],
      fun hrm' _ ↦ absurd hrm' hrm⟩

private theorem pinvStep1_apply_col {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜)
    (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n) (B : Matrix (Fin m) (Fin p) 𝕜)
    (s : Fin m) (q : Fin p) :
    pinvStep1 A_mat st_rho γ B s q = pinvStep1Col A_mat st_rho γ q B s q := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ p), ∃ F : Matrix (Fin m) (Fin p) 𝕜,
      Fin.foldl t (fun acc (q' : Fin t) ↦
        pinvStep1Col A_mat st_rho γ ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B = F ∧
      ∀ s' q', F s' q' =
        if q'.val < t then pinvStep1Col A_mat st_rho γ q' B s' q' else B s' q' := by
    intro t ht; induction t with
    | zero => exact ⟨B, rfl, fun _ _ ↦ by simp⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let q_t : Fin p := ⟨t, ht⟩
      have hfold : Fin.foldl (t + 1) (fun acc (q' : Fin (t + 1)) ↦
          pinvStep1Col A_mat st_rho γ ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B =
          pinvStep1Col A_mat st_rho γ q_t F := by
        rw [Fin.foldl_succ_last]; exact congrArg (pinvStep1Col A_mat st_rho γ q_t) hF
      refine ⟨pinvStep1Col A_mat st_rho γ q_t F, hfold, fun s' q' ↦ ?_⟩
      by_cases hq : q' = q_t
      · subst hq
        have hlt : q_t.val < t + 1 := by simp [q_t]
        have hnotlt : ¬ q_t.val < t := by simp [q_t]
        simp only [hlt, ite_true]
        exact (pinvStep1Col_spec A_mat st_rho γ q_t F).2.1 B
          (fun s'' ↦ by simpa only [hnotlt, ite_false] using ih_eq s'' q_t) s'
      · rw [(pinvStep1Col_spec A_mat st_rho γ q_t F).1 s' q' (Or.inr hq), ih_eq s' q']
        have hne_val : q'.val ≠ t := fun hv ↦ hq (Fin.ext hv)
        split_ifs with h1 h2 h2 <;> first | rfl | omega
  obtain ⟨F, hF, heq⟩ := h_inv p le_rfl
  have hFp : pinvStep1 A_mat st_rho γ B = F := hF
  rw [hFp, heq s q]; simp [q.isLt]

/-- **Frame preservation for Step 1**: rows outside `Set.range (luRowEmb rowNorm A₀)` are
completely untouched by `pinvStep1`. -/
theorem pinvStep1_apply_of_not_mem_range {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) {s : Fin m} (hs : s ∉ Set.range (luRowEmb rowNorm A₀))
    (q : Fin p) :
    pinvStep1 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding B s q = B s q := by
  rw [pinvStep1_apply_col]
  exact (pinvStep1Col_spec _ _ _ q B).1 s q
    (Or.inl fun _ ⟨i, hi⟩ ↦ hs ⟨i, (luRowEmb_apply rowNorm A₀ i).trans hi⟩)

/-- **Tail-sum characterization of Step 1**: at active pivot row `ρ i`, `pinvStep1` computes
`∑ k ∈ Finset.Ici (Fin.castLE hrm i), star (A_mat (st_rho k) (γ i)) * B (st_rho k) q`. -/
theorem pinvStep1_apply_rho_eq_sum_Ici {m n p r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜)
    (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n) (B : Matrix (Fin m) (Fin p) 𝕜)
    (hrm : r ≤ m) (i : Fin r) (q : Fin p) :
    pinvStep1 A_mat st_rho γ B (st_rho (Fin.castLE hrm i)) q =
      ∑ k ∈ Finset.Ici (Fin.castLE hrm i),
        star (A_mat (st_rho k) (γ i)) * B (st_rho k) q := by
  rw [pinvStep1_apply_col, (pinvStep1Col_spec A_mat st_rho γ q B).2.2 hrm i]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp [Fin.le_def]

/-- **Main correctness theorem for Step 1**: at active pivot row `ρ i` and column `q`,
`pinvStep1` equals `∑ k : Fin m, star (L k i) * B (st.rho k) q`. -/
theorem pinvStep1_apply_rho_eq_sum {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) (i : Fin (luFactor rowNorm A₀).rankCount) (q : Fin p) :
    pinvStep1 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding B (luRowEmb rowNorm A₀ i) q =
      ∑ k : Fin m, star (luLower rowNorm A₀ k i) * B ((luFactor rowNorm A₀).rho k) q := by
  have hrm := luFactor_rankCount_le_rows rowNorm A₀
  rw [luRowEmb_apply, pinvStep1_apply_col, (pinvStep1Col_spec _ _ _ q B).2.2 hrm i]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ i.val ≤ k.val)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ i.val ≤ k.val),
      star (luLower rowNorm A₀ k i) * B ((luFactor rowNorm A₀).rho k) q = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : ¬ i.val ≤ k.val := (Finset.mem_filter.mp hk).2
    simp [luLower_apply, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : i.val ≤ k.val := (Finset.mem_filter.mp hk).2
  simp [luLower_apply, hle]

/-- **Matrix-product characterization of Step 1**: at active pivot row `ρ i` and column `q`,
`pinvStep1` equals `(Lᴴ * st.rho.permMatrix 𝕜 * B) i q`. -/
theorem pinvStep1_apply_rho {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) (i : Fin (luFactor rowNorm A₀).rankCount) (q : Fin p) :
    pinvStep1 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding B (luRowEmb rowNorm A₀ i) q =
      ((luLower rowNorm A₀)ᴴ * (luFactor rowNorm A₀).rho.permMatrix 𝕜 * B) i q := by
  rw [pinvStep1_apply_rho_eq_sum, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, permMatrix_mul_apply]

end Step1

/-! ### 3. Step 2: In-place lower triangle of $L^* L$ and complex conjugation erratum -/

section Step2

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Repaired Hermitian Step 2** (`(1.3)`): sequential in-place assignment for
`i = 0, ..., r - 1` and `j = i, ..., r - 1` overwriting `A_mat (ρ j) (γ i)` by
`∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
star (A_mat (st_rho k) (γ j)) * A_mat (st_rho k) (γ i)`. -/
@[nolint defsWithUnderscore]
def pinvStep2 {m n r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜) (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) : Matrix (Fin m) (Fin n) 𝕜 :=
  if hrm : r ≤ m then
    let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans st_rho.toEmbedding
    lowerTriOuter ρ γ (fun acc i j ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
        star (acc (st_rho k) (γ j)) * acc (st_rho k) (γ i)) r le_rfl A_mat
  else A_mat

/-- Definitional unfolding of `pinvStep2`. -/
theorem pinvStep2_def {m n r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜) (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) (hrm : r ≤ m) :
    pinvStep2 A_mat st_rho γ =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans st_rho.toEmbedding
      lowerTriOuter ρ γ (fun acc i j ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
          star (acc (st_rho k) (γ j)) * acc (st_rho k) (γ i)) r le_rfl A_mat := by
  simp [pinvStep2, hrm]

omit [RCLike 𝕜] in
private theorem step2_read_unmodified {m n r : ℕ} (st_rho : Equiv.Perm (Fin m))
    (γ : Fin r ↪ Fin n) (hrm : r ≤ m) (i j : Fin r) (hij : i ≤ j)
    (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜)
    (hM : ∀ s c,
      (¬ ∃ (i' j' : Fin r), i' ≤ j' ∧ (i' < i ∨ (i' = i ∧ j' < j)) ∧
        s = st_rho (Fin.castLE hrm j') ∧ c = γ i') → M₁ s c = M₂ s c) :
    ∀ k : Fin m, j.val ≤ k.val →
      M₁ (st_rho k) (γ j) = M₂ (st_rho k) (γ j) ∧
        M₁ (st_rho k) (γ i) = M₂ (st_rho k) (γ i) := by
  intro k hk
  refine ⟨hM _ _ ?_, hM _ _ ?_⟩
  · rintro ⟨i', j', hi'j', hord, hs, hc⟩
    have hi'_eq : i' = j := γ.injective hc.symm
    subst hi'_eq
    rcases hord with hlt | ⟨rfl, hj'lt⟩
    · exact not_lt_of_ge hij hlt
    · exact not_lt_of_ge hi'j' hj'lt
  · rintro ⟨i', j', _, hord, hs, hc⟩
    have hi'_eq : i' = i := γ.injective hc.symm
    subst hi'_eq
    rcases hord with hlt | ⟨_, hj'lt⟩
    · exact lt_irrefl _ hlt
    · have hk_eq : k.val = j'.val := congrArg Fin.val (st_rho.injective hs)
      omega

private theorem step2_congr {m n r : ℕ} (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n)
    (hrm : r ≤ m) (i j : Fin r) (hij : i ≤ j) (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜)
    (hM : ∀ s c,
      (¬ ∃ (i' j' : Fin r), i' ≤ j' ∧ (i' < i ∨ (i' = i ∧ j' < j)) ∧
        s = ((Fin.castLEEmb hrm).trans st_rho.toEmbedding) j' ∧ c = γ i') → M₁ s c = M₂ s c)
    (g : 𝕜 → 𝕜 → 𝕜) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
        g (M₁ (st_rho k) (γ j)) (M₁ (st_rho k) (γ i))) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
        g (M₂ (st_rho k) (γ j)) (M₂ (st_rho k) (γ i)) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h1, h2⟩ := step2_read_unmodified _ _ hrm i j hij M₁ M₂
    (fun s c hnot ↦ hM s c hnot) k (Finset.mem_filter.mp hk).2
  rw [h1, h2]

/-- **Frame preservation for Step 2**: entries `(s, c)` outside `{(ρ j, γ i) | i ≤ j}` are
completely untouched by `pinvStep2`. -/
theorem pinvStep2_apply_of_not_mem_lower {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {s : Fin m} {c : Fin n}
    (h : ¬ ∃ (i j : Fin (luFactor rowNorm A₀).rankCount),
      i ≤ j ∧ s = luRowEmb rowNorm A₀ j ∧ c = luColOrderEmb rowNorm A₀ i) :
    pinvStep2 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding s c = (luFactor rowNorm A₀).mat s c := by
  have hrm := luFactor_rankCount_le_rows rowNorm A₀
  have h' : ¬ ∃ (i j : Fin (luFactor rowNorm A₀).rankCount),
      i ≤ j ∧ s = ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding) j ∧
        c = (luColOrderEmb rowNorm A₀).toEmbedding i :=
    fun ⟨i, j, hij, hrow, hcol⟩ ↦ h ⟨i, j, hij, hrow.trans (luRowEmb_apply rowNorm A₀ j).symm, hcol⟩
  rw [pinvStep2_def _ _ _ hrm]
  exact (lowerTriOuter_spec ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding)
    (luColOrderEmb rowNorm A₀).toEmbedding _
    (fun i j M₁ M₂ hij hM ↦ step2_congr _ _ hrm i j hij M₁ M₂ hM (fun a b ↦ star a * b))
    _).1 s c h'

/-- **Upper-factor preservation for Step 2**: stored entries `(ρ a, c)` (`γ a < c`) of `U` are
completely untouched by `pinvStep2`. -/
theorem pinvStep2_preserves_upper {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (a : Fin (luFactor rowNorm A₀).rankCount) {c : Fin n}
    (hc : luColOrderEmb rowNorm A₀ a < c) :
    pinvStep2 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding (luRowEmb rowNorm A₀ a) c =
      (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ a) c :=
  pinvStep2_apply_of_not_mem_lower rowNorm A₀ fun ⟨_, _, hij, hrow, hcol⟩ ↦
    not_le_of_gt hc
      (hcol ▸ (luRowEmb rowNorm A₀).injective hrow ▸ (luColOrderEmb rowNorm A₀).monotone hij)

/-- **Main correctness theorem for Step 2**: for `i ≤ j`, `pinvStep2` stores `(Lᴴ * L) j i` at
`(ρ j, γ i)`. -/
theorem pinvStep2_apply_lower {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {i j : Fin (luFactor rowNorm A₀).rankCount} (hij : i ≤ j) :
    pinvStep2 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding (luRowEmb rowNorm A₀ j) (luColOrderEmb rowNorm A₀ i) =
      ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) j i := by
  have hrm := luFactor_rankCount_le_rows rowNorm A₀
  rw [pinvStep2_def _ _ _ hrm]; dsimp only
  have heq := (lowerTriOuter_spec ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding)
    (luColOrderEmb rowNorm A₀).toEmbedding _
    (fun i' j' M₁ M₂ hi'j' hM ↦ step2_congr _ _ hrm i' j' hi'j' M₁ M₂ hM (fun a b ↦ star a * b))
    (luFactor rowNorm A₀).mat).2 i j hij
  rw [luRowEmb_apply]
  refine heq.trans ?_
  rw [Matrix.mul_apply]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ j.val ≤ k.val)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ j.val ≤ k.val),
      (luLower rowNorm A₀)ᴴ j k * luLower rowNorm A₀ k i = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot : ¬ j.val ≤ k.val := (Finset.mem_filter.mp hk).2
      simp [Matrix.conjTranspose_apply, luLower_apply, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hj_le : j.val ≤ k.val := (Finset.mem_filter.mp hk).2
  have hi_le : i.val ≤ k.val := Nat.le_trans hij hj_le
  simp [Matrix.conjTranspose_apply, luLower_apply, hj_le, hi_le]

/-- **Verbatim Step 2** from `compact.tex` (`(1.3)`, line 197), which places the
conjugate on the second factor `A_mat (st_rho k) (γ j) * star (A_mat (st_rho k) (γ i))`. -/
@[nolint defsWithUnderscore]
def pinvStep2Verbatim {m n r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜)
    (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n) : Matrix (Fin m) (Fin n) 𝕜 :=
  if hrm : r ≤ m then
    let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans st_rho.toEmbedding
    lowerTriOuter ρ γ (fun acc i j ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
        acc (st_rho k) (γ j) * star (acc (st_rho k) (γ i))) r le_rfl A_mat
  else A_mat

/-- Definitional unfolding of `pinvStep2Verbatim`. -/
theorem pinvStep2Verbatim_def {m n r : ℕ} (A_mat : Matrix (Fin m) (Fin n) 𝕜)
    (st_rho : Equiv.Perm (Fin m)) (γ : Fin r ↪ Fin n) (hrm : r ≤ m) :
    pinvStep2Verbatim A_mat st_rho γ =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans st_rho.toEmbedding
      lowerTriOuter ρ γ (fun acc i j ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.val ≤ k.val),
          acc (st_rho k) (γ j) * star (acc (st_rho k) (γ i))) r le_rfl A_mat := by
  simp [pinvStep2Verbatim, hrm]

/-- For `i ≤ j`, `pinvStep2Verbatim` stores `(Lᴴ * L) i j` instead of `(Lᴴ * L) j i` at
`(ρ j, γ i)`. -/
theorem pinvStep2Verbatim_apply_lower {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {i j : Fin (luFactor rowNorm A₀).rankCount} (hij : i ≤ j) :
    pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding (luRowEmb rowNorm A₀ j) (luColOrderEmb rowNorm A₀ i) =
      ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i j := by
  have hrm := luFactor_rankCount_le_rows rowNorm A₀
  rw [pinvStep2Verbatim_def _ _ _ hrm]; dsimp only
  have heq := (lowerTriOuter_spec ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding)
    (luColOrderEmb rowNorm A₀).toEmbedding _
    (fun i' j' M₁ M₂ hi'j' hM ↦ step2_congr _ _ hrm i' j' hi'j' M₁ M₂ hM (fun a b ↦ a * star b))
    (luFactor rowNorm A₀).mat).2 i j hij
  rw [luRowEmb_apply]
  refine heq.trans ?_
  rw [Matrix.mul_apply]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ j.val ≤ k.val)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ j.val ≤ k.val),
      (luLower rowNorm A₀)ᴴ i k * luLower rowNorm A₀ k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot : ¬ j.val ≤ k.val := (Finset.mem_filter.mp hk).2
      simp [Matrix.conjTranspose_apply, luLower_apply, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hj_le : j.val ≤ k.val := (Finset.mem_filter.mp hk).2
  have hi_le : i.val ≤ k.val := Nat.le_trans hij hj_le
  simp [Matrix.conjTranspose_apply, luLower_apply, hj_le, hi_le, mul_comm]

private theorem pinvStep2Verbatim_apply_of_not_mem_lower {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {s : Fin m} {c : Fin n}
    (h : ¬ ∃ (i j : Fin (luFactor rowNorm A₀).rankCount),
      i ≤ j ∧ s = luRowEmb rowNorm A₀ j ∧ c = luColOrderEmb rowNorm A₀ i) :
    pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding s c = (luFactor rowNorm A₀).mat s c := by
  have hrm := luFactor_rankCount_le_rows rowNorm A₀
  have h' : ¬ ∃ (i j : Fin (luFactor rowNorm A₀).rankCount),
      i ≤ j ∧ s = ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding) j ∧
        c = (luColOrderEmb rowNorm A₀).toEmbedding i :=
    fun ⟨i, j, hij, hrow, hcol⟩ ↦ h ⟨i, j, hij, hrow.trans (luRowEmb_apply rowNorm A₀ j).symm, hcol⟩
  rw [pinvStep2Verbatim_def _ _ _ hrm]
  exact (lowerTriOuter_spec ((Fin.castLEEmb hrm).trans (luFactor rowNorm A₀).rho.toEmbedding)
    (luColOrderEmb rowNorm A₀).toEmbedding _
    (fun i' j' M₁ M₂ hi'j' hM ↦ step2_congr _ _ hrm i' j' hi'j' M₁ M₂ hM (fun a b ↦ a * star b))
    _).1 s c h'

private theorem pinvStep2Verbatim_preserves_upper {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (a : Fin (luFactor rowNorm A₀).rankCount) {c : Fin n}
    (hc : luColOrderEmb rowNorm A₀ a < c) :
    pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding (luRowEmb rowNorm A₀ a) c =
      (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ a) c :=
  pinvStep2Verbatim_apply_of_not_mem_lower rowNorm A₀ fun ⟨_, _, hij, hrow, hcol⟩ ↦
    not_le_of_gt hc
      (hcol ▸ (luRowEmb rowNorm A₀).injective hrow ▸ (luColOrderEmb rowNorm A₀).monotone hij)

/-- Over `𝕜 = ℝ`, `pinvStep2Verbatim` agrees identically with `pinvStep2` and stores `(Lᵀ * L) j i`
in the lower triangle `(ρ j, γ i)` (`i ≤ j`). -/
theorem pinvStep2Verbatim_real_eq {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → ℝ)) (A₀ : Matrix (Fin m) (Fin n) ℝ) :
    pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding =
      pinvStep2 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding ∧
    ∀ {i j : Fin (luFactor rowNorm A₀).rankCount}, i ≤ j →
      pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding
        (luRowEmb rowNorm A₀ j) (luColOrderEmb rowNorm A₀ i) =
        ((luLower rowNorm A₀)ᵀ * luLower rowNorm A₀) j i := by
  have heq : pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
      (luColOrderEmb rowNorm A₀).toEmbedding =
      pinvStep2 (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding := by
    ext s c
    by_cases h : ∃ (i j : Fin (luFactor rowNorm A₀).rankCount),
        i ≤ j ∧ s = luRowEmb rowNorm A₀ j ∧ c = luColOrderEmb rowNorm A₀ i
    · obtain ⟨i, j, hij, rfl, rfl⟩ := h
      rw [pinvStep2Verbatim_apply_lower rowNorm A₀ hij, pinvStep2_apply_lower rowNorm A₀ hij]
      have hsym : ((luLower rowNorm A₀)ᵀ * luLower rowNorm A₀) i j =
          ((luLower rowNorm A₀)ᵀ * luLower rowNorm A₀) j i := by
        rw [← Matrix.transpose_apply ((luLower rowNorm A₀)ᵀ * luLower rowNorm A₀) j i,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      simpa using hsym
    · rw [pinvStep2Verbatim_apply_of_not_mem_lower rowNorm A₀ h,
        pinvStep2_apply_of_not_mem_lower rowNorm A₀ h]
  refine ⟨heq, fun hij ↦ ?_⟩
  rw [heq]; simpa using pinvStep2_apply_lower rowNorm A₀ hij

end Step2

/-! ### 4. Steps 3–6 and the end-to-end compact scheme `compactPinvMul` -/

section Steps3To6

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Step 3** (`Algorithm HFS`, `compact.tex` lines 201–237): applies Algorithm HFS
(`hfsFactor` and `hfsSolve`) to factor `A₁` and overwrite rows `ρ` of `B₁` with
`(Lᴴ * L)⁻¹ * (Lᴴ * P * B)`. -/
@[nolint defsWithUnderscore]
def pinvStep3 {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A₁ : Matrix (Fin m) (Fin n) 𝕜) (B₁ : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin p) 𝕜 :=
  hfs ρ γ A₁ B₁

/-- Definitional unfolding of `pinvStep3`. -/
theorem pinvStep3_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A₁ : Matrix (Fin m) (Fin n) 𝕜) (B₁ : Matrix (Fin m) (Fin p) 𝕜) :
    pinvStep3 ρ γ A₁ B₁ = hfs ρ γ A₁ B₁ := by rfl

/-- **Upper-factor preservation for Step 3**: stored entries `(ρ a, c)` (`γ a < c`) of `U` are
untouched by `pinvStep3`. -/
theorem pinvStep3_preserves_upper {m n p r : ℕ} (ρ : Fin r ↪ Fin m) {γ : Fin r ↪ Fin n}
    (hγ : StrictMono γ) (A₁ : Matrix (Fin m) (Fin n) 𝕜) (B₁ : Matrix (Fin m) (Fin p) 𝕜)
    (a : Fin r) {c : Fin n} (hc : γ a < c) :
    (pinvStep3 ρ γ A₁ B₁).1 (ρ a) c = A₁ (ρ a) c := by
  rw [pinvStep3_def, hfs_def]
  exact hfsFactor_apply_of_col_gt ρ hγ A₁ a hc

/-- **Main correctness theorem for Step 3**: rows `ρ` of `(pinvStep3 ...).2` equal
`(Lᴴ * L)⁻¹ * (Lᴴ * st.rho.permMatrix 𝕜 * B)`. -/
theorem pinvStep3_apply_rho {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    let st := luFactor rowNorm A₀
    let ρ := luRowEmb rowNorm A₀
    let γ := luColOrderEmb rowNorm A₀
    let L := luLower rowNorm A₀
    let A₁ := pinvStep2 st.mat st.rho γ.toEmbedding
    let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
    Matrix.of (fun i q ↦ (pinvStep3 ρ γ.toEmbedding A₁ B₁).2 (ρ i) q) =
      (Lᴴ * L)⁻¹ * (Lᴴ * st.rho.permMatrix 𝕜 * B) := by
  intro st ρ γ L A₁ B₁
  rw [pinvStep3_def,
    hfs_eq_inv_mul ρ γ.toEmbedding (posDef_conjTranspose_luLower_mul_self rowNorm A₀)
      (fun _ _ hij ↦ pinvStep2_apply_lower rowNorm A₀ hij) B₁]
  congr 1; ext i q
  exact pinvStep1_apply_rho rowNorm A₀ B i q

/-- **Step 4** (`(1.10)`, `compact.tex` lines 241–247): sequential in-place update
overwriting `A (ρ j) (γ i)` for `i = 0, ..., r - 1` and `j = i, ..., r - 1` by
`(if i < j then star (A (ρ i) (γ j)) else if j = i then 1 else 0) +
∑ k ∈ Finset.Ioi (γ j), A (ρ j) k * star (A (ρ i) k)`. -/
@[nolint defsWithUnderscore]
def pinvStep4 {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  lowerTriOuter ρ γ.toEmbedding (fun acc i j ↦
    (if i < j then star (acc (ρ i) (γ j)) else if j = i then 1 else 0) +
      ∑ k ∈ Finset.Ioi (γ j), acc (ρ j) k * star (acc (ρ i) k)) r le_rfl A

/-- Definitional unfolding of `pinvStep4`. -/
theorem pinvStep4_def {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    pinvStep4 ρ γ A = lowerTriOuter ρ γ.toEmbedding (fun acc i j ↦
      (if i < j then star (acc (ρ i) (γ j)) else if j = i then 1 else 0) +
        ∑ k ∈ Finset.Ioi (γ j), acc (ρ j) k * star (acc (ρ i) k)) r le_rfl A := by rfl

private theorem step4_read_unmodified {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (i j : Fin r) (hij : i ≤ j) (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜)
    (hM : ∀ s c,
      (¬ ∃ (i' j' : Fin r), i' ≤ j' ∧ (i' < i ∨ (i' = i ∧ j' < j)) ∧ s = ρ j' ∧ c = γ i') →
      M₁ s c = M₂ s c) :
    (if i < j then star (M₁ (ρ i) (γ j)) else if j = i then 1 else 0) +
        ∑ k ∈ Finset.Ioi (γ j), M₁ (ρ j) k * star (M₁ (ρ i) k) =
      (if i < j then star (M₂ (ρ i) (γ j)) else if j = i then 1 else 0) +
        ∑ k ∈ Finset.Ioi (γ j), M₂ (ρ j) k * star (M₂ (ρ i) k) := by
  congr 1
  · split_ifs with hlt _
    · congr 1; apply hM; rintro ⟨i', j', hi'j', _, hs, hc⟩
      have hj'_eq : j' = i := ρ.injective hs.symm
      have hi'_eq : i' = j := γ.injective hc.symm
      subst hj'_eq; subst hi'_eq
      exact not_lt_of_ge hi'j' hlt
    · rfl
    · rfl
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt : γ j < k := Finset.mem_Ioi.mp hk
    have h1 : M₁ (ρ j) k = M₂ (ρ j) k := by
      apply hM; rintro ⟨i', j', _, hord, _, hc⟩
      have hi'_le_j : i' ≤ j := by
        rcases hord with hlt | ⟨rfl, _⟩
        · exact (lt_of_lt_of_le hlt hij).le
        · exact hij
      exact not_lt_of_ge (hc ▸ γ.monotone hi'_le_j) hk_gt
    have h2 : M₁ (ρ i) k = M₂ (ρ i) k := by
      apply hM; rintro ⟨i', j', _, hord, _, hc⟩
      have hi'_le_j : i' ≤ j := by
        rcases hord with hlt | ⟨rfl, _⟩
        · exact (lt_of_lt_of_le hlt hij).le
        · exact hij
      exact not_lt_of_ge (hc ▸ γ.monotone hi'_le_j) hk_gt
    rw [h1, h2]

/-- **Frame preservation for Step 4**: entries `(s, c)` outside `{(ρ j, γ i) | i ≤ j}` are
completely untouched by `pinvStep4`. -/
theorem pinvStep4_apply_of_not_mem_lower {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ (i j : Fin r), i ≤ j ∧ s = ρ j ∧ c = γ i) :
    pinvStep4 ρ γ A s c = A s c :=
  (lowerTriOuter_spec ρ γ.toEmbedding _
    (fun i j _ _ hij hM ↦ step4_read_unmodified ρ γ i j hij _ _ hM) A).1 s c h

/-- **Upper-factor preservation for Step 4**: stored entries `(ρ a, c)` (`γ a < c`) of `U` are
completely untouched by `pinvStep4`. -/
theorem pinvStep4_preserves_upper {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (a : Fin r) {c : Fin n} (hc : γ a < c) :
    pinvStep4 ρ γ A (ρ a) c = A (ρ a) c :=
  pinvStep4_apply_of_not_mem_lower ρ γ A fun ⟨_, _, hij, hrow, hcol⟩ ↦
    not_le_of_gt hc (hcol ▸ ρ.injective hrow ▸ γ.monotone hij)

/-- **Main correctness theorem for Step 4**: whenever `A` preserves the super-pivot entries
`(ρ a, c)` (`γ a < c`) of `(luFactor rowNorm A₀).mat`, `pinvStep4` stores `(U * Uᴴ) j i` at
`(ρ j, γ i)` for `i ≤ j`. -/
theorem pinvStep4_apply_lower {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {A : Matrix (Fin m) (Fin n) 𝕜}
    (hU_agree : ∀ (a : Fin (luFactor rowNorm A₀).rankCount) (c : Fin n),
      luColOrderEmb rowNorm A₀ a < c →
      A (luRowEmb rowNorm A₀ a) c = (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ a) c)
    {i j : Fin (luFactor rowNorm A₀).rankCount} (hij : i ≤ j) :
    pinvStep4 (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀) A
      (luRowEmb rowNorm A₀ j) (luColOrderEmb rowNorm A₀ i) =
      (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) j i := by
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let U := luUpper rowNorm A₀
  have heq := (lowerTriOuter_spec ρ γ.toEmbedding _
    (fun i' j' _ _ hi'j' hM ↦ step4_read_unmodified ρ γ i' j' hi'j' _ _ hM) A).2 i j hij
  dsimp only [ρ, γ] at heq
  rw [RelEmbedding.coe_toEmbedding] at heq
  rw [pinvStep4_def, heq, Matrix.mul_apply]
  have hpart : ∀ k : Fin n,
      U j k * (Uᴴ) k i =
        (if k = γ j then (if i < j then star (A (ρ i) (γ j)) else if j = i then 1 else 0) else 0) +
        (if γ j < k then A (ρ j) k * star (A (ρ i) k) else 0) := by
    intro k
    rw [Matrix.conjTranspose_apply]
    rcases lt_trichotomy k (γ j) with hlt | rfl | hgt
    · have hne : k ≠ γ j := ne_of_lt hlt
      have hnotgt : ¬ γ j < k := not_lt_of_gt hlt
      simp [U, γ, luUpper_apply, hne, hnotgt]
    · have hnotlt : ¬ γ j < γ j := lt_irrefl _
      simp only [ite_true, hnotlt, ite_false, add_zero]
      have hUj : U j (γ j) = 1 := by simp [U, γ, luUpper_apply]
      rw [hUj, one_mul]
      rcases hij.eq_or_lt with rfl | hij_lt
      · have hUi : U i (γ i) = 1 := by simp [U, γ, luUpper_apply]
        simp [hUi]
      · have hγ_lt : γ i < γ j := γ.strictMono hij_lt
        have hUi : U i (γ j) = (luFactor rowNorm A₀).mat (ρ i) (γ j) := by
          dsimp only [U, ρ, γ]
          rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hγ_lt),
            ite_eq_left_iff.mpr fun h ↦ absurd hγ_lt h]
        rw [hUi, hU_agree i (γ j) hγ_lt, ite_eq_left_iff.mpr fun h ↦ absurd hij_lt h]
    · have hne_j : k ≠ γ j := ne_of_gt hgt
      have hgt_i : γ i < k := lt_of_le_of_lt (γ.monotone hij) hgt
      have hne_i : k ≠ γ i := ne_of_gt hgt_i
      have hUj : U j k = (luFactor rowNorm A₀).mat (ρ j) k := by
        dsimp only [U, ρ, γ]
        rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_j,
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      have hUi : U i k = (luFactor rowNorm A₀).mat (ρ i) k := by
        dsimp only [U, ρ, γ]
        rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_i,
          ite_eq_left_iff.mpr fun h ↦ absurd hgt_i h]
      dsimp only [ρ, γ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_j, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd hgt h, hUj, hUi, hU_agree j k hgt, hU_agree i k hgt_i]
  rw [Finset.sum_congr rfl fun k _ ↦ hpart k]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (γ j),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]
  dsimp only [ρ, γ]
  congr 1
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- **Step 5** (`compact.tex` lines 249–250): applies Algorithm HFS (`hfsFactor` and `hfsSolve`)
to factor `A₃` and overwrite rows `ρ` of `B₂` with `(U * Uᴴ)⁻¹ * D`. -/
@[nolint defsWithUnderscore]
def pinvStep5 {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A₃ : Matrix (Fin m) (Fin n) 𝕜) (B₂ : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin p) 𝕜 :=
  hfs ρ γ A₃ B₂

/-- Definitional unfolding of `pinvStep5`. -/
theorem pinvStep5_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A₃ : Matrix (Fin m) (Fin n) 𝕜) (B₂ : Matrix (Fin m) (Fin p) 𝕜) :
    pinvStep5 ρ γ A₃ B₂ = hfs ρ γ A₃ B₂ := by rfl

/-- **Upper-factor preservation for Step 5**: stored entries `(ρ a, c)` (`γ a < c`) of `U` are
untouched by `pinvStep5`. -/
theorem pinvStep5_preserves_upper {m n p r : ℕ} (ρ : Fin r ↪ Fin m) {γ : Fin r ↪ Fin n}
    (hγ : StrictMono γ) (A₃ : Matrix (Fin m) (Fin n) 𝕜) (B₂ : Matrix (Fin m) (Fin p) 𝕜)
    (a : Fin r) {c : Fin n} (hc : γ a < c) :
    (pinvStep5 ρ γ A₃ B₂).1 (ρ a) c = A₃ (ρ a) c := by
  rw [pinvStep5_def, hfs_def]
  exact hfsFactor_apply_of_col_gt ρ hγ A₃ a hc

/-- **Main correctness theorem for Step 5**: rows `ρ` of `(pinvStep5 ...).2` equal
`(U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * (Lᴴ * st.rho.permMatrix 𝕜 * B)`. -/
theorem pinvStep5_apply_rho {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    let st := luFactor rowNorm A₀
    let ρ := luRowEmb rowNorm A₀
    let γ := luColOrderEmb rowNorm A₀
    let L := luLower rowNorm A₀
    let U := luUpper rowNorm A₀
    let step3 := pinvStep3 ρ γ.toEmbedding
      (pinvStep2 st.mat st.rho γ.toEmbedding) (pinvStep1 st.mat st.rho γ.toEmbedding B)
    let A₃ := pinvStep4 ρ γ step3.1
    Matrix.of (fun i q ↦ (pinvStep5 ρ γ.toEmbedding A₃ step3.2).2 (ρ i) q) =
      (U * Uᴴ)⁻¹ * (Lᴴ * L)⁻¹ * (Lᴴ * st.rho.permMatrix 𝕜 * B) := by
  intro st ρ γ L U step3 A₃
  have hU_agree : ∀ (a : Fin st.rankCount) (c : Fin n),
      γ a < c → step3.1 (ρ a) c = st.mat (ρ a) c := by
    intro a c hc
    rw [pinvStep3_preserves_upper ρ γ.strictMono _ _ a hc,
      pinvStep2_preserves_upper rowNorm A₀ a hc]
  rw [pinvStep5_def,
    hfs_eq_inv_mul ρ γ.toEmbedding (posDef_luUpper_mul_conjTranspose_self rowNorm A₀)
      (fun _ _ hij ↦ pinvStep4_apply_lower rowNorm A₀ hU_agree hij) step3.2,
    Matrix.mul_assoc]
  congr 1
  exact pinvStep3_apply_rho rowNorm A₀ B

/-- **Step 6** (`(1.11)`, `compact.tex` lines 252–260): accumulates `G = Uᴴ * F` from
the solution `F` stored in rows `ρ` of `B₃` and the stored super-pivot entries of `U`. -/
@[nolint defsWithUnderscore]
def pinvStep6 {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A₄ : Matrix (Fin m) (Fin n) 𝕜) (B₃ : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin n) (Fin p) 𝕜 :=
  Matrix.of fun i q ↦
    ∑ k : Fin r, B₃ (ρ k) q * (if i = γ k then 1 else if γ k < i then star (A₄ (ρ k) i) else 0)

/-- Definitional unfolding of `pinvStep6`. -/
theorem pinvStep6_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A₄ : Matrix (Fin m) (Fin n) 𝕜) (B₃ : Matrix (Fin m) (Fin p) 𝕜) :
    pinvStep6 ρ γ A₄ B₃ = Matrix.of fun i q ↦
      ∑ k : Fin r, B₃ (ρ k) q *
        (if i = γ k then 1 else if γ k < i then star (A₄ (ρ k) i) else 0) := by rfl

/-- Entrywise evaluation of `pinvStep6`. -/
@[simp, grind =]
theorem pinvStep6_apply {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A₄ : Matrix (Fin m) (Fin n) 𝕜) (B₃ : Matrix (Fin m) (Fin p) 𝕜)
    (i : Fin n) (q : Fin p) :
    pinvStep6 ρ γ A₄ B₃ i q =
      ∑ k : Fin r, B₃ (ρ k) q *
        (if i = γ k then 1 else if γ k < i then star (A₄ (ρ k) i) else 0) := by rfl

/-- **Main correctness theorem for Step 6**: whenever `A₄` preserves the super-pivot entries
`(ρ k, i)` (`γ k < i`) of `(luFactor rowNorm A₀).mat`, `pinvStep6` equals
`(luUpper rowNorm A₀)ᴴ * Matrix.of (fun k q ↦ B₃ (ρ k) q)`. -/
theorem pinvStep6_eq_conjTranspose_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {A₄ : Matrix (Fin m) (Fin n) 𝕜}
    (hU_agree : ∀ (k : Fin (luFactor rowNorm A₀).rankCount) (i : Fin n),
      luColOrderEmb rowNorm A₀ k < i →
      A₄ (luRowEmb rowNorm A₀ k) i = (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ k) i)
    (B₃ : Matrix (Fin m) (Fin p) 𝕜) :
    pinvStep6 (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀) A₄ B₃ =
      (luUpper rowNorm A₀)ᴴ * Matrix.of (fun k q ↦ B₃ (luRowEmb rowNorm A₀ k) q) := by
  ext i q
  rw [pinvStep6_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, luUpper_apply, mul_comm]
  congr 1
  split_ifs with heq hgt
  · simp
  · rw [hU_agree k i hgt]
  · simp

/-- **Complete six-step compact in-place scheme for $A_0^+ B$** (`compact.tex`, Section 1.1,
Steps 1–6): factors `A₀` via `luFactor rowNorm A₀` and executes `pinvStep1` through `pinvStep6`
to compute `A₀.pinv * B` in place. -/
@[nolint defsWithUnderscore]
noncomputable def compactPinvMul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) : Matrix (Fin n) (Fin p) 𝕜 :=
  let st := luFactor rowNorm A₀
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
  let A₁ := pinvStep2 st.mat st.rho γ.toEmbedding
  let step3 := pinvStep3 ρ γ.toEmbedding A₁ B₁
  let A₃ := pinvStep4 ρ γ step3.1
  let step5 := pinvStep5 ρ γ.toEmbedding A₃ step3.2
  pinvStep6 ρ γ step5.1 step5.2

/-- Definitional unfolding of `compactPinvMul`. -/
theorem compactPinvMul_def {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    compactPinvMul rowNorm A₀ B =
      let st := luFactor rowNorm A₀
      let ρ := luRowEmb rowNorm A₀
      let γ := luColOrderEmb rowNorm A₀
      let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
      let A₁ := pinvStep2 st.mat st.rho γ.toEmbedding
      let step3 := pinvStep3 ρ γ.toEmbedding A₁ B₁
      let A₃ := pinvStep4 ρ γ step3.1
      let step5 := pinvStep5 ρ γ.toEmbedding A₃ step3.2
      pinvStep6 ρ γ step5.1 step5.2 := by rfl

/-- **Main End-to-End Correctness Theorem (`compact.tex`, Section 1.1)**: for any
`A₀ : Matrix (Fin m) (Fin n) 𝕜` (including rank-deficient and zero matrices) and any
`B : Matrix (Fin m) (Fin p) 𝕜` over `[RCLike 𝕜]`, the six-step compact in-place procedure
`compactPinvMul rowNorm A₀ B` equals `A₀.pinv * B`. -/
theorem compactPinvMul_eq_pinv_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    compactPinvMul rowNorm A₀ B = A₀.pinv * B := by
  let st := luFactor rowNorm A₀
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let L := luLower rowNorm A₀
  let U := luUpper rowNorm A₀
  let P := st.rho.permMatrix 𝕜
  let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
  let A₁ := pinvStep2 st.mat st.rho γ.toEmbedding
  let step3 := pinvStep3 ρ γ.toEmbedding A₁ B₁
  let A₃ := pinvStep4 ρ γ step3.1
  let step5 := pinvStep5 ρ γ.toEmbedding A₃ step3.2
  have hU_step3 : ∀ (a : Fin st.rankCount) (c : Fin n),
      γ a < c → step3.1 (ρ a) c = st.mat (ρ a) c := by
    intro a c hc
    rw [pinvStep3_preserves_upper ρ γ.strictMono A₁ B₁ a hc]
    dsimp only [A₁]
    exact pinvStep2_preserves_upper rowNorm A₀ a hc
  have hU_step5 : ∀ (a : Fin st.rankCount) (c : Fin n),
      γ a < c → step5.1 (ρ a) c = st.mat (ρ a) c := by
    intro a c hc
    rw [pinvStep5_preserves_upper ρ γ.strictMono A₃ step3.2 a hc]
    dsimp only [A₃]
    rw [pinvStep4_preserves_upper ρ γ step3.1 a hc, hU_step3 a c hc]
  rw [compactPinvMul_def, pinvStep6_eq_conjTranspose_mul rowNorm A₀ hU_step5 step5.2,
    pinvStep5_apply_rho rowNorm A₀ B, luFactor_pinv_eq rowNorm A₀]
  simp only [Matrix.mul_assoc]

end Steps3To6

/-! ### 5. Complex Step 2 counterexample and intended-domain witness -/

section ComplexWitnesses

/-- Verbatim six-step scheme using `pinvStep2Verbatim` in Step 2 (for testing the complex
conjugation erratum in `(1.3)`). -/
@[nolint defsWithUnderscore]
noncomputable def verbatimCompactPinvMul {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) : Matrix (Fin n) (Fin p) 𝕜 :=
  let st := luFactor rowNorm A₀
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
  let A₁ := pinvStep2Verbatim st.mat st.rho γ.toEmbedding
  let step3 := pinvStep3 ρ γ.toEmbedding A₁ B₁
  let A₃ := pinvStep4 ρ γ step3.1
  let step5 := pinvStep5 ρ γ.toEmbedding A₃ step3.2
  pinvStep6 ρ γ step5.1 step5.2

private theorem verbatimCompactPinvMul_eq {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    let st := luFactor rowNorm A₀
    let L := luLower rowNorm A₀
    let U := luUpper rowNorm A₀
    let P := st.rho.permMatrix 𝕜
    verbatimCompactPinvMul rowNorm A₀ B =
      Uᴴ * (U * Uᴴ)⁻¹ * ((Lᴴ * L)ᵀ)⁻¹ * Lᴴ * P * B := by
  intro st L U P
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let B₁ := pinvStep1 st.mat st.rho γ.toEmbedding B
  let A₁ := pinvStep2Verbatim st.mat st.rho γ.toEmbedding
  let step3 := pinvStep3 ρ γ.toEmbedding A₁ B₁
  let A₃ := pinvStep4 ρ γ step3.1
  let step5 := pinvStep5 ρ γ.toEmbedding A₃ step3.2
  have hStep3_sub : Matrix.of (fun i q ↦ step3.2 (ρ i) q) =
      ((Lᴴ * L)ᵀ)⁻¹ * (Lᴴ * P * B) := by
    dsimp only [step3]
    rw [pinvStep3_def,
      hfs_eq_inv_mul ρ γ.toEmbedding (posDef_conjTranspose_luLower_mul_self rowNorm A₀).transpose
        (fun i j hij ↦ by
          rw [Matrix.transpose_apply]
          exact pinvStep2Verbatim_apply_lower rowNorm A₀ hij) B₁]
    congr 1; ext i q
    exact pinvStep1_apply_rho rowNorm A₀ B i q
  have hU_step3 : ∀ (a : Fin st.rankCount) (c : Fin n),
      γ a < c → step3.1 (ρ a) c = st.mat (ρ a) c := fun a c hc ↦
    (pinvStep3_preserves_upper ρ γ.strictMono A₁ B₁ a hc).trans
      (pinvStep2Verbatim_preserves_upper rowNorm A₀ a hc)
  have hStep5_sub : Matrix.of (fun i q ↦ step5.2 (ρ i) q) =
      (U * Uᴴ)⁻¹ * ((Lᴴ * L)ᵀ)⁻¹ * (Lᴴ * P * B) := by
    dsimp only [step5, U]
    rw [pinvStep5_def,
      hfs_eq_inv_mul ρ γ.toEmbedding (posDef_luUpper_mul_conjTranspose_self rowNorm A₀)
        (fun _ _ hij ↦ pinvStep4_apply_lower rowNorm A₀ hU_step3 hij) step3.2,
      hStep3_sub]
    simp only [Matrix.mul_assoc]
  have hU_step5 : ∀ (a : Fin st.rankCount) (c : Fin n),
      γ a < c → step5.1 (ρ a) c = st.mat (ρ a) c := fun a c hc ↦
    (pinvStep5_preserves_upper ρ γ.strictMono A₃ step3.2 a hc).trans
      ((pinvStep4_preserves_upper ρ γ step3.1 a hc).trans (hU_step3 a c hc))
  dsimp only [verbatimCompactPinvMul]
  rw [pinvStep6_eq_conjTranspose_mul rowNorm A₀ hU_step5 step5.2, hStep5_sub]
  dsimp only [U, L, P]
  simp only [Matrix.mul_assoc]

private lemma inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*}
    [Field 𝕜] {M R : Matrix n n 𝕜} (hMR : M * R = 1) : M⁻¹ = R := by
  have hdet : IsUnit M.det :=
    isUnit_iff_exists_inv.mpr ⟨R.det, by rw [← Matrix.det_mul, hMR, Matrix.det_one]⟩
  calc M⁻¹ = M⁻¹ * (M * R) := by rw [hMR, Matrix.mul_one]
    _ = (M⁻¹ * M) * R := (Matrix.mul_assoc _ _ _).symm
    _ = R := by rw [M.nonsing_inv_mul hdet, Matrix.one_mul]

/-- **Concrete `2 × 2` complex counterexample to verbatim Step 2 (`(1.3)`)**:
for `A₀ = [[1, 0], [i, 1]]` over `ℂ`, `L = [[1, 0], [i, 1]]` (or with swapped rows
`L = [[i, 0], [1, i]]`) has `(Lᴴ * L) 0 1 ≠ (Lᴴ * L) 1 0`. Verbatim Step 2 stores `(Lᴴ * L) 0 1`
in `(ρ 1, γ 0)`, causing `verbatimCompactPinvMul (supRowNorm 2 ℂ) A₀ 1` to have entry `(0, 1)`
equal to `-2i ≠ 0 = (A₀.pinv * 1) 0 1`. -/
theorem exists_complex_verbatim_step2_counterexample :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (h2 : (luFactor (supRowNorm 2 ℂ) A₀).rankCount = 2),
      ((luLower (supRowNorm 2 ℂ) A₀)ᴴ * luLower (supRowNorm 2 ℂ) A₀)
          ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
        ((luLower (supRowNorm 2 ℂ) A₀)ᴴ * luLower (supRowNorm 2 ℂ) A₀)
          ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      pinvStep2Verbatim (luFactor (supRowNorm 2 ℂ) A₀).mat (luFactor (supRowNorm 2 ℂ) A₀).rho
          (luColOrderEmb (supRowNorm 2 ℂ) A₀).toEmbedding
          (luRowEmb (supRowNorm 2 ℂ) A₀ ⟨1, by omega⟩)
          (luColOrderEmb (supRowNorm 2 ℂ) A₀ ⟨0, by omega⟩) ≠
        ((luLower (supRowNorm 2 ℂ) A₀)ᴴ * luLower (supRowNorm 2 ℂ) A₀)
          ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      verbatimCompactPinvMul (supRowNorm 2 ℂ) A₀ 1 ≠ A₀.pinv * 1 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then Complex.I
    else if i = 1 ∧ j = 1 then 1 else 0
  let rowNorm := supRowNorm 2 ℂ
  let A₀Inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -Complex.I
    else if i = 1 ∧ j = 1 then 1 else 0
  have hA0_inv : A₀ * A₀Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A₀, A₀Inv]
  have hA0_inv' : A₀Inv * A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A₀, A₀Inv]
  have hA0_unit : IsUnit A₀ := ⟨⟨A₀, A₀Inv, hA0_inv, hA0_inv'⟩, rfl⟩
  have hdetA0 : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA0_unit
  have hr : (luFactor rowNorm A₀).rankCount = 2 := by
    have hrank : A₀.rank = 2 := by
      simpa using Matrix.rank_mul_eq_right_of_isUnit_det A₀ (1 : Matrix (Fin 2) (Fin 2) ℂ) hdetA0
    rw [luFactor_rankCount_eq_rank, hrank]
  let i₀ : Fin (luFactor rowNorm A₀).rankCount := ⟨0, by omega⟩
  let i₁ : Fin (luFactor rowNorm A₀).rankCount := ⟨1, by omega⟩
  have hi01_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (by decide)
  have hi01_le : i₀ ≤ i₁ := le_of_lt hi01_lt
  have hi01 : i₀ ≠ i₁ := ne_of_lt hi01_lt
  have hi10 : i₁ ≠ i₀ := hi01.symm
  have hfin_cases : ∀ x : Fin (luFactor rowNorm A₀).rankCount, x = i₀ ∨ x = i₁ := by
    intro ⟨k, hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hr ▸ hk) with hk0 | rfl
    · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hk0))
    · exact Or.inr (Fin.ext rfl)
  have hγ_lt : luColOrderEmb rowNorm A₀ i₀ < luColOrderEmb rowNorm A₀ i₁ :=
    (luColOrderEmb rowNorm A₀).strictMono hi01_lt
  have hγ0 : luColOrderEmb rowNorm A₀ i₀ = 0 := by
    have h0 := (luColOrderEmb rowNorm A₀ i₀).2; have h1 := (luColOrderEmb rowNorm A₀ i₁).2
    have hlt : (luColOrderEmb rowNorm A₀ i₀).1 < (luColOrderEmb rowNorm A₀ i₁).1 := hγ_lt
    ext; dsimp; omega
  have hγ1 : luColOrderEmb rowNorm A₀ i₁ = 1 := by
    have h0 := (luColOrderEmb rowNorm A₀ i₀).2; have h1 := (luColOrderEmb rowNorm A₀ i₁).2
    have hlt : (luColOrderEmb rowNorm A₀ i₀).1 < (luColOrderEmb rowNorm A₀ i₁).1 := hγ_lt
    ext; dsimp; omega
  have hpinv01 : (A₀.pinv * (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
    have hpinv_eq : A₀.pinv = A₀Inv := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
      ⟨by simp [hA0_inv], by simp [hA0_inv'], by simp [hA0_inv], by simp [hA0_inv']⟩
    rw [hpinv_eq, Matrix.mul_one]; simp [A₀Inv]
  have hPA := permMatrix_mul_eq_luLower_mul_luUpper rowNorm A₀
  have hsum : ∀ (f : Fin (luFactor rowNorm A₀).rankCount → ℂ),
      (∑ k : Fin (luFactor rowNorm A₀).rankCount, f k) = f i₀ + f i₁ := by
    intro f; let e : Fin 2 ≃ Fin (luFactor rowNorm A₀).rankCount := finCongr hr.symm
    rw [← Equiv.sum_comp e f, Fin.sum_univ_two]; rfl
  have hU00 : luUpper rowNorm A₀ i₀ 0 = 1 := by simp [luUpper_apply, hγ0]
  have hU10 : luUpper rowNorm A₀ i₁ 0 = 0 := by simp [luUpper_apply, hγ1]
  have hU11 : luUpper rowNorm A₀ i₁ 1 = 1 := by simp [luUpper_apply, hγ1]
  have hL01 : luLower rowNorm A₀ 0 i₁ = 0 := by simp [luLower_apply, i₁]
  have hρ_cases : ((luFactor rowNorm A₀).rho 0 = 0 ∧ (luFactor rowNorm A₀).rho 1 = 1) ∨
      ((luFactor rowNorm A₀).rho 0 = 1 ∧ (luFactor rowNorm A₀).rho 1 = 0) := by
    have h0_lt := ((luFactor rowNorm A₀).rho 0).2; have h1_lt := ((luFactor rowNorm A₀).rho 1).2
    by_cases h0 : (luFactor rowNorm A₀).rho 0 = 0
    · by_cases h1 : (luFactor rowNorm A₀).rho 1 = 0
      · exact absurd ((luFactor rowNorm A₀).rho.injective (h0.trans h1.symm)) (by decide)
      · exact Or.inl ⟨h0, Fin.ext (by omega)⟩
    · by_cases h1 : (luFactor rowNorm A₀).rho 1 = 0
      · exact Or.inr ⟨Fin.ext (by omega), h1⟩
      · have h0' : (luFactor rowNorm A₀).rho 0 = 1 := Fin.ext (by omega)
        have h1' : (luFactor rowNorm A₀).rho 1 = 1 := Fin.ext (by omega)
        exact absurd ((luFactor rowNorm A₀).rho.injective (h0'.trans h1'.symm)) (by decide)
  refine ⟨A₀, hr, ?_⟩
  rcases hρ_cases with ⟨hρ0_eq, hρ1_eq⟩ | ⟨hρ0_eq, hρ1_eq⟩
  · have hPA00 := congrFun (congrFun hPA 0) 0; have hPA01 := congrFun (congrFun hPA 0) 1
    have hPA10 := congrFun (congrFun hPA 1) 0; have hPA11 := congrFun (congrFun hPA 1) 1
    rw [permMatrix_mul_apply, hρ0_eq] at hPA00 hPA01
    rw [permMatrix_mul_apply, hρ1_eq] at hPA10 hPA11
    simp only [Matrix.mul_apply, hsum, hU00, hU10, hU11, hL01,
      mul_one, mul_zero, add_zero, A₀] at hPA00 hPA01 hPA10 hPA11
    have hL00 : luLower rowNorm A₀ 0 i₀ = 1 := by simpa using hPA00.symm
    have hL10 : luLower rowNorm A₀ 1 i₀ = Complex.I := by simpa using hPA10.symm
    have hU01 : luUpper rowNorm A₀ i₀ 1 = 0 := by
      rw [hL00, one_mul] at hPA01; simpa using hPA01.symm
    have hL11 : luLower rowNorm A₀ 1 i₁ = 1 := by
      rw [hU01, mul_zero, zero_add] at hPA11; simpa using hPA11.symm
    have hLHL01 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₀ i₁ = -Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL01, hL10, hL11]; norm_num [Complex.conj_I]
    have hLHL10 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₁ i₀ = Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL01, hL10, hL11]; norm_num [Complex.conj_I]
    have hverb10 : pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding
        (luRowEmb rowNorm A₀ i₁) (luColOrderEmb rowNorm A₀ i₀) = -Complex.I := by
      rw [pinvStep2Verbatim_apply_lower rowNorm A₀ hi01_le, hLHL01]
    have hLHL00 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₀ i₀ = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL10]; norm_num [Complex.conj_I]
    have hLHL11 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₁ i₁ = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL01, hL11]; norm_num
    let invT : Matrix (Fin (luFactor rowNorm A₀).rankCount)
        (Fin (luFactor rowNorm A₀).rankCount) ℂ :=
      Matrix.of fun a b ↦
        if a = i₀ ∧ b = i₀ then 1 else if a = i₀ ∧ b = i₁ then -Complex.I
        else if a = i₁ ∧ b = i₀ then Complex.I else 2
    have hinvT00 : invT i₀ i₀ = 1 := by simp [invT]
    have hinvT01 : invT i₀ i₁ = -Complex.I := by simp [invT, hi10]
    have hinvT10 : invT i₁ i₀ = Complex.I := by simp [invT, hi10]
    have hinvT11 : invT i₁ i₁ = 2 := by simp [invT, hi10]
    have hLHL_T_inv : (((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀)ᵀ)⁻¹ = invT := by
      refine inv_eq_of_mul_eq_one ?_
      ext a b
      rw [Matrix.mul_apply, hsum, Matrix.transpose_apply, Matrix.transpose_apply]
      rcases hfin_cases a with rfl | rfl <;> rcases hfin_cases b with rfl | rfl
      · rw [hLHL00, hLHL10, hinvT00, hinvT10, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
      · rw [hLHL00, hLHL10, hinvT01, hinvT11, Matrix.one_apply_ne hi01]; ring
      · rw [hLHL01, hLHL11, hinvT00, hinvT10, Matrix.one_apply_ne hi10]; ring
      · rw [hLHL01, hLHL11, hinvT01, hinvT11, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
    have hUUH_inv : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ)⁻¹ = 1 := by
      refine inv_eq_of_mul_eq_one ?_
      rw [Matrix.mul_one]
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply]
      rcases hfin_cases a with rfl | rfl <;> rcases hfin_cases b with rfl | rfl
      · rw [hU00, hU01, Matrix.one_apply_eq]; norm_num
      · rw [hU00, hU01, hU10, hU11, Matrix.one_apply_ne hi01]; norm_num
      · rw [hU10, hU11, hU00, hU01, Matrix.one_apply_ne hi10]; norm_num
      · rw [hU10, hU11, Matrix.one_apply_eq]; norm_num
    have hP_id : (luFactor rowNorm A₀).rho = Equiv.refl (Fin 2) := by
      ext x; fin_cases x <;> simp [hρ0_eq, hρ1_eq]
    have hM01 : (invT * (luLower rowNorm A₀)ᴴ) i₀ 1 = -2 * Complex.I := by
      rw [Matrix.mul_apply, hsum, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        hinvT00, hinvT01, hL10, hL11]
      norm_num [Complex.conj_I]; ring
    have hM11 : (invT * (luLower rowNorm A₀)ᴴ) i₁ 1 = 3 := by
      rw [Matrix.mul_apply, hsum, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        hinvT10, hinvT11, hL10, hL11]
      norm_num [Complex.conj_I]
    have hverb01 : verbatimCompactPinvMul rowNorm A₀ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        -2 * Complex.I := by
      rw [verbatimCompactPinvMul_eq, hUUH_inv, hLHL_T_inv, hP_id, Matrix.permMatrix_refl,
        Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_apply, hsum,
        Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hU00, hU10, hM01, hM11]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hLHL01, hLHL10]; intro h; have him := congrArg Complex.im h; simp at him; linarith
    · rw [hverb10, hLHL10]; intro h; have him := congrArg Complex.im h; simp at him; linarith
    · intro heq; have h01 := congrFun (congrFun heq 0) 1
      rw [hverb01, hpinv01] at h01; have him := congrArg Complex.im h01; simp at him
  · have hPA00 := congrFun (congrFun hPA 0) 0; have hPA01 := congrFun (congrFun hPA 0) 1
    have hPA10 := congrFun (congrFun hPA 1) 0; have hPA11 := congrFun (congrFun hPA 1) 1
    rw [permMatrix_mul_apply, hρ0_eq] at hPA00 hPA01
    rw [permMatrix_mul_apply, hρ1_eq] at hPA10 hPA11
    simp only [Matrix.mul_apply, hsum, hU00, hU10, hU11, hL01,
      mul_one, mul_zero, add_zero] at hPA00 hPA01 hPA10 hPA11
    have hA0_10 : A₀ 1 0 = Complex.I := by simp [A₀]
    have hA0_11 : A₀ 1 1 = 1 := by simp [A₀]
    have hA0_00 : A₀ 0 0 = 1 := by simp [A₀]
    have hA0_01 : A₀ 0 1 = 0 := by simp [A₀]
    have hL00 : luLower rowNorm A₀ 0 i₀ = Complex.I := by rw [hA0_10] at hPA00; exact hPA00.symm
    have hL10 : luLower rowNorm A₀ 1 i₀ = 1 := by rw [hA0_00] at hPA10; exact hPA10.symm
    have hU01 : luUpper rowNorm A₀ i₀ 1 = -Complex.I := by
      rw [hL00, hA0_11] at hPA01
      calc luUpper rowNorm A₀ i₀ 1
          = -Complex.I * (Complex.I * luUpper rowNorm A₀ i₀ 1) := by
              simp [← mul_assoc, Complex.I_mul_I]
        _ = -Complex.I := by rw [← hPA01, mul_one]
    have hL11 : luLower rowNorm A₀ 1 i₁ = Complex.I := by
      rw [hL10, hU01, hA0_01, one_mul] at hPA11
      linear_combination -hPA11
    have hLHL01 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₀ i₁ = Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL01, hL10, hL11]; norm_num [Complex.conj_I]
    have hLHL10 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₁ i₀ = -Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL01, hL10, hL11]; norm_num [Complex.conj_I]
    have hverb10 : pinvStep2Verbatim (luFactor rowNorm A₀).mat (luFactor rowNorm A₀).rho
        (luColOrderEmb rowNorm A₀).toEmbedding
        (luRowEmb rowNorm A₀ i₁) (luColOrderEmb rowNorm A₀ i₀) = Complex.I := by
      rw [pinvStep2Verbatim_apply_lower rowNorm A₀ hi01_le, hLHL01]
    have hLHL00 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₀ i₀ = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL00, hL10]; norm_num [Complex.conj_I]
    have hLHL11 : ((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀) i₁ i₁ = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hL01, hL11]; norm_num [Complex.conj_I]
    let invM : Matrix (Fin (luFactor rowNorm A₀).rankCount)
        (Fin (luFactor rowNorm A₀).rankCount) ℂ :=
      Matrix.of fun a b ↦
        if a = i₀ ∧ b = i₀ then 1 else if a = i₀ ∧ b = i₁ then Complex.I
        else if a = i₁ ∧ b = i₀ then -Complex.I else 2
    have hinvM00 : invM i₀ i₀ = 1 := by simp [invM]
    have hinvM01 : invM i₀ i₁ = Complex.I := by simp [invM, hi10]
    have hinvM10 : invM i₁ i₀ = -Complex.I := by simp [invM, hi10]
    have hinvM11 : invM i₁ i₁ = 2 := by simp [invM, hi10]
    have hLHL_T_inv : (((luLower rowNorm A₀)ᴴ * luLower rowNorm A₀)ᵀ)⁻¹ = invM := by
      refine inv_eq_of_mul_eq_one ?_
      ext a b
      rw [Matrix.mul_apply, hsum, Matrix.transpose_apply, Matrix.transpose_apply]
      rcases hfin_cases a with rfl | rfl <;> rcases hfin_cases b with rfl | rfl
      · rw [hLHL00, hLHL10, hinvM00, hinvM10, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
      · rw [hLHL00, hLHL10, hinvM01, hinvM11, Matrix.one_apply_ne hi01]; ring
      · rw [hLHL01, hLHL11, hinvM00, hinvM10, Matrix.one_apply_ne hi10]; ring
      · rw [hLHL01, hLHL11, hinvM01, hinvM11, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
    have hUUH00 : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) i₀ i₀ = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hU00, hU01]
      norm_num [Complex.conj_I]
    have hUUH01 : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) i₀ i₁ = -Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hU00, hU01, hU10, hU11]
      norm_num
    have hUUH10 : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) i₁ i₀ = Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hU00, hU01, hU10, hU11]
      norm_num [Complex.conj_I]
    have hUUH11 : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) i₁ i₁ = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hU10, hU11]
      norm_num
    have hUUH_inv : (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ)⁻¹ = invM := by
      refine inv_eq_of_mul_eq_one ?_
      ext a b
      rw [Matrix.mul_apply, hsum]
      rcases hfin_cases a with rfl | rfl <;> rcases hfin_cases b with rfl | rfl
      · rw [hUUH00, hUUH01, hinvM00, hinvM10, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
      · rw [hUUH00, hUUH01, hinvM01, hinvM11, Matrix.one_apply_ne hi01]; ring
      · rw [hUUH10, hUUH11, hinvM00, hinvM10, Matrix.one_apply_ne hi10]; ring
      · rw [hUUH10, hUUH11, hinvM01, hinvM11, Matrix.one_apply_eq]
        ring_nf; rw [Complex.I_sq]; norm_num
    have hP_swap : (luFactor rowNorm A₀).rho = Equiv.swap 0 1 := by
      ext x; fin_cases x <;> simp [hρ0_eq, hρ1_eq]
    have hP01 : ((luFactor rowNorm A₀).rho.permMatrix ℂ) 0 1 = 1 := by
      rw [hP_swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; simp
    have hP11 : ((luFactor rowNorm A₀).rho.permMatrix ℂ) 1 1 = 0 := by
      rw [hP_swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; simp
    have hLP01 : ((luLower rowNorm A₀)ᴴ * (luFactor rowNorm A₀).rho.permMatrix ℂ) i₀ 1 =
        -Complex.I := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hL00, hL10, hP01, hP11]
      norm_num [Complex.conj_I]
    have hLP11 : ((luLower rowNorm A₀)ᴴ * (luFactor rowNorm A₀).rho.permMatrix ℂ) i₁ 1 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_apply, hL01, hL11, hP01, hP11]
      norm_num [Complex.conj_I]
    have hM1_01 : (invM * ((luLower rowNorm A₀)ᴴ * (luFactor rowNorm A₀).rho.permMatrix ℂ)) i₀ 1 =
        -Complex.I := by
      rw [Matrix.mul_apply, hsum, hinvM00, hinvM01, hLP01, hLP11]; ring
    have hM1_11 : (invM * ((luLower rowNorm A₀)ᴴ * (luFactor rowNorm A₀).rho.permMatrix ℂ)) i₁ 1 =
        -1 := by
      rw [Matrix.mul_apply, hsum, hinvM10, hinvM11, hLP01, hLP11]
      ring_nf; rw [Complex.I_sq]
    have hM2_01 : (invM * (invM * ((luLower rowNorm A₀)ᴴ *
        (luFactor rowNorm A₀).rho.permMatrix ℂ))) i₀ 1 = -2 * Complex.I := by
      rw [Matrix.mul_apply, hsum, hinvM00, hinvM01, hM1_01, hM1_11]; ring
    have hM2_11 : (invM * (invM * ((luLower rowNorm A₀)ᴴ *
        (luFactor rowNorm A₀).rho.permMatrix ℂ))) i₁ 1 = -3 := by
      rw [Matrix.mul_apply, hsum, hinvM10, hinvM11, hM1_01, hM1_11]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hverb01 : verbatimCompactPinvMul rowNorm A₀ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        -2 * Complex.I := by
      rw [verbatimCompactPinvMul_eq, hUUH_inv, hLHL_T_inv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_apply, hsum, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        hU00, hU10, hM2_01, hM2_11]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hLHL01, hLHL10]; intro h; have him := congrArg Complex.im h; simp at him; linarith
    · rw [hverb10, hLHL10]; intro h; have him := congrArg Complex.im h; simp at him; linarith
    · intro heq; have h01 := congrFun (congrFun heq 0) 1
      rw [hverb01, hpinv01] at h01; have him := congrArg Complex.im h01; simp at him

end ComplexWitnesses

end Papers.arxiv_2511_12855

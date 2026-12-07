module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08293.DifferentialPlucker

/-!
# Vertex Differential Operators and Differential Relative Plücker Relations

This module formalizes Corollary 3.4 (`lines 763–774`) of K. Aokage, E. Shinkawa, and
H.-F. Yamada, *"Skew Plücker Relations"*, SIGMA 21 (2025), 080 (`arXiv:2504.08293v2`):

- Single-row vertex differential operators $S_r(\tilde{\partial})$ (`sHookTildeDeriv`) and
  $S_r(-\tilde{\partial})$ (`sHookNegTildeDeriv`), defined via Newton's recurrences
  $r \, S_r(\pm \tilde{\partial}) = \pm \sum_{j = 1}^{r} \partial_{u_j}
  S_{r - j}(\pm \tilde{\partial})$ with $S_0(\pm \tilde{\partial}) = \mathrm{id}$.
- Action on Schur polynomials (`sHookTildeDeriv_schurPolyU` and `sHookNegTildeDeriv_schurPolyU`):
  $$S_r(\tilde{\partial}) S_L(u) = S_{L / H^{r-1}_0}(u), \qquad
    S_r(-\tilde{\partial}) S_L(u) = (-1)^r S_{L / H^0_{r-1}}(u)$$
  for $r \ge 1$ (and $S_L(u)$ for $r = 0$).
- **Corollary 3.4 (1)–(3)** (`lines 767–774`, `differentialRelativePlucker_1`, `_2`, `_3`):
  the three differential relative Plücker relations for $S_r(\pm \tilde{\partial})$, deduced
  from Proposition 3.3(2)–(4) (`xiHookSum_prop33_2`, `_3`, `_4`) and Proposition 3.1 / 3.2(4).
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open scoped BigOperators
open MvPolynomial

section Corollary34

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma eq_zero_of_two_mul_eq_zero {x : MvPolynomial ℕ R}
    (h : (2 : MvPolynomial ℕ R) * x = 0) : x = 0 := by
  have hinv := congrArg (algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * ·) h
  rw [mul_zero, ← mul_assoc,
    show algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * (2 : MvPolynomial ℕ R) = 1 by
      rw [← map_ofNat (algebraMap ℚ (MvPolynomial ℕ R)) 2, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one],
    one_mul] at hinv
  exact hinv

private lemma eq_zero_of_four_mul_eq_zero {x : MvPolynomial ℕ R}
    (h : (4 : MvPolynomial ℕ R) * x = 0) : x = 0 := by
  have hinv := congrArg (algebraMap ℚ (MvPolynomial ℕ R) (4⁻¹ : ℚ) * ·) h
  rw [mul_zero, ← mul_assoc,
    show algebraMap ℚ (MvPolynomial ℕ R) (4⁻¹ : ℚ) * (4 : MvPolynomial ℕ R) = 1 by
      rw [← map_ofNat (algebraMap ℚ (MvPolynomial ℕ R)) 4, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (4 : ℚ) ≠ 0), map_one],
    one_mul] at hinv
  exact hinv

/-- Fuel-indexed auxiliary definition for $S_r(\tilde{\partial})$. -/
noncomputable def sHookTildeDerivAux : ℕ → ℕ → (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
  | 0, _ => LinearMap.id
  | _ + 1, 0 => LinearMap.id
  | k + 1, r' + 1 =>
    algebraMap ℚ R (((r' + 1 : ℕ) : ℚ)⁻¹) •
      ∑ j ∈ Finset.Icc 1 (r' + 1),
        (pderiv j).toLinearMap.comp (sHookTildeDerivAux k (r' + 1 - j))

theorem sHookTildeDerivAux_eq {k₁ k₂ r : ℕ} (hk₁ : r ≤ k₁) (hk₂ : r ≤ k₂) :
    sHookTildeDerivAux R k₁ r = sHookTildeDerivAux R k₂ r := by
  induction r using Nat.strongRecOn generalizing k₁ k₂ with
  | ind r ih =>
    rcases r with _ | r'
    · cases k₁ <;> cases k₂ <;> rfl
    · rcases k₁ with _ | n; · omega
      rcases k₂ with _ | n'; · omega
      simp only [sHookTildeDerivAux]
      refine congrArg (algebraMap ℚ R (((r' + 1 : ℕ) : ℚ)⁻¹) • ·) ?_
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      exact congrArg ((pderiv j).toLinearMap.comp ·)
        (ih (r' + 1 - j) (by omega) (by omega) (by omega))

/-- Single-row vertex differential operator $S_r(\tilde{\partial})$ (`Section 2`, `line 189` and
`Corollary 3.4`, `lines 770–772`), defined via Newton's recurrence
$r \, S_r(\tilde{\partial}) = \sum_{j = 1}^{r} \partial_{u_j} S_{r - j}(\tilde{\partial})$ with
$S_0(\tilde{\partial}) = \mathrm{id}$. -/
noncomputable def sHookTildeDeriv (r : ℕ) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  sHookTildeDerivAux R r r

/-- Fuel-indexed auxiliary definition for $S_r(-\tilde{\partial})$. -/
noncomputable def sHookNegTildeDerivAux : ℕ → ℕ → (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)
  | 0, _ => LinearMap.id
  | _ + 1, 0 => LinearMap.id
  | k + 1, r' + 1 =>
    (-algebraMap ℚ R (((r' + 1 : ℕ) : ℚ)⁻¹)) •
      ∑ j ∈ Finset.Icc 1 (r' + 1),
        (pderiv j).toLinearMap.comp (sHookNegTildeDerivAux k (r' + 1 - j))

theorem sHookNegTildeDerivAux_eq {k₁ k₂ r : ℕ} (hk₁ : r ≤ k₁) (hk₂ : r ≤ k₂) :
    sHookNegTildeDerivAux R k₁ r = sHookNegTildeDerivAux R k₂ r := by
  induction r using Nat.strongRecOn generalizing k₁ k₂ with
  | ind r ih =>
    rcases r with _ | r'
    · cases k₁ <;> cases k₂ <;> rfl
    · rcases k₁ with _ | n; · omega
      rcases k₂ with _ | n'; · omega
      simp only [sHookNegTildeDerivAux]
      refine congrArg ((-algebraMap ℚ R (((r' + 1 : ℕ) : ℚ)⁻¹)) • ·) ?_
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      exact congrArg ((pderiv j).toLinearMap.comp ·)
        (ih (r' + 1 - j) (by omega) (by omega) (by omega))

/-- Signed single-row vertex differential operator $S_r(-\tilde{\partial})$ (`Corollary 3.4`,
`lines 771–772`), defined via
$r \, S_r(-\tilde{\partial}) = -\sum_{j = 1}^{r} \partial_{u_j} S_{r - j}(-\tilde{\partial})$
with $S_0(-\tilde{\partial}) = \mathrm{id}$. -/
noncomputable def sHookNegTildeDeriv (r : ℕ) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  sHookNegTildeDerivAux R r r

theorem sHookTildeDeriv_zero : sHookTildeDeriv R 0 = LinearMap.id := rfl

theorem sHookTildeDeriv_succ (r : ℕ) :
    sHookTildeDeriv R (r + 1) =
      algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) •
        ∑ j ∈ Finset.Icc 1 (r + 1),
          (pderiv j).toLinearMap.comp (sHookTildeDeriv R (r + 1 - j)) := by
  simp only [sHookTildeDeriv, sHookTildeDerivAux]
  refine congrArg (algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  exact congrArg ((pderiv j).toLinearMap.comp ·) (sHookTildeDerivAux_eq R (by omega) le_rfl)

theorem sHookNegTildeDeriv_zero : sHookNegTildeDeriv R 0 = LinearMap.id := rfl

theorem sHookNegTildeDeriv_succ (r : ℕ) :
    sHookNegTildeDeriv R (r + 1) =
      (-algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹)) •
        ∑ j ∈ Finset.Icc 1 (r + 1),
          (pderiv j).toLinearMap.comp (sHookNegTildeDeriv R (r + 1 - j)) := by
  simp only [sHookNegTildeDeriv, sHookNegTildeDerivAux]
  refine congrArg ((-algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹)) • ·) ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  exact congrArg ((pderiv j).toLinearMap.comp ·) (sHookNegTildeDerivAux_eq R (by omega) le_rfl)

/-- Column sequence for `S_{L / H^{c-1}_0}(u)` (including `c = 0` for `S_L(u)`). -/
def rowHookCol (N' c : ℕ) : Fin (N' + 1) → ℕ :=
  fun j ↦ if (j : ℕ) < N' then (j : ℕ) else N' + c

theorem skewSchurPolyU_rowHookCol {N' : ℕ} (L : Fin (N' + 1) → ℕ) (c : ℕ) :
    skewSchurPolyU R L (rowHookCol N' c) =
      if c = 0 then schurPolyU R L else skewSchurHookU R L c 0 := by
  rcases c with _ | c'
  · simp only [↓reduceIte]
    rw [schurPolyU_eq_skewSchurPolyU_hookColSeq]
    congr 1; funext j
    have hj : (j : ℕ) ≤ N' := Nat.lt_succ_iff.mp j.isLt
    simp only [rowHookCol, hookColSeq_zero_left]
    split_ifs <;> omega
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, skewSchurHookU_def,
      seqSkewHook_eq_seqSkewDet_hookColSeq (uHomPoly R) L (Or.inr (Nat.zero_lt_succ _)),
      skewSchurPolyU_def]
    congr 1; funext j
    have hj : (j : ℕ) ≤ N' := Nat.lt_succ_iff.mp j.isLt
    simp only [rowHookCol, hookColSeq_apply, ite_eq_right (by omega : c' + 1 ≠ 0), Nat.sub_zero]
    split_ifs <;> omega

/-- Two-row column sequence `(0, ..., N'-b-1, N'-b+1, ..., N'-1, N' + min a c, N' + max a c)`. -/
def twoRowHookCol (N' a c b : ℕ) : Fin (N' + 1) → ℕ :=
  fun j ↦
    if (j : ℕ) < N' - b then (j : ℕ)
    else if (j : ℕ) < N' - 1 then (j : ℕ) + 1
    else if (j : ℕ) = N' - 1 then N' + min a c
    else N' + max a c

theorem twoRowHookCol_symm (N' a c b : ℕ) :
    twoRowHookCol N' a c b = twoRowHookCol N' c a b := by
  ext j; simp only [twoRowHookCol, Nat.min_comm, Nat.max_comm]

theorem skewSchurPolyU_comp_cycleIcc {N' : ℕ} (L f : Fin (N' + 1) → ℕ)
    {q p : Fin (N' + 1)} (hqp : q ≤ p) :
    skewSchurPolyU R L (f ∘ Fin.cycleIcc q p) =
      (-1 : MvPolynomial ℕ R) ^ ((p : ℕ) - (q : ℕ)) * skewSchurPolyU R L f := by
  have hperm := seqSkewDet_comp_perm_both (uHomPoly R) L f (Equiv.refl _) (Fin.cycleIcc q p)
  simp only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl,
    Fin.sign_cycleIcc_of_le hqp, Units.val_one, Units.val_pow_eq_pow_val,
    Units.val_neg, Int.cast_one, Int.cast_pow, Int.cast_neg, one_mul] at hperm
  exact hperm

theorem update_rowHookCol_comp_cycleIcc {N' c j : ℕ} (t : Fin N') (htj : N' ≤ (t : ℕ) + j)
    (_ : j - (N' - (t : ℕ)) ≠ c) :
    let b := N' - (t : ℕ)
    let a := j - b
    let p : Fin (N' + 1) :=
      ⟨if a < c then N' - 1 else N', by split_ifs <;> omega⟩
    have _htp : t.castSucc ≤ p := by
      simp only [Fin.le_def, Fin.val_castSucc, p]; split_ifs <;> omega
    (Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)) ∘
        Fin.cycleIcc t.castSucc p =
      twoRowHookCol N' a c b := by
  intro b a p htp
  ext u
  have hu_le : (u : ℕ) ≤ N' := Nat.lt_succ_iff.mp u.isLt
  have htN : (t : ℕ) < N' := t.isLt
  have fin_ne_of_val_ne : ∀ {x y : Fin (N' + 1)}, (x : ℕ) ≠ (y : ℕ) → x ≠ y :=
    fun h hxy ↦ h (congrArg Fin.val hxy)
  simp only [Function.comp_apply]
  rcases lt_trichotomy u t.castSucc with hlt_t | rfl | hgt_t
  · rw [Fin.cycleIcc_of_lt hlt_t, Function.update_of_ne (Fin.ne_of_lt hlt_t)]
    simp only [twoRowHookCol, rowHookCol, Fin.lt_def, Fin.val_castSucc] at hlt_t ⊢
    split_ifs <;> omega
  · by_cases hlast : t.castSucc = p
    · rw [hlast, Fin.cycleIcc_of_last le_rfl, Function.update_self]
      have hv : (t : ℕ) = (p : ℕ) := congrArg Fin.val hlast
      simp only [twoRowHookCol, rowHookCol, p, a, b] at hv ⊢
      split_ifs at hv ⊢ <;> omega
    · have hlt_p : t.castSucc < p := lt_of_le_of_ne htp hlast
      have ht1 : ((t.castSucc + 1 : Fin (N' + 1)) : ℕ) = (t : ℕ) + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le hlt_p (Fin.le_last p))
      rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_p,
        Function.update_of_ne
          (fin_ne_of_val_ne (by rw [ht1]; simp only [Fin.val_castSucc]; omega))]
      simp only [twoRowHookCol, rowHookCol, Fin.lt_def] at hlt_p ⊢
      rw [ht1]
      simp only [Fin.val_castSucc, p, a, b] at hlt_p ⊢
      split_ifs at hlt_p ⊢ <;> omega
  · rcases lt_trichotomy u p with hlt_p | rfl | hgt_p
    · have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le hlt_p (Fin.le_last p))
      have hne_u : u + 1 ≠ t.castSucc := by
        intro h; have := congrArg Fin.val h; rw [hu1] at this
        simp only [Fin.val_castSucc] at this; omega
      rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt_t) hlt_p,
        Function.update_of_ne hne_u]
      simp only [twoRowHookCol, rowHookCol, Fin.lt_def] at hgt_t hlt_p ⊢
      rw [hu1]
      simp only [Fin.val_castSucc, p, a, b] at hgt_t hlt_p ⊢
      split_ifs at hgt_t hlt_p ⊢ <;> omega
    · rw [Fin.cycleIcc_of_last htp, Function.update_self]
      simp only [twoRowHookCol, rowHookCol, Fin.lt_def] at hgt_t ⊢
      simp only [Fin.val_castSucc, p, a, b] at hgt_t ⊢
      split_ifs at hgt_t ⊢ <;> omega
    · rw [Fin.cycleIcc_of_gt hgt_p, Function.update_of_ne (Fin.ne_of_gt hgt_t)]
      simp only [twoRowHookCol, rowHookCol, Fin.lt_def] at hgt_t hgt_p ⊢
      simp only [Fin.val_castSucc, p, a, b] at hgt_t hgt_p ⊢
      split_ifs at hgt_t hgt_p ⊢ <;> omega

private theorem eq_neg_one_pow_mul_of_eq {α : Type*} [CommRing α] (k : ℕ) {x y : α}
    (h : y = (-1 : α) ^ k * x) : x = (-1 : α) ^ k * y := by
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

theorem pderiv_skewSchurPolyU_rowHookCol {N' c j : ℕ} (hj : 1 ≤ j) (L : Fin (N' + 1) → ℕ) :
    pderiv j (skewSchurPolyU R L (rowHookCol N' c)) =
      skewSchurPolyU R L (rowHookCol N' (c + j)) +
        ∑ b ∈ Finset.Icc 1 (min N' j),
          if j - b = c then 0
          else (-1 : MvPolynomial ℕ R) ^ (b - if j - b < c then 1 else 0) *
            skewSchurPolyU R L (twoRowHookCol N' (j - b) c b) := by
  rw [pderiv_skewSchurPolyU R hj, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · congr 1; ext i
    simp only [rowHookCol, Function.update_apply, Fin.last, Fin.ext_iff]
    split_ifs with h1 h2 <;> omega
  · have hzero_of_lt : ∀ t : Fin N', (t : ℕ) + j < N' →
        skewSchurPolyU R L
          (Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)) = 0 := by
      intro t hlt
      have heq_col :
          Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)
            ⟨(t : ℕ) + j, by omega⟩ =
          Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)
            t.castSucc := by
        rw [Function.update_self, Function.update_of_ne]
        · simp [rowHookCol, hlt]
        · intro hval; have := congrArg Fin.val hval; dsimp at this; omega
      rw [skewSchurPolyU_eq_det]
      exact Matrix.det_zero_of_column_eq (i := ⟨(t : ℕ) + j, by omega⟩) (j := t.castSucc)
        (fun hval ↦ by have := congrArg Fin.val hval; dsimp at this; omega)
        (fun i ↦ by simp [Matrix.of_apply, heq_col])
    have hzero_of_eq : ∀ t : Fin N', N' ≤ (t : ℕ) + j → j - (N' - (t : ℕ)) = c →
        skewSchurPolyU R L
          (Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)) = 0 := by
      intro t hge heqc
      have heq_col :
          Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)
            (Fin.last N') =
          Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)
            t.castSucc := by
        rw [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last t).symm]
        simp only [rowHookCol, Fin.val_last, lt_self_iff_false, ↓reduceIte,
          Fin.val_castSucc, t.isLt]
        omega
      rw [skewSchurPolyU_eq_det]
      exact Matrix.det_zero_of_column_eq (i := Fin.last N') (j := t.castSucc)
        (Fin.castSucc_ne_last t).symm (fun i ↦ by simp [Matrix.of_apply, heq_col])
    refine Finset.sum_bij_ne_zero
      (fun t _ _ ↦ N' - (t : ℕ)) ?_ ?_ ?_ ?_
    · intro t _ hnz
      have hge : N' ≤ (t : ℕ) + j := by
        by_contra hlt; push Not at hlt; exact hnz (hzero_of_lt t hlt)
      simp only [Finset.mem_Icc]; omega
    · intro t₁ _ _ t₂ _ _ heq
      ext; omega
    · intro b hb hnz
      simp only [Finset.mem_Icc] at hb
      let t : Fin N' := ⟨N' - b, by omega⟩
      have htb : N' - (t : ℕ) = b := by dsimp [t]; omega
      refine ⟨t, Finset.mem_univ t, ?_, htb⟩
      intro h0
      have hne_c : j - b ≠ c := by
        intro heqc; rw [ite_eq_left heqc] at hnz; exact hnz rfl
      rw [ite_eq_right hne_c] at hnz
      have htj : N' ≤ (t : ℕ) + j := by dsimp [t]; omega
      let a := j - (N' - (t : ℕ))
      let p : Fin (N' + 1) := ⟨if a < c then N' - 1 else N', by split_ifs <;> omega⟩
      have htp : t.castSucc ≤ p := by
        simp only [Fin.le_def, Fin.val_castSucc, p]; split_ifs <;> omega
      have hcyc := skewSchurPolyU_comp_cycleIcc R L
        (Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)) htp
      rw [update_rowHookCol_comp_cycleIcc t htj (by omega), h0, mul_zero, htb] at hcyc
      rw [hcyc, mul_zero] at hnz
      exact hnz rfl
    · intro t _ hnz
      have hge : N' ≤ (t : ℕ) + j := by
        by_contra hlt; push Not at hlt; exact hnz (hzero_of_lt t hlt)
      have hne_c : j - (N' - (t : ℕ)) ≠ c := fun heqc ↦ hnz (hzero_of_eq t hge heqc)
      rw [ite_eq_right hne_c]
      let a := j - (N' - (t : ℕ))
      let p : Fin (N' + 1) := ⟨if a < c then N' - 1 else N', by split_ifs <;> omega⟩
      have htp : t.castSucc ≤ p := by
        simp only [Fin.le_def, Fin.val_castSucc, p]; split_ifs <;> omega
      have hcyc := skewSchurPolyU_comp_cycleIcc R L
        (Function.update (rowHookCol N' c) t.castSucc (rowHookCol N' c t.castSucc + j)) htp
      rw [update_rowHookCol_comp_cycleIcc t hge hne_c] at hcyc
      have hexp : (p : ℕ) - (t.castSucc : ℕ) =
          N' - (t : ℕ) - if j - (N' - (t : ℕ)) < c then 1 else 0 := by
        simp only [Fin.val_castSucc, p, a]; split_ifs <;> omega
      rw [hexp] at hcyc
      exact eq_neg_one_pow_mul_of_eq
        (N' - (t : ℕ) - if j - (N' - (t : ℕ)) < c then 1 else 0) hcyc

/-- Single-row vertex operator action (`Corollary 3.4`, `lines 770–771`): for any $N \ge 1$,
$L : \mathrm{Fin} N \to \mathbb{N}$, and $r \ge 0$,
$$S_r(\tilde{\partial}) S_L(u) = \begin{cases} S_L(u) & \text{if } r = 0, \\
S_{L / H^{r-1}_0}(u) & \text{if } r \ge 1. \end{cases}$$ -/
theorem sHookTildeDeriv_schurPolyU {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℕ) (r : ℕ) :
    sHookTildeDeriv R r (schurPolyU R L) =
      if r = 0 then schurPolyU R L else skewSchurHookU R L r 0 := by
  rcases N with _ | N'; · omega
  have hrow : ∀ m : ℕ, sHookTildeDeriv R m (schurPolyU R L) =
      skewSchurPolyU R L (rowHookCol N' m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | r'
      · rw [sHookTildeDeriv_zero, LinearMap.id_apply, skewSchurPolyU_rowHookCol, ite_eq_left rfl]
      · rw [sHookTildeDeriv_succ, LinearMap.smul_apply, LinearMap.sum_apply]
        have hrew : ∀ j ∈ Finset.Icc 1 (r' + 1),
            ((pderiv j).toLinearMap.comp (sHookTildeDeriv R (r' + 1 - j))) (schurPolyU R L) =
              pderiv j (skewSchurPolyU R L (rowHookCol N' (r' + 1 - j))) := by
          intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          simp only [LinearMap.comp_apply, Derivation.coeFn_coe, ih (r' + 1 - j) (by omega)]
        rw [Finset.sum_congr rfl hrew]
        have hstep : ∑ j ∈ Finset.Icc 1 (r' + 1),
            pderiv j (skewSchurPolyU R L (rowHookCol N' (r' + 1 - j))) =
              ((r' + 1 : ℕ) : MvPolynomial ℕ R) * skewSchurPolyU R L (rowHookCol N' (r' + 1)) := by
          have hterms : ∀ j ∈ Finset.Icc 1 (r' + 1),
              pderiv j (skewSchurPolyU R L (rowHookCol N' (r' + 1 - j))) =
                skewSchurPolyU R L (rowHookCol N' (r' + 1)) +
                  ∑ b ∈ Finset.Icc 1 (min N' j),
                    if j - b = r' + 1 - j then 0
                    else (-1 : MvPolynomial ℕ R) ^ (b - if j - b < r' + 1 - j then 1 else 0) *
                      skewSchurPolyU R L (twoRowHookCol N' (j - b) (r' + 1 - j) b) := by
            intro j hj
            have hj' := Finset.mem_Icc.mp hj
            rw [pderiv_skewSchurPolyU_rowHookCol R hj'.1 L,
              show r' + 1 - j + j = r' + 1 by omega]
          rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, Finset.sum_const,
            Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
          suffices hcancel : ∑ j ∈ Finset.Icc 1 (r' + 1),
              ∑ b ∈ Finset.Icc 1 (min N' j),
                (if j - b = r' + 1 - j then 0
                else (-1 : MvPolynomial ℕ R) ^ (b - if j - b < r' + 1 - j then 1 else 0) *
                  skewSchurPolyU R L (twoRowHookCol N' (j - b) (r' + 1 - j) b)) = 0 by
            rw [hcancel, add_zero]
          let S0 := (Finset.Icc 1 (r' + 1)).sigma (fun j ↦ Finset.Icc 1 (min N' j))
          let S := S0.filter (fun p ↦ p.1 - p.2 ≠ r' + 1 - p.1)
          have hsig :
              (∑ j ∈ Finset.Icc 1 (r' + 1),
                ∑ b ∈ Finset.Icc 1 (min N' j),
                  (if j - b = r' + 1 - j then 0
                  else (-1 : MvPolynomial ℕ R) ^ (b - if j - b < r' + 1 - j then 1 else 0) *
                    skewSchurPolyU R L (twoRowHookCol N' (j - b) (r' + 1 - j) b))) =
              ∑ p ∈ S0,
                (if p.1 - p.2 = r' + 1 - p.1 then 0
                else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                  skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2)) :=
            Finset.sum_sigma' _ _ _
          have hfilt :
              (∑ p ∈ S,
                (if p.1 - p.2 = r' + 1 - p.1 then 0
                else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                  skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2))) =
              ∑ p ∈ S0,
                (if p.1 - p.2 = r' + 1 - p.1 then 0
                else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                  skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2)) :=
            Finset.sum_filter_of_ne fun p _ hnz ↦ by
              by_contra heq; rw [ite_eq_left heq] at hnz; exact hnz rfl
          rw [hsig, ← hfilt]
          let inv : (j : ℕ) × ℕ → (j : ℕ) × ℕ := fun p ↦ ⟨r' + 1 - p.1 + p.2, p.2⟩
          have hmem : ∀ p ∈ S, inv p ∈ S := fun p hp ↦ by
            simp only [S, S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
            rcases hp with ⟨⟨⟨hj1, hj2⟩, ⟨hb1, hb2⟩⟩, hne⟩
            have hbN : p.2 ≤ N' := le_trans hb2 (min_le_left _ _)
            have hbj : p.2 ≤ p.1 := le_trans hb2 (min_le_right _ _)
            dsimp [inv]
            refine ⟨⟨⟨by omega, by omega⟩, ⟨hb1, le_min hbN (by omega)⟩⟩, by omega⟩
          have hinv : ∀ p ∈ S, inv (inv p) = p := fun p hp ↦ by
            rcases p with ⟨j, b⟩
            simp only [S, S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
            rcases hp with ⟨⟨⟨_, hj2⟩, ⟨_, hb2⟩⟩, _⟩
            have hbj : b ≤ j := le_trans hb2 (min_le_right _ _)
            dsimp [inv]; congr 1; omega
          have hpair : ∀ p ∈ S,
              (if p.1 - p.2 = r' + 1 - p.1 then 0
              else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2)) +
              (if (inv p).1 - (inv p).2 = r' + 1 - (inv p).1 then 0
              else (-1 : MvPolynomial ℕ R) ^
                  ((inv p).2 - if (inv p).1 - (inv p).2 < r' + 1 - (inv p).1 then 1 else 0) *
                skewSchurPolyU R L
                  (twoRowHookCol N' ((inv p).1 - (inv p).2)
                    (r' + 1 - (inv p).1) (inv p).2)) = 0 := by
            intro p hp
            simp only [S, S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
            rcases hp with ⟨⟨⟨_, hj2⟩, ⟨hb1, hb2⟩⟩, hne⟩
            have hbj : p.2 ≤ p.1 := le_trans hb2 (min_le_right _ _)
            dsimp [inv]
            have hne' : r' + 1 - p.1 + p.2 - p.2 ≠ r' + 1 - (r' + 1 - p.1 + p.2) := by omega
            rw [ite_eq_right hne, ite_eq_right hne',
              show r' + 1 - p.1 + p.2 - p.2 = r' + 1 - p.1 by omega,
              show r' + 1 - (r' + 1 - p.1 + p.2) = p.1 - p.2 by omega,
              twoRowHookCol_symm N' (r' + 1 - p.1) (p.1 - p.2) p.2,
              ← add_mul]
            by_cases hlt : p.1 - p.2 < r' + 1 - p.1
            · rw [ite_eq_left hlt,
                ite_eq_right (by omega : ¬ r' + 1 - p.1 < p.1 - p.2), Nat.sub_zero]
              rcases h : p.snd with _ | b'
              · omega
              · simp [pow_succ]
            · rw [ite_eq_right hlt, ite_eq_left (by omega : r' + 1 - p.1 < p.1 - p.2), Nat.sub_zero]
              rcases h : p.snd with _ | b'
              · omega
              · simp [pow_succ]
          have hsum_inv : ∑ p ∈ S,
              (if (inv p).1 - (inv p).2 = r' + 1 - (inv p).1 then 0
              else (-1 : MvPolynomial ℕ R) ^
                  ((inv p).2 - if (inv p).1 - (inv p).2 < r' + 1 - (inv p).1 then 1 else 0) *
                skewSchurPolyU R L
                  (twoRowHookCol N' ((inv p).1 - (inv p).2) (r' + 1 - (inv p).1) (inv p).2)) =
            ∑ p ∈ S,
              (if p.1 - p.2 = r' + 1 - p.1 then 0
              else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2)) :=
            Finset.sum_bij (fun p _ ↦ inv p) hmem
              (fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [← hinv p₁ hp₁, ← hinv p₂ hp₂, heq])
              (fun q hq ↦ ⟨inv q, hmem q hq, hinv q hq⟩)
              (fun _ _ ↦ rfl)
          have h2 : (2 : MvPolynomial ℕ R) * ∑ p ∈ S,
              (if p.1 - p.2 = r' + 1 - p.1 then 0
              else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2)) = 0 := by
            have hsum_inv' :
                (∑ p ∈ S,
                  (if p.1 - p.2 = r' + 1 - p.1 then 0
                  else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                    skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2))) +
                (∑ p ∈ S,
                  (if p.1 - p.2 = r' + 1 - p.1 then 0
                  else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                    skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2))) =
                (∑ p ∈ S,
                  (if p.1 - p.2 = r' + 1 - p.1 then 0
                  else (-1 : MvPolynomial ℕ R) ^ (p.2 - if p.1 - p.2 < r' + 1 - p.1 then 1 else 0) *
                    skewSchurPolyU R L (twoRowHookCol N' (p.1 - p.2) (r' + 1 - p.1) p.2))) +
                (∑ p ∈ S,
                  (if (inv p).1 - (inv p).2 = r' + 1 - (inv p).1 then 0
                  else (-1 : MvPolynomial ℕ R) ^
                      ((inv p).2 - if (inv p).1 - (inv p).2 < r' + 1 - (inv p).1 then 1 else 0) *
                    skewSchurPolyU R L
                      (twoRowHookCol N' ((inv p).1 - (inv p).2)
                        (r' + 1 - (inv p).1) (inv p).2))) := by
              rw [hsum_inv]
            rw [two_mul, hsum_inv', ← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero hpair
          have hinv2 := congrArg (algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * ·) h2
          rw [mul_zero, ← mul_assoc,
            show algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * (2 : MvPolynomial ℕ R) = 1 by
              rw [← map_ofNat (algebraMap ℚ (MvPolynomial ℕ R)) 2, ← map_mul,
                inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one],
            one_mul] at hinv2
          exact hinv2
        rw [hstep, Algebra.smul_def, ← mul_assoc,
          ← map_natCast (algebraMap ℚ (MvPolynomial ℕ R)),
          IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R),
          ← map_mul (algebraMap R (MvPolynomial ℕ R)),
          ← map_mul (algebraMap ℚ R),
          inv_mul_cancel₀ (by positivity : ((r' + 1 : ℕ) : ℚ) ≠ 0),
          map_one, map_one, one_mul]
  rw [hrow r, skewSchurPolyU_rowHookCol]

/-- Column sequence with single missing entry `N' + 1 - d` in `{0, ..., N' + 1}`
(for `0 ≤ d ≤ N' + 1`). -/
def colHookCol (N' d : ℕ) : Fin (N' + 1) → ℕ :=
  fun j ↦ if (j : ℕ) < N' + 1 - d then (j : ℕ) else (j : ℕ) + 1

theorem skewSchurPolyU_colHookCol {N' : ℕ} (L : Fin (N' + 1) → ℕ) {d : ℕ} (hd : d ≤ N' + 1) :
    skewSchurPolyU R L (colHookCol N' d) =
      if d = 0 then schurPolyU R L else skewSchurHookU R L 1 (d - 1) := by
  rcases d with _ | d'
  · rw [ite_eq_left rfl, schurPolyU_eq_skewSchurPolyU_hookColSeq]
    congr 1; funext j; simp [colHookCol, j.isLt]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel, skewSchurHookU_def,
      seqSkewHook_eq_seqSkewDet_hookColSeq (uHomPoly R) L (Or.inr (by omega)), skewSchurPolyU_def]
    congr 1; funext j
    obtain ⟨k, hk⟩ := j
    have hd' : d' ≤ N' := by omega
    have hsub1 : N' + 1 - (d' + 1) = N' - d' := by omega
    have hsub2 : N' + 1 - 1 - d' = N' - d' := by omega
    simp only [colHookCol, hookColSeq_apply, one_ne_zero, ↓reduceIte, hsub1, hsub2]
    split_ifs <;> omega

/-- Column sequence of length `N' + 1` missing `N' + 1 - b` and `N' + 1 - d` (`0 ≤ b ≠ d ≤ N' + 1`)
with `(N' + 1) + a` at the end. -/
def twoGapHookCol (N' b d a : ℕ) : Fin (N' + 1) → ℕ :=
  let lo := N' + 1 - max b d
  let hi := N' + 1 - min b d
  fun j ↦
    if (j : ℕ) < lo then (j : ℕ)
    else if (j : ℕ) + 1 < hi then (j : ℕ) + 1
    else if (j : ℕ) < N' then (j : ℕ) + 2
    else (N' + 1) + a

theorem twoGapHookCol_symm (N' b d a : ℕ) :
    twoGapHookCol N' b d a = twoGapHookCol N' d b a := by
  ext j; simp only [twoGapHookCol, Nat.max_comm, Nat.min_comm]

theorem update_colHookCol_fill_gap {N' d j : ℕ} (hj : 1 ≤ j) (hdj : d + j ≤ N' + 1) :
    let q : Fin (N' + 1) := ⟨N' + 1 - (d + j), by omega⟩
    let p : Fin (N' + 1) := ⟨N' - d, by omega⟩
    (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) ∘ Fin.cycleIcc q p =
      colHookCol N' (d + j) := by
  intro q p
  have hqp : q ≤ p := by simp only [Fin.le_def, q, p]; omega
  ext u
  have hu_le : (u : ℕ) ≤ N' := Nat.lt_succ_iff.mp u.isLt
  simp only [Function.comp_apply]
  rcases lt_trichotomy u q with hlt_q | rfl | hgt_q
  · rw [Fin.cycleIcc_of_lt hlt_q, Function.update_of_ne (Fin.ne_of_lt hlt_q)]
    simp only [colHookCol, Fin.lt_def, q] at hlt_q ⊢; split_ifs <;> omega
  · by_cases hqp_eq : q = p
    · rw [← hqp_eq, Fin.cycleIcc_of_last le_rfl, Function.update_self]
      have hv : (q : ℕ) = (p : ℕ) := congrArg Fin.val hqp_eq
      simp only [colHookCol, q, p] at hv ⊢; split_ifs <;> omega
    · have hlt_p : q < p := lt_of_le_of_ne hqp hqp_eq
      have hq1 : ((q + 1 : Fin (N' + 1)) : ℕ) = (q : ℕ) + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le hlt_p (Fin.le_last p))
      rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_p,
        Function.update_of_ne
          (by intro h; have := congrArg Fin.val h; rw [hq1] at this; omega)]
      simp only [colHookCol, hq1, Fin.lt_def, q, p] at hlt_p ⊢; split_ifs <;> omega
  · rcases lt_trichotomy u p with hlt_p | rfl | hgt_p
    · have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le hlt_p (Fin.le_last p))
      rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt_q) hlt_p,
        Function.update_of_ne
          (by intro h; have := congrArg Fin.val h; rw [hu1] at this; omega)]
      simp only [colHookCol, hu1, Fin.lt_def, q, p] at hgt_q hlt_p ⊢; split_ifs <;> omega
    · rw [Fin.cycleIcc_of_last hqp, Function.update_self]
      simp only [colHookCol, Fin.lt_def, q, p] at hgt_q ⊢; split_ifs <;> omega
    · rw [Fin.cycleIcc_of_gt hgt_p, Function.update_of_ne (Fin.ne_of_gt hgt_q)]
      simp only [colHookCol, Fin.lt_def, q, p] at hgt_q hgt_p ⊢; split_ifs <;> omega

theorem update_colHookCol_escape {N' d j : ℕ} (hd : d ≤ N' + 1) (q : Fin (N' + 1))
    (hgt : N' + 1 < colHookCol N' d q + j) :
    let b := (N' + 1) - colHookCol N' d q
    (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) ∘
        Fin.cycleIcc q (Fin.last N') =
      twoGapHookCol N' b d (j - b) := by
  intro b
  have hq_le : (q : ℕ) ≤ N' := Nat.lt_succ_iff.mp q.isLt
  have hb_rel : b ≤ N' + 1 ∧ b ≠ d ∧ (q : ℕ) = if b < d then N' - b else N' + 1 - b := by
    dsimp [b]; simp only [colHookCol]; split_ifs <;> omega
  rcases hb_rel with ⟨hb_le, hbd, hq_eq⟩
  have hcb : colHookCol N' d q + b = N' + 1 := by
    dsimp [b]; simp only [colHookCol] at hgt ⊢; split_ifs <;> omega
  have fin_ne_of_val_ne : ∀ {x y : Fin (N' + 1)}, (x : ℕ) ≠ (y : ℕ) → x ≠ y :=
    fun h hxy ↦ h (congrArg Fin.val hxy)
  ext u
  have hu_le : (u : ℕ) ≤ N' := Nat.lt_succ_iff.mp u.isLt
  simp only [Function.comp_apply]
  by_cases hbd_lt : b < d
  · rw [ite_eq_left hbd_lt] at hq_eq
    have hmax : max b d = d := Nat.max_eq_right (le_of_lt hbd_lt)
    have hmin : min b d = b := Nat.min_eq_left (le_of_lt hbd_lt)
    rcases lt_trichotomy u q with hlt_q | rfl | hgt_q
    · rw [Fin.cycleIcc_of_lt hlt_q, Function.update_of_ne (Fin.ne_of_lt hlt_q)]
      simp only [twoGapHookCol, hmax, hmin, colHookCol, Fin.lt_def] at hlt_q ⊢
      split_ifs <;> omega
    · by_cases hlast : u = Fin.last N'
      · rw [hlast, Fin.cycleIcc_of_last le_rfl, Function.update_self]
        have huN : (u : ℕ) = N' := congrArg Fin.val hlast
        simp only [twoGapHookCol, hmax, hmin, colHookCol, Fin.val_last]
        split_ifs <;> omega
      · have hlt_last : u < Fin.last N' := lt_of_le_of_ne (Fin.le_last u) hlast
        have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
          Fin.val_add_one_of_lt hlt_last
        rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_last,
          Function.update_of_ne (fin_ne_of_val_ne (by rw [hu1]; omega))]
        simp only [twoGapHookCol, hmax, hmin, colHookCol, hu1, Fin.lt_def, Fin.val_last]
          at hlt_last ⊢
        split_ifs <;> omega
    · rcases lt_trichotomy u (Fin.last N') with hlt_last | rfl | hgt_last
      · have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
          Fin.val_add_one_of_lt hlt_last
        rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt_q) hlt_last,
          Function.update_of_ne (fin_ne_of_val_ne (by rw [hu1]; omega))]
        simp only [twoGapHookCol, hmax, hmin, colHookCol, hu1, Fin.lt_def, Fin.val_last]
          at hgt_q hlt_last ⊢
        split_ifs <;> omega
      · rw [Fin.cycleIcc_of_last (Fin.le_last q), Function.update_self]
        simp only [twoGapHookCol, hmax, hmin, Fin.lt_def, Fin.val_last] at hgt_q ⊢
        split_ifs <;> omega
      · exact absurd hgt_last (not_lt.mpr (Fin.le_last u))
  · rw [ite_eq_right hbd_lt] at hq_eq
    have hdb_lt : d < b := lt_of_le_of_ne (not_lt.mp hbd_lt) hbd.symm
    have hmax : max b d = b := Nat.max_eq_left (le_of_lt hdb_lt)
    have hmin : min b d = d := Nat.min_eq_right (le_of_lt hdb_lt)
    rcases lt_trichotomy u q with hlt_q | rfl | hgt_q
    · rw [Fin.cycleIcc_of_lt hlt_q, Function.update_of_ne (Fin.ne_of_lt hlt_q)]
      simp only [twoGapHookCol, hmax, hmin, colHookCol, Fin.lt_def] at hlt_q ⊢
      split_ifs <;> omega
    · by_cases hlast : u = Fin.last N'
      · rw [hlast, Fin.cycleIcc_of_last le_rfl, Function.update_self]
        have huN : (u : ℕ) = N' := congrArg Fin.val hlast
        simp only [twoGapHookCol, hmax, hmin, colHookCol, Fin.val_last]
        split_ifs <;> omega
      · have hlt_last : u < Fin.last N' := lt_of_le_of_ne (Fin.le_last u) hlast
        have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
          Fin.val_add_one_of_lt hlt_last
        rw [Fin.cycleIcc_of_ge_of_lt le_rfl hlt_last,
          Function.update_of_ne (fin_ne_of_val_ne (by rw [hu1]; omega))]
        simp only [twoGapHookCol, hmax, hmin, colHookCol, hu1, Fin.lt_def, Fin.val_last]
          at hlt_last ⊢
        split_ifs <;> omega
    · rcases lt_trichotomy u (Fin.last N') with hlt_last | rfl | hgt_last
      · have hu1 : ((u + 1 : Fin (N' + 1)) : ℕ) = (u : ℕ) + 1 :=
          Fin.val_add_one_of_lt hlt_last
        rw [Fin.cycleIcc_of_ge_of_lt (le_of_lt hgt_q) hlt_last,
          Function.update_of_ne (fin_ne_of_val_ne (by rw [hu1]; omega))]
        simp only [twoGapHookCol, hmax, hmin, colHookCol, hu1, Fin.lt_def, Fin.val_last]
          at hgt_q hlt_last ⊢
        split_ifs <;> omega
      · rw [Fin.cycleIcc_of_last (Fin.le_last q), Function.update_self]
        simp only [twoGapHookCol, hmax, hmin, Fin.lt_def, Fin.val_last] at hgt_q ⊢
        split_ifs <;> omega
      · exact absurd hgt_last (not_lt.mpr (Fin.le_last u))

theorem pderiv_skewSchurPolyU_colHookCol {N' d j : ℕ} (hj : 1 ≤ j) (hd : d ≤ N' + 1)
    (L : Fin (N' + 1) → ℕ) :
    pderiv j (skewSchurPolyU R L (colHookCol N' d)) =
      (if d + j ≤ N' + 1 then
        (-1 : MvPolynomial ℕ R) ^ (j - 1) * skewSchurPolyU R L (colHookCol N' (d + j))
      else 0) +
      ∑ b ∈ (Finset.range (N' + 2)).erase d,
        if j ≤ b then 0
        else
          (-1 : MvPolynomial ℕ R) ^ (if b < d then b else b - 1) *
            skewSchurPolyU R L (twoGapHookCol N' b d (j - b)) := by
  rw [pderiv_skewSchurPolyU R hj]
  have hzero_hit : ∀ q : Fin (N' + 1),
      colHookCol N' d q + j ≤ N' + 1 → colHookCol N' d q + j ≠ N' + 1 - d →
      skewSchurPolyU R L
        (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) = 0 := by
    intro q hle hne
    let v := colHookCol N' d q + j
    let idx : Fin (N' + 1) :=
      if hv : v < N' + 1 - d then ⟨v, by dsimp [v] at hv hle ⊢; omega⟩
      else ⟨v - 1, by dsimp [v] at hv hle ⊢; omega⟩
    have hidx_val : colHookCol N' d idx = v := by
      dsimp only [idx]
      by_cases hv : v < N' + 1 - d
      · simp only [hv, ↓reduceDIte, colHookCol, ↓reduceIte]
      · simp only [hv, ↓reduceDIte, colHookCol]; dsimp [v] at hv ⊢; split_ifs <;> omega
    have hne_q : idx ≠ q := by
      intro heq; rw [heq] at hidx_val; dsimp [v] at hidx_val; omega
    have heq_col :
        Function.update (colHookCol N' d) q (colHookCol N' d q + j) idx =
        Function.update (colHookCol N' d) q (colHookCol N' d q + j) q := by
      rw [Function.update_self, Function.update_of_ne hne_q, hidx_val]
    rw [skewSchurPolyU_eq_det]
    exact Matrix.det_zero_of_column_eq (i := idx) (j := q) hne_q
      (fun i ↦ by simp [Matrix.of_apply, heq_col])
  by_cases hdj : d + j ≤ N' + 1
  · rw [ite_eq_left hdj]
    let q₀ : Fin (N' + 1) := ⟨N' + 1 - (d + j), by omega⟩
    have hq₀_val : colHookCol N' d q₀ + j = N' + 1 - d := by
      simp only [colHookCol, q₀]; split_ifs <;> omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
    congr 1
    · let p₀ : Fin (N' + 1) := ⟨N' - d, by omega⟩
      have hqp : q₀ ≤ p₀ := by simp only [Fin.le_def, q₀, p₀]; omega
      have hcyc := skewSchurPolyU_comp_cycleIcc R L
        (Function.update (colHookCol N' d) q₀ (colHookCol N' d q₀ + j)) hqp
      rw [update_colHookCol_fill_gap hj hdj] at hcyc
      have hexp : (p₀ : ℕ) - (q₀ : ℕ) = j - 1 := by dsimp [p₀, q₀]; omega
      rw [hexp] at hcyc
      exact eq_neg_one_pow_mul_of_eq (j - 1) hcyc
    · refine Finset.sum_bij_ne_zero
        (fun q _ _ ↦ (N' + 1) - colHookCol N' d q) ?_ ?_ ?_ ?_
      · intro q hq hnz
        have hne_q₀ : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        have hne_gap : colHookCol N' d q + j ≠ N' + 1 - d := by
          intro heq
          apply hne_q₀
          ext
          simp only [colHookCol, q₀] at heq ⊢
          split_ifs at heq ⊢ <;> omega
        have hgt : N' + 1 < colHookCol N' d q + j := by
          by_contra hle; push Not at hle; exact hnz (hzero_hit q hle hne_gap)
        simp only [Finset.mem_erase, Finset.mem_range, colHookCol] at hgt ⊢
        split_ifs at hgt ⊢ <;> omega
      · intro q₁ _ _ q₂ _ _ heq
        ext
        simp only [colHookCol] at heq ⊢
        split_ifs at heq ⊢ <;> omega
      · intro b hb hnz
        simp only [Finset.mem_erase, Finset.mem_range] at hb
        rcases hb with ⟨_, hbN⟩
        by_cases hjb : j ≤ b
        · rw [ite_eq_left hjb] at hnz; exact absurd rfl hnz
        · rw [ite_eq_right hjb] at hnz
          let v := N' + 1 - b
          let q : Fin (N' + 1) :=
            if hv : v < N' + 1 - d then ⟨v, by dsimp [v] at hv ⊢; omega⟩
            else ⟨v - 1, by dsimp [v] at hv ⊢; omega⟩
          have hqv : colHookCol N' d q = v := by
            dsimp only [q]
            by_cases hv : v < N' + 1 - d
            · simp only [hv, ↓reduceDIte, colHookCol, ↓reduceIte]
            · simp only [hv, ↓reduceDIte, colHookCol]; dsimp [v] at hv ⊢; split_ifs <;> omega
          have hgt : N' + 1 < colHookCol N' d q + j := by rw [hqv]; dsimp [v]; omega
          have hne_q₀ : q ≠ q₀ := by
            intro heq
            have hlt_bad : N' + 1 < N' + 1 - d := by rwa [heq, hq₀_val] at hgt
            omega
          refine ⟨q, Finset.mem_erase.mpr ⟨hne_q₀, Finset.mem_univ q⟩, ?_,
            by rw [hqv]; dsimp [v]; exact Nat.sub_sub_self (by omega)⟩
          intro h0
          have hcyc := skewSchurPolyU_comp_cycleIcc R L
            (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) (Fin.le_last q)
          have hb_eq : (N' + 1) - colHookCol N' d q = b := by
            rw [hqv]; dsimp [v]; exact Nat.sub_sub_self (by omega)
          rw [update_colHookCol_escape hd q hgt, hb_eq, h0, mul_zero] at hcyc
          rw [hcyc, mul_zero] at hnz
          exact hnz rfl
      · intro q hq hnz
        have hne_q₀ : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        have hne_gap : colHookCol N' d q + j ≠ N' + 1 - d := by
          intro heq; apply hne_q₀; ext
          simp only [colHookCol, q₀] at heq ⊢; split_ifs at heq ⊢ <;> omega
        have hgt : N' + 1 < colHookCol N' d q + j := by
          by_contra hle; push Not at hle; exact hnz (hzero_hit q hle hne_gap)
        let b := (N' + 1) - colHookCol N' d q
        have hjb : ¬ j ≤ b := by
          dsimp [b]; simp only [colHookCol] at hgt ⊢; split_ifs at hgt ⊢ <;> omega
        change _ = if j ≤ b then 0 else _
        rw [ite_eq_right hjb]
        have hcyc := skewSchurPolyU_comp_cycleIcc R L
          (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) (Fin.le_last q)
        rw [update_colHookCol_escape hd q hgt] at hcyc
        have hexp : (Fin.last N' : ℕ) - (q : ℕ) = if b < d then b else b - 1 := by
          dsimp [b]; simp only [colHookCol] at hgt ⊢; split_ifs <;> omega
        rw [hexp] at hcyc
        exact eq_neg_one_pow_mul_of_eq (if b < d then b else b - 1) hcyc
  · rw [ite_eq_right hdj, zero_add]
    refine Finset.sum_bij_ne_zero
      (fun q _ _ ↦ (N' + 1) - colHookCol N' d q) ?_ ?_ ?_ ?_
    · intro q _ hnz
      have hne_gap : colHookCol N' d q + j ≠ N' + 1 - d := by
        simp only [colHookCol]; split_ifs <;> omega
      have hgt : N' + 1 < colHookCol N' d q + j := by
        by_contra hle; push Not at hle; exact hnz (hzero_hit q hle hne_gap)
      simp only [Finset.mem_erase, Finset.mem_range, colHookCol] at hgt ⊢
      split_ifs at hgt ⊢ <;> omega
    · intro q₁ _ _ q₂ _ _ heq
      ext
      simp only [colHookCol] at heq ⊢
      split_ifs at heq ⊢ <;> omega
    · intro b hb hnz
      simp only [Finset.mem_erase, Finset.mem_range] at hb
      rcases hb with ⟨_, hbN⟩
      by_cases hjb : j ≤ b
      · rw [ite_eq_left hjb] at hnz; exact absurd rfl hnz
      · rw [ite_eq_right hjb] at hnz
        let v := N' + 1 - b
        let q : Fin (N' + 1) :=
          if hv : v < N' + 1 - d then ⟨v, by dsimp [v] at hv ⊢; omega⟩
          else ⟨v - 1, by dsimp [v] at hv ⊢; omega⟩
        have hqv : colHookCol N' d q = v := by
          dsimp only [q]
          by_cases hv : v < N' + 1 - d
          · simp only [hv, ↓reduceDIte, colHookCol, ↓reduceIte]
          · simp only [hv, ↓reduceDIte, colHookCol]; dsimp [v] at hv ⊢; split_ifs <;> omega
        have hgt : N' + 1 < colHookCol N' d q + j := by rw [hqv]; dsimp [v]; omega
        refine ⟨q, Finset.mem_univ q, ?_,
          by rw [hqv]; dsimp [v]; exact Nat.sub_sub_self (by omega)⟩
        intro h0
        have hcyc := skewSchurPolyU_comp_cycleIcc R L
          (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) (Fin.le_last q)
        have hb_eq : (N' + 1) - colHookCol N' d q = b := by
          rw [hqv]; dsimp [v]; exact Nat.sub_sub_self (by omega)
        rw [update_colHookCol_escape hd q hgt, hb_eq, h0, mul_zero] at hcyc
        rw [hcyc, mul_zero] at hnz
        exact hnz rfl
    · intro q _ hnz
      have hne_gap : colHookCol N' d q + j ≠ N' + 1 - d := by
        simp only [colHookCol]; split_ifs <;> omega
      have hgt : N' + 1 < colHookCol N' d q + j := by
        by_contra hle; push Not at hle; exact hnz (hzero_hit q hle hne_gap)
      let b := (N' + 1) - colHookCol N' d q
      have hjb : ¬ j ≤ b := by
        dsimp [b]; simp only [colHookCol] at hgt ⊢; split_ifs at hgt ⊢ <;> omega
      change _ = if j ≤ b then 0 else _
      rw [ite_eq_right hjb]
      have hcyc := skewSchurPolyU_comp_cycleIcc R L
        (Function.update (colHookCol N' d) q (colHookCol N' d q + j)) (Fin.le_last q)
      rw [update_colHookCol_escape hd q hgt] at hcyc
      have hexp : (Fin.last N' : ℕ) - (q : ℕ) = if b < d then b else b - 1 := by
        dsimp [b]; simp only [colHookCol] at hgt ⊢; split_ifs <;> omega
      rw [hexp] at hcyc
      exact eq_neg_one_pow_mul_of_eq (if b < d then b else b - 1) hcyc

/-- Signed single-row vertex operator action (`Corollary 3.4`, `lines 771–772`): for any $N \ge 1$,
$L : \mathrm{Fin} N \to \mathbb{N}$, and $r \ge 0$,
$$S_r(-\tilde{\partial}) S_L(u) = \begin{cases} S_L(u) & \text{if } r = 0, \\
(-1)^r S_{L / H^0_{r-1}}(u) & \text{if } r \ge 1. \end{cases}$$ -/
theorem sHookNegTildeDeriv_schurPolyU {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℕ) (r : ℕ) :
    sHookNegTildeDeriv R r (schurPolyU R L) =
      if r = 0 then schurPolyU R L
      else (-1 : MvPolynomial ℕ R) ^ r * skewSchurHookU R L 1 (r - 1) := by
  rcases N with _ | N'; · omega
  have hcol : ∀ m : ℕ, sHookNegTildeDeriv R m (schurPolyU R L) =
      if m ≤ N' + 1 then (-1 : MvPolynomial ℕ R) ^ m * skewSchurPolyU R L (colHookCol N' m)
      else 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | r'
      · rw [sHookNegTildeDeriv_zero, LinearMap.id_apply, ite_eq_left (Nat.zero_le _), pow_zero,
          one_mul, skewSchurPolyU_colHookCol R L (Nat.zero_le _), ite_eq_left rfl]
      · rw [sHookNegTildeDeriv_succ, LinearMap.smul_apply, LinearMap.sum_apply]
        have hrew : ∑ j ∈ Finset.Icc 1 (r' + 1),
            ((pderiv j).toLinearMap.comp (sHookNegTildeDeriv R (r' + 1 - j))) (schurPolyU R L) =
            ∑ d ∈ Finset.Icc 0 (min (N' + 1) r'),
              (-1 : MvPolynomial ℕ R) ^ d *
                pderiv (r' + 1 - d) (skewSchurPolyU R L (colHookCol N' d)) := by
          refine Finset.sum_bij_ne_zero
            (fun j _ _ ↦ r' + 1 - j) ?_ ?_ ?_ ?_
          · intro j hj hnz
            simp only [Finset.mem_Icc] at hj
            simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
              ih (r' + 1 - j) (by omega)] at hnz
            by_cases hle : r' + 1 - j ≤ N' + 1
            · simp only [Finset.mem_Icc]; omega
            · rw [ite_eq_right hle, Derivation.map_zero (pderiv j)] at hnz
              exact absurd rfl hnz
          · intro j₁ hj₁ _ j₂ hj₂ _ heq
            simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro d hd hnz
            simp only [Finset.mem_Icc] at hd
            have hdN : d ≤ N' + 1 := le_trans hd.2 (min_le_left _ _)
            have hdr : d ≤ r' := le_trans hd.2 (min_le_right _ _)
            refine ⟨r' + 1 - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by omega⟩
            intro h0
            have hC : (-1 : MvPolynomial ℕ R) ^ d = C ((-1 : R) ^ d) := by simp
            simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
              show r' + 1 - (r' + 1 - d) = d by omega, ih d (by omega),
              ite_eq_left hdN, hC, pderiv_C_mul] at h0
            rw [← hC] at h0
            exact hnz h0
          · intro j hj hnz
            simp only [Finset.mem_Icc] at hj
            have hle : r' + 1 - j ≤ N' + 1 := by
              by_contra hgt; push Not at hgt
              rw [LinearMap.comp_apply, Derivation.coeFn_coe,
                ih (r' + 1 - j) (by omega), ite_eq_right (not_le.mpr hgt),
                Derivation.map_zero (pderiv j)] at hnz
              exact absurd rfl hnz
            have hC : (-1 : MvPolynomial ℕ R) ^ (r' + 1 - j) =
                C ((-1 : R) ^ (r' + 1 - j)) := by simp
            simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
              ih (r' + 1 - j) (by omega), ite_eq_left hle, hC, pderiv_C_mul,
              show r' + 1 - (r' + 1 - j) = j by omega]
        rw [hrew]
        have hstep : ∑ d ∈ Finset.Icc 0 (min (N' + 1) r'),
            (-1 : MvPolynomial ℕ R) ^ d *
              pderiv (r' + 1 - d) (skewSchurPolyU R L (colHookCol N' d)) =
            if r' + 1 ≤ N' + 1 then
              ((r' + 1 : ℕ) : MvPolynomial ℕ R) *
                ((-1 : MvPolynomial ℕ R) ^ r' * skewSchurPolyU R L (colHookCol N' (r' + 1)))
            else 0 := by
          have hterms : ∀ d ∈ Finset.Icc 0 (min (N' + 1) r'),
              (-1 : MvPolynomial ℕ R) ^ d *
                pderiv (r' + 1 - d) (skewSchurPolyU R L (colHookCol N' d)) =
              (if r' + 1 ≤ N' + 1 then
                (-1 : MvPolynomial ℕ R) ^ r' * skewSchurPolyU R L (colHookCol N' (r' + 1))
              else 0) +
              ∑ b ∈ (Finset.range (N' + 2)).erase d,
                if r' + 1 - d ≤ b then 0
                else (-1 : MvPolynomial ℕ R) ^ d *
                  ((-1 : MvPolynomial ℕ R) ^ (if b < d then b else b - 1) *
                    skewSchurPolyU R L (twoGapHookCol N' b d ((r' + 1 - d) - b))) := by
            intro d hd
            simp only [Finset.mem_Icc] at hd
            have hdN : d ≤ N' + 1 := le_trans hd.2 (min_le_left _ _)
            have hdr : d ≤ r' := le_trans hd.2 (min_le_right _ _)
            rw [pderiv_skewSchurPolyU_colHookCol R (by omega : 1 ≤ r' + 1 - d) hdN L,
              mul_add, Finset.mul_sum]
            congr 1
            · have hdj : d + (r' + 1 - d) = r' + 1 := Nat.add_sub_cancel' (by omega)
              rw [hdj]
              split_ifs with hrN
              · rw [← mul_assoc, ← pow_add, show d + (r' + 1 - d - 1) = r' by omega]
              · rw [mul_zero]
            · refine Finset.sum_congr rfl fun b _ ↦ ?_
              split_ifs <;> simp
          rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib]
          have hfirst : ∑ _d ∈ Finset.Icc 0 (min (N' + 1) r'),
              (if r' + 1 ≤ N' + 1 then
                (-1 : MvPolynomial ℕ R) ^ r' * skewSchurPolyU R L (colHookCol N' (r' + 1))
              else 0) =
              if r' + 1 ≤ N' + 1 then
                ((r' + 1 : ℕ) : MvPolynomial ℕ R) *
                  ((-1 : MvPolynomial ℕ R) ^ r' * skewSchurPolyU R L (colHookCol N' (r' + 1)))
              else 0 := by
            split_ifs with hrN
            · rw [Finset.sum_const, Nat.card_Icc,
                show min (N' + 1) r' = r' from min_eq_right (by omega),
                Nat.sub_zero, nsmul_eq_mul]
            · exact Finset.sum_const_zero
          have hsecond : ∑ d ∈ Finset.Icc 0 (min (N' + 1) r'),
              ∑ b ∈ (Finset.range (N' + 2)).erase d,
                (if r' + 1 - d ≤ b then 0
                else (-1 : MvPolynomial ℕ R) ^ d *
                  ((-1 : MvPolynomial ℕ R) ^ (if b < d then b else b - 1) *
                    skewSchurPolyU R L (twoGapHookCol N' b d ((r' + 1 - d) - b)))) = 0 := by
            let S0 := (Finset.Icc 0 (min (N' + 1) r')).sigma
              (fun d ↦ (Finset.range (N' + 2)).erase d)
            let S := S0.filter (fun p ↦ p.2 < r' + 1 - p.1)
            have hsig :
                (∑ d ∈ Finset.Icc 0 (min (N' + 1) r'),
                  ∑ b ∈ (Finset.range (N' + 2)).erase d,
                    (if r' + 1 - d ≤ b then 0
                    else (-1 : MvPolynomial ℕ R) ^ d *
                      ((-1 : MvPolynomial ℕ R) ^ (if b < d then b else b - 1) *
                        skewSchurPolyU R L (twoGapHookCol N' b d ((r' + 1 - d) - b))))) =
                ∑ p ∈ S0,
                  (if r' + 1 - p.1 ≤ p.2 then 0
                  else (-1 : MvPolynomial ℕ R) ^ p.1 *
                    ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                      skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) :=
              Finset.sum_sigma' _ _ _
            have hfilt :
                (∑ p ∈ S,
                  (if r' + 1 - p.1 ≤ p.2 then 0
                  else (-1 : MvPolynomial ℕ R) ^ p.1 *
                    ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                      skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2))))) =
                ∑ p ∈ S0,
                  (if r' + 1 - p.1 ≤ p.2 then 0
                  else (-1 : MvPolynomial ℕ R) ^ p.1 *
                    ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                      skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) :=
              Finset.sum_filter_of_ne fun p _ hnz ↦ by
                by_contra hle; push Not at hle; rw [ite_eq_left hle] at hnz; exact hnz rfl
            rw [hsig, ← hfilt]
            let inv : (d : ℕ) × ℕ → (d : ℕ) × ℕ := fun p ↦ ⟨p.2, p.1⟩
            have hmem : ∀ p ∈ S, inv p ∈ S := fun p hp ↦ by
              simp only [S, S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
                Finset.mem_erase, Finset.mem_range] at hp ⊢
              rcases hp with ⟨⟨⟨_, hd2⟩, ⟨hbd, hb2⟩⟩, hlt⟩
              have hdN : p.1 ≤ N' + 1 := le_trans hd2 (min_le_left _ _)
              have hdr : p.1 ≤ r' := le_trans hd2 (min_le_right _ _)
              have hbN : p.2 ≤ N' + 1 := by omega
              dsimp [inv]
              refine ⟨⟨⟨Nat.zero_le _, le_min hbN (by omega)⟩, ⟨hbd.symm, by omega⟩⟩, by omega⟩
            have hinv : ∀ p ∈ S, inv (inv p) = p := fun p _ ↦ by
              rcases p with ⟨d, b⟩; rfl
            have hpair : ∀ p ∈ S,
                (if r' + 1 - p.1 ≤ p.2 then 0
                else (-1 : MvPolynomial ℕ R) ^ p.1 *
                  ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                    skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) +
                (if r' + 1 - (inv p).1 ≤ (inv p).2 then 0
                else (-1 : MvPolynomial ℕ R) ^ (inv p).1 *
                  ((-1 : MvPolynomial ℕ R) ^
                      (if (inv p).2 < (inv p).1 then (inv p).2 else (inv p).2 - 1) *
                    skewSchurPolyU R L
                      (twoGapHookCol N' (inv p).2 (inv p).1
                        ((r' + 1 - (inv p).1) - (inv p).2)))) = 0 := by
              intro p hp
              simp only [S, S0, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
                Finset.mem_erase, Finset.mem_range] at hp
              rcases hp with ⟨⟨⟨_, hd2⟩, ⟨hbd, _⟩⟩, hlt⟩
              have hdr : p.1 ≤ r' := le_trans hd2 (min_le_right _ _)
              dsimp [inv]
              rw [ite_eq_right (not_le.mpr hlt),
                ite_eq_right (by omega : ¬ (r' + 1 - p.2 ≤ p.1)),
                twoGapHookCol_symm N' p.1 p.2,
                show r' + 1 - p.2 - p.1 = r' + 1 - p.1 - p.2 by omega,
                ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← add_mul]
              suffices hsign :
                  (-1 : MvPolynomial ℕ R) ^ (p.1 + (if p.2 < p.1 then p.2 else p.2 - 1)) +
                  (-1 : MvPolynomial ℕ R) ^ (p.2 + (if p.1 < p.2 then p.1 else p.1 - 1)) = 0 by
                rw [hsign, zero_mul]
              rcases lt_trichotomy p.1 p.2 with hlt12 | heq12 | hgt12
              · have hc1 : ¬ (p.2 < p.1) := not_lt.mpr (le_of_lt hlt12)
                rw [ite_eq_right hc1, ite_eq_left hlt12]
                have hexp : p.1 + (p.2 - 1) + 1 = p.2 + p.1 := by omega
                rw [← hexp, pow_succ, mul_neg_one, add_neg_cancel]
              · exact absurd heq12 hbd.symm
              · have hc2 : ¬ (p.1 < p.2) := not_lt.mpr (le_of_lt hgt12)
                rw [ite_eq_left hgt12, ite_eq_right hc2]
                have hexp : p.2 + (p.1 - 1) + 1 = p.1 + p.2 := by omega
                rw [← hexp, pow_succ, mul_neg_one, neg_add_cancel]
            have hsum_inv : ∑ p ∈ S,
                (if r' + 1 - (inv p).1 ≤ (inv p).2 then 0
                else (-1 : MvPolynomial ℕ R) ^ (inv p).1 *
                  ((-1 : MvPolynomial ℕ R) ^
                      (if (inv p).2 < (inv p).1 then (inv p).2 else (inv p).2 - 1) *
                    skewSchurPolyU R L
                      (twoGapHookCol N' (inv p).2 (inv p).1 ((r' + 1 - (inv p).1) - (inv p).2)))) =
              ∑ p ∈ S,
                (if r' + 1 - p.1 ≤ p.2 then 0
                else (-1 : MvPolynomial ℕ R) ^ p.1 *
                  ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                    skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) :=
              Finset.sum_bij (fun p _ ↦ inv p) hmem
                (fun p₁ hp₁ p₂ hp₂ heq ↦ by rw [← hinv p₁ hp₁, ← hinv p₂ hp₂, heq])
                (fun q hq ↦ ⟨inv q, hmem q hq, hinv q hq⟩)
                (fun _ _ ↦ rfl)
            have h2 : (2 : MvPolynomial ℕ R) * ∑ p ∈ S,
                (if r' + 1 - p.1 ≤ p.2 then 0
                else (-1 : MvPolynomial ℕ R) ^ p.1 *
                  ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                    skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) = 0 := by
              have htwice :
                  (2 : MvPolynomial ℕ R) * ∑ p ∈ S,
                    (if r' + 1 - p.1 ≤ p.2 then 0
                    else (-1 : MvPolynomial ℕ R) ^ p.1 *
                      ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                        skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) =
                  ∑ p ∈ S,
                    ((if r' + 1 - p.1 ≤ p.2 then 0
                      else (-1 : MvPolynomial ℕ R) ^ p.1 *
                        ((-1 : MvPolynomial ℕ R) ^ (if p.2 < p.1 then p.2 else p.2 - 1) *
                          skewSchurPolyU R L (twoGapHookCol N' p.2 p.1 ((r' + 1 - p.1) - p.2)))) +
                     (if r' + 1 - (inv p).1 ≤ (inv p).2 then 0
                      else (-1 : MvPolynomial ℕ R) ^ (inv p).1 *
                        ((-1 : MvPolynomial ℕ R) ^
                            (if (inv p).2 < (inv p).1 then (inv p).2 else (inv p).2 - 1) *
                          skewSchurPolyU R L
                            (twoGapHookCol N' (inv p).2 (inv p).1
                              ((r' + 1 - (inv p).1) - (inv p).2))))) := by
                rw [two_mul, Finset.sum_add_distrib, hsum_inv]
              rw [htwice]
              exact Finset.sum_eq_zero hpair
            have hinv2 := congrArg (algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * ·) h2
            rw [mul_zero, ← mul_assoc,
              show algebraMap ℚ (MvPolynomial ℕ R) (2⁻¹ : ℚ) * (2 : MvPolynomial ℕ R) = 1 by
                rw [← map_ofNat (algebraMap ℚ (MvPolynomial ℕ R)) 2, ← map_mul,
                  inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one],
              one_mul] at hinv2
            exact hinv2
          rw [hfirst, hsecond, add_zero]
        rw [hstep]
        split_ifs with hrN
        · rw [Algebra.smul_def, map_neg, neg_mul, ← mul_assoc,
            ← map_natCast (algebraMap ℚ (MvPolynomial ℕ R)),
            IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ℕ R),
            ← map_mul (algebraMap R (MvPolynomial ℕ R)),
            ← map_mul (algebraMap ℚ R),
            inv_mul_cancel₀ (by positivity : ((r' + 1 : ℕ) : ℚ) ≠ 0),
            map_one, map_one, one_mul, pow_succ', neg_one_mul, neg_mul]
        · rw [smul_zero]
  rw [hcol r]
  by_cases hr0 : r = 0
  · subst hr0; simp [skewSchurPolyU_colHookCol]
  · rw [ite_eq_right hr0]
    by_cases hrN : r ≤ N' + 1
    · rw [ite_eq_left hrN, skewSchurPolyU_colHookCol R L hrN, ite_eq_right hr0]
    · rw [ite_eq_right hrN, skewSchurHookU_def,
        seqSkewHook_eq_zero_of_le (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) L le_rfl (by omega),
        mul_zero]

/-- **Corollary 3.4 (1)** (`Section 3`, `line 770`): for all $n \ge 1$, $m \ge 0$, and
$r_1 \ge 0$,
$$\sum_{i = 0}^{n + m} (-1)^i S_{r_1 + m}(\tilde{\partial}) S_{k_0 \dots k_{n-2} \ell_i}(u)
  \cdot S_{r_1}(\tilde{\partial}) S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_{n+m}}(u) = 0.$$ -/
theorem differentialRelativePlucker_1 {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (r₁ : ℕ) :
    ∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      sHookTildeDeriv R (r₁ + m) (schurPolyU R (Fin.snoc K (L i))) *
      sHookTildeDeriv R r₁ (schurPolyU R (L ∘ i.succAbove)) = 0 := by
  have h1 : ∀ i : Fin (n + m + 1),
      sHookTildeDeriv R (r₁ + m) (schurPolyU R (Fin.snoc K (L i))) =
        skewSchurHookU R (Fin.snoc K (L i)) (r₁ + m) 0 := by
    intro i
    rw [sHookTildeDeriv_schurPolyU R (by omega)]
    split_ifs with h0
    · simp [h0]
    · rfl
  have h2 : ∀ i : Fin (n + m + 1),
      sHookTildeDeriv R r₁ (schurPolyU R (L ∘ i.succAbove)) =
        skewSchurHookU R (L ∘ i.succAbove) r₁ 0 := by
    intro i
    rw [sHookTildeDeriv_schurPolyU R (by omega)]
    split_ifs with h0
    · simp [h0]
    · rfl
  simp_rw [h1, h2]
  have hsum :
      (∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
        skewSchurHookU R (Fin.snoc K (L i)) (r₁ + m) 0 *
        skewSchurHookU R (L ∘ i.succAbove) r₁ 0) =
      xiHookSum (uHomPoly R) K L (r₁ + m) 0 r₁ 0 := by
    simp only [xiHookSum_def, skewSchurHookU_def, mul_assoc]
  rw [hsum]
  rcases r₁ with _ | r₁'
  · rcases m with _ | m'
    · exact xiHookSum_zero_zero (m := 0) (uHomPoly R) hn K L
    · rw [zero_add]
      exact xiHookSum_prop31_left (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) hn K L
        (by omega : 1 ≤ m' + 1) (by omega : m' + 1 ≤ m' + 1) 0
  · rcases m with _ | m'
    · rw [Nat.add_zero]
      have h4 := xiHookSum_prop33_1 (n := n) (m := 0) (uHomPoly R)
        (fun k hk ↦ uHomPoly_neg R hk) hn K L
        (a := r₁' + 1) (c := r₁' + 1) (d := 0) (by omega) le_rfl (by omega) 0
      simp only [Nat.add_zero, Nat.sub_zero] at h4
      refine eq_zero_of_four_mul_eq_zero R ?_
      calc
        (4 : MvPolynomial ℕ R) *
            xiHookSum (n := n) (m := 0) (uHomPoly R) K L (r₁' + 1) 0 (r₁' + 1) 0 =
            xiHookSum (n := n) (m := 0) (uHomPoly R) K L (r₁' + 1) 0 (r₁' + 1) 0 +
            xiHookSum (n := n) (m := 0) (uHomPoly R) K L (r₁' + 1) 0 (r₁' + 1) 0 +
            xiHookSum (n := n) (m := 0) (uHomPoly R) K L (r₁' + 1) 0 (r₁' + 1) 0 +
            xiHookSum (n := n) (m := 0) (uHomPoly R) K L (r₁' + 1) 0 (r₁' + 1) 0 := by ring
        _ = 0 := h4
    · have h2 := xiHookSum_prop33_2 (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) hn K L
        (by omega : m' + 1 + 1 ≤ r₁' + 1 + (m' + 1)) (Nat.zero_lt_succ m')
        (by omega : 1 ≤ r₁' + 1) 0
      rw [Nat.add_sub_cancel] at h2
      refine eq_zero_of_two_mul_eq_zero R ?_
      rw [two_mul]; exact h2

/-- **Corollary 3.4 (2)** (`Section 3`, `line 771`): for all $n \ge 1$, $m \ge 0$, and
$r_1 \ge 0$,
$$\sum_{i = 0}^{n + m} (-1)^i S_{r_1}(-\tilde{\partial}) S_{k_0 \dots k_{n-2} \ell_i}(u)
  \cdot S_{r_1 + m}(-\tilde{\partial}) S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_{n+m}}(u)
  = 0.$$ -/
theorem differentialRelativePlucker_2 {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (r₁ : ℕ) :
    ∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      sHookNegTildeDeriv R r₁ (schurPolyU R (Fin.snoc K (L i))) *
      sHookNegTildeDeriv R (r₁ + m) (schurPolyU R (L ∘ i.succAbove)) = 0 := by
  have h1 : ∀ i : Fin (n + m + 1),
      sHookNegTildeDeriv R r₁ (schurPolyU R (Fin.snoc K (L i))) =
        if r₁ = 0 then schurPolyU R (Fin.snoc K (L i))
        else (-1 : MvPolynomial ℕ R) ^ r₁ * skewSchurHookU R (Fin.snoc K (L i)) 1 (r₁ - 1) :=
    fun i ↦ sHookNegTildeDeriv_schurPolyU (N := n - 1 + 1) R (by omega)
      (Fin.snoc K (L i)) r₁
  have h2 : ∀ i : Fin (n + m + 1),
      sHookNegTildeDeriv R (r₁ + m) (schurPolyU R (L ∘ i.succAbove)) =
        if r₁ + m = 0 then schurPolyU R (L ∘ i.succAbove)
        else (-1 : MvPolynomial ℕ R) ^ (r₁ + m) *
          skewSchurHookU R (L ∘ i.succAbove) 1 (r₁ + m - 1) :=
    fun i ↦ sHookNegTildeDeriv_schurPolyU R (by omega : 1 ≤ n + m) (L ∘ i.succAbove) (r₁ + m)
  simp_rw [h1, h2]
  rcases r₁ with _ | r₁'
  · rcases m with _ | m'
    · simp only [↓reduceIte, zero_add]
      have h0 := xiHookSum_zero_zero (m := 0) (uHomPoly R) hn K L
      simpa only [xiHookSum_def, seqSkewHook_zero, schurPolyU_def, mul_assoc] using h0
    · simp only [↓reduceIte, zero_add,
        ite_eq_right (by omega : m' + 1 ≠ 0), Nat.add_sub_cancel]
      have hxi : xiHookSum (uHomPoly R) K L 0 0 1 m' = 0 :=
        xiHookSum_prop31_right (uHomPoly R) hn K L le_rfl (by omega : m' < m' + 1)
      have hsum :
          (∑ i : Fin (n + (m' + 1) + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
            schurPolyU R (Fin.snoc K (L i)) *
            ((-1 : MvPolynomial ℕ R) ^ (m' + 1) * skewSchurHookU R (L ∘ i.succAbove) 1 m')) =
          (-1 : MvPolynomial ℕ R) ^ (m' + 1) *
            xiHookSum (uHomPoly R) K L 0 0 1 m' := by
        rw [xiHookSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [schurPolyU_def, skewSchurHookU_def, seqSkewHook_zero]
        ring
      rw [hsum, hxi, mul_zero]
  · simp only [ite_eq_right (by omega : r₁' + 1 ≠ 0),
      ite_eq_right (by omega : r₁' + 1 + m ≠ 0), Nat.add_sub_cancel,
      show r₁' + 1 + m - 1 = r₁' + m by omega]
    have hsum :
        (∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
          ((-1 : MvPolynomial ℕ R) ^ (r₁' + 1) *
            skewSchurHookU R (Fin.snoc K (L i)) 1 r₁') *
          ((-1 : MvPolynomial ℕ R) ^ (r₁' + 1 + m) *
            skewSchurHookU R (L ∘ i.succAbove) 1 (r₁' + m))) =
        (-1 : MvPolynomial ℕ R) ^ ((r₁' + 1) + (r₁' + 1 + m)) *
          xiHookSum (uHomPoly R) K L 1 r₁' 1 (r₁' + m) := by
      rw [xiHookSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [skewSchurHookU_def, pow_add]
      ring
    rw [hsum]
    rcases m with _ | m'
    · simp only [Nat.add_zero]
      have h4 := xiHookSum_prop33_1 (n := n) (m := 0) (uHomPoly R)
        (fun k hk ↦ uHomPoly_neg R hk) hn K L
        (a := 1) (c := 1) (d := r₁') le_rfl (Nat.zero_le _) le_rfl r₁'
      simp only [Nat.add_zero, Nat.sub_zero] at h4
      have hinv4 : xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' = 0 := by
        refine eq_zero_of_four_mul_eq_zero R ?_
        calc
          (4 : MvPolynomial ℕ R) *
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' =
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' +
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' +
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' +
              xiHookSum (n := n) (m := 0) (uHomPoly R) K L 1 r₁' 1 r₁' := by ring
          _ = 0 := h4
      rw [hinv4, mul_zero]
    · have h3 := xiHookSum_prop33_3 (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) hn K L
        (a := 1) (c := 1) (d := r₁' + (m' + 1)) le_rfl
        (by omega : 1 ≤ m' + 1) (by omega : m' + 1 ≤ r₁' + (m' + 1)) le_rfl r₁'
      rw [Nat.add_sub_cancel] at h3
      have hinv2 : xiHookSum (uHomPoly R) K L 1 r₁' 1 (r₁' + (m' + 1)) = 0 := by
        refine eq_zero_of_two_mul_eq_zero R ?_
        rw [two_mul]; exact h3
      rw [hinv2, mul_zero]

/-- **Corollary 3.4 (3)** (`Section 3`, `line 772`, sharp form): for all $n \ge 1$, $m \ge 0$,
and $r_1, r_2 \ge 0$ satisfying
$$m \ge 2 \quad \text{or} \quad (m = 1 \text{ and } (r_1 = 0 \text{ or } r_2 = 0))
  \quad \text{or} \quad (m = 0 \text{ and } r_1 = 0 \text{ and } r_2 = 0),$$
we have
$$\sum_{i = 0}^{n + m} (-1)^i S_{r_1}(-\tilde{\partial}) S_{k_0 \dots k_{n-2} \ell_i}(u)
  \cdot S_{r_2}(\tilde{\partial}) S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_{n+m}}(u) = 0.$$

(In `arXiv:2504.08293v2`, line 772 states this identity for all $r_1, r_2 \ge 0$ without
restricting $m$; see `ErrataCounterexamples.lean` for compiling counterexamples when $m = 0$
with $(r_1, r_2) \ne (0, 0)$ and when $m = 1$ with $r_1, r_2 \ge 1$.) -/
theorem differentialRelativePlucker_3 {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (r₁ r₂ : ℕ)
    (hm : 2 ≤ m ∨ (m = 1 ∧ (r₁ = 0 ∨ r₂ = 0)) ∨ (m = 0 ∧ r₁ = 0 ∧ r₂ = 0)) :
    ∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      sHookNegTildeDeriv R r₁ (schurPolyU R (Fin.snoc K (L i))) *
      sHookTildeDeriv R r₂ (schurPolyU R (L ∘ i.succAbove)) = 0 := by
  have h1 : ∀ i : Fin (n + m + 1),
      sHookNegTildeDeriv R r₁ (schurPolyU R (Fin.snoc K (L i))) =
        if r₁ = 0 then schurPolyU R (Fin.snoc K (L i))
        else (-1 : MvPolynomial ℕ R) ^ r₁ * skewSchurHookU R (Fin.snoc K (L i)) 1 (r₁ - 1) :=
    fun i ↦ sHookNegTildeDeriv_schurPolyU (N := n - 1 + 1) R (by omega)
      (Fin.snoc K (L i)) r₁
  have h2 : ∀ i : Fin (n + m + 1),
      sHookTildeDeriv R r₂ (schurPolyU R (L ∘ i.succAbove)) =
        skewSchurHookU R (L ∘ i.succAbove) r₂ 0 := by
    intro i
    rw [sHookTildeDeriv_schurPolyU R (by omega)]
    split_ifs with h0
    · simp [h0]
    · rfl
  simp_rw [h1, h2]
  rcases r₁ with _ | r₁'
  · simp only [↓reduceIte]
    have hsum :
        (∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
          schurPolyU R (Fin.snoc K (L i)) *
          skewSchurHookU R (L ∘ i.succAbove) r₂ 0) =
        xiHookSum (uHomPoly R) K L 0 0 r₂ 0 := by
      simp only [xiHookSum_def, schurPolyU_def, skewSchurHookU_def, seqSkewHook_zero, mul_assoc]
    rw [hsum]
    rcases r₂ with _ | r₂'
    · exact xiHookSum_zero_zero (uHomPoly R) hn K L
    · have hm1 : 1 ≤ m := by omega
      exact xiHookSum_prop31_right (uHomPoly R) hn K L (by omega : 1 ≤ r₂' + 1) hm1
  · simp only [ite_eq_right (by omega : r₁' + 1 ≠ 0), Nat.add_sub_cancel]
    have hsum :
        (∑ i : Fin (n + m + 1), (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
          ((-1 : MvPolynomial ℕ R) ^ (r₁' + 1) *
            skewSchurHookU R (Fin.snoc K (L i)) 1 r₁') *
          skewSchurHookU R (L ∘ i.succAbove) r₂ 0) =
        (-1 : MvPolynomial ℕ R) ^ (r₁' + 1) *
          xiHookSum (uHomPoly R) K L 1 r₁' r₂ 0 := by
      rw [xiHookSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [skewSchurHookU_def]
      ring
    rw [hsum]
    rcases r₂ with _ | r₂'
    · have hm1 : 1 ≤ m := by omega
      rw [xiHookSum_prop31_left (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) hn K L
        le_rfl hm1 r₁', mul_zero]
    · have hm2 : 2 ≤ m := by omega
      rw [xiHookSum_prop33_4 (uHomPoly R) (fun k hk ↦ uHomPoly_neg R hk) hn K L
        le_rfl (by omega : 1 ≤ m) (by omega : 0 < m)
        (by omega : 1 ≤ r₂' + 1) (by omega : 1 + 0 ≠ m) r₁', mul_zero]

end Corollary34

end Papers.arxiv_2504_08293

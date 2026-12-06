module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussam Al Daas, Grey Ballard, Laura
   Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, Bhisham Dev Verma, "Adaptive Randomized
   Tensor Train Rounding Using Khatri–Rao Products", arXiv:2511.03598,
   https://arxiv.org/abs/2511.03598, DOI: https://doi.org/10.1137/25m181708x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03598.FixedRankRounding
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Randomized TT-Rounding Baselines and Core Variance Scaling

Orthogonalize-then-Randomize (Appendix B, Algorithm 7) and Randomize-then-Orthogonalize
(Appendix C, Algorithms 8–9) TT-rounding baselines, together with the Appendix B next-core prose
discrepancy counterexample and Gaussian TT core variance scaling from Appendices B–C of Al Daas,
Ballard, Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under
standard Lean axioms.

## Main declarations

- `ttRoundingOrthRandRank`, `ttRoundingOrthRand`, `ttRoundingOrthRand_def`,
  `isLeftOrthogonalTT_ttRoundingOrthRand`, `ttRoundingOrthRandRank_zero`,
  `ttRoundingOrthRandRank_last`, `ttRoundingOrthRand_rank_le`,
  `eval_ttRoundingOrthRand_eq_of_colRange_le`, `exists_orthRand_ne_unrepaired_prose_update`:
  Orthogonalize-then-Randomize baseline and
  prose-update discrepancy counterexample.
- `contractCoreRight`, `contractCoreRight_def`, `vertUnfold_contractCoreRight`,
  `ttPartialContractionsRL`, `ttPartialContractionsRL_last`, `ttPartialContractionsRL_step`,
  `ttPartialContractionsRL_pred_last`, `ttPartialContractionsRL_eq_mul_transpose`: right-to-left
  TT partial contractions.
- `ttRoundingRandOrth`, `ttRoundingRandOrth_def`, `isLeftOrthogonalTT_ttRoundingRandOrth`,
  `ttRoundingRandOrth_rank_le`, `randOrthSketch_eq_mul_suffixHorizUnfold_transpose`,
  `eval_ttRoundingRandOrth_eq_of_colRange_le`: Randomize-then-Orthogonalize baseline.
- `scaledGaussianCore`, `scaledGaussianCore_def`, `scaledGaussianCore_apply`,
  `scaledGaussianCore_entry_second_moment`, `scaledGaussianCore_frobenius_sq_expectation`:
  `1 / √(ℓ_L * n_k * ℓ_R)` Gaussian TT core variance and Frobenius-norm normalization.

## Source correspondence

- `main.tex` lines 185, 632–677.
- `algo/Orthogonalize_then_randomize.tex`,
  `algo/TT_PartialContratctionRL.tex`,
  `algo/Randomized_then_orthogonalize.tex`.

## Formalization Notes

- Appendix B prose (`main.tex:638`) writes `\mathcal{H}(\mathcal{Y}_{k+1}) =
  \mathbf{Q}_k \mathbf{Q}_k^T \mathcal{H}(\mathcal{Y}_{k+1})` instead of
  `(\mathbf{Q}_k^T \mathcal{V}(\mathcal{Y}_k)) \mathcal{H}(\mathcal{Y}_{k+1})` (as given in
  Algorithm 7 lines 12–13); `exists_orthRand_ne_unrepaired_prose_update` exhibits a right-orthogonal
  `d = 2` rank-1 counterexample where the prose formula alters the tensor under full-rank sketching.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain ProbabilityTheory MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Baseline Orthogonalize-then-Randomize TT-rounding and prose discrepancy -/

section OrthRandBaseline
variable {d : ℕ} {n : Fin d → ℕ} {r ℓ : Fin (d + 1) → ℕ}

/-- Output bond-rank profile of Orthogonalize-then-Randomize TT-rounding. -/
@[nolint defsWithUnderscore]
noncomputable abbrev ttRoundingOrthRandRank (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  orthProjLRSweepRank n (orthRLRank n r T) ℓ

/-- Orthogonalize-then-Randomize TT-rounding: right-to-left orthogonalization `orthogonalizeRL T`
followed by a left-to-right randomized range-finder projection sweep. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingOrthRand (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (Ω : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (orthRLRank n r T ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    TTDecomposition d n (ttRoundingOrthRandRank T ℓ) ℝ :=
  orthProjLRSweep (orthogonalizeRL T) ℓ Ω

theorem ttRoundingOrthRand_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (Ω : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (orthRLRank n r T ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    ttRoundingOrthRand T ℓ Ω = orthProjLRSweep (orthogonalizeRL T) ℓ Ω := by rfl

/-- `ttRoundingOrthRand` produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRoundingOrthRand (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (Ω : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (orthRLRank n r T ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    IsLeftOrthogonalTT (ttRoundingOrthRand T ℓ Ω) :=
  isLeftOrthogonalTT_orthProjLRSweep (orthogonalizeRL T) ℓ Ω

@[grind =] theorem ttRoundingOrthRandRank_zero (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ) : ttRoundingOrthRandRank T ℓ 0 = r 0 := by
  rw [ttRoundingOrthRandRank, orthProjLRSweepRank_zero, orthRLRank_zero]

@[grind =] theorem ttRoundingOrthRandRank_last (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ) : ttRoundingOrthRandRank T ℓ (Fin.last d) = r (Fin.last d) := by
  rw [ttRoundingOrthRandRank, orthProjLRSweepRank_last, orthRLRank_last]

/-- Every interior bond rank of `ttRoundingOrthRand` is bounded by `ℓ j`. -/
theorem ttRoundingOrthRand_rank_le (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (j : Fin (d + 1)) (hj0 : 0 < j.1) (hjd : j.1 < d) :
    ttRoundingOrthRandRank T ℓ j ≤ ℓ j :=
  orthProjLRSweepRank_le n (orthRLRank n r T) ℓ j hj0 hjd

/-- Exact recovery for `ttRoundingOrthRand` under full-range modewise sketches. -/
theorem eval_ttRoundingOrthRand_eq_of_colRange_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (Ω : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (orthRLRank n r T ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (hcol : ∀ (m : ℕ) (hm : m + 1 < d),
      colRange (orthProjLRVertUnfold (orthogonalizeRL T) ℓ Ω m hm *
        suffixHorizUnfold (orthogonalizeRL T) (m + 1) hm.le) ≤
        colRange (orthProjLRSketch (orthogonalizeRL T) ℓ Ω m hm)) :
    (ttRoundingOrthRand T ℓ Ω).eval = T.eval :=
  (eval_orthProjLRSweep_eq_of_colRange_le (orthogonalizeRL T) ℓ Ω hcol).trans
    (eval_orthogonalizeRL T)

/-- Counterexample showing that the unrepaired next-core update `Q_k * Q_kᵀ * H(Y_{k+1})` fails
to preserve `Y.eval` even on a right-orthogonal `d = 2` rank-1 TT tensor under an exact full-rank
orthonormal basis `Q_0`, whereas `(Q_0ᵀ * V(Y_0)) * H(Y_1)` preserves `Y.eval` exactly. -/
theorem exists_orthRand_ne_unrepaired_prose_update :
    ∃ (Y : TTDecomposition 2 (fun _ ↦ 1) (fun _ ↦ 1) ℝ)
      (Q₀ : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ),
      IsRightOrthogonalTT Y ∧ Q₀.IsOrthonormalCols ∧
      colRange (coreVertUnfold Y 0 (by decide)) ≤ colRange Q₀ ∧
      (orthProjLRStep Y 0 (by decide) 1 Q₀).eval = Y.eval ∧
      (updateCorePair Y 0 (by decide) 1 Q₀
        ((Q₀ * Q₀ᵀ).submatrix (fun i ↦ (0, i)) (fun j ↦ (0, j)) *
          coreHorizUnfold Y 1 (by decide))).eval ≠ Y.eval := by
  let Y : TTDecomposition 2 (fun _ ↦ 1) (fun _ ↦ 1) ℝ :=
    ⟨fun p _ _ _ ↦ if p = 0 then 2 else 1⟩
  let Q₀ : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := of fun _ _ ↦ 1
  have hY : IsRightOrthogonalTT Y := by
    rw [isRightOrthogonalTT_iff]
    intro k hk
    have hk1 : k = 1 := Fin.ext (by omega)
    subst hk1
    rw [isRightOrthonormalHoriz_iff]
    ext α β
    obtain rfl : α = 0 := Subsingleton.elim _ _
    obtain rfl : β = 0 := Subsingleton.elim _ _
    simp [Y, Matrix.mul_apply]
  have hQ₀ : Q₀.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Q₀, Matrix.mul_apply]
  have hcol : colRange (coreVertUnfold Y 0 (by decide)) ≤ colRange Q₀ := by
    intro v hv
    refine mem_colRange_iff.mpr ⟨fun _ ↦ v (0, 0), ?_⟩
    ext ⟨i, α⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : α = 0 := Subsingleton.elim _ _
    simp [Q₀, mulVec, dotProduct]
  have heval_ok : (orthProjLRStep Y 0 (by decide) 1 Q₀).eval = Y.eval := by
    refine eval_orthProjLRStep_eq_of_colRange_le Y 0 (by decide) 1 hQ₀ ?_
    intro v hv
    obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
    rw [← mulVec_mulVec]
    exact hcol (mem_colRange_iff.mpr ⟨_, rfl⟩)
  refine ⟨Y, Q₀, hY, hQ₀, hcol, heval_ok, ?_⟩
  let Y_bad := updateCorePair Y 0 (by decide) 1 Q₀
    ((Q₀ * Q₀ᵀ).submatrix (fun i ↦ (0, i)) (fun j ↦ (0, j)) * coreHorizUnfold Y 1 (by decide))
  intro hbad
  have hval := congr_fun hbad (fun _ ↦ 0)
  have hYval : Y.eval (fun _ ↦ 0) = 2 := by
    rw [Y.eval_def, Y.prefixMat_succ, Y.prefixMat_succ, Y.prefixMat_zero]
    simp [Y, Matrix.mul_apply, TTDecomposition.slice_apply]
  have hr1 : updateBondRank (fun _ : Fin 3 ↦ 1) 0 (by decide) 1 ⟨1, by decide⟩ = 1 :=
    updateBondRank_self (fun _ : Fin 3 ↦ 1) 0 (by decide) 1 rfl
  have hBadVal : Y_bad.eval (fun _ ↦ 0) = 1 := by
    rw [Y_bad.eval_def, Y_bad.prefixMat_succ, Y_bad.prefixMat_succ, Y_bad.prefixMat_zero]
    simp only [Matrix.one_mul, Matrix.mul_apply, TTDecomposition.slice_apply]
    rw [← (finCongr hr1).symm.sum_comp, Fin.sum_univ_one]
    dsimp only [Y_bad]
    rw [updateCorePair_cores_curr, updateCorePair_cores_succ]
    simp [Y, Q₀, Matrix.mul_apply]
  linarith
end OrthRandBaseline

/-! ### 2. TT partial contractions, Randomize-then-Orthogonalize, and core variance scaling -/

section RandOrthBaseline
variable {d : ℕ} {n : Fin d → ℕ} {r ℓ : Fin (d + 1) → ℕ}

/-- Mode-3 contraction core `Z_k = X_k ×_3 W` whose vertical unfolding is `V(X_k) * W`. -/
@[nolint defsWithUnderscore]
def contractCoreRight {rL m rR ℓR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ)
    (W : Matrix (Fin rR) (Fin ℓR) ℝ) : Fin rL → Fin m → Fin ℓR → ℝ :=
  (vertUnfoldEquiv rL m ℓR ℝ).symm (vertUnfold G * W)

theorem contractCoreRight_def {rL m rR ℓR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ)
    (W : Matrix (Fin rR) (Fin ℓR) ℝ) :
    contractCoreRight G W = (vertUnfoldEquiv rL m ℓR ℝ).symm (vertUnfold G * W) := by rfl

@[simp, grind =] theorem vertUnfold_contractCoreRight {rL m rR ℓR : ℕ}
    (G : Fin rL → Fin m → Fin rR → ℝ) (W : Matrix (Fin rR) (Fin ℓR) ℝ) :
    vertUnfold (contractCoreRight G W) = vertUnfold G * W := by
  rw [contractCoreRight_def, vertUnfold_vertUnfoldEquiv_symm]

private lemma horizUnfold_contractCoreRight_mul_transpose {rL m rR ℓL ℓR : ℕ}
    (G₁ : Fin rL → Fin m → Fin rR → ℝ) (G₂ : Fin ℓL → Fin m → Fin ℓR → ℝ)
    (W : Matrix (Fin rR) (Fin ℓR) ℝ) :
    horizUnfold (contractCoreRight G₁ W) * (horizUnfold G₂)ᵀ =
      horizUnfold G₁ * (W ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) * (horizUnfold G₂)ᵀ := by
  ext α δ
  simp only [contractCoreRight, Matrix.mul_apply, Fintype.sum_prod_type, horizUnfold_apply,
    vertUnfoldEquiv_symm_apply, vertUnfold_apply, transpose_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single j
    (fun i _ hij ↦ by
      change G₁ α i β * (W β γ * (1 : Matrix (Fin m) (Fin m) ℝ) i j) = 0
      rw [one_apply_ne hij, mul_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  change G₁ α j β * W β γ = G₁ α j β * (W β γ * (1 : Matrix (Fin m) (Fin m) ℝ) j j)
  rw [one_apply_eq, mul_one]

/-- Right-to-left TT partial contractions between two TT decompositions `X` and `R`. -/
@[nolint defsWithUnderscore]
def ttPartialContractionsRL (X : TTDecomposition d n r ℝ) (R : TTDecomposition d n ℓ ℝ)
    (k : ℕ) (hk : k ≤ d) : Matrix (Fin (r ⟨k, by omega⟩)) (Fin (ℓ ⟨k, by omega⟩)) ℝ :=
  if hlt : k < d then
    horizUnfold (contractCoreRight (X.cores ⟨k, hlt⟩) (ttPartialContractionsRL X R (k + 1) hlt)) *
      (coreHorizUnfold R k hlt)ᵀ
  else
    of fun α γ ↦ if α.1 = 0 ∧ γ.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega

@[simp, grind =] theorem ttPartialContractionsRL_last (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) :
    ttPartialContractionsRL X R d le_rfl = of fun α γ ↦ if α.1 = 0 ∧ γ.1 = 0 then 1 else 0 := by
  rw [ttPartialContractionsRL]; simp

@[simp, grind =] theorem ttPartialContractionsRL_step (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) (k : ℕ) (hk : k < d) :
    ttPartialContractionsRL X R k hk.le =
      horizUnfold (contractCoreRight (X.cores ⟨k, hk⟩) (ttPartialContractionsRL X R (k + 1) hk)) *
        (coreHorizUnfold R k hk)ᵀ := by
  rw [ttPartialContractionsRL]; simp [hk]

/-- Last-core initialization `W_{d-1} = H(X_d) * H(R_d)ᵀ` when both right boundary ranks are `1`. -/
theorem ttPartialContractionsRL_pred_last (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) (hd : 0 < d) (hrd : r (Fin.last d) = 1)
    (hℓd : ℓ (Fin.last d) = 1) :
    ttPartialContractionsRL X R (d - 1) (by omega) =
      (coreHorizUnfold X (d - 1) (by omega)).submatrix id
        (fun i ↦ (⟨0, by
          have h : r ⟨d - 1 + 1, by omega⟩ = r (Fin.last d) :=
            congr_arg r (Fin.ext (by dsimp; omega))
          omega⟩, i)) *
      ((coreHorizUnfold R (d - 1) (by omega)).submatrix id
        (fun i ↦ (⟨0, by
          have h : ℓ ⟨d - 1 + 1, by omega⟩ = ℓ (Fin.last d) :=
            congr_arg ℓ (Fin.ext (by dsimp; omega))
          omega⟩, i)))ᵀ := by
  have hlt : d - 1 < d := by omega
  have heq : ttPartialContractionsRL X R (d - 1 + 1) hlt =
      of fun α γ ↦ if α.1 = 0 ∧ γ.1 = 0 then 1 else 0 := by
    rw [ttPartialContractionsRL]; simp [show ¬ d - 1 + 1 < d by omega]
  have hr_last : r ⟨d - 1 + 1, by omega⟩ = 1 :=
    (congr_arg r (Fin.ext (by dsimp; omega))).trans hrd
  have hℓ_last : ℓ ⟨d - 1 + 1, by omega⟩ = 1 :=
    (congr_arg ℓ (Fin.ext (by dsimp; omega))).trans hℓd
  rw [ttPartialContractionsRL_step X R (d - 1) hlt, heq]
  ext α δ
  simp only [contractCoreRight, Matrix.mul_apply, Fintype.sum_prod_type, horizUnfold_apply,
    vertUnfoldEquiv_symm_apply, vertUnfold_apply, transpose_apply, submatrix_apply, id_eq, of_apply]
  have hr' : r (⟨d - 1, hlt⟩ : Fin d).succ = 1 :=
    (congr_arg r (Fin.ext (by dsimp; omega))).trans hrd
  let zℓ : Fin (ℓ ⟨d - 1 + 1, by omega⟩) := Fin.cast hℓ_last.symm 0
  let zr : Fin (r (⟨d - 1, hlt⟩ : Fin d).succ) := Fin.cast hr'.symm 0
  rw [Finset.sum_eq_single zℓ
    (fun x _ hx ↦ False.elim (hx (Fin.ext (by have h := x.2.trans_eq hℓ_last; omega))))
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single zr
    (fun x _ hx ↦ False.elim (hx (Fin.ext (by have h := x.2.trans_eq hr'; omega))))
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hzℓ_val : (zℓ : ℕ) = 0 := rfl
  have hzr_val : (zr : ℕ) = 0 := rfl
  simp only [hzℓ_val, hzr_val, and_self, ↓reduceIte, mul_one]
  exact congr_arg₂ (· * ·) (congr_arg (X.cores ⟨d - 1, hlt⟩ α i) (Fin.ext rfl))
    (congr_arg (R.cores ⟨d - 1, hlt⟩ δ i) (Fin.ext rfl))

/-- Sequential TT partial contractions equal
`suffixHorizUnfold X k hk * (suffixHorizUnfold R k hk)ᵀ`. -/
theorem ttPartialContractionsRL_eq_mul_transpose (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) (k : ℕ) (hk : k ≤ d) :
    ttPartialContractionsRL X R k hk =
      suffixHorizUnfold X k hk * (suffixHorizUnfold R k hk)ᵀ := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α γ
    let I₀ : TTSuffixIdx n k := fun j ↦ False.elim (by have := j.2; omega)
    rw [ttPartialContractionsRL_last, of_apply, Matrix.mul_apply,
      Finset.sum_eq_single I₀
        (fun _ _ hg ↦ (hg (funext fun j ↦ False.elim (by have := j.2; omega))).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      transpose_apply, suffixHorizUnfold_last, suffixHorizUnfold_last]
    by_cases hα : α.1 = 0 <;> by_cases hγ : γ.1 = 0 <;> simp [hα, hγ]
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [ttPartialContractionsRL_step X R k hlt, ih (k + 1) hlt (by omega),
      horizUnfold_contractCoreRight_mul_transpose,
      suffixHorizUnfold_eq_mul_kronecker X k hlt, suffixHorizUnfold_eq_mul_kronecker R k hlt]
    have hsub :
        (coreHorizUnfold X k hlt * (suffixHorizUnfold X (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ))).submatrix
          id (suffixIdxConsEquiv n k hlt) *
        ((coreHorizUnfold R k hlt * (suffixHorizUnfold R (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ))).submatrix
          id (suffixIdxConsEquiv n k hlt))ᵀ =
        (coreHorizUnfold X k hlt * (suffixHorizUnfold X (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ))) *
        (coreHorizUnfold R k hlt * (suffixHorizUnfold R (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ)))ᵀ := by
      ext α δ
      simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, id_eq]
      exact (suffixIdxConsEquiv n k hlt).sum_comp fun y ↦
        (coreHorizUnfold X k hlt * (suffixHorizUnfold X (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ))) α y *
        (coreHorizUnfold R k hlt * (suffixHorizUnfold R (k + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ))) δ y
    rw [hsub, transpose_mul, ← kroneckerMap_transpose, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (suffixHorizUnfold X (k + 1) hlt ⊗ₖ
        (1 : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) ℝ)),
      ← mul_kronecker_mul, Matrix.mul_one]

/-- Randomize-then-Orthogonalize TT-rounding contracting `X` against a sketch TT tensor `R` via
`ttPartialContractionsRL` followed by a left-to-right QR projection sweep. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrth (X : TTDecomposition d n r ℝ) (R : TTDecomposition d n ℓ ℝ) :
    TTDecomposition d n (orthProjLRSweepRank n r ℓ) ℝ :=
  orthProjLRSweep X ℓ (fun m hm ↦ ttPartialContractionsRL X R (m + 1) hm.le)

theorem ttRoundingRandOrth_def (X : TTDecomposition d n r ℝ) (R : TTDecomposition d n ℓ ℝ) :
    ttRoundingRandOrth X R =
      orthProjLRSweep X ℓ (fun m hm ↦ ttPartialContractionsRL X R (m + 1) hm.le) := by rfl

/-- `ttRoundingRandOrth` produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRoundingRandOrth (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) :
    IsLeftOrthogonalTT (ttRoundingRandOrth X R) :=
  isLeftOrthogonalTT_orthProjLRSweep X ℓ _

/-- Every interior bond rank of `ttRoundingRandOrth` is bounded by `ℓ j`. -/
theorem ttRoundingRandOrth_rank_le (j : Fin (d + 1)) (hj0 : 0 < j.1) (hjd : j.1 < d) :
    orthProjLRSweepRank n r ℓ j ≤ ℓ j :=
  orthProjLRSweepRank_le n r ℓ j hj0 hjd

/-- Mode-`m` sketch identity `S_m = V(Y_m) * H(X_{m+1:d}) * H(R_{m+1:d})ᵀ` in
Randomize-then-Orthogonalize. -/
theorem randOrthSketch_eq_mul_suffixHorizUnfold_transpose (X : TTDecomposition d n r ℝ)
    (R : TTDecomposition d n ℓ ℝ) (m : ℕ) (hm : m + 1 < d) :
    orthProjLRSketch X ℓ (fun i hi ↦ ttPartialContractionsRL X R (i + 1) hi.le) m hm =
      orthProjLRVertUnfold X ℓ (fun i hi ↦ ttPartialContractionsRL X R (i + 1) hi.le) m hm *
        suffixHorizUnfold X (m + 1) hm.le * (suffixHorizUnfold R (m + 1) hm.le)ᵀ := by
  rw [orthProjLRSketch_def, ttPartialContractionsRL_eq_mul_transpose, Matrix.mul_assoc]

/-- Exact recovery for `ttRoundingRandOrth` when every mode's TT sketch spans `colRange` of
`V(Y_m) * H(X_{m+1:d})`. -/
theorem eval_ttRoundingRandOrth_eq_of_colRange_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (X : TTDecomposition d n r ℝ) (R : TTDecomposition d n ℓ ℝ)
    (hcol : ∀ (m : ℕ) (hm : m + 1 < d),
      colRange (orthProjLRVertUnfold X ℓ
        (fun i hi ↦ ttPartialContractionsRL X R (i + 1) hi.le) m hm *
        suffixHorizUnfold X (m + 1) hm.le) ≤
        colRange (orthProjLRSketch X ℓ
          (fun i hi ↦ ttPartialContractionsRL X R (i + 1) hi.le) m hm)) :
    (ttRoundingRandOrth X R).eval = X.eval :=
  eval_orthProjLRSweep_eq_of_colRange_le X ℓ _ hcol

/-- Gaussian TT core scaled by `1 / √(ℓL * nk * ℓR)` so that entries have variance
`1 / (ℓL * nk * ℓR)` and expected squared Frobenius norm `1`. -/
@[nolint defsWithUnderscore]
noncomputable def scaledGaussianCore {ℓL nk ℓR : ℕ}
    (ω : Fin ℓL × Fin nk × Fin ℓR → ℝ) : Fin ℓL → Fin nk → Fin ℓR → ℝ :=
  fun α i β ↦ (1 / Real.sqrt ((ℓL : ℝ) * nk * ℓR)) * ω (α, i, β)

theorem scaledGaussianCore_def {ℓL nk ℓR : ℕ} (ω : Fin ℓL × Fin nk × Fin ℓR → ℝ) :
    scaledGaussianCore ω =
      fun α i β ↦ (1 / Real.sqrt ((ℓL : ℝ) * nk * ℓR)) * ω (α, i, β) := by rfl

@[simp, grind =] theorem scaledGaussianCore_apply {ℓL nk ℓR : ℕ}
    (ω : Fin ℓL × Fin nk × Fin ℓR → ℝ) (α : Fin ℓL) (i : Fin nk) (β : Fin ℓR) :
    scaledGaussianCore ω α i β = (1 / Real.sqrt ((ℓL : ℝ) * nk * ℓR)) * ω (α, i, β) := by rfl

/-- Each entry of `scaledGaussianCore` has mean `0` and second moment `1 / (ℓL * nk * ℓR)` under
i.i.d. standard Gaussian entries (`0 < ℓL`, `0 < nk`, `0 < ℓR`). -/
theorem scaledGaussianCore_entry_second_moment {ℓL nk ℓR : ℕ}
    (hL : 0 < ℓL) (hn : 0 < nk) (hR : 0 < ℓR)
    (α : Fin ℓL) (i : Fin nk) (β : Fin ℓR) :
    let μ := Measure.pi fun _ : Fin ℓL × Fin nk × Fin ℓR ↦ gaussianReal 0 1
    (∫ ω, scaledGaussianCore ω α i β ∂μ = 0) ∧
      (∫ ω, (scaledGaussianCore ω α i β) ^ 2 ∂μ = 1 / ((ℓL : ℝ) * nk * ℓR)) := by
  let ν : Fin ℓL × Fin nk × Fin ℓR → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let μ := Measure.pi ν
  let p : Fin ℓL × Fin nk × Fin ℓR := (α, i, β)
  have hmp := measurePreserving_eval ν p
  have hmeas := (measurable_pi_apply p).aemeasurable (μ := μ)
  have hpos : (0 : ℝ) < (ℓL : ℝ) * nk * ℓR := by positivity
  refine ⟨?_, ?_⟩
  · change ∫ ω, (1 / Real.sqrt ((ℓL : ℝ) * nk * ℓR)) * ω p ∂μ = 0
    rw [integral_const_mul, ← integral_map hmeas continuous_id'.aestronglyMeasurable,
      hmp.map_eq, integral_id_gaussianReal, mul_zero]
  · simp_rw [scaledGaussianCore_apply, mul_pow, one_div, inv_pow, Real.sq_sqrt hpos.le]
    have hsq : ∫ ω, ω p ^ 2 ∂μ = 1 := by
      have h1 := integral_map hmeas (continuous_pow 2).aestronglyMeasurable
      rw [hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal] at h1
      norm_num at h1
      exact h1.symm
    change ∫ ω, ((ℓL : ℝ) * nk * ℓR)⁻¹ * ω p ^ 2 ∂μ = ((ℓL : ℝ) * nk * ℓR)⁻¹
    rw [integral_const_mul, hsq, mul_one]

/-- Expected squared Frobenius norm of a `1 / √(ℓL * nk * ℓR)`-scaled standard Gaussian core
equals `1`. -/
theorem scaledGaussianCore_frobenius_sq_expectation {ℓL nk ℓR : ℕ}
    (hL : 0 < ℓL) (hn : 0 < nk) (hR : 0 < ℓR) :
    ∫ ω, ‖vertUnfold (scaledGaussianCore ω)‖ ^ 2
        ∂(Measure.pi fun _ : Fin ℓL × Fin nk × Fin ℓR ↦ gaussianReal 0 1) = 1 := by
  let ν : Fin ℓL × Fin nk × Fin ℓR → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let μ := Measure.pi ν
  have hL2 (p : Fin ℓL × Fin nk × Fin ℓR) : MemLp (Function.eval p) 2 μ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval ν p)
  have hexp (ω : Fin ℓL × Fin nk × Fin ℓR → ℝ) :
      ‖vertUnfold (scaledGaussianCore ω)‖ ^ 2 =
        ∑ p : Fin ℓL × Fin nk × Fin ℓR, (scaledGaussianCore ω p.1 p.2.1 p.2.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Fintype.sum_prod_type, vertUnfold_apply, sq]
    exact Finset.sum_comm
  simp_rw [hexp]
  change ∫ ω, ∑ p : Fin ℓL × Fin nk × Fin ℓR, (scaledGaussianCore ω p.1 p.2.1 p.2.2) ^ 2 ∂μ = 1
  rw [integral_finsetSum Finset.univ fun p _ ↦ by
    simp_rw [scaledGaussianCore_apply, mul_pow]
    exact ((hL2 p).integrable_sq).const_mul _]
  have hterm (p : Fin ℓL × Fin nk × Fin ℓR) :
      ∫ ω, (scaledGaussianCore ω p.1 p.2.1 p.2.2) ^ 2 ∂μ = 1 / ((ℓL : ℝ) * nk * ℓR) :=
    (scaledGaussianCore_entry_second_moment hL hn hR p.1 p.2.1 p.2.2).2
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hne : ((ℓL : ℝ) * nk * ℓR) ≠ 0 := by positivity
  field_simp [hne]
end RandOrthBaseline

end Papers.arxiv_2511_03598

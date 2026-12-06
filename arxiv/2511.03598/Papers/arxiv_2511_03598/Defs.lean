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

public import PaperLib.LinearAlgebra.Matrix.KhatriRao
public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tensor-Train Unfoldings, Thin QR, and Adjacent-Core Updates

Core and multi-core tensor-train unfoldings, Kronecker factorizations, thin and economy QR
decompositions, and adjacent-core bond updates from Sections 2.1–2.3 of Al Daas, Ballard,
Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under standard Lean
axioms.

## Main declarations

- `vertUnfold`, `horizUnfold`, `vertUnfoldEquiv`, `horizUnfoldEquiv`, `IsRightOrthonormalHoriz`,
  `IsLeftOrthogonalTT`, `IsRightOrthogonalTT`: single-core unfoldings and TT orthogonality.
- `prefixVertUnfold`, `suffixHorizUnfold`, `ttUnfold_eval_eq_mul`, `ttUnfold_eval_eq_four_factors`,
  `ttUnfold_eval_eq_multi_factors`, `exists_ttUnfold_ne_unrepaired_four_factors`,
  `frobenius_norm_first_core_eq_of_isRightOrthogonalTT`: multi-core unfoldings and Kronecker laws.
- `colRange`, `thinQRQ`, `thinQRR`, `econQRQ`, `econQRR`: thin and economy QR decompositions.
- `updateBondRank`, `updateCorePair`, `updateCorePair_eval`: adjacent-core TT bond updates.

## Source correspondence

- `main.tex` lines 80–146.

## Formalization Notes

- Equation (2.3) (`main.tex:122-124`) writes `\mathcal{H}(\mathcal{X}_{k+1:d})`
  instead of `\mathcal{H}(\mathcal{X}_{k+2:d})` in the fourth factor;
  `exists_ttUnfold_ne_unrepaired_four_factors` exhibits a rank-1 counterexample and
  `ttUnfold_eval_eq_four_factors` proves the repaired identity.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Core horizontal and vertical unfoldings and TT orthogonality -/

section CoreUnfoldings
variable {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R)
/-- Vertical unfolding of a 3-way core `G`, stacking lateral slices vertically over `Fin m`. -/
@[nolint defsWithUnderscore]
def vertUnfold : Matrix (Fin m × Fin rL) (Fin rR) R := of fun p β ↦ G p.2 p.1 β
theorem vertUnfold_def : vertUnfold G = of fun p β ↦ G p.2 p.1 β := by rfl
@[simp, grind =] theorem vertUnfold_apply (p β) : vertUnfold G p β = G p.2 p.1 β := by rfl
/-- Horizontal unfolding of a 3-way core `G`, indexed on columns by `Fin rR × Fin m`. -/
@[nolint defsWithUnderscore]
def horizUnfold : Matrix (Fin rL) (Fin rR × Fin m) R := of fun α p ↦ G α p.2 p.1
theorem horizUnfold_def : horizUnfold G = of fun α p ↦ G α p.2 p.1 := by rfl
@[simp, grind =] theorem horizUnfold_apply (α p) : horizUnfold G α p = G α p.2 p.1 := by rfl
/-- Linear equivalence identifying 3-way cores with their vertical unfoldings. -/
@[nolint defsWithUnderscore]
def vertUnfoldEquiv (rL m rR : ℕ) (R : Type*) [Semiring R] :
    (Fin rL → Fin m → Fin rR → R) ≃ₗ[R] Matrix (Fin m × Fin rL) (Fin rR) R where
  toFun := vertUnfold; invFun M α i β := M (i, α) β
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
/-- Linear equivalence identifying 3-way cores with their horizontal unfoldings. -/
@[nolint defsWithUnderscore]
def horizUnfoldEquiv (rL m rR : ℕ) (R : Type*) [Semiring R] :
    (Fin rL → Fin m → Fin rR → R) ≃ₗ[R] Matrix (Fin rL) (Fin rR × Fin m) R where
  toFun := horizUnfold; invFun M α i β := M α (β, i)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
variable [Semiring R]
@[simp, grind =] theorem vertUnfoldEquiv_apply :
    vertUnfoldEquiv rL m rR R G = vertUnfold G := by rfl
@[simp, grind =] theorem vertUnfoldEquiv_symm_apply (M) (α i β) :
    (vertUnfoldEquiv rL m rR R).symm M α i β = M (i, α) β := by rfl
@[simp, grind =] theorem vertUnfold_vertUnfoldEquiv_symm (M) :
    vertUnfold ((vertUnfoldEquiv rL m rR R).symm M) = M := by rfl
@[simp, grind =] theorem horizUnfoldEquiv_apply :
    horizUnfoldEquiv rL m rR R G = horizUnfold G := by rfl
@[simp, grind =] theorem horizUnfoldEquiv_symm_apply (M) (α i β) :
    (horizUnfoldEquiv rL m rR R).symm M α i β = M α (β, i) := by rfl
@[simp, grind =] theorem horizUnfold_horizUnfoldEquiv_symm (M) :
    horizUnfold ((horizUnfoldEquiv rL m rR R).symm M) = M := by rfl
theorem horizUnfold_mode1_mul {rL' : ℕ} (M : Matrix (Fin rL') (Fin rL) R) :
    M * horizUnfold G = horizUnfold (fun β i γ ↦ ∑ α, M β α * G α i γ) := by
  ext β ⟨γ, i⟩; simp [Matrix.mul_apply]
theorem vertUnfold_mul_right {rR' : ℕ} (N : Matrix (Fin rR) (Fin rR') R) :
    vertUnfold G * N = vertUnfold (fun α i γ ↦ ∑ β, G α i β * N β γ) := by
  ext ⟨i, α⟩ γ; simp [Matrix.mul_apply]
theorem vertUnfold_mul_horizUnfold_apply {r₀ n₁ r₁ n₂ r₂ : ℕ}
    (G₁ : Fin r₀ → Fin n₁ → Fin r₁ → R) (G₂ : Fin r₁ → Fin n₂ → Fin r₂ → R) (i₁ α γ i₂) :
    (vertUnfold G₁ * horizUnfold G₂) (i₁, α) (γ, i₂) = ∑ β, G₁ α i₁ β * G₂ β i₂ γ := by
  simp [Matrix.mul_apply]
/-- Right-orthonormality predicate `horizUnfold G * (horizUnfold G)ᵀ = 1` on a 3-way core. -/
@[nolint defsWithUnderscore]
def IsRightOrthonormalHoriz : Prop := horizUnfold G * (horizUnfold G)ᵀ = 1
theorem isRightOrthonormalHoriz_def :
    IsRightOrthonormalHoriz G ↔ horizUnfold G * (horizUnfold G)ᵀ = 1 := by rfl
@[simp, grind =] theorem isRightOrthonormalHoriz_iff {G : Fin rL → Fin m → Fin rR → R} :
    IsRightOrthonormalHoriz G ↔ horizUnfold G * (horizUnfold G)ᵀ = 1 := by rfl
theorem isRightOrthonormalHoriz_iff_transpose_isOrthonormalCols {G : Fin rL → Fin m → Fin rR → R} :
    IsRightOrthonormalHoriz G ↔ (horizUnfold G)ᵀ.IsOrthonormalCols := by
  rw [isRightOrthonormalHoriz_iff, isOrthonormalCols_iff, transpose_transpose]
end CoreUnfoldings

section TTOrthogonality
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} (T : TTDecomposition d n r R)
/-- Vertical unfolding of core `k < d` of `T` with explicit bond indices `k` and `k + 1`. -/
@[nolint defsWithUnderscore]
abbrev coreVertUnfold (k : ℕ) (hk : k < d) :
    Matrix (Fin (n ⟨k, hk⟩) × Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) R :=
  vertUnfold (T.cores ⟨k, hk⟩)
/-- Horizontal unfolding of core `k < d` of `T` with explicit bond indices `k` and `k + 1`. -/
@[nolint defsWithUnderscore]
abbrev coreHorizUnfold (k : ℕ) (hk : k < d) :
    Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩) × Fin (n ⟨k, hk⟩)) R :=
  horizUnfold (T.cores ⟨k, hk⟩)
variable [Semiring R]
/-- Left-orthogonality of a TT decomposition: interior cores have orthonormal columns. -/
@[nolint defsWithUnderscore]
def IsLeftOrthogonalTT : Prop :=
  ∀ k : Fin d, k.1 + 1 < d → (vertUnfold (T.cores k)).IsOrthonormalCols
theorem isLeftOrthogonalTT_def : IsLeftOrthogonalTT T ↔
    ∀ k : Fin d, k.1 + 1 < d → (vertUnfold (T.cores k)).IsOrthonormalCols := by rfl
@[simp, grind =] theorem isLeftOrthogonalTT_iff {T : TTDecomposition d n r R} :
    IsLeftOrthogonalTT T ↔
      ∀ k : Fin d, k.1 + 1 < d → (vertUnfold (T.cores k)).IsOrthonormalCols := by rfl
/-- Right-orthogonality of a TT decomposition: trailing cores have orthonormal rows. -/
@[nolint defsWithUnderscore]
def IsRightOrthogonalTT : Prop := ∀ k : Fin d, 0 < k.1 → IsRightOrthonormalHoriz (T.cores k)
theorem isRightOrthogonalTT_def :
    IsRightOrthogonalTT T ↔ ∀ k : Fin d, 0 < k.1 → IsRightOrthonormalHoriz (T.cores k) := by rfl
@[simp, grind =] theorem isRightOrthogonalTT_iff {T : TTDecomposition d n r R} :
    IsRightOrthogonalTT T ↔ ∀ k : Fin d, 0 < k.1 → IsRightOrthonormalHoriz (T.cores k) := by rfl
end TTOrthogonality

/-! ### 2. Multi-core prefix and suffix unfoldings and Kronecker factorizations -/

section MultiCoreUnfoldings
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
private lemma fin_dep_val_eq {α : Type*} {m : α → ℕ} {a b : α} (f : ∀ x, Fin (m x)) (h : a = b) :
    (f a : ℕ) = f b := by subst h; rfl
private lemma isOrthonormalCols_of_equiv {α α' β β' S : Type*} [Fintype α] [Fintype α']
    [DecidableEq β] [DecidableEq β'] [CommSemiring S] (e₁ : α' ≃ α) (e₂ : β' ≃ β)
    {M : Matrix α β S} {N : Matrix α' β' S} (hMN : ∀ i j, N i j = M (e₁ i) (e₂ j))
    (hM : M.IsOrthonormalCols) : N.IsOrthonormalCols := by
  rw [show N = M.submatrix e₁ e₂ from ext hMN, isOrthonormalCols_iff]; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, e₂.injective.eq_iff] using
    congr_fun (congr_fun (isOrthonormalCols_iff.mp (hM.submatrix_left e₁)) (e₂ i)) (e₂ j)
/-- Row-index splitting `TTPrefixIdx n (k + 1) hk ≃ Fin (n ⟨k, hk⟩) × TTPrefixIdx n k _`. -/
@[nolint defsWithUnderscore]
def prefixIdxSuccEquiv (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    TTPrefixIdx n (k + 1) hk ≃ Fin (n ⟨k, hk⟩) × TTPrefixIdx n k (Nat.le_of_succ_le hk) where
  toFun I := (I (Fin.last k), fun i : Fin k ↦ I i.castSucc)
  invFun p := Fin.snoc (α := fun i : Fin (k + 1) ↦ Fin (n (Fin.castLE hk i))) p.2 p.1
  left_inv := Fin.snoc_init_self
  right_inv := fun ⟨x, J⟩ ↦ Prod.ext
    (Fin.snoc_last (α := fun i : Fin (k + 1) ↦ Fin (n (Fin.castLE hk i))) x J) (funext fun i ↦
      Fin.snoc_castSucc (α := fun j : Fin (k + 1) ↦ Fin (n (Fin.castLE hk j))) x J i)
@[simp, grind =] theorem prefixIdxSuccEquiv_apply (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) (I) :
    prefixIdxSuccEquiv n k hk I = (I (Fin.last k), fun i : Fin k ↦ I i.castSucc) := by rfl
@[simp, grind =] theorem prefixIdxSuccEquiv_symm_apply (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d)
    (p) : (prefixIdxSuccEquiv n k hk).symm p =
      Fin.snoc (α := fun i : Fin (k + 1) ↦ Fin (n (Fin.castLE hk i))) p.2 p.1 := by rfl
/-- Column-index splitting `TTSuffixIdx n k ≃ TTSuffixIdx n (k + 1) × Fin (n ⟨k, hk⟩)`. -/
@[nolint defsWithUnderscore]
def suffixIdxConsEquiv (n : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    TTSuffixIdx n k ≃ TTSuffixIdx n (k + 1) × Fin (n ⟨k, hk⟩) where
  toFun I₂ := (fun j ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I₂ ⟨j.1 + 1, by omega⟩),
               Fin.cast (congr_arg n (Fin.ext (Nat.add_zero k))) (I₂ ⟨0, by omega⟩))
  invFun p j := if hj : j.1 = 0 then Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) p.2
                else Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (p.1 ⟨j.1 - 1, by omega⟩)
  left_inv I₂ := funext fun j ↦ by
    by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceDIte] <;> apply Fin.ext <;>
      simp only [Fin.val_cast]
    exacts [fin_dep_val_eq I₂ (Fin.ext hj.symm), fin_dep_val_eq I₂ (Fin.ext (by dsimp; omega))]
  right_inv := fun ⟨J, _⟩ ↦ Prod.ext (funext fun j ↦ Fin.ext (by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Fin.val_cast]
      exact fin_dep_val_eq J (Fin.ext (Nat.add_sub_cancel j.1 1)))) (Fin.ext (by simp))
@[simp, grind =] theorem suffixIdxConsEquiv_apply (n : Fin d → ℕ) (k : ℕ) (hk : k < d) (I₂) :
    suffixIdxConsEquiv n k hk I₂ =
      (fun j ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I₂ ⟨j.1 + 1, by omega⟩),
       Fin.cast (congr_arg n (Fin.ext (Nat.add_zero k))) (I₂ ⟨0, by omega⟩)) := by rfl
@[simp, grind =] theorem suffixIdxConsEquiv_symm_apply (n : Fin d → ℕ) (k : ℕ) (hk : k < d) (p j) :
    (suffixIdxConsEquiv n k hk).symm p j =
      if hj : j.1 = 0 then Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) p.2
      else Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (p.1 ⟨j.1 - 1, by omega⟩) := by rfl
section PrefixUnfold
variable [Semiring R] [NeZero (r 0)] (T : TTDecomposition d n r R)
/-- Vertical unfolding of the product of the first `k` cores of `T`. -/
@[nolint defsWithUnderscore]
def prefixVertUnfold :
    (k : ℕ) → (hk : k ≤ d) → Matrix (TTPrefixIdx n k hk) (Fin (r ⟨k, by omega⟩)) R
  | 0, _ =>
      of fun _ β ↦ (1 : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) _ R) ⟨0, NeZero.pos (r 0)⟩ β
  | k + 1, hk => (((1 : Matrix (Fin (n ⟨k, hk⟩)) _ R) ⊗ₖ prefixVertUnfold k (by omega)) *
      coreVertUnfold T k hk).submatrix (prefixIdxSuccEquiv n k hk) id
theorem prefixVertUnfold_zero_def (hk : 0 ≤ d) : prefixVertUnfold T 0 hk =
    of fun _ β ↦ (1 : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) _ R) ⟨0, NeZero.pos (r 0)⟩ β := by
  rfl
@[simp, grind =] theorem prefixVertUnfold_zero (hk : 0 ≤ d) (I₁ β) :
    prefixVertUnfold T 0 hk I₁ β =
      (1 : Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) _ R) ⟨0, NeZero.pos (r 0)⟩ β := by rfl
@[simp, grind =] theorem prefixVertUnfold_succ_eq_kronecker_mul (k : ℕ) (hk : k + 1 ≤ d) :
    prefixVertUnfold T (k + 1) hk = (((1 : Matrix (Fin (n ⟨k, hk⟩)) _ R) ⊗ₖ
      prefixVertUnfold T k (Nat.le_of_succ_le hk)) * coreVertUnfold T k hk).submatrix
        (prefixIdxSuccEquiv n k hk) id := by rfl
@[simp, grind =] theorem prefixVertUnfold_fst_ttSplitEquiv (k : ℕ) (hk : k ≤ d)
    (I : ∀ p, Fin (n p)) (β) : prefixVertUnfold T k hk (ttSplitEquiv n k hk I).1 β =
      T.prefixMat k hk I ⟨0, NeZero.pos (r 0)⟩ β := by
  induction k with
  | zero => rw [prefixVertUnfold_zero, T.prefixMat_zero]
  | succ k ih =>
    rw [prefixVertUnfold_succ_eq_kronecker_mul, submatrix_apply, id_eq, prefixIdxSuccEquiv_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, T.prefixMat_succ, Matrix.mul_apply]
    have h1 : (fun i : Fin k ↦ (ttSplitEquiv n (k + 1) hk I).1 i.castSucc) =
        (ttSplitEquiv n k (by omega) I).1 := funext fun i ↦ by simp [ttSplitEquiv_fst]
    have h2 : (ttSplitEquiv n (k + 1) hk I).1 (Fin.last k) = I ⟨k, hk⟩ := by
      simp [ttSplitEquiv_fst]; rfl
    rw [h1, h2]; refine (Finset.sum_eq_single (I ⟨k, hk⟩)
      (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [kroneckerMap_apply, Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (Finset.sum_congr rfl fun α _ ↦ ?_)
    simp [kroneckerMap_apply, ih (by omega) α, vertUnfold_apply, TTDecomposition.slice_apply]
theorem prefixVertUnfold_eq_prefixMat (k : ℕ) (hk : k ≤ d) (I₁) (I₂ : TTSuffixIdx n k) (β) :
    prefixVertUnfold T k hk I₁ β =
      T.prefixMat k hk ((ttSplitEquiv n k hk).symm (I₁, I₂)) ⟨0, NeZero.pos (r 0)⟩ β := by
  simpa using prefixVertUnfold_fst_ttSplitEquiv T k hk ((ttSplitEquiv n k hk).symm (I₁, I₂)) β
end PrefixUnfold
section SuffixUnfold
variable [Semiring R] (T : TTDecomposition d n r R)
/-- Horizontal unfolding of the product of the last `d - k` cores of `T`. -/
@[nolint defsWithUnderscore]
def suffixHorizUnfold (k : ℕ) (hk : k ≤ d) : Matrix (Fin (r ⟨k, by omega⟩)) (TTSuffixIdx n k) R :=
  if hlt : k < d then (coreHorizUnfold T k hlt * (suffixHorizUnfold (k + 1) hlt ⊗ₖ
      (1 : Matrix (Fin (n ⟨k, hlt⟩)) _ R))).submatrix id (suffixIdxConsEquiv n k hlt)
  else of fun α _ ↦ if α.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega
@[simp, grind =] theorem suffixHorizUnfold_last (α I₂) :
    suffixHorizUnfold T d le_rfl α I₂ = if α.1 = 0 then 1 else 0 := by rw [suffixHorizUnfold]; simp
@[simp, grind =] theorem suffixHorizUnfold_eq_mul_kronecker (k : ℕ) (hk : k < d) :
    suffixHorizUnfold T k hk.le = (coreHorizUnfold T k hk * (suffixHorizUnfold T (k + 1) hk ⊗ₖ
      (1 : Matrix (Fin (n ⟨k, hk⟩)) _ R))).submatrix id (suffixIdxConsEquiv n k hk) := by
  rw [suffixHorizUnfold]; simp [hk]
@[simp, grind =] theorem suffixHorizUnfold_snd_ttSplitEquiv [NeZero (r (Fin.last d))] (k : ℕ)
    (hk : k ≤ d) (I : ∀ p, Fin (n p)) (α) : suffixHorizUnfold T k hk α (ttSplitEquiv n k hk I).2 =
      T.suffixMat k hk I α ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩; induction m generalizing k with
  | zero =>
    obtain rfl : k = d := (by omega); obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    have hlt : k < d := (by omega); obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    have hsuf : suffixIdxConsEquiv n k hlt (ttSplitEquiv n k hlt.le I).2 =
        ((ttSplitEquiv n (k + 1) hlt I).2, I ⟨k, hlt⟩) := by
      refine Prod.ext (funext fun j ↦ Fin.ext ?_) (Fin.ext ?_) <;>
        simp only [suffixIdxConsEquiv_apply, ttSplitEquiv_snd, Fin.val_cast]
      exacts [fin_dep_val_eq I (Fin.ext (by dsimp; omega)),
        fin_dep_val_eq I (Fin.ext (Nat.add_zero k))]
    rw [suffixHorizUnfold_eq_mul_kronecker T k hlt, submatrix_apply, id_eq, hsuf, Matrix.mul_apply,
      Fintype.sum_prod_type, T.suffixMat_eq_slice_mul k hlt, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_eq_single (I ⟨k, hlt⟩) (fun j _ hj ↦ by simp [kroneckerMap_apply, hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [kroneckerMap_apply, ih (k + 1) hlt β (by omega), TTDecomposition.slice_apply]
theorem suffixHorizUnfold_eq_suffixMat [NeZero (r (Fin.last d))] (k : ℕ) (hk : k ≤ d)
    (I₁ : TTPrefixIdx n k hk) (I₂ α) : suffixHorizUnfold T k hk α I₂ =
      T.suffixMat k hk ((ttSplitEquiv n k hk).symm (I₁, I₂)) α ⟨0, NeZero.pos (r (Fin.last d))⟩ :=
  by simpa using suffixHorizUnfold_snd_ttSplitEquiv T k hk ((ttSplitEquiv n k hk).symm (I₁, I₂)) α
/-- Alias for the recursive multi-core horizontal Kronecker expansion `suffixHorizUnfold`. -/
@[nolint defsWithUnderscore]
abbrev suffixCoreExpansion (j : ℕ) (hj : j ≤ d) :
    Matrix (Fin (r ⟨j, by omega⟩)) (TTSuffixIdx n j) R := suffixHorizUnfold T j hj
end SuffixUnfold
section UnfoldFactorizations
variable [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
theorem ttUnfold_eval_eq_mul (k : ℕ) (hk : k ≤ d) :
    ttUnfold k hk T.eval = prefixVertUnfold T k hk * suffixHorizUnfold T k hk := by
  ext I₁ I₂; rw [ttUnfold_apply, Matrix.mul_apply, T.eval_eq_prefixMat_mul_suffixMat k hk,
    Matrix.mul_apply]; exact Finset.sum_congr rfl fun α _ ↦ by
      rw [prefixVertUnfold_eq_prefixMat T k hk I₁ I₂ α,
        suffixHorizUnfold_eq_suffixMat T k hk I₁ I₂ α]
theorem ttUnfold_eval_eq_four_factors (k : ℕ) (hk : k + 2 ≤ d) :
    ttUnfold (k + 1) (by omega) T.eval =
      ((((1 : Matrix (Fin (n ⟨k, by omega⟩)) _ R) ⊗ₖ prefixVertUnfold T k (by omega)) *
          coreVertUnfold T k (by omega)) * (coreHorizUnfold T (k + 1) hk *
          (suffixHorizUnfold T (k + 2) hk ⊗ₖ (1 : Matrix (Fin (n ⟨k + 1, hk⟩)) _ R)))).submatrix
        (prefixIdxSuccEquiv n k (by omega)) (suffixIdxConsEquiv n (k + 1) hk) := by
  rw [ttUnfold_eval_eq_mul, prefixVertUnfold_succ_eq_kronecker_mul,
    suffixHorizUnfold_eq_mul_kronecker T (k + 1) hk]; ext; simp [Matrix.mul_apply]
theorem ttUnfold_eval_eq_multi_factors (k : ℕ) (hk : k < d) :
    ttUnfold (k + 1) hk T.eval = ((((1 : Matrix (Fin (n ⟨k, hk⟩)) _ R) ⊗ₖ
        prefixVertUnfold T k hk.le) * coreVertUnfold T k hk) *
      suffixCoreExpansion T (k + 1) hk).submatrix (prefixIdxSuccEquiv n k hk) id := by
  rw [ttUnfold_eval_eq_mul, prefixVertUnfold_succ_eq_kronecker_mul]; ext; simp [Matrix.mul_apply]
end UnfoldFactorizations
theorem rank_ttUnfold_eval_le {K : Type*} [Field K] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r K) (k : ℕ) (hk : k ≤ d) :
    (ttUnfold k hk T.eval).rank ≤ r ⟨k, by omega⟩ := by
  rw [ttUnfold_eval_eq_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
theorem frobeniusNorm_ttUnfold_eval [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (k : ℕ) (hk : k ≤ d) :
    ‖ttUnfold k hk T.eval‖ = frobeniusNorm T.eval := frobeniusNorm_ttUnfold k hk T.eval
theorem exists_ttUnfold_ne_unrepaired_four_factors :
    ∃ T : TTDecomposition 2 (fun _ ↦ 1) (fun _ ↦ 1) ℝ, ttUnfold 1 (by decide) T.eval 0 0 ≠
      ((((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ prefixVertUnfold T 0 (by decide)) *
          coreVertUnfold T 0 (by decide)) * (coreHorizUnfold T 1 (by decide) *
          (suffixHorizUnfold T 1 (by decide) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ))))
        (prefixIdxSuccEquiv (fun _ : Fin 2 ↦ 1) 0 (by decide) 0) (0, 0) := by
  let T₀ : TTDecomposition 2 (fun _ ↦ 1) (fun _ ↦ 1) ℝ := ⟨fun p _ _ _ ↦ if p = 0 then 1 else 2⟩
  have h00 : (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨0, Nat.zero_lt_one⟩ 0 = 1 := rfl
  refine ⟨T₀, ?_⟩; rw [ttUnfold_apply, T₀.eval_def, T₀.prefixMat_succ, T₀.prefixMat_succ,
    T₀.prefixMat_zero]; simp [T₀, Matrix.mul_apply, TTDecomposition.slice_apply,
      Fintype.sum_prod_type, h00]
theorem isOrthonormalCols_prefixVertUnfold [CommSemiring R] [NeZero (r 0)] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (horth : ∀ j : Fin d, j.1 < k → (vertUnfold (T.cores j)).IsOrthonormalCols) :
    (prefixVertUnfold T k hk).IsOrthonormalCols := by
  induction k with
  | zero =>
    rw [isOrthonormalCols_iff]; ext α β; rw [Matrix.mul_apply, Finset.sum_eq_single
      (fun i : Fin 0 ↦ i.elim0) (fun _ _ hg ↦ (hg (funext fun i ↦ i.elim0)).elim)
      (fun h ↦ absurd (Finset.mem_univ _) h), transpose_apply, prefixVertUnfold_zero,
      prefixVertUnfold_zero]
    have hr0' : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr0
    rw [show α = ⟨0, NeZero.pos (r 0)⟩ from Fin.ext (by omega),
      show β = ⟨0, NeZero.pos (r 0)⟩ from Fin.ext (by omega), one_apply_eq, mul_one]
  | succ k ih => exact (((ih (by omega) fun j hj ↦ horth j (by omega)).one_kronecker).mul
      (horth ⟨k, hk⟩ (Nat.lt_succ_self k))).submatrix_left _
theorem isOrthonormalCols_prefixVertUnfold_of_isLeftOrthogonalTT [CommSemiring R] [NeZero (r 0)]
    (hr0 : r 0 = 1) {T : TTDecomposition d n r R} (hT : IsLeftOrthogonalTT T) (k : ℕ)
    (hk : k < d) : (prefixVertUnfold T k hk.le).IsOrthonormalCols :=
  isOrthonormalCols_prefixVertUnfold hr0 T k hk.le fun j hj ↦ hT j (by omega)
theorem suffixHorizUnfold_mul_transpose_eq_one [CommSemiring R] [NeZero (r (Fin.last d))]
    (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (horth : ∀ j : Fin d, k ≤ j.1 → IsRightOrthonormalHoriz (T.cores j)) :
    suffixHorizUnfold T k hk * (suffixHorizUnfold T k hk)ᵀ = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩; induction m generalizing k with
  | zero =>
    obtain rfl : k = d := (by omega); obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α β; have hrd' : r ⟨k, Nat.lt_succ_self k⟩ = 1 := hrd
    obtain rfl : α = ⟨0, NeZero.pos (r (Fin.last k))⟩ := Fin.ext (by omega)
    obtain rfl : β = ⟨0, NeZero.pos (r (Fin.last k))⟩ := Fin.ext (by omega)
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ False.elim (by have := i.2; omega))
      (fun _ _ hg ↦ (hg (funext fun i ↦ False.elim (by have := i.2; omega))).elim)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  | succ m ih =>
    have hlt : k < d := by omega
    let S := suffixHorizUnfold T (k + 1) hlt
    let Ik : Matrix (Fin (n ⟨k, hlt⟩)) (Fin (n ⟨k, hlt⟩)) R := 1
    let M := coreHorizUnfold T k hlt * (S ⊗ₖ Ik)
    have hS : S * Sᵀ = 1 := ih (k + 1) hlt (fun j hj ↦ horth j (Nat.le_of_succ_le hj)) (by omega)
    have hKK : (S ⊗ₖ Ik) * (S ⊗ₖ Ik)ᵀ = 1 := by
      rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hS, transpose_one, Matrix.mul_one,
        one_kronecker_one]
    rw [suffixHorizUnfold_eq_mul_kronecker T k hlt]
    refine Eq.trans ?_ (isRightOrthonormalHoriz_iff.mp (horth ⟨k, hlt⟩ le_rfl))
    trans M * Mᵀ
    · ext i j
      change (M.submatrix id (suffixIdxConsEquiv n k hlt) *
        (M.submatrix id (suffixIdxConsEquiv n k hlt))ᵀ) i j = (M * Mᵀ) i j
      simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, id_eq]
      exact (suffixIdxConsEquiv n k hlt).sum_comp fun y ↦ M i y * M j y
    · dsimp only [M]
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S ⊗ₖ Ik), hKK, Matrix.one_mul]
theorem suffixHorizUnfold_mul_transpose_of_isRightOrthogonalTT [CommSemiring R]
    [NeZero (r (Fin.last d))] (hrd : r (Fin.last d) = 1) {T : TTDecomposition d n r R}
    (hT : IsRightOrthogonalTT T) (k : ℕ) (hk0 : 0 < k) (hk : k ≤ d) :
    suffixHorizUnfold T k hk * (suffixHorizUnfold T k hk)ᵀ = 1 :=
  suffixHorizUnfold_mul_transpose_eq_one hrd T k hk fun j hj ↦ hT j (lt_of_lt_of_le hk0 hj)
theorem frobenius_norm_first_core_eq_of_isRightOrthogonalTT (hd : 0 < d) [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {T : TTDecomposition d n r ℝ} (hT : IsRightOrthogonalTT T) :
    ‖vertUnfold (T.cores ⟨0, hd⟩)‖ = frobeniusNorm T.eval := by
  rw [← frobeniusNorm_ttUnfold_eval T 1 hd, ttUnfold_eval_eq_mul,
    ← frobenius_norm_transpose (prefixVertUnfold T 1 hd * suffixHorizUnfold T 1 hd), transpose_mul]
  have hS : (suffixHorizUnfold T 1 hd)ᵀ.IsOrthonormalCols :=
    (isOrthonormalCols_iff.trans (by rw [transpose_transpose])).mpr
      (suffixHorizUnfold_mul_transpose_of_isRightOrthogonalTT hrd hT 1 Nat.zero_lt_one hd)
  rw [hS.frobenius_norm_mul_left, frobenius_norm_transpose, prefixVertUnfold_succ_eq_kronecker_mul]
  have hP0 := isOrthonormalCols_prefixVertUnfold hr0 T 0 (Nat.zero_le d) fun _ hj ↦ by omega
  have hsub {α α' β : Type} [Fintype α] [Fintype α'] [Fintype β] (e : α' ≃ α) (M : Matrix α β ℝ) :
      ‖M.submatrix e id‖ = ‖M‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp_rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    exact e.sum_comp fun a ↦ ∑ b, M a b * M a b)
  rw [hsub (prefixIdxSuccEquiv n 0 hd), hP0.one_kronecker.frobenius_norm_mul_left]
end MultiCoreUnfoldings

/-! ### 3. Thin QR factorization, RL orthogonalization, and classical TT-rounding -/

section ThinQR
/-- Column space `LinearMap.range M.mulVecLin` of a matrix `M`. -/
@[nolint defsWithUnderscore]
def colRange {m n R : Type*} [Fintype n] [CommSemiring R] (M : Matrix m n R) :
    Submodule R (m → R) := LinearMap.range M.mulVecLin
theorem colRange_def {m n R : Type*} [Fintype n] [CommSemiring R] (M : Matrix m n R) :
    colRange M = LinearMap.range M.mulVecLin := by rfl
@[simp, grind =] theorem mem_colRange_iff {m n R : Type*} [Fintype n] [CommSemiring R]
    {M : Matrix m n R} {v : m → R} : v ∈ colRange M ↔ ∃ c : n → R, M *ᵥ c = v := by rfl
private lemma mul_transpose_mul_of_cols {m n k R : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] [CommSemiring R] {Q : Matrix m k R} (hQ : Q.IsOrthonormalCols)
    {X : Matrix m n R} (hcol : ∀ j, X.col j ∈ colRange Q) : Q * (Qᵀ * X) = X := by
  ext i j; obtain ⟨c, hc⟩ := mem_colRange_iff.mp (hcol j)
  have h : Q *ᵥ (Qᵀ *ᵥ X.col j) = X.col j := by
    rw [← hc]; congr 1; rw [mulVec_mulVec, isOrthonormalCols_iff.mp hQ, one_mulVec]
  simpa [Matrix.mul_apply, mulVec, dotProduct] using congr_fun h i
theorem mul_transpose_mul_eq_self_of_colRange_le {m n k R : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq k] [CommSemiring R] {Q : Matrix m k R} (hQ : Q.IsOrthonormalCols)
    {X : Matrix m n R} (hcol : colRange X ≤ colRange Q) : Q * Qᵀ * X = X := by
  classical
  rw [Matrix.mul_assoc]; exact mul_transpose_mul_of_cols hQ fun j ↦
    hcol (mem_colRange_iff.mpr ⟨Pi.single j 1, mulVec_single_one X j⟩)
private lemma exists_unit_col {m : Type*} [Fintype m] {u : m → ℝ} (hu : u ≠ 0) :
    ∃ (q : m → ℝ) (c : ℝ), (∑ x, q x ^ 2 = 1) ∧ q = c⁻¹ • u ∧ u = c • q := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  have hpos : 0 < ∑ x, u x ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
    (Finset.single_le_sum (fun x _ ↦ sq_nonneg (u x)) (Finset.mem_univ x₀))
  refine ⟨(Real.sqrt (∑ x, u x ^ 2))⁻¹ • u, Real.sqrt (∑ x, u x ^ 2), ?_, rfl,
    by rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
private lemma exists_thinQR {m : Type*} [Fintype m] :
    ∀ {ℓ : ℕ} (S : Matrix m (Fin ℓ) ℝ) (_ : ℓ ≤ Fintype.card m), ∃ Q : Matrix m (Fin ℓ) ℝ,
      Q.IsOrthonormalCols ∧ Q * (Qᵀ * S) = S ∧ ∀ i j : Fin ℓ, j < i → (Qᵀ * S) i j = 0 := by
  classical
  intro ℓ; induction ℓ with
  | zero => exact fun _ _ ↦ ⟨0, by rw [isOrthonormalCols_iff]; ext i; exact i.elim0,
      by ext _ j; exact j.elim0, fun i ↦ i.elim0⟩
  | succ ℓ ih =>
    intro S hℓ; let S₀ : Matrix m (Fin ℓ) ℝ := of fun x j ↦ S x j.castSucc
    let v : m → ℝ := fun x ↦ S x (Fin.last ℓ)
    obtain ⟨Q₀, hQ₀, hrec₀, htri₀⟩ := ih S₀ (Nat.le_of_succ_le hℓ)
    have hQ₀_eq : Q₀ᵀ * Q₀ = 1 := isOrthonormalCols_iff.mp hQ₀
    let w : m → ℝ := v - Q₀ *ᵥ (Q₀ᵀ *ᵥ v)
    have hw_orth : Q₀ᵀ *ᵥ w = 0 := by rw [mulVec_sub, mulVec_mulVec, hQ₀_eq, one_mulVec, sub_self]
    have hq_ex : ∃ (q : m → ℝ) (c : ℝ), (∑ x, q x ^ 2 = 1) ∧ Q₀ᵀ *ᵥ q = 0 ∧ w = c • q := by
      by_cases hw : w = 0
      · have h1 := LinearMap.finrank_range_add_finrank_ker Q₀ᵀ.mulVecLin
        have h2 : Module.finrank ℝ (LinearMap.range Q₀ᵀ.mulVecLin) ≤ ℓ :=
          (Submodule.finrank_le _).trans (by simp)
        obtain ⟨u, hu0, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (Submodule.finrank_eq_zero.not.mp (by simp only [Module.finrank_pi] at h1; omega) :
            LinearMap.ker Q₀ᵀ.mulVecLin ≠ ⊥)
        obtain ⟨q, _, hunit, rfl, _⟩ := exists_unit_col hu_ne; have hu0' : Q₀ᵀ *ᵥ u = 0 := hu0
        exact ⟨_, 0, hunit, by rw [mulVec_smul, hu0', smul_zero], by simp [hw]⟩
      · obtain ⟨q, c, hunit, rfl, hwc⟩ := exists_unit_col hw
        exact ⟨_, c, hunit, by rw [mulVec_smul, hw_orth, smul_zero], hwc⟩
    obtain ⟨q, c, hq_unit, hq_orth, hw_eq⟩ := hq_ex
    let Q : Matrix m (Fin (ℓ + 1)) ℝ :=
      of fun x j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin ℓ ↦ Q₀ x i) (q x) j
    have hq_mv (u : Fin ℓ → ℝ) : ∑ x, q x * (Q₀ *ᵥ u) x = 0 := by
      change q ⬝ᵥ (Q₀ *ᵥ u) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, hq_orth, zero_dotProduct]
    have hR_last (j : Fin ℓ) : (Qᵀ * S) (Fin.last ℓ) j.castSucc = 0 := by
      have hcol (x : m) : S x j.castSucc = (Q₀ *ᵥ fun i ↦ (Q₀ᵀ * S₀) i j) x := by
        simpa [S₀, Matrix.mul_apply, mulVec, dotProduct] using
          (congr_fun (congr_fun hrec₀ x) j).symm
      simpa [Q, Matrix.mul_apply, Function.swap, hcol] using hq_mv _
    have hQ : Q.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff]; ext i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa [Q, Matrix.mul_apply, Function.swap, sq] using hq_unit
      · simpa [Q, Matrix.mul_apply, Function.swap,
          one_apply_ne (Fin.castSucc_ne_last j₀).symm, mulVec, dotProduct, mul_comm] using
          congr_fun hq_orth j₀
      · simpa [Q, Matrix.mul_apply, Function.swap,
          one_apply_ne (Fin.castSucc_ne_last i₀), mulVec, dotProduct] using congr_fun hq_orth i₀
      · simpa [Q, Matrix.mul_apply, Function.swap, Matrix.one_apply] using
          congr_fun (congr_fun hQ₀_eq i₀) j₀
    refine ⟨Q, hQ, mul_transpose_mul_of_cols hQ ?_, fun i j ↦ ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · refine mem_colRange_iff.mpr ⟨Fin.snoc (Q₀ᵀ *ᵥ v) c, funext fun x ↦ ?_⟩
        simp only [Q, of_apply, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last]
        simpa only [v, col_apply, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm, add_comm] using (congr_fun (sub_eq_iff_eq_add.mp hw_eq) x).symm
      · refine mem_colRange_iff.mpr ⟨Fin.snoc (fun i ↦ (Q₀ᵀ * S₀) i j₀) 0, funext fun x ↦ ?_⟩
        simpa [Q, S₀, mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.mul_apply] using
          congr_fun (congr_fun hrec₀ x) j₀
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
        intro hij
      · exact (lt_irrefl _ hij).elim
      · exact hR_last j₀
      · exact (not_lt_of_ge (Fin.le_last _) hij).elim
      · simpa [Q, S₀, Matrix.mul_apply, Function.swap] using
          htri₀ i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)

variable {m : Type*} [Fintype m] {ℓ : ℕ}
section ThinQRAPI
variable (S : Matrix m (Fin ℓ) ℝ) (hℓ : ℓ ≤ Fintype.card m)
/-- Orthonormal factor `Q : Matrix m (Fin ℓ) ℝ` of the thin QR decomposition of `S`. -/
@[nolint defsWithUnderscore]
noncomputable def thinQRQ : Matrix m (Fin ℓ) ℝ := (exists_thinQR S hℓ).choose
/-- Upper-triangular factor `R = Qᵀ * S` of the thin QR decomposition. -/
@[nolint defsWithUnderscore]
noncomputable def thinQRR : Matrix (Fin ℓ) (Fin ℓ) ℝ := (thinQRQ S hℓ)ᵀ * S
theorem thinQRR_def : thinQRR S hℓ = (thinQRQ S hℓ)ᵀ * S := by rfl
@[simp, grind =] theorem thinQRR_apply (i j) : thinQRR S hℓ i j = ((thinQRQ S hℓ)ᵀ * S) i j := by
  rfl
theorem isOrthonormalCols_thinQRQ : (thinQRQ S hℓ).IsOrthonormalCols :=
  (exists_thinQR S hℓ).choose_spec.1
@[simp, grind =] theorem transpose_thinQRQ_mul_self : (thinQRQ S hℓ)ᵀ * thinQRQ S hℓ = 1 :=
  isOrthonormalCols_iff.mp (isOrthonormalCols_thinQRQ S hℓ)
@[simp, grind =] theorem thinQRQ_mul_thinQRR : thinQRQ S hℓ * thinQRR S hℓ = S :=
  (exists_thinQR S hℓ).choose_spec.2.1
@[simp, grind =] theorem thinQRQ_mul_transpose_mul_self :
    thinQRQ S hℓ * ((thinQRQ S hℓ)ᵀ * S) = S := thinQRQ_mul_thinQRR S hℓ
theorem thinQRR_eq_zero_of_lt {i j} (hij : j < i) : thinQRR S hℓ i j = 0 :=
  (exists_thinQR S hℓ).choose_spec.2.2 i j hij
theorem colRange_le_colRange_thinQRQ : colRange S ≤ colRange (thinQRQ S hℓ) := by
  rw [colRange_def, colRange_def]; (conv_lhs => rw [← thinQRQ_mul_thinQRR S hℓ])
  rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
end ThinQRAPI

section EconQR
variable (S : Matrix m (Fin ℓ) ℝ)
/-- Economy QR orthonormal factor `Q : Matrix m (Fin (min (card m) ℓ)) ℝ` with no column cap. -/
@[nolint defsWithUnderscore]
noncomputable def econQRQ : Matrix m (Fin (min (Fintype.card m) ℓ)) ℝ :=
  thinQRQ (S.submatrix id (Fin.castLE (Nat.min_le_right _ _))) (Nat.min_le_left _ _)
theorem econQRQ_def : econQRQ S =
    thinQRQ (S.submatrix id (Fin.castLE (Nat.min_le_right _ _))) (Nat.min_le_left _ _) := by rfl
/-- Economy QR upper-trapezoidal factor `R = (econQRQ S)ᵀ * S`. -/
@[nolint defsWithUnderscore]
noncomputable def econQRR : Matrix (Fin (min (Fintype.card m) ℓ)) (Fin ℓ) ℝ := (econQRQ S)ᵀ * S
theorem econQRR_def : econQRR S = (econQRQ S)ᵀ * S := by rfl
@[simp, grind =] theorem econQRR_apply (i j) : econQRR S i j = ((econQRQ S)ᵀ * S) i j := by rfl
theorem isOrthonormalCols_econQRQ : (econQRQ S).IsOrthonormalCols := isOrthonormalCols_thinQRQ _ _
@[simp, grind =] theorem transpose_econQRQ_mul_self : (econQRQ S)ᵀ * econQRQ S = 1 :=
  isOrthonormalCols_iff.mp (isOrthonormalCols_econQRQ S)
@[simp, grind =] theorem econQRQ_mul_econQRR : econQRQ S * econQRR S = S := by
  refine mul_transpose_mul_of_cols (isOrthonormalCols_econQRQ S) fun j ↦ ?_
  by_cases hle : ℓ ≤ Fintype.card m
  · refine colRange_le_colRange_thinQRQ _ _ (mem_colRange_iff.mpr ⟨Pi.single ⟨j.1, by omega⟩ 1, ?_⟩)
    classical rw [mulVec_single_one]; ext x; simp
  · rw [colRange_def (econQRQ S), Submodule.eq_top_of_finrank_eq
      ((isOrthonormalCols_econQRQ S).rank_eq_card.trans
        (by simp [Nat.min_eq_left (Nat.le_of_not_le hle)]))]; trivial
@[simp, grind =] theorem econQRQ_mul_transpose_mul_self : econQRQ S * ((econQRQ S)ᵀ * S) = S :=
  econQRQ_mul_econQRR S
end EconQR
end ThinQR

section BondAndCoreUpdate
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
section BondRank
variable (r : Fin (d + 1) → ℕ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
/-- Updated bond-rank profile replacing interior bond `m + 1` (`m + 1 < d`) with `ρ`. -/
@[nolint defsWithUnderscore]
def updateBondRank : Fin (d + 1) → ℕ := Function.update r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ρ
theorem updateBondRank_def :
    updateBondRank r m hm ρ = Function.update r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ρ := by rfl
@[simp, grind =] theorem updateBondRank_apply (i : Fin (d + 1)) :
    updateBondRank r m hm ρ i = Function.update r ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ρ i := by rfl
theorem updateBondRank_self {i : Fin (d + 1)} (hi : i.1 = m + 1 := by dsimp; try omega) :
    updateBondRank r m hm ρ i = ρ := by
  rw [show i = ⟨m + 1, Nat.lt_succ_of_lt hm⟩ from Fin.ext hi]; exact Function.update_self _ _ _
theorem updateBondRank_of_ne {i j : Fin (d + 1)}
    (h : i.1 ≠ m + 1 ∧ i.1 = j.1 := by dsimp; omega) : updateBondRank r m hm ρ i = r j := by
  rw [updateBondRank, Function.update_of_ne (Fin.ne_of_val_ne h.1), Fin.ext h.2]
end BondRank

section UpdateCorePair
variable (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
/-- Update adjacent TT cores `(m, m + 1)` via unfoldings `V` and `H` across bond rank `ρ`. -/
@[nolint defsWithUnderscore]
def updateCorePair (V : Matrix (Fin (n ⟨m, by omega⟩) × Fin (r ⟨m, by omega⟩)) (Fin ρ) ℝ)
    (H : Matrix (Fin ρ) (Fin (r ⟨m + 2, by omega⟩) × Fin (n ⟨m + 1, hm⟩)) ℝ) :
    TTDecomposition d n (updateBondRank r m hm ρ) ℝ where
  cores p α s β :=
    if hp0 : p.1 = m then
      V (Fin.cast (congr_arg n (Fin.ext hp0)) s, Fin.cast (updateBondRank_of_ne r m hm ρ) α)
        (Fin.cast (updateBondRank_self r m hm ρ) β)
    else if hp1 : p.1 = m + 1 then H (Fin.cast (updateBondRank_self r m hm ρ) α)
      (Fin.cast (updateBondRank_of_ne r m hm ρ) β, Fin.cast (congr_arg n (Fin.ext hp1)) s)
    else T.cores p (Fin.cast (updateBondRank_of_ne r m hm ρ) α) s
      (Fin.cast (updateBondRank_of_ne r m hm ρ) β)
theorem updateCorePair_cores_curr (V H) (hm' : m < d) (α s β) :
    (updateCorePair T m hm ρ V H).cores ⟨m, hm'⟩ α s β =
      V (s, Fin.cast (updateBondRank_of_ne r m hm ρ) α)
        (Fin.cast (updateBondRank_self r m hm ρ) β) := by simp [updateCorePair]
theorem updateCorePair_cores_succ (V H) (α s β) :
    (updateCorePair T m hm ρ V H).cores ⟨m + 1, hm⟩ α s β =
      H (Fin.cast (updateBondRank_self r m hm ρ) α)
        (Fin.cast (updateBondRank_of_ne r m hm ρ) β, s) := by simp [updateCorePair]
theorem updateCorePair_cores_other (V H) (k : Fin d) (hk0 : k.1 ≠ m) (hk1 : k.1 ≠ m + 1) (α s β) :
    (updateCorePair T m hm ρ V H).cores k α s β =
      T.cores k (Fin.cast (updateBondRank_of_ne r m hm ρ) α) s
        (Fin.cast (updateBondRank_of_ne r m hm ρ) β) := by simp [updateCorePair, hk0, hk1]
theorem updateCorePair_vert_curr {V : Matrix _ (Fin ρ) ℝ} (hV : V.IsOrthonormalCols) (H) :
    (vertUnfold ((updateCorePair T m hm ρ V H).cores ⟨m, by omega⟩)).IsOrthonormalCols :=
  isOrthonormalCols_of_equiv
    (Equiv.prodCongr (Equiv.refl _) (finCongr (updateBondRank_of_ne r m hm ρ)))
    (finCongr (updateBondRank_self r m hm ρ)) (fun ⟨_, _⟩ _ ↦ by simp [updateCorePair]) hV
theorem updateCorePair_horiz_succ (V) {H : Matrix (Fin ρ) _ ℝ} (hH : Hᵀ.IsOrthonormalCols) :
    IsRightOrthonormalHoriz ((updateCorePair T m hm ρ V H).cores ⟨m + 1, hm⟩) := by
  rw [isRightOrthonormalHoriz_iff_transpose_isOrthonormalCols]
  exact isOrthonormalCols_of_equiv
    (Equiv.prodCongr (finCongr (updateBondRank_of_ne r m hm ρ)) (Equiv.refl _))
    (finCongr (updateBondRank_self r m hm ρ)) (fun ⟨_, _⟩ _ ↦ by simp [updateCorePair]) hH
theorem updateCorePair_other_cores (V H) (k : Fin d) (hk0 : k.1 ≠ m) (hk1 : k.1 ≠ m + 1) :
    ((vertUnfold (T.cores k)).IsOrthonormalCols →
      (vertUnfold ((updateCorePair T m hm ρ V H).cores k)).IsOrthonormalCols) ∧
    (IsRightOrthonormalHoriz (T.cores k) →
      IsRightOrthonormalHoriz ((updateCorePair T m hm ρ V H).cores k)) := by
  have hrL := updateBondRank_of_ne r m hm ρ (i := k.castSucc) (j := k.castSucc)
  have hrR := updateBondRank_of_ne r m hm ρ (i := k.succ) (j := k.succ)
  refine ⟨isOrthonormalCols_of_equiv (Equiv.prodCongr (Equiv.refl _) (finCongr hrL)) (finCongr hrR)
    fun ⟨_, _⟩ _ ↦ by simp [updateCorePair, hk0, hk1], fun h ↦ ?_⟩
  rw [isRightOrthonormalHoriz_iff_transpose_isOrthonormalCols] at h ⊢
  exact isOrthonormalCols_of_equiv (Equiv.prodCongr (finCongr hrR) (Equiv.refl _)) (finCongr hrL)
    (fun ⟨_, _⟩ _ ↦ by simp [updateCorePair, hk0, hk1]) h
theorem updateCorePair_eval (V H)
    (hprod : V * H = coreVertUnfold T m (by omega) * coreHorizUnfold T (m + 1) hm)
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    [NeZero (updateBondRank r m hm ρ 0)] [NeZero (updateBondRank r m hm ρ (Fin.last d))] :
    (updateCorePair T m hm ρ V H).eval = T.eval := by
  let T' := updateCorePair T m hm ρ V H; ext I; rw [T'.eval_def, T.eval_def]
  let c (k : ℕ) (hk : k ≤ d) (hne : k ≠ m + 1) :
      Fin (r ⟨k, by omega⟩) ≃ Fin (updateBondRank r m hm ρ ⟨k, by omega⟩) :=
    finCongr (updateBondRank_of_ne r m hm ρ).symm
  have hprefix : ∀ (k : ℕ) (hk : k ≤ d) (hkm : k ≠ m + 1) (α β),
      T'.prefixMat k hk I (c 0 (Nat.zero_le d) (by omega) α) (c k hk hkm β) =
        T.prefixMat k hk I α β := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih => ?_
    intro hk hkm α β; cases k with
    | zero =>
      obtain rfl : hk = Nat.zero_le d := Subsingleton.elim _ _
      rw [T'.prefixMat_zero, T.prefixMat_zero, Matrix.one_apply, Matrix.one_apply]
      simp only [c, finCongr_apply, Fin.ext_iff, Fin.val_cast]
    | succ k' =>
      by_cases hk' : k' = m + 1
      · subst hk'; have hrMid := updateBondRank_self r m hm ρ (i := ⟨m + 1, by omega⟩)
        rw [T'.prefixMat_succ, T'.prefixMat_succ, Matrix.mul_assoc, T.prefixMat_succ,
          T.prefixMat_succ, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply,
          ← (c m (by omega) (by omega)).sum_comp]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [ih m (by omega) (by omega) (by omega) α δ]; congr 1
        rw [Matrix.mul_apply, ← (finCongr hrMid).symm.sum_comp]
        refine Eq.trans (b := (V * H) (I ⟨m, by omega⟩, δ) (β, I ⟨m + 1, hm⟩)) ?_
          (by rw [hprod]; simp [Matrix.mul_apply, TTDecomposition.slice_apply])
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [T', c, updateCorePair, TTDecomposition.slice_apply]
      · rw [T'.prefixMat_succ, T.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply,
          ← (c k' (by omega) hk').sum_comp]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_; have hk0 : k' ≠ m := by omega
        rw [ih k' (Nat.lt_succ_self k') (by omega) hk' α δ]; congr 1
        simp [T', c, updateCorePair, TTDecomposition.slice_apply, hk0, hk']
  exact hprefix d le_rfl (by omega) ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩
end UpdateCorePair
end BondAndCoreUpdate

end Papers.arxiv_2511_03598

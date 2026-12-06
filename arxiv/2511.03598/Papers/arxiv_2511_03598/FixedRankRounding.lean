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

public import Papers.arxiv_2511_03598.PartialContractions
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Fixed-Rank KRP TT-Rounding and Computational Complexity

Multi-step left-to-right orthogonal-projection TT sweeps, fixed-rank Khatri–Rao product (KRP)
randomized TT-rounding (Algorithm 4), and flop and random-number-generation (RNG) complexity
bounds (Table 1) from Section 3.2 of Al Daas, Ballard, Grigori, Martinez Aguilar, Saibaba, and
Verma (`arXiv:2511.03598`), proved under standard Lean axioms.

## Main declarations

- `econQRQ_submatrix_eq_thinQRQ`, `orthProjLRRank`, `orthProjLRSweepRank`, `orthProjLRState`,
  `orthProjLRVertUnfold`, `orthProjLRSketch`, `orthProjLRBasis`, `orthProjLRSweep`,
  `orthProjLRRank_le`, `orthProjLRSweepRank_le`, `isLeftOrthogonalTT_orthProjLRSweep`,
  `frobeniusNorm_sq_sub_orthProjLRSweep`, `eval_orthProjLRSweep_eq_of_colRange_le`: multi-step
  left-to-right sketch-and-project sweep, left-orthogonality, bond-rank bounds, Pythagorean error
  identity, and exact recovery.
- `takeCols`, `maxTargetRank`, `randOrthKRPLocalSketch`, `ttRoundingRandOrthKRP`,
  `randOrthKRPSketch_eq_mul_suffixKRP`, `randOrthKRPSketch_zero_eq_ttUnfold_mul_suffixKRP`,
  `isLeftOrthogonalTT_ttRoundingRandOrthKRP`, `ttRoundingRandOrthKRP_rank_le`,
  `frobeniusNorm_sq_sub_ttRoundingRandOrthKRP`, `eval_ttRoundingRandOrthKRP_eq_of_colRange_le`:
  fixed-rank KRP randomized TT-rounding.
- `fixRankFlops`, `fixRankFlops_eq`, `fixRankLeadingTerm_diff`, `fixRankFlops_le`,
  `fixRankFlops_isBigO`, `orthRandRNGs`, `randOrthRNGs`, `randOrthKRPRNGs`,
  `randOrthKRPRNGs_lt_randOrthRNGs`: computational and RNG cost comparisons.

## Source correspondence

- `main.tex` lines 247–301.
- `algo/KRP_TTRouding_FixRank.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain Filter Asymptotics
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Multi-step left-to-right sketch-and-project sweep -/

section OrthProjLRSweep
variable {d : ℕ} {n : Fin d → ℕ} {r ℓ : Fin (d + 1) → ℕ}

private lemma submatrix_mul_right {α β γ γ' S : Type*} [Fintype β] [Semiring S]
    (A : Matrix α β S) (B : Matrix β γ S) (f : γ' → γ) :
    (A * B).submatrix id f = A * B.submatrix id f := by
  ext i j; simp [Matrix.mul_apply]

/-- When `ℓ ≤ Fintype.card m`, economy QR coincides with thin QR up to `Nat.min_eq_right`. -/
theorem econQRQ_submatrix_eq_thinQRQ {m : Type*} [Fintype m] {ℓ : ℕ} (S : Matrix m (Fin ℓ) ℝ)
    (hℓ : ℓ ≤ Fintype.card m) :
    (econQRQ S).submatrix id (finCongr (Nat.min_eq_right hℓ).symm) = thinQRQ S hℓ := by
  have gen : ∀ (k : ℕ) (hk : k = ℓ) (hle : k ≤ Fintype.card m) (S' : Matrix m (Fin k) ℝ),
      (∀ x j, S' x j = S x (Fin.cast hk j)) →
      (thinQRQ S' hle).submatrix id (finCongr hk.symm) = thinQRQ S hℓ := by
    intro k hk hle S' hS'
    subst hk
    have hEq : S' = S := ext fun x j ↦ hS' x j
    subst hEq
    have hleEq : hle = hℓ := Subsingleton.elim _ _
    subst hleEq; rfl
  rw [econQRQ_def]
  exact gen _ (Nat.min_eq_right hℓ) (Nat.min_le_left _ _) _ fun _ _ ↦ rfl

/-- Intermediate bond-rank profile after `k` left-to-right orthogonal-projection steps. -/
@[nolint defsWithUnderscore, expose] def orthProjLRRank (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    (k : ℕ) → (hk : k = 0 ∨ k < d) → Fin (d + 1) → ℕ
  | 0, _ => r
  | k + 1, hk =>
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      let rk := orthProjLRRank n r ℓ k (Or.inr (Nat.lt_of_succ_lt hlt))
      let mRows := Fintype.card (Fin (n ⟨k, Nat.lt_of_succ_lt hlt⟩) ×
        Fin (rk ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hlt)⟩))
      updateBondRank rk k hlt (min mRows (ℓ ⟨k + 1, Nat.lt_succ_of_lt hlt⟩))

/-- Output bond-rank profile after the complete left-to-right sweep over modes `0, …, d - 2`. -/
@[nolint defsWithUnderscore, expose] def orthProjLRSweepRank (n : Fin d → ℕ)
    (r ℓ : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  orthProjLRRank n r ℓ (d - 1) (by omega)

theorem orthProjLRSweepRank_def (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    orthProjLRSweepRank n r ℓ = orthProjLRRank n r ℓ (d - 1) (by omega) := by rfl

/-- Bonds strictly to the right of step `k` retain their input ranks `r`. -/
theorem orthProjLRRank_eq_of_gt (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    ∀ (k : ℕ) (hk : k = 0 ∨ k < d) (j : ℕ) (_ : k < j) (hj : j ≤ d),
      orthProjLRRank n r ℓ k hk ⟨j, Nat.lt_succ_of_le hj⟩ = r ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, _, _, _, _ => rfl
  | k + 1, hk, j, hkj, hj => by
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      dsimp only [orthProjLRRank]
      exact (updateBondRank_of_ne _ k hlt _).trans
        (orthProjLRRank_eq_of_gt n r ℓ k (Or.inr (Nat.lt_of_succ_lt hlt)) j (by omega) hj)

@[simp, grind =] theorem orthProjLRRank_zero (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    ∀ (k : ℕ) (hk : k = 0 ∨ k < d), orthProjLRRank n r ℓ k hk 0 = r 0
  | 0, _ => rfl
  | k + 1, hk => by
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      dsimp only [orthProjLRRank]
      exact (updateBondRank_of_ne _ k hlt _ (i := 0) (j := 0)).trans
        (orthProjLRRank_zero n r ℓ k (Or.inr (Nat.lt_of_succ_lt hlt)))

@[simp, grind =] theorem orthProjLRRank_last (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    ∀ (k : ℕ) (hk : k = 0 ∨ k < d), orthProjLRRank n r ℓ k hk (Fin.last d) = r (Fin.last d)
  | 0, _ => rfl
  | k + 1, hk => by
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      dsimp only [orthProjLRRank]
      exact (updateBondRank_of_ne _ k hlt _ (i := Fin.last d) (j := Fin.last d)).trans
        (orthProjLRRank_last n r ℓ k (Or.inr (Nat.lt_of_succ_lt hlt)))

@[simp, grind =] theorem orthProjLRSweepRank_zero (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    orthProjLRSweepRank n r ℓ 0 = r 0 :=
  orthProjLRRank_zero n r ℓ (d - 1) (by omega)

@[simp, grind =] theorem orthProjLRSweepRank_last (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) :
    orthProjLRSweepRank n r ℓ (Fin.last d) = r (Fin.last d) :=
  orthProjLRRank_last n r ℓ (d - 1) (by omega)

instance instNeZeroOrthProjLRRankZero [NeZero (r 0)] (k : ℕ) (hk : k = 0 ∨ k < d) :
    NeZero (orthProjLRRank n r ℓ k hk 0) :=
  ⟨orthProjLRRank_zero n r ℓ k hk ▸ NeZero.ne (r 0)⟩

instance instNeZeroOrthProjLRRankLast [NeZero (r (Fin.last d))] (k : ℕ) (hk : k = 0 ∨ k < d) :
    NeZero (orthProjLRRank n r ℓ k hk (Fin.last d)) :=
  ⟨orthProjLRRank_last n r ℓ k hk ▸ NeZero.ne (r (Fin.last d))⟩

instance instNeZeroOrthProjLRSweepRankZero [NeZero (r 0)] :
    NeZero (orthProjLRSweepRank n r ℓ 0) :=
  instNeZeroOrthProjLRRankZero (d - 1) (by omega)

instance instNeZeroOrthProjLRSweepRankLast [NeZero (r (Fin.last d))] :
    NeZero (orthProjLRSweepRank n r ℓ (Fin.last d)) :=
  instNeZeroOrthProjLRRankLast (d - 1) (by omega)

/-- Steps beyond `k` leave all bond ranks `j ≤ k` unchanged. -/
theorem orthProjLRRank_eq_of_le_step {k s : ℕ} (hk : k = 0 ∨ k < d) (hs : s = 0 ∨ s < d)
    (hks : k ≤ s) (j : Fin (d + 1)) (hj : j.1 ≤ k) :
    orthProjLRRank n r ℓ s hs j = orthProjLRRank n r ℓ k hk j := by
  induction s with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ s ih =>
    by_cases heq : k = s + 1
    · subst heq; rfl
    · let hlt : s + 1 < d := hs.resolve_left (Nat.succ_ne_zero s)
      dsimp only [orthProjLRRank]
      exact (updateBondRank_of_ne _ s hlt _ (i := j) (j := j) (by omega)).trans
        (ih (Or.inr (Nat.lt_of_succ_lt hlt)) (by omega))

/-- Every interior bond rank of `orthProjLRRank n r ℓ k hk` at `0 < j ≤ k` is bounded by `ℓ j`. -/
theorem orthProjLRRank_le (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) (k : ℕ)
    (hk : k = 0 ∨ k < d) (j : Fin (d + 1)) (hj0 : 0 < j.1) (hjk : j.1 ≤ k) :
    orthProjLRRank n r ℓ k hk j ≤ ℓ j := by
  obtain ⟨m, hm_eq⟩ : ∃ m, j.1 = m + 1 := ⟨j.1 - 1, by omega⟩
  have hm : m + 1 < d := by omega
  have hj_eq : j = ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := Fin.ext hm_eq
  rw [orthProjLRRank_eq_of_le_step (Or.inr hm) hk (by omega) j (by omega), hj_eq]
  dsimp only [orthProjLRRank]
  rw [updateBondRank_self _ m hm _ rfl]
  exact Nat.min_le_right _ _

/-- Every interior bond rank of `orthProjLRSweepRank n r ℓ` is bounded by the target rank `ℓ j`. -/
theorem orthProjLRSweepRank_le (n : Fin d → ℕ) (r ℓ : Fin (d + 1) → ℕ) (j : Fin (d + 1))
    (hj0 : 0 < j.1) (hjd : j.1 < d) :
    orthProjLRSweepRank n r ℓ j ≤ ℓ j :=
  orthProjLRRank_le n r ℓ (d - 1) (by omega) j hj0 (by omega)

/-- Intermediate TT decomposition after `k` steps of the left-to-right sketch-and-project sweep. -/
@[nolint defsWithUnderscore]
noncomputable def orthProjLRState (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    (k : ℕ) → (hk : k = 0 ∨ k < d) → TTDecomposition d n (orthProjLRRank n r ℓ k hk) ℝ
  | 0, _ => T
  | k + 1, hk =>
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      let Y := orthProjLRState T ℓ G k (Or.inr (Nat.lt_of_succ_lt hlt))
      let S := (coreVertUnfold Y k (Nat.lt_of_succ_lt hlt)).submatrix id
        (finCongr (orthProjLRRank_eq_of_gt n r ℓ k _ (k + 1)
          (Nat.lt_succ_self k) hlt.le).symm) * G k hlt
      orthProjLRStep Y k hlt _ (econQRQ S)

/-- Vertical unfolding `V(Y_m)` at step `m` reindexed on the right to the input rank `r_{m+1}`. -/
@[nolint defsWithUnderscore]
noncomputable def orthProjLRVertUnfold (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (orthProjLRRank n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm))
        ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))
      (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ :=
  (coreVertUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m
    (Nat.lt_of_succ_lt hm)).submatrix id
    (finCongr (orthProjLRRank_eq_of_gt n r ℓ m _ (m + 1) (Nat.lt_succ_self m) hm.le).symm)

theorem orthProjLRVertUnfold_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    orthProjLRVertUnfold T ℓ G m hm =
      (coreVertUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m
        (Nat.lt_of_succ_lt hm)).submatrix id
        (finCongr (orthProjLRRank_eq_of_gt n r ℓ m _ (m + 1) (Nat.lt_succ_self m) hm.le).symm) :=
  by rfl

@[simp, grind =] theorem orthProjLRVertUnfold_zero (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (hd : 0 + 1 < d) :
    orthProjLRVertUnfold T ℓ G 0 hd = coreVertUnfold T 0 (Nat.lt_of_succ_lt hd) := by
  rw [orthProjLRVertUnfold_def]
  ext p β
  rw [Matrix.submatrix_apply, id_eq]
  rfl

/-- Mode-`m` sketch matrix `S_m = V(Y_m) * G_m` in the left-to-right sweep. -/
@[nolint defsWithUnderscore]
noncomputable def orthProjLRSketch (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (orthProjLRRank n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm))
        ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))
      (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ :=
  orthProjLRVertUnfold T ℓ G m hm * G m hm

theorem orthProjLRSketch_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    orthProjLRSketch T ℓ G m hm = orthProjLRVertUnfold T ℓ G m hm * G m hm := by rfl

/-- Orthonormal basis `Q_m = econQRQ S_m` computed at step `m` of the left-to-right sweep. -/
@[nolint defsWithUnderscore]
noncomputable def orthProjLRBasis (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (orthProjLRRank n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm))
        ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))
      (Fin (min (Fintype.card (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
        Fin (orthProjLRRank n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm))
          ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)))
        (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩))) ℝ :=
  econQRQ (orthProjLRSketch T ℓ G m hm)

theorem orthProjLRBasis_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    orthProjLRBasis T ℓ G m hm = econQRQ (orthProjLRSketch T ℓ G m hm) := by rfl

/-- Complete left-to-right orthogonal-projection TT sweep across modes `0, …, d - 2`. -/
@[nolint defsWithUnderscore]
noncomputable def orthProjLRSweep (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    TTDecomposition d n (orthProjLRSweepRank n r ℓ) ℝ :=
  orthProjLRState T ℓ G (d - 1) (by omega)

theorem orthProjLRSweep_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    orthProjLRSweep T ℓ G = orthProjLRState T ℓ G (d - 1) (by omega) := by rfl

private noncomputable def orthProjLRAux (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (k : ℕ) (hk : k = 0 ∨ k < d) :
    Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ :=
  ⟨orthProjLRRank n r ℓ k hk, orthProjLRState T ℓ G k hk⟩

private lemma orthProjLRAux_succ (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    orthProjLRAux T ℓ G (m + 1) (Or.inr hm) =
      ⟨_, orthProjLRStep (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m hm _
        (orthProjLRBasis T ℓ G m hm)⟩ := by rfl

private lemma orthProjLRAux_eval_eq (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) [NeZero (r 0)] [NeZero (r (Fin.last d))] :
    (orthProjLRState T ℓ G (m + 1) (Or.inr hm)).eval =
      (orthProjLRStep (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m hm _
        (orthProjLRBasis T ℓ G m hm)).eval := by
  refine funext fun i ↦ ?_
  let P (q : Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ) : Prop :=
    ∀ (h0 : q.1 0 ≠ 0) (hd' : q.1 (Fin.last d) ≠ 0),
      @TTDecomposition.eval d n q.1 ℝ _ ⟨h0⟩ ⟨hd'⟩ q.2 i =
        (orthProjLRStep (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m hm _
          (orthProjLRBasis T ℓ G m hm)).eval i
  have hP : P (orthProjLRAux T ℓ G (m + 1) (Or.inr hm)) := by
    rw [orthProjLRAux_succ T ℓ G m hm]
    intro _ _
    rfl
  exact hP (NeZero.ne (orthProjLRRank n r ℓ (m + 1) (Or.inr hm) 0))
    (NeZero.ne (orthProjLRRank n r ℓ (m + 1) (Or.inr hm) (Fin.last d)))

private lemma orthProjLRState_cores_of_gt (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    ∀ (k : ℕ) (hk : k = 0 ∨ k < d) (j : ℕ) (hkj : k < j) (hj : j < d) (α s β),
      (orthProjLRState T ℓ G k hk).cores ⟨j, hj⟩ α s β =
        T.cores ⟨j, hj⟩
          (Fin.cast (orthProjLRRank_eq_of_gt n r ℓ k hk j hkj hj.le) α) s
          (Fin.cast (orthProjLRRank_eq_of_gt n r ℓ k hk (j + 1) (by omega) hj) β)
  | 0, _, _, _, _ => fun _ _ _ ↦ rfl
  | k + 1, hk, j, hkj, hj => by
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      have hhk : hk = Or.inr hlt := Subsingleton.elim _ _
      let P (q : Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ) : Prop :=
        ∀ (hr : ∀ (i : ℕ) (_ : k + 1 < i) (hi : i ≤ d),
            q.1 ⟨i, Nat.lt_succ_of_le hi⟩ = r ⟨i, Nat.lt_succ_of_le hi⟩)
          (α : Fin (q.1 (⟨j, hj⟩ : Fin d).castSucc)) (s : Fin (n ⟨j, hj⟩))
          (β : Fin (q.1 (⟨j, hj⟩ : Fin d).succ)),
          q.2.cores ⟨j, hj⟩ α s β =
            T.cores ⟨j, hj⟩ (Fin.cast (hr j hkj hj.le) α) s
              (Fin.cast (hr (j + 1) (by omega) hj) β)
      have hP : P (orthProjLRAux T ℓ G (k + 1) (Or.inr hlt)) := by
        rw [orthProjLRAux_succ T ℓ G k hlt]
        intro hr α s β
        rw [orthProjLRStep_def,
          updateCorePair_cores_other _ k hlt _ _ _ ⟨j, hj⟩ (by dsimp; omega) (by dsimp; omega),
          orthProjLRState_cores_of_gt T ℓ G k (Or.inr (Nat.lt_of_succ_lt hlt)) j (by omega) hj]
        simp
      rw [← hhk] at hP
      exact hP (orthProjLRRank_eq_of_gt n r ℓ (k + 1) hk)

private lemma orthProjLRState_cores_of_lt_step (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    {k s : ℕ} (hk : k = 0 ∨ k < d) (hs : s = 0 ∨ s < d) (hks : k ≤ s)
    (j : ℕ) (hj : j < k) (hjd : j < d) :
    ∀ (α x β),
      (orthProjLRState T ℓ G s hs).cores ⟨j, hjd⟩ α x β =
        (orthProjLRState T ℓ G k hk).cores ⟨j, hjd⟩
          (Fin.cast (orthProjLRRank_eq_of_le_step hk hs hks _ hj.le) α) x
          (Fin.cast (orthProjLRRank_eq_of_le_step hk hs hks _ hj) β) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases heq : k = s + 1
    · subst heq; intro α x β; rfl
    · let hlt : s + 1 < d := hs.resolve_left (Nat.succ_ne_zero s)
      have hhs : hs = Or.inr hlt := Subsingleton.elim _ _
      let P (q : Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ) : Prop :=
        ∀ (hr : ∀ (i : Fin (d + 1)), i.1 ≤ k → q.1 i = orthProjLRRank n r ℓ k hk i)
          (α : Fin (q.1 (⟨j, hjd⟩ : Fin d).castSucc)) (x : Fin (n ⟨j, hjd⟩))
          (β : Fin (q.1 (⟨j, hjd⟩ : Fin d).succ)),
          q.2.cores ⟨j, hjd⟩ α x β =
            (orthProjLRState T ℓ G k hk).cores ⟨j, hjd⟩
              (Fin.cast (hr _ hj.le) α) x (Fin.cast (hr _ hj) β)
      have hP : P (orthProjLRAux T ℓ G (s + 1) (Or.inr hlt)) := by
        rw [orthProjLRAux_succ T ℓ G s hlt]
        intro hr α x β
        rw [orthProjLRStep_def,
          updateCorePair_cores_other _ s hlt _ _ _ ⟨j, hjd⟩ (by dsimp; omega) (by dsimp; omega),
          ih (Or.inr (Nat.lt_of_succ_lt hlt)) (by omega)]
        simp
      rw [← hhs] at hP
      exact hP (orthProjLRRank_eq_of_le_step hk hs hks)

private lemma coreVertUnfold_mul_suffix_orthProjLRState (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (m : ℕ) (hm : m + 1 < d) :
    coreVertUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m
        (Nat.lt_of_succ_lt hm) *
      suffixHorizUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) (m + 1) hm.le =
      orthProjLRVertUnfold T ℓ G m hm * suffixHorizUnfold T (m + 1) hm.le := by
  have hr_eq : orthProjLRRank n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm))
      ⟨m + 1, Nat.lt_succ_of_le hm.le⟩ = r ⟨m + 1, Nat.lt_succ_of_le hm.le⟩ :=
    orthProjLRRank_eq_of_gt n r ℓ m (Or.inr (Nat.lt_of_succ_lt hm)) (m + 1)
      (Nat.lt_succ_self m) hm.le
  have hsuf : suffixHorizUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm)))
      (m + 1) hm.le = (suffixHorizUnfold T (m + 1) hm.le).submatrix
        (finCongr hr_eq) id :=
    suffixHorizUnfold_congr (m + 1) hm.le
      (fun j hj hjd ↦ orthProjLRRank_eq_of_gt n r ℓ m _ j (by omega) hjd)
      (fun j hjk hj α s β ↦ orthProjLRState_cores_of_gt T ℓ G m _ j (by omega) hj α s β)
  rw [hsuf, orthProjLRVertUnfold_def]
  ext p I₂
  simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  refine ((finCongr hr_eq.symm).sum_comp fun β ↦
    coreVertUnfold (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hm))) m
      (Nat.lt_of_succ_lt hm) p β *
      suffixHorizUnfold T (m + 1) hm.le (finCongr hr_eq β) I₂).symm.trans ?_
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp

private lemma isLeftOrthogonalPrefix_orthProjLRState (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    ∀ (k : ℕ) (hk : k = 0 ∨ k < d) (j : Fin d), j.1 < k →
      (vertUnfold ((orthProjLRState T ℓ G k hk).cores j)).IsOrthonormalCols
  | 0, _, _, hj => by omega
  | k + 1, hk, j, hj => by
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      exact isLeftOrthogonalPrefix_orthProjLRStep
        (orthProjLRState T ℓ G k (Or.inr (Nat.lt_of_succ_lt hlt))) k hlt _
        (isOrthonormalCols_econQRQ _)
        (isLeftOrthogonalPrefix_orthProjLRState T ℓ G k (Or.inr (Nat.lt_of_succ_lt hlt))) j hj

/-- `orthProjLRSweep` produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_orthProjLRSweep (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    IsLeftOrthogonalTT (orthProjLRSweep T ℓ G) :=
  isLeftOrthogonalTT_iff.mpr fun j hj ↦
    isLeftOrthogonalPrefix_orthProjLRState T ℓ G (d - 1) (by omega) j (by omega)

/-- Multi-step Pythagorean error decomposition across all `d - 1` modes of `orthProjLRSweep`. -/
theorem frobeniusNorm_sq_sub_orthProjLRSweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ) :
    frobeniusNorm (T.eval - (orthProjLRSweep T ℓ G).eval) ^ 2 =
      ∑ k : Fin (d - 1),
        ‖(1 - orthProjLRBasis T ℓ G k.1 (by omega) * (orthProjLRBasis T ℓ G k.1 (by omega))ᵀ) *
          (orthProjLRVertUnfold T ℓ G k.1 (by omega) *
            suffixHorizUnfold T (k.1 + 1) (by omega))‖ ^ 2 := by
  let s := d - 1
  have hs : s = 0 ∨ s < d := by omega
  let term (i : ℕ) (hi : i + 1 < d) : ℝ :=
    ‖(1 - orthProjLRBasis T ℓ G i hi * (orthProjLRBasis T ℓ G i hi)ᵀ) *
      (orthProjLRVertUnfold T ℓ G i hi * suffixHorizUnfold T (i + 1) hi.le)‖ ^ 2
  have hrec : ∀ (t : ℕ) (m : ℕ) (hm : m = 0 ∨ m < d), m ≤ s → s - m = t →
      frobeniusNorm ((orthProjLRState T ℓ G m hm).eval - (orthProjLRState T ℓ G s hs).eval) ^ 2 =
        ∑ k : Fin s, if m ≤ k.1 then term k.1 (by omega) else 0 := by
    intro t; induction t with
    | zero =>
      intro m hm hms htm
      obtain rfl : m = s := by omega
      have hpeq : hm = hs := Subsingleton.elim _ _
      subst hpeq
      rw [sub_self, frobeniusNorm_zero, sq, mul_zero]
      exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
    | succ t ih =>
      intro m hm hms htm
      have hlt_ms : m < s := by omega
      have hlt : m + 1 < d := by omega
      have hm' : hm = Or.inr (Nat.lt_of_succ_lt hlt) := Subsingleton.elim _ _
      subst hm'
      have hpyth := frobeniusNorm_sq_sub_orthProjLRStep_pythagoras
        (orthProjLRRank_zero n r ℓ m (Or.inr (Nat.lt_of_succ_lt hlt)) ▸ hr0)
        (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hlt))) m hlt _
        (Q := orthProjLRBasis T ℓ G m hlt)
        (isOrthonormalCols_econQRQ _)
        (isLeftOrthogonalPrefix_orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hlt)))
        (orthProjLRState T ℓ G s hs)
        (fun j hj ↦ orthProjLRRank_eq_of_le_step (Or.inr hlt) hs (by omega) _ hj)
        (fun j hj α x β ↦ orthProjLRState_cores_of_lt_step T ℓ G (Or.inr hlt) hs (by omega)
          j hj (Nat.lt_trans hj hlt) α x β)
      have hstep_norm := frobeniusNorm_sub_orthProjLRStep
        (orthProjLRRank_zero n r ℓ m (Or.inr (Nat.lt_of_succ_lt hlt)) ▸ hr0)
        (orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hlt))) m hlt _
        (Q := orthProjLRBasis T ℓ G m hlt)
        (isLeftOrthogonalPrefix_orthProjLRState T ℓ G m (Or.inr (Nat.lt_of_succ_lt hlt)))
      rw [coreVertUnfold_mul_suffix_orthProjLRState T ℓ G m hlt] at hstep_norm
      rw [hpyth, hstep_norm, ← orthProjLRAux_eval_eq T ℓ G m hlt,
        ih (m + 1) (Or.inr hlt) (by omega) (by omega)]
      have hsplit : ∀ k : Fin s, (if m ≤ k.1 then term k.1 (by omega) else 0) =
          (if k = ⟨m, hlt_ms⟩ then term m hlt else 0) +
            (if m + 1 ≤ k.1 then term k.1 (by omega) else 0) := fun k ↦ by
        by_cases hkm : k.1 = m
        · have hk_eq : k = ⟨m, hlt_ms⟩ := Fin.ext hkm
          subst hk_eq; simp
        · have hk_ne : k ≠ ⟨m, hlt_ms⟩ := fun h ↦ hkm (congr_arg Fin.val h)
          by_cases hle : m ≤ k.1
          · have hle' : m + 1 ≤ k.1 := by omega
            simp [hk_ne, hle, hle']
          · have hle' : ¬ m + 1 ≤ k.1 := by omega
            simp [hk_ne, hle, hle']
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨m, hlt_ms⟩ : Fin s)
        (fun _ ↦ term m hlt)]
      simp [term]
  have h0 := hrec s 0 (Or.inl rfl) (Nat.zero_le s) (Nat.sub_zero s)
  simp only [Nat.zero_le, ↓reduceIte] at h0
  rw [orthProjLRSweep_def]
  exact h0

/-- Exact recovery for `orthProjLRSweep` when every mode's sketch spans `colRange` of the
remaining unfolding `V(Y_m) * H(T_{m+1:d})`. -/
theorem eval_orthProjLRSweep_eq_of_colRange_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (G : ∀ (m : ℕ) (hm : m + 1 < d),
      Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩))
        (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ)
    (hcol : ∀ (m : ℕ) (hm : m + 1 < d),
      colRange (orthProjLRVertUnfold T ℓ G m hm * suffixHorizUnfold T (m + 1) hm.le) ≤
        colRange (orthProjLRSketch T ℓ G m hm)) :
    (orthProjLRSweep T ℓ G).eval = T.eval := by
  have hstep : ∀ (k : ℕ) (hk : k = 0 ∨ k < d),
      (orthProjLRState T ℓ G k hk).eval = T.eval := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let hlt : k + 1 < d := hk.resolve_left (Nat.succ_ne_zero k)
      have hhk : hk = Or.inr hlt := Subsingleton.elim _ _
      rw [hhk, orthProjLRAux_eval_eq T ℓ G k hlt, eval_orthProjLRStep_eq_of_colRange_le _ k hlt _
        (Q := orthProjLRBasis T ℓ G k hlt)
        (isOrthonormalCols_econQRQ _), ih (Or.inr (Nat.lt_of_succ_lt hlt))]
      rw [coreVertUnfold_mul_suffix_orthProjLRState T ℓ G k hlt, orthProjLRBasis_def]
      exact (hcol k hlt).trans (colRange_le_colRange_econQRQ _)
  exact hstep (d - 1) (by omega)
end OrthProjLRSweep

/-! ### 2. Fixed-rank KRP randomized TT-rounding and computational cost -/

section FixedRankKRP
variable {d : ℕ} {n : Fin d → ℕ} {r ℓ : Fin (d + 1) → ℕ}

/-- Leading `k` columns `M(:, 1:k)` of a `w`-column matrix (`k ≤ w`). -/
@[nolint defsWithUnderscore]
def takeCols {α R : Type*} {w k : ℕ} (hk : k ≤ w) (M : Matrix α (Fin w) R) :
    Matrix α (Fin k) R :=
  M.submatrix id (Fin.castLE hk)

theorem takeCols_def {α R : Type*} {w k : ℕ} (hk : k ≤ w) (M : Matrix α (Fin w) R) :
    takeCols hk M = M.submatrix id (Fin.castLE hk) := by rfl

@[simp, grind =] theorem takeCols_apply {α R : Type*} {w k : ℕ} (hk : k ≤ w)
    (M : Matrix α (Fin w) R) (i : α) (j : Fin k) :
    takeCols hk M i j = M i (Fin.castLE hk j) := by rfl

/-- Slicing columns commutes with `suffixKRP`. -/
theorem takeCols_suffixKRP {R : Type*} [CommMonoid R] {w k : ℕ} (hk : k ≤ w)
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) R) (s : ℕ) :
    takeCols hk (suffixKRP Ω s) = suffixKRP (fun j ↦ takeCols hk (Ω j)) s := by
  ext I₂ c; simp

/-- Slicing columns of `krpPartialContractionsRL` equals direct contraction with sliced KRP
factors. -/
theorem takeCols_krpPartialContractionsRL_eq_mul_suffixKRP {R : Type*} [CommSemiring R]
    {w k : ℕ} (hk : k ≤ w) (T : TTDecomposition d n r R)
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) R) (s : ℕ) (hs : s ≤ d) :
    takeCols hk (krpPartialContractionsRL T Ω s hs) =
      suffixHorizUnfold T s hs * suffixKRP (fun j ↦ takeCols hk (Ω j)) s := by
  rw [krpPartialContractionsRL_eq_direct, krpPartialContractionDirect_def, takeCols_def,
    submatrix_mul_right, ← takeCols_def, takeCols_suffixKRP]

/-- Maximum interior target bond rank `max_{1 ≤ k ≤ d - 1} ℓ_k`. -/
@[nolint defsWithUnderscore]
def maxTargetRank (d : ℕ) (ℓ : Fin (d + 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (d + 1) ↦ 0 < j.1 ∧ j.1 < d).sup ℓ

theorem maxTargetRank_def (d : ℕ) (ℓ : Fin (d + 1) → ℕ) :
    maxTargetRank d ℓ =
      (Finset.univ.filter fun j : Fin (d + 1) ↦ 0 < j.1 ∧ j.1 < d).sup ℓ := by rfl

/-- Every interior target bond rank is bounded by `maxTargetRank d ℓ`. -/
theorem le_maxTargetRank (ℓ : Fin (d + 1) → ℕ) (m : ℕ) (hm : m + 1 < d) :
    ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ maxTargetRank d ℓ :=
  Finset.le_sup (f := ℓ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos m, hm⟩)

/-- Local right-sketch matrix `W_{m+1}(:, 1:ℓ_{m+1})` used at mode `m` of KRP fixed-rank
TT-rounding. -/
@[nolint defsWithUnderscore]
def randOrthKRPLocalSketch (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) {w : ℕ}
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w)
    (m : ℕ) (hm : m + 1 < d) :
    Matrix (Fin (r ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) (Fin (ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩)) ℝ :=
  takeCols (hℓ m hm) (krpPartialContractionsRL T Ω (m + 1) hm.le)

theorem randOrthKRPLocalSketch_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) {w : ℕ}
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w)
    (m : ℕ) (hm : m + 1 < d) :
    randOrthKRPLocalSketch T ℓ Ω hℓ m hm =
      takeCols (hℓ m hm) (krpPartialContractionsRL T Ω (m + 1) hm.le) := by rfl

/-- Fixed-rank KRP randomized TT-rounding: right-to-left KRP partial contractions followed by a
left-to-right thin/economy QR projection sweep. -/
@[nolint defsWithUnderscore]
noncomputable def ttRoundingRandOrthKRP (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    {w : ℕ} (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w) :
    TTDecomposition d n (orthProjLRSweepRank n r ℓ) ℝ :=
  orthProjLRSweep T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ)

theorem ttRoundingRandOrthKRP_def (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    {w : ℕ} (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w) :
    ttRoundingRandOrthKRP T ℓ Ω hℓ =
      orthProjLRSweep T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) := by rfl

/-- `ttRoundingRandOrthKRP` depends only on the KRP factor matrices `Ω_2, …, Ω_d` (`0 < j.1`). -/
theorem ttRoundingRandOrthKRP_congr_pos (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    {w : ℕ} {Ω₁ Ω₂ : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ}
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w)
    (hΩ : ∀ j : Fin d, 0 < j.1 → Ω₁ j = Ω₂ j) :
    ttRoundingRandOrthKRP T ℓ Ω₁ hℓ = ttRoundingRandOrthKRP T ℓ Ω₂ hℓ := by
  have hloc : randOrthKRPLocalSketch T ℓ Ω₁ hℓ = randOrthKRPLocalSketch T ℓ Ω₂ hℓ := by
    funext m hm
    rw [randOrthKRPLocalSketch_def, randOrthKRPLocalSketch_def,
      krpPartialContractionsRL_congr_ge T (m + 1) hm.le fun j hj ↦ hΩ j (by omega)]
  rw [ttRoundingRandOrthKRP_def, ttRoundingRandOrthKRP_def, hloc]

/-- Mode-`m` sketch factorization `S_m = V(Y_m) * H(X_{m+1:d}) * (Ω_d(:,1:ℓ) ⊙ ⋯ ⊙ Ω_{m+1}(:,1:ℓ))`
in fixed-rank KRP TT-rounding. -/
theorem randOrthKRPSketch_eq_mul_suffixKRP (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    {w : ℕ} (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w)
    (m : ℕ) (hm : m + 1 < d) :
    orthProjLRSketch T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) m hm =
      orthProjLRVertUnfold T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) m hm *
        suffixHorizUnfold T (m + 1) hm.le *
        suffixKRP (fun j ↦ takeCols (hℓ m hm) (Ω j)) (m + 1) := by
  rw [orthProjLRSketch_def, randOrthKRPLocalSketch_def,
    takeCols_krpPartialContractionsRL_eq_mul_suffixKRP, Matrix.mul_assoc]

/-- At mode `0`, the initial sketch `S_0` matches `X_(1) * (Ω_d(:,1:ℓ_1) ⊙ ⋯ ⊙ Ω_2(:,1:ℓ_1))`. -/
theorem randOrthKRPSketch_zero_eq_ttUnfold_mul_suffixKRP [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) {w : ℕ}
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w) (hd : 0 + 1 < d) :
    ttUnfold 1 hd.le T.eval * suffixKRP (fun j ↦ takeCols (hℓ 0 hd) (Ω j)) 1 =
      (orthProjLRSketch T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) 0 hd).submatrix
        (fun I₁ : TTPrefixIdx n 1 hd.le ↦ (I₁ 0, ⟨0, NeZero.pos (r 0)⟩)) id := by
  rw [ttUnfold_one_mul_suffixKRP T _ hd.le, orthProjLRSketch_def, orthProjLRVertUnfold_zero,
    randOrthKRPLocalSketch_def, takeCols_krpPartialContractionsRL_eq_mul_suffixKRP,
    krpPartialContractionsRL_eq_direct, krpPartialContractionDirect_def]
  rfl

/-- Fixed-rank KRP randomized TT-rounding produces a left-orthogonal TT decomposition. -/
theorem isLeftOrthogonalTT_ttRoundingRandOrthKRP (T : TTDecomposition d n r ℝ)
    (ℓ : Fin (d + 1) → ℕ) {w : ℕ} (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w) :
    IsLeftOrthogonalTT (ttRoundingRandOrthKRP T ℓ Ω hℓ) :=
  isLeftOrthogonalTT_orthProjLRSweep T ℓ _

/-- Every interior bond rank of `ttRoundingRandOrthKRP` is bounded by `ℓ j`. -/
theorem ttRoundingRandOrthKRP_rank_le (j : Fin (d + 1)) (hj0 : 0 < j.1) (hjd : j.1 < d) :
    orthProjLRSweepRank n r ℓ j ≤ ℓ j :=
  orthProjLRSweepRank_le n r ℓ j hj0 hjd

/-- Modewise Pythagorean error decomposition for `ttRoundingRandOrthKRP`. -/
theorem frobeniusNorm_sq_sub_ttRoundingRandOrthKRP [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) {w : ℕ}
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w) :
    frobeniusNorm (T.eval - (ttRoundingRandOrthKRP T ℓ Ω hℓ).eval) ^ 2 =
      ∑ k : Fin (d - 1),
        ‖(1 - orthProjLRBasis T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) k.1 (by omega) *
            (orthProjLRBasis T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) k.1 (by omega))ᵀ) *
          (orthProjLRVertUnfold T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) k.1 (by omega) *
            suffixHorizUnfold T (k.1 + 1) (by omega))‖ ^ 2 :=
  frobeniusNorm_sq_sub_orthProjLRSweep hr0 T ℓ _

/-- Exact recovery for `ttRoundingRandOrthKRP` when each mode's KRP sketch spans `colRange` of
`V(Y_m) * H(T_{m+1:d})`. -/
theorem eval_ttRoundingRandOrthKRP_eq_of_colRange_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) {w : ℕ}
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin w) ℝ)
    (hℓ : ∀ (m : ℕ) (hm : m + 1 < d), ℓ ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ≤ w)
    (hcol : ∀ (m : ℕ) (hm : m + 1 < d),
      colRange (orthProjLRVertUnfold T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) m hm *
        suffixHorizUnfold T (m + 1) hm.le) ≤
        colRange (orthProjLRSketch T ℓ (randOrthKRPLocalSketch T ℓ Ω hℓ) m hm)) :
    (ttRoundingRandOrthKRP T ℓ Ω hℓ).eval = T.eval :=
  eval_orthProjLRSweep_eq_of_colRange_le T ℓ _ hcol

/-- Total leading-term flop count `C_{\mathrm{FixRank}}` of fixed-rank KRP TT-rounding under
uniform mode size `n`, input rank `r`, and target rank `ℓ`. -/
@[nolint defsWithUnderscore]
def fixRankFlops (d n r ℓ : ℕ) : ℕ :=
  partContLeadingFlops d 2 n r ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
    4 * (d - 2) * n * ℓ ^ 2 * r + 4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * r

theorem fixRankFlops_def (d n r ℓ : ℕ) :
    fixRankFlops d n r ℓ =
      partContLeadingFlops d 2 n r ℓ + 2 * (d - 2) * n * ℓ * r ^ 2 +
        4 * (d - 2) * n * ℓ ^ 2 * r + 4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * r := by rfl

/-- Closed-form polynomial decomposition of `fixRankFlops`, combining the `2 (d - 2) n r^2 ℓ`
partial-contraction cost with the `2 (d - 2) n ℓ r^2` next-core projection cost into
`4 (d - 2) n r^2 ℓ`. -/
theorem fixRankFlops_eq (d n r ℓ : ℕ) :
    fixRankFlops d n r ℓ =
      4 * (d - 2) * n * r ^ 2 * ℓ + 4 * (d - 2) * n * ℓ ^ 2 * r +
        4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * r := by
  rw [fixRankFlops_def, partContLeadingFlops_eq]
  ring

/-- The `n * r ^ 2 * ℓ` leading term `4 * (d - 2) * n * r ^ 2 * ℓ` differs from
`4 * d * n * r ^ 2 * ℓ` by `8 * n * r ^ 2 * ℓ` for `2 ≤ d`. -/
theorem fixRankLeadingTerm_diff {d : ℕ} (hd : 2 ≤ d) (n r ℓ : ℕ) :
    4 * d * n * r ^ 2 * ℓ - 4 * (d - 2) * n * r ^ 2 * ℓ = 8 * n * r ^ 2 * ℓ := by
  have h1 : 4 * d * n * r ^ 2 * ℓ =
      8 * n * r ^ 2 * ℓ + 4 * (d - 2) * n * r ^ 2 * ℓ := by
    zify [hd]
    ring
  exact Nat.sub_eq_of_eq_add h1

/-- Explicit upper bound `fixRankFlops d n r ℓ ≤ 12 * d * n * r ^ 2 * ℓ` when `2 ≤ d`, `1 ≤ r`,
and `ℓ ≤ r`. -/
theorem fixRankFlops_le {d n r ℓ : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hℓ : ℓ ≤ r) :
    fixRankFlops d n r ℓ ≤ 12 * d * n * r ^ 2 * ℓ := by
  rw [fixRankFlops_eq]
  have h1 : ℓ ^ 2 * r ≤ r ^ 2 * ℓ := by
    calc ℓ ^ 2 * r = ℓ * ℓ * r := by ring
      _ ≤ r * ℓ * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_right ℓ hℓ)
      _ = r ^ 2 * ℓ := by ring
  have h2 : ℓ ^ 3 ≤ r ^ 2 * ℓ := by
    calc ℓ ^ 3 = ℓ ^ 2 * ℓ := by ring
      _ ≤ r ^ 2 * ℓ := Nat.mul_le_mul_right ℓ (Nat.pow_le_pow_left hℓ 2)
  have h3 : ℓ * r ≤ r ^ 2 * ℓ := by
    calc ℓ * r = 1 * (ℓ * r) := (Nat.one_mul _).symm
      _ ≤ r * (ℓ * r) := Nat.mul_le_mul_right _ hr
      _ = r ^ 2 * ℓ := by ring
  have h4 : 4 * (d - 2) + 4 * (d - 2) + 4 * (d - 1) + 4 ≤ 12 * d := by omega
  calc 4 * (d - 2) * n * r ^ 2 * ℓ + 4 * (d - 2) * n * ℓ ^ 2 * r +
        4 * (d - 1) * n * ℓ ^ 3 + 4 * n * ℓ * r
      = 4 * (d - 2) * n * (r ^ 2 * ℓ) + 4 * (d - 2) * n * (ℓ ^ 2 * r) +
        4 * (d - 1) * n * (ℓ ^ 3) + 4 * n * (ℓ * r) := by ring
    _ ≤ 4 * (d - 2) * n * (r ^ 2 * ℓ) + 4 * (d - 2) * n * (r ^ 2 * ℓ) +
        4 * (d - 1) * n * (r ^ 2 * ℓ) + 4 * n * (r ^ 2 * ℓ) := by gcongr
    _ = (4 * (d - 2) + 4 * (d - 2) + 4 * (d - 1) + 4) * (n * r ^ 2 * ℓ) := by ring
    _ ≤ 12 * d * (n * r ^ 2 * ℓ) := Nat.mul_le_mul_right _ h4
    _ = 12 * d * n * r ^ 2 * ℓ := by ring

/-- Asymptotic `O(d * n * r ^ 2 * ℓ)` scaling of `fixRankFlops` as `d → ∞` when `1 ≤ r` and
`ℓ ≤ r`. -/
theorem fixRankFlops_isBigO {n r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : ℓ ≤ r) :
    (fun d : ℕ ↦ (fixRankFlops d n r ℓ : ℝ)) =O[atTop]
      (fun d : ℕ ↦ ((d * n * r ^ 2 * ℓ : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 12 (eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle := fixRankFlops_le (n := n) hd hr hℓ
  exact_mod_cast (by linarith : fixRankFlops d n r ℓ ≤ 12 * (d * n * r ^ 2 * ℓ))

/-- Random numbers generated by Orthogonalize-then-Randomize: `d - 1` sketch matrices of size
`r × ℓ`. -/
@[nolint defsWithUnderscore]
def orthRandRNGs (d r ℓ : ℕ) : ℕ := (d - 1) * r * ℓ
theorem orthRandRNGs_def (d r ℓ : ℕ) : orthRandRNGs d r ℓ = (d - 1) * r * ℓ := by rfl

/-- Random numbers generated by Randomize-then-Orthogonalize: boundary cores `1 × n × ℓ` and
`ℓ × n × 1` plus `d - 2` interior cores `ℓ × n × ℓ`. -/
@[nolint defsWithUnderscore]
def randOrthRNGs (d n ℓ : ℕ) : ℕ := 2 * n * ℓ + (d - 2) * n * ℓ ^ 2
theorem randOrthRNGs_def (d n ℓ : ℕ) :
    randOrthRNGs d n ℓ = 2 * n * ℓ + (d - 2) * n * ℓ ^ 2 := by rfl

/-- Random numbers generated by KRP fixed-rank TT-rounding: `d - 1` factor matrices `Ω_2, …, Ω_d`
of size `n × ℓ`. -/
@[nolint defsWithUnderscore]
def randOrthKRPRNGs (d n ℓ : ℕ) : ℕ := (d - 1) * n * ℓ
theorem randOrthKRPRNGs_def (d n ℓ : ℕ) : randOrthKRPRNGs d n ℓ = (d - 1) * n * ℓ := by rfl

/-- KRP sketching strictly reduces random number generation compared to Gaussian TT sketching
whenever `3 ≤ d`, `1 ≤ n`, and `2 ≤ ℓ`. -/
theorem randOrthKRPRNGs_lt_randOrthRNGs {d n ℓ : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    randOrthKRPRNGs d n ℓ < randOrthRNGs d n ℓ := by
  rw [randOrthKRPRNGs_def, randOrthRNGs_def]
  have hd1 : d - 1 = 1 + (d - 2) := by omega
  rw [hd1]
  have hpos : 0 < (d - 2) * n := Nat.mul_pos (by omega) hn
  have hsq : ℓ < ℓ ^ 2 := by nlinarith
  nlinarith
end FixedRankKRP

end Papers.arxiv_2511_03598

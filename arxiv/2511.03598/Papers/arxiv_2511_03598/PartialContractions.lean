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

public import Papers.arxiv_2511_03598.ClassicalRounding

/-!
# KRP Partial Contractions and Left-to-Right Orthogonal-Projection Updates

Right-to-left and left-to-right Khatri–Rao product (KRP) partial contractions and flop counts,
together with the single-step left-to-right orthogonal-projection core update, perturbation
identity, exact-recovery criterion, and Pythagorean error decomposition from Sections 3.1–3.2 of
Al Daas, Ballard, Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved under
standard Lean axioms.

## Main declarations

- `revSuffixEquiv`, `suffixKRP`, `suffixKRP_eq_piKhatriRao_submatrix`, `suffixKRP_step`:
  suffix Khatri–Rao product matrices and recursive decomposition.
- `krpPartialContractionDirect`, `krpPartialContractionsRL`, `krpPartialContractionsRL_eq_direct`,
  `ttUnfold_one_mul_suffixKRP`: right-to-left MTTKRP partial contractions and equivalence to
  direct multi-core horizontal unfolding contraction.
- `prefixKRP`, `krpPartialContractionsLR`, `krpPartialContractionsLR_eq_transpose_mul`:
  dual left-to-right KRP partial contractions.
- `partContInitFlops`, `partContMTTKRPFlops`, `partContStepFlops`, `partContExactFlops`,
  `partContExactFlops_eq`, `partContLeadingFlops`, `partContLeadingFlops_eq`: exact and
  leading-order MTTKRP flop counts.
- `orthProjLRStep`, `isLeftOrthogonalPrefix_orthProjLRStep`, `frobeniusNorm_sub_orthProjLRStep`,
  `eval_orthProjLRStep_eq_of_colRange_le`, `frobeniusNorm_sq_sub_orthProjLRStep_pythagoras`:
  single-step left-to-right orthogonal-projection update, perturbation, exact recovery, and
  Pythagorean orthogonality.

## Source correspondence

- `main.tex` lines 182–268.
- `algo/KRP_PartialContratctionRL.tex`,
  `tikz/partialcontraction_krp.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. KRP partial contractions and computational cost -/

section KRPPartialContractions
variable {d ℓ : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

private lemma fin_dep_val_eq {α : Type*} {m : α → ℕ} {a b : α} (f : ∀ x, Fin (m x)) (h : a = b) :
    (f a : ℕ) = f b := by subst h; rfl

private lemma mat_apply_fin_congr {p₁ p₂ : Fin d} (hp : p₁ = p₂)
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R)
    (x₁ : Fin (n p₁)) (x₂ : Fin (n p₂)) (hx : (x₁ : ℕ) = x₂) (c : Fin ℓ) :
    Ω p₁ x₁ c = Ω p₂ x₂ c := by
  cases hp; cases Fin.ext hx; rfl

private lemma submatrix_mul_equiv {α β β' γ S : Type*} [Fintype β] [Fintype β'] [Semiring S]
    (A : Matrix α β S) (B : Matrix β γ S) (e : β' ≃ β) :
    A.submatrix id e * B.submatrix e id = A * B := by
  ext i j; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  exact e.sum_comp fun b ↦ A i b * B b j

/-- Mode-reversal equivalence matching `TTSuffixIdx n k` with reversed modes `d - 1, …, k`. -/
@[nolint defsWithUnderscore]
def revSuffixEquiv (n : Fin d → ℕ) (k : ℕ) :
    TTSuffixIdx n k ≃ ((j : Fin (d - k)) → Fin (n ⟨d - 1 - j.1, by omega⟩)) where
  toFun I₂ j := Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I₂ ⟨d - k - 1 - j.1, by omega⟩)
  invFun J j := Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (J ⟨d - k - 1 - j.1, by omega⟩)
  left_inv I₂ := funext fun j ↦ Fin.ext (by
    simp only [Fin.val_cast]; exact fin_dep_val_eq I₂ (Fin.ext (by dsimp; omega)))
  right_inv J := funext fun j ↦ Fin.ext (by
    simp only [Fin.val_cast]; exact fin_dep_val_eq J (Fin.ext (by dsimp; omega)))

section SuffixKRP
variable [CommMonoid R] (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R)

/-- Khatri–Rao product of sketch factor matrices `Ω` across suffix modes `k, …, d - 1`. -/
@[nolint defsWithUnderscore]
def suffixKRP (k : ℕ) : Matrix (TTSuffixIdx n k) (Fin ℓ) R :=
  piKhatriRao fun j : Fin (d - k) ↦ Ω ⟨k + j.1, by omega⟩

theorem suffixKRP_def (k : ℕ) :
    suffixKRP Ω k = piKhatriRao fun j : Fin (d - k) ↦ Ω ⟨k + j.1, by omega⟩ := by rfl

@[simp, grind =] theorem suffixKRP_apply (k : ℕ) (I₂ : TTSuffixIdx n k) (c : Fin ℓ) :
    suffixKRP Ω k I₂ c = ∏ j : Fin (d - k), Ω ⟨k + j.1, by omega⟩ (I₂ j) c := by rfl

/-- `suffixKRP Ω k` equals `piKhatriRao` of the reversed factors `Ω_d ⊙ ⋯ ⊙ Ω_{k+1}`. -/
theorem suffixKRP_eq_piKhatriRao_submatrix (k : ℕ) :
    suffixKRP Ω k = (piKhatriRao fun j : Fin (d - k) ↦
      Ω ⟨d - 1 - j.1, by omega⟩).submatrix (revSuffixEquiv n k) id := by
  ext I₂ c; simp only [suffixKRP_apply, submatrix_apply, id_eq, piKhatriRao_apply]
  let e : Fin (d - k) ≃ Fin (d - k) :=
    { toFun := fun j ↦ ⟨d - k - 1 - j.1, by omega⟩
      invFun := fun j ↦ ⟨d - k - 1 - j.1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  refine (e.prod_comp fun j : Fin (d - k) ↦ Ω ⟨k + j.1, by omega⟩ (I₂ j) c).symm.trans ?_
  refine Finset.prod_congr rfl fun j _ ↦
    mat_apply_fin_congr (Fin.ext (by dsimp [e]; omega)) Ω _ _ (by simp [revSuffixEquiv, e]) c

@[simp, grind =] theorem suffixKRP_last :
    suffixKRP Ω d = of fun _ _ ↦ 1 := by
  ext I₂ c; simp only [suffixKRP_apply, of_apply]
  exact Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.2; omega)

/-- Recursive KRP decomposition `suffixKRP Ω k = (suffixKRP Ω (k + 1) ⊙ Ω_k)` along
`suffixIdxConsEquiv`. -/
theorem suffixKRP_step (k : ℕ) (hk : k < d) :
    suffixKRP Ω k = ((suffixKRP Ω (k + 1)).khatriRao (Ω ⟨k, hk⟩)).submatrix
      (suffixIdxConsEquiv n k hk) id := by
  ext I₂ c
  simp only [suffixKRP_apply, submatrix_apply, id_eq, khatriRao_apply, suffixIdxConsEquiv_apply]
  let e : Fin ((d - (k + 1)) + 1) ≃ Fin (d - k) := finCongr (by omega)
  rw [← e.prod_comp, Fin.prod_univ_succ, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ mat_apply_fin_congr (Fin.ext (by dsimp [e]; omega)) Ω
    _ _ (by simp only [Fin.val_cast]; exact fin_dep_val_eq I₂ (Fin.ext rfl)) c
end SuffixKRP

section RLContraction
variable [CommSemiring R] (T : TTDecomposition d n r R)
  (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R)

/-- Direct multi-core KRP partial contraction `H(X_{k:d}) (Ω_d ⊙ ⋯ ⊙ Ω_k)`. -/
@[nolint defsWithUnderscore]
def krpPartialContractionDirect (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, by omega⟩)) (Fin ℓ) R :=
  suffixHorizUnfold T k hk * suffixKRP Ω k

theorem krpPartialContractionDirect_def (k : ℕ) (hk : k ≤ d) :
    krpPartialContractionDirect T Ω k hk = suffixHorizUnfold T k hk * suffixKRP Ω k := by rfl

@[simp, grind =] theorem krpPartialContractionDirect_apply (k : ℕ) (hk : k ≤ d) (α c) :
    krpPartialContractionDirect T Ω k hk α c =
      (suffixHorizUnfold T k hk * suffixKRP Ω k) α c := by rfl

/-- Right-to-left sequential MTTKRP partial contractions `W_k = H(X_k) [W_{k+1} ⊙ Ω_k]`. -/
@[nolint defsWithUnderscore]
def krpPartialContractionsRL (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, by omega⟩)) (Fin ℓ) R :=
  if hlt : k < d then
    coreHorizUnfold T k hlt * ((krpPartialContractionsRL (k + 1) hlt).khatriRao (Ω ⟨k, hlt⟩))
  else
    of fun α _ ↦ if α.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega

@[simp, grind =] theorem krpPartialContractionsRL_last :
    krpPartialContractionsRL T Ω d le_rfl = of fun α _ ↦ if α.1 = 0 then 1 else 0 := by
  rw [krpPartialContractionsRL]; simp

@[simp, grind =] theorem krpPartialContractionsRL_step (k : ℕ) (hk : k < d) :
    krpPartialContractionsRL T Ω k hk.le = coreHorizUnfold T k hk *
      ((krpPartialContractionsRL T Ω (k + 1) hk).khatriRao (Ω ⟨k, hk⟩)) := by
  rw [krpPartialContractionsRL]; simp [hk]

/-- Last-core initialization `W_d = H(X_d) Ω_d` when the right boundary rank is `1`. -/
theorem krpPartialContractionsRL_pred_last (hd : 0 < d) (hrd : r (Fin.last d) = 1) :
    krpPartialContractionsRL T Ω (d - 1) (by omega) =
      (coreHorizUnfold T (d - 1) (by omega)).submatrix id
        (fun i ↦ (⟨0, by
          have h : r ⟨d - 1 + 1, by omega⟩ = r (Fin.last d) :=
            congr_arg r (Fin.ext (by dsimp; omega))
          omega⟩, i)) * Ω ⟨d - 1, by omega⟩ := by
  have hlt : d - 1 < d := by omega
  have hlast : r ⟨d - 1 + 1, by omega⟩ = 1 :=
    (congr_arg r (Fin.ext (by dsimp; omega))).trans hrd
  have heq : krpPartialContractionsRL T Ω (d - 1 + 1) hlt =
      of fun α _ ↦ if α.1 = 0 then 1 else 0 := by
    rw [krpPartialContractionsRL]; simp [show ¬ d - 1 + 1 < d by omega]
  rw [krpPartialContractionsRL_step T Ω (d - 1) hlt, heq]
  ext α c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, id_eq, khatriRao_apply,
    of_apply]
  rw [Finset.sum_eq_single ⟨0, by omega⟩
    (fun β _ hβ ↦ False.elim (hβ (Fin.ext (by have := β.2; dsimp; omega))))
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- `krpPartialContractionsRL T Ω k hk` depends only on the suffix factors `Ω j` with `k ≤ j.1`. -/
theorem krpPartialContractionsRL_congr_ge {Ω₁ Ω₂ : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R}
    (k : ℕ) (hk : k ≤ d) (hΩ : ∀ j : Fin d, k ≤ j.1 → Ω₁ j = Ω₂ j) :
    krpPartialContractionsRL T Ω₁ k hk = krpPartialContractionsRL T Ω₂ k hk := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    simp
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [krpPartialContractionsRL_step T Ω₁ k hlt, krpPartialContractionsRL_step T Ω₂ k hlt,
      ih (k + 1) hlt (fun j hj ↦ hΩ j (by omega)) (by omega), hΩ ⟨k, hlt⟩ le_rfl]

/-- Equivalence of sequential right-to-left MTTKRP partial contractions and direct contraction
against `suffixKRP`. -/
theorem krpPartialContractionsRL_eq_direct (k : ℕ) (hk : k ≤ d) :
    krpPartialContractionsRL T Ω k hk = krpPartialContractionDirect T Ω k hk := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α c
    let I₀ : TTSuffixIdx n k := fun j ↦ False.elim (by have := j.2; omega)
    rw [krpPartialContractionsRL_last, of_apply, krpPartialContractionDirect_apply,
      Matrix.mul_apply, Finset.sum_eq_single I₀
        (fun _ _ hg ↦ (hg (funext fun j ↦ False.elim (by have := j.2; omega))).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [krpPartialContractionsRL_step T Ω k hlt, ih (k + 1) hlt (by omega),
      krpPartialContractionDirect_def, krpPartialContractionDirect_def,
      suffixHorizUnfold_eq_mul_kronecker T k hlt, suffixKRP_step Ω k hlt,
      submatrix_mul_equiv, Matrix.mul_assoc, kronecker_mul_khatriRao, Matrix.one_mul]

/-- Contracting the first-mode unfolding `ttUnfold 1 hd T.eval` with `suffixKRP Ω 1` equals
`coreVertUnfold T 0 hd * krpPartialContractionsRL T Ω 1 hd`. -/
theorem ttUnfold_one_mul_suffixKRP [NeZero (r 0)] [NeZero (r (Fin.last d))] (hd : 1 ≤ d) :
    ttUnfold 1 hd T.eval * suffixKRP Ω 1 =
      (coreVertUnfold T 0 hd * krpPartialContractionsRL T Ω 1 hd).submatrix
        (fun I₁ : TTPrefixIdx n 1 hd ↦ (I₁ 0, ⟨0, NeZero.pos (r 0)⟩)) id := by
  rw [ttUnfold_eval_eq_mul T 1 hd, Matrix.mul_assoc, ← krpPartialContractionDirect_def,
    ← krpPartialContractionsRL_eq_direct]
  have hp : prefixVertUnfold T 1 hd = (coreVertUnfold T 0 hd).submatrix
      (fun I₁ : TTPrefixIdx n 1 hd ↦ (I₁ 0, ⟨0, NeZero.pos (r 0)⟩)) id := by
    ext I₁ β
    rw [prefixVertUnfold_succ_eq_kronecker_mul, submatrix_apply, id_eq, prefixIdxSuccEquiv_apply,
      Matrix.mul_apply, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single (I₁ 0)
      (fun j _ hj ↦ Finset.sum_eq_zero fun α _ ↦ by
        change (1 : Matrix (Fin (n ⟨0, hd⟩)) (Fin (n ⟨0, hd⟩)) R) (I₁ 0) j *
          prefixVertUnfold T 0 (Nat.zero_le d) (fun i ↦ I₁ i.castSucc) α *
          coreVertUnfold T 0 hd (j, α) β = 0
        rw [one_apply_ne (Ne.symm hj), zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    refine (Finset.sum_eq_single ⟨0, NeZero.pos (r 0)⟩
      (fun α _ hα ↦ by
        change (1 : Matrix (Fin (n ⟨0, hd⟩)) (Fin (n ⟨0, hd⟩)) R) (I₁ 0) (I₁ 0) *
          prefixVertUnfold T 0 (Nat.zero_le d) (fun i ↦ I₁ i.castSucc) α *
          coreVertUnfold T 0 hd (I₁ 0, α) β = 0
        rw [prefixVertUnfold_zero, one_apply_ne (Ne.symm hα), mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    change (1 : Matrix (Fin (n ⟨0, hd⟩)) (Fin (n ⟨0, hd⟩)) R) (I₁ 0) (I₁ 0) *
      prefixVertUnfold T 0 (Nat.zero_le d) (fun i ↦ I₁ i.castSucc) ⟨0, NeZero.pos (r 0)⟩ *
      coreVertUnfold T 0 hd (I₁ 0, ⟨0, NeZero.pos (r 0)⟩) β = _
    rw [one_apply_eq, prefixVertUnfold_zero, one_apply_eq, mul_one, one_mul,
      submatrix_apply, id_eq]
  rw [hp]; ext I₁ c; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
end RLContraction

section LRContraction
variable [CommMonoid R]

/-- Khatri–Rao product of sketch factor matrices `Ω` across prefix modes `0, …, k - 1`. -/
@[nolint defsWithUnderscore]
def prefixKRP (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R) (k : ℕ) (hk : k ≤ d) :
    Matrix (TTPrefixIdx n k hk) (Fin ℓ) R :=
  piKhatriRao fun i : Fin k ↦ Ω (Fin.castLE hk i)

theorem prefixKRP_def (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R) (k : ℕ) (hk : k ≤ d) :
    prefixKRP Ω k hk = piKhatriRao fun i : Fin k ↦ Ω (Fin.castLE hk i) := by rfl

@[simp, grind =] theorem prefixKRP_apply (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R)
    (k : ℕ) (hk : k ≤ d) (I₁ : TTPrefixIdx n k hk) (c : Fin ℓ) :
    prefixKRP Ω k hk I₁ c = ∏ i : Fin k, Ω (Fin.castLE hk i) (I₁ i) c := by rfl

theorem prefixKRP_succ (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R) (k : ℕ)
    (hk : k + 1 ≤ d) :
    prefixKRP Ω (k + 1) hk =
      ((Ω ⟨k, hk⟩).khatriRao (prefixKRP Ω k (Nat.le_of_succ_le hk))).submatrix
        (prefixIdxSuccEquiv n k hk) id := by
  ext I₁ c
  simp only [prefixKRP_apply, submatrix_apply, id_eq, khatriRao_apply, prefixIdxSuccEquiv_apply,
    Fin.prod_univ_castSucc, mul_comm]
  rfl
end LRContraction

section LRContractionAlg
variable [CommSemiring R] (T : TTDecomposition d n r R)
  (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R)

/-- Left-to-right sequential KRP partial contractions dual to `krpPartialContractionsRL`. -/
@[nolint defsWithUnderscore]
def krpPartialContractionsLR :
    (k : ℕ) → (hk : k ≤ d) → Matrix (Fin (r ⟨k, by omega⟩)) (Fin ℓ) R
  | 0, _ => of fun β _ ↦ if β.1 = 0 then 1 else 0
  | k + 1, hk =>
      (coreVertUnfold T k hk)ᵀ *
        ((Ω ⟨k, hk⟩).khatriRao (krpPartialContractionsLR k (Nat.le_of_succ_le hk)))

@[simp, grind =] theorem krpPartialContractionsLR_zero (hk : 0 ≤ d) :
    krpPartialContractionsLR T Ω 0 hk = of fun β _ ↦ if β.1 = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem krpPartialContractionsLR_succ (k : ℕ) (hk : k + 1 ≤ d) :
    krpPartialContractionsLR T Ω (k + 1) hk = (coreVertUnfold T k hk)ᵀ *
      ((Ω ⟨k, hk⟩).khatriRao (krpPartialContractionsLR T Ω k (Nat.le_of_succ_le hk))) := by rfl

/-- Left-to-right KRP partial contractions equal `(prefixVertUnfold T k hk)ᵀ * prefixKRP Ω k hk`. -/
theorem krpPartialContractionsLR_eq_transpose_mul [NeZero (r 0)] (k : ℕ) (hk : k ≤ d) :
    krpPartialContractionsLR T Ω k hk = (prefixVertUnfold T k hk)ᵀ * prefixKRP Ω k hk := by
  induction k with
  | zero =>
    ext β c
    let I₀ : TTPrefixIdx n 0 hk := fun i ↦ i.elim0
    rw [krpPartialContractionsLR_zero, of_apply, Matrix.mul_apply,
      Finset.sum_eq_single I₀
        (fun _ _ hg ↦ (hg (funext fun i ↦ i.elim0)).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      transpose_apply, prefixVertUnfold_zero, prefixKRP_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Matrix.one_apply, Fin.ext_iff]
    split_ifs with h1 h2 <;> first | rfl | omega
  | succ k ih =>
    rw [krpPartialContractionsLR_succ, ih (Nat.le_of_succ_le hk),
      prefixVertUnfold_succ_eq_kronecker_mul, prefixKRP_succ]
    have htr : ((((1 : Matrix (Fin (n ⟨k, hk⟩)) _ R) ⊗ₖ
          prefixVertUnfold T k (Nat.le_of_succ_le hk)) * coreVertUnfold T k hk).submatrix
          (prefixIdxSuccEquiv n k hk) id)ᵀ =
        ((coreVertUnfold T k hk)ᵀ * ((1 : Matrix (Fin (n ⟨k, hk⟩)) _ R) ⊗ₖ
          (prefixVertUnfold T k (Nat.le_of_succ_le hk))ᵀ)).submatrix
          id (prefixIdxSuccEquiv n k hk) := by
      rw [transpose_submatrix, transpose_mul, ← kroneckerMap_transpose, transpose_one]
    rw [htr, submatrix_mul_equiv, Matrix.mul_assoc, kronecker_mul_khatriRao, Matrix.one_mul]
end LRContractionAlg

section PartContFlops
/-- Initial matrix-product flop count `2 * n * r * ℓ` for the rightmost core contraction. -/
@[nolint defsWithUnderscore]
def partContInitFlops (n r ℓ : ℕ) : ℕ := 2 * n * r * ℓ
theorem partContInitFlops_def (n r ℓ : ℕ) : partContInitFlops n r ℓ = 2 * n * r * ℓ := by rfl

/-- Exact single-mode MTTKRP flop count `2 * n * r ^ 2 * ℓ + 2 * r ^ 2 * ℓ` at an interior mode. -/
@[nolint defsWithUnderscore]
def partContMTTKRPFlops (n r ℓ : ℕ) : ℕ := 2 * n * r ^ 2 * ℓ + 2 * r ^ 2 * ℓ
theorem partContMTTKRPFlops_def (n r ℓ : ℕ) :
    partContMTTKRPFlops n r ℓ = 2 * n * r ^ 2 * ℓ + 2 * r ^ 2 * ℓ := by rfl

/-- Leading-order single-mode MTTKRP flop count `2 * n * r ^ 2 * ℓ`. -/
@[nolint defsWithUnderscore]
def partContStepFlops (n r ℓ : ℕ) : ℕ := 2 * n * r ^ 2 * ℓ
theorem partContStepFlops_def (n r ℓ : ℕ) : partContStepFlops n r ℓ = 2 * n * r ^ 2 * ℓ := by rfl

/-- Exact flop count of right-to-left KRP partial contractions from mode `t` to `d` including
initialization and lower-order MTTKRP terms. -/
@[nolint defsWithUnderscore]
def partContExactFlops (d t n r ℓ : ℕ) : ℕ :=
  partContInitFlops n r ℓ + ∑ _ ∈ Finset.Ico t d, partContMTTKRPFlops n r ℓ
theorem partContExactFlops_def (d t n r ℓ : ℕ) : partContExactFlops d t n r ℓ =
    partContInitFlops n r ℓ + ∑ _ ∈ Finset.Ico t d, partContMTTKRPFlops n r ℓ := by rfl

/-- Closed form of `partContExactFlops`. -/
theorem partContExactFlops_eq (d t n r ℓ : ℕ) :
    partContExactFlops d t n r ℓ =
      2 * n * r * ℓ + (d - t) * (2 * n * r ^ 2 * ℓ + 2 * r ^ 2 * ℓ) := by
  simp [partContExactFlops, partContInitFlops, partContMTTKRPFlops, Nat.card_Ico]

/-- Leading-order flop count `∑_{k=t}^{d-1} 2 * n * r ^ 2 * ℓ` of right-to-left KRP partial
contractions. -/
@[nolint defsWithUnderscore]
def partContLeadingFlops (d t n r ℓ : ℕ) : ℕ :=
  ∑ _ ∈ Finset.Ico t d, partContStepFlops n r ℓ
theorem partContLeadingFlops_def (d t n r ℓ : ℕ) :
    partContLeadingFlops d t n r ℓ = ∑ _ ∈ Finset.Ico t d, partContStepFlops n r ℓ := by rfl

/-- Closed form `partContLeadingFlops d t n r ℓ = 2 * (d - t) * n * r ^ 2 * ℓ`. -/
theorem partContLeadingFlops_eq (d t n r ℓ : ℕ) :
    partContLeadingFlops d t n r ℓ = 2 * (d - t) * n * r ^ 2 * ℓ := by
  simp only [partContLeadingFlops, partContStepFlops, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  ring
end PartContFlops
end KRPPartialContractions

/-! ### 2. Left-to-right orthogonal projection step -/

section OrthProjLR
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- `updateBondRank` preserves `NeZero` at the left boundary bond `0`. -/
instance instNeZeroUpdateBondRankZero [NeZero (r 0)] (m : ℕ) (hm : m + 1 < d) (ρ : ℕ) :
    NeZero (updateBondRank r m hm ρ 0) :=
  ⟨updateBondRank_of_ne r m hm ρ (i := 0) (j := 0) ▸ NeZero.ne (r 0)⟩

/-- `updateBondRank` preserves `NeZero` at the right boundary bond `Fin.last d`. -/
instance instNeZeroUpdateBondRankLast [NeZero (r (Fin.last d))] (m : ℕ) (hm : m + 1 < d) (ρ : ℕ) :
    NeZero (updateBondRank r m hm ρ (Fin.last d)) :=
  ⟨updateBondRank_of_ne r m hm ρ (i := Fin.last d) (j := Fin.last d) ▸ NeZero.ne (r (Fin.last d))⟩

/-- Economy QR spans the column space of its input matrix. -/
theorem colRange_le_colRange_econQRQ {m : Type*} [Fintype m] {ℓ : ℕ} (S : Matrix m (Fin ℓ) ℝ) :
    colRange S ≤ colRange (econQRQ S) := by
  rw [colRange_def, colRange_def]; (conv_lhs => rw [← econQRQ_mul_econQRR S])
  rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _

private lemma frobenius_inner_submatrix_left {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e₁ : α' ≃ α) (A B : Matrix α β ℝ) :
    ⟪A.submatrix e₁ id, B.submatrix e₁ id⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp_rw [frobenius_real_inner_eq_sum_mul, submatrix_apply, id_eq]
  exact e₁.sum_comp fun i ↦ ∑ j, A i j * B i j

private lemma frobenius_norm_submatrix_left {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e₁ : α' ≃ α) (A : Matrix α β ℝ) :
    ‖A.submatrix e₁ id‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_submatrix_left])

private lemma prefixVertUnfold_congr {r₁ r₂ : Fin (d + 1) → ℕ} [NeZero (r₁ 0)] [NeZero (r₂ 0)]
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ (j : ℕ) (_ : j ≤ k), r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hj : j < k) (α s β),
      T₁.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ α s β =
        T₂.cores ⟨j, Nat.lt_of_lt_of_le hj hk⟩ (Fin.cast (hr j hj.le) α) s
          (Fin.cast (hr (j + 1) hj) β)) :
    prefixVertUnfold T₁ k hk =
      (prefixVertUnfold T₂ k hk).submatrix id (finCongr (hr k le_rfl)) := by
  induction k with
  | zero =>
    ext I₁ β
    rw [submatrix_apply, id_eq, prefixVertUnfold_zero, prefixVertUnfold_zero]
    simp only [Matrix.one_apply, Fin.ext_iff, finCongr_apply, Fin.val_cast]
  | succ k ih =>
    rw [prefixVertUnfold_succ_eq_kronecker_mul, prefixVertUnfold_succ_eq_kronecker_mul,
      ih (Nat.le_of_succ_le hk) (fun j hj ↦ hr j (by omega))
        (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))]
    ext I₁ β
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (finCongr (hr k (Nat.le_succ k))).sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [hc k (Nat.lt_succ_self k)]

/-- `suffixHorizUnfold` depends only on bond ranks and cores at indices `≥ k`. -/
theorem suffixHorizUnfold_congr {r₁ r₂ : Fin (d + 1) → ℕ}
    {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ} (k : ℕ) (hk : k ≤ d)
    (hr : ∀ j, k ≤ j → (hj : j ≤ d) → r₁ ⟨j, by omega⟩ = r₂ ⟨j, by omega⟩)
    (hc : ∀ (j : ℕ) (hjk : k ≤ j) (hj : j < d) (α s β), T₁.cores ⟨j, hj⟩ α s β =
      T₂.cores ⟨j, hj⟩ (Fin.cast (hr j hjk hj.le) α) s (Fin.cast (hr (j + 1) (by omega) hj) β)) :
    suffixHorizUnfold T₁ k hk =
      (suffixHorizUnfold T₂ k hk).submatrix (finCongr (hr k le_rfl hk)) id := by
  obtain ⟨m, hm⟩ : ∃ m, d - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    obtain rfl : k = d := by omega
    obtain rfl : hk = le_rfl := Subsingleton.elim _ _
    ext α I₂; simp
  | succ m ih =>
    have hlt : k < d := by omega
    obtain rfl : hk = hlt.le := Subsingleton.elim _ _
    rw [suffixHorizUnfold_eq_mul_kronecker T₁ k hlt, suffixHorizUnfold_eq_mul_kronecker T₂ k hlt,
      ih (k + 1) hlt (fun j hj hjd ↦ hr j (by omega) hjd)
        (fun j hjk hj ↦ hc j (by omega) hj) (by omega)]
    ext α I₂
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
    rw [← (finCongr (hr (k + 1) (Nat.le_succ k) hlt)).sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [hc k le_rfl hlt]

/-- Single left-to-right orthogonal-projection update replacing cores `(m, m + 1)` by
`(Q, (Qᵀ V(T_m)) H(T_{m+1}))`. -/
@[nolint defsWithUnderscore]
def orthProjLRStep (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    (Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ) :
    TTDecomposition d n (updateBondRank r m hm ρ) ℝ :=
  updateCorePair T m hm ρ Q
    ((Qᵀ * coreVertUnfold T m (Nat.lt_of_succ_lt hm)) * coreHorizUnfold T (m + 1) hm)

theorem orthProjLRStep_def (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    (Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ) :
    orthProjLRStep T m hm ρ Q = updateCorePair T m hm ρ Q
      ((Qᵀ * coreVertUnfold T m (Nat.lt_of_succ_lt hm)) * coreHorizUnfold T (m + 1) hm) := by rfl

private lemma ttUnfold_orthProjLRStep_eval [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    (Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ) :
    ttUnfold (m + 1) hm.le (orthProjLRStep T m hm ρ Q).eval =
      (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
          prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
        (Q * Qᵀ * (coreVertUnfold T m (Nat.lt_of_succ_lt hm) *
          suffixHorizUnfold T (m + 1) hm.le))).submatrix
        (prefixIdxSuccEquiv n m hm.le) id := by
  let T' := orthProjLRStep T m hm ρ Q
  have hp : prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le =
      (prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le).submatrix id
        (finCongr (updateBondRank_of_ne r m hm ρ)) :=
    prefixVertUnfold_congr m (Nat.lt_of_succ_lt hm).le
      (fun j _ ↦ updateBondRank_of_ne r m hm ρ)
      fun j hj α s β ↦ updateCorePair_cores_other T m hm ρ _ _
        ⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_of_succ_lt hm).le⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  have hs : suffixHorizUnfold T' (m + 2) hm =
      (suffixHorizUnfold T (m + 2) hm).submatrix
        (finCongr (updateBondRank_of_ne r m hm ρ)) id :=
    suffixHorizUnfold_congr (m + 2) hm (fun j hj hjd ↦ updateBondRank_of_ne r m hm ρ)
      fun j hjk hj α s β ↦ updateCorePair_cores_other T m hm ρ _ _ ⟨j, hj⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  rw [ttUnfold_eval_eq_four_factors T' m hm, hp, hs,
    suffixHorizUnfold_eq_mul_kronecker T (m + 1) hm]
  have hL : ((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
        (prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le).submatrix id
          (finCongr (updateBondRank_of_ne r m hm ρ))) *
          coreVertUnfold T' m (Nat.lt_of_succ_lt hm) =
      (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
        prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) * Q).submatrix
        id (finCongr (updateBondRank_self r m hm ρ)) := by
    ext ⟨s, I₁⟩ γ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (finCongr (updateBondRank_of_ne r m hm ρ
      (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
      (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [T', orthProjLRStep, updateCorePair_cores_curr]
  have hR : coreHorizUnfold T' (m + 1) hm *
        ((suffixHorizUnfold T (m + 2) hm).submatrix
          (finCongr (updateBondRank_of_ne r m hm ρ)) id ⊗ₖ
          (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ)) =
      (((Qᵀ * coreVertUnfold T m (Nat.lt_of_succ_lt hm)) * coreHorizUnfold T (m + 1) hm) *
        (suffixHorizUnfold T (m + 2) hm ⊗ₖ
          (1 : Matrix (Fin (n ⟨m + 1, hm⟩)) (Fin (n ⟨m + 1, hm⟩)) ℝ))).submatrix
        (finCongr (updateBondRank_self r m hm ρ)) id := by
    ext γ ⟨I₂, s⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, submatrix_apply, id_eq]
    rw [← (finCongr (updateBondRank_of_ne r m hm ρ (i := ⟨m + 2, Nat.succ_lt_succ hm⟩)
      (j := ⟨m + 2, Nat.succ_lt_succ hm⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [T', orthProjLRStep, updateCorePair_cores_succ, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hL, hR, submatrix_mul_equiv]
  ext I₁ I₂; simp [Matrix.mul_apply, Matrix.mul_assoc]

/-- `orthProjLRStep` makes core `m` left-orthonormal and preserves left-orthonormality on `< m`. -/
theorem isLeftOrthogonalPrefix_orthProjLRStep (T : TTDecomposition d n r ℝ) (m : ℕ)
    (hm : m + 1 < d) (ρ : ℕ)
    {Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ}
    (hQ : Q.IsOrthonormalCols)
    (horth : ∀ k : Fin d, k.1 < m → (vertUnfold (T.cores k)).IsOrthonormalCols) :
    ∀ k : Fin d, k.1 < m + 1 →
      (vertUnfold ((orthProjLRStep T m hm ρ Q).cores k)).IsOrthonormalCols :=
  fun k hk ↦ by
    by_cases hkm : k.1 = m
    · rw [show k = ⟨m, Nat.lt_of_succ_lt hm⟩ from Fin.ext hkm]
      exact updateCorePair_vert_curr T m hm ρ hQ _
    · exact (updateCorePair_other_cores T m hm ρ _ _ k hkm (by omega)).1 (horth k (by omega))

/-- One-step perturbation identity: when cores `< m` are left-orthonormal, the Frobenius error
of `orthProjLRStep` equals `‖(1 - Q * Qᵀ) * (V(T_m) * H(T_{m+1:d}))‖_F`. -/
theorem frobeniusNorm_sub_orthProjLRStep [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1)
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    {Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ}
    (horth : ∀ k : Fin d, k.1 < m → (vertUnfold (T.cores k)).IsOrthonormalCols) :
    frobeniusNorm (T.eval - (orthProjLRStep T m hm ρ Q).eval) =
      ‖(1 - Q * Qᵀ) *
        (coreVertUnfold T m (Nat.lt_of_succ_lt hm) * suffixHorizUnfold T (m + 1) hm.le)‖ := by
  rw [← frobeniusNorm_ttUnfold (m + 1) hm.le]
  have hsub : ttUnfold (m + 1) hm.le (T.eval - (orthProjLRStep T m hm ρ Q).eval) =
      (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
          prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le) *
        ((1 - Q * Qᵀ) * (coreVertUnfold T m (Nat.lt_of_succ_lt hm) *
          suffixHorizUnfold T (m + 1) hm.le))).submatrix
        (prefixIdxSuccEquiv n m hm.le) id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_eval_eq_multi_factors T m (Nat.lt_of_succ_lt hm),
      ttUnfold_orthProjLRStep_eval]
    ext I₁ I₂
    simp [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hsub, frobenius_norm_submatrix_left,
    (isOrthonormalCols_prefixVertUnfold hr0 T m (Nat.lt_of_succ_lt hm).le
      horth).one_kronecker.frobenius_norm_mul_left]

/-- One-step exact recovery: if `colRange (V(T_m) * H(T_{m+1:d})) ≤ colRange Q`,
`orthProjLRStep` preserves `T.eval` exactly. -/
theorem eval_orthProjLRStep_eq_of_colRange_le [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    {Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ}
    (hQ : Q.IsOrthonormalCols)
    (hcol : colRange (coreVertUnfold T m (Nat.lt_of_succ_lt hm) *
      suffixHorizUnfold T (m + 1) hm.le) ≤ colRange Q) :
    (orthProjLRStep T m hm ρ Q).eval = T.eval := by
  apply (ttUnfoldLinearEquiv ℝ n (m + 1) hm.le).injective
  rw [ttUnfoldLinearEquiv_apply, ttUnfoldLinearEquiv_apply, ttUnfold_orthProjLRStep_eval,
    mul_transpose_mul_eq_self_of_colRange_le hQ hcol,
    ttUnfold_eval_eq_multi_factors T m (Nat.lt_of_succ_lt hm)]
  simp [Matrix.mul_assoc]

/-- One-step Pythagorean orthogonality: any subsequent TT decomposition `T''` sharing the
left-orthogonal prefix `0, …, m` of `T' = orthProjLRStep T m hm ρ Q` satisfies
`‖T - T''‖_F^2 = ‖T - T'‖_F^2 + ‖T' - T''‖_F^2`. -/
theorem frobeniusNorm_sq_sub_orthProjLRStep_pythagoras [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (ρ : ℕ)
    {Q : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
      Fin (r ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)) (Fin ρ) ℝ}
    (hQ : Q.IsOrthonormalCols)
    (horth : ∀ k : Fin d, k.1 < m → (vertUnfold (T.cores k)).IsOrthonormalCols)
    {r'' : Fin (d + 1) → ℕ} [NeZero (r'' 0)] [NeZero (r'' (Fin.last d))]
    (T'' : TTDecomposition d n r'' ℝ)
    (hr'' : ∀ (j : ℕ) (_ : j ≤ m + 1), r'' ⟨j, by omega⟩ = updateBondRank r m hm ρ ⟨j, by omega⟩)
    (hc'' : ∀ (j : ℕ) (hj : j < m + 1) (α s β),
      T''.cores ⟨j, Nat.lt_trans hj hm⟩ α s β =
        (orthProjLRStep T m hm ρ Q).cores ⟨j, Nat.lt_trans hj hm⟩
          (Fin.cast (hr'' j hj.le) α) s (Fin.cast (hr'' (j + 1) hj) β)) :
    frobeniusNorm (T.eval - T''.eval) ^ 2 =
      frobeniusNorm (T.eval - (orthProjLRStep T m hm ρ Q).eval) ^ 2 +
        frobeniusNorm ((orthProjLRStep T m hm ρ Q).eval - T''.eval) ^ 2 := by
  let T' := orthProjLRStep T m hm ρ Q
  let P := (1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩))
    (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) ℝ) ⊗ₖ
    prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le
  let A := coreVertUnfold T m (Nat.lt_of_succ_lt hm) * suffixHorizUnfold T (m + 1) hm.le
  let e := prefixIdxSuccEquiv n m hm.le
  have hP : P.IsOrthonormalCols :=
    (isOrthonormalCols_prefixVertUnfold hr0 T m (Nat.lt_of_succ_lt hm).le horth).one_kronecker
  have hpT' : prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le =
      (prefixVertUnfold T m (Nat.lt_of_succ_lt hm).le).submatrix id
        (finCongr (updateBondRank_of_ne r m hm ρ)) :=
    prefixVertUnfold_congr m (Nat.lt_of_succ_lt hm).le
      (fun j _ ↦ updateBondRank_of_ne r m hm ρ)
      fun j hj α s β ↦ updateCorePair_cores_other T m hm ρ _ _
        ⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_of_succ_lt hm).le⟩ (by dsimp; omega)
        (by dsimp; omega) α s β
  have hm1 := updateBondRank_self r m hm ρ (i := ⟨m + 1, Nat.lt_succ_of_lt hm⟩) rfl
  have hp1 : prefixVertUnfold T' (m + 1) hm.le =
      (P * Q).submatrix e (finCongr hm1) := by
    rw [prefixVertUnfold_succ_eq_kronecker_mul, hpT']
    ext I₁ γ
    simp only [submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      P, e]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← (finCongr (updateBondRank_of_ne r m hm ρ
      (i := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩)
      (j := ⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩))).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [T', orthProjLRStep, updateCorePair_cores_curr]
  have hp'' : prefixVertUnfold T'' (m + 1) hm.le =
      (prefixVertUnfold T' (m + 1) hm.le).submatrix id (finCongr (hr'' (m + 1) le_rfl)) :=
    prefixVertUnfold_congr (m + 1) hm.le hr'' hc''
  let B : Matrix (Fin ρ) (TTSuffixIdx n (m + 1)) ℝ :=
    (suffixHorizUnfold T'' (m + 1) hm.le).submatrix
      (finCongr ((hr'' (m + 1) le_rfl).trans hm1).symm) id
  have hU'' : ttUnfold (m + 1) hm.le T''.eval = (P * (Q * B)).submatrix e id := by
    rw [ttUnfold_eval_eq_mul T'' (m + 1) hm.le, hp'', hp1]
    ext I₁ I₂
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, B]
    rw [← (finCongr ((hr'' (m + 1) le_rfl).trans hm1)).symm.sum_comp]
    simp only [finCongr_symm_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hD₁ : ttUnfold (m + 1) hm.le (T.eval - T'.eval) =
      (P * ((1 - Q * Qᵀ) * A)).submatrix e id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_eval_eq_multi_factors T m (Nat.lt_of_succ_lt hm),
      ttUnfold_orthProjLRStep_eval]
    ext I₁ I₂; simp [P, A, e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hD₂ : ttUnfold (m + 1) hm.le (T'.eval - T''.eval) =
      (P * (Q * (Qᵀ * A - B))).submatrix e id := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), map_sub, ttUnfoldLinearEquiv_apply,
      ttUnfoldLinearEquiv_apply, ttUnfold_orthProjLRStep_eval, hU'']
    ext I₁ I₂; simp [P, A, e, Matrix.mul_sub, Matrix.mul_assoc]
  have dinner : ⟪ttUnfold (m + 1) hm.le (T.eval - T'.eval),
      ttUnfold (m + 1) hm.le (T'.eval - T''.eval)⟫_ℝ = 0 := by
    rw [hD₁, hD₂, frobenius_inner_submatrix_left, hP.frobenius_inner_mul_left,
      real_inner_comm, frobenius_inner_mul_left_adj]
    have hzero : Qᵀ * ((1 - Q * Qᵀ) * A) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q Qᵀ,
        isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self, Matrix.zero_mul]
    rw [hzero, inner_zero_right]
  rw [← frobeniusNorm_ttUnfold (m + 1) hm.le (T.eval - T''.eval),
    ← frobeniusNorm_ttUnfold (m + 1) hm.le (T.eval - T'.eval),
    ← frobeniusNorm_ttUnfold (m + 1) hm.le (T'.eval - T''.eval)]
  have hsum : ttUnfold (m + 1) hm.le (T.eval - T''.eval) =
      ttUnfold (m + 1) hm.le (T.eval - T'.eval) + ttUnfold (m + 1) hm.le (T'.eval - T''.eval) := by
    rw [← ttUnfoldLinearEquiv_apply (R := ℝ), ← ttUnfoldLinearEquiv_apply (R := ℝ),
      ← ttUnfoldLinearEquiv_apply (R := ℝ), ← map_add, sub_add_sub_cancel]
  rw [hsum, norm_add_sq_real, dinner, mul_zero, add_zero]
end OrthProjLR

end Papers.arxiv_2511_03598

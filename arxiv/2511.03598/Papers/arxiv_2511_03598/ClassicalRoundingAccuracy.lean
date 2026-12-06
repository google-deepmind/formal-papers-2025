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

public import Papers.arxiv_2511_03598.BaselineRounding
public import Papers.arxiv_2511_03598.AdaptiveRounding

/-!
# Iterated Kronecker Unfoldings, Classical TT-Rounding Accuracy, and Adaptive Range Finder

Formalizes the `(d - k + 1)`-factor iterated Kronecker-lift unfoldings of Equations (2.4) and
(3.2), the singular-value tail Pythagorean identity, exactness, and relative Frobenius-error bounds
for classical TT-rounding (Algorithm 1, `ttRoundingFixedRank`, `ttRounding`, `ttRoundingFrob`), and
the full Adaptive Randomized Range Finder loop (Algorithm 2) from Sections 2.1, 2.3–2.4, and 3.1
of Al Daas, Ballard, Grigori, Martinez Aguilar, Saibaba, and Verma (`arXiv:2511.03598`), proved
under standard Lean axioms.

## Main declarations

- `TTMidIdx`, `suffixCoreKronChain`, `ttUnfold_eval_eq_iterated_kronecker`,
  `krpPartialContractionsRL_eq_iterated_kronecker`: iterated Kronecker-lift suffix product for
  Equations (2.4) and (3.2) (`main.tex:126-130, 205-209`).
- `compressLRStateAt`, `compressLRRankL`, `compressLRRankR`, `compressLRRMat`,
  `frobeniusNorm_sq_sub_ttRoundingFixedRank`, `eval_ttRoundingFixedRank_eq_of_rank_le`,
  `frobeniusNorm_sub_ttRounding_le`, `frobeniusNorm_sub_ttRounding_le_maxCoreRank`,
  `frobeniusNorm_sub_ttRoundingFrob_le`, `exists_ttRoundingFrob_witness_fin_three`:
  Pythagorean error decomposition, exact rank preservation, `ε ‖X‖_F` relative accuracy, and
  concrete `d = 3` non-vacuity witness for Algorithm 1.
- `adapRangeFinderLoop`, `adapRangeFinder`, `isOrthonormalCols_adapRangeFinder`,
  `frobenius_norm_sub_adapRangeFinder_le`, `exists_adapRangeFinder_witness_fin_three`: full
  Adaptive Randomized Range Finder.

## Source correspondence

- `main.tex` lines 126–176 and lines 204–213.
- `algo/TT-Rounding.tex`,
  `algo/AdapRangeFinder.tex`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2511_03598
open Matrix TensorTrain
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Iterated Kronecker suffix chain for Equations (2.4) and (3.2) -/

section IteratedKroneckerChain

/-- Index tuple across modes `j, j + 1, …, s - 1` inside `Fin d` (`s ≤ d`). -/
@[nolint defsWithUnderscore]
abbrev TTMidIdx {d : ℕ} (n : Fin d → ℕ) (j s : ℕ) (hs : s ≤ d) : Type :=
  (t : Fin (s - j)) → Fin (n ⟨j + t.1, by omega⟩)

private lemma fin_dep_val_acc {α : Type*} {m : α → ℕ} {a b : α} (f : ∀ x, Fin (m x))
    (h : a = b) : (f a : ℕ) = f b := by
  subst h; rfl

private def midIdxCongr {d : ℕ} (n : Fin d → ℕ) {j s₁ s₂ : ℕ} (hs₁ : s₁ ≤ d) (hs₂ : s₂ ≤ d)
    (h : s₁ = s₂) : TTMidIdx n j s₁ hs₁ ≃ TTMidIdx n j s₂ hs₂ where
  toFun f t := Fin.cast (congr_arg n (Fin.ext rfl)) (f ⟨t.1, by omega⟩)
  invFun f t := Fin.cast (congr_arg n (Fin.ext rfl)) (f ⟨t.1, by omega⟩)
  left_inv _ := funext fun _ ↦ Fin.ext rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl

/-- Split `TTMidIdx n j (m + 1)` into mode `m` and `TTMidIdx n j m`. -/
@[nolint defsWithUnderscore]
def midIdxSnocEquiv {d : ℕ} (n : Fin d → ℕ) (j m : ℕ) (hjm : j ≤ m) (hm : m < d) :
    TTMidIdx n j (m + 1) hm ≃ Fin (n ⟨m, hm⟩) × TTMidIdx n j m hm.le where
  toFun I :=
    (Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I ⟨m - j, by omega⟩),
     fun t : Fin (m - j) ↦ I ⟨t.1, by omega⟩)
  invFun p t :=
    if ht : t.1 < m - j then p.2 ⟨t.1, ht⟩
    else Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) p.1
  left_inv I := funext fun t ↦ Fin.ext (by
    by_cases ht : t.1 < m - j
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte, Fin.val_cast]
      exact fin_dep_val_acc I (Fin.ext (by dsimp; omega)))
  right_inv p := Prod.ext (Fin.ext (by simp)) (funext fun t ↦ Fin.ext (by simp))

/-- Column equivalence merging `((Fin rR × Fin (n m)) × TTMidIdx n j m)` with
`Fin rR × TTMidIdx n j (m + 1)`. -/
@[nolint defsWithUnderscore]
def midLiftColEquiv {d : ℕ} (n : Fin d → ℕ) (rR j m : ℕ) (hjm : j ≤ m) (hm : m < d) :
    Fin rR × TTMidIdx n j (m + 1) hm ≃
      (Fin rR × Fin (n ⟨m, hm⟩)) × TTMidIdx n j m hm.le :=
  (Equiv.prodCongr (Equiv.refl _) (midIdxSnocEquiv n j m hjm hm)).trans
    (Equiv.prodAssoc _ _ _).symm

/-- Equivalence merging `TTSuffixIdx n m × TTMidIdx n j m` with `TTSuffixIdx n j`. -/
@[nolint defsWithUnderscore]
def suffixMidEquiv {d : ℕ} (n : Fin d → ℕ) (j m : ℕ) (hjm : j ≤ m) (hm : m ≤ d) :
    TTSuffixIdx n j ≃ TTSuffixIdx n m × TTMidIdx n j m hm where
  toFun I :=
    (fun t ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I ⟨(m - j) + t.1, by omega⟩),
     fun t ↦ I ⟨t.1, by omega⟩)
  invFun p t :=
    if ht : t.1 < m - j then p.2 ⟨t.1, ht⟩
    else Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (p.1 ⟨t.1 - (m - j), by omega⟩)
  left_inv I := funext fun t ↦ Fin.ext (by
    by_cases ht : t.1 < m - j
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte, Fin.val_cast]
      exact fin_dep_val_acc I (Fin.ext (by dsimp; omega)))
  right_inv p := Prod.ext
    (funext fun t ↦ Fin.ext (by
      have hnt : ¬ (m - j) + t.1 < m - j := by omega
      simp only [Fin.val_cast, hnt, ↓reduceDIte]
      exact fin_dep_val_acc p.1 (Fin.ext (by dsimp; omega))))
    (funext fun t ↦ Fin.ext (by simp))

/-- Single Kronecker-lifted core factor `H(X_m) ⊗ I_{n_{m-1}} ⊗ ⋯ ⊗ I_{n_j}`. -/
@[nolint defsWithUnderscore]
def suffixLiftFactor {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    (T : TTDecomposition d n r R) (j m : ℕ) (hjm : j ≤ m) (hm : m < d) :
    Matrix (Fin (r ⟨m, by omega⟩) × TTMidIdx n j m hm.le)
      (Fin (r ⟨m + 1, by omega⟩) × TTMidIdx n j (m + 1) hm) R :=
  (coreHorizUnfold T m hm ⊗ₖ
    (1 : Matrix (TTMidIdx n j m hm.le) (TTMidIdx n j m hm.le) R)).submatrix
    id (midLiftColEquiv n (r ⟨m + 1, by omega⟩) j m hjm hm)

/-- Iterated Kronecker-lifted core product from mode `j` through `s - 1` (`j ≤ s ≤ d`). -/
@[nolint defsWithUnderscore]
def suffixCoreKronChain {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (T : TTDecomposition d n r R) (j : ℕ)
    (s : ℕ) (hjs : j ≤ s) (hs : s ≤ d) :
    Matrix (Fin (r ⟨j, by omega⟩) × TTMidIdx n j j (hjs.trans hs))
      (Fin (r ⟨s, by omega⟩) × TTMidIdx n j s hs) R :=
  if hlt : j < s then
    let m := s - 1
    have hm_eq : m + 1 = s := Nat.sub_add_cancel (by omega)
    let base := suffixCoreKronChain T j m (by omega) (by omega)
    let fac := suffixLiftFactor T j m (by omega) (by omega)
    (base * fac).submatrix id (Equiv.prodCongr
      (finCongr (congr_arg r (Fin.ext hm_eq :
        (⟨m + 1, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩)))
      (midIdxCongr n (by omega) hs hm_eq)).symm
  else
    have hjeq : s = j := by omega
    (1 : Matrix (Fin (r ⟨j, by omega⟩) × TTMidIdx n j j (hjs.trans hs))
        (Fin (r ⟨j, by omega⟩) × TTMidIdx n j j (hjs.trans hs)) R).submatrix id
      (Equiv.prodCongr
        (finCongr (congr_arg r (Fin.ext hjeq.symm :
          (⟨j, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩)))
        (midIdxCongr n (hjs.trans hs) hs hjeq.symm)).symm
termination_by s - j
decreasing_by omega

private lemma suffixCoreKronChain_eq_self {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] (T : TTDecomposition d n r R) (j : ℕ) (hj : j ≤ d) :
    suffixCoreKronChain T j j le_rfl hj = 1 := by
  rw [suffixCoreKronChain]
  simp only [lt_irrefl, ↓reduceDIte]
  ext ⟨α, p⟩ ⟨β, q⟩
  simp [Matrix.one_apply, midIdxCongr, Fin.ext_iff, funext_iff]

private lemma suffixCoreKronChain_step {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] (T : TTDecomposition d n r R) (j m : ℕ)
    (hjm : j ≤ m) (hm : m < d) :
    suffixCoreKronChain T j (m + 1) (by omega) hm =
      suffixCoreKronChain T j m hjm hm.le * suffixLiftFactor T j m hjm hm := by
  rw [suffixCoreKronChain]
  have hlt : j < m + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  ext p q
  simp only [submatrix_apply, id_eq, midIdxCongr, Fin.cast_refl]
  rfl

/-- Rightward inductive coupling of `suffixCoreKronChain` with the remaining `suffixHorizUnfold`.
-/
theorem suffixCoreKronChain_mul_suffixHorizUnfold {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] (T : TTDecomposition d n r R) (j : ℕ) :
    ∀ (m : ℕ) (hjm : j ≤ m) (hm : m ≤ d),
      suffixCoreKronChain T j m hjm hm *
          ((suffixHorizUnfold T m hm ⊗ₖ
            (1 : Matrix (TTMidIdx n j m hm) (TTMidIdx n j m hm) R)).submatrix
            id (suffixMidEquiv n j m hjm hm)) =
        (suffixHorizUnfold T j (hjm.trans hm)).submatrix (fun α ↦ α.1) id := by
  intro m hjm hm
  obtain ⟨k, hk⟩ : ∃ k, m - j = k := ⟨_, rfl⟩
  induction k generalizing m with
  | zero =>
    have hmj : m = j := by omega
    subst m
    rw [Subsingleton.elim hjm le_rfl, suffixCoreKronChain_eq_self T j hm, Matrix.one_mul]
    ext ⟨α, p₀⟩ I₂
    simp only [submatrix_apply, id_eq, kroneckerMap_apply, suffixMidEquiv, Equiv.coe_fn_mk,
      Matrix.one_apply]
    have hp₀ : (fun t : Fin (j - j) ↦ I₂ ⟨t.1, by omega⟩) = p₀ :=
      funext fun t ↦ False.elim (by have := t.2; omega)
    have hI₂ : (fun t : Fin (d - j) ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
        (I₂ ⟨(j - j) + t.1, by omega⟩)) = I₂ :=
      funext fun t ↦ Fin.ext (by
        simp only [Fin.val_cast]
        exact fin_dep_val_acc I₂ (Fin.ext (by dsimp; omega)))
    simp [hp₀, hI₂]
  | succ k ih =>
    have hlt : j < m := by omega
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
    have hm₀ : m₀ < d := by omega
    have hjm₀ : j ≤ m₀ := by omega
    have hstep := ih m₀ hjm₀ hm₀.le (by omega)
    rw [← hstep, suffixCoreKronChain_step T j m₀ hjm₀ hm₀, Matrix.mul_assoc]
    congr 1
    rw [suffixHorizUnfold_eq_mul_kronecker T m₀ hm₀]
    ext ⟨α, p⟩ I₂
    simp only [suffixLiftFactor, Matrix.mul_apply, submatrix_apply, id_eq, kroneckerMap_apply,
      midLiftColEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      midIdxSnocEquiv, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply, suffixMidEquiv,
      Matrix.one_apply, Fintype.sum_prod_type]
    let tailI : TTMidIdx n j (m₀ + 1) hm := fun t ↦ I₂ ⟨t.1, by omega⟩
    have htail_prefix : (fun t : Fin (m₀ - j) ↦ tailI ⟨t.1, by omega⟩) =
        fun t : Fin (m₀ - j) ↦ I₂ ⟨t.1, by omega⟩ := rfl
    have htail_last :
        (Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
          (tailI ⟨m₀ - j, by omega⟩) : Fin (n ⟨m₀, hm₀⟩)) =
        (Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
          (I₂ ⟨m₀ - j, by omega⟩) : Fin (n ⟨m₀, hm₀⟩)) := rfl
    have hsum : ∀ a : Fin (r ⟨m₀ + 1, by omega⟩),
        (∑ b : TTMidIdx n j (m₀ + 1) hm,
          (coreHorizUnfold T m₀ hm₀ α (a, Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
              (b ⟨m₀ - j, by omega⟩)) *
            if p = (fun t : Fin (m₀ - j) ↦ b ⟨t.1, by omega⟩) then 1 else 0) *
            (suffixHorizUnfold T (m₀ + 1) hm₀ a
                (fun t ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
                  (I₂ ⟨m₀ + 1 - j + t.1, by omega⟩)) *
              if b = tailI then 1 else 0)) =
        (coreHorizUnfold T m₀ hm₀ α (a, Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
            (I₂ ⟨m₀ - j, by omega⟩)) *
          if p = (fun t : Fin (m₀ - j) ↦ I₂ ⟨t.1, by omega⟩) then 1 else 0) *
          suffixHorizUnfold T (m₀ + 1) hm₀ a
            (fun t ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
              (I₂ ⟨m₀ - j + (t.1 + 1), by omega⟩)) := fun a ↦ by
      rw [Finset.sum_eq_single tailI (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one, htail_prefix, htail_last]
      congr 2; ext t; exact fin_dep_val_acc I₂ (Fin.ext (by dsimp; omega))
    trans (if p = (fun t : Fin (m₀ - j) ↦ I₂ ⟨t.1, by omega⟩) then
        ∑ β : Fin (r ⟨m₀ + 1, by omega⟩),
          coreHorizUnfold T m₀ hm₀ α (β, Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
              (I₂ ⟨m₀ - j, by omega⟩)) *
            suffixHorizUnfold T (m₀ + 1) hm₀ β
              (fun t ↦ Fin.cast (congr_arg n (Fin.ext (by dsimp; omega)))
                (I₂ ⟨m₀ - j + (t.1 + 1), by omega⟩))
      else 0)
    · dsimp only [tailI] at hsum
      simp_rw [hsum]
      by_cases hp : p = (fun t : Fin (m₀ - j) ↦ I₂ ⟨t.1, by omega⟩) <;> simp [hp]
    · symm
      by_cases hp : p = (fun t : Fin (m₀ - j) ↦ I₂ ⟨t.1, by omega⟩)
      · simp only [hp, ↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        let rhsPair := (suffixIdxConsEquiv n m₀ hm₀)
          (fun t : Fin (d - m₀) ↦
            Fin.cast (congr_arg n (Fin.ext (by dsimp; omega))) (I₂ ⟨m₀ - j + t.1, by omega⟩))
        change (∑ x_1 : Fin (n ⟨m₀, hm₀⟩),
          coreHorizUnfold T m₀ hm₀ α (β, x_1) *
            (suffixHorizUnfold T (m₀ + 1) hm₀ β rhsPair.1 *
              if x_1 = rhsPair.2 then 1 else 0)) = _
        rw [Finset.sum_eq_single rhsPair.2 (fun x _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, mul_one, rhsPair, suffixIdxConsEquiv_apply, Fin.cast_cast]
        congr 2
      · simp [hp]

/-- Full suffix chain `suffixCoreKronChain T j d` equals `suffixHorizUnfold T j hj` when
`r (Fin.last d) = 1`. -/
theorem suffixHorizUnfold_eq_suffixCoreKronChain {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r (Fin.last d))] (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r R) (j : ℕ) (hj : j ≤ d) :
    (suffixHorizUnfold T j hj).submatrix
        (fun α : Fin (r ⟨j, by omega⟩) × TTMidIdx n j j hj ↦ α.1) id =
      (suffixCoreKronChain T j d hj le_rfl).submatrix id
        (fun I₂ : TTSuffixIdx n j ↦ (⟨0, NeZero.pos (r (Fin.last d))⟩, I₂)) := by
  have h := suffixCoreKronChain_mul_suffixHorizUnfold T j d hj le_rfl
  rw [← h]
  ext p I₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, id_eq, kroneckerMap_apply,
    suffixMidEquiv, Equiv.coe_fn_mk, Matrix.one_apply, suffixHorizUnfold_last]
  have h1 : r (Fin.last d) = 1 := hrd
  rw [Finset.sum_eq_single ⟨0, NeZero.pos (r (Fin.last d))⟩
    (fun β _ hβ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have h0 : β.1 = 0 := by
        have hlt := β.2
        have hlast : r ⟨d, Nat.lt_succ_self d⟩ = r (Fin.last d) := rfl
        omega
      exact False.elim (hβ (Fin.ext h0)))
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single I₂
    (fun q _ hq ↦ by simp [hq])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- **Equation (2.4) (`main.tex:126-130`)**:
iterated `(d - k + 1)`-factor Kronecker-lift factorization of the mode-`(k + 1)` unfolding
`ttUnfold (k + 1) hk T.eval`. -/
theorem ttUnfold_eval_eq_iterated_kronecker {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r R) (k : ℕ) (hk : k < d) :
    ttUnfold (k + 1) hk T.eval =
      (((1 : Matrix (Fin (n ⟨k, hk⟩)) (Fin (n ⟨k, hk⟩)) R) ⊗ₖ
          prefixVertUnfold T k hk.le) *
        coreVertUnfold T k hk *
        ((suffixCoreKronChain T (k + 1) d hk le_rfl).submatrix
          (fun α ↦ (α, fun t ↦ False.elim (by have := t.2; omega)))
          (fun I₂ ↦ (⟨0, NeZero.pos (r (Fin.last d))⟩, I₂)))).submatrix
        (prefixIdxSuccEquiv n k hk) id := by
  rw [ttUnfold_eval_eq_multi_factors T k hk]
  congr 1
  congr 1
  have hsuf := suffixHorizUnfold_eq_suffixCoreKronChain hrd T (k + 1) hk
  ext β I₂
  have hβ := congr_fun (congr_fun hsuf (β, fun t ↦ False.elim (by have := t.2; omega))) I₂
  simpa only [submatrix_apply, id_eq] using hβ

/-- **Equation (3.2) (`main.tex:205-209`)**:
right-to-left KRP partial contraction `W_s = krpPartialContractionsRL T Ω s hs` equals the
iterated Kronecker-lift chain `suffixCoreKronChain T s d` multiplied by `suffixKRP Ω s`. -/
theorem krpPartialContractionsRL_eq_iterated_kronecker {d ℓ : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R] [NeZero (r (Fin.last d))]
    (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r R)
    (Ω : (j : Fin d) → Matrix (Fin (n j)) (Fin ℓ) R) (s : ℕ) (hs : s ≤ d) :
    krpPartialContractionsRL T Ω s hs =
      ((suffixCoreKronChain T s d hs le_rfl).submatrix
        (fun α ↦ (α, fun t ↦ False.elim (by have := t.2; omega)))
        (fun I₂ ↦ (⟨0, NeZero.pos (r (Fin.last d))⟩, I₂))) * suffixKRP Ω s := by
  rw [krpPartialContractionsRL_eq_direct, krpPartialContractionDirect_def]
  have hsuf := suffixHorizUnfold_eq_suffixCoreKronChain hrd T s hs
  ext α c
  simp only [Matrix.mul_apply, submatrix_apply]
  refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
  have hα := congr_fun (congr_fun hsuf (α, fun t ↦ False.elim (by have := t.2; omega))) I₂
  simpa using congr_arg (· * suffixKRP Ω s I₂ c) hα

end IteratedKroneckerChain

/-! ### 2. Classical TT-rounding accuracy and exactness (Algorithm 1) -/

section ClassicalRoundingAccuracy

private lemma rank_eq_of_isOrthonormalCols_mul_left {a p q : Type*} [Fintype a] [Fintype p]
    [Fintype q] [DecidableEq p] (L : Matrix a p ℝ) (hL : L.IsOrthonormalCols)
    (A : Matrix p q ℝ) : (L * A).rank = A.rank :=
  le_antisymm (rank_mul_le_right L A) (by
    calc A.rank = (Lᵀ * (L * A)).rank := by
          rw [← Matrix.mul_assoc, isOrthonormalCols_iff.mp hL, Matrix.one_mul]
      _ ≤ (L * A).rank := rank_mul_le_right _ _)

private lemma rank_eq_of_mul_transpose_eq_one_right {p q b : Type*} [Fintype q]
    [Fintype b] [DecidableEq q] (A : Matrix p q ℝ) (R : Matrix q b ℝ) (hR : R * Rᵀ = 1) :
    (A * R).rank = A.rank :=
  le_antisymm (rank_mul_le_left A R) (by
    calc A.rank = ((A * R) * Rᵀ).rank := by
          rw [Matrix.mul_assoc, hR, Matrix.mul_one]
      _ ≤ (A * R).rank := rank_mul_le_left _ _)

private lemma rank_submatrix_equiv_acc {a a' b b' : Type*} [Finite a] [Finite a'] [Fintype b]
    [Fintype b'] (e₁ : a' ≃ a) (e₂ : b' ≃ b) (A : Matrix a b ℝ) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  classical
  let := Fintype.ofFinite a
  let := Fintype.ofFinite a'
  refine le_antisymm ?_ ?_
  · conv_lhs =>
      rw [show A.submatrix e₁ e₂ =
          (of fun i j ↦ if e₁ i = j then (1 : ℝ) else 0) * A *
            (of fun i j ↦ if i = e₂ j then (1 : ℝ) else 0) by
        ext i j; simp [Matrix.mul_apply]]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs =>
      rw [show A =
          (of fun i j ↦ if e₁.symm i = j then (1 : ℝ) else 0) * (A.submatrix e₁ e₂) *
            (of fun i j ↦ if i = e₂.symm j then (1 : ℝ) else 0) by
        ext i j
        simp only [Matrix.mul_apply, of_apply, submatrix_apply]
        rw [Finset.sum_eq_single (e₂.symm j) (fun _ _ h ↦ by simp [h])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma tt_sigma_eval_acc {d : ℕ} {n : Fin d → ℕ}
    {p₁ p₂ : Σ r : Fin (d + 1) → ℕ, TTDecomposition d n r ℝ} (h : p₁ = p₂)
    [NeZero (p₁.1 0)] [NeZero (p₁.1 (Fin.last d))]
    [NeZero (p₂.1 0)] [NeZero (p₂.1 (Fin.last d))] :
    p₁.2.eval = p₂.2.eval := by
  cases h; rfl

private lemma tt_sigma_cores_acc {d : ℕ} {n : Fin d → ℕ}
    {p₁ p₂ : Σ r : Fin (d + 1) → ℕ, TTDecomposition d n r ℝ} (h : p₁ = p₂)
    (j : Fin d) (α s β) :
    p₁.2.cores j α s β =
      p₂.2.cores j (Fin.cast (congr_arg (fun x ↦ x.1 j.castSucc) h) α) s
        (Fin.cast (congr_arg (fun x ↦ x.1 j.succ) h) β) := by
  cases h; rfl

/-- Recursive state `(r_curr, T_curr)` reached at mode `target` (`target + 1 < d`) along
`compressLRAux`. -/
@[nolint defsWithUnderscore]
noncomputable def compressLRStateAt {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) :
    (m : ℕ) → (r : Fin (d + 1) → ℕ) → TTDecomposition d n r ℝ →
    (target : ℕ) → (ht : target + 1 < d) → (hmt : m ≤ target) →
    Σ r' : Fin (d + 1) → ℕ, TTDecomposition d n r' ℝ
  | m, r, T, target, ht, hmt =>
    if hmeq : m = target then
      ⟨r, T⟩
    else
      have hm : m + 1 < d := by omega
      let Vm := coreVertUnfold T m (Nat.lt_of_succ_lt hm)
      let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
      let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
      compressLRStateAt n sel (m + 1) _ (updateCorePair T m hm step.1 (econQRQ Vm * Uk)
        (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)) target ht (by omega)
termination_by m _ _ target _ _ => target - m
decreasing_by omega

/-- Left bond rank `r_curr target` entering mode `target` during `compressLRAux`. -/
@[nolint defsWithUnderscore]
noncomputable def compressLRRankL {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (target : ℕ) (ht : target + 1 < d) (hmt : m ≤ target) : ℕ :=
  (compressLRStateAt n sel m r T target ht hmt).1 ⟨target, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt ht)⟩

/-- Right bond rank `r_curr (target + 1)` entering mode `target` during `compressLRAux`. -/
@[nolint defsWithUnderscore]
noncomputable def compressLRRankR {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (target : ℕ) (ht : target + 1 < d) (hmt : m ≤ target) : ℕ :=
  (compressLRStateAt n sel m r T target ht hmt).1 ⟨target + 1, Nat.lt_succ_of_lt ht⟩

/-- Economy QR `R`-factor `econQRR (coreVertUnfold T_curr target _)` entering mode `target`. -/
@[nolint defsWithUnderscore]
noncomputable def compressLRRMat {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (target : ℕ) (ht : target + 1 < d) (hmt : m ≤ target) :
    Matrix (Fin (min (Fintype.card (Fin (n ⟨target, Nat.lt_of_succ_lt ht⟩) ×
      Fin (compressLRRankL n sel m r T target ht hmt)))
      (compressLRRankR n sel m r T target ht hmt)))
      (Fin (compressLRRankR n sel m r T target ht hmt)) ℝ :=
  econQRR (coreVertUnfold (compressLRStateAt n sel m r T target ht hmt).2 target
    (Nat.lt_of_succ_lt ht))

private lemma compressLRStateAt_self {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (hm : m + 1 < d) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ) :
    compressLRStateAt n sel m r T m hm le_rfl = ⟨r, T⟩ := by
  rw [compressLRStateAt]; simp

private lemma compressLRStateAt_step {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (target : ℕ) (ht : target + 1 < d) (hmt : m ≤ target) (hne : m ≠ target) :
    compressLRStateAt n sel m r T target ht hmt =
      let hm : m + 1 < d := by omega
      let Vm := coreVertUnfold T m (Nat.lt_of_succ_lt hm)
      let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
      let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
      compressLRStateAt n sel (m + 1) _ (updateCorePair T m hm step.1 (econQRQ Vm * Uk)
        (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)) target ht (by omega) := by
  rw [compressLRStateAt]; simp [hne]

private lemma compressLRRankR_eq {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d)
    (m : ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
    (target : ℕ) (ht : target + 1 < d) (hmt : m ≤ target) :
    compressLRRankR n sel m r T target ht hmt = r ⟨target + 1, Nat.lt_succ_of_lt ht⟩ := by
  obtain ⟨s, hs⟩ : ∃ s, target - m = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing m r T with | ind s ih => ?_
  by_cases hmeq : m = target
  · subst hmeq
    simp [compressLRRankR, compressLRStateAt_self]
  · have hm : m + 1 < d := by omega
    let Vm := coreVertUnfold T m (Nat.lt_of_succ_lt hm)
    let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    let T' := updateCorePair T m hm step.1 (econQRQ Vm * Uk)
      (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)
    have hst := compressLRStateAt_step n sel m r T target ht hmt hmeq
    have hr_eq : compressLRRankR n sel m r T target ht hmt =
        compressLRRankR n sel (m + 1) (updateBondRank r m hm step.1) T' target ht
          (by omega) := by
      simp [compressLRRankR, hst, Vm, step, Uk, T']
    rw [hr_eq, ih (target - (m + 1)) (by omega) (m + 1) (updateBondRank r m hm step.1) T'
      (by omega) rfl]
    exact updateBondRank_of_ne r m hm step.1 (i := ⟨target + 1, Nat.lt_succ_of_lt ht⟩)
      (j := ⟨target + 1, Nat.lt_succ_of_lt ht⟩) (by constructor <;> simp; omega)

private lemma compressLRAux_rank_of_le {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) :
    ∀ (s m : ℕ), s = d - m →
    ∀ (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
      (j : Fin (d + 1)), j.1 ≤ m →
      (compressLRAux n sel m r T).1 j = r j := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih => ?_
  intro m _ r T j hj
  by_cases hm : m + 1 < d
  · rw [compressLRAux_of_lt n sel m hm r T]
    let Vm := coreVertUnfold T m (by omega)
    let step := sel ⟨m, by omega⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    let T' := updateCorePair T m hm step.1 (econQRQ Vm * Uk)
      (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)
    have hrec := ih (d - (m + 1)) (by omega) (m + 1) rfl (updateBondRank r m hm step.1) T' j
      (by omega)
    refine hrec.trans ?_
    exact updateBondRank_of_ne r m hm step.1 (i := j) (j := j) (by constructor <;> simp; omega)
  · rw [compressLRAux_of_not_lt n sel m hm r T]

private lemma compressLRAux_prefix_cores_acc {d : ℕ} (n : Fin d → ℕ) (sel : LocalRankSelector d) :
    ∀ (s m : ℕ) (hsm : s = d - m),
    ∀ (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r ℝ)
      (j : ℕ) (hj : j < m) (hjd : j < d) (α x β),
      (compressLRAux n sel m r T).2.cores ⟨j, hjd⟩ α x β =
        T.cores ⟨j, hjd⟩
          (Fin.cast (compressLRAux_rank_of_le n sel s m hsm r T ⟨j, by omega⟩
            (by dsimp; omega)) α) x
          (Fin.cast (compressLRAux_rank_of_le n sel s m hsm r T ⟨j + 1, by omega⟩
            (by dsimp; omega)) β) := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih => ?_
  intro m hsm r T j hj hjd α x β
  by_cases hm : m + 1 < d
  · let Vm := coreVertUnfold T m (by omega)
    let step := sel ⟨m, by omega⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    let T' := updateCorePair T m hm step.1 (econQRQ Vm * Uk)
      (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm)
    have hout : compressLRAux n sel m r T = compressLRAux n sel (m + 1) _ T' :=
      compressLRAux_of_lt n sel m hm r T
    have hrec := ih (d - (m + 1)) (by omega) (m + 1) rfl _ T' j (by omega) hjd
      (Fin.cast (congr_arg (fun z ↦ z.1 ⟨j, by omega⟩) hout) α) x
      (Fin.cast (congr_arg (fun z ↦ z.1 ⟨j + 1, by omega⟩) hout) β)
    have hout_val := tt_sigma_cores_acc hout ⟨j, hjd⟩ α x β
    have hstep_other : ∀ α' β',
        T'.cores ⟨j, hjd⟩ α' x β' =
          T.cores ⟨j, hjd⟩ (Fin.cast (updateBondRank_of_ne r m hm step.1) α') x
            (Fin.cast (updateBondRank_of_ne r m hm step.1) β') := fun α' β' ↦
      updateCorePair_cores_other T m hm step.1 _ _ ⟨j, hjd⟩ (by dsimp; omega) (by dsimp; omega)
        α' x β'
    rw [hout_val, hrec, hstep_other]
    exact congr_arg₂ (T.cores ⟨j, hjd⟩ · x ·) (Fin.ext rfl) (Fin.ext rfl)
  · have hout : compressLRAux n sel m r T = ⟨r, T⟩ := compressLRAux_of_not_lt n sel m hm r T
    rw [tt_sigma_cores_acc hout ⟨j, hjd⟩ α x β]

private lemma compressLRAux_step_eq_orthProjLRStep {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℝ) (m : ℕ) (hm : m + 1 < d) (sel : LocalRankSelector d)
    (hsel : let R := econQRR (coreVertUnfold T m (Nat.lt_of_succ_lt hm))
      let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ R
      step.2.1ᵀ * (R - step.2.1) = 0 ∧ (step.2.1 = R ∨ step.2.1.rank = step.1)) :
    let Vm := coreVertUnfold T m (Nat.lt_of_succ_lt hm)
    let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    let Q := econQRQ Vm * Uk
    updateCorePair T m hm step.1 Q (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm) =
      orthProjLRStep T m hm step.1 Q := by
  intro Vm step Uk Q
  have hUk_eq : Ukᵀ * (econQRR Vm - step.2.1) = 0 :=
    lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth (econQRR Vm) step.2.1 step.2.2.2
      (by simpa using step.2.2.1) hsel.1 hsel.2
  have hUk_mul : Ukᵀ * econQRR Vm = Ukᵀ * step.2.1 := sub_eq_zero.mp (by
    rw [← Matrix.mul_sub]; exact hUk_eq)
  have hQV : Qᵀ * Vm = Ukᵀ * step.2.1 := by
    calc Qᵀ * Vm = Ukᵀ * (econQRQ Vm)ᵀ * (econQRQ Vm * econQRR Vm) := by
          rw [transpose_mul, econQRQ_mul_econQRR]
      _ = Ukᵀ * ((econQRQ Vm)ᵀ * econQRQ Vm) * econQRR Vm := by
          simp only [Matrix.mul_assoc]
      _ = Ukᵀ * econQRR Vm := by rw [transpose_econQRQ_mul_self, Matrix.mul_one]
      _ = Ukᵀ * step.2.1 := hUk_mul
  rw [orthProjLRStep_def, hQV]

private lemma compressLRAux_pythagoras_core {d : ℕ} {n : Fin d → ℕ}
    (sel : LocalRankSelector d)
    (hsel : ∀ (k : ℕ) (hk : k < d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
      let step := sel ⟨k, hk⟩ M
      step.2.1ᵀ * (M - step.2.1) = 0 ∧ (step.2.1 = M ∨ step.2.1.rank = step.1)) :
    ∀ (s m : ℕ), s = d - m →
    ∀ (r : Fin (d + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last d))]
      (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d n r ℝ)
      (horthL : ∀ k : Fin d, k.1 < m → (vertUnfold (T.cores k)).IsOrthonormalCols)
      (horthR : ∀ k : Fin d, m < k.1 → IsRightOrthonormalHoriz (T.cores k)),
      let out := compressLRAux n sel m r T
      let _ : NeZero (out.1 0) :=
        ⟨(compressLRAux_spec n sel m r T horthL).2.1 ▸ NeZero.ne (r 0)⟩
      let _ : NeZero (out.1 (Fin.last d)) :=
        ⟨(compressLRAux_spec n sel m r T horthL).2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
      frobeniusNorm (T.eval - out.2.eval) ^ 2 =
        ∑ k : Fin (d - 1),
          if hmk : m ≤ k.1 then
            let Rk := compressLRRMat n sel m r T k.1 (by omega) hmk
            ‖Rk - (sel ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2
          else 0 := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih => ?_
  intro m hsm r i0 id hr0 hrd T horthL horthR
  dsimp only
  let out := compressLRAux n sel m r T
  have hspec := compressLRAux_spec n sel m r T horthL
  have i0_out : NeZero (out.1 0) := ⟨hspec.2.1 ▸ NeZero.ne (r 0)⟩
  have id_out : NeZero (out.1 (Fin.last d)) := ⟨hspec.2.2.1 ▸ NeZero.ne (r (Fin.last d))⟩
  by_cases hm : m + 1 < d
  · let Vm := coreVertUnfold T m (Nat.lt_of_succ_lt hm)
    let step := sel ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
    let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
    let Q := econQRQ Vm * Uk
    let T' := orthProjLRStep T m hm step.1 Q
    have hstep_eq : updateCorePair T m hm step.1 Q (Ukᵀ * step.2.1 * coreHorizUnfold T (m + 1) hm) =
        T' :=
      compressLRAux_step_eq_orthProjLRStep T m hm sel (hsel m _ _)
    have hout_eq : out = compressLRAux n sel (m + 1) _ T' := by
      dsimp only [out]
      rw [compressLRAux_of_lt n sel m hm r T]
      dsimp only
      exact congr_arg (compressLRAux n sel (m + 1) _) hstep_eq
    have hQ : Q.IsOrthonormalCols :=
      (isOrthonormalCols_econQRQ Vm).mul (isOrthonormalCols_lowRankFactorQ _ _)
    have hr0' : updateBondRank r m hm step.1 0 = 1 :=
      (updateBondRank_of_ne r m hm step.1 (i := 0) (j := 0)).trans hr0
    have hrd' : updateBondRank r m hm step.1 (Fin.last d) = 1 :=
      (updateBondRank_of_ne r m hm step.1 (i := Fin.last d) (j := Fin.last d)).trans hrd
    have i0' : NeZero (updateBondRank r m hm step.1 0) := ⟨by rw [hr0']; exact Nat.one_ne_zero⟩
    have id' : NeZero (updateBondRank r m hm step.1 (Fin.last d)) :=
      ⟨by rw [hrd']; exact Nat.one_ne_zero⟩
    have horthL' : ∀ k : Fin d, k.1 < m + 1 → (vertUnfold (T'.cores k)).IsOrthonormalCols :=
      isLeftOrthogonalPrefix_orthProjLRStep T m hm step.1 hQ horthL
    have horthR' : ∀ k : Fin d, m + 1 < k.1 → IsRightOrthonormalHoriz (T'.cores k) :=
      fun k hk ↦ by
        dsimp only [T']
        rw [orthProjLRStep_def]
        exact (updateCorePair_other_cores T m hm step.1 _ _ k (by omega) (by omega)).2
          (horthR k (by omega))
    have hpyth := frobeniusNorm_sq_sub_orthProjLRStep_pythagoras hr0 T m hm step.1 hQ horthL
      out.2 (fun j hj ↦ (congr_arg (fun z ↦ z.1 ⟨j, by omega⟩) hout_eq).trans
        (compressLRAux_rank_of_le n sel (d - (m + 1)) (m + 1) rfl _ T' ⟨j, by omega⟩ hj))
      (fun j hj α x β ↦ by
        have hpc := compressLRAux_prefix_cores_acc n sel (d - (m + 1)) (m + 1) rfl _ T' j hj
          (Nat.lt_trans hj hm) (Fin.cast (congr_arg (fun z ↦ z.1 ⟨j, by omega⟩) hout_eq) α) x
          (Fin.cast (congr_arg (fun z ↦ z.1 ⟨j + 1, by omega⟩) hout_eq) β)
        rw [tt_sigma_cores_acc hout_eq ⟨j, Nat.lt_trans hj hm⟩ α x β, hpc]
        exact congr_arg₂ (T'.cores ⟨j, Nat.lt_trans hj hm⟩ · x ·) (Fin.ext rfl) (Fin.ext rfl))
    have hstep_norm : frobeniusNorm (T.eval - T'.eval) = ‖econQRR Vm - step.2.1‖ := by
      rw [frobeniusNorm_sub_orthProjLRStep hr0 T m hm step.1 horthL]
      have hUk_eq : Ukᵀ * (econQRR Vm - step.2.1) = 0 :=
        lowRankFactorQ_transpose_mul_sub_eq_zero_of_orth (econQRR Vm) step.2.1 step.2.2.2
          (by simpa using step.2.2.1) (hsel m _ _).1 (hsel m _ _).2
      have hUk_mul : Ukᵀ * econQRR Vm = Ukᵀ * step.2.1 := sub_eq_zero.mp (by
        rw [← Matrix.mul_sub]; exact hUk_eq)
      have hprojV : (1 - Q * Qᵀ) * Vm = econQRQ Vm * (econQRR Vm - step.2.1) := by
        have hQQV : Q * Qᵀ * Vm = econQRQ Vm * step.2.1 := by
          calc Q * Qᵀ * Vm = econQRQ Vm * (Uk * (Ukᵀ * ((econQRQ Vm)ᵀ *
                (econQRQ Vm * econQRR Vm)))) := by
                simp only [Q, transpose_mul, econQRQ_mul_econQRR, Matrix.mul_assoc]
            _ = econQRQ Vm * (Uk * (Ukᵀ * econQRR Vm)) := by
                rw [← Matrix.mul_assoc (econQRQ Vm)ᵀ, transpose_econQRQ_mul_self, Matrix.one_mul]
            _ = econQRQ Vm * (Uk * (Ukᵀ * step.2.1)) := by rw [hUk_mul]
            _ = econQRQ Vm * step.2.1 := by
                rw [lowRankFactorQ_mul_transpose_mul_eq step.2.1 step.2.2.2
                  (by simpa using step.2.2.1)]
        rw [Matrix.sub_mul, Matrix.one_mul, hQQV]
        conv_lhs => lhs; rw [← econQRQ_mul_econQRR Vm]
        rw [← Matrix.mul_sub]
      rw [← Matrix.mul_assoc, hprojV, Matrix.mul_assoc,
        (isOrthonormalCols_econQRQ Vm).frobenius_norm_mul_left,
        ← frobenius_norm_transpose, transpose_mul]
      have hS_orth : (suffixHorizUnfold T (m + 1) hm.le)ᵀ.IsOrthonormalCols :=
        (isOrthonormalCols_iff.trans (by rw [transpose_transpose])).mpr
          (suffixHorizUnfold_mul_transpose_eq_one hrd T (m + 1) hm.le
            fun j hj ↦ horthR j (by omega))
      rw [hS_orth.frobenius_norm_mul_left, frobenius_norm_transpose]
    have hrec := ih (d - (m + 1)) (by omega) (m + 1) rfl _ hr0' hrd' T' horthL' horthR'
    have hrec_spec := compressLRAux_spec n sel (m + 1) _ T' horthL'
    have i0_rec : NeZero ((compressLRAux n sel (m + 1) _ T').1 0) :=
      ⟨hrec_spec.2.1 ▸ NeZero.ne _⟩
    have id_rec : NeZero ((compressLRAux n sel (m + 1) _ T').1 (Fin.last d)) :=
      ⟨hrec_spec.2.2.1 ▸ NeZero.ne _⟩
    have hrec_eval : out.2.eval = (compressLRAux n sel (m + 1) _ T').2.eval :=
      tt_sigma_eval_acc hout_eq
    rw [hpyth, hstep_norm, hrec_eval, hrec]
    have hterm : ∀ k : Fin (d - 1),
        (if hmk : m ≤ k.1 then
          let Rk := compressLRRMat n sel m r T k.1 (by omega) hmk
          ‖Rk - (sel ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2
        else 0) =
        (if k.1 = m then ‖econQRR Vm - step.2.1‖ ^ 2 else 0) +
        (if hmk' : m + 1 ≤ k.1 then
          let Rk' := compressLRRMat n sel (m + 1) _ T' k.1 (by omega) hmk'
          ‖Rk' - (sel ⟨k.1, by omega⟩ Rk').2.1‖ ^ 2
        else 0) := fun k ↦ by
      have hr_cast : ∀ {r₁ r₂ : Fin (d + 1) → ℕ}
          {T₁ : TTDecomposition d n r₁ ℝ} {T₂ : TTDecomposition d n r₂ ℝ}
          (h : (⟨r₁, T₁⟩ : Σ r', TTDecomposition d n r' ℝ) = ⟨r₂, T₂⟩)
          (kv : ℕ) (hkv : kv + 1 < d),
          ‖econQRR (coreVertUnfold T₁ kv (Nat.lt_of_succ_lt hkv)) -
              (sel ⟨kv, Nat.lt_of_succ_lt hkv⟩
                (econQRR (coreVertUnfold T₁ kv (Nat.lt_of_succ_lt hkv)))).2.1‖ ^ 2 =
            ‖econQRR (coreVertUnfold T₂ kv (Nat.lt_of_succ_lt hkv)) -
              (sel ⟨kv, Nat.lt_of_succ_lt hkv⟩
                (econQRR (coreVertUnfold T₂ kv (Nat.lt_of_succ_lt hkv)))).2.1‖ ^ 2 := by
        rintro r₁ r₂ T₁ T₂ h kv hkv
        cases h
        rfl
      by_cases hkm : k.1 = m
      · obtain ⟨kv, hkv⟩ := k; dsimp only at hkm; subst hkm
        have hle : kv ≤ kv := le_rfl
        have hnot : ¬ kv + 1 ≤ kv := by omega
        simp only [↓reduceIte, hle, ↓reduceDIte, hnot, add_zero]
        exact hr_cast (compressLRStateAt_self n sel kv (by omega) r T) kv (by omega)
      · by_cases hmk : m ≤ k.1
        · have hmk' : m + 1 ≤ k.1 := by omega
          have hne : m ≠ k.1 := fun h ↦ hkm h.symm
          simp only [hkm, ↓reduceIte, hmk, ↓reduceDIte, hmk', zero_add]
          have hrec_eq :
              compressLRStateAt n sel m r T k.1 (by omega) hmk =
                compressLRStateAt n sel (m + 1) (updateBondRank r m hm step.1) T' k.1
                  (by omega) hmk' := by
            rw [compressLRStateAt_step n sel m r T k.1 (by omega) hmk hne]
            exact congr_arg
              (fun Z ↦ compressLRStateAt n sel (m + 1) (updateBondRank r m hm step.1) Z
                k.1 (by omega) hmk') hstep_eq
          exact hr_cast hrec_eq k.1 (by omega)
        · have hmk' : ¬ m + 1 ≤ k.1 := by omega
          simp [hkm, hmk, hmk']
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨m, by omega⟩
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · have hout_eq : out = ⟨r, T⟩ := compressLRAux_of_not_lt n sel m hm r T
    rw [tt_sigma_eval_acc hout_eq, sub_self, frobeniusNorm_zero, zero_pow two_ne_zero]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (by have := k.2; omega)

private lemma fixedRankSelector_orth {d : ℕ} (ℓ : Fin (d + 1) → ℕ)
    (k : ℕ) (hk : k < d) {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    let step := fixedRankSelector ℓ ⟨k, hk⟩ M
    step.2.1ᵀ * (M - step.2.1) = 0 ∧ (step.2.1 = M ∨ step.2.1.rank = step.1) := by
  dsimp only
  rw [fixedRankSelector_snd]
  refine ⟨transpose_truncatedSVD_mul_sub M _, ?_⟩
  rcases le_total (min a (ℓ ⟨k + 1, by omega⟩)) M.rank with h | h
  · exact Or.inr ((rank_truncatedSVD_eq_of_le M h).trans
      (fixedRankSelector_fst ℓ ⟨k, hk⟩ M).symm)
  · exact Or.inl (truncatedSVD_eq_self_of_rank_le M h)

private lemma tolSelector_orth {d : ℕ} (τ : ℝ) (k : ℕ) (hk : k < d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    let step := tolSelector τ ⟨k, hk⟩ M
    step.2.1ᵀ * (M - step.2.1) = 0 ∧ (step.2.1 = M ∨ step.2.1.rank = step.1) := by
  dsimp only
  rw [tolSelector_snd]
  exact ⟨transpose_truncSvdTol_mul_sub M τ, Or.inr (tolSelector_fst τ ⟨k, hk⟩ M).symm⟩

private lemma frobTolSelector_orth {d : ℕ} (τ : ℝ) (k : ℕ) (hk : k < d) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    let step := frobTolSelector τ ⟨k, hk⟩ M
    step.2.1ᵀ * (M - step.2.1) = 0 ∧ (step.2.1 = M ∨ step.2.1.rank = step.1) := by
  dsimp only
  rw [frobTolSelector_snd, frobTruncSVD_def]
  refine ⟨transpose_truncatedSVD_mul_sub M _, Or.inr ?_⟩
  rw [← frobTruncSVD_def, rank_frobTruncSVD_eq, frobTolSelector_fst]

/-- **Algorithm 1 Fixed-Rank Pythagorean Error Identity**:
for `r 0 = 1` and `r (Fin.last d) = 1`, `‖X - ttRoundingFixedRank T ℓ‖_F^2` equals the sum over
all `d - 1` modes of the discarded singular value squares of each step `econQRR` matrix. -/
theorem frobeniusNorm_sq_sub_ttRoundingFixedRank {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ) :
    frobeniusNorm (T.eval - (ttRoundingFixedRank T ℓ).eval) ^ 2 =
      ∑ k : Fin (d - 1),
        let rL := compressLRRankL n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        let rR := compressLRRankR n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        let Rk := compressLRRMat n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min rR
              (min (Fintype.card (Fin (n ⟨k.1, by omega⟩) × Fin rL)) rR)) ↦
            min (min (Fintype.card (Fin (n ⟨k.1, by omega⟩) × Fin rL)) rR)
              (ℓ ⟨k.1 + 1, by omega⟩) ≤ (j : ℕ)),
          (Matrix.toEuclideanLin Rk).singularValues j ^ 2 := by
  have hspec := compressLRAux_spec n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) fun _ hp ↦ by omega
  have _ : NeZero ((compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 0) := ⟨hspec.2.1 ▸ orthRLRank_zero T ▸ NeZero.ne (r 0)⟩
  have _ : NeZero ((compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 (Fin.last d)) :=
    ⟨hspec.2.2.1 ▸ orthRLRank_last T ▸ NeZero.ne (r (Fin.last d))⟩
  have hsig : (ttRoundingFixedRank T ℓ).eval =
      (compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T)).2.eval :=
    tt_sigma_eval_acc (ttRoundingFixedRank_sigma_eq T ℓ)
  rw [hsig, ← eval_orthogonalizeRL T]
  have hpy := compressLRAux_pythagoras_core (fixedRankSelector ℓ) (fixedRankSelector_orth ℓ)
    d 0 (Nat.sub_zero d) (orthRLRank n r T) (orthRLRank_zero T ▸ hr0) (orthRLRank_last T ▸ hrd)
    (orthogonalizeRL T) (fun _ hp ↦ by omega)
    (fun j hj ↦ isRightOrthogonalTT_iff.mp (isRightOrthogonalTT_orthogonalizeRL T) j hj)
  refine hpy.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Nat.zero_le, ↓reduceDIte]
  let rL := compressLRRankL n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
  let rR := compressLRRankR n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
  let Rk := compressLRRMat n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
  have hstep : (fixedRankSelector ℓ ⟨k.1, by omega⟩ Rk).2.1 = Rk.truncatedSVD
      (min (min (Fintype.card (Fin (n ⟨k.1, by omega⟩) × Fin rL)) rR)
        (ℓ ⟨k.1 + 1, by omega⟩)) := by
    rw [fixedRankSelector_snd]; rfl
  rw [hstep, frobenius_norm_sub_truncatedSVD_sq]
  have hsum_congr : ∀ {a b : ℕ} (h : a = b) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
      ∑ j ∈ Finset.univ.filter (fun j : Fin a ↦ p j.1), f j.1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ p j.1), f j.1 := by
    intro a b h p _ f; subst h; rfl
  refine hsum_congr ?_
    (fun i : ℕ ↦
      min (min (Fintype.card (Fin (n ⟨k.1, by omega⟩) × Fin rL)) rR)
        (ℓ ⟨k.1 + 1, by omega⟩) ≤ i)
    (fun i : ℕ ↦ (Matrix.toEuclideanLin Rk).singularValues i ^ 2)
  simp only [Fintype.card_fin]

/-- **Algorithm 1 Exact Fixed-Rank Recovery**: if every unfolding `ttUnfold (k + 1) _ T.eval` has
rank at most `ℓ (k + 1)`, then `ttRoundingFixedRank T ℓ` reproduces `T.eval` exactly. -/
theorem eval_ttRoundingFixedRank_eq_of_rank_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (T : TTDecomposition d n r ℝ) (ℓ : Fin (d + 1) → ℕ)
    (hrank : ∀ k : Fin (d - 1),
      (ttUnfold (k.1 + 1) (by omega) T.eval).rank ≤ ℓ ⟨k.1 + 1, by omega⟩) :
    (ttRoundingFixedRank T ℓ).eval = T.eval := by
  have hspec0 := compressLRAux_spec n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) fun _ hp ↦ by omega
  have _ : NeZero ((compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 0) := ⟨hspec0.2.1 ▸ orthRLRank_zero T ▸ NeZero.ne (r 0)⟩
  have _ : NeZero ((compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 (Fin.last d)) :=
    ⟨hspec0.2.2.1 ▸ orthRLRank_last T ▸ NeZero.ne (r (Fin.last d))⟩
  have hsig : (ttRoundingFixedRank T ℓ).eval =
      (compressLRAux n (fixedRankSelector ℓ) 0 (orthRLRank n r T) (orthogonalizeRL T)).2.eval :=
    tt_sigma_eval_acc (ttRoundingFixedRank_sigma_eq T ℓ)
  rw [hsig, ← eval_orthogonalizeRL T]
  have aux : ∀ (s m : ℕ), s = d - m →
      ∀ (r' : Fin (d + 1) → ℕ) [NeZero (r' 0)] [NeZero (r' (Fin.last d))]
        (hr0' : r' 0 = 1) (hrd' : r' (Fin.last d) = 1) (T' : TTDecomposition d n r' ℝ),
        T'.eval = (orthogonalizeRL T).eval →
        (horthL : ∀ k : Fin d, k.1 < m → (vertUnfold (T'.cores k)).IsOrthonormalCols) →
        (∀ k : Fin d, m < k.1 → IsRightOrthonormalHoriz (T'.cores k)) →
        let out := compressLRAux n (fixedRankSelector ℓ) m r' T'
        let _ : NeZero (out.1 0) :=
          ⟨(compressLRAux_spec n _ m r' T' horthL).2.1 ▸ NeZero.ne (r' 0)⟩
        let _ : NeZero (out.1 (Fin.last d)) :=
          ⟨(compressLRAux_spec n _ m r' T' horthL).2.2.1 ▸ NeZero.ne (r' (Fin.last d))⟩
        out.2.eval = (orthogonalizeRL T).eval := by
    intro s
    induction s using Nat.strong_induction_on with | ind s ih => ?_
    intro m _ r' _ _ hr0' hrd' T' heval horthL horthR
    have hspec := compressLRAux_spec n (fixedRankSelector ℓ) m r' T' horthL
    have hne0 : NeZero ((compressLRAux n (fixedRankSelector ℓ) m r' T').1 0) :=
      ⟨hspec.2.1 ▸ NeZero.ne (r' 0)⟩
    have hned : NeZero ((compressLRAux n (fixedRankSelector ℓ) m r' T').1 (Fin.last d)) :=
      ⟨hspec.2.2.1 ▸ NeZero.ne (r' (Fin.last d))⟩
    by_cases hm : m + 1 < d
    · let Vm := coreVertUnfold T' m (Nat.lt_of_succ_lt hm)
      let step := fixedRankSelector ℓ ⟨m, Nat.lt_of_succ_lt hm⟩ (econQRR Vm)
      let Uk := lowRankFactorQ step.2.1 (by simpa using step.2.2.1)
      let Q := econQRQ Vm * Uk
      let T'' := orthProjLRStep T' m hm step.1 Q
      have hstep_eq : updateCorePair T' m hm step.1 Q
          (Ukᵀ * step.2.1 * coreHorizUnfold T' (m + 1) hm) = T'' :=
        compressLRAux_step_eq_orthProjLRStep T' m hm (fixedRankSelector ℓ)
          (fixedRankSelector_orth ℓ m _ _)
      have hU_rank : (ttUnfold (m + 1) hm.le T'.eval).rank = Vm.rank := by
        rw [ttUnfold_eval_eq_multi_factors T' m (Nat.lt_of_succ_lt hm)]
        have hsub : (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
              prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le) * coreVertUnfold T' m
              (Nat.lt_of_succ_lt hm) * suffixCoreExpansion T' (m + 1)
              (Nat.lt_of_succ_lt hm)).submatrix (prefixIdxSuccEquiv n m (Nat.lt_of_succ_lt hm)) id =
            (((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
              prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le) * coreVertUnfold T' m
              (Nat.lt_of_succ_lt hm) * suffixCoreExpansion T' (m + 1)
              (Nat.lt_of_succ_lt hm)).submatrix (prefixIdxSuccEquiv n m (Nat.lt_of_succ_lt hm))
              (Equiv.refl _) := rfl
        rw [hsub, rank_submatrix_equiv_acc]
        have hP : ((1 : Matrix (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩)) _ ℝ) ⊗ₖ
            prefixVertUnfold T' m (Nat.lt_of_succ_lt hm).le).IsOrthonormalCols :=
          (isOrthonormalCols_prefixVertUnfold hr0' T' m (Nat.lt_of_succ_lt hm).le
            horthL).one_kronecker
        have hS : suffixHorizUnfold T' (m + 1) hm.le *
            (suffixHorizUnfold T' (m + 1) hm.le)ᵀ = 1 :=
          suffixHorizUnfold_mul_transpose_eq_one hrd' T' (m + 1) hm.le
            fun j hj ↦ horthR j (by omega)
        rw [Matrix.mul_assoc, rank_eq_of_isOrthonormalCols_mul_left _ hP,
          rank_eq_of_mul_transpose_eq_one_right _ _ hS]
      have hR_rank : (econQRR Vm).rank = Vm.rank := by
        conv_rhs => rw [← econQRQ_mul_econQRR Vm]
        exact (rank_eq_of_isOrthonormalCols_mul_left _ (isOrthonormalCols_econQRQ Vm) _).symm
      have hrank_m : (econQRR Vm).rank ≤
          min (min (Fintype.card (Fin (n ⟨m, Nat.lt_of_succ_lt hm⟩) ×
            Fin (r' ⟨m, by omega⟩))) (r' ⟨m + 1, by omega⟩)) (ℓ ⟨m + 1, by omega⟩) := by
        refine le_min (le_min (by simpa [hR_rank] using rank_le_card_height Vm)
          (by simpa [hR_rank] using rank_le_card_width Vm)) ?_
        rw [hR_rank, ← hU_rank, heval, eval_orthogonalizeRL]
        exact hrank ⟨m, by omega⟩
      have hexact_Rhat : step.2.1 = econQRR Vm := by
        dsimp only [step]
        rw [fixedRankSelector_snd]
        exact truncatedSVD_eq_self_of_rank_le (econQRR Vm) hrank_m
      have hQ : Q.IsOrthonormalCols :=
        (isOrthonormalCols_econQRQ Vm).mul (isOrthonormalCols_lowRankFactorQ _ _)
      have hcol_V : colRange (Vm * suffixHorizUnfold T' (m + 1) hm.le) ≤ colRange Q := by
        intro v hv
        obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hv
        have hQQ : Q * (Qᵀ * Vm) = Vm := by
          have h1 : Qᵀ * Vm = Ukᵀ * econQRR Vm := by
            rw [transpose_mul, Matrix.mul_assoc]
            conv_lhs => rhs; arg 2; rw [← econQRQ_mul_econQRR Vm]
            rw [← Matrix.mul_assoc (econQRQ Vm)ᵀ, transpose_econQRQ_mul_self, Matrix.one_mul]
          have hUk : Uk * (Ukᵀ * step.2.1) = step.2.1 :=
            lowRankFactorQ_mul_transpose_mul_eq step.2.1 step.2.2.2 (by simpa using step.2.2.1)
          rw [hexact_Rhat] at hUk
          rw [h1, show Q * (Ukᵀ * econQRR Vm) = econQRQ Vm * (Uk * (Ukᵀ * econQRR Vm)) by
            simp only [Q, Matrix.mul_assoc], hUk, econQRQ_mul_econQRR]
        refine mem_colRange_iff.mpr ⟨(Qᵀ * (Vm * suffixHorizUnfold T' (m + 1) hm.le)) *ᵥ c, ?_⟩
        rw [mulVec_mulVec, ← Matrix.mul_assoc Qᵀ Vm, ← Matrix.mul_assoc Q (Qᵀ * Vm), hQQ]
      have hr0'' : updateBondRank r' m hm step.1 0 = 1 :=
        (updateBondRank_of_ne r' m hm step.1 (i := 0) (j := 0)).trans hr0'
      have hrd'' : updateBondRank r' m hm step.1 (Fin.last d) = 1 :=
        (updateBondRank_of_ne r' m hm step.1 (i := Fin.last d) (j := Fin.last d)).trans hrd'
      have i0'' : NeZero (updateBondRank r' m hm step.1 0) := ⟨by rw [hr0'']; exact Nat.one_ne_zero⟩
      have id'' : NeZero (updateBondRank r' m hm step.1 (Fin.last d)) :=
        ⟨by rw [hrd'']; exact Nat.one_ne_zero⟩
      have heval'' : T''.eval = (orthogonalizeRL T).eval :=
        (eval_orthProjLRStep_eq_of_colRange_le T' m hm step.1 hQ hcol_V).trans heval
      have horthL'' : ∀ k : Fin d, k.1 < m + 1 → (vertUnfold (T''.cores k)).IsOrthonormalCols :=
        isLeftOrthogonalPrefix_orthProjLRStep T' m hm step.1 hQ horthL
      have horthR'' : ∀ k : Fin d, m + 1 < k.1 → IsRightOrthonormalHoriz (T''.cores k) :=
        fun k hk ↦ by
          dsimp only [T'']
          rw [orthProjLRStep_def]
          exact (updateCorePair_other_cores T' m hm step.1 _ _ k (by omega) (by omega)).2
            (horthR k (by omega))
      have hout : compressLRAux n (fixedRankSelector ℓ) m r' T' =
          compressLRAux n (fixedRankSelector ℓ) (m + 1) _ T'' := by
        rw [compressLRAux_of_lt n (fixedRankSelector ℓ) m hm r' T']
        dsimp only
        exact congr_arg (compressLRAux n (fixedRankSelector ℓ) (m + 1) _) hstep_eq
      have hrec := ih (d - (m + 1)) (by omega) (m + 1) rfl _ hr0'' hrd'' T'' heval''
        horthL'' horthR''
      have hne0' : NeZero ((compressLRAux n (fixedRankSelector ℓ) (m + 1) _ T'').1 0) :=
        ⟨(compressLRAux_spec n _ (m + 1) _ T'' horthL'').2.1 ▸ NeZero.ne _⟩
      have hned' : NeZero ((compressLRAux n (fixedRankSelector ℓ) (m + 1) _ T'').1
          (Fin.last d)) :=
        ⟨(compressLRAux_spec n _ (m + 1) _ T'' horthL'').2.2.1 ▸ NeZero.ne _⟩
      exact (tt_sigma_eval_acc hout).trans hrec
    · have hout : compressLRAux n (fixedRankSelector ℓ) m r' T' = ⟨r', T'⟩ :=
        compressLRAux_of_not_lt n (fixedRankSelector ℓ) m hm r' T'
      exact (tt_sigma_eval_acc hout).trans heval
  exact aux d 0 (Nat.sub_zero d) (orthRLRank n r T) (orthRLRank_zero T ▸ hr0)
    (orthRLRank_last T ▸ hrd) (orthogonalizeRL T) rfl (fun _ hp ↦ by omega)
    fun j hj ↦ isRightOrthogonalTT_iff.mp (isRightOrthogonalTT_orthogonalizeRL T) j hj

/-- **Algorithm 1 Fixed-Precision Spectral-Cutoff Bound**:
for `2 ≤ d`, `0 ≤ ε`, `r 0 = 1`, `r (Fin.last d) = 1`, `ttRounding T ε` satisfies
`‖T.eval - (ttRounding T ε).eval‖_F ≤ √(maxCoreRank d (orthRLRank n r T)) * ε * ‖T.eval‖_F`. -/
theorem frobeniusNorm_sub_ttRounding_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    frobeniusNorm (T.eval - (ttRounding T ε).eval) ≤
      Real.sqrt (maxCoreRank d (orthRLRank n r T) : ℝ) * ε * frobeniusNorm T.eval := by
  let τ := ttRoundingThreshold (frobeniusNorm T.eval) ε d
  have hspec := compressLRAux_spec n (tolSelector τ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) fun _ hp ↦ by omega
  have _ : NeZero ((compressLRAux n (tolSelector τ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 0) := ⟨hspec.2.1 ▸ orthRLRank_zero T ▸ NeZero.ne (r 0)⟩
  have _ : NeZero ((compressLRAux n (tolSelector τ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 (Fin.last d)) :=
    ⟨hspec.2.2.1 ▸ orthRLRank_last T ▸ NeZero.ne (r (Fin.last d))⟩
  have hsig : (ttRounding T ε).eval =
      (compressLRAux n (tolSelector τ) 0 (orthRLRank n r T) (orthogonalizeRL T)).2.eval :=
    tt_sigma_eval_acc (ttRounding_sigma_eq T ε)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hnorm_nn : 0 ≤ frobeniusNorm T.eval := by
    rw [← frobeniusNorm_ttUnfold 0 (Nat.zero_le d) T.eval]; exact norm_nonneg _
  have hτ_nn : 0 ≤ τ := by
    dsimp only [τ]; rw [ttRoundingThreshold_def]
    exact div_nonneg (mul_nonneg hε hnorm_nn) (Real.sqrt_nonneg _)
  have hsq : frobeniusNorm (T.eval - (ttRounding T ε).eval) ^ 2 ≤
      (Real.sqrt (maxCoreRank d (orthRLRank n r T) : ℝ) * ε * frobeniusNorm T.eval) ^ 2 := by
    conv_lhs => rw [hsig, ← eval_orthogonalizeRL T]
    rw [compressLRAux_pythagoras_core (tolSelector (d := d) τ) (tolSelector_orth τ)
        d 0 (Nat.sub_zero d) (orthRLRank n r T) (orthRLRank_zero T ▸ hr0) (orthRLRank_last T ▸ hrd)
        (orthogonalizeRL T) (fun _ hp ↦ by omega)
        (fun j hj ↦ isRightOrthogonalTT_iff.mp (isRightOrthogonalTT_orthogonalizeRL T) j hj)]
    simp only [Nat.zero_le, ↓reduceDIte]
    have hterm : ∀ k : Fin (d - 1),
        let Rk := compressLRRMat n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        ‖Rk - (tolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2 ≤
          (maxCoreRank d (orthRLRank n r T) : ℝ) * τ ^ 2 := fun k ↦ by
      dsimp only
      let Rk := compressLRRMat n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
        (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
      have hstep : (tolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1 = Rk.truncSvdTol τ := by
        rw [tolSelector_snd]
      rw [hstep]
      have hle := frobenius_norm_sub_truncSvdTol_sq_le Rk τ
      rw [max_eq_left hτ_nn] at hle
      have hrank : Rk.rank ≤ maxCoreRank d (orthRLRank n r T) := by
        have h1 : Rk.rank ≤
            compressLRRankR n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
              (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _) := by
          simpa using rank_le_card_width Rk
        have h2 : compressLRRankR n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
              (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _) =
            orthRLRank n r T ⟨k.1 + 1, by omega⟩ :=
          compressLRRankR_eq n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
            (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        exact h1.trans (h2 ▸ le_maxCoreRank (orthRLRank n r T) (by simp) (by dsimp; omega))
      exact hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrank) (sq_nonneg _))
    have hsum : (∑ k : Fin (d - 1),
        let Rk := compressLRRMat n (tolSelector (d := d) τ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        ‖Rk - (tolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2) ≤
        ((d - 1 : ℕ) : ℝ) * ((maxCoreRank d (orthRLRank n r T) : ℝ) * τ ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans (by simp)
    have hval : ((d - 1 : ℕ) : ℝ) * ((maxCoreRank d (orthRLRank n r T) : ℝ) * τ ^ 2) =
        (Real.sqrt (maxCoreRank d (orthRLRank n r T) : ℝ) * ε * frobeniusNorm T.eval) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      dsimp only [τ]
      rw [ttRoundingThreshold_def, div_pow, Real.sq_sqrt hd1_pos.le]
      simp_rw [mul_pow]
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [hd1_pos.ne']
    exact hsum.trans hval.le
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) hnorm_nn)

/-- Corollary bounding `‖T.eval - (ttRounding T ε).eval‖_F` in terms of input `maxCoreRank d r`. -/
theorem frobeniusNorm_sub_ttRounding_le_maxCoreRank {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    frobeniusNorm (T.eval - (ttRounding T ε).eval) ≤
      Real.sqrt (maxCoreRank d r : ℝ) * ε * frobeniusNorm T.eval := by
  have hmax : maxCoreRank d (orthRLRank n r T) ≤ maxCoreRank d r :=
    maxCoreRank_le_iff.mpr fun j hj0 hjd ↦
      (orthRLRank_le T j).trans (le_maxCoreRank r hj0 hjd)
  have hnorm_nn : 0 ≤ frobeniusNorm T.eval := by
    rw [← frobeniusNorm_ttUnfold 0 (Nat.zero_le d) T.eval]; exact norm_nonneg _
  exact (frobeniusNorm_sub_ttRounding_le hr0 hrd hd T hε).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmax)) hε) hnorm_nn)

/-- **Algorithm 1 Frobenius-Tail Accuracy Theorem**:
for `2 ≤ d`, `0 ≤ ε`, `r 0 = 1`, and `r (Fin.last d) = 1`, `ttRoundingFrob T ε` achieves
`‖T.eval - (ttRoundingFrob T ε).eval‖_F ≤ ε * ‖T.eval‖_F`. -/
theorem frobeniusNorm_sub_ttRoundingFrob_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 2 ≤ d) (T : TTDecomposition d n r ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    frobeniusNorm (T.eval - (ttRoundingFrob T ε).eval) ≤ ε * frobeniusNorm T.eval := by
  let τ := ttRoundingThreshold (frobeniusNorm T.eval) ε d
  have hspec := compressLRAux_spec n (frobTolSelector τ) 0 (orthRLRank n r T)
    (orthogonalizeRL T) fun _ hp ↦ by omega
  have _ : NeZero ((compressLRAux n (frobTolSelector τ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 0) := ⟨hspec.2.1 ▸ orthRLRank_zero T ▸ NeZero.ne (r 0)⟩
  have _ : NeZero ((compressLRAux n (frobTolSelector τ) 0 (orthRLRank n r T)
      (orthogonalizeRL T)).1 (Fin.last d)) :=
    ⟨hspec.2.2.1 ▸ orthRLRank_last T ▸ NeZero.ne (r (Fin.last d))⟩
  have hsig : (ttRoundingFrob T ε).eval =
      (compressLRAux n (frobTolSelector τ) 0 (orthRLRank n r T) (orthogonalizeRL T)).2.eval :=
    tt_sigma_eval_acc (ttRoundingFrob_sigma_eq T ε)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hnorm_nn : 0 ≤ frobeniusNorm T.eval := by
    rw [← frobeniusNorm_ttUnfold 0 (Nat.zero_le d) T.eval]; exact norm_nonneg _
  have hτ_nn : 0 ≤ τ := by
    dsimp only [τ]; rw [ttRoundingThreshold_def]
    exact div_nonneg (mul_nonneg hε hnorm_nn) (Real.sqrt_nonneg _)
  have hsq : frobeniusNorm (T.eval - (ttRoundingFrob T ε).eval) ^ 2 ≤
      (ε * frobeniusNorm T.eval) ^ 2 := by
    conv_lhs => rw [hsig, ← eval_orthogonalizeRL T]
    rw [compressLRAux_pythagoras_core (frobTolSelector (d := d) τ) (frobTolSelector_orth τ)
        d 0 (Nat.sub_zero d) (orthRLRank n r T) (orthRLRank_zero T ▸ hr0) (orthRLRank_last T ▸ hrd)
        (orthogonalizeRL T) (fun _ hp ↦ by omega)
        (fun j hj ↦ isRightOrthogonalTT_iff.mp (isRightOrthogonalTT_orthogonalizeRL T) j hj)]
    simp only [Nat.zero_le, ↓reduceDIte]
    have hterm : ∀ k : Fin (d - 1),
        let Rk := compressLRRMat n (frobTolSelector (d := d) τ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        ‖Rk - (frobTolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2 ≤ τ ^ 2 := fun k ↦ by
      dsimp only
      let Rk := compressLRRMat n (frobTolSelector (d := d) τ) 0 (orthRLRank n r T)
        (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
      have hstep : (frobTolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1 = frobTruncSVD Rk τ := by
        rw [frobTolSelector_snd]
      rw [hstep]
      have hle := frobenius_norm_sub_frobTruncSVD_le Rk τ
      rw [max_eq_left hτ_nn] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsum : (∑ k : Fin (d - 1),
        let Rk := compressLRRMat n (frobTolSelector (d := d) τ) 0 (orthRLRank n r T)
          (orthogonalizeRL T) k.1 (by omega) (Nat.zero_le _)
        ‖Rk - (frobTolSelector (d := d) τ ⟨k.1, by omega⟩ Rk).2.1‖ ^ 2) ≤
        ((d - 1 : ℕ) : ℝ) * τ ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans (by simp)
    have hval : ((d - 1 : ℕ) : ℝ) * τ ^ 2 = (ε * frobeniusNorm T.eval) ^ 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      dsimp only [τ]
      rw [ttRoundingThreshold_def, div_pow, Real.sq_sqrt hd1_pos.le]
      field_simp [hd1_pos.ne']
    exact hsum.trans hval.le
  exact le_of_sq_le_sq hsq (mul_nonneg hε hnorm_nn)

/-- **Intended-domain non-vacuity witness for Algorithm 1 (`ttRoundingFrob`)**:
on a nonzero `d = 3`, `2 × 2 × 2` outer-product TT tensor `T` with `ε = 1 / 2`, `ttRoundingFrob`
achieves left-orthogonality and `‖T.eval - Y.eval‖_F ≤ (1 / 2) * ‖T.eval‖_F`. -/
theorem exists_ttRoundingFrob_witness_fin_three :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let T := TTDecomposition.ofOuterProd (d := 3) (n := n) (fun (_ : Fin 3) (_ : Fin 2) ↦ (1 : ℝ))
    frobeniusNorm T.eval ≠ 0 ∧
      IsLeftOrthogonalTT (ttRoundingFrob T (1 / 2)) ∧
      frobeniusNorm (T.eval - (ttRoundingFrob T (1 / 2)).eval) ≤
        (1 / 2) * frobeniusNorm T.eval := by
  intro n T
  refine ⟨?_, isLeftOrthogonalTT_ttRoundingFrob T (1 / 2),
    frobeniusNorm_sub_ttRoundingFrob_le rfl rfl (by decide) T (by norm_num)⟩
  intro h0
  have hsq : frobeniusNorm T.eval ^ 2 = 0 := by rw [h0]; norm_num
  have hge : (T.eval (fun _ ↦ 0)) ^ 2 ≤ frobeniusNorm T.eval ^ 2 := by
    rw [frobeniusNorm_def, frobeniusInner_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    simpa [sq] using Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (T.eval i))
      (Finset.mem_univ (fun _ : Fin 3 ↦ (0 : Fin 2)))
  have hval : T.eval (fun _ ↦ 0) = 1 := by simp [T, TTDecomposition.eval_ofOuterProd]
  rw [hval, hsq] at hge
  norm_num at hge

end ClassicalRoundingAccuracy

/-! ### 3. Full Adaptive Randomized Range Finder loop (Algorithm 2) -/

section AdaptiveRangeFinderLoop

private lemma mul_transpose_mul_eq_self_of_card_eq {m n : Type*} [Fintype m] [Finite n]
    {colQ : ℕ} {Q : Matrix m (Fin colQ) ℝ} (hQ : Q.IsOrthonormalCols)
    (hcard : colQ = Fintype.card m) (X : Matrix m n ℝ) :
    Q * Qᵀ * X = X := by
  have := Fintype.ofFinite n
  refine mul_transpose_mul_eq_self_of_colRange_le hQ ?_
  rw [colRange_def Q, Submodule.eq_top_of_finrank_eq
    (hQ.rank_eq_card.trans (by simp [hcard]))]
  exact le_top

/-- Iterative `while` loop of Algorithm 2: starting from an
orthonormal basis `Q`, repeatedly forms residual sketch `S = X * Ω - Q * (Qᵀ * (X * Ω))` and
expands `Q` via `expandOrthonormalBasis` until `‖X - Q * Qᵀ * X‖_F ≤ ε` or `colQ = |m|`. -/
@[nolint defsWithUnderscore]
noncomputable def adapRangeFinderLoop {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (ε : ℝ) (b : ℕ)
    (Ω_stream : ℕ → ∀ w : ℕ, Matrix n (Fin w) ℝ) :
    (fuel step : ℕ) → {colQ : ℕ} → (hQ : colQ ≤ Fintype.card m) →
    Matrix m (Fin colQ) ℝ → Σ colQ' : ℕ, Matrix m (Fin colQ') ℝ
  | 0, _, colQ, _, Q => ⟨colQ, Q⟩
  | fuel + 1, step, colQ, hQ, Q =>
      let b_step := min b (Fintype.card m - colQ)
      if _hb : 0 < b_step then
        if _hgt : ε < ‖X - Q * Qᵀ * X‖ then
          let hQ' : colQ + b_step ≤ Fintype.card m := by omega
          let Ω := Ω_stream step b_step
          let S := residualSketch X Q Ω
          let Q' := expandOrthonormalBasis Q S hQ'
          adapRangeFinderLoop X ε b Ω_stream fuel (step + 1) hQ' Q'
        else
          ⟨colQ, Q⟩
      else
        ⟨colQ, Q⟩

/-- **Algorithm 2 (`adapRangeFinder`)**:
initializes `Q = thinQRQ (X * Ω_init)` with width `min b |m|` and executes `adapRangeFinderLoop`.
-/
@[nolint defsWithUnderscore]
noncomputable def adapRangeFinder {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (ε : ℝ) (b : ℕ)
    (Ω_init : Matrix n (Fin (min b (Fintype.card m))) ℝ)
    (Ω_stream : ℕ → ∀ w : ℕ, Matrix n (Fin w) ℝ) :
    Σ colQ : ℕ, Matrix m (Fin colQ) ℝ :=
  let Q_init := thinQRQ (X * Ω_init) (Nat.min_le_right _ _)
  adapRangeFinderLoop X ε b Ω_stream (Fintype.card m) 0 (Nat.min_le_right _ _) Q_init

private lemma adapRangeFinderLoop_spec {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) {b : ℕ}
    (Ω_stream : ℕ → ∀ w : ℕ, Matrix n (Fin w) ℝ) :
    ∀ (fuel step colQ : ℕ) (hQ_le : colQ ≤ Fintype.card m)
      (Q : Matrix m (Fin colQ) ℝ),
      Q.IsOrthonormalCols →
      (adapRangeFinderLoop X ε b Ω_stream fuel step hQ_le Q).2.IsOrthonormalCols ∧
      (1 ≤ b → Fintype.card m - colQ ≤ fuel →
        ‖X - (adapRangeFinderLoop X ε b Ω_stream fuel step hQ_le Q).2 *
          (adapRangeFinderLoop X ε b Ω_stream fuel step hQ_le Q).2ᵀ * X‖ ≤ ε) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step colQ hQ_le Q hQ
    let P (res : Σ colQ', Matrix m (Fin colQ') ℝ) : Prop :=
      res.2.IsOrthonormalCols ∧ (1 ≤ b → Fintype.card m - colQ ≤ 0 → ‖X - res.2 * res.2ᵀ * X‖ ≤ ε)
    change P (adapRangeFinderLoop X ε b Ω_stream 0 step hQ_le Q)
    rw [adapRangeFinderLoop]
    refine ⟨hQ, fun _ hfuel ↦ ?_⟩
    rw [mul_transpose_mul_eq_self_of_card_eq hQ (by omega) X, sub_self, norm_zero]
    exact hε
  | succ fuel ih =>
    intro step colQ hQ_le Q hQ
    let P (res : Σ colQ', Matrix m (Fin colQ') ℝ) : Prop :=
      res.2.IsOrthonormalCols ∧
      (1 ≤ b → Fintype.card m - colQ ≤ fuel + 1 → ‖X - res.2 * res.2ᵀ * X‖ ≤ ε)
    change P (adapRangeFinderLoop X ε b Ω_stream (fuel + 1) step hQ_le Q)
    rw [adapRangeFinderLoop]
    dsimp only
    split_ifs with hb hgt
    · have hQ' : colQ + min b (Fintype.card m - colQ) ≤ Fintype.card m := by omega
      have hQ_orth' : (expandOrthonormalBasis Q
          (residualSketch X Q (Ω_stream step (min b (Fintype.card m - colQ))))
          hQ').IsOrthonormalCols :=
        isOrthonormalCols_expandOrthonormalBasis hQ _ hQ'
      have hrec := ih (step + 1) (colQ + min b (Fintype.card m - colQ)) hQ' _ hQ_orth'
      exact ⟨hrec.1, fun hb1 hfuel ↦ hrec.2 hb1 (by omega)⟩
    · exact ⟨hQ, fun _ _ ↦ le_of_not_gt hgt⟩
    · refine ⟨hQ, fun hb1 _ ↦ ?_⟩
      have hcard : colQ = Fintype.card m := by omega
      rw [mul_transpose_mul_eq_self_of_card_eq hQ hcard X, sub_self, norm_zero]
      exact hε

/-- **Column Orthonormality of Algorithm 2**: `adapRangeFinder` returns a matrix with exact
orthonormal columns for all `X`, `ε`, `b`, and `(Ω_init, Ω_stream)`. -/
theorem isOrthonormalCols_adapRangeFinder {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (ε : ℝ) (b : ℕ)
    (Ω_init : Matrix n (Fin (min b (Fintype.card m))) ℝ)
    (Ω_stream : ℕ → ∀ w : ℕ, Matrix n (Fin w) ℝ) :
    (adapRangeFinder X ε b Ω_init Ω_stream).2.IsOrthonormalCols := by
  have aux : ∀ (fuel step colQ : ℕ) (hQ_le : colQ ≤ Fintype.card m) (Q : Matrix m (Fin colQ) ℝ),
      Q.IsOrthonormalCols →
      (adapRangeFinderLoop X ε b Ω_stream fuel step hQ_le Q).2.IsOrthonormalCols := by
    intro fuel
    induction fuel with
    | zero =>
      intro step colQ hQ_le Q hQ
      change (⟨colQ, Q⟩ : Σ colQ', Matrix m (Fin colQ') ℝ).2.IsOrthonormalCols
      exact hQ
    | succ fuel ih =>
      intro step colQ hQ_le Q hQ
      let P (res : Σ colQ', Matrix m (Fin colQ') ℝ) : Prop := res.2.IsOrthonormalCols
      change P (adapRangeFinderLoop X ε b Ω_stream (fuel + 1) step hQ_le Q)
      rw [adapRangeFinderLoop]
      dsimp only
      split_ifs with hb hgt
      · exact ih _ _ _ _ (isOrthonormalCols_expandOrthonormalBasis hQ _ _)
      · exact hQ
      · exact hQ
  exact aux (Fintype.card m) 0 (min b (Fintype.card m)) (Nat.min_le_right _ _) _
    (isOrthonormalCols_thinQRQ _ _)

/-- **Stopping Accuracy Guarantee of Algorithm 2**:
for `1 ≤ b` and `0 ≤ ε`, `adapRangeFinder` outputs `Q` with orthonormal columns satisfying
`‖X - Q * Qᵀ * X‖_F ≤ ε`. -/
theorem frobenius_norm_sub_adapRangeFinder_le {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) {b : ℕ} (hb : 1 ≤ b)
    (Ω_init : Matrix n (Fin (min b (Fintype.card m))) ℝ)
    (Ω_stream : ℕ → ∀ w : ℕ, Matrix n (Fin w) ℝ) :
    let Q := (adapRangeFinder X ε b Ω_init Ω_stream).2
    Q.IsOrthonormalCols ∧ ‖X - Q * Qᵀ * X‖ ≤ ε := by
  have h := adapRangeFinderLoop_spec X hε (b := b) Ω_stream (Fintype.card m) 0
    (min b (Fintype.card m)) (Nat.min_le_right _ _)
    (thinQRQ (X * Ω_init) (Nat.min_le_right _ _)) (isOrthonormalCols_thinQRQ _ _)
  exact ⟨h.1, h.2 hb (Nat.sub_le _ _)⟩

/-- **Intended-domain non-vacuity witness for Algorithm 2 (`adapRangeFinder`)**:
on a nonzero `Fin 3 × Fin 3` matrix with `ε = 1 / 2` and `b = 1`, `adapRangeFinder` returns an
orthonormal basis `Q` with `‖X - Q * Qᵀ * X‖_F ≤ 1 / 2`. -/
theorem exists_adapRangeFinder_witness_fin_three :
    let X : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Ω_init : Matrix (Fin 3) (Fin (min 1 (Fintype.card (Fin 3)))) ℝ :=
      of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Ω_stream : ℕ → ∀ w : ℕ, Matrix (Fin 3) (Fin w) ℝ :=
      fun _ _ ↦ of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Q := (adapRangeFinder X (1 / 2) 1 Ω_init Ω_stream).2
    ‖X‖ ≠ 0 ∧ Q.IsOrthonormalCols ∧ ‖X - Q * Qᵀ * X‖ ≤ 1 / 2 := by
  intro X Ω_init Ω_stream Q
  have h := frobenius_norm_sub_adapRangeFinder_le X (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (le_rfl : 1 ≤ 1) Ω_init Ω_stream
  refine ⟨?_, h.1, h.2⟩
  intro h0
  have hsq : ‖X‖ ^ 2 = 0 := by rw [h0]; norm_num
  have hge : (1 : ℝ) ≤ ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    have : X 0 0 * X 0 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, X i j * X i j :=
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (X 0 j)) (Finset.mem_univ (0 : Fin 3))).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j))
          (Finset.mem_univ (0 : Fin 3)))
    simpa [X] using this
  linarith

end AdaptiveRangeFinderLoop

end Papers.arxiv_2511_03598

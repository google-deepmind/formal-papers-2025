module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.SchoutenDecomposable

import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Unshuffle Factorization and Even-Order Criterion for Generalized `m`-Poisson Structures

Formalization of the unshuffle factorization of the generalized Jacobi identity, the even-order
branch of Proposition 2.1 (`main.tex:224-227`), and the decomposable Plücker and
Lie-derivative identities of Remark 2.3 (`main.tex:247-264`) from Section 2 of
C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
(`arXiv:2510.08307v1`).

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.sum_perm_generalizedPoisson_eq_halfSchouten`
- `Papers.«arxiv-2510.08307».SmoothMultivector.isGeneralizedPoisson_iff_halfSchouten_self_eq_zero`
- `Papers.«arxiv-2510.08307».SmoothMultivector.isGeneralizedPoisson_iff_schoutenBracket_eq_zero`
- `Papers.«arxiv-2510.08307».SmoothMultivector.SatisfiesPluckerCondition`
- `Papers.«arxiv-2510.08307».SmoothMultivector.SatisfiesCoordLieDerivCondition`
- `Papers.«arxiv-2510.08307».SmoothMultivector.SatisfiesPluckerCondition.of_isDecomposable`
- `Papers.«arxiv-2510.08307».SmoothMultivector.lieDeriv_wedgeVectorFields`
- `Papers.«arxiv-2510.08307».SmoothMultivector.SatisfiesCoordLieDerivCondition.of_isDecomposable`

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, Proposition 2.1, Remark 2.3, `main.tex:173-181`,
  `224-264`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

section UnshuffleFactorization

/-- Canonical index cast `Fin (p + 1 + p) → Fin (p + p + 1)`. -/
def rightCastFin {p : ℕ} (x : Fin (p + 1 + p)) : Fin (p + p + 1) :=
  finCongr (by omega : p + 1 + p = p + p + 1) x

/-- Canonical index cast `Fin (p + p + 1) → Fin (p + 1 + p)`. -/
def leftCastFin {p : ℕ} (x : Fin (p + p + 1)) : Fin (p + 1 + p) :=
  finCongr (by omega : p + p + 1 = p + 1 + p) x

@[simp]
lemma rightCastFin_leftCastFin {p : ℕ} (x : Fin (p + p + 1)) :
    rightCastFin (leftCastFin x) = x := by
  ext; rfl

@[simp]
lemma leftCastFin_rightCastFin {p : ℕ} (x : Fin (p + 1 + p)) :
    leftCastFin (rightCastFin x) = x := by
  ext; rfl

/-- The `p`-subset of `Fin (p + p + 1)` formed by the right-block images of a permutation
`σ : Equiv.Perm (Fin (p + 1 + p))`. -/
def permRightSubset {p : ℕ} (σ : Equiv.Perm (Fin (p + 1 + p))) :
    Set.powersetCard (Fin (p + p + 1)) p :=
  ⟨Finset.univ.image (fun j : Fin p ↦ rightCastFin (σ (Fin.natAdd (p + 1) j))), by
    change (Finset.univ.image (fun j : Fin p ↦ rightCastFin (σ (Fin.natAdd (p + 1) j)))).card = p
    have hinj : Function.Injective (fun j : Fin p ↦ rightCastFin (σ (Fin.natAdd (p + 1) j))) :=
      fun j₁ j₂ h ↦ Fin.natAdd_injective p (p + 1)
        (σ.injective ((Function.LeftInverse.injective leftCastFin_rightCastFin) h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩

lemma mem_permRightSubset_iff {p : ℕ} (σ : Equiv.Perm (Fin (p + 1 + p)))
    (x : Fin (p + p + 1)) :
    x ∈ (permRightSubset σ).val ↔
      ∃ j : Fin p, rightCastFin (σ (Fin.natAdd (p + 1) j)) = x := by
  simp [permRightSubset]

/-- Block-diagonal permutation on `Fin (p + 1 + p)` formed from `τ₁ : Perm (Fin (p + 1))`
and `τ₂ : Perm (Fin p)`. -/
def blockPerm {p : ℕ} (τ₁ : Equiv.Perm (Fin (p + 1))) (τ₂ : Equiv.Perm (Fin p)) :
    Equiv.Perm (Fin (p + 1 + p)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ₁ τ₂)

@[simp]
lemma blockPerm_castAdd {p : ℕ} (τ₁ : Equiv.Perm (Fin (p + 1)))
    (τ₂ : Equiv.Perm (Fin p)) (i : Fin (p + 1)) :
    blockPerm τ₁ τ₂ (Fin.castAdd p i) = Fin.castAdd p (τ₁ i) := by
  simp [blockPerm, ← finSumFinEquiv_apply_left]

@[simp]
lemma blockPerm_natAdd {p : ℕ} (τ₁ : Equiv.Perm (Fin (p + 1)))
    (τ₂ : Equiv.Perm (Fin p)) (j : Fin p) :
    blockPerm τ₁ τ₂ (Fin.natAdd (p + 1) j) = Fin.natAdd (p + 1) (τ₂ j) := by
  simp [blockPerm, ← finSumFinEquiv_apply_right]

@[simp]
lemma sign_blockPerm {p : ℕ} (τ₁ : Equiv.Perm (Fin (p + 1)))
    (τ₂ : Equiv.Perm (Fin p)) :
    Equiv.Perm.sign (blockPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  simp [blockPerm]

/-- Equivalence between `Fin k` and the subtype `s.val` induced by an injective map `g`. -/
def injSubtypeEquiv {N k : ℕ} (g : Fin k → Fin N) (hg_inj : Function.Injective g)
    (s : Set.powersetCard (Fin N) k) (hg_mem : ∀ j : Fin k, g j ∈ s.val) :
    Fin k ≃ s.val :=
  Equiv.ofBijective (fun j ↦ ⟨g j, hg_mem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hab ↦ hg_inj (congrArg Subtype.val hab),
       by simp [Fintype.card_coe]⟩)

@[simp]
lemma injSubtypeEquiv_apply {N k : ℕ} (g : Fin k → Fin N) (hg_inj : Function.Injective g)
    (s : Set.powersetCard (Fin N) k) (hg_mem : ∀ j : Fin k, g j ∈ s.val) (j : Fin k) :
    (injSubtypeEquiv g hg_inj s hg_mem j).1 = g j := by rfl

/-- Canonical order-preserving equivalence `Fin k ≃ s.val` for `s : Set.powersetCard (Fin N) k`. -/
def sortedSubtypeEquiv {N k : ℕ} (s : Set.powersetCard (Fin N) k) :
    Fin k ≃ s.val :=
  injSubtypeEquiv (Set.powersetCard.ofFinEmbEquiv.symm s)
    (Set.powersetCard.ofFinEmbEquiv.symm s).injective s
    (fun j ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨j, rfl⟩)

@[simp]
lemma sortedSubtypeEquiv_apply {N k : ℕ} (s : Set.powersetCard (Fin N) k) (j : Fin k) :
    (sortedSubtypeEquiv s j).1 = Set.powersetCard.ofFinEmbEquiv.symm s j := by rfl

lemma sortedSubtypeEquiv_symm_apply {N k : ℕ} (s : Set.powersetCard (Fin N) k)
    (y : s.val) :
    Set.powersetCard.ofFinEmbEquiv.symm s ((sortedSubtypeEquiv s).symm y) = y.1 :=
  congrArg Subtype.val ((sortedSubtypeEquiv s).apply_symm_apply y)

lemma permRightSubset_mem_of_eq {p : ℕ} {σ : Equiv.Perm (Fin (p + 1 + p))}
    {s : Set.powersetCard (Fin (p + p + 1)) p} (hσ : permRightSubset σ = s) (j : Fin p) :
    rightCastFin (σ (Fin.natAdd (p + 1) j)) ∈ s.val := by
  rw [← hσ, mem_permRightSubset_iff]
  exact ⟨j, rfl⟩

lemma permLeftSubset_mem_of_eq {p : ℕ} {σ : Equiv.Perm (Fin (p + 1 + p))}
    {s : Set.powersetCard (Fin (p + p + 1)) p} (hσ : permRightSubset σ = s) (i : Fin (p + 1)) :
    rightCastFin (σ (Fin.castAdd p i)) ∈ (unshuffleCompl s).val := by
  rw [unshuffleCompl_def, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hi ↦ ?_⟩
  rw [← hσ, mem_permRightSubset_iff] at hi
  obtain ⟨j, hj⟩ := hi
  have hij : Fin.natAdd (p + 1) j = Fin.castAdd p i :=
    σ.injective ((finCongr _).injective hj)
  have hval := congrArg Fin.val hij
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  have := i.2
  omega

/-- Bijection between `Equiv.Perm (Fin (p + 1)) × Equiv.Perm (Fin p)` and permutations whose
right-block image is `s`. -/
def permFiberEquiv {p : ℕ} (s : Set.powersetCard (Fin (p + p + 1)) p) :
    Equiv.Perm (Fin (p + 1)) × Equiv.Perm (Fin p) ≃
      {σ : Equiv.Perm (Fin (p + 1 + p)) // permRightSubset σ = s} where
  toFun τ :=
    ⟨(unshufflePerm s) * (blockPerm τ.1 τ.2), by
      apply Subtype.ext
      ext x
      rw [mem_permRightSubset_iff]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_natAdd]
      constructor
      · rintro ⟨j, rfl⟩
        have h1 : (unshufflePerm s (Fin.natAdd (p + 1) (τ.2 j)) : ℕ) =
            (Set.powersetCard.ofFinEmbEquiv.symm s (τ.2 j) : ℕ) := by
          rw [unshufflePerm_apply, Fin.addCases_right]
        have h2 : rightCastFin (unshufflePerm s (Fin.natAdd (p + 1) (τ.2 j))) =
            Set.powersetCard.ofFinEmbEquiv.symm s (τ.2 j) :=
          Fin.ext h1
        rw [h2]
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨τ.2 j, rfl⟩
      · intro hx
        obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
        refine ⟨τ.2.symm j₀, ?_⟩
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change (unshufflePerm s (Fin.natAdd (p + 1) j₀) : ℕ) = (x : ℕ)
        rw [unshufflePerm_apply, Fin.addCases_right, hj₀]⟩
  invFun σ :=
    ((injSubtypeEquiv
      (fun i ↦ rightCastFin (σ.1 (Fin.castAdd p i)))
      ((finCongr _).injective.comp (σ.1.injective.comp (Fin.castAdd_injective (p + 1) p)))
      (unshuffleCompl s) (permLeftSubset_mem_of_eq σ.2)).trans
        (sortedSubtypeEquiv (unshuffleCompl s)).symm,
     (injSubtypeEquiv
      (fun j ↦ rightCastFin (σ.1 (Fin.natAdd (p + 1) j)))
      ((finCongr _).injective.comp (σ.1.injective.comp (Fin.natAdd_injective p (p + 1))))
      s (permRightSubset_mem_of_eq σ.2)).trans
        (sortedSubtypeEquiv s).symm)
  left_inv τ := by
    ext i : 2
    · apply (sortedSubtypeEquiv (unshuffleCompl s)).injective
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      apply Fin.ext
      simp only [injSubtypeEquiv_apply, sortedSubtypeEquiv_apply, Equiv.Perm.coe_mul,
        Function.comp_apply, blockPerm_castAdd]
      change (unshufflePerm s (Fin.castAdd p (τ.1 i)) : ℕ) = _
      rw [unshufflePerm_apply, Fin.addCases_left]
    · apply (sortedSubtypeEquiv s).injective
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      apply Fin.ext
      simp only [injSubtypeEquiv_apply, sortedSubtypeEquiv_apply, Equiv.Perm.coe_mul,
        Function.comp_apply, blockPerm_natAdd]
      change (unshufflePerm s (Fin.natAdd (p + 1) (τ.2 i)) : ℕ) = _
      rw [unshufflePerm_apply, Fin.addCases_right]
  right_inv σ := by
    apply Subtype.ext
    ext y
    cases y using Fin.addCases with
    | left i =>
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_castAdd]
      rw [unshufflePerm_apply, Fin.addCases_left, Equiv.trans_apply, sortedSubtypeEquiv_symm_apply]
      rfl
    | right j =>
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_natAdd]
      rw [unshufflePerm_apply, Fin.addCases_right, Equiv.trans_apply, sortedSubtypeEquiv_symm_apply]
      rfl

private def consOnePerm {p : ℕ} (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv x := by
    cases x using Fin.cases with
    | zero => rfl
    | succ j => simp
  right_inv x := by
    cases x using Fin.cases with
    | zero => rfl
    | succ j => simp

private lemma sign_consOnePerm {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    Equiv.Perm.sign (consOnePerm σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : consOnePerm (1 : Equiv.Perm (Fin p)) = 1 := by
      ext x; cases x using Fin.cases <;> rfl
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    have hcomm : consOnePerm (Equiv.swap x y * f) =
        Equiv.swap x.succ y.succ * consOnePerm f := by
      ext z
      cases z using Fin.cases with
      | zero =>
        simp [consOnePerm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm
          (Fin.succ_ne_zero y).symm]
      | succ j =>
        simp only [consOnePerm, Equiv.coe_fn_mk, Fin.cases_succ, Equiv.Perm.coe_mul,
          Function.comp_apply]
        by_cases hjx : f j = x
        · rw [hjx, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hjy : f j = y
          · rw [hjy, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hjx hjy,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr hjx)
                  (Fin.succ_inj.ne.mpr hjy)]
    rw [hcomm, map_mul, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (Fin.succ_inj.ne.mpr hxy), ih]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Summing the generalized Jacobi summands over `Equiv.Perm (Fin (p + 1 + p))` equals
`(p + 1)! p! • halfSchouten 𝒩 𝒩 f`. -/
theorem sum_perm_generalizedPoisson_eq_halfSchouten {p : ℕ}
    (𝒩 : SmoothMultivector I M (p + 1)) (f : Fin (p + 1 + p) → C^∞⟮I, M; ℝ⟯) :
    (∑ σ : Equiv.Perm (Fin (p + 1 + p)),
      (Equiv.Perm.sign σ : ℝ) •
        𝒩.bracket (Fin.cons
          (𝒩.bracket (fun i : Fin (p + 1) ↦ f (σ (Fin.castAdd p i))))
          (fun j : Fin p ↦ f (σ (Fin.natAdd (p + 1) j))))) =
    (((p + 1).factorial * p.factorial : ℕ) : ℝ) •
      𝒩.halfSchouten 𝒩 (f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) := by
  rw [← Fintype.sum_fiberwise permRightSubset]
  rw [halfSchouten_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp (permFiberEquiv s)]
  have hterm : ∀ τ : Equiv.Perm (Fin (p + 1)) × Equiv.Perm (Fin p),
      (Equiv.Perm.sign ((permFiberEquiv s τ).1) : ℝ) •
        𝒩.bracket (Fin.cons
          (𝒩.bracket (fun i : Fin (p + 1) ↦ f ((permFiberEquiv s τ).1 (Fin.castAdd p i))))
          (fun j : Fin p ↦ f ((permFiberEquiv s τ).1 (Fin.natAdd (p + 1) j)))) =
      halfSchoutenSummand 𝒩 𝒩 (f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) s := by
    rintro ⟨τ₁, τ₂⟩
    have hσ : (permFiberEquiv s (τ₁, τ₂)).1 =
        (unshufflePerm s) * (blockPerm τ₁ τ₂) := by
      simp [permFiberEquiv]
    rw [hσ, map_mul, sign_blockPerm]
    have hleft :
        (fun i : Fin (p + 1) ↦ f (((unshufflePerm s) * (blockPerm τ₁ τ₂)) (Fin.castAdd p i))) =
        ((f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) ∘
          Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) ∘ τ₁ := by
      ext i
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_castAdd]
      congr 2
      apply Fin.ext
      change (unshufflePerm s (Fin.castAdd p (τ₁ i)) : ℕ) =
        (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) (τ₁ i) : ℕ)
      rw [unshufflePerm_apply, Fin.addCases_left]
    have hright :
        (fun j : Fin p ↦ f (((unshufflePerm s) * (blockPerm τ₁ τ₂)) (Fin.natAdd (p + 1) j))) =
        ((f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) ∘
          Set.powersetCard.ofFinEmbEquiv.symm s) ∘ τ₂ := by
      ext j
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_natAdd]
      congr 2
      apply Fin.ext
      change (unshufflePerm s (Fin.natAdd (p + 1) (τ₂ j)) : ℕ) =
        (Set.powersetCard.ofFinEmbEquiv.symm s (τ₂ j) : ℕ)
      rw [unshufflePerm_apply, Fin.addCases_right]
    rw [hleft, hright, 𝒩.bracket_comp_perm _ τ₁]
    set h0 := 𝒩.bracket ((f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) ∘
      Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s))
    set g0 := ((f ∘ finCongr (by omega : p + p + 1 = p + 1 + p)) ∘
      Set.powersetCard.ofFinEmbEquiv.symm s)
    let args : Fin (p + 1) → C^∞⟮I, M; ℝ⟯ := Fin.cons h0 (g0 ∘ τ₂)
    have hupd : Fin.cons ((Equiv.Perm.sign τ₁ : ℝ) • h0) (g0 ∘ τ₂) =
        Function.update args 0 ((Equiv.Perm.sign τ₁ : ℝ) • h0) := by
      ext k
      cases k using Fin.cases with
      | zero => simp [args]
      | succ j => simp [args]
    have hargs0 : Function.update args 0 h0 = args := by
      ext k
      cases k using Fin.cases with
      | zero => simp [args]
      | succ j => simp [args]
    rw [hupd, 𝒩.bracket_update_smul args 0 (Equiv.Perm.sign τ₁ : ℝ) h0, hargs0]
    have hcons : args = (Fin.cons h0 g0) ∘ (consOnePerm τ₂) := by
      ext k
      cases k using Fin.cases with
      | zero => simp [args, consOnePerm]
      | succ j => simp [args, consOnePerm]
    rw [hcons, 𝒩.bracket_comp_perm, sign_consOnePerm, halfSchoutenSummand_def]
    simp only [Units.val_mul, Int.cast_mul, smul_smul]
    congr 1
    have hs1 : ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₁ : ℝ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₁) with h1 | h1 <;> simp [h1]
    have hs2 : ((Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h2 | h2 <;> simp [h2]
    calc
      (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
          ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ)) *
        ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ))
        = (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
            ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₁ : ℝ)) *
            ((Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ)) := by ring
      _ = (Equiv.Perm.sign (unshufflePerm s) : ℝ) := by
        rw [hs1, hs2]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- A smooth `(p + 1)`-multivector field `𝒩` defines a generalized `(p + 1)`-Poisson structure
if and only if `𝒩.halfSchouten 𝒩 = 0`. -/
theorem isGeneralizedPoisson_iff_halfSchouten_self_eq_zero {p : ℕ}
    (𝒩 : SmoothMultivector I M (p + 1)) :
    𝒩.IsGeneralizedPoisson ↔ 𝒩.halfSchouten 𝒩 = 0 := by
  have hfac : (((p + 1).factorial * p.factorial : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  constructor
  · intro hGP
    funext f
    have h := hGP (f ∘ finCongr (by omega : p + 1 + p = p + p + 1))
    rw [sum_perm_generalizedPoisson_eq_halfSchouten] at h
    have hcomp :
        (f ∘ finCongr (by omega : p + 1 + p = p + p + 1)) ∘
          finCongr (by omega : p + p + 1 = p + 1 + p) = f := by
      ext i; rfl
    rw [hcomp] at h
    exact (smul_eq_zero.mp h).resolve_left hfac
  · intro h0 f
    rw [sum_perm_generalizedPoisson_eq_halfSchouten, h0]
    simp

end UnshuffleFactorization

/-! ### Proposition 2.1 even-order characterization and decomposable Plücker / Lie identities -/

section EvenOrderAndDecomposable

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_apply_point {α : Type*} {m : ℕ} (ι : Finset α)
    (P : α → SmoothMultivector I M m) (x : M) :
    (∑ u ∈ ι, P u) x = ∑ u ∈ ι, P u x := by
  classical
  induction ι using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma bracket_sum_finset {α : Type*} {m : ℕ} (ι : Finset α)
    (P : α → SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (∑ u ∈ ι, P u).bracket f = ∑ u ∈ ι, (P u).bracket f := by
  classical
  induction ι using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add, ih]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma contMDiffMap_sum_apply {α : Type*} (ι : Finset α)
    (g : α → C^∞⟮I, M; ℝ⟯) (y : M) :
    (∑ u ∈ ι, g u) y = ∑ u ∈ ι, g u y := by
  classical
  induction ι using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffMap.coe_add, Pi.add_apply, ih]

/-- **Proposition 2.1, even-order case (`main.tex:224-237`)**:
For an even-order multivector field `𝒩 ∈ 𝔛^{p+1}(M)` (`Odd p`), `𝒩` defines a generalized
`(p + 1)`-Poisson structure if and only if `[𝒩, 𝒩]_S = 0`. -/
theorem isGeneralizedPoisson_iff_schoutenBracket_eq_zero {p : ℕ} (hp : Odd p)
    (𝒩 : SmoothMultivector I M (p + 1)) :
    𝒩.IsGeneralizedPoisson ↔ 𝒩.schoutenBracket 𝒩 = 0 := by
  rw [isGeneralizedPoisson_iff_halfSchouten_self_eq_zero]
  have hsign : (-1 : ℝ) ^ (p * p) = -1 := (hp.mul hp).neg_one_pow
  constructor
  · intro h0
    refine ext_of_bracket_eq fun f ↦ ?_
    rw [bracket_schoutenBracket]
    have h0a : 𝒩.halfSchouten 𝒩 f = 0 := congrFun h0 f
    have h0b : 𝒩.halfSchouten 𝒩 (f ∘ finCongr (by omega : p + p + 1 = p + p + 1)) = 0 :=
      congrFun h0 _
    rw [h0a, h0b, neg_zero, smul_zero, add_zero, bracket_zero]
  · intro hSB
    funext f
    have hb := congrArg (fun Q ↦ Q.bracket f) hSB
    rw [bracket_schoutenBracket, bracket_zero, hsign, neg_one_smul] at hb
    have hrefl : (f ∘ finCongr (by omega : p + p + 1 = p + p + 1)) = f := by ext i; rfl
    rw [hrefl] at hb
    ext x
    have hbx := DFunLike.congr_fun hb x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hbx ⊢
    linarith

/-- **Plücker condition `(A)`** (`main.tex:230-231`): `(i(α) 𝒩) ∧ (i(β) 𝒩) = 0` for all covectors
`α, β ∈ T^*_x M` at every point `x : M`. -/
@[expose]
def SatisfiesPluckerCondition {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1)) : Prop :=
  ∀ (x : M) (α β : Dual ℝ (TangentSpace I x)),
    exteriorPower.wedge ℝ (TangentSpace I x) r r
      (interiorCovector α (𝒩 x)) (interiorCovector β (𝒩 x)) = 0

/-- **Coordinate Lie-derivative condition `(B)`** (`main.tex:233-235`): in local chart
coordinates `(x^u)` around every point `x₀ : M`,
`∑_{u=1}^n (i(dx^u) 𝒩) ∧ (L_{∂/∂x^u} 𝒩) = 0` at `x₀`. -/
@[expose]
def SatisfiesCoordLieDerivCondition {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1)) : Prop :=
  ∀ x₀ : M,
    ∃ (X : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (coord : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯),
      (∀ᶠ x in 𝓝 x₀, ∀ u : Fin (Module.finrank ℝ E),
        X u x = (trivializationAt E (TangentSpace I) x₀).localFrame
          (Module.finBasis ℝ E) u x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ (u : Fin (Module.finrank ℝ E)) (v : TangentSpace I x),
        covectorOfFunction (coord u) x v =
          (Module.finBasis ℝ E).coord u (mvfderiv I (extChartAt I x₀) x v)) ∧
      (∑ u : Fin (Module.finrank ℝ E),
        (𝒩.interiorFunction (coord u)).wedge (𝒩.lieDeriv (X u))) x₀ = 0

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Every decomposable multivector field of order `m = r + 1 ≥ 3` (`r ≥ 2`) satisfies the
Plücker condition `(A)` (`main.tex:255-258`). -/
theorem SatisfiesPluckerCondition.of_isDecomposable {r : ℕ} (hr : 2 ≤ r)
    {𝒩 : SmoothMultivector I M (r + 1)} (hdec : 𝒩.IsDecomposable) :
    𝒩.SatisfiesPluckerCondition := by
  obtain ⟨X, rfl⟩ := hdec
  intro x α β
  rw [wedgeVectorFields_apply, interiorCovector_ιMulti, interiorCovector_ιMulti, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul (exteriorPower.wedge ℝ (TangentSpace I x) r r), LinearMap.smul_apply,
    map_smul, smul_eq_zero]
  refine Or.inr ?_
  rw [smul_eq_zero]
  refine Or.inr ?_
  rw [exteriorPower.wedge_ιMulti]
  have hex : ∃ (c : Fin (r + 1)) (a b : Fin r), j.succAbove a = c ∧ k.succAbove b = c := by
    have hlt : ({j, k} : Finset (Fin (r + 1))).card <
        (Finset.univ : Finset (Fin (r + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_insert_le j {k}) (by simp; omega)
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hc.1
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hc.2
    exact ⟨c, a, b, ha, hb⟩
  obtain ⟨c, a, b, ha, hb⟩ := hex
  have hne : Fin.castAdd r a ≠ Fin.natAdd r b := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have heq :
      Fin.append (j.removeNth fun j ↦ (X j) x) (k.removeNth fun j ↦ (X j) x) (Fin.castAdd r a) =
      Fin.append (j.removeNth fun j ↦ (X j) x) (k.removeNth fun j ↦ (X j) x) (Fin.natAdd r b) := by
    rw [Fin.append_left, Fin.append_right]
    simp only [Fin.removeNth, ha, hb]
  exact (exteriorPower.ιMulti ℝ (r + r)).map_eq_zero_of_eq _ heq hne

/-- Lie derivative of a decomposable multivector field `X₀ ∧ ⋯ ∧ X_r`:
`L_V (X₀ ∧ ⋯ ∧ X_r) = ∑_k X₀ ∧ ⋯ ∧ [V, X_k] ∧ ⋯ ∧ X_r`. -/
theorem lieDeriv_wedgeVectorFields {r : ℕ}
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (r + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (wedgeVectorFields X).lieDeriv V =
      ∑ k : Fin (r + 1), wedgeVectorFields (Function.update X k
        ⟨VectorField.mlieBracket I V (X k),
          contMDiff_mlieBracket V.contMDiff (X k).contMDiff⟩) := by
  refine ext_of_bracket_eq fun f ↦ ?_
  ext y
  rw [bracket_lieDeriv, ContMDiffMap.coe_sub, Pi.sub_apply]
  have hdet :
      (wedgeVectorFields X).bracket f =
      (Matrix.of fun i j : Fin (r + 1) ↦ vectorFieldDerivation (X j) (f i)).det := by
    ext x
    rw [bracket_wedgeVectorFields_apply]
    exact (RingHom.map_det (ContMDiffMap.evalRingHom x)
      (Matrix.of fun i j : Fin (r + 1) ↦ vectorFieldDerivation (X j) (f i))).symm
  rw [hdet]
  change ((vectorFieldDerivation V)
    (Matrix.of fun i j : Fin (r + 1) ↦ vectorFieldDerivation (X j) (f i)).det) y - _ = _
  rw [vectorFieldDerivation_det_apply V]
  have hlie_col (k i : Fin (r + 1)) :
      vectorFieldDerivation V (vectorFieldDerivation (X k) (f i)) y =
        vectorFieldDerivation ⟨VectorField.mlieBracket I V (X k),
          contMDiff_mlieBracket V.contMDiff (X k).contMDiff⟩ (f i) y +
        vectorFieldDerivation (X k) (vectorFieldDerivation V (f i)) y := by
    have hlie := Derivation.vectorField_lie (I := I) (vectorFieldDerivation V)
      (vectorFieldDerivation (X k)) y
    have hV : (vectorFieldDerivation V).vectorField = ⇑V :=
      funext V.vectorField_vectorFieldDerivation
    have hXk : (vectorFieldDerivation (X k)).vectorField = ⇑(X k) :=
      funext (X k).vectorField_vectorFieldDerivation
    rw [hV, hXk] at hlie
    have h1 :
        vectorFieldDerivation ⟨VectorField.mlieBracket I V (X k),
          contMDiff_mlieBracket V.contMDiff (X k).contMDiff⟩ (f i) y =
        vectorFieldDerivation V (vectorFieldDerivation (X k) (f i)) y -
        vectorFieldDerivation (X k) (vectorFieldDerivation V (f i)) y := by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
      change mvfderiv I (f i) y (mlieBracket I (⇑V) (⇑(X k)) y) = _
      rw [← hlie, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
        ContMDiffMap.coe_sub, Pi.sub_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply]
    linarith
  have hsplit :
      (∑ k : Fin (r + 1), ∑ i : Fin (r + 1),
        (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)) *
          vectorFieldDerivation V (vectorFieldDerivation (X k) (f i)) y *
          (Matrix.of fun r_1 c : Fin r ↦
            vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1))).det y) =
      (∑ k : Fin (r + 1), ∑ i : Fin (r + 1),
        (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)) *
          vectorFieldDerivation ⟨VectorField.mlieBracket I V (X k),
            contMDiff_mlieBracket V.contMDiff (X k).contMDiff⟩ (f i) y *
          (Matrix.of fun r_1 c : Fin r ↦
            vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1))).det y) +
      (∑ i : Fin (r + 1), ∑ k : Fin (r + 1),
        (-1 : ℝ) ^ ((i : ℕ) + (k : ℕ)) *
          vectorFieldDerivation (X k) (vectorFieldDerivation V (f i)) y *
          (Matrix.of fun r_1 c : Fin r ↦
            vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1))).det y) := by
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlie_col k i, Nat.add_comm (i : ℕ) (k : ℕ)]
    ring
  rw [hsplit, bracket_sum_finset, contMDiffMap_sum_apply Finset.univ,
    contMDiffMap_sum_apply Finset.univ, sub_eq_iff_eq_add]
  congr 1
  · refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    rw [bracket_wedgeVectorFields_apply, Matrix.det_succ_column _ k]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    have hdet_sub :
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1))).det y =
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1)) y).det :=
      RingHom.map_det (ContMDiffMap.evalRingHom y)
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1)))
    rw [hdet_sub]
    simp only [Matrix.submatrix, Matrix.of_apply, Function.update_self, mul_assoc,
      Nat.add_comm (i : ℕ) (k : ℕ)]
    congr 1
    congr 1
    congr 1
    ext a b
    simp
  · refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    rw [bracket_wedgeVectorFields_apply, Matrix.det_succ_row _ i]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    have hdet_sub :
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1))).det y =
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1)) y).det :=
      RingHom.map_det (ContMDiffMap.evalRingHom y)
        (Matrix.of fun r_1 c : Fin r ↦
          vectorFieldDerivation (X (k.succAbove c)) (f (i.succAbove r_1)))
    rw [hdet_sub]
    simp only [Matrix.submatrix, Matrix.of_apply, Function.update_self, mul_assoc]
    congr 1
    congr 1
    congr 1
    ext a b
    simp

/-- Every decomposable multivector field of order `m = r + 1 ≥ 3` (`r ≥ 2`) satisfies the
coordinate Lie-derivative condition `(B)` (`main.tex:260-263`). -/
theorem SatisfiesCoordLieDerivCondition.of_isDecomposable {r : ℕ} (hr : 2 ≤ r)
    {𝒩 : SmoothMultivector I M (r + 1)} (hdec : 𝒩.IsDecomposable) :
    𝒩.SatisfiesCoordLieDerivCondition := by
  obtain ⟨X, rfl⟩ := hdec
  intro x₀
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
  let Vsec (u : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨V u, hV_smooth u⟩
  let coord (u : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨((b.coord u).toContinuousLinearMap) ∘ F,
      ((b.coord u).toContinuousLinearMap).contMDiff.comp F.contMDiff⟩
  refine ⟨Vsec, coord, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hV_eq] with x hx u
    exact hx u
  · filter_upwards [hF.eventuallyEq_nhds] with x hx u v
    have hFd : MDiffAt F x := F.contMDiff.mdifferentiable (by simp) x
    have hc : mvfderiv I (((b.coord u).toContinuousLinearMap) ∘ F) x v =
        b.coord u (mvfderiv I (extChartAt I x₀) x v) := by
      rw [← hx.mvfderiv_eq,
        mvfderiv_comp x ((b.coord u).toContinuousLinearMap).mdifferentiableAt hFd,
        ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
        ((b.coord u).toContinuousLinearMap).fderiv, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', mvfderiv_apply_eq_mfderiv_apply,
        ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
    exact hc
  · rw [sum_apply_point]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [wedge_apply, interiorFunction_wedgeVectorFields, lieDeriv_wedgeVectorFields,
      sum_apply_point, sum_apply_point,
      map_sum (exteriorPower.wedge ℝ (TangentSpace I x₀) r (r + 1)), LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change ((exteriorPower.wedge ℝ (TangentSpace I x₀) r (r + 1))
      (((((-1 : ℝ) ^ (j : ℕ)) • vectorFieldDerivation (X j) (coord u)) •
        wedgeVectorFields (j.removeNth X)) x₀)) _ = 0
    rw [coe_smul_smooth, map_smul (exteriorPower.wedge ℝ (TangentSpace I x₀) r (r + 1)),
      LinearMap.smul_apply, smul_eq_zero]
    refine Or.inr ?_
    rw [wedgeVectorFields_apply, wedgeVectorFields_apply, exteriorPower.wedge_ιMulti]
    have hex : ∃ (c : Fin (r + 1)) (a : Fin r), c ≠ k ∧ j.succAbove a = c := by
      have hlt : ({j, k} : Finset (Fin (r + 1))).card <
          (Finset.univ : Finset (Fin (r + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_insert_le j {k}) (by simp; omega)
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hc.1
      exact ⟨c, a, hc.2, ha⟩
    obtain ⟨c, a, hck, ha⟩ := hex
    have hne : Fin.castAdd (r + 1) a ≠ Fin.natAdd r c := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    have heq :
        Fin.append (fun p ↦ X (j.succAbove p) x₀)
          (fun q ↦ Function.update X k
            ⟨VectorField.mlieBracket I (Vsec u) (X k),
              contMDiff_mlieBracket (Vsec u).contMDiff (X k).contMDiff⟩ q x₀)
          (Fin.castAdd (r + 1) a) =
        Fin.append (fun p ↦ X (j.succAbove p) x₀)
          (fun q ↦ Function.update X k
            ⟨VectorField.mlieBracket I (Vsec u) (X k),
              contMDiff_mlieBracket (Vsec u).contMDiff (X k).contMDiff⟩ q x₀)
          (Fin.natAdd r c) := by
      simp [ha, Function.update_of_ne hck]
    exact (exteriorPower.ιMulti ℝ (r + (r + 1))).map_eq_zero_of_eq _ heq hne

end EvenOrderAndDecomposable

end SmoothMultivector

end

end Papers.arxiv_2510_08307

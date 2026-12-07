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

public import Papers.arxiv_2510_08307.SchoutenBilinearity

/-!
# Schouten–Nijenhuis Bracket of Decomposable Multivector Fields

Formalization of the decomposable wedge expansion formula (Section 2,
`main.tex:207-212`, `248-253`) for C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and
Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`):

1. **Decomposable wedge Schouten formula (`main.tex:207-212`)**:
   `[X₀ ∧ ⋯ ∧ Xₚ, Y₀ ∧ ⋯ ∧ Y_q]_S =`
   `∑_{a, b} (-1)^{a+b} [X_a, Y_b] ∧ X₀ ∧ ⋯ ∧ X̂_a ∧ ⋯ ∧ Xₚ ∧ Y₀ ∧ ⋯ ∧ Ŷ_b ∧ ⋯ ∧ Y_q`.
2. **Self-bracket of decomposable multivector fields (Remark 2.3, `main.tex:248-253`)**:
   `[X₀ ∧ ⋯ ∧ X_{m-1}, X₀ ∧ ⋯ ∧ X_{m-1}]_S = 0` for `m ≠ 2`, and vanishing of
   `[X₀ ∧ ⋯ ∧ Xₚ, Y₀ ∧ ⋯ ∧ Y_q]_S` whenever `[X_a, Y_b] = 0` for all `a, b`.

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_wedgeVectorFields`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_self_eq_zero_of_wedgeVectorFields`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_wedgeVectorFields_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:207-212`; Remark 2.3,
  `main.tex:248-253`).

## Formalization notes

None.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

/-! ### Decomposable wedge Schouten–Nijenhuis formula (`main.tex:207-212`) -/

section DecomposableWedge

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def insertSubset {p q : ℕ} (i : Fin (p + q + 1))
    (s₀ : Set.powersetCard (Fin (p + q)) q) :
    Set.powersetCard (Fin (p + q + 1)) q :=
  ⟨Finset.image i.succAbove s₀.val, by
    change (Finset.image i.succAbove s₀.val).card = q
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.succAbove_right_injective h),
      s₀.prop]⟩

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma mem_unshuffleCompl_insertSubset {p q : ℕ} (i : Fin (p + q + 1))
    (s₀ : Set.powersetCard (Fin (p + q)) q) :
    i ∈ (unshuffleCompl (insertSubset i s₀)).val := by
  rw [unshuffleCompl_def, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [insertSubset, Finset.mem_image, not_exists, not_and]
  intro r _ h; exact Fin.succAbove_ne i r h

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def insertComplIdx {p q : ℕ} (i : Fin (p + q + 1))
    (s₀ : Set.powersetCard (Fin (p + q)) q) : Fin (p + 1) :=
  Classical.choose
    ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl (insertSubset i s₀)) i).mpr (mem_unshuffleCompl_insertSubset i s₀))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma ofFinEmbEquiv_symm_insertComplIdx {p q : ℕ} (i : Fin (p + q + 1))
    (s₀ : Set.powersetCard (Fin (p + q)) q) :
    Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl (insertSubset i s₀))
      (insertComplIdx i s₀) = i :=
  Classical.choose_spec
    ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl (insertSubset i s₀)) i).mpr (mem_unshuffleCompl_insertSubset i s₀))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def removeComplIdx {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q)
    (l : Fin (p + 1)) : Set.powersetCard (Fin (p + q)) q :=
  ⟨Finset.univ.filter (fun r : Fin (p + q) ↦
      (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l).succAbove r ∈
        s.val), by
    change (Finset.univ.filter (fun r : Fin (p + q) ↦
      (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l).succAbove r ∈
        s.val)).card = q
    have hbi :
        Finset.image
          (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l).succAbove
          (Finset.univ.filter (fun r : Fin (p + q) ↦
            (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l).succAbove r ∈
              s.val)) =
        s.val := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hy
        have hnot_uc : y ∉ (unshuffleCompl s).val :=
          fun h ↦ (Finset.mem_sdiff.mp h).2 hy
        have hne : y ≠ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l :=
          fun h ↦ hnot_uc ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (unshuffleCompl s) y).mp ⟨l, h.symm⟩)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r, hy, rfl⟩
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.succAbove_right_injective h),
      s.prop] at hcard
    exact hcard⟩

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private def unshufflePairEquiv (p q : ℕ) :
    Set.powersetCard (Fin (p + q + 1)) q × Fin (p + 1) ≃
    Fin (p + q + 1) × Set.powersetCard (Fin (p + q)) q where
  toFun := fun ⟨s, l⟩ ↦
    ⟨Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l, removeComplIdx s l⟩
  invFun := fun ⟨i, s₀⟩ ↦ ⟨insertSubset i s₀, insertComplIdx i s₀⟩
  left_inv := by
    rintro ⟨s, l⟩
    dsimp only
    have hs_eq :
        insertSubset (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l)
          (removeComplIdx s l) = s := by
      apply Subtype.ext
      ext y
      simp only [insertSubset, removeComplIdx, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hy
        have hnot_uc : y ∉ (unshuffleCompl s).val :=
          fun h ↦ (Finset.mem_sdiff.mp h).2 hy
        have hne : y ≠ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l :=
          fun h ↦ hnot_uc ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (unshuffleCompl s) y).mp ⟨l, h.symm⟩)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r, hy, rfl⟩
    refine Prod.ext hs_eq ?_
    have hch := ofFinEmbEquiv_symm_insertComplIdx
      (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l)
      (removeComplIdx s l)
    have hch' :
        Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
          (insertComplIdx
            (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l)
            (removeComplIdx s l)) =
        Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l := by
      convert hch using 2
      exact congrArg (fun t ↦ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t)) hs_eq.symm
    exact (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)).injective hch'
  right_inv := by
    rintro ⟨i, s₀⟩
    dsimp only
    have hi_eq := ofFinEmbEquiv_symm_insertComplIdx i s₀
    refine Prod.ext hi_eq ?_
    apply Subtype.ext
    ext r
    simp only [removeComplIdx, insertSubset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine ⟨fun ⟨r', hr', h⟩ ↦ ?_, fun hr ↦ ⟨r, hr, ?_⟩⟩
    · have h' : i.succAbove r' = i.succAbove r := by
        calc
          i.succAbove r' =
              (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl (insertSubset i s₀))
                (insertComplIdx i s₀)).succAbove r := h
          _ = i.succAbove r := by rw [hi_eq]
      exact (Fin.succAbove_right_injective h') ▸ hr'
    · change i.succAbove r =
        (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl (insertSubset i s₀))
          (insertComplIdx i s₀)).succAbove r
      rw [hi_eq]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma strictMono_eq_of_image_eq' {k N : ℕ} (f g : Fin k → Fin N)
    (hf : StrictMono f) (hg : StrictMono g) (himg : Set.range f = Set.range g) :
    f = g := by
  funext i
  have hlt_card : ∀ (h : Fin k → Fin N), StrictMono h → ∀ i : Fin k,
      (Finset.univ.filter fun j : Fin k ↦ h j < h i).card = i.1 := by
    intro h hh i
    have heq : (Finset.univ.filter fun j : Fin k ↦ h j < h i) = Finset.Iio i := by
      ext j; simp [hh.lt_iff_lt]
    rw [heq, Fin.card_Iio]
  have hex_g : ∀ x : Fin k, ∃ y : Fin k, g y = f x := fun x ↦ by
    rw [← Set.mem_range, ← himg]
    exact Set.mem_range_self x
  obtain ⟨j, hj⟩ := hex_g i
  have hcard_f := hlt_card f hf i
  have hcard_g := hlt_card g hg j
  have hbij : (Finset.univ.filter fun a : Fin k ↦ f a < f i).card =
      (Finset.univ.filter fun b : Fin k ↦ g b < g j).card := by
    rw [← hj]
    refine Finset.card_bij (fun a _ ↦ Classical.choose (hex_g a))
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Classical.choose_spec (hex_g a)]
      exact ha
    · have h1 := Classical.choose_spec (hex_g a₁)
      have h2 := Classical.choose_spec (hex_g a₂)
      exact hf.injective (h1.symm.trans ((congrArg g h).trans h2))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨a, ha⟩ : ∃ a : Fin k, f a = g b := by
        rw [← Set.mem_range, himg]
        exact Set.mem_range_self b
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ha]
        exact hb
      · apply hg.injective
        exact (Classical.choose_spec (hex_g a)).trans ha
  rw [hcard_f, hcard_g] at hbij
  rw [← hj]
  exact congrArg g (Fin.ext hbij.symm)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma sign_cases_succAbove {n : ℕ} (j : Fin (n + 1))
    (hbij : Function.Bijective (Fin.cases j j.succAbove)) :
    Equiv.Perm.sign (Equiv.ofBijective (Fin.cases j j.succAbove) hbij) = (-1 : ℤˣ) ^ (j : ℕ) := by
  let σ_j := Equiv.ofBijective (Fin.cases j j.succAbove) hbij
  let B := Pi.basisFun ℝ (Fin (n + 1))
  have h := (exteriorPower.ιMulti ℝ (n + 1)).map_perm B σ_j
  have hdet := congrArg (multivectorEval (n + 1) · B.dualBasis) h
  rw [multivectorEval_ιMulti] at hdet
  have hcomp : ⇑B ∘ ⇑σ_j = Fin.cons (B j) (j.removeNth ⇑B) := by
    ext i; cases i using Fin.cases <;> rfl
  rw [hcomp] at hdet
  have hrhs :
      multivectorEval (n + 1)
        ((Equiv.Perm.sign σ_j) • exteriorPower.ιMulti ℝ (n + 1) B)
        B.dualBasis =
      (Equiv.Perm.sign σ_j : ℝ) := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, multivectorEval_smul, multivectorEval_ιMulti]
    have h1 : (Matrix.of fun r c : Fin (n + 1) ↦ B.dualBasis r (B c)) = 1 := by
      ext r c; simp [B, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    rw [h1, Matrix.det_one, mul_one]
  rw [hrhs] at hdet
  have hlhs :
      (Matrix.of fun r c : Fin (n + 1) ↦
        B.dualBasis r ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)).det =
      (-1 : ℝ) ^ (j : ℕ) := by
    rw [Matrix.det_succ_column_zero]
    have hcol0 : ∀ r : Fin (n + 1),
        (Matrix.of fun r c : Fin (n + 1) ↦
          B.dualBasis r
            ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)) r 0 =
        if r = j then 1 else 0 := by
      intro r; simp [B, Matrix.of_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    simp_rw [hcol0]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsub :
        (Matrix.of fun r c : Fin (n + 1) ↦
          B.dualBasis r
            ((Fin.cons (B j) (j.removeNth ⇑B) : Fin (n + 1) → Fin (n + 1) → ℝ) c)).submatrix
          j.succAbove Fin.succ = 1 := by
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.removeNth,
        Module.Basis.dualBasis_apply_self, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : j.succAbove c ≠ j.succAbove r :=
          fun h ↦ hrc (j.succAbove_right_injective h.symm)
        simp [hrc, hne]
    rw [hsub, Matrix.det_one, mul_one]
  rw [hlhs] at hdet
  have hunit :
      (((Equiv.Perm.sign σ_j : ℤ) : ℝ)) =
      ((((-1 : ℤˣ) ^ (j : ℕ) : ℤˣ) : ℤ) : ℝ) := by
    push_cast; exact hdet.symm
  exact Units.ext (Int.cast_injective hunit)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma halfSchouten_wedgeVectorFields_term {p q : ℕ}
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) (x : M)
    (s : Set.powersetCard (Fin (p + q + 1)) q) (l : Fin (p + 1)) :
    let p_is := unshufflePairEquiv p q ⟨s, l⟩
    let i := p_is.1
    let s₀ := p_is.2
    (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
      ∑ b : Fin (q + 1), (-1 : ℝ) ^ (b : ℕ) *
        (∑ a : Fin (p + 1),
          (-1 : ℝ) ^ ((a : ℕ) + (l : ℕ)) *
            vectorFieldDerivation (Y b)
              (vectorFieldDerivation (X a)
                (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l))) x *
            (Matrix.of fun r c : Fin p ↦
              vectorFieldDerivation (X (a.succAbove c))
                (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
                  (l.succAbove r)))).det x) *
        (Matrix.of fun r c : Fin q ↦
          vectorFieldDerivation (Y (b.succAbove r))
            (f (Set.powersetCard.ofFinEmbEquiv.symm s c))).det x =
    ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
      (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
        ((-1 : ℝ) ^ (i : ℕ) *
          vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
          ((Equiv.Perm.sign (permOfCard s₀) : ℝ) *
            (Matrix.of fun k r : Fin p ↦
              vectorFieldDerivation (a.removeNth X k)
                (f (i.succAbove
                  (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
            (Matrix.of fun l' c : Fin q ↦
              vectorFieldDerivation (b.removeNth Y l')
                (f (i.succAbove
                  (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x)) := by
  set i := Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l
  let s₀ : Set.powersetCard (Fin (p + q)) q := removeComplIdx s l
  have hcols_s :
      ∀ c : Fin q,
        Set.powersetCard.ofFinEmbEquiv.symm s c =
        i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c) := by
    have himg_eq :
        Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) =
        Set.range (i.succAbove ∘ Set.powersetCard.ofFinEmbEquiv.symm s₀) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, rfl⟩
        have hmem : Set.powersetCard.ofFinEmbEquiv.symm s c ∈ s.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨c, rfl⟩
        have hi_uc : i ∈ (unshuffleCompl s).val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (unshuffleCompl s) _).mp ⟨l, rfl⟩
        have hne : Set.powersetCard.ofFinEmbEquiv.symm s c ≠ i :=
          fun h ↦ (Finset.mem_sdiff.mp hi_uc).2 (h ▸ hmem)
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
        have hr_s0 : r ∈ s₀.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hmem⟩
        obtain ⟨c', hc'⟩ :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ r).mpr hr_s0
        exact ⟨c', by rw [hc', hr]⟩
      · rintro ⟨c', rfl⟩
        have hr_s0 : Set.powersetCard.ofFinEmbEquiv.symm s₀ c' ∈ s₀.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ _).mp ⟨c', rfl⟩
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr
          (Finset.mem_filter.mp hr_s0).2
    exact congrFun (strictMono_eq_of_image_eq' _ _
      (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
      ((Fin.strictMono_succAbove i).comp (Set.powersetCard.ofFinEmbEquiv.symm s₀).strictMono)
      himg_eq)
  have hcols_uc :
      ∀ r : Fin p,
        Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) (l.succAbove r) =
        i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r) := by
    have himg_eq :
        Set.range (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) ∘ l.succAbove) =
        Set.range (i.succAbove ∘ Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀)) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        have hmem_uc := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl s) _).mp ⟨l.succAbove r, rfl⟩
        have hnot_s : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
            (l.succAbove r) ∉ s.val := (Finset.mem_sdiff.mp hmem_uc).2
        have hne : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
            (l.succAbove r) ≠ i :=
          fun h ↦ (Fin.succAbove_ne l r)
            ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)).injective h)
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne
        have hr'_uc0 : r' ∈ (complCard s₀).val := by
          change r' ∈ Finset.univ \ s₀.val
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hmem ↦ hnot_s ?_⟩
          have hmem' := (Finset.mem_filter.mp hmem).2
          rwa [hr'] at hmem'
        obtain ⟨c', hc'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (complCard s₀) r').mpr hr'_uc0
        exact ⟨c', by rw [hc', hr']⟩
      · rintro ⟨c', rfl⟩
        have hr_uc0 := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (complCard s₀) _).mp ⟨c', rfl⟩
        have hnot_s0 : Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) c' ∉ s₀.val :=
          (Finset.mem_sdiff.mp hr_uc0).2
        have hnot_s : i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) c') ∉
            s.val :=
          fun hmem ↦ hnot_s0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hmem_uc : i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) c') ∈
            (unshuffleCompl s).val :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_s⟩
        obtain ⟨r₀, hr₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl s) _).mpr hmem_uc
        have hr₀_ne : r₀ ≠ l :=
          fun h ↦ (Fin.succAbove_ne i _) (hr₀.symm.trans (h ▸ rfl))
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hr₀_ne
        exact ⟨r, by rw [hr, hr₀]⟩
    exact congrFun (strictMono_eq_of_image_eq' _ _
      ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)).strictMono.comp
        (Fin.strictMono_succAbove l))
      ((Fin.strictMono_succAbove i).comp
        (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀)).strictMono)
      himg_eq)
  have hbij_l : Function.Bijective (Fin.cases l l.succAbove) :=
    ⟨fun a b h ↦ by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h (Fin.succAbove_ne l j).symm
      | succ r =>
        cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne l r)
        | succ j => exact congrArg Fin.succ (Fin.succAbove_right_injective h),
     fun x ↦ by
      by_cases hxl : x = l
      · exact ⟨0, hxl.symm⟩
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hxl
        exact ⟨r.succ, hr⟩⟩
  have hbij_i : Function.Bijective (Fin.cases i i.succAbove) :=
    ⟨fun a b h ↦ by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h (Fin.succAbove_ne i j).symm
      | succ r =>
        cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne i r)
        | succ j => exact congrArg Fin.succ (Fin.succAbove_right_injective h),
     fun x ↦ by
      by_cases hxi : x = i
      · exact ⟨0, hxi.symm⟩
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hxi
        exact ⟨r.succ, hr⟩⟩
  let π_l : Equiv.Perm (Fin (p + 1)) := Equiv.ofBijective (Fin.cases l l.succAbove) hbij_l
  let π_i : Equiv.Perm (Fin (p + q + 1)) := Equiv.ofBijective (Fin.cases i i.succAbove) hbij_i
  let c_pq : Fin ((p + 1) + q) ≃ Fin (p + q + 1) :=
    finCongr (by omega : (p + 1) + q = p + q + 1)
  let eR : Fin 1 ⊕ Fin (p + q) ≃ Fin (p + q + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (p + q) = p + q + 1))
  have heR_inl (z0 : Fin 1) : eR (Sum.inl z0) =
      finCongr (by omega : 1 + (p + q) = p + q + 1) (Fin.castAdd (p + q) z0) := by
    apply Fin.ext; simp [eR]
  have heR_inr (r : Fin (p + q)) : eR (Sum.inr r) =
      finCongr (by omega : 1 + (p + q) = p + q + 1) (Fin.natAdd 1 r) := by
    apply Fin.ext; simp [eR]
  have hperm_s :
      (unshufflePerm s) *
        (finSumFinEquiv.permCongr (π_l.sumCongr (Equiv.refl (Fin q)))) =
      c_pq.symm.permCongr
        (π_i *
          (eR.permCongr ((Equiv.refl (Fin 1)).sumCongr (permOfCard s₀)))) := by
    ext z
    dsimp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
    cases z using Fin.addCases with
    | left a =>
      cases a using Fin.cases with
      | zero =>
        have hfl0 : finSumFinEquiv (Sum.inl (0 : Fin (p + 1))) = Fin.castAdd q 0 := rfl
        have hflL : finSumFinEquiv (Sum.inl (π_l 0)) = Fin.castAdd q (π_l 0) := rfl
        have hL0 :
            finSumFinEquiv
              ((π_l.sumCongr (Equiv.refl (Fin q))) (finSumFinEquiv.symm (Fin.castAdd q 0))) =
            Fin.castAdd q l := by
          rw [← hfl0, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, hflL]
          rfl
        have hR0 :
            eR (((Equiv.refl (Fin 1)).sumCongr (permOfCard s₀))
              (eR.symm (c_pq (Fin.castAdd q 0)))) =
            finCongr (by omega : 1 + (p + q) = p + q + 1) (Fin.castAdd (p + q) 0) := by
          have h0eq : c_pq (Fin.castAdd q (0 : Fin (p + 1))) = eR (Sum.inl 0) := by
            rw [heR_inl]
            apply Fin.ext; simp [c_pq]
          rw [h0eq, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, heR_inl]
          rfl
        rw [hL0, hR0]
        rw [unshufflePerm_apply s (Fin.castAdd q l), Fin.addCases_left]
        simp only [c_pq, finCongr_symm, finCongr_apply, Fin.val_cast]
        change (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l : ℕ) = (π_i 0 : ℕ)
        rfl
      | succ r =>
        have hflr : finSumFinEquiv (Sum.inl r.succ) = Fin.castAdd q r.succ := rfl
        have hflLr : finSumFinEquiv (Sum.inl (π_l r.succ)) = Fin.castAdd q (π_l r.succ) := rfl
        have hLr :
            finSumFinEquiv
              ((π_l.sumCongr (Equiv.refl (Fin q)))
                (finSumFinEquiv.symm (Fin.castAdd q r.succ))) =
            Fin.castAdd q (l.succAbove r) := by
          rw [← hflr, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, hflLr]
          rfl
        have hRr :
            eR (((Equiv.refl (Fin 1)).sumCongr (permOfCard s₀))
              (eR.symm (c_pq (Fin.castAdd q r.succ)))) =
            eR (Sum.inr ((permOfCard s₀) (Fin.castAdd q r))) := by
          have hreq : c_pq (Fin.castAdd q r.succ) = eR (Sum.inr (Fin.castAdd q r)) := by
            rw [heR_inr]
            apply Fin.ext; simp [c_pq]
          rw [hreq, Equiv.symm_apply_apply]
          rfl
        rw [hLr, hRr, heR_inr]
        rw [unshufflePerm_apply s (Fin.castAdd q (l.succAbove r)), Fin.addCases_left]
        simp only [c_pq, finCongr_symm, finCongr_apply, Fin.val_cast]
        have hsuc_r :
            Fin.cast (by omega : 1 + (p + q) = p + q + 1)
              (Fin.natAdd 1 ((permOfCard s₀) (Fin.castAdd q r))) =
            ((permOfCard s₀) (Fin.castAdd q r)).succ :=
          Fin.ext (by simp)
        rw [hsuc_r]
        change (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) (l.succAbove r) : ℕ) =
          (i.succAbove (permOfCard s₀ (Fin.castAdd q r)) : ℕ)
        have hp_r : permOfCard s₀ (Fin.castAdd q r) =
            Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r := by
          apply Fin.ext
          rw [permOfCard_apply, Fin.addCases_left]
        rw [hp_r]
        exact congrArg Fin.val (hcols_uc r)
    | right c =>
      have hfrc : finSumFinEquiv (Sum.inr c) = Fin.natAdd (p + 1) c := rfl
      have hLc :
          finSumFinEquiv
            ((π_l.sumCongr (Equiv.refl (Fin q)))
              (finSumFinEquiv.symm (Fin.natAdd (p + 1) c))) =
          Fin.natAdd (p + 1) c := by
        rw [← hfrc, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.refl_apply, hfrc]
      have hRc :
          eR (((Equiv.refl (Fin 1)).sumCongr (permOfCard s₀))
            (eR.symm (c_pq (Fin.natAdd (p + 1) c)))) =
          eR (Sum.inr ((permOfCard s₀) (Fin.natAdd p c))) := by
        have hceq : c_pq (Fin.natAdd (p + 1) c) = eR (Sum.inr (Fin.natAdd p c)) := by
          rw [heR_inr]
          apply Fin.ext; simp [c_pq]; omega
        rw [hceq, Equiv.symm_apply_apply]
        rfl
      rw [hLc, hRc, heR_inr]
      rw [unshufflePerm_apply s (Fin.natAdd (p + 1) c), Fin.addCases_right]
      simp only [c_pq, finCongr_symm, finCongr_apply, Fin.val_cast]
      have hsuc_c :
          Fin.cast (by omega : 1 + (p + q) = p + q + 1)
            (Fin.natAdd 1 ((permOfCard s₀) (Fin.natAdd p c))) =
          ((permOfCard s₀) (Fin.natAdd p c)).succ :=
        Fin.ext (by simp)
      rw [hsuc_c]
      change (Set.powersetCard.ofFinEmbEquiv.symm s c : ℕ) =
        (i.succAbove (permOfCard s₀ (Fin.natAdd p c)) : ℕ)
      have hp_c : permOfCard s₀ (Fin.natAdd p c) =
          Set.powersetCard.ofFinEmbEquiv.symm s₀ c := by
        apply Fin.ext
        rw [permOfCard_apply, Fin.addCases_right]
      rw [hp_c]
      exact congrArg Fin.val (hcols_s c)
  have hsign_s := congrArg Equiv.Perm.sign hperm_s
  simp only [map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_refl, mul_one, one_mul] at hsign_s
  rw [sign_cases_succAbove l hbij_l, sign_cases_succAbove i hbij_i] at hsign_s
  have hsign_real :
      (Equiv.Perm.sign (unshufflePerm s) : ℝ) * ((-1 : ℝ) ^ (l : ℕ)) =
      ((-1 : ℝ) ^ (i : ℕ)) * (Equiv.Perm.sign (permOfCard s₀) : ℝ) := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) hsign_s
    push_cast at h
    exact h
  have hl_sq : ((-1 : ℝ) ^ (l : ℕ)) * ((-1 : ℝ) ^ (l : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign_s' :
      (Equiv.Perm.sign (unshufflePerm s) : ℝ) =
      ((-1 : ℝ) ^ (i : ℕ)) * (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
        ((-1 : ℝ) ^ (l : ℕ)) := by
    calc
      (Equiv.Perm.sign (unshufflePerm s) : ℝ)
        = (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
            (((-1 : ℝ) ^ (l : ℕ)) * ((-1 : ℝ) ^ (l : ℕ))) := by
            rw [hl_sq, mul_one]
      _ = ((Equiv.Perm.sign (unshufflePerm s) : ℝ) * ((-1 : ℝ) ^ (l : ℕ))) *
            ((-1 : ℝ) ^ (l : ℕ)) := by ring
      _ = ((-1 : ℝ) ^ (i : ℕ)) * (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
            ((-1 : ℝ) ^ (l : ℕ)) := by
            rw [hsign_real]
  simp_rw [hcols_s, hcols_uc, hsign_s']
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmat_eq :
      (Matrix.of fun r c : Fin q ↦
        vectorFieldDerivation (Y (b.succAbove r))
          (f (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x =
      (Matrix.of fun l' c : Fin q ↦
        vectorFieldDerivation (b.removeNth Y l')
          (f (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x := rfl
  have hmat_eq_p :
      (Matrix.of fun r c : Fin p ↦
        vectorFieldDerivation (X (a.succAbove c))
          (f (i.succAbove
            (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x =
      (Matrix.of fun k r : Fin p ↦
        vectorFieldDerivation (a.removeNth X k)
          (f (i.succAbove
            (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hmat_eq, hmat_eq_p, pow_add, pow_add]
  calc
    (-1 : ℝ) ^ (i : ℕ) * (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
        (-1 : ℝ) ^ (l : ℕ) *
        ((-1 : ℝ) ^ (b : ℕ) *
          ((-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (l : ℕ) *
            vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
            (Matrix.of fun k r : Fin p ↦
              vectorFieldDerivation (a.removeNth X k)
                (f (i.succAbove
                  (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x) *
          (Matrix.of fun l' c : Fin q ↦
            vectorFieldDerivation (b.removeNth Y l')
              (f (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x)
      = ((-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) *
          ((-1 : ℝ) ^ (i : ℕ) *
            vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
            ((Equiv.Perm.sign (permOfCard s₀) : ℝ) *
              (Matrix.of fun k r : Fin p ↦
                vectorFieldDerivation (a.removeNth X k)
                  (f (i.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
              (Matrix.of fun l' c : Fin q ↦
                vectorFieldDerivation (b.removeNth Y l')
                  (f (i.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x))) *
          (((-1 : ℝ) ^ (l : ℕ)) * ((-1 : ℝ) ^ (l : ℕ))) := by ring
    _ = (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) *
          ((-1 : ℝ) ^ (i : ℕ) *
            vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
            ((Equiv.Perm.sign (permOfCard s₀) : ℝ) *
              (Matrix.of fun k r : Fin p ↦
                vectorFieldDerivation (a.removeNth X k)
                  (f (i.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
              (Matrix.of fun l' c : Fin q ↦
                vectorFieldDerivation (b.removeNth Y l')
                  (f (i.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x)) := by
        rw [hl_sq, mul_one]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Half-bracket expansion for two decomposable multivector fields:
`halfSchouten (X₀ ∧ ⋯ ∧ Xₚ) (Y₀ ∧ ⋯ ∧ Y_q) f` equals the `Y_b(X_a(f_i))` sum
(`main.tex:207-212`). -/
private lemma halfSchouten_wedgeVectorFields_apply {p q : ℕ}
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) (x : M) :
    halfSchouten (wedgeVectorFields X) (wedgeVectorFields Y) f x =
      ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
          ∑ i : Fin (p + q + 1),
            (-1 : ℝ) ^ (i : ℕ) *
              vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
              ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
                (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x := by
  rw [halfSchouten_def, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hterm : ∀ s : Set.powersetCard (Fin (p + q + 1)) q,
      halfSchoutenSummand (wedgeVectorFields X) (wedgeVectorFields Y) f s x =
      (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
        ∑ b : Fin (q + 1), (-1 : ℝ) ^ (b : ℕ) *
          (∑ a : Fin (p + 1), ∑ l : Fin (p + 1),
            (-1 : ℝ) ^ ((a : ℕ) + (l : ℕ)) *
              vectorFieldDerivation (Y b)
                (vectorFieldDerivation (X a)
                  (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l))) x *
              (Matrix.of fun r c : Fin p ↦
                vectorFieldDerivation (X (a.succAbove c))
                  (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
                    (l.succAbove r)))).det x) *
          (Matrix.of fun r c : Fin q ↦
            vectorFieldDerivation (Y (b.succAbove r))
              (f (Set.powersetCard.ofFinEmbEquiv.symm s c))).det x := by
    intro s
    rw [halfSchoutenSummand_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      bracket_wedgeVectorFields_apply, Matrix.det_succ_row_zero]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.of_apply, Fin.cons_zero]
    have hsub :
        (Matrix.of fun i j : Fin (q + 1) ↦
          vectorFieldDerivation (Y j)
            (Fin.cons (α := fun _ ↦ C^∞⟮I, M; ℝ⟯)
              ((wedgeVectorFields X).bracket
                (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)))
              (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) i) x).submatrix
          Fin.succ b.succAbove =
        Matrix.of fun r c : Fin q ↦
          vectorFieldDerivation (Y (b.succAbove c))
            (f (Set.powersetCard.ofFinEmbEquiv.symm s r)) x := by
      ext r c; rfl
    have htr :
        (Matrix.of fun r c : Fin q ↦
          vectorFieldDerivation (Y (b.succAbove c))
            (f (Set.powersetCard.ofFinEmbEquiv.symm s r)) x).det =
        (Matrix.of fun r c : Fin q ↦
          vectorFieldDerivation (Y (b.succAbove r))
            (f (Set.powersetCard.ofFinEmbEquiv.symm s c))).det x := by
      rw [← Matrix.det_transpose]
      let ev : C^∞⟮I, M; ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
      exact (RingHom.map_det ev _).symm
    have hdetX :
        (wedgeVectorFields X).bracket
          (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) =
        (Matrix.of fun l a : Fin (p + 1) ↦
          vectorFieldDerivation (X a)
            (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l))).det := by
      ext y
      rw [bracket_wedgeVectorFields_apply]
      let ev : C^∞⟮I, M; ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom y
      exact (RingHom.map_det ev _).symm
    rw [hsub, htr, hdetX, vectorFieldDerivation_det_apply]
  simp_rw [hterm]
  let e_pair := unshufflePairEquiv p q
  have h_lhs_expand :
      ∑ s : Set.powersetCard (Fin (p + q + 1)) q,
        (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
          ∑ b : Fin (q + 1), (-1 : ℝ) ^ (b : ℕ) *
            (∑ a : Fin (p + 1), ∑ l : Fin (p + 1),
              (-1 : ℝ) ^ ((a : ℕ) + (l : ℕ)) *
                vectorFieldDerivation (Y b)
                  (vectorFieldDerivation (X a)
                    (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) l))) x *
                (Matrix.of fun r c : Fin p ↦
                  vectorFieldDerivation (X (a.succAbove c))
                    (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
                      (l.succAbove r)))).det x) *
            (Matrix.of fun r c : Fin q ↦
              vectorFieldDerivation (Y (b.succAbove r))
                (f (Set.powersetCard.ofFinEmbEquiv.symm s c))).det x =
      ∑ p_sl : Set.powersetCard (Fin (p + q + 1)) q × Fin (p + 1),
        (Equiv.Perm.sign (unshufflePerm p_sl.1) : ℝ) *
          ∑ b : Fin (q + 1), (-1 : ℝ) ^ (b : ℕ) *
            (∑ a : Fin (p + 1),
              (-1 : ℝ) ^ ((a : ℕ) + (p_sl.2 : ℕ)) *
                vectorFieldDerivation (Y b)
                  (vectorFieldDerivation (X a)
                    (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl p_sl.1) p_sl.2))) x *
                (Matrix.of fun r c : Fin p ↦
                  vectorFieldDerivation (X (a.succAbove c))
                    (f (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl p_sl.1)
                      (p_sl.2.succAbove r)))).det x) *
            (Matrix.of fun r c : Fin q ↦
              vectorFieldDerivation (Y (b.succAbove r))
                (f (Set.powersetCard.ofFinEmbEquiv.symm p_sl.1 c))).det x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h_lhs_expand]
  simp_rw [halfSchouten_wedgeVectorFields_term]
  change ∑ p_sl,
    ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
      (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
        ((-1 : ℝ) ^ ((unshufflePairEquiv p q p_sl).1 : ℕ) *
          vectorFieldDerivation (Y b)
            (vectorFieldDerivation (X a) (f (unshufflePairEquiv p q p_sl).1)) x *
          ((Equiv.Perm.sign (permOfCard (unshufflePairEquiv p q p_sl).2) : ℝ) *
            (Matrix.of fun k r : Fin p ↦
              vectorFieldDerivation (a.removeNth X k)
                (f ((unshufflePairEquiv p q p_sl).1.succAbove
                  (Set.powersetCard.ofFinEmbEquiv.symm
                    (complCard (unshufflePairEquiv p q p_sl).2) r)))).det x *
            (Matrix.of fun l' c : Fin q ↦
              vectorFieldDerivation (b.removeNth Y l')
                (f ((unshufflePairEquiv p q p_sl).1.succAbove
                  (Set.powersetCard.ofFinEmbEquiv.symm
                    (unshufflePairEquiv p q p_sl).2 c)))).det x)) = _
  rw [Equiv.sum_comp (unshufflePairEquiv p q)
    (fun p_is : Fin (p + q + 1) × Set.powersetCard (Fin (p + q)) q ↦
      ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
          ((-1 : ℝ) ^ (p_is.1 : ℕ) *
            vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f p_is.1)) x *
            ((Equiv.Perm.sign (permOfCard p_is.2) : ℝ) *
              (Matrix.of fun k r : Fin p ↦
                vectorFieldDerivation (a.removeNth X k)
                  (f (p_is.1.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm (complCard p_is.2) r)))).det x *
              (Matrix.of fun l' c : Fin q ↦
                vectorFieldDerivation (b.removeNth Y l')
                  (f (p_is.1.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm p_is.2 c)))).det x)))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma bracket_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (𝒩 : ι → SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (∑ i ∈ s, 𝒩 i).bracket f = ∑ i ∈ s, (𝒩 i).bracket f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma swap_sum_reidx {p q : ℕ}
    (u : Fin (p + q + 1) → ℝ)
    (v : Fin p → Fin (p + q + 1) → ℝ)
    (w : Fin q → Fin (p + q + 1) → ℝ) :
    ∑ j : Fin (q + p + 1),
      (-1 : ℝ) ^ (j : ℕ) *
        u (finCongr (by omega : q + p + 1 = p + q + 1) j) *
        (((-1 : ℝ) ^ (q * p)) *
          ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
            (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
              (Matrix.of fun l c : Fin q ↦
                w l (finCongr (by omega : q + p + 1 = p + q + 1)
                  (j.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀) c)))).det *
              (Matrix.of fun k r : Fin p ↦
                v k (finCongr (by omega : q + p + 1 = p + q + 1)
                  (j.succAbove
                    (Set.powersetCard.ofFinEmbEquiv.symm t₀ r)))).det) =
    ∑ i : Fin (p + q + 1),
      (-1 : ℝ) ^ (i : ℕ) * u i *
        ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
          (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
            (Matrix.of fun k r : Fin p ↦
              v k (i.succAbove
                (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r))).det *
            (Matrix.of fun l c : Fin q ↦
              w l (i.succAbove
                (Set.powersetCard.ofFinEmbEquiv.symm s₀ c))).det := by
  rw [← Equiv.sum_comp (finCongr (by omega : q + p + 1 = p + q + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set i := finCongr (by omega : q + p + 1 = p + q + 1) j
  have hij_val : (j : ℕ) = (i : ℕ) := rfl
  rw [hij_val]
  congr 1
  let e_comp : Set.powersetCard (Fin (q + p)) p ≃ Set.powersetCard (Fin (p + q)) q :=
    { toFun := fun t₀ ↦
        ⟨(Finset.univ \ t₀.val).map (finCongr (by omega : q + p = p + q)).toEmbedding, by
          change ((Finset.univ \ t₀.val).map
            (finCongr (by omega : q + p = p + q)).toEmbedding).card = q
          rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, t₀.prop]
          omega⟩
      invFun := fun s₀ ↦
        ⟨(Finset.univ \ s₀.val).map (finCongr (by omega : p + q = q + p)).toEmbedding, by
          change ((Finset.univ \ s₀.val).map
            (finCongr (by omega : p + q = q + p)).toEmbedding).card = p
          rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, s₀.prop]
          omega⟩
      left_inv := fun t₀ ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        refine ⟨?_, fun hx ↦ ⟨finCongr _ x, ⟨by
          rintro ⟨a₁, ha₁, ha₁_eq⟩
          exact ha₁ ((finCongr _).injective ha₁_eq ▸ hx),
          by ext; simp⟩⟩⟩
        rintro ⟨y, hy, rfl⟩
        by_contra hnot
        exact hy ⟨finCongr _ y, hnot, by ext; simp⟩
      right_inv := fun s₀ ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        refine ⟨?_, fun hx ↦ ⟨finCongr _ x, ⟨by
          rintro ⟨a₁, ha₁, ha₁_eq⟩
          exact ha₁ ((finCongr _).injective ha₁_eq ▸ hx),
          by ext; simp⟩⟩⟩
        rintro ⟨y, hy, rfl⟩
        by_contra hnot
        exact hy ⟨finCongr _ y, hnot, by ext; simp⟩ }
  rw [Finset.mul_sum, ← Equiv.sum_comp e_comp]
  refine Finset.sum_congr (M := ℝ) rfl fun t₀ _ ↦ ?_
  have he_comp_val (t : Set.powersetCard (Fin (q + p)) p) :
      (e_comp t).val =
        (Finset.univ \ t.val).map (finCongr (by omega : q + p = p + q)).toEmbedding := rfl
  have hsuccAbove_eq_val : ∀ {m : ℕ} (k : Fin (m + 1)) (u v : Fin m),
      (k.succAbove u : ℕ) = (k.succAbove v : ℕ) → (u : ℕ) = (v : ℕ) :=
    fun k _ _ h ↦ congrArg Fin.val (Fin.succAbove_right_injective (Fin.ext h))
  have hsuccAbove_cast_val : ∀ {m n : ℕ} (hmn : m = n) (k : Fin (m + 1)) (u : Fin m) (v : Fin n),
      (k.succAbove u : ℕ) = ((finCongr (by omega : m + 1 = n + 1) k).succAbove v : ℕ) →
      (u : ℕ) = (v : ℕ) := by
    intro m n hmn k u v h
    subst hmn
    exact hsuccAbove_eq_val k u v h
  have hsuccAbove_cast_eq : ∀ {m n : ℕ} (hmn : m = n) (k : Fin (m + 1)) (u : Fin m) (v : Fin n),
      (u : ℕ) = (v : ℕ) →
      finCongr (by omega : m + 1 = n + 1) (k.succAbove u) =
        (finCongr (by omega : m + 1 = n + 1) k).succAbove v := by
    intro m n hmn k u v huv
    subst hmn
    have huv' : u = v := Fin.ext huv
    subst huv'
    rfl
  let s₀ := e_comp t₀
  have h_t_to_uc :
      ∀ r : Fin p,
        finCongr (by omega : q + p + 1 = p + q + 1)
          (j.succAbove (Set.powersetCard.ofFinEmbEquiv.symm t₀ r)) =
        i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r) := by
    have himg_eq :
        Set.range (finCongr (by omega : q + p + 1 = p + q + 1) ∘ j.succAbove ∘
          Set.powersetCard.ofFinEmbEquiv.symm t₀) =
        Set.range (i.succAbove ∘ Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀)) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        have hy_ne : finCongr _ (j.succAbove (Set.powersetCard.ofFinEmbEquiv.symm t₀ r)) ≠ i :=
          fun h ↦ Fin.succAbove_ne j _ ((finCongr _).injective h)
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy_ne
        have hz_eq : z = finCongr (by omega : q + p = p + q)
            (Set.powersetCard.ofFinEmbEquiv.symm t₀ r) := by
          ext
          have hval := hsuccAbove_cast_val (by omega : q + p = p + q) j
            (Set.powersetCard.ofFinEmbEquiv.symm t₀ r) z (congrArg Fin.val hz).symm
          exact hval.symm
        have hz_uc : z ∈ (complCard s₀).val := by
          change z ∈ Finset.univ \ (e_comp t₀).val
          rw [he_comp_val, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
          rw [Finset.mem_map] at hmem
          obtain ⟨w, hw, hw_eq⟩ := hmem
          rw [Finset.mem_sdiff] at hw
          have hw_t := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t₀ _).mp ⟨r, rfl⟩
          have hw_eq' : w = Set.powersetCard.ofFinEmbEquiv.symm t₀ r := by
            ext; exact (congrArg Fin.val (hw_eq.trans hz_eq)).trans (by simp)
          exact hw.2 (hw_eq' ▸ hw_t)
        obtain ⟨r', hr'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (complCard s₀) z).mpr hz_uc
        exact ⟨r', by rw [hr', hz]⟩
      · rintro ⟨r', rfl⟩
        have hz_uc := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (complCard s₀) _).mp ⟨r', rfl⟩
        change _ ∈ Finset.univ \ (e_comp t₀).val at hz_uc
        have hz_not_s0 := (Finset.mem_sdiff.mp hz_uc).2
        let w := finCongr (by omega : p + q = q + p)
          (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r')
        have hw_t : w ∈ t₀.val := by
          by_contra hnot
          apply hz_not_s0
          rw [he_comp_val, Finset.mem_map]
          exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, by ext; simp [w]⟩
        obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t₀ w).mpr hw_t
        refine ⟨r, ?_⟩
        rw [hr]
        exact hsuccAbove_cast_eq (by omega : q + p = p + q) j w
          (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r') (by simp [w])
    exact congrFun (strictMono_eq_of_image_eq' _ _
      ((Fin.castOrderIso (by omega : q + p + 1 = p + q + 1)).strictMono.comp
        ((Fin.strictMono_succAbove j).comp (Set.powersetCard.ofFinEmbEquiv.symm t₀).strictMono))
      ((Fin.strictMono_succAbove i).comp
        (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀)).strictMono)
      himg_eq)
  have h_uct_to_s :
      ∀ c : Fin q,
        finCongr (by omega : q + p + 1 = p + q + 1)
          (j.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀) c)) =
        i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c) := by
    have himg_eq :
        Set.range (finCongr (by omega : q + p + 1 = p + q + 1) ∘ j.succAbove ∘
          Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀)) =
        Set.range (i.succAbove ∘ Set.powersetCard.ofFinEmbEquiv.symm s₀) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, rfl⟩
        have hy_ne : finCongr _ (j.succAbove
            (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀) c)) ≠ i :=
          fun h ↦ Fin.succAbove_ne j _ ((finCongr _).injective h)
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy_ne
        have hz_eq : z = finCongr (by omega : q + p = p + q)
            (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀) c) := by
          ext
          have hval := hsuccAbove_cast_val (by omega : q + p = p + q) j
            (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀) c) z (congrArg Fin.val hz).symm
          exact hval.symm
        have hz_s0 : z ∈ (e_comp t₀).val := by
          rw [he_comp_val, Finset.mem_map]
          have hc_uc := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (complCard t₀) _).mp ⟨c, rfl⟩
          change _ ∈ Finset.univ \ t₀.val at hc_uc
          exact ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hc_uc).2⟩,
            hz_eq.symm⟩
        obtain ⟨c', hc'⟩ :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ z).mpr hz_s0
        exact ⟨c', by rw [hc', hz]⟩
      · rintro ⟨c', rfl⟩
        have hz_s0 := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ _).mp ⟨c', rfl⟩
        change _ ∈ (e_comp t₀).val at hz_s0
        rw [he_comp_val, Finset.mem_map] at hz_s0
        obtain ⟨w, hw, hw_eq⟩ := hz_s0
        rw [Finset.mem_sdiff] at hw
        have hw_uc : w ∈ (complCard t₀).val :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw.2⟩
        obtain ⟨c, hc⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (complCard t₀) w).mpr hw_uc
        refine ⟨c, ?_⟩
        rw [hc]
        exact hsuccAbove_cast_eq (by omega : q + p = p + q) j w
          (Set.powersetCard.ofFinEmbEquiv.symm s₀ c')
          ((congrArg Fin.val hw_eq).trans (by simp))
    exact congrFun (strictMono_eq_of_image_eq' _ _
      ((Fin.castOrderIso (by omega : q + p + 1 = p + q + 1)).strictMono.comp
        ((Fin.strictMono_succAbove j).comp
          (Set.powersetCard.ofFinEmbEquiv.symm (complCard t₀)).strictMono))
      ((Fin.strictMono_succAbove i).comp
        (Set.powersetCard.ofFinEmbEquiv.symm s₀).strictMono)
      himg_eq)
  have hsign_ts :
      (Equiv.Perm.sign (permOfCard t₀) : ℝ) =
      (Equiv.Perm.sign (permOfCard s₀) : ℝ) * ((-1 : ℝ) ^ (p * q)) := by
    let c0 : Fin (q + p) ≃ Fin (p + q) := finCongr (by omega : q + p = p + q)
    have hperm0 :
        c0.permCongr (permOfCard t₀) = (permOfCard s₀) * (c0.permCongr (blockSwap q p)) := by
      ext z
      rw [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply]
      obtain ⟨w, rfl⟩ := c0.surjective z
      rw [c0.symm_apply_apply w]
      cases w using Fin.addCases with
      | left c =>
        have hc0B : c0 (blockSwap q p (Fin.castAdd p c)) = Fin.natAdd p c := by
          apply Fin.ext; simp [c0, blockSwap_apply_val]
        rw [hc0B]
        simp only [finCongr_apply, Fin.val_cast, c0]
        rw [permOfCard_apply t₀ (Fin.castAdd p c), Fin.addCases_left,
          permOfCard_apply s₀ (Fin.natAdd p c), Fin.addCases_right]
        exact hsuccAbove_cast_val (by omega : q + p = p + q) j _ _
          (congrArg Fin.val (h_uct_to_s c))
      | right r =>
        have hc0B : c0 (blockSwap q p (Fin.natAdd q r)) = Fin.castAdd q r := by
          apply Fin.ext; simp [c0, blockSwap_apply_val]
        rw [hc0B]
        simp only [finCongr_apply, Fin.val_cast, c0]
        rw [permOfCard_apply t₀ (Fin.natAdd q r), Fin.addCases_right,
          permOfCard_apply s₀ (Fin.castAdd q r), Fin.addCases_left]
        exact hsuccAbove_cast_val (by omega : q + p = p + q) j _ _
          (congrArg Fin.val (h_t_to_uc r))
    have hs0 := congrArg Equiv.Perm.sign hperm0
    rw [Equiv.Perm.sign_permCongr, map_mul, Equiv.Perm.sign_permCongr, sign_blockSwap,
      Nat.mul_comm q p] at hs0
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) hs0
    push_cast at h
    exact h
  simp_rw [h_t_to_uc, h_uct_to_s, hsign_ts]
  have hqp2 : (-1 : ℝ) ^ (q * p) * (-1 : ℝ) ^ (p * q) = 1 := by
    rw [Nat.mul_comm q p, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hswap :
      (-1 : ℝ) ^ (q * p) *
        ((Equiv.Perm.sign (permOfCard s₀) : ℝ) * (-1 : ℝ) ^ (p * q) *
          (Matrix.of fun l c : Fin q ↦
            w l (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c))).det *
          (Matrix.of fun k r : Fin p ↦
            v k (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r))).det) =
      ((-1 : ℝ) ^ (q * p) * (-1 : ℝ) ^ (p * q)) *
        ((Equiv.Perm.sign (permOfCard s₀) : ℝ) *
          (Matrix.of fun k r : Fin p ↦
            v k (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r))).det *
          (Matrix.of fun l c : Fin q ↦
            w l (i.succAbove (Set.powersetCard.ofFinEmbEquiv.symm s₀ c))).det) := by
    ring
  rw [hswap, hqp2, one_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma schoutenBracket_wedgeVectorFields_second {p q : ℕ}
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) (x : M) :
    ((-1 : ℝ) ^ (p * q)) *
      (∑ b : Fin (q + 1), ∑ a : Fin (p + 1),
        (-1 : ℝ) ^ ((b : ℕ) + (a : ℕ)) *
          ∑ j : Fin (q + p + 1),
            (-1 : ℝ) ^ (j : ℕ) *
              vectorFieldDerivation (X a)
                (vectorFieldDerivation (Y b)
                  ((f ∘ finCongr (by omega : q + p + 1 = p + q + 1)) j)) x *
              ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
                (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      ((f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm
                            (complCard t₀) c)))).det x *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      ((f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm t₀ r)))).det x) =
    ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
      (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
        ∑ i : Fin (p + q + 1),
          (-1 : ℝ) ^ (i : ℕ) *
            vectorFieldDerivation (X a) (vectorFieldDerivation (Y b) (f i)) x *
            ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
              (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
                (Matrix.of fun k r : Fin p ↦
                  vectorFieldDerivation (a.removeNth X k)
                    (f (i.succAbove
                      (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
                (Matrix.of fun l c : Fin q ↦
                  vectorFieldDerivation (b.removeNth Y l)
                    (f (i.succAbove
                      (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x := by
  have hdet_eval : ∀ {m : ℕ} (A : Fin m → Fin m → C^∞⟮I, M; ℝ⟯),
      (Matrix.of fun r c ↦ A r c).det x = (Matrix.of fun r c ↦ A r c x).det := by
    intro m A
    simp only [Matrix.det_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply,
      Int.cast_smul_eq_zsmul]
    congr 1
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Matrix.of_apply] at ih ⊢
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ContMDiffMap.coe_mul, Pi.mul_apply, ih]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Nat.add_comm (b : ℕ) (a : ℕ)]
  dsimp only [Function.comp_apply]
  have hpull :
      ((-1 : ℝ) ^ (p * q)) *
        ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
          ∑ j : Fin (q + p + 1),
            (-1 : ℝ) ^ (j : ℕ) *
              vectorFieldDerivation (X a)
                (vectorFieldDerivation (Y b)
                  (f (finCongr (by omega : q + p + 1 = p + q + 1) j))) x *
              ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
                (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      (f (finCongr (by omega : q + p + 1 = p + q + 1)
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm
                            (complCard t₀) c))))).det x *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      (f (finCongr (by omega : q + p + 1 = p + q + 1)
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm t₀ r))))).det x) =
      (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
        ∑ j : Fin (q + p + 1),
          (-1 : ℝ) ^ (j : ℕ) *
            vectorFieldDerivation (X a)
              (vectorFieldDerivation (Y b)
                (f (finCongr (by omega : q + p + 1 = p + q + 1) j))) x *
            (((-1 : ℝ) ^ (q * p)) *
              ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
                (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      (f (finCongr (by omega : q + p + 1 = p + q + 1)
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm
                            (complCard t₀) c))))).det x *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      (f (finCongr (by omega : q + p + 1 = p + q + 1)
                        (j.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm t₀ r))))).det x) := by
    calc
      ((-1 : ℝ) ^ (p * q)) *
          ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
            ∑ j : Fin (q + p + 1),
              (-1 : ℝ) ^ (j : ℕ) *
                vectorFieldDerivation (X a)
                  (vectorFieldDerivation (Y b)
                    (f (finCongr (by omega : q + p + 1 = p + q + 1) j))) x *
                ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
                  (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
                    (Matrix.of fun l c : Fin q ↦
                      vectorFieldDerivation (b.removeNth Y l)
                        (f (finCongr (by omega : q + p + 1 = p + q + 1)
                          (j.succAbove
                            (Set.powersetCard.ofFinEmbEquiv.symm
                              (complCard t₀) c))))).det x *
                    (Matrix.of fun k r : Fin p ↦
                      vectorFieldDerivation (a.removeNth X k)
                        (f (finCongr (by omega : q + p + 1 = p + q + 1)
                          (j.succAbove
                            (Set.powersetCard.ofFinEmbEquiv.symm t₀ r))))).det x)
        = (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
            ((-1 : ℝ) ^ (q * p) *
              ∑ j : Fin (q + p + 1),
                (-1 : ℝ) ^ (j : ℕ) *
                  vectorFieldDerivation (X a)
                    (vectorFieldDerivation (Y b)
                      (f (finCongr (by omega : q + p + 1 = p + q + 1) j))) x *
                  ∑ t₀ : Set.powersetCard (Fin (q + p)) p,
                    (Equiv.Perm.sign (permOfCard t₀) : ℝ) *
                      (Matrix.of fun l c : Fin q ↦
                        vectorFieldDerivation (b.removeNth Y l)
                          (f (finCongr (by omega : q + p + 1 = p + q + 1)
                            (j.succAbove
                              (Set.powersetCard.ofFinEmbEquiv.symm
                                (complCard t₀) c))))).det x *
                      (Matrix.of fun k r : Fin p ↦
                        vectorFieldDerivation (a.removeNth X k)
                          (f (finCongr (by omega : q + p + 1 = p + q + 1)
                            (j.succAbove
                              (Set.powersetCard.ofFinEmbEquiv.symm t₀ r))))).det x) := by
            rw [Nat.mul_comm q p]; ring
      _ = _ := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  rw [hpull]
  congr 1
  simp_rw [hdet_eval]
  exact swap_sum_reidx
    (fun r ↦ vectorFieldDerivation (X a) (vectorFieldDerivation (Y b) (f r)) x)
    (fun k r ↦ vectorFieldDerivation (a.removeNth X k) (f r) x)
    (fun l r ↦ vectorFieldDerivation (b.removeNth Y l) (f r) x)

/-- **Decomposable wedge Schouten–Nijenhuis formula** (`main.tex:207-212`):
`[X₀ ∧ ⋯ ∧ Xₚ, Y₀ ∧ ⋯ ∧ Y_q]_S = ∑_{a, b} (-1)^{a+b} [X_a, Y_b] ∧ X₀ ∧ ⋯ ∧ X̂_a ∧ ⋯ ∧ Xₚ`
` ∧ Y₀ ∧ ⋯ ∧ Ŷ_b ∧ ⋯ ∧ Y_q`. -/
theorem schoutenBracket_wedgeVectorFields {p q : ℕ}
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (wedgeVectorFields X).schoutenBracket (wedgeVectorFields Y) =
      ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
          wedgeVectorFields
            (Fin.cons ⟨VectorField.mlieBracket I (X a) (Y b),
                contMDiff_mlieBracket (X a).contMDiff (Y b).contMDiff⟩
              (Fin.append (a.removeNth X) (b.removeNth Y))) := by
  refine ext_of_bracket_eq fun f ↦ ?_
  ext x
  rw [bracket_schoutenBracket, ContMDiffMap.coe_add, ContMDiffMap.coe_neg, Pi.add_apply,
    Pi.neg_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    halfSchouten_wedgeVectorFields_apply, halfSchouten_wedgeVectorFields_apply]
  have hdet_eval : ∀ {m : ℕ} (A : Fin m → Fin m → C^∞⟮I, M; ℝ⟯),
      (Matrix.of fun r c ↦ A r c).det x = (Matrix.of fun r c ↦ A r c x).det := by
    intro m A
    simp only [Matrix.det_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply,
      Int.cast_smul_eq_zsmul]
    congr 1
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Matrix.of_apply] at ih ⊢
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ContMDiffMap.coe_mul, Pi.mul_apply, ih]
  have hrhs_eval :
      (∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) •
          wedgeVectorFields
            (Fin.cons ⟨VectorField.mlieBracket I (X a) (Y b),
                contMDiff_mlieBracket (X a).contMDiff (Y b).contMDiff⟩
              (Fin.append (a.removeNth X) (b.removeNth Y)))).bracket f x =
      ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
          ∑ i : Fin (p + q + 1),
            (-1 : ℝ) ^ (i : ℕ) *
              (vectorFieldDerivation (X a) (vectorFieldDerivation (Y b) (f i)) x -
               vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x) *
              ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
                (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x := by
    simp only [bracket_sum, bracket_smul_real, ContMDiffMap.coe_sum,
      ContMDiffMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    rw [bracket_wedgeVectorFields_apply, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply, Fin.cons_zero]
    let Wab : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨VectorField.mlieBracket I (X a) (Y b), contMDiff_mlieBracket (X a).contMDiff (Y b).contMDiff⟩
    have hlie :
        vectorFieldDerivation Wab (f i) x =
          vectorFieldDerivation (X a) (vectorFieldDerivation (Y b) (f i)) x -
            vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x := by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
      dsimp only [Wab, ContMDiffSection.coeFn_mk]
      have hl := Derivation.vectorField_lie (I := I) (vectorFieldDerivation (X a))
        (vectorFieldDerivation (Y b)) x
      have hXa : (vectorFieldDerivation (X a)).vectorField = ⇑(X a) :=
        funext (X a).vectorField_vectorFieldDerivation
      have hYb : (vectorFieldDerivation (Y b)).vectorField = ⇑(Y b) :=
        funext (Y b).vectorField_vectorFieldDerivation
      rw [hXa, hYb] at hl
      rw [← hl, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
        ContMDiffMap.coe_sub, Pi.sub_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply]
    change (-1 : ℝ) ^ (i : ℕ) * vectorFieldDerivation Wab (f i) x * _ = _
    rw [hlie]
    congr 1
    let Vrow : Fin (p + q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      Fin.cons Wab (Fin.append (a.removeNth X) (b.removeNth Y))
    let Msub : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
      Matrix.of fun r c : Fin (p + q) ↦
        vectorFieldDerivation (Fin.append (a.removeNth X) (b.removeNth Y) r)
          (f (i.succAbove c)) x
    have hsub_eq :
        ((Matrix.of fun r j : Fin (p + q + 1) ↦
          vectorFieldDerivation (Vrow j) (f r) x).submatrix i.succAbove Fin.succ).det =
        Msub.det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [hsub_eq, det_laplace_add Msub]
    simp_rw [hdet_eval]
    simp only [Msub, Matrix.of_apply, Fin.append_left, Fin.append_right]
  rw [hrhs_eval]
  have hfirst :
      -(∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
          (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
            ∑ i : Fin (p + q + 1),
              (-1 : ℝ) ^ (i : ℕ) *
                vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x *
                ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
                  (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
                    (Matrix.of fun k r : Fin p ↦
                      vectorFieldDerivation (a.removeNth X k)
                        (f (i.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
                    (Matrix.of fun l c : Fin q ↦
                      vectorFieldDerivation (b.removeNth Y l)
                        (f (i.succAbove
                          (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x) =
      ∑ a : Fin (p + 1), ∑ b : Fin (q + 1),
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
          ∑ i : Fin (p + q + 1),
            (-1 : ℝ) ^ (i : ℕ) *
              (-vectorFieldDerivation (Y b) (vectorFieldDerivation (X a) (f i)) x) *
              ∑ s₀ : Set.powersetCard (Fin (p + q)) q,
                (Equiv.Perm.sign (permOfCard s₀) : ℝ) *
                  (Matrix.of fun k r : Fin p ↦
                    vectorFieldDerivation (a.removeNth X k)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm (complCard s₀) r)))).det x *
                  (Matrix.of fun l c : Fin q ↦
                    vectorFieldDerivation (b.removeNth Y l)
                      (f (i.succAbove
                        (Set.powersetCard.ofFinEmbEquiv.symm s₀ c)))).det x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfirst, schoutenBracket_wedgeVectorFields_second, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul]
  congr 1
  ring

/-- **Vanishing of the Schouten–Nijenhuis bracket of two commuting decomposable multivector
fields**: if `[X_a, Y_b] = 0` for all `a, b`, then `[X₀ ∧ ⋯ ∧ Xₚ, Y₀ ∧ ⋯ ∧ Y_q]_S = 0`. -/
theorem schoutenBracket_wedgeVectorFields_eq_zero {p q : ℕ}
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : Fin (q + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomm : ∀ (a : Fin (p + 1)) (b : Fin (q + 1)),
      VectorField.mlieBracket I (X a) (Y b) = 0) :
    (wedgeVectorFields X).schoutenBracket (wedgeVectorFields Y) = 0 := by
  rw [schoutenBracket_wedgeVectorFields]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨VectorField.mlieBracket I (X a) (Y b), contMDiff_mlieBracket (X a).contMDiff (Y b).contMDiff⟩
  let Z : Fin ((p + q) + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Fin.cons W (Fin.append (a.removeNth X) (b.removeNth Y))
  have hzero : wedgeVectorFields Z = 0 := by
    refine SmoothMultivector.ext (funext fun x ↦ ?_)
    have hZ : wedgeVectorFields Z x = (0 : SmoothMultivector I M ((p + q) + 1)) x := by
      rw [wedgeVectorFields_apply, coe_zero_apply]
      have h0 : (fun j : Fin ((p + q) + 1) ↦ Z j x) 0 = 0 := by
        simp [Z, W, hcomm a b]
      exact (exteriorPower.ιMulti ℝ ((p + q) + 1)).map_coord_zero 0 h0
    exact hZ
  rw [hzero, smul_zero]

/-- **Self-bracket of any decomposable multivector field of order `m ≠ 2` vanishes**
(Remark 2.3, `main.tex:248-253`): `[X₀ ∧ ⋯ ∧ Xₚ, X₀ ∧ ⋯ ∧ Xₚ]_S = 0` for `p ≠ 1`
(i.e. `m = p + 1 = 1` or `m ≥ 3`). -/
theorem schoutenBracket_self_eq_zero_of_wedgeVectorFields {p : ℕ} (hp1 : p ≠ 1)
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (wedgeVectorFields X).schoutenBracket (wedgeVectorFields X) = 0 := by
  rw [schoutenBracket_wedgeVectorFields]
  by_cases hp : p = 0
  · subst hp
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨VectorField.mlieBracket I (X 0) (X 0), contMDiff_mlieBracket (X 0).contMDiff (X 0).contMDiff⟩
    let Z : Fin ((0 + 0) + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      Fin.cons W (Fin.append ((0 : Fin 1).removeNth X) ((0 : Fin 1).removeNth X))
    have hzero : wedgeVectorFields Z = 0 := by
      refine SmoothMultivector.ext (funext fun x ↦ ?_)
      have hZ : wedgeVectorFields Z x = (0 : SmoothMultivector I M ((0 + 0) + 1)) x := by
        rw [wedgeVectorFields_apply, coe_zero_apply]
        have h0 : (fun j : Fin ((0 + 0) + 1) ↦ Z j x) 0 = 0 := by
          simp [Z, W, VectorField.mlieBracket_self]
        exact (exteriorPower.ιMulti ℝ ((0 + 0) + 1)).map_coord_zero 0 h0
      exact hZ
    rw [hzero, smul_zero]
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨VectorField.mlieBracket I (X a) (X b), contMDiff_mlieBracket (X a).contMDiff (X b).contMDiff⟩
    let Z : Fin ((p + p) + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      Fin.cons W (Fin.append (a.removeNth X) (b.removeNth X))
    have hzero : wedgeVectorFields Z = 0 := by
      refine SmoothMultivector.ext (funext fun x ↦ ?_)
      have hZ : wedgeVectorFields Z x = (0 : SmoothMultivector I M ((p + p) + 1)) x := by
        rw [wedgeVectorFields_apply, coe_zero_apply]
        by_cases hab : a = b
        · subst hab
          have h0 : (fun j : Fin ((p + p) + 1) ↦ Z j x) 0 = 0 := by
            simp [Z, W, VectorField.mlieBracket_self]
          exact (exteriorPower.ιMulti ℝ ((p + p) + 1)).map_coord_zero 0 h0
        · obtain ⟨c, hca, hcb⟩ : ∃ c : Fin (p + 1), c ≠ a ∧ c ≠ b := by
            have hcard : ({a, b} : Finset (Fin (p + 1))).card <
                (Finset.univ : Finset (Fin (p + 1))).card := by
              rw [Finset.card_univ, Fintype.card_fin]
              exact lt_of_le_of_lt (Finset.card_insert_le a {b}) (by simp; omega)
            obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            exact ⟨c, hc.1, hc.2⟩
          obtain ⟨ka, hka⟩ := Fin.exists_succAbove_eq hca
          obtain ⟨kb, hkb⟩ := Fin.exists_succAbove_eq hcb
          let j₁ : Fin ((p + p) + 1) := Fin.succ (Fin.castAdd p ka)
          let j₂ : Fin ((p + p) + 1) := Fin.succ (Fin.natAdd p kb)
          have hj12 : j₁ ≠ j₂ := by
            intro h
            have := congrArg Fin.val h
            simp [j₁, j₂] at this
            omega
          have heq : (fun j : Fin ((p + p) + 1) ↦ Z j x) j₁ =
              (fun j : Fin ((p + p) + 1) ↦ Z j x) j₂ := by
            simp only [Z, j₁, j₂, Fin.cons_succ, Fin.append_left, Fin.append_right,
              Fin.removeNth, hka, hkb]
          exact (exteriorPower.ιMulti ℝ ((p + p) + 1)).map_eq_zero_of_eq _ heq hj12
      exact hZ
    rw [hzero, smul_zero]

end DecomposableWedge

end SmoothMultivector

end

end Papers.arxiv_2510_08307

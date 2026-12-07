module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.SymmetricExchangeConjecture
public import Papers.arxiv_2511_14526.EmbracingMatroid

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar Circle Configurations and Symmetric Embracing Exchange Predicates

This module formalizes the embracing symmetric basis exchange predicates, the symmetric embracing
strengthening question from Section 3 of Bérczi and Nádor (*A note on embracing exchange sequences
in oriented matroids*, arXiv:2511.14526v2), and the planar convex-hull / unit-circle geometry
underlying Example 3.2.

## Main declarations

- `Papers.arxiv_2511_14526.IsEmbracingSymmExchangeStep`,
  `Papers.arxiv_2511_14526.IsEmbracingSymmExchangeSeq`: symmetric basis exchange steps and
  sequences preserving `e`-embracingness (`_def`, `_iff`, `.swap`, `.symm`, `.isSymmExchangeSeq`,
  `.step`, `.isEmbracingExchangeSeq_left`, `.isEmbracingExchangeSeq_right`).
- `Papers.arxiv_2511_14526.SymmetricEmbracingStrengthening`,
  `Papers.arxiv_2511_14526.SymmetricEmbracingStrengtheningOnAffine`: Section 3 symmetric
  strengthening question and its affine-disjoint specialization.
- `Papers.arxiv_2511_14526.circlePoint`, `Papers.arxiv_2511_14526.det2`,
  `Papers.arxiv_2511_14526.det2_circlePoint`,
  `Papers.arxiv_2511_14526.IsExample32CircleConfig`,
  `Papers.arxiv_2511_14526.IsExample32CircleConfig.ne_neg_of_mem_interior`,
  `Papers.arxiv_2511_14526.IsExample32CircleConfig.embracing_bases`: cyclic 6-point unit-circle
  configuration, non-antipodality from interior `0`, and affine embracing basis structure.

## Source correspondence

Source file `simplex.tex`, Section 3 (lines 299–314; Conjecture 3.1, lines 305–307; Example 3.2,
lines 311–313).

## Formalization Notes

See `README.md#formalization-notes` (Item 1) and `SymmetricExchangeCounterexample` for the
missing non-antipodality (`u ≠ -v ∧ y ≠ -z`) hypothesis on Example 3.2.
-/

public section

namespace Papers.arxiv_2511_14526

open Set OrientedMatroid

/-! ### 1. Embracing Symmetric Exchange Steps, Sequences, and Section 3 Question -/

section EmbracingSymmExchange

variable {α : Type*} {M : SignedMatroid α} {e : α} {A B A' B' A₁ B₁ A₂ B₂ : Set α}

/-- A single *`e`-embracing symmetric basis exchange step* in `M` transforms `(A₁, B₁)` into
`(A₂, B₂)` via a symmetric basis exchange in `M.toMatroid` keeping `A₂` and `B₂` `e`-embracing. -/
@[expose, nolint defsWithUnderscore]
def IsEmbracingSymmExchangeStep (M : SignedMatroid α) (e : α) (A₁ B₁ A₂ B₂ : Set α) :
    Prop :=
  M.toMatroid.IsSymmExchangeStep A₁ B₁ A₂ B₂ ∧ IsEmbracing M e A₂ ∧ IsEmbracing M e B₂

/-- Unfolded definition of `IsEmbracingSymmExchangeStep`. -/
lemma isEmbracingSymmExchangeStep_def (M : SignedMatroid α) (e : α) (A₁ B₁ A₂ B₂ : Set α) :
    IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂ =
      (M.toMatroid.IsSymmExchangeStep A₁ B₁ A₂ B₂ ∧
        IsEmbracing M e A₂ ∧ IsEmbracing M e B₂) := rfl

@[simp, grind =] lemma isEmbracingSymmExchangeStep_iff :
    IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂ ↔
      M.toMatroid.IsSymmExchangeStep A₁ B₁ A₂ B₂ ∧ IsEmbracing M e A₂ ∧ IsEmbracing M e B₂ :=
  Iff.rfl

/-- Extracting the underlying unoriented symmetric basis exchange step. -/
lemma IsEmbracingSymmExchangeStep.isSymmExchangeStep
    (h : IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂) :
    M.toMatroid.IsSymmExchangeStep A₁ B₁ A₂ B₂ := h.1

/-- The target left set `A₂` of an `e`-embracing symmetric exchange step is `e`-embracing. -/
lemma IsEmbracingSymmExchangeStep.isEmbracing_left
    (h : IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂) : IsEmbracing M e A₂ := h.2.1

/-- The target right set `B₂` of an `e`-embracing symmetric exchange step is `e`-embracing. -/
lemma IsEmbracingSymmExchangeStep.isEmbracing_right
    (h : IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂) : IsEmbracing M e B₂ := h.2.2

/-- Swapping left and right sets preserves `IsEmbracingSymmExchangeStep`. -/
theorem IsEmbracingSymmExchangeStep.swap (h : IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂) :
    IsEmbracingSymmExchangeStep M e B₁ A₁ B₂ A₂ := ⟨h.1.swap, h.2.2, h.2.1⟩

/-- Reversibility of `IsEmbracingSymmExchangeStep` from `e`-embracing bases. -/
theorem IsEmbracingSymmExchangeStep.symm (h : IsEmbracingSymmExchangeStep M e A₁ B₁ A₂ B₂)
    (hA₁ : IsEmbracing M e A₁) (hB₁ : IsEmbracing M e B₁) :
    IsEmbracingSymmExchangeStep M e A₂ B₂ A₁ B₁ := ⟨h.1.symm hA₁.isBase hB₁.isBase, hA₁, hB₁⟩

/-- A finite *`e`-embracing symmetric basis exchange sequence* of length `q` from `(A, B)` to
`(A', B')` is a symmetric basis exchange sequence in `M.toMatroid` whose intermediate pairs
consist of `e`-embracing bases of `M`. -/
@[expose, nolint defsWithUnderscore]
def IsEmbracingSymmExchangeSeq (M : SignedMatroid α) (e : α) (A B A' B' : Set α)
    {q : ℕ} (P : Fin (q + 1) → Set α × Set α) : Prop :=
  M.toMatroid.IsSymmExchangeSeq A B A' B' P ∧
    ∀ i : Fin (q + 1), IsEmbracing M e (P i).1 ∧ IsEmbracing M e (P i).2

/-- Unfolded definition of `IsEmbracingSymmExchangeSeq`. -/
lemma isEmbracingSymmExchangeSeq_def (M : SignedMatroid α) (e : α) (A B A' B' : Set α)
    {q : ℕ} (P : Fin (q + 1) → Set α × Set α) :
    IsEmbracingSymmExchangeSeq M e A B A' B' P =
      (M.toMatroid.IsSymmExchangeSeq A B A' B' P ∧
        ∀ i : Fin (q + 1), IsEmbracing M e (P i).1 ∧ IsEmbracing M e (P i).2) := rfl

@[simp, grind =] lemma isEmbracingSymmExchangeSeq_iff {q : ℕ} {P : Fin (q + 1) → Set α × Set α} :
    IsEmbracingSymmExchangeSeq M e A B A' B' P ↔
      M.toMatroid.IsSymmExchangeSeq A B A' B' P ∧
        ∀ i : Fin (q + 1), IsEmbracing M e (P i).1 ∧ IsEmbracing M e (P i).2 := Iff.rfl

/-- Extracting the underlying unoriented symmetric basis exchange sequence. -/
lemma IsEmbracingSymmExchangeSeq.isSymmExchangeSeq {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : IsEmbracingSymmExchangeSeq M e A B A' B' P) :
    M.toMatroid.IsSymmExchangeSeq A B A' B' P := h.1

/-- Extracting the `e`-embracing step at index `i : Fin q`. -/
lemma IsEmbracingSymmExchangeSeq.step {q : ℕ} {P : Fin (q + 1) → Set α × Set α}
    (h : IsEmbracingSymmExchangeSeq M e A B A' B' P) (i : Fin q) :
    IsEmbracingSymmExchangeStep M e
      (P i.castSucc).1 (P i.castSucc).2 (P i.succ).1 (P i.succ).2 :=
  ⟨h.1.step i, (h.2 i.succ).1, (h.2 i.succ).2⟩

private lemma symmDiff_ncard_eq_two_of_isSymmExchangeStep {N : Matroid α}
    {X₁ Y₁ X₂ Y₂ : Set α} (hX₁ : N.IsBase X₁) (hY₁ : N.IsBase Y₁)
    (hstep : N.IsSymmExchangeStep X₁ Y₁ X₂ Y₂) :
    (symmDiff X₁ X₂).ncard = 2 ∧ (symmDiff Y₁ Y₂).ncard = 2 := by
  rw [Matroid.isSymmExchangeStep_iff] at hstep
  obtain ⟨x, hx, y, hy, rfl, rfl, hX₂, hY₂⟩ := hstep
  have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx.1)
  refine ⟨(symmDiff_ncard_eq_two_iff_exists_exchange hX₁ hX₂).mpr
      ⟨x, ⟨hx.1, fun h ↦ h.elim hxy fun h' ↦ h'.2 rfl⟩, y, ⟨Or.inl rfl, hy.2⟩, rfl⟩,
    (symmDiff_ncard_eq_two_iff_exists_exchange hY₁ hY₂).mpr
      ⟨y, ⟨hy.1, fun h ↦ h.elim hxy.symm fun h' ↦ h'.2 rfl⟩, x, ⟨Or.inl rfl, hx.2⟩, rfl⟩⟩

/-- The left coordinate sequence `fun i ↦ (P i).1` of an `e`-embracing symmetric exchange
sequence is an `e`-embracing exchange sequence from `A` to `A'`. -/
theorem IsEmbracingSymmExchangeSeq.isEmbracingExchangeSeq_left {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : IsEmbracingSymmExchangeSeq M e A B A' B' P) :
    IsEmbracingExchangeSeq M e A A' (fun i ↦ (P i).1) := by
  rw [isEmbracingExchangeSeq_def]
  exact ⟨congr_arg Prod.fst h.1.head_eq, congr_arg Prod.fst h.1.last_eq, fun i ↦ (h.2 i).1,
    fun i ↦ (symmDiff_ncard_eq_two_of_isSymmExchangeStep (h.2 i.castSucc).1.isBase
      (h.2 i.castSucc).2.isBase (h.1.step i)).1⟩

/-- The right coordinate sequence `fun i ↦ (P i).2` of an `e`-embracing symmetric exchange
sequence is an `e`-embracing exchange sequence from `B` to `B'`. -/
theorem IsEmbracingSymmExchangeSeq.isEmbracingExchangeSeq_right {q : ℕ}
    {P : Fin (q + 1) → Set α × Set α} (h : IsEmbracingSymmExchangeSeq M e A B A' B' P) :
    IsEmbracingExchangeSeq M e B B' (fun i ↦ (P i).2) := by
  rw [isEmbracingExchangeSeq_def]
  exact ⟨congr_arg Prod.snd h.1.head_eq, congr_arg Prod.snd h.1.last_eq, fun i ↦ (h.2 i).2,
    fun i ↦ (symmDiff_ncard_eq_two_of_isSymmExchangeStep (h.2 i.castSucc).1.isBase
      (h.2 i.castSucc).2.isBase (h.1.step i)).2⟩

end EmbracingSymmExchange

section StrengtheningProp

universe u v w

/-- **Symmetric embracing strengthening question** (Bérczi–Nádor 2025, Section 3): whether for
every finite signed-circuit oriented matroid `M`, every `e`, and any two `e`-embracing bases
`A, B`, there exists a length-`≤ M.toMatroid.rank` `e`-embracing symmetric exchange sequence from
`(A, B)` to `(B, A)`. -/
@[expose, nolint defsWithUnderscore]
def SymmetricEmbracingStrengthening : Prop :=
  ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
    IsEmbracing M e A → IsEmbracing M e B → ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
      q ≤ M.toMatroid.rank ∧ IsEmbracingSymmExchangeSeq M e A B B A P

/-- Unfolded definition of `SymmetricEmbracingStrengthening`. -/
lemma symmetricEmbracingStrengthening_def :
    SymmetricEmbracingStrengthening.{u} =
      (∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B → ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
          q ≤ M.toMatroid.rank ∧ IsEmbracingSymmExchangeSeq M e A B B A P) := rfl

@[grind =] lemma symmetricEmbracingStrengthening_iff :
    SymmetricEmbracingStrengthening.{u} ↔
      ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B → ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
          q ≤ M.toMatroid.rank ∧ IsEmbracingSymmExchangeSeq M e A B B A P := Iff.rfl

/-- **Affine-disjoint specialization of `SymmetricEmbracingStrengthening`**: restricts to
realizable affine oriented matroids `affineSignedMatroid K v E hE` and disjoint `e`-embracing
bases `A` and `B`. -/
@[expose, nolint defsWithUnderscore]
def SymmetricEmbracingStrengtheningOnAffine : Prop :=
  ∀ (α : Type u) (K : Type v) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V : Type w) [AddCommGroup V] [Module K V] (v : α → V) (E : Set α) (hE : E.Finite)
    (e : α) (A B : Set α), IsEmbracing (affineSignedMatroid K v E hE) e A →
      IsEmbracing (affineSignedMatroid K v E hE) e B → Disjoint A B →
        ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
          q ≤ (affineSignedMatroid K v E hE).toMatroid.rank ∧
            IsEmbracingSymmExchangeSeq (affineSignedMatroid K v E hE) e A B B A P

/-- Unfolded definition of `SymmetricEmbracingStrengtheningOnAffine`. -/
lemma symmetricEmbracingStrengtheningOnAffine_def :
    SymmetricEmbracingStrengtheningOnAffine.{u, v, w} =
      (∀ (α : Type u) (K : Type v) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (V : Type w) [AddCommGroup V] [Module K V] (v : α → V) (E : Set α) (hE : E.Finite)
        (e : α) (A B : Set α), IsEmbracing (affineSignedMatroid K v E hE) e A →
          IsEmbracing (affineSignedMatroid K v E hE) e B → Disjoint A B →
            ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
              q ≤ (affineSignedMatroid K v E hE).toMatroid.rank ∧
                IsEmbracingSymmExchangeSeq (affineSignedMatroid K v E hE) e A B B A P) := rfl

@[grind =] lemma symmetricEmbracingStrengtheningOnAffine_iff :
    SymmetricEmbracingStrengtheningOnAffine.{u, v, w} ↔
      ∀ (α : Type u) (K : Type v) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (V : Type w) [AddCommGroup V] [Module K V] (v : α → V) (E : Set α) (hE : E.Finite)
        (e : α) (A B : Set α), IsEmbracing (affineSignedMatroid K v E hE) e A →
          IsEmbracing (affineSignedMatroid K v E hE) e B → Disjoint A B →
            ∃ (q : ℕ) (P : Fin (q + 1) → Set α × Set α),
              q ≤ (affineSignedMatroid K v E hE).toMatroid.rank ∧
                IsEmbracingSymmExchangeSeq (affineSignedMatroid K v E hE) e A B B A P := Iff.rfl

/-- `SymmetricEmbracingStrengthening` implies its affine-disjoint specialization. -/
theorem SymmetricEmbracingStrengthening.symmetricEmbracingStrengtheningOnAffine
    (h : SymmetricEmbracingStrengthening.{u}) : SymmetricEmbracingStrengtheningOnAffine.{u, v, w} :=
  fun α K _ _ _ _V _ _ v E hE e A B hA hB _ ↦ h α (affineSignedMatroid K v E hE) e A B hA hB

end StrengtheningProp

/-! ### 2. Planar Unit-Circle Geometry and `IsExample32CircleConfig` -/

section PlanarGeometry

/-- Point `(cos θ, sin θ)` on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Unfolded definition of `circlePoint`. -/
lemma circlePoint_def (θ : ℝ) :
    circlePoint θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =] lemma circlePoint_zero (θ : ℝ) : circlePoint θ 0 = Real.cos θ := rfl
@[simp, grind =] lemma circlePoint_one (θ : ℝ) : circlePoint θ 1 = Real.sin θ := rfl

/-- Two-dimensional cross product `p 0 * q 1 - p 1 * q 0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
def det2 (p q : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 * q 1 - p 1 * q 0

/-- Unfolded definition of `det2`. -/
lemma det2_def (p q : EuclideanSpace ℝ (Fin 2)) : det2 p q = p 0 * q 1 - p 1 * q 0 := rfl

/-- Cross product formula for unit-circle points:
`det2 (circlePoint φ) (circlePoint ψ) = Real.sin (ψ - φ)`. -/
theorem det2_circlePoint (φ ψ : ℝ) :
    det2 (circlePoint φ) (circlePoint ψ) = Real.sin (ψ - φ) := by
  rw [det2_def, circlePoint_zero, circlePoint_one, circlePoint_zero, circlePoint_one,
    Real.sin_sub]
  ring

/-- Cyclic 6-point configuration of Example 3.2 on the unit circle: `u, x, y, v, w, z` lie in
strict clockwise order and `-w` lies strictly between `u` and `x` on the circle. -/
@[expose, nolint defsWithUnderscore]
def IsExample32CircleConfig (u x y v w z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ θ : Fin 6 → ℝ,
    u = circlePoint (θ 0) ∧ x = circlePoint (θ 1) ∧ y = circlePoint (θ 2) ∧
    v = circlePoint (θ 3) ∧ w = circlePoint (θ 4) ∧ z = circlePoint (θ 5) ∧
    StrictAnti θ ∧ θ 0 - 2 * Real.pi < θ 5 ∧ θ 1 < θ 4 + Real.pi ∧ θ 4 + Real.pi < θ 0

/-- Unfolded definition of `IsExample32CircleConfig`. -/
lemma isExample32CircleConfig_def (u x y v w z : EuclideanSpace ℝ (Fin 2)) :
    IsExample32CircleConfig u x y v w z =
      (∃ θ : Fin 6 → ℝ,
        u = circlePoint (θ 0) ∧ x = circlePoint (θ 1) ∧ y = circlePoint (θ 2) ∧
        v = circlePoint (θ 3) ∧ w = circlePoint (θ 4) ∧ z = circlePoint (θ 5) ∧
        StrictAnti θ ∧ θ 0 - 2 * Real.pi < θ 5 ∧ θ 1 < θ 4 + Real.pi ∧ θ 4 + Real.pi < θ 0) :=
  rfl

@[grind =]
lemma isExample32CircleConfig_iff (u x y v w z : EuclideanSpace ℝ (Fin 2)) :
    IsExample32CircleConfig u x y v w z ↔
      ∃ θ : Fin 6 → ℝ,
        u = circlePoint (θ 0) ∧ x = circlePoint (θ 1) ∧ y = circlePoint (θ 2) ∧
        v = circlePoint (θ 3) ∧ w = circlePoint (θ 4) ∧ z = circlePoint (θ 5) ∧
        StrictAnti θ ∧ θ 0 - 2 * Real.pi < θ 5 ∧ θ 1 < θ 4 + Real.pi ∧ θ 4 + Real.pi < θ 0 :=
  Iff.rfl

private lemma norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, circlePoint_zero, circlePoint_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every unit-circle point `circlePoint θ` is nonzero. -/
lemma circlePoint_ne_zero (θ : ℝ) : circlePoint θ ≠ 0 := fun h ↦ by
  have hn := norm_circlePoint θ; rw [h, norm_zero] at hn; norm_num at hn

private lemma sin_nonneg_imp_le_pi {δ : ℝ} (h2 : δ < 2 * Real.pi) (hs : 0 ≤ Real.sin δ) :
    δ ≤ Real.pi := by
  by_contra hgt
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < δ - Real.pi) (by linarith)
  rw [Real.sin_sub_pi] at hpos; linarith

private lemma sin_nonpos_imp_pi_le {δ : ℝ} (h0 : 0 < δ) (hs : Real.sin δ ≤ 0) :
    Real.pi ≤ δ := by
  by_contra hlt; have hpos := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith); linarith

private lemma sin_eq_zero_of_Ioo_two_pi {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi)
    (hs : Real.sin δ = 0) : δ = Real.pi :=
  le_antisymm (sin_nonneg_imp_le_pi h2 hs.ge) (sin_nonpos_imp_pi_le h0 hs.le)

/-- Points `circlePoint α` and `circlePoint β` on an open arc of length `< 2π` are distinct. -/
lemma circlePoint_ne_of_arc {α β : ℝ} (h1 : β < α) (h2 : α - 2 * Real.pi < β) :
    circlePoint α ≠ circlePoint β := by
  intro h
  have hsin : Real.sin (α - β) = 0 := by
    have hd := congr_arg (det2 (circlePoint β)) h
    rwa [det2_circlePoint, det2_circlePoint, sub_self, Real.sin_zero] at hd
  have hpi := sin_eq_zero_of_Ioo_two_pi (sub_pos.mpr h1) (by linarith) hsin
  have hc : Real.cos α = Real.cos β := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hs : Real.sin α = Real.sin β := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  have hcos : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [hpi, Real.cos_pi] at hcos; norm_num at hcos

/-- Antipodality criterion for points `circlePoint α` and `circlePoint β` on an open arc of
length `< 2π`. -/
lemma circlePoint_eq_neg_iff {α β : ℝ} (h1 : β < α) (h2 : α - 2 * Real.pi < β) :
    circlePoint α = -circlePoint β ↔ α - β = Real.pi := by
  constructor
  · intro h
    have hc : Real.cos α = -Real.cos β := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have hs : Real.sin α = -Real.sin β := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    exact sin_eq_zero_of_Ioo_two_pi (sub_pos.mpr h1) (by linarith)
      (by rw [Real.sin_sub, hc, hs]; ring)
  · intro h; have ha : α = β + Real.pi := by linarith
    ext i; match i with | 0 => simp [ha, Real.cos_add_pi] | 1 => simp [ha, Real.sin_add_pi]

private lemma det2_linear_comb (a b c : ℝ) (p₁ p₂ p₃ q : EuclideanSpace ℝ (Fin 2)) :
    det2 (a • p₁ + b • p₂ + c • p₃) q = a * det2 p₁ q + b * det2 p₂ q + c * det2 p₃ q := by
  simp only [det2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma circlePoint_sum_det2_eq_zero (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    det2 p₃ p₂ • p₁ + det2 p₁ p₃ • p₂ + det2 p₂ p₁ • p₃ = 0 := by
  ext i; match i with
  | 0 | 1 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, det2_def]; ring

private lemma circlePoint_det2_sum_pos {α β γ : ℝ}
    (hab : β < α) (hbc : γ < β) (hac : α - 2 * Real.pi < γ) :
    0 < det2 (circlePoint γ) (circlePoint β) +
      det2 (circlePoint α) (circlePoint γ) + det2 (circlePoint β) (circlePoint α) := by
  rw [det2_circlePoint, det2_circlePoint, det2_circlePoint]
  let x : ℝ := (α - β) / 2; let y : ℝ := (β - γ) / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hxy_pi : x + y < Real.pi := by dsimp [x, y]; linarith
  have hid : Real.sin (β - γ) + Real.sin (γ - α) + Real.sin (α - β) =
      4 * Real.sin (x + y) * Real.sin x * Real.sin y := by
    rw [show β - γ = 2 * y by dsimp [y]; ring, show α - β = 2 * x by dsimp [x]; ring,
      show γ - α = -(2 * x + 2 * y) by dsimp [x, y]; ring, Real.sin_neg, Real.sin_add,
      Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.cos_two_mul', Real.sin_add]
    linear_combination -2 * Real.sin y * Real.cos y * Real.sin_sq_add_cos_sq x -
      2 * Real.sin x * Real.cos x * Real.sin_sq_add_cos_sq y
  rw [hid]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (by linarith) hxy_pi
  have hs2 := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hs3 := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith)
  positivity

private lemma det2_sub_circlePoint_ne_zero {α β γ : ℝ}
    (hab : β < α) (hbc : γ < β) (hac : α - 2 * Real.pi < γ) :
    det2 (circlePoint β - circlePoint α) (circlePoint γ - circlePoint α) ≠ 0 := by
  rw [show det2 (circlePoint β - circlePoint α) (circlePoint γ - circlePoint α) =
      -(det2 (circlePoint γ) (circlePoint β) + det2 (circlePoint α) (circlePoint γ) +
        det2 (circlePoint β) (circlePoint α)) by simp only [det2_def, PiLp.sub_apply]; ring]
  exact neg_ne_zero.mpr (circlePoint_det2_sum_pos hab hbc hac).ne'

/-- Non-collinear triple `{p₁, p₂, p₃} ⊆ E` is a basis of `affineSignedMatroid ℝ id E hE` of
rank `3`. -/
lemma plane_triple_isBase_of_subset {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : E.Finite)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (hsub : ({p₁, p₂, p₃} : Set _) ⊆ E)
    (hdet : det2 (p₂ - p₁) (p₃ - p₁) ≠ 0) :
    (affineSignedMatroid ℝ id E hE).toMatroid.IsBase {p₁, p₂, p₃} ∧
      (affineSignedMatroid ℝ id E hE).toMatroid.rank = 3 := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, p₂, p₃]
  have hrange : Set.range f = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [f], fun h ↦ h.elim (fun h1 ↦
      ⟨0, h1.symm⟩) (fun h23 ↦ h23.elim (fun h2 ↦ ⟨1, h2.symm⟩) (fun h3 ↦ ⟨2, h3.symm⟩))⟩
  have hli_pair : LinearIndependent ℝ ![p₂ - p₁, p₃ - p₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h0 h1
    have hdet' : (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
      simpa [det2_def] using hdet
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination (p₃ 1 - p₁ 1) * h0 - (p₃ 0 - p₁ 0) * h1 :
        c 0 * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
        hdet'
    · exact (mul_eq_zero.mp (by linear_combination (p₂ 0 - p₁ 0) * h1 - (p₂ 1 - p₁ 1) * h0 :
        c 1 * ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) = 0)).resolve_right
        hdet'
  have haff : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ f 0]
    let e : {x : Fin 3 // x ≠ 0} ≃ Fin 2 := ⟨fun x ↦ if x.1 = 1 then 0 else 1,
      fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩,
      fun ⟨⟨x, hlt⟩, hx⟩ ↦ by match x, hlt with | 0, _ => exact (hx rfl).elim | 1, _ | 2, _ => rfl,
      fun ⟨i, hlt⟩ ↦ by match i, hlt with | 0, _ | 1, _ => rfl⟩
    refine (linearIndependent_equiv' e ?_).mpr hli_pair
    ext ⟨⟨x, hlt⟩, hx⟩; match x, hlt with | 0, _ => exact (hx rfl).elim | 1, _ | 2, _ => simp [e, f]
  have hinj := haff.injective
  have h12 : p₁ ≠ p₂ := fun h ↦ absurd (@hinj 0 1 h) (by decide)
  have h13 : p₁ ≠ p₃ := fun h ↦ absurd (@hinj 0 2 h) (by decide)
  have h23 : p₂ ≠ p₃ := fun h ↦ absurd (@hinj 1 2 h) (by decide)
  have hspanB : affineSpan ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [← hrange, AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one haff,
      Fintype.card_fin, finrank_euclideanSpace_fin]
  have hspanE : affineSpan ℝ (id '' E) = ⊤ := by
    rw [Set.image_id]; exact top_unique (hspanB ▸ affineSpan_mono ℝ hsub)
  have hcard : ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  refine ⟨(affineSignedMatroid_isBase_iff hE hspanE).mpr
    ⟨hsub, hrange ▸ haff.affineIndepOn_id, by rwa [finrank_euclideanSpace_fin]⟩, ?_⟩
  rw [affineSignedMatroid_rank_eq hE hspanE, finrank_euclideanSpace_fin]

private lemma kill_neg_coeff (w₁ w₂ w₃ : ℝ) {d₁ d₃ : ℝ} {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : 0 ≤ w₁) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = 0)
    (hp₂ : p₂ ≠ 0) (hd₁ : d₁ < 0) (hd₃ : d₃ < 0) (heq : w₁ * d₁ + w₃ * d₃ = 0) : False := by
  have h1 : w₁ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hd₁.ne
  have h3 : w₃ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hd₃.ne
  have h2 : w₂ = 1 := by linarith
  rw [h1, h2, h3, zero_smul, one_smul, zero_smul, zero_add, add_zero] at hcomb
  exact hp₂ hcomb

/-- Angular criterion for `0` lying in the convex hull of an ordered triple on the unit circle. -/
lemma zero_mem_convexHull_circleTriple_iff {α β γ : ℝ}
    (hab : β < α) (hbc : γ < β) (hac : α - 2 * Real.pi < γ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ {circlePoint α, circlePoint β, circlePoint γ} ↔
      α - β ≤ Real.pi ∧ β - γ ≤ Real.pi ∧ Real.pi ≤ α - γ := by
  let p₁ := circlePoint α; let p₂ := circlePoint β; let p₃ := circlePoint γ
  let c₁ := det2 p₃ p₂; let c₂ := det2 p₁ p₃; let c₃ := det2 p₂ p₁
  have hc₁ : c₁ = Real.sin (β - γ) := det2_circlePoint γ β
  have hc₂ : c₂ = -Real.sin (α - γ) := by
    rw [show c₂ = det2 (circlePoint α) (circlePoint γ) from rfl, det2_circlePoint,
      show γ - α = -(α - γ) by ring, Real.sin_neg]
  have hc₃ : c₃ = Real.sin (α - β) := det2_circlePoint β α
  have hsum_pos : 0 < c₁ + c₂ + c₃ := circlePoint_det2_sum_pos hab hbc hac
  constructor
  · intro h0
    have h12 := circlePoint_ne_of_arc hab (by linarith)
    have h13 := circlePoint_ne_of_arc (by linarith) hac
    have h23 := circlePoint_ne_of_arc hbc (by linarith)
    classical
    let s : Finset (EuclideanSpace ℝ (Fin 2)) := {p₁, p₂, p₃}
    obtain ⟨μ, hμ_nn, hμ_sum, hμ_comb⟩ := Finset.mem_convexHull'.mp
      ((by simp [s] : (s : Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₂, p₃}) ▸ h0)
    let a := μ p₁; let b := μ p₂; let c := μ p₃
    have ha0 : 0 ≤ a := hμ_nn p₁ (by simp [s]); have hb0 : 0 ≤ b := hμ_nn p₂ (by simp [s])
    have hc0 : 0 ≤ c := hμ_nn p₃ (by simp [s])
    have hp₁_not : p₁ ∉ ({p₂, p₃} : Finset _) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact h.elim h12 h13
    have hp₂_not : p₂ ∉ ({p₃} : Finset _) := by
      intro h; simp only [Finset.mem_singleton] at h; exact h23 h
    have habc_sum : a + b + c = 1 := by
      simpa [s, a, b, c, Finset.sum_insert hp₁_not, Finset.sum_insert hp₂_not, add_assoc] using
        hμ_sum
    have habc_comb : a • p₁ + b • p₂ + c • p₃ = 0 := by
      simpa [s, a, b, c, Finset.sum_insert hp₁_not, Finset.sum_insert hp₂_not, add_assoc] using
        hμ_comb
    have hd_q : ∀ q, a * det2 p₁ q + b * det2 p₂ q + c * det2 p₃ q = 0 := fun q ↦ by
      have hd := congr_arg (fun v ↦ det2 v q) habc_comb
      rw [det2_linear_comb] at hd; simpa [det2_def] using hd
    have hq1 : b * c₃ + c * (-c₂) = 0 := by
      have h := hd_q p₁
      rw [show det2 p₁ p₁ = 0 by simp [det2_def]; ring,
        show det2 p₃ p₁ = -c₂ by simp only [c₂, det2_def]; ring] at h; linarith
    have hq2 : a * (-c₃) + c * c₁ = 0 := by
      have h := hd_q p₂
      rw [show det2 p₂ p₂ = 0 by simp [det2_def]; ring,
        show det2 p₁ p₂ = -c₃ by simp only [c₃, det2_def]; ring] at h; linarith
    have hq3 : a * c₂ + b * (-c₁) = 0 := by
      have h := hd_q p₃
      rw [show det2 p₃ p₃ = 0 by simp [det2_def]; ring,
        show det2 p₂ p₃ = -c₁ by simp only [c₁, det2_def]; ring] at h; linarith
    have hc₁_nn : 0 ≤ c₁ := by
      by_contra hlt; have hn : c₁ < 0 := lt_of_not_ge hlt
      have hbg : Real.pi < β - γ := lt_of_not_ge fun h ↦
        hn.not_ge (hc₁ ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h)
      have hc₃_pos : 0 < c₃ := hc₃ ▸ Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact kill_neg_coeff a b c ha0 hc0 habc_sum habc_comb (circlePoint_ne_zero β)
        (neg_lt_zero.mpr hc₃_pos) hn hq2
    have hc₂_nn : 0 ≤ c₂ := by
      by_contra hlt; have hn : c₂ < 0 := lt_of_not_ge hlt
      have hag : α - γ < Real.pi := by
        by_contra hle
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α - γ - Real.pi)
          (by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      have hc₁_pos : 0 < c₁ := hc₁ ▸ Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact kill_neg_coeff a c b ha0 hb0 (by linarith)
        (by rw [show a • p₁ + c • p₃ + b • p₂ = a • p₁ + b • p₂ + c • p₃ by abel]; exact habc_comb)
        (circlePoint_ne_zero γ) hn (neg_lt_zero.mpr hc₁_pos) hq3
    have hc₃_nn : 0 ≤ c₃ := by
      by_contra hlt; have hn : c₃ < 0 := lt_of_not_ge hlt
      have hab_gt : Real.pi < α - β := lt_of_not_ge fun h ↦
        hn.not_ge (hc₃ ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h)
      have hc₂_pos : 0 < c₂ := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - γ - Real.pi) (by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      exact kill_neg_coeff b a c hb0 hc0 (by linarith)
        (by rw [show b • p₂ + a • p₁ + c • p₃ = a • p₁ + b • p₂ + c • p₃ by abel]; exact habc_comb)
        (circlePoint_ne_zero α) hn (neg_lt_zero.mpr hc₂_pos) hq1
    exact ⟨sin_nonneg_imp_le_pi (by linarith) (hc₃ ▸ hc₃_nn),
      sin_nonneg_imp_le_pi (by linarith) (hc₁ ▸ hc₁_nn),
      sin_nonpos_imp_pi_le (by linarith) (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    have hc₁_nn : 0 ≤ c₁ := hc₁ ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2
    have hc₂_nn : 0 ≤ c₂ := by
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α - γ - Real.pi)
        (by linarith)
      rw [Real.sin_sub_pi] at hpos; linarith
    have hc₃_nn : 0 ≤ c₃ := hc₃ ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h1
    let S := c₁ + c₂ + c₃
    refine mem_convexHull_of_exists_fintype (![c₁ / S, c₂ / S, c₃ / S] : Fin 3 → ℝ)
      ![p₁, p₂, p₃] ?_ ?_ ?_ ?_
    · intro i; match i with
      | 0 => exact div_nonneg hc₁_nn hsum_pos.le
      | 1 => exact div_nonneg hc₂_nn hsum_pos.le
      | 2 => exact div_nonneg hc₃_nn hsum_pos.le
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hne : S ≠ 0 := hsum_pos.ne'; field_simp [S]; ring
    · intro i; match i with | 0 | 1 | 2 => simp [p₁, p₂, p₃]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hvec : (c₁ / S) • p₁ + (c₂ / S) • p₂ + (c₃ / S) • p₃ =
          S⁻¹ • (c₁ • p₁ + c₂ • p₂ + c₃ • p₃) := by simp only [div_eq_inv_mul, mul_smul, smul_add]
      rw [hvec, circlePoint_sum_det2_eq_zero, smul_zero]

private lemma abs_det2_div_lt {q v : EuclideanSpace ℝ (Fin 2)} {D M r wmin : ℝ}
    (hM : 0 < M) (hq : ‖q‖ < r)
    (hM_bd : (|v 0| + |v 1|) / |D| ≤ M) (hr : r = wmin / (2 * M)) :
    |det2 q v / D| < wmin / 2 := by
  have hq0 : |q 0| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 0
  have hq1 : |q 1| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 1
  have hnum : |det2 q v| ≤ ‖q‖ * (|v 0| + |v 1|) := by
    calc |det2 q v| = |q 0 * v 1 - q 1 * v 0| := rfl
      _ ≤ |q 0 * v 1| + |q 1 * v 0| := abs_sub _ _
      _ = |q 0| * |v 1| + |q 1| * |v 0| := by rw [abs_mul, abs_mul]
      _ ≤ ‖q‖ * |v 1| + ‖q‖ * |v 0| := by gcongr
      _ = ‖q‖ * (|v 0| + |v 1|) := by ring
  rw [abs_div]
  calc |det2 q v| / |D| ≤ (‖q‖ * (|v 0| + |v 1|)) / |D| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg D)
    _ = ‖q‖ * ((|v 0| + |v 1|) / |D|) := (mul_div_assoc' _ _ _).symm
    _ ≤ ‖q‖ * M := by gcongr
    _ < r * M := mul_lt_mul_of_pos_right hq hM
    _ = wmin / 2 := by rw [hr]; field_simp [hM.ne']

/-- A strictly positive affine-independent convex combination summing to `0` places `0` in the
interior of `convexHull ℝ {p₁, p₂, p₃}`. -/
lemma mem_interior_convexHull_of_pos_comb {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    {w₁ w₂ w₃ : ℝ} (hdet : det2 (p₂ - p₁) (p₃ - p₁) ≠ 0)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {p₁, p₂, p₃} ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {p₁, p₂, p₃}) := by
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {p₁, p₂, p₃} :=
    mem_convexHull_of_exists_fintype (![w₁, w₂, w₃] : Fin 3 → ℝ) ![p₁, p₂, p₃]
      (fun i ↦ by match i with | 0 => exact hw₁.le | 1 => exact hw₂.le | 2 => exact hw₃.le)
      (by simp [Fin.sum_univ_three, hsum]) (fun i ↦ by fin_cases i <;> simp)
      (by simpa [Fin.sum_univ_three] using hcomb)
  refine ⟨hmem0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
  let u₂ := p₂ - p₁; let u₃ := p₃ - p₁; let D := det2 u₂ u₃
  let M : ℝ := (|u₂ 0| + |u₂ 1| + |u₃ 0| + |u₃ 1| + 1) / |D|
  have hD : D ≠ 0 := hdet; have hM : 0 < M := by positivity
  let wmin : ℝ := min w₁ (min w₂ w₃)
  have hwmin : 0 < wmin := lt_min hw₁ (lt_min hw₂ hw₃)
  let r : ℝ := wmin / (2 * M)
  refine ⟨r, by positivity, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hq
  let a₂ : ℝ := det2 q u₃ / D; let a₃ : ℝ := det2 u₂ q / D
  have ha₂_abs : |a₂| < wmin / 2 := abs_det2_div_lt hM hq
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg (u₂ 0), abs_nonneg (u₂ 1)]) (abs_nonneg D))
    rfl
  have ha₃_abs : |a₃| < wmin / 2 := by
    have hflip : det2 u₂ q = -det2 q u₂ := by simp only [det2_def]; ring
    rw [show a₃ = -(det2 q u₂ / D) by dsimp [a₃]; rw [hflip, neg_div], abs_neg]
    exact abs_det2_div_lt hM hq
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg (u₃ 0), abs_nonneg (u₃ 1)])
        (abs_nonneg D)) rfl
  have ha₂_b := abs_lt.mp ha₂_abs; have ha₃_b := abs_lt.mp ha₃_abs
  have hw₁_ge : wmin ≤ w₁ := min_le_left _ _
  have hw₂_ge : wmin ≤ w₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hw₃_ge : wmin ≤ w₃ := (min_le_right _ _).trans (min_le_right _ _)
  let c₁ := w₁ - a₂ - a₃; let c₂ := w₂ + a₂; let c₃ := w₃ + a₃
  refine mem_convexHull_of_exists_fintype (![c₁, c₂, c₃] : Fin 3 → ℝ) ![p₁, p₂, p₃] ?_ ?_ ?_ ?_
  · intro i; match i with
    | 0 => dsimp [c₁]; linarith
    | 1 => dsimp [c₂]; linarith
    | 2 => dsimp [c₃]; linarith
  · simp [Fin.sum_univ_three, c₁, c₂, c₃]; linarith
  · intro i; fin_cases i <;> simp
  · have hq_rep : a₂ • u₂ + a₃ • u₃ = q := by
      ext k; match k with
      | 0 | 1 =>
        dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a₂, a₃]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
        dsimp only [D, det2_def]; ring
    have hfull : c₁ • p₁ + c₂ • p₂ + c₃ • p₃ = q := by
      calc c₁ • p₁ + c₂ • p₂ + c₃ • p₃
          = (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) + (a₂ • (p₂ - p₁) + a₃ • (p₃ - p₁)) := by
            ext k; simp only [c₁, c₂, c₃, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]; ring
        _ = q := by rw [hcomb, zero_add]; exact hq_rep
    simpa [Fin.sum_univ_three] using hfull

private lemma not_mem_interior_of_det2_neg (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hneg : p₂ = -p₁) (hpos : 0 < det2 p₁ p₃) (hp₃_norm : ‖p₃‖ = 1)
    (hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {p₁, p₂, p₃})) : False := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ det2 p₁ p} :=
    fun p hp q hq a b _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, det2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        at hp hq ⊢; nlinarith
  have hsub : convexHull ℝ {p₁, p₂, p₃} ⊆ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ det2 p₁ p} := by
    refine convexHull_min ?_ hconv
    intro q hq; rcases hq with hq | hq | hq
    · rw [hq]; simp only [Set.mem_ofPred_eq, det2_def]; linarith [mul_comm (p₁ 0) (p₁ 1)]
    · rw [hq, hneg]; simp only [Set.mem_ofPred_eq, det2_def, PiLp.neg_apply]
      linarith [mul_comm (p₁ 0) (p₁ 1)]
    · rw [hq]; exact hpos.le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let p : EuclideanSpace ℝ (Fin 2) := (-(r / 2)) • p₃
  have hp_ball : p ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hp₃_norm,
      mul_one, abs_neg, abs_of_pos (half_pos hr)]; linarith
  have hp_ge : 0 ≤ det2 p₁ p := hsub (hball hp_ball)
  have hp_eq : det2 p₁ p = -(r / 2) * det2 p₁ p₃ := by
    simp only [p, det2_def, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hp_eq] at hp_ge; nlinarith

/-- In any `IsExample32CircleConfig u x y v w z`, if `0` lies in the interior of both triangles
`convexHull ℝ {u, v, w}` and `convexHull ℝ {x, y, z}`, then `u ≠ -v` and `y ≠ -z`. -/
theorem IsExample32CircleConfig.ne_neg_of_mem_interior
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {u, v, w}))
    (hB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {x, y, z})) :
    u ≠ -v ∧ y ≠ -z := by
  obtain ⟨θ, rfl, rfl, rfl, rfl, rfl, rfl, hanti, h2pi, h14, h40⟩ := hcfg
  refine ⟨fun huv ↦ ?_, fun hyz ↦ ?_⟩
  · have h54 : θ 5 < θ 4 := hanti (by decide : (4 : Fin 6) < 5)
    have hw_pos : 0 < det2 (circlePoint (θ 0)) (circlePoint (θ 4)) := by
      rw [det2_circlePoint, show θ 4 - θ 0 = -(θ 0 - θ 4) by ring, Real.sin_neg]
      have hpos :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ 0 - θ 4 - Real.pi) (by linarith)
      rw [Real.sin_sub_pi] at hpos; linarith
    exact not_mem_interior_of_det2_neg (circlePoint (θ 0)) (circlePoint (θ 3))
      (circlePoint (θ 4)) (neg_eq_iff_eq_neg.mp huv.symm) hw_pos (norm_circlePoint (θ 4)) hA
  · have h12 := hanti (by decide : (1 : Fin 6) < 2); have h42 := hanti (by decide : (2 : Fin 6) < 4)
    have hx_pos : 0 < det2 (circlePoint (θ 2)) (circlePoint (θ 1)) := by
      rw [det2_circlePoint]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hB' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ
        {circlePoint (θ 2), circlePoint (θ 5), circlePoint (θ 1)}) := by
      rwa [Set.insert_comm (circlePoint (θ 1)), Set.pair_comm (circlePoint (θ 1))] at hB
    exact not_mem_interior_of_det2_neg (circlePoint (θ 2)) (circlePoint (θ 5))
      (circlePoint (θ 1)) (neg_eq_iff_eq_neg.mp hyz.symm) hx_pos (norm_circlePoint (θ 1)) hB'

/-- Distinctness of cyclic points `circlePoint (θ i)` and `circlePoint (θ j)` for `i < j`. -/
lemma example32_ne_of_lt {θ : Fin 6 → ℝ} (hanti : StrictAnti θ)
    (h2pi : θ 0 - 2 * Real.pi < θ 5) {i j : Fin 6} (hij : i < j) :
    circlePoint (θ i) ≠ circlePoint (θ j) :=
  circlePoint_ne_of_arc (hanti hij) (by
    have hi0 : θ i ≤ θ 0 := hanti.antitone (Fin.zero_le i)
    have h5j : θ 5 ≤ θ j := hanti.antitone (Fin.le_last j)
    linarith)

/-- Any ordered triple `i < j < k` in an Example 3.2 circle configuration forms a basis of rank `3`
in `affineSignedMatroid ℝ id E hE`. -/
lemma example32_isBase_of_lt {θ : Fin 6 → ℝ} (hanti : StrictAnti θ)
    (h2pi : θ 0 - 2 * Real.pi < θ 5) {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : E.Finite)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (hsub : ({circlePoint (θ i), circlePoint (θ j), circlePoint (θ k)} : Set _) ⊆ E) :
    (affineSignedMatroid ℝ id E hE).toMatroid.IsBase
        {circlePoint (θ i), circlePoint (θ j), circlePoint (θ k)} ∧
      (affineSignedMatroid ℝ id E hE).toMatroid.rank = 3 :=
  plane_triple_isBase_of_subset hE hsub (det2_sub_circlePoint_ne_zero (hanti hij) (hanti hjk) (by
    have hi0 : θ i ≤ θ 0 := hanti.antitone (Fin.zero_le i)
    have h5k : θ 5 ≤ θ k := hanti.antitone (Fin.le_last k)
    linarith))

/-- In any `IsExample32CircleConfig u x y v w z` with `0 ∈ convexHull ℝ {u, v, w}` and
`0 ∈ convexHull ℝ {x, y, z}`, `{u, v, w}` and `{x, y, z}` are disjoint `0`-embracing bases of rank
`3` in `affineSignedMatroid ℝ id E hE`. -/
theorem IsExample32CircleConfig.embracing_bases
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {u, v, w})
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {x, y, z})
    (hE : Set.Finite (insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z}))) :
    let E := insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z})
    let M := affineSignedMatroid ℝ id E hE
    M.toMatroid.rank = 3 ∧ Disjoint ({u, v, w} : Set _) {x, y, z} ∧
      IsEmbracing M 0 {u, v, w} ∧ IsEmbracing M 0 {x, y, z} := by
  intro E M
  obtain ⟨θ, rfl, rfl, rfl, rfl, rfl, rfl, hanti, h2pi, -, -⟩ := hcfg
  obtain ⟨hbA, hrk⟩ := example32_isBase_of_lt hanti h2pi hE (by decide : (0 : Fin 6) < 3)
    (by decide : (3 : Fin 6) < 4) (fun _ ha ↦ mem_insert_of_mem 0 (Or.inl ha))
  obtain ⟨hbB, -⟩ := example32_isBase_of_lt hanti h2pi hE (by decide : (1 : Fin 6) < 2)
    (by decide : (2 : Fin 6) < 5) (fun _ ha ↦ mem_insert_of_mem 0 (Or.inr ha))
  have hne : ∀ {i j : Fin 6}, i < j → circlePoint (θ i) ≠ circlePoint (θ j) :=
    example32_ne_of_lt hanti h2pi
  have hdisj : Disjoint ({circlePoint (θ 0), circlePoint (θ 3), circlePoint (θ 4)} : Set _)
      {circlePoint (θ 1), circlePoint (θ 2), circlePoint (θ 5)} := by
    rw [Set.disjoint_left]; rintro a (rfl | rfl | rfl) (h1 | h2 | h3)
    exacts [hne (by decide : (0 : Fin 6) < 1) h1, hne (by decide : (0 : Fin 6) < 2) h2,
      hne (by decide : (0 : Fin 6) < 5) h3, hne (by decide : (1 : Fin 6) < 3) h1.symm,
      hne (by decide : (2 : Fin 6) < 3) h2.symm, hne (by decide : (3 : Fin 6) < 5) h3,
      hne (by decide : (1 : Fin 6) < 4) h1.symm, hne (by decide : (2 : Fin 6) < 4) h2.symm,
      hne (by decide : (4 : Fin 6) < 5) h3]
  have h0_mem : ∀ {i j k : Fin 6}, (0 : EuclideanSpace ℝ (Fin 2)) ∈
      E \ {circlePoint (θ i), circlePoint (θ j), circlePoint (θ k)} := fun {i j k} ↦
    ⟨mem_insert 0 _, by rintro (h | h | h); exacts
      [circlePoint_ne_zero (θ i) h.symm, circlePoint_ne_zero (θ j) h.symm,
        circlePoint_ne_zero (θ k) h.symm]⟩
  exact ⟨hrk, hdisj,
    (affineSignedMatroid_isEmbracing_iff hE).mpr ⟨hbA, h0_mem, by simpa using hA0⟩,
    (affineSignedMatroid_isEmbracing_iff hE).mpr ⟨hbB, h0_mem, by simpa using hB0⟩⟩

end PlanarGeometry

end Papers.arxiv_2511_14526

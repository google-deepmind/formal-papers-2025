module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_17698.LatticeSeams

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

/-!
# Triangular Lattice (Polyiamond) Helicoid Tensor Networks

This module formalizes the triangular-lattice (polyiamond) helicoid tensor network contraction
and modular enumeration from Subsection 5.1 of *Solving Tiling Enumeration Problems by Tensor
Network Contractions* (`arXiv:2503.17698`).

## Main declarations

* `UpTriTile`, `DownTriTile`, `TriEvenState`, `TriOddState`, `triRotate`, `triInitialState`.
* `triStepUp`, `triStepDown`, `triStepPair`, `triStepUp_eq_mul_matrix`,
  `triStepDown_eq_mul_matrix`, `triStepPair_eq_mul_sliceMatrix`.
* `TriHelicoidTiling`, `triTilingSuccEquiv`, `iterated_triStepPair_eq_sum_weight`,
  `intCast_iterated_triStepPair_zmod`.
* `polyiamondUpWeight`, `polyiamondDownWeight`, `sum_weight_polyiamond_eq_five`,
  `nonempty_triHelicoidTiling_polyiamond`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Subsection 5.1 ("Variants of tile shape", lines 1827–1891).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Part 1: Triangular (Polyiamond) Helicoid Tensor Network -/

/-- An upward-pointing unit equilateral triangular Wang-type tile over three directional edge
alphabets `(Θ, S, Γ)`, carrying characters on its left-slanted (`Θ`), horizontal bottom (`S`),
and right-slanted (`Γ`) edges. -/
@[ext]
structure UpTriTile (Θ S Γ : Type*) where
  /-- Edge label along the `/`-slanted left edge (`α₁`). -/
  leftSlant : Θ
  /-- Edge label along the horizontal bottom edge (`b₁`). -/
  bottom : S
  /-- Edge label along the `\`-slanted right edge (`γ₁`). -/
  rightSlant : Γ

/-- Canonical equivalence between `UpTriTile Θ S Γ` and `Θ × S × Γ`. -/
def UpTriTile.equivProd (Θ S Γ : Type*) : UpTriTile Θ S Γ ≃ Θ × S × Γ where
  toFun t := (t.leftSlant, t.bottom, t.rightSlant)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
@[simp, grind =] lemma UpTriTile.equivProd_apply {Θ S Γ : Type*} (t : UpTriTile Θ S Γ) :
    UpTriTile.equivProd Θ S Γ t = (t.leftSlant, t.bottom, t.rightSlant) := rfl
@[simp, grind =] lemma UpTriTile.equivProd_symm_apply {Θ S Γ : Type*} (p : Θ × S × Γ) :
    (UpTriTile.equivProd Θ S Γ).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Finite enumeration of upward triangular Wang-type tiles over finite directional alphabets. -/
instance instFintypeUpTriTile {Θ S Γ : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] :
    Fintype (UpTriTile Θ S Γ) :=
  Fintype.ofEquiv (Θ × S × Γ) (UpTriTile.equivProd Θ S Γ).symm

/-- A downward-pointing unit equilateral triangular Wang-type tile over three directional edge
alphabets `(Θ, S, Γ)`, carrying characters on its left-slanted (`Γ`), horizontal top (`S`),
and right-slanted (`Θ`) edges. -/
@[ext]
structure DownTriTile (Θ S Γ : Type*) where
  /-- Edge label along the `\`-slanted left edge (`γ₁`). -/
  leftSlant : Γ
  /-- Edge label along the horizontal top edge (`a₁`). -/
  top : S
  /-- Edge label along the `/`-slanted right edge (`α₂`). -/
  rightSlant : Θ

/-- Canonical equivalence between `DownTriTile Θ S Γ` and `Γ × S × Θ`. -/
def DownTriTile.equivProd (Θ S Γ : Type*) : DownTriTile Θ S Γ ≃ Γ × S × Θ where
  toFun t := (t.leftSlant, t.top, t.rightSlant)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
@[simp, grind =] lemma DownTriTile.equivProd_apply {Θ S Γ : Type*} (t : DownTriTile Θ S Γ) :
    DownTriTile.equivProd Θ S Γ t = (t.leftSlant, t.top, t.rightSlant) := rfl
@[simp, grind =] lemma DownTriTile.equivProd_symm_apply {Θ S Γ : Type*} (p : Γ × S × Θ) :
    (DownTriTile.equivProd Θ S Γ).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Finite enumeration of downward triangular Wang-type tiles over finite directional alphabets. -/
instance instFintypeDownTriTile {Θ S Γ : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] :
    Fintype (DownTriTile Θ S Γ) :=
  Fintype.ofEquiv (Γ × S × Θ) (DownTriTile.equivProd Θ S Γ).symm

/-- Even (upward-ready) helicoid frontier state tensor `(α₁, a₁, ..., a_l) ↦ K` of circumference
`l` on the triangular lattice. -/
abbrev TriEvenState (Θ S : Type*) (l : ℕ) (K : Type*) : Type _ := (Θ × (Fin l → S)) → K

/-- Odd (downward-ready) intermediate helicoid frontier state tensor
`(γ₁, (a₁, ..., a_l), b₁) ↦ K` of circumference `l`. -/
abbrev TriOddState (S Γ : Type*) (l : ℕ) (K : Type*) : Type _ := (Γ × (Fin l → S) × S) → K

/-- Left index rotation on horizontal seam words of circumference `l + 1`, dropping `a 0` and
appending the new bottom character `b₁` at the end. -/
def triRotate {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b₁ : S) : Fin (l + 1) → S :=
  Fin.snoc (Fin.tail a) b₁
lemma triRotate_def {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b₁ : S) :
    triRotate a b₁ = Fin.snoc (Fin.tail a) b₁ := rfl
@[simp, grind =] lemma triRotate_castSucc {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b₁ : S)
    (i : Fin l) : triRotate a b₁ i.castSucc = a i.succ := by simp [triRotate, Fin.tail]
@[simp, grind =] lemma triRotate_last {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b₁ : S) :
    triRotate a b₁ (Fin.last l) = b₁ := by simp [triRotate]

/-- Characterizes `a 0 = a₀ ∧ triRotate a b₁ = a'` uniquely by reconstructing
`a = Fin.cons a₀ (Fin.init a')` and `b₁ = a' (Fin.last l)`. -/
lemma triRotate_eq_iff {S : Type*} {l : ℕ} {a a' : Fin (l + 1) → S} {a₀ b₁ : S} :
    a 0 = a₀ ∧ triRotate a b₁ = a' ↔
      a = Fin.cons a₀ (Fin.init a') ∧ b₁ = a' (Fin.last l) := by
  constructor
  · rintro ⟨ha0, hrot⟩
    have htail : Fin.tail a = Fin.init a' := by rw [← hrot, triRotate, Fin.init_snoc]
    have hlast : b₁ = a' (Fin.last l) := by rw [← hrot, triRotate_last]
    refine ⟨?_, hlast⟩; rw [← Fin.cons_self_tail a, ha0, htail]
  · rintro ⟨rfl, rfl⟩; exact ⟨Fin.cons_zero _ _, by simp [triRotate]⟩

/-- Initial basis state tensor `δ_{(sharpΘ, const sharpS)}` for a triangular helicoid with uniform
top boundary labels `(sharpΘ, sharpS)`. -/
noncomputable def triInitialState {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) : TriEvenState Θ S l K :=
  fun s ↦ by classical exact if s = (sharpΘ, fun _ ↦ sharpS) then 1 else 0
lemma triInitialState_def {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) [DecidableEq Θ] [DecidableEq S] (s : Θ × (Fin l → S)) :
    triInitialState sharpΘ sharpS s = (if s = (sharpΘ, fun _ ↦ sharpS) then (1 : K) else 0) := by
  unfold triInitialState; congr
@[simp, grind =] lemma triInitialState_self {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) :
    triInitialState (l := l) (K := K) sharpΘ sharpS (sharpΘ, fun _ ↦ sharpS) = 1 := by
  simp [triInitialState]
lemma triInitialState_of_ne {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    {sharpΘ : Θ} {sharpS : S} {s : Θ × (Fin l → S)} (hs : s ≠ (sharpΘ, fun _ ↦ sharpS)) :
    triInitialState (K := K) sharpΘ sharpS s = 0 := by simp [triInitialState, hs]

/-- Upward half-step contraction operator placing an upward unit triangle: contracts `α₁ : Θ`,
exposes `γ₁ : Γ`, and appends `b₁ : S`. -/
def triStepUp {Θ S Γ K : Type*} [Fintype Θ] [CommSemiring K] {l : ℕ}
    (W : TriEvenState Θ S l K) (T_up : UpTriTile Θ S Γ → K) : TriOddState S Γ l K :=
  fun s ↦ ∑ α₁ : Θ, W (α₁, s.2.1) * T_up ⟨α₁, s.2.2, s.1⟩
lemma triStepUp_def {Θ S Γ K : Type*} [Fintype Θ] [CommSemiring K] {l : ℕ}
    (W : TriEvenState Θ S l K) (T_up : UpTriTile Θ S Γ → K) :
    triStepUp W T_up = fun s ↦ ∑ α₁ : Θ, W (α₁, s.2.1) * T_up ⟨α₁, s.2.2, s.1⟩ := rfl
@[simp, grind =] lemma triStepUp_apply {Θ S Γ K : Type*} [Fintype Θ] [CommSemiring K] {l : ℕ}
    (W : TriEvenState Θ S l K) (T_up : UpTriTile Θ S Γ → K) (γ₁ : Γ) (a : Fin l → S) (b₁ : S) :
    triStepUp W T_up (γ₁, a, b₁) = ∑ α₁ : Θ, W (α₁, a) * T_up ⟨α₁, b₁, γ₁⟩ := rfl

/-- Downward half-step contraction operator on circumference `l + 1` placing a downward unit
triangle: contracts `(γ₁, a₀)` against `T_dn`, exposes `α₂ : Θ`, and shifts `(a₁, ..., a_l, b₁)`
into the output `Fin (l + 1) → S` frontier. -/
def triStepDown {Θ S Γ K : Type*} [Fintype S] [Fintype Γ] [CommSemiring K] {l : ℕ}
    (W' : TriOddState S Γ (l + 1) K) (T_dn : DownTriTile Θ S Γ → K) :
    TriEvenState Θ S (l + 1) K :=
  fun s ↦
    ∑ γ₁ : Γ, ∑ a₀ : S,
      W' (γ₁, Fin.cons a₀ (Fin.init s.2), s.2 (Fin.last l)) * T_dn ⟨γ₁, a₀, s.1⟩
lemma triStepDown_def {Θ S Γ K : Type*} [Fintype S] [Fintype Γ] [CommSemiring K] {l : ℕ}
    (W' : TriOddState S Γ (l + 1) K) (T_dn : DownTriTile Θ S Γ → K) :
    triStepDown W' T_dn = fun s ↦
      ∑ γ₁ : Γ, ∑ a₀ : S,
        W' (γ₁, Fin.cons a₀ (Fin.init s.2), s.2 (Fin.last l)) * T_dn ⟨γ₁, a₀, s.1⟩ := rfl
@[simp, grind =] lemma triStepDown_apply {Θ S Γ K : Type*} [Fintype S] [Fintype Γ]
    [CommSemiring K] {l : ℕ} (W' : TriOddState S Γ (l + 1) K) (T_dn : DownTriTile Θ S Γ → K)
    (α₂ : Θ) (a' : Fin (l + 1) → S) :
    triStepDown W' T_dn (α₂, a') =
      ∑ γ₁ : Γ, ∑ a₀ : S,
        W' (γ₁, Fin.cons a₀ (Fin.init a'), a' (Fin.last l)) * T_dn ⟨γ₁, a₀, α₂⟩ := rfl

/-- Equivalence between `triStepDown` and summing over all pre-step odd states `(γ₁, a, b₁)` whose
rotated horizontal frontier `triRotate a b₁` equals `a'`. -/
theorem triStepDown_eq_sum_triRotate {Θ S Γ K : Type*} [Fintype S] [Fintype Γ] [DecidableEq S]
    [CommSemiring K] {l : ℕ} (W' : TriOddState S Γ (l + 1) K) (T_dn : DownTriTile Θ S Γ → K)
    (α₂ : Θ) (a' : Fin (l + 1) → S) :
    triStepDown W' T_dn (α₂, a') =
      ∑ γ₁ : Γ, ∑ a : Fin (l + 1) → S, ∑ b₁ : S,
        if triRotate a b₁ = a' then W' (γ₁, a, b₁) * T_dn ⟨γ₁, a 0, α₂⟩ else 0 := by
  rw [triStepDown_apply]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  have hsum :
      (∑ a : Fin (l + 1) → S, ∑ b₁ : S,
        if triRotate a b₁ = a' then W' (γ₁, a, b₁) * T_dn ⟨γ₁, a 0, α₂⟩ else (0 : K)) =
      ∑ a₀ : S, ∑ a : Fin (l + 1) → S, ∑ b₁ : S,
        if a 0 = a₀ ∧ triRotate a b₁ = a' then W' (γ₁, a, b₁) * T_dn ⟨γ₁, a₀, α₂⟩ else (0 : K) := by
    symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ by simp [ite_and]
  rw [hsum]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  simp_rw [triRotate_eq_iff, ← Fintype.sum_prod_type']; symm
  let p₀ : (Fin (l + 1) → S) × S := (Fin.cons a₀ (Fin.init a'), a' (Fin.last l))
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · rintro ⟨a, b₁⟩ _ hne; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hne rfl).elim
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Combined rhombus-pair contraction step placing an upward triangle followed by a downward
triangle and rotating `b₁` to the end of the circumference-`(l + 1)` horizontal frontier. -/
def triStepPair {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] [CommSemiring K] {l : ℕ}
    (W : TriEvenState Θ S (l + 1) K) (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) :
    TriEvenState Θ S (l + 1) K :=
  triStepDown (triStepUp W T_up) T_dn
lemma triStepPair_def {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] [CommSemiring K]
    {l : ℕ} (W : TriEvenState Θ S (l + 1) K) (T_up : UpTriTile Θ S Γ → K)
    (T_dn : DownTriTile Θ S Γ → K) :
    triStepPair W T_up T_dn = triStepDown (triStepUp W T_up) T_dn := rfl
lemma triStepPair_apply {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] [CommSemiring K]
    {l : ℕ} (W : TriEvenState Θ S (l + 1) K) (T_up : UpTriTile Θ S Γ → K)
    (T_dn : DownTriTile Θ S Γ → K) (α₂ : Θ) (a' : Fin (l + 1) → S) :
    triStepPair W T_up T_dn (α₂, a') =
      ∑ α₁ : Θ, ∑ a₀ : S, ∑ γ₁ : Γ,
        W (α₁, Fin.cons a₀ (Fin.init a')) *
          (T_up ⟨α₁, a' (Fin.last l), γ₁⟩ * T_dn ⟨γ₁, a₀, α₂⟩) := by
  simp only [triStepPair, triStepDown_apply, triStepUp_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-! #### Matrix and `b₁`-sliced matrix-multiplication representations -/

/-- Flattens an upward-ready frontier state `W` into a `(Fin l → S) × Θ` matrix. -/
def triEvenMatrix {Θ S K : Type*} {l : ℕ} (W : TriEvenState Θ S l K) : Matrix (Fin l → S) Θ K :=
  Matrix.of fun a α₁ ↦ W (α₁, a)
@[simp, grind =] lemma triEvenMatrix_apply {Θ S K : Type*} {l : ℕ} (W : TriEvenState Θ S l K)
    (a : Fin l → S) (α₁ : Θ) : triEvenMatrix W a α₁ = W (α₁, a) := rfl

/-- Slices the upward tile weight tensor `T_up` at a fixed bottom label `b₁ : S` into a `Θ × Γ`
matrix. -/
def triUpSliceMatrix {Θ S Γ K : Type*} (T_up : UpTriTile Θ S Γ → K) (b₁ : S) : Matrix Θ Γ K :=
  Matrix.of fun α₁ γ₁ ↦ T_up ⟨α₁, b₁, γ₁⟩
@[simp, grind =] lemma triUpSliceMatrix_apply {Θ S Γ K : Type*} (T_up : UpTriTile Θ S Γ → K)
    (b₁ : S) (α₁ : Θ) (γ₁ : Γ) : triUpSliceMatrix T_up b₁ α₁ γ₁ = T_up ⟨α₁, b₁, γ₁⟩ := rfl

/-- For each fixed bottom label `b₁ : S`, the upward half-step `triStepUp` equals the matrix
product `triEvenMatrix W * triUpSliceMatrix T_up b₁`. -/
theorem triStepUp_eq_mul_matrix {Θ S Γ K : Type*} [Fintype Θ] [CommSemiring K] {l : ℕ}
    (W : TriEvenState Θ S l K) (T_up : UpTriTile Θ S Γ → K) (γ₁ : Γ) (a : Fin l → S) (b₁ : S) :
    triStepUp W T_up (γ₁, a, b₁) = (triEvenMatrix W * triUpSliceMatrix T_up b₁) a γ₁ := by
  simp [Matrix.mul_apply]

/-- Flattens a downward-ready intermediate state `W'` into a `(Fin (l + 1) → S) × (Γ × S)` matrix
indexed by the rotated horizontal output word `a'` and contracted pair `(γ₁, a₀)`. -/
def triOddMatrix {S Γ K : Type*} {l : ℕ} (W' : TriOddState S Γ (l + 1) K) :
    Matrix (Fin (l + 1) → S) (Γ × S) K :=
  Matrix.of fun a' p ↦ W' (p.1, Fin.cons p.2 (Fin.init a'), a' (Fin.last l))
@[simp, grind =] lemma triOddMatrix_apply {S Γ K : Type*} {l : ℕ} (W' : TriOddState S Γ (l + 1) K)
    (a' : Fin (l + 1) → S) (p : Γ × S) :
    triOddMatrix W' a' p = W' (p.1, Fin.cons p.2 (Fin.init a'), a' (Fin.last l)) := rfl

/-- Flattens the downward tile weight tensor `T_dn` into a `(Γ × S) × Θ` matrix. -/
def triDownMatrix {Θ S Γ K : Type*} (T_dn : DownTriTile Θ S Γ → K) : Matrix (Γ × S) Θ K :=
  Matrix.of fun p α₂ ↦ T_dn ⟨p.1, p.2, α₂⟩
@[simp, grind =] lemma triDownMatrix_apply {Θ S Γ K : Type*} (T_dn : DownTriTile Θ S Γ → K)
    (p : Γ × S) (α₂ : Θ) : triDownMatrix T_dn p α₂ = T_dn ⟨p.1, p.2, α₂⟩ := rfl

/-- The downward half-step `triStepDown` equals `triOddMatrix W' * triDownMatrix T_dn`. -/
theorem triStepDown_eq_mul_matrix {Θ S Γ K : Type*} [Fintype S] [Fintype Γ] [CommSemiring K]
    {l : ℕ} (W' : TriOddState S Γ (l + 1) K) (T_dn : DownTriTile Θ S Γ → K)
    (α₂ : Θ) (a' : Fin (l + 1) → S) :
    triStepDown W' T_dn (α₂, a') = (triOddMatrix W' * triDownMatrix T_dn) a' α₂ := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Reshapes an upward-ready frontier state `W` on circumference `l + 1` into a
`(Fin l → S) × (Θ × S)` matrix separating `(α₁, a₀)` as column indices and `Fin.tail a` as row
indices. -/
def triPairStateMatrix {Θ S K : Type*} {l : ℕ} (W : TriEvenState Θ S (l + 1) K) :
    Matrix (Fin l → S) (Θ × S) K :=
  Matrix.of fun aTail p ↦ W (p.1, Fin.cons p.2 aTail)
@[simp, grind =] lemma triPairStateMatrix_apply {Θ S K : Type*} {l : ℕ}
    (W : TriEvenState Θ S (l + 1) K) (aTail : Fin l → S) (p : Θ × S) :
    triPairStateMatrix W aTail p = W (p.1, Fin.cons p.2 aTail) := rfl

/-- Slices the contracted rhombus-pair transfer tensor at a fixed bottom edge label `b₁ : S` into
a `(Θ × S) × Θ` matrix. -/
def triPairSliceMatrix {Θ S Γ K : Type*} [Fintype Γ] [CommSemiring K]
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) (b₁ : S) : Matrix (Θ × S) Θ K :=
  Matrix.of fun p α₂ ↦ ∑ γ₁ : Γ, T_up ⟨p.1, b₁, γ₁⟩ * T_dn ⟨γ₁, p.2, α₂⟩
@[simp, grind =] lemma triPairSliceMatrix_apply {Θ S Γ K : Type*} [Fintype Γ] [CommSemiring K]
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) (b₁ : S) (p : Θ × S) (α₂ : Θ) :
    triPairSliceMatrix T_up T_dn b₁ p α₂ = ∑ γ₁ : Γ, T_up ⟨p.1, b₁, γ₁⟩ * T_dn ⟨γ₁, p.2, α₂⟩ := rfl

/-- Batched `b₁`-sliced matrix-multiplication identity for `triStepPair`. -/
theorem triStepPair_eq_mul_sliceMatrix {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ]
    [CommSemiring K] {l : ℕ} (W : TriEvenState Θ S (l + 1) K)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K)
    (α₂ : Θ) (a' : Fin (l + 1) → S) :
    triStepPair W T_up T_dn (α₂, a') =
      (triPairStateMatrix W * triPairSliceMatrix T_up T_dn (a' (Fin.last l)))
        (Fin.init a') α₂ := by
  rw [triStepPair_apply]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]

/-- Explicit `Fin.snoc` form of the `b₁`-sliced matrix multiplication for `triStepPair`. -/
theorem triStepPair_snoc_eq_mul_sliceMatrix {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ]
    [CommSemiring K] {l : ℕ} (W : TriEvenState Θ S (l + 1) K)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K)
    (α₂ : Θ) (aTail : Fin l → S) (b₁ : S) :
    triStepPair W T_up T_dn (α₂, Fin.snoc aTail b₁) =
      (triPairStateMatrix W * triPairSliceMatrix T_up T_dn b₁) aTail α₂ := by
  rw [triStepPair_eq_mul_sliceMatrix, Fin.snoc_last, Fin.init_snoc]

/-! #### Semiring homomorphism functoriality for triangular contractions -/

/-- Applying a semiring homomorphism `f` entrywise preserves `triInitialState`. -/
theorem map_triInitialState {Θ S K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂] {l : ℕ}
    (f : K₁ →+* K₂) (sharpΘ : Θ) (sharpS : S) (s : Θ × (Fin l → S)) :
    f (triInitialState sharpΘ sharpS s) = triInitialState sharpΘ sharpS s := by
  classical simp only [triInitialState_def]; split_ifs <;> simp

/-- Semiring homomorphisms commute with the upward half-step contraction `triStepUp`. -/
theorem map_triStepUp {Θ S Γ K₁ K₂ : Type*} [Fintype Θ] [CommSemiring K₁] [CommSemiring K₂]
    {l : ℕ} (f : K₁ →+* K₂) (W : TriEvenState Θ S l K₁) (T_up : UpTriTile Θ S Γ → K₁)
    (s : Γ × (Fin l → S) × S) :
    f (triStepUp W T_up s) = triStepUp (f ∘ W) (f ∘ T_up) s := by
  rcases s with ⟨γ₁, a, b₁⟩; simp [map_sum, map_mul]

/-- Semiring homomorphisms commute with the downward half-step contraction `triStepDown`. -/
theorem map_triStepDown {Θ S Γ K₁ K₂ : Type*} [Fintype S] [Fintype Γ]
    [CommSemiring K₁] [CommSemiring K₂] {l : ℕ} (f : K₁ →+* K₂)
    (W' : TriOddState S Γ (l + 1) K₁) (T_dn : DownTriTile Θ S Γ → K₁)
    (s : Θ × (Fin (l + 1) → S)) :
    f (triStepDown W' T_dn s) = triStepDown (f ∘ W') (f ∘ T_dn) s := by
  rcases s with ⟨α₂, a'⟩; simp [map_sum, map_mul]

/-- Semiring homomorphisms commute with the combined rhombus-pair contraction `triStepPair`. -/
theorem map_triStepPair {Θ S Γ K₁ K₂ : Type*} [Fintype Θ] [Fintype S] [Fintype Γ]
    [CommSemiring K₁] [CommSemiring K₂] {l : ℕ} (f : K₁ →+* K₂)
    (W : TriEvenState Θ S (l + 1) K₁)
    (T_up : UpTriTile Θ S Γ → K₁) (T_dn : DownTriTile Θ S Γ → K₁)
    (s : Θ × (Fin (l + 1) → S)) :
    f (triStepPair W T_up T_dn s) = triStepPair (f ∘ W) (f ∘ T_up) (f ∘ T_dn) s := by
  have hup : f ∘ triStepUp W T_up = triStepUp (f ∘ W) (f ∘ T_up) :=
    funext (map_triStepUp f W T_up)
  rw [triStepPair_def, map_triStepDown, hup, ← triStepPair_def]

/-- Semiring homomorphisms commute with `N`-step iterated `triStepPair`. -/
theorem map_iterated_triStepPair {Θ S Γ K₁ K₂ : Type*} [Fintype Θ] [Fintype S] [Fintype Γ]
    [CommSemiring K₁] [CommSemiring K₂] {l : ℕ} (f : K₁ →+* K₂) (N : ℕ)
    (W₀ : TriEvenState Θ S (l + 1) K₁)
    (T_up : UpTriTile Θ S Γ → K₁) (T_dn : DownTriTile Θ S Γ → K₁)
    (s : Θ × (Fin (l + 1) → S)) :
    f (((fun W ↦ triStepPair W T_up T_dn)^[N] W₀) s) =
      ((fun W ↦ triStepPair W (f ∘ T_up) (f ∘ T_dn))^[N] (f ∘ W₀)) s := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    have hfn :
        (f ∘ (fun W ↦ triStepPair W T_up T_dn)^[N] W₀) =
          (fun W ↦ triStepPair W (f ∘ T_up) (f ∘ T_dn))^[N] (f ∘ W₀) :=
      funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_triStepPair, hfn]

/-! #### Valid `N`-pair triangular helicoid tilings and exact weighted enumeration -/

/-- A valid `N`-pair triangular helicoid tiling of circumference `l + 1` between top frontier
`topState` and bottom frontier `botState`, consisting of `N` upward and `N` downward unit
triangular tiles satisfying intra-pair `Γ`-matching, lag-`1` `Θ`-matching, and lag-`(l + 1)`
horizontal `S`-matching. -/
@[ext]
structure TriHelicoidTiling (Θ S Γ : Type*) (l N : ℕ)
    (topState botState : Θ × (Fin (l + 1) → S)) where
  /-- Upward unit triangular tiles indexed along the `N`-pair helicoid strip. -/
  up : Fin N → UpTriTile Θ S Γ
  /-- Downward unit triangular tiles indexed along the `N`-pair helicoid strip. -/
  down : Fin N → DownTriTile Θ S Γ
  /-- Within each rhombus pair `k`, `(up k).rightSlant = (down k).leftSlant` (`γ`). -/
  rightSlant_up_eq : ∀ k : Fin N, (up k).rightSlant = (down k).leftSlant
  /-- Lag-`1` `/`-slanted `Θ`-seam matching along the `N` pairs. -/
  slant_seam : IsStepSeam N topState.1 botState.1
    (fun k ↦ (up k).leftSlant) (fun k ↦ (down k).rightSlant)
  /-- Lag-`(l + 1)` horizontal `S`-seam matching around circumference `l + 1`. -/
  horiz_seam : IsLagSeam l N topState.2 botState.2
    (fun k ↦ (down k).top) (fun k ↦ (up k).bottom)

/-- Finite enumeration of valid `N`-pair triangular helicoid tilings over finite alphabets. -/
noncomputable instance instFintypeTriHelicoidTiling {Θ S Γ : Type*} [Fintype Θ] [Fintype S]
    [Fintype Γ] {l N : ℕ} {topState botState : Θ × (Fin (l + 1) → S)} :
    Fintype (TriHelicoidTiling Θ S Γ l N topState botState) := by
  classical
  let P : (Fin N → UpTriTile Θ S Γ) × (Fin N → DownTriTile Θ S Γ) → Prop := fun p ↦
    (∀ k : Fin N, (p.1 k).rightSlant = (p.2 k).leftSlant) ∧
      IsStepSeam N topState.1 botState.1 (fun k ↦ (p.1 k).leftSlant)
        (fun k ↦ (p.2 k).rightSlant) ∧
      IsLagSeam l N topState.2 botState.2 (fun k ↦ (p.2 k).top) (fun k ↦ (p.1 k).bottom)
  exact Fintype.ofEquiv {p // P p}
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2⟩
      invFun := fun t ↦ ⟨(t.up, t.down), t.rightSlant_up_eq, t.slant_seam, t.horiz_seam⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun t ↦ by cases t; rfl }

/-- Multiplicative `K`-weight of a triangular helicoid tiling `t` under upward weight `T_up` and
downward weight `T_dn`. -/
def TriHelicoidTiling.weight {Θ S Γ K : Type*} [CommSemiring K] {l N : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)}
    (t : TriHelicoidTiling Θ S Γ l N topState botState)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) : K :=
  ∏ k : Fin N, (T_up (t.up k) * T_dn (t.down k))
lemma TriHelicoidTiling.weight_def {Θ S Γ K : Type*} [CommSemiring K] {l N : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)}
    (t : TriHelicoidTiling Θ S Γ l N topState botState)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) :
    t.weight T_up T_dn = ∏ k : Fin N, (T_up (t.up k) * T_dn (t.down k)) := rfl

/-- Semiring homomorphisms preserve the multiplicative weight of any triangular helicoid tiling. -/
theorem TriHelicoidTiling.map_weight {Θ S Γ K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    {l N : ℕ} {topState botState : Θ × (Fin (l + 1) → S)}
    (f : K₁ →+* K₂) (t : TriHelicoidTiling Θ S Γ l N topState botState)
    (T_up : UpTriTile Θ S Γ → K₁) (T_dn : DownTriTile Θ S Γ → K₁) :
    f (t.weight T_up T_dn) = t.weight (f ∘ T_up) (f ∘ T_dn) := by
  simp [TriHelicoidTiling.weight, map_prod, map_mul]

/-- Canonical empty `0`-pair triangular helicoid tiling when `botState = topState`. -/
def TriHelicoidTiling.empty {Θ S Γ : Type*} (l : ℕ) (s : Θ × (Fin (l + 1) → S)) :
    TriHelicoidTiling Θ S Γ l 0 s s where
  up := Fin.elim0
  down := Fin.elim0
  rightSlant_up_eq k := k.elim0
  slant_seam := ⟨fun _ ↦ rfl, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  horiz_seam := ⟨fun _ k ↦ k.elim0,
    fun i j hij ↦ by rw [show j = i from Fin.ext (by omega)],
    fun k ↦ k.elim0, fun k ↦ k.elim0⟩
private lemma isEmpty_triHelicoidTiling_zero_of_ne {Θ S Γ : Type*} {l : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)} (hne : botState ≠ topState) :
    IsEmpty (TriHelicoidTiling Θ S Γ l 0 topState botState) := by
  refine ⟨fun t ↦ hne (Prod.ext (t.slant_seam.zero_eq rfl).symm ?_)⟩
  ext j; exact t.horiz_seam.bot_eq_top j j (Nat.zero_add j.val)
private lemma subsingleton_triHelicoidTiling_zero {Θ S Γ : Type*} {l : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)} :
    Subsingleton (TriHelicoidTiling Θ S Γ l 0 topState botState) :=
  ⟨fun _ _ ↦ TriHelicoidTiling.ext (funext fun k ↦ k.elim0) (funext fun k ↦ k.elim0)⟩
private lemma triHelicoidTiling_heq {Θ S Γ : Type*} {l N : ℕ}
    {topState bot₁ bot₂ : Θ × (Fin (l + 1) → S)} (hbot : bot₁ = bot₂)
    (t₁ : TriHelicoidTiling Θ S Γ l N topState bot₁)
    (t₂ : TriHelicoidTiling Θ S Γ l N topState bot₂)
    (hup : t₁.up = t₂.up) (hdown : t₁.down = t₂.down) : HEq t₁ t₂ := by
  subst hbot; exact heq_of_eq (TriHelicoidTiling.ext hup hdown)

/-- Truncates an `(N + 1)`-pair triangular helicoid tiling to its first `N` pairs. -/
def TriHelicoidTiling.init {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S}
    (t : TriHelicoidTiling Θ S Γ l (N + 1) topState (α_out, a_out)) :
    TriHelicoidTiling Θ S Γ l N topState
      ((t.up (Fin.last N)).leftSlant,
        Fin.cons (t.down (Fin.last N)).top (Fin.init a_out)) :=
  ⟨Fin.init t.up, Fin.init t.down, fun k ↦ t.rightSlant_up_eq k.castSucc,
    (isStepSeam_succ_iff.mp t.slant_seam).2, (isLagSeam_succ_iff.mp t.horiz_seam).2⟩
@[simp] lemma TriHelicoidTiling.up_init {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S}
    (t : TriHelicoidTiling Θ S Γ l (N + 1) topState (α_out, a_out)) : t.init.up = Fin.init t.up :=
  rfl
@[simp] lemma TriHelicoidTiling.down_init {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S}
    (t : TriHelicoidTiling Θ S Γ l (N + 1) topState (α_out, a_out)) :
    t.init.down = Fin.init t.down := rfl
/-- Appends one rhombus pair `(⟨α₁, a_out (Fin.last l), γ₁⟩, ⟨γ₁, a₀, α_out⟩)` to a valid `N`-pair
triangular helicoid tiling. -/
def TriHelicoidTiling.snoc {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S}
    (α₁ : Θ) (a₀ : S) (γ₁ : Γ)
    (t₀ : TriHelicoidTiling Θ S Γ l N topState (α₁, Fin.cons a₀ (Fin.init a_out))) :
    TriHelicoidTiling Θ S Γ l (N + 1) topState (α_out, a_out) where
  up := Fin.snoc t₀.up ⟨α₁, a_out (Fin.last l), γ₁⟩
  down := Fin.snoc t₀.down ⟨γ₁, a₀, α_out⟩
  rightSlant_up_eq k := Fin.lastCases (by simp) (fun k₀ ↦ by simpa using t₀.rightSlant_up_eq k₀) k
  slant_seam := by
    rw [isStepSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ UpTriTile.leftSlant, init_comp_snoc _ _ DownTriTile.rightSlant,
      Fin.snoc_last]; exact t₀.slant_seam
  horiz_seam := by
    rw [isLagSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ DownTriTile.top, init_comp_snoc _ _ UpTriTile.bottom, Fin.snoc_last]
    exact t₀.horiz_seam
@[simp] lemma TriHelicoidTiling.up_snoc {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S} (α₁ : Θ) (a₀ : S)
    (γ₁ : Γ) (t₀ : TriHelicoidTiling Θ S Γ l N topState (α₁, Fin.cons a₀ (Fin.init a_out))) :
    (t₀.snoc (α_out := α_out) α₁ a₀ γ₁).up =
      Fin.snoc t₀.up (⟨α₁, a_out (Fin.last l), γ₁⟩ : UpTriTile Θ S Γ) := rfl
@[simp] lemma TriHelicoidTiling.down_snoc {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S} (α₁ : Θ) (a₀ : S)
    (γ₁ : Γ) (t₀ : TriHelicoidTiling Θ S Γ l N topState (α₁, Fin.cons a₀ (Fin.init a_out))) :
    (t₀.snoc (α_out := α_out) α₁ a₀ γ₁).down =
      Fin.snoc t₀.down (⟨γ₁, a₀, α_out⟩ : DownTriTile Θ S Γ) := rfl

/-- Recursive decomposition equivalence peeling the final `(N)`-th upward/downward rhombus pair off
a valid `(N + 1)`-pair triangular helicoid tiling. -/
def triTilingSuccEquiv {Θ S Γ : Type*} (l N : ℕ)
    (topState : Θ × (Fin (l + 1) → S)) (α_out : Θ) (a_out : Fin (l + 1) → S) :
    TriHelicoidTiling Θ S Γ l (N + 1) topState (α_out, a_out) ≃
      Σ p : Θ × S × Γ,
        TriHelicoidTiling Θ S Γ l N topState (p.1, Fin.cons p.2.1 (Fin.init a_out)) where
  toFun t :=
    ⟨((t.up (Fin.last N)).leftSlant, (t.down (Fin.last N)).top, (t.up (Fin.last N)).rightSlant),
      t.init⟩
  invFun s := s.2.snoc s.1.1 s.1.2.1 s.1.2.2
  left_inv t := by
    have hubot : (t.up (Fin.last N)).bottom = a_out (Fin.last l) :=
      (t.horiz_seam.bot_eq_prod (Fin.last N) (Fin.last l) (by simp only [Fin.val_last]; omega)).symm
    have hdleft : (t.down (Fin.last N)).leftSlant = (t.up (Fin.last N)).rightSlant :=
      (t.rightSlant_up_eq (Fin.last N)).symm
    have hdright : (t.down (Fin.last N)).rightSlant = α_out :=
      t.slant_seam.prod_last_eq (Fin.last N) (by simp [Fin.val_last])
    have huLast : (⟨(t.up (Fin.last N)).leftSlant, a_out (Fin.last l),
        (t.up (Fin.last N)).rightSlant⟩ : UpTriTile Θ S Γ) = t.up (Fin.last N) := by
      ext <;> simp [hubot]
    have hdLast : (⟨(t.up (Fin.last N)).rightSlant, (t.down (Fin.last N)).top,
        α_out⟩ : DownTriTile Θ S Γ) = t.down (Fin.last N) := by ext <;> simp [hdleft, hdright]
    refine TriHelicoidTiling.ext ?_ ?_
    · rw [TriHelicoidTiling.up_snoc, TriHelicoidTiling.up_init, huLast, Fin.snoc_init_self]
    · rw [TriHelicoidTiling.down_snoc, TriHelicoidTiling.down_init, hdLast, Fin.snoc_init_self]
  right_inv := fun ⟨⟨α₁, a₀, γ₁⟩, t₀⟩ ↦ by
    dsimp only
    have hp1 : ((t₀.snoc (α_out := α_out) α₁ a₀ γ₁).up (Fin.last N)).leftSlant = α₁ := by
      rw [TriHelicoidTiling.up_snoc, Fin.snoc_last]
    have hp2 : ((t₀.snoc (α_out := α_out) α₁ a₀ γ₁).down (Fin.last N)).top = a₀ := by
      rw [TriHelicoidTiling.down_snoc, Fin.snoc_last]
    have hp3 : ((t₀.snoc (α_out := α_out) α₁ a₀ γ₁).up (Fin.last N)).rightSlant = γ₁ := by
      rw [TriHelicoidTiling.up_snoc, Fin.snoc_last]
    have hbot :
        (((t₀.snoc (α_out := α_out) α₁ a₀ γ₁).up (Fin.last N)).leftSlant,
          Fin.cons (α := fun _ ↦ S) ((t₀.snoc (α_out := α_out) α₁ a₀ γ₁).down (Fin.last N)).top
            (Fin.init a_out)) = (α₁, Fin.cons (α := fun _ ↦ S) a₀ (Fin.init a_out)) := by
      rw [hp1, hp2]
    exact Sigma.ext (Prod.ext hp1 (Prod.ext hp2 hp3))
      (triHelicoidTiling_heq hbot (t₀.snoc (α_out := α_out) α₁ a₀ γ₁).init t₀
        (by rw [TriHelicoidTiling.up_init, TriHelicoidTiling.up_snoc, Fin.init_snoc])
        (by rw [TriHelicoidTiling.down_init, TriHelicoidTiling.down_snoc, Fin.init_snoc]))
@[simp] lemma triTilingSuccEquiv_symm_apply {Θ S Γ : Type*} {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S} (p : Θ × S × Γ)
    (t₀ : TriHelicoidTiling Θ S Γ l N topState (p.1, Fin.cons p.2.1 (Fin.init a_out))) :
    (triTilingSuccEquiv l N topState α_out a_out).symm ⟨p, t₀⟩ = t₀.snoc p.1 p.2.1 p.2.2 := rfl
lemma weight_triTilingSuccEquiv_symm {Θ S Γ K : Type*} [CommSemiring K] {l N : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α_out : Θ} {a_out : Fin (l + 1) → S} (p : Θ × S × Γ)
    (t₀ : TriHelicoidTiling Θ S Γ l N topState (p.1, Fin.cons p.2.1 (Fin.init a_out)))
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K) :
    ((triTilingSuccEquiv l N topState α_out a_out).symm ⟨p, t₀⟩).weight T_up T_dn =
      t₀.weight T_up T_dn *
        (T_up ⟨p.1, a_out (Fin.last l), p.2.2⟩ * T_dn ⟨p.2.2, p.2.1, α_out⟩) := by
  rw [triTilingSuccEquiv_symm_apply, TriHelicoidTiling.weight_def, TriHelicoidTiling.up_snoc,
    TriHelicoidTiling.down_snoc, Fin.prod_univ_castSucc]
  simp [TriHelicoidTiling.weight_def]

section TriangularEnumeration

variable {Θ S Γ K : Type*} [Fintype Θ] [Fintype S] [Fintype Γ] [CommSemiring K]

/-- Iterating `triStepPair` `N` times from an arbitrary initial frontier state `W₀` evaluates at
`(α_out, a_out)` to the `W₀`-weighted sum of total tiling weights over all top boundaries and
valid `N`-pair triangular helicoid tilings. -/
theorem iterated_triStepPair_eq_sum_topState {l : ℕ} (N : ℕ)
    (W₀ : TriEvenState Θ S (l + 1) K)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K)
    (α_out : Θ) (a_out : Fin (l + 1) → S) :
    ((fun W ↦ triStepPair W T_up T_dn)^[N] W₀) (α_out, a_out) =
      ∑ topState : Θ × (Fin (l + 1) → S),
        W₀ topState *
          ∑ t : TriHelicoidTiling Θ S Γ l N topState (α_out, a_out), t.weight T_up T_dn := by
  induction N generalizing α_out a_out with
  | zero =>
    rw [Function.iterate_zero_apply]; symm
    rw [Finset.sum_eq_single (α_out, a_out)]
    · have hsub :
          Subsingleton (TriHelicoidTiling Θ S Γ l 0 (α_out, a_out) (α_out, a_out)) :=
        subsingleton_triHelicoidTiling_zero
      rw [Finset.sum_eq_single (TriHelicoidTiling.empty l (α_out, a_out))]
      · simp [TriHelicoidTiling.weight]
      · intro t _ hne; exact absurd (Subsingleton.elim t _) hne
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro topState _ hne
      have hempty : IsEmpty (TriHelicoidTiling Θ S Γ l 0 topState (α_out, a_out)) :=
        isEmpty_triHelicoidTiling_zero_of_ne hne.symm
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | succ N ih =>
    rw [Function.iterate_succ_apply', triStepPair_apply]
    simp_rw [← Fintype.sum_prod_type', ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun topState _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; symm
    rw [← (triTilingSuccEquiv l N topState α_out a_out).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₀ _ ↦ weight_triTilingSuccEquiv_symm p t₀ T_up T_dn

/-- `N`-step iterated `triStepPair` starting from `triInitialState sharpΘ sharpS` evaluates at
`(α_out, a_out)` to the exact total `K`-weight of all valid `N`-pair triangular helicoid tilings
with top boundary `(sharpΘ, const sharpS)` and bottom frontier `(α_out, a_out)`. -/
theorem iterated_triStepPair_eq_sum_weight {l : ℕ} (N : ℕ) (sharpΘ : Θ) (sharpS : S)
    (T_up : UpTriTile Θ S Γ → K) (T_dn : DownTriTile Θ S Γ → K)
    (α_out : Θ) (a_out : Fin (l + 1) → S) :
    ((fun W ↦ triStepPair W T_up T_dn)^[N] (triInitialState sharpΘ sharpS)) (α_out, a_out) =
      ∑ t : TriHelicoidTiling Θ S Γ l N (sharpΘ, fun _ ↦ sharpS) (α_out, a_out),
        t.weight T_up T_dn := by
  rw [iterated_triStepPair_eq_sum_topState, Finset.sum_eq_single (sharpΘ, fun _ ↦ sharpS)]
  · rw [triInitialState_self, one_mul]
  · intro topState _ hne; rw [triInitialState_of_ne hne, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

end TriangularEnumeration

/-- Modular `ZMod p` enumeration invariance for triangular helicoid tilings: running `N` steps of
`triStepPair` directly over `ZMod p` equals the `ZMod p` residue class of the exact `ℤ`-weighted
tiling sum. -/
theorem intCast_iterated_triStepPair_zmod {Θ S Γ : Type*} [Fintype Θ] [Fintype S] [Fintype Γ]
    {l : ℕ} (p N : ℕ) (sharpΘ : Θ) (sharpS : S)
    (T_up : UpTriTile Θ S Γ → ℤ) (T_dn : DownTriTile Θ S Γ → ℤ)
    (α_out : Θ) (a_out : Fin (l + 1) → S) :
    ((fun W ↦ triStepPair W (Int.castRingHom (ZMod p) ∘ T_up)
        (Int.castRingHom (ZMod p) ∘ T_dn))^[N]
      (triInitialState sharpΘ sharpS)) (α_out, a_out) =
      ((∑ t : TriHelicoidTiling Θ S Γ l N (sharpΘ, fun _ ↦ sharpS) (α_out, a_out),
          t.weight T_up T_dn : ℤ) : ZMod p) := by
  have hinit :
      Int.castRingHom (ZMod p) ∘ triInitialState (l := l + 1) (K := ℤ) sharpΘ sharpS =
        triInitialState (l := l + 1) (K := ZMod p) sharpΘ sharpS :=
    funext (map_triInitialState (Int.castRingHom (ZMod p)) sharpΘ sharpS)
  rw [← hinit, ← map_iterated_triStepPair (Int.castRingHom (ZMod p)),
    iterated_triStepPair_eq_sum_weight]
  rfl

/-! #### Concrete non-degenerate polyiamond witness (`Bool`, circumference `2`, `N = 2`) -/

/-- Upward unit-triangle weight for a Wang decomposition of moniamonds (`1`-iamonds) and diamonds
(`2`-iamonds) over `Bool` (`false` = boundary `♯`, `true` = internal diamond glue). -/
def polyiamondUpWeight (u : UpTriTile Bool Bool Bool) : ℕ :=
  match u.leftSlant, u.bottom, u.rightSlant with
  | false, false, false | false, false, true | true, false, false => 1
  | _, _, _ => 0

/-- Downward unit-triangle weight for a Wang decomposition of moniamonds (`1`-iamonds) and diamonds
(`2`-iamonds) over `Bool` (`false` = boundary `♯`, `true` = internal diamond glue). -/
def polyiamondDownWeight (d : DownTriTile Bool Bool Bool) : ℕ :=
  match d.leftSlant, d.top, d.rightSlant with
  | false, false, false | true, false, false | false, false, true => 1
  | _, _, _ => 0
private lemma polyiamondStep1_eval (α₁ a₀ : Bool) :
    triStepPair (l := 1) (triInitialState (K := ℕ) false false)
      polyiamondUpWeight polyiamondDownWeight
      (α₁, Fin.cons a₀ (Fin.init (fun _ : Fin 2 ↦ false))) =
      if a₀ = false then (if α₁ then 1 else 2) else 0 := by
  rw [triStepPair_apply]
  cases a₀
  · have hconsF :
        Fin.cons (α := fun _ ↦ Bool) false (Fin.init (fun _ : Fin 2 ↦ false)) =
          fun _ : Fin 2 ↦ false :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hconsF]
    simp only [Fintype.sum_bool, triInitialState_def, hconsF, ↓reduceIte]
    cases α₁ <;> rfl
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun α₀ _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun γ₀ _ ↦ ?_
    have hne :
        Fin.cons (α := fun _ ↦ Bool) b
          (Fin.init (Fin.cons (α := fun _ ↦ Bool) true (Fin.init (fun _ : Fin 2 ↦ false)))) ≠
          fun _ : Fin 2 ↦ false := by
      intro hc
      have h := congr_fun hc 1
      change true = false at h
      cases h
    rw [triInitialState_of_ne (fun hc ↦ hne (congr_arg Prod.snd hc)), zero_mul]

/-- Two-step iterated `triStepPair` for the moniamond-and-diamond tile set on circumference `2`
(`l = 1`, `N = 2` pairs = `4` unit triangles) evaluates to `5`. -/
theorem iterated_triStepPair_polyiamond_eq_five :
    ((fun W ↦ triStepPair (l := 1) W polyiamondUpWeight polyiamondDownWeight)^[2]
      (triInitialState false false)) (false, fun _ ↦ false) = 5 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [triStepPair_apply]
  simp_rw [polyiamondStep1_eval]
  simp [polyiamondUpWeight, polyiamondDownWeight]

/-- Non-degenerate positive enumeration witness: there are `5` weighted moniamond/diamond tilings
of the `2`-pair circumference-`2` triangular helicoid with `false` (`♯`) outer boundary. -/
theorem sum_weight_polyiamond_eq_five :
    (∑ t : TriHelicoidTiling Bool Bool Bool 1 2
        (false, fun _ ↦ false) (false, fun _ ↦ false),
      t.weight polyiamondUpWeight polyiamondDownWeight) = 5 := by
  rw [← iterated_triStepPair_eq_sum_weight, iterated_triStepPair_polyiamond_eq_five]

/-- Joint non-vacuity of `TriHelicoidTiling` on multi-character (`Bool`) alphabets and circumference
`2`. -/
theorem nonempty_triHelicoidTiling_polyiamond :
    Nonempty (TriHelicoidTiling Bool Bool Bool 1 2
      (false, fun _ ↦ false) (false, fun _ ↦ false)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h5 := sum_weight_polyiamond_eq_five
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h5
  omega


end Papers.arxiv_2503_17698

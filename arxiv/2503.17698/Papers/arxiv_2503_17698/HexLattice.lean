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
# Hexagonal Lattice (Polyhex) Helicoid Tensor Networks

This module formalizes the hexagonal-lattice (polyhex) helicoid tensor network contraction and
modular enumeration from Subsection 5.1 of *Solving Tiling Enumeration Problems by Tensor Network
Contractions* (`arXiv:2503.17698`).

## Main declarations

* `HexTile`, `HexState`, `hexSigmaPins`, `hexThetaPins`, `hexFrontierEquivPins`, `hexRotate`,
  `hexInitialState`, `hexStep`, `hexStep_eq_mul_sliceMatrix`.
* `HexHelicoidTiling`, `hexTilingSuccEquiv`, `iterated_hexStep_eq_sum_weight`,
  `intCast_iterated_hexStep_zmod`.
* `polyhexWitnessWeight`, `sum_weight_polyhexWitnessWeight_eq_four`,
  `nonempty_hexHelicoidTiling_polyhex`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Subsection 5.1 ("Variants of tile shape", lines 1893–1942).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Part 2: Hexagonal (Polyhex) Helicoid Tensor Network -/

/-- A six-edge unit regular hexagonal Wang-type tile over three directional edge alphabets
`(Γ, S, Θ)`, matching the three parallel opposite-edge pairs of a pointy-topped hexagon. -/
@[ext]
structure HexTile (Γ S Θ : Type*) where
  /-- Left vertical seam edge (`γ₁ : Γ`), shared with the preceding hexagon along the strip. -/
  topLeft : Γ
  /-- Upper-left `/`-slanted roof edge (`a₁ : S`), shared `m + 2` steps back along the strip. -/
  top : S
  /-- Upper-right `\`-slanted roof edge (`α₁ : Θ`), shared `m + 1` steps back along the strip. -/
  topRight : Θ
  /-- Right vertical seam edge (`γ₂ : Γ`), exposed to the next hexagon along the strip. -/
  bottomRight : Γ
  /-- Lower-left `\`-slanted floor edge (`β₁ : Θ`), rotated to match `m + 1` steps later. -/
  bottomLeft : Θ
  /-- Lower-right `/`-slanted floor edge (`b₁ : S`), rotated to match `m + 2` steps later. -/
  bottom : S

/-- Canonical equivalence between `HexTile Γ S Θ` and `Γ × S × Θ × Γ × Θ × S`. -/
def HexTile.equivProd (Γ S Θ : Type*) : HexTile Γ S Θ ≃ Γ × S × Θ × Γ × Θ × S where
  toFun h := (h.topLeft, h.top, h.topRight, h.bottomRight, h.bottomLeft, h.bottom)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv h := by cases h; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl
@[simp, grind =] lemma HexTile.equivProd_apply {Γ S Θ : Type*} (h : HexTile Γ S Θ) :
    HexTile.equivProd Γ S Θ h =
      (h.topLeft, h.top, h.topRight, h.bottomRight, h.bottomLeft, h.bottom) := rfl
@[simp, grind =] lemma HexTile.equivProd_symm_apply {Γ S Θ : Type*}
    (p : Γ × S × Θ × Γ × Θ × S) :
    (HexTile.equivProd Γ S Θ).symm p =
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ := rfl

/-- Finite enumeration of six-edge hexagonal Wang-type tiles over finite directional alphabets. -/
instance instFintypeHexTile {Γ S Θ : Type*} [Fintype Γ] [Fintype S] [Fintype Θ] :
    Fintype (HexTile Γ S Θ) :=
  Fintype.ofEquiv (Γ × S × Θ × Γ × Θ × S) (HexTile.equivProd Γ S Θ).symm

/-- Zig-zag helicoid frontier state tensor `(γ₁, a₁, (α₁, a₂), ..., (α_{m+1}, a_{m+2})) ↦ K` for a
hexagonal helicoid of circumference `l = m + 2` (`m : ℕ`). -/
abbrev HexState (Γ S Θ : Type*) (m : ℕ) (K : Type*) : Type _ :=
  (Γ × S × (Fin (m + 1) → (Θ × S))) → K

/-- Extracts the `m + 2` `/`-slanted (`S`) frontier pins `(a₁, a₂, ..., a_{m+2})` in seam order. -/
def hexSigmaPins {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) : Fin (m + 2) → S :=
  Fin.cons s.2.1 (fun j ↦ (s.2.2 j).2)

/-- Extracts the `m + 1` `\`-slanted (`Θ`) frontier pins `(α₁, ..., α_{m+1})` in seam order. -/
def hexThetaPins {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) : Fin (m + 1) → Θ :=
  fun j ↦ (s.2.2 j).1
@[simp, grind =] lemma hexSigmaPins_zero {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) : hexSigmaPins s 0 = s.2.1 := rfl
@[simp, grind =] lemma hexSigmaPins_succ {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) (j : Fin (m + 1)) :
    hexSigmaPins s j.succ = (s.2.2 j).2 := rfl
@[simp, grind =] lemma hexThetaPins_apply {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) (j : Fin (m + 1)) :
    hexThetaPins s j = (s.2.2 j).1 := rfl

/-- Canonical bijection between the interleaved zig-zag seam layout
`Γ × S × (Fin (m + 1) → (Θ × S))` and the separated directional pin queues
`Γ × (Fin (m + 2) → S) × (Fin (m + 1) → Θ)`. -/
def hexFrontierEquivPins (Γ S Θ : Type*) (m : ℕ) :
    (Γ × S × (Fin (m + 1) → (Θ × S))) ≃ (Γ × (Fin (m + 2) → S) × (Fin (m + 1) → Θ)) where
  toFun s := (s.1, hexSigmaPins s, hexThetaPins s)
  invFun q := (q.1, q.2.1 0, fun j ↦ (q.2.2 j, q.2.1 j.succ))
  left_inv s := by rcases s with ⟨_, _, _⟩; refine Prod.ext rfl (Prod.ext rfl ?_); ext j <;> rfl
  right_inv q := by
    rcases q with ⟨_, _, _⟩; refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
@[simp, grind =] lemma hexFrontierEquivPins_apply {Γ S Θ : Type*} {m : ℕ}
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) :
    hexFrontierEquivPins Γ S Θ m s = (s.1, hexSigmaPins s, hexThetaPins s) := rfl
@[simp, grind =] lemma hexFrontierEquivPins_symm_apply {Γ S Θ : Type*} {m : ℕ}
    (q : Γ × (Fin (m + 2) → S) × (Fin (m + 1) → Θ)) :
    (hexFrontierEquivPins Γ S Θ m).symm q =
      (q.1, q.2.1 0, fun j ↦ (q.2.2 j, q.2.1 j.succ)) := rfl

/-- Zig-zag index rotation after placing one hexagon: drops `(a₁, α₁)`, shifts `a₂` to the head
`S`-slot, shifts `(α₂, a₃), ..., (α_{m+1}, a_{m+2})` left, and appends `(β₁, b₁)` at the tail. -/
def hexRotate {S Θ : Type*} {m : ℕ} (rest : Fin (m + 1) → (Θ × S))
    (β₁ : Θ) (b₁ : S) : S × (Fin (m + 1) → (Θ × S)) :=
  ((rest 0).2, Fin.snoc (Fin.tail rest) (β₁, b₁))
lemma hexRotate_def {S Θ : Type*} {m : ℕ} (rest : Fin (m + 1) → (Θ × S)) (β₁ : Θ) (b₁ : S) :
    hexRotate rest β₁ b₁ = ((rest 0).2, Fin.snoc (Fin.tail rest) (β₁, b₁)) := rfl

/-- Unique reconstruction of `rest`, `β₁`, and `b₁` from `(rest 0).1 = α₁` and
`hexRotate rest β₁ b₁ = (a', rest')`. -/
lemma hexRotate_eq_iff {S Θ : Type*} {m : ℕ}
    {rest rest' : Fin (m + 1) → (Θ × S)} {α₁ β₁ : Θ} {a' b₁ : S} :
    (rest 0).1 = α₁ ∧ hexRotate rest β₁ b₁ = (a', rest') ↔
      rest = Fin.cons (α₁, a') (Fin.init rest') ∧ (β₁, b₁) = rest' (Fin.last m) := by
  constructor
  · rintro ⟨hα, hrot⟩
    rw [hexRotate_def, Prod.mk.injEq] at hrot
    rcases hrot with ⟨ha', hsnoc⟩
    have h0 : rest 0 = (α₁, a') := Prod.ext hα ha'
    have htail : Fin.tail rest = Fin.init rest' := by rw [← hsnoc, Fin.init_snoc]
    have hlast : (β₁, b₁) = rest' (Fin.last m) := by rw [← hsnoc, Fin.snoc_last]
    refine ⟨?_, hlast⟩
    rw [← Fin.cons_self_tail rest, h0, htail]
  · rintro ⟨rfl, hlast⟩
    refine ⟨rfl, ?_⟩
    rw [hexRotate_def]
    refine Prod.ext rfl ?_
    rw [Fin.tail_cons, hlast, Fin.snoc_init_self]

/-- Initial basis state tensor `δ_{(sharpΓ, sharpS, const (sharpΘ, sharpS))}` for a hexagonal
helicoid with uniform top boundary labels `(sharpΓ, sharpS, sharpΘ)`. -/
noncomputable def hexInitialState {Γ S Θ : Type*} {m : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ) : HexState Γ S Θ m K :=
  fun s ↦ by classical exact if s = (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS)) then 1 else 0
lemma hexInitialState_def {Γ S Θ : Type*} {m : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ) [DecidableEq Γ] [DecidableEq S] [DecidableEq Θ]
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) :
    hexInitialState sharpΓ sharpS sharpΘ s =
      (if s = (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS)) then (1 : K) else 0) := by
  unfold hexInitialState; congr
@[simp, grind =] lemma hexInitialState_self {Γ S Θ : Type*} {m : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ) :
    hexInitialState (m := m) (K := K) sharpΓ sharpS sharpΘ
      (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS)) = 1 := by simp [hexInitialState]
lemma hexInitialState_of_ne {Γ S Θ : Type*} {m : ℕ} {K : Type*} [Zero K] [One K]
    {sharpΓ : Γ} {sharpS : S} {sharpΘ : Θ} {s : Γ × S × (Fin (m + 1) → (Θ × S))}
    (hs : s ≠ (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS))) :
    hexInitialState (K := K) sharpΓ sharpS sharpΘ s = 0 := by simp [hexInitialState, hs]

/-- Single-hexagon helicoid contraction step on circumference `m + 2`: contracts `(γ₁, a₁, α₁)`
against `T`, exposes `γ₂`, and rotates `(β₁, b₁)` into the final slot of `rest'`. -/
def hexStep {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ] [CommSemiring K] {m : ℕ}
    (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K) : HexState Γ S Θ m K :=
  fun s ↦
    ∑ γ₁ : Γ, ∑ a₁ : S, ∑ α₁ : Θ,
      W (γ₁, a₁, Fin.cons (α₁, s.2.1) (Fin.init s.2.2)) *
        T ⟨γ₁, a₁, α₁, s.1, (s.2.2 (Fin.last m)).1, (s.2.2 (Fin.last m)).2⟩
lemma hexStep_def {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ] [CommSemiring K] {m : ℕ}
    (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K) :
    hexStep W T = fun s ↦
      ∑ γ₁ : Γ, ∑ a₁ : S, ∑ α₁ : Θ,
        W (γ₁, a₁, Fin.cons (α₁, s.2.1) (Fin.init s.2.2)) *
          T ⟨γ₁, a₁, α₁, s.1, (s.2.2 (Fin.last m)).1, (s.2.2 (Fin.last m)).2⟩ := rfl
@[simp, grind =] lemma hexStep_apply {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [CommSemiring K] {m : ℕ} (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K)
    (γ₂ : Γ) (a' : S) (rest' : Fin (m + 1) → (Θ × S)) :
    hexStep W T (γ₂, a', rest') =
      ∑ γ₁ : Γ, ∑ a₁ : S, ∑ α₁ : Θ,
        W (γ₁, a₁, Fin.cons (α₁, a') (Fin.init rest')) *
          T ⟨γ₁, a₁, α₁, γ₂, (rest' (Fin.last m)).1, (rest' (Fin.last m)).2⟩ := rfl

/-- Equivalence between `hexStep` and summing over all pre-step frontier states `(γ₁, a₁, rest)` and
new floor labels `(β₁, b₁)` whose zig-zag rotation `hexRotate rest β₁ b₁` equals `(a', rest')`. -/
theorem hexStep_eq_sum_hexRotate {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [DecidableEq S] [DecidableEq Θ] [CommSemiring K] {m : ℕ}
    (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K)
    (γ₂ : Γ) (a' : S) (rest' : Fin (m + 1) → (Θ × S)) :
    hexStep W T (γ₂, a', rest') =
      ∑ γ₁ : Γ, ∑ a₁ : S, ∑ rest : Fin (m + 1) → (Θ × S), ∑ p : Θ × S,
        if hexRotate rest p.1 p.2 = (a', rest') then
          W (γ₁, a₁, rest) * T ⟨γ₁, a₁, (rest 0).1, γ₂, p.1, p.2⟩
        else 0 := by
  rw [hexStep_apply]
  refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have hsum :
      (∑ rest : Fin (m + 1) → (Θ × S), ∑ p : Θ × S,
        if hexRotate rest p.1 p.2 = (a', rest') then
          W (γ₁, a₁, rest) * T ⟨γ₁, a₁, (rest 0).1, γ₂, p.1, p.2⟩ else (0 : K)) =
      ∑ α₁ : Θ, ∑ rest : Fin (m + 1) → (Θ × S), ∑ p : Θ × S,
        if (rest 0).1 = α₁ ∧ hexRotate rest p.1 p.2 = (a', rest') then
          W (γ₁, a₁, rest) * T ⟨γ₁, a₁, α₁, γ₂, p.1, p.2⟩ else (0 : K) := by
    symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ by simp [ite_and]
  rw [hsum]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  simp_rw [hexRotate_eq_iff, ← Fintype.sum_prod_type']; symm
  let q₀ : (Fin (m + 1) → (Θ × S)) × (Θ × S) :=
    (Fin.cons (α₁, a') (Fin.init rest'), rest' (Fin.last m))
  rw [Finset.sum_eq_single q₀]
  · simp [q₀]
  · rintro ⟨rest, β₁, b₁⟩ _ hne
    rw [ite_eq_right_iff]; rintro ⟨rfl, hlast⟩; exact (hne (Prod.ext rfl hlast)).elim
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-! #### `(β₁, b₁)`-sliced matrix-multiplication representation for hexagonal contractions -/

/-- Flattens a hexagonal frontier state tensor `W` into a
`(S × (Fin m → (Θ × S))) × (Γ × S × Θ)` matrix whose column indices are `(γ₁, a₁, α₁)`. -/
def hexStateMatrix {Γ S Θ K : Type*} {m : ℕ} (W : HexState Γ S Θ m K) :
    Matrix (S × (Fin m → (Θ × S))) (Γ × S × Θ) K :=
  Matrix.of fun row col ↦ W (col.1, col.2.1, Fin.cons (col.2.2, row.1) row.2)
@[simp, grind =] lemma hexStateMatrix_apply {Γ S Θ K : Type*} {m : ℕ} (W : HexState Γ S Θ m K)
    (row : S × (Fin m → (Θ × S))) (col : Γ × S × Θ) :
    hexStateMatrix W row col = W (col.1, col.2.1, Fin.cons (col.2.2, row.1) row.2) := rfl

/-- Slices the six-index hexagonal tile tensor `T` at fixed floor labels `q = (β₁, b₁) : Θ × S`
into a `(Γ × S × Θ) × Γ` matrix. -/
def hexTileSliceMatrix {Γ S Θ K : Type*} (T : HexTile Γ S Θ → K) (q : Θ × S) :
    Matrix (Γ × S × Θ) Γ K :=
  Matrix.of fun col γ₂ ↦ T ⟨col.1, col.2.1, col.2.2, γ₂, q.1, q.2⟩
@[simp, grind =] lemma hexTileSliceMatrix_apply {Γ S Θ K : Type*} (T : HexTile Γ S Θ → K)
    (q : Θ × S) (col : Γ × S × Θ) (γ₂ : Γ) :
    hexTileSliceMatrix T q col γ₂ = T ⟨col.1, col.2.1, col.2.2, γ₂, q.1, q.2⟩ := rfl

/-- Batched `(β₁, b₁)`-sliced matrix-multiplication identity for `hexStep`. -/
theorem hexStep_eq_mul_sliceMatrix {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [CommSemiring K] {m : ℕ} (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K)
    (γ₂ : Γ) (a' : S) (rest' : Fin (m + 1) → (Θ × S)) :
    hexStep W T (γ₂, a', rest') =
      (hexStateMatrix W * hexTileSliceMatrix T (rest' (Fin.last m)))
        (a', Fin.init rest') γ₂ := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Explicit `Fin.snoc` form of the `(β₁, b₁)`-sliced matrix multiplication for `hexStep`. -/
theorem hexStep_snoc_eq_mul_sliceMatrix {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [CommSemiring K] {m : ℕ} (W : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K)
    (γ₂ : Γ) (a' : S) (initRest : Fin m → (Θ × S)) (q : Θ × S) :
    hexStep W T (γ₂, a', Fin.snoc initRest q) =
      (hexStateMatrix W * hexTileSliceMatrix T q) (a', initRest) γ₂ := by
  rw [hexStep_eq_mul_sliceMatrix, Fin.snoc_last, Fin.init_snoc]

/-! #### Semiring homomorphism functoriality for hexagonal contractions -/

/-- Applying a semiring homomorphism `f` entrywise preserves `hexInitialState`. -/
theorem map_hexInitialState {Γ S Θ K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂] {m : ℕ}
    (f : K₁ →+* K₂) (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ)
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) :
    f (hexInitialState sharpΓ sharpS sharpΘ s) = hexInitialState sharpΓ sharpS sharpΘ s := by
  classical simp only [hexInitialState_def]; split_ifs <;> simp

/-- Semiring homomorphisms commute with `hexStep`. -/
theorem map_hexStep {Γ S Θ K₁ K₂ : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [CommSemiring K₁] [CommSemiring K₂] {m : ℕ} (f : K₁ →+* K₂)
    (W : HexState Γ S Θ m K₁) (T : HexTile Γ S Θ → K₁)
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) :
    f (hexStep W T s) = hexStep (f ∘ W) (f ∘ T) s := by
  rcases s with ⟨γ₂, a', rest'⟩; simp [map_sum, map_mul]

/-- Semiring homomorphisms commute with `M`-step iterated `hexStep`. -/
theorem map_iterated_hexStep {Γ S Θ K₁ K₂ : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    [CommSemiring K₁] [CommSemiring K₂] {m : ℕ} (f : K₁ →+* K₂) (M : ℕ)
    (W₀ : HexState Γ S Θ m K₁) (T : HexTile Γ S Θ → K₁)
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) :
    f (((fun W ↦ hexStep W T)^[M] W₀) s) =
      ((fun W ↦ hexStep W (f ∘ T))^[M] (f ∘ W₀)) s := by
  induction M generalizing s with
  | zero => rfl
  | succ M ih =>
    have hfn :
        (f ∘ (fun W ↦ hexStep W T)^[M] W₀) =
          (fun W ↦ hexStep W (f ∘ T))^[M] (f ∘ W₀) :=
      funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_hexStep, hfn]

/-! #### Valid `M`-cell hexagonal helicoid tilings and exact weighted enumeration -/

/-- A valid `M`-cell hexagonal helicoid tiling of circumference `m + 2` between top zig-zag
frontier `topState` and bottom zig-zag frontier `botState`, enforcing lag-`1` vertical `Γ`-seams,
lag-`(m + 1)` `Θ`-seams, and lag-`(m + 2)` `S`-seams. -/
@[ext]
structure HexHelicoidTiling (Γ S Θ : Type*) (m M : ℕ)
    (topState botState : Γ × S × (Fin (m + 1) → (Θ × S))) where
  /-- Sequence of `M` unit hexagonal tiles along the helicoid strip. -/
  cells : Fin M → HexTile Γ S Θ
  /-- Lag-`1` vertical `Γ`-seam matching (`bottomRight` to `topLeft`). -/
  gamma_seam : IsStepSeam M topState.1 botState.1
    (fun k ↦ (cells k).topLeft) (fun k ↦ (cells k).bottomRight)
  /-- Lag-`(m + 1)` `\`-slanted `Θ`-seam matching (`bottomLeft` to `topRight`). -/
  theta_seam : IsLagSeam m M (hexThetaPins topState) (hexThetaPins botState)
    (fun k ↦ (cells k).topRight) (fun k ↦ (cells k).bottomLeft)
  /-- Lag-`(m + 2)` `/`-slanted `S`-seam matching (`bottom` to `top`). -/
  sigma_seam : IsLagSeam (m + 1) M (hexSigmaPins topState) (hexSigmaPins botState)
    (fun k ↦ (cells k).top) (fun k ↦ (cells k).bottom)

/-- Finite enumeration of valid `M`-cell hexagonal helicoid tilings over finite alphabets. -/
noncomputable instance instFintypeHexHelicoidTiling {Γ S Θ : Type*} [Fintype Γ] [Fintype S]
    [Fintype Θ] {m M : ℕ} {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))} :
    Fintype (HexHelicoidTiling Γ S Θ m M topState botState) := by
  classical
  let P : (Fin M → HexTile Γ S Θ) → Prop := fun c ↦
    IsStepSeam M topState.1 botState.1 (fun k ↦ (c k).topLeft) (fun k ↦ (c k).bottomRight) ∧
      IsLagSeam m M (hexThetaPins topState) (hexThetaPins botState)
        (fun k ↦ (c k).topRight) (fun k ↦ (c k).bottomLeft) ∧
      IsLagSeam (m + 1) M (hexSigmaPins topState) (hexSigmaPins botState)
        (fun k ↦ (c k).top) (fun k ↦ (c k).bottom)
  exact Fintype.ofEquiv {c // P c}
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, hc.1, hc.2.1, hc.2.2⟩
      invFun := fun t ↦ ⟨t.cells, t.gamma_seam, t.theta_seam, t.sigma_seam⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ by cases t; rfl }

/-- Multiplicative `K`-weight of an `M`-cell hexagonal helicoid tiling under tile weight `T`. -/
def HexHelicoidTiling.weight {Γ S Θ K : Type*} [CommSemiring K] {m M : ℕ}
    {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))}
    (t : HexHelicoidTiling Γ S Θ m M topState botState) (T : HexTile Γ S Θ → K) : K :=
  ∏ k : Fin M, T (t.cells k)
lemma HexHelicoidTiling.weight_def {Γ S Θ K : Type*} [CommSemiring K] {m M : ℕ}
    {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))}
    (t : HexHelicoidTiling Γ S Θ m M topState botState) (T : HexTile Γ S Θ → K) :
    t.weight T = ∏ k : Fin M, T (t.cells k) := rfl

/-- Semiring homomorphisms preserve the multiplicative weight of any hexagonal helicoid tiling. -/
theorem HexHelicoidTiling.map_weight {Γ S Θ K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    {m M : ℕ} {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))}
    (f : K₁ →+* K₂) (t : HexHelicoidTiling Γ S Θ m M topState botState)
    (T : HexTile Γ S Θ → K₁) :
    f (t.weight T) = t.weight (f ∘ T) := by simp [HexHelicoidTiling.weight, map_prod]

/-- Canonical empty `0`-cell hexagonal helicoid tiling when `botState = topState`. -/
def HexHelicoidTiling.empty {Γ S Θ : Type*} (m : ℕ)
    (s : Γ × S × (Fin (m + 1) → (Θ × S))) : HexHelicoidTiling Γ S Θ m 0 s s where
  cells := Fin.elim0
  gamma_seam := ⟨fun _ ↦ rfl, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  theta_seam := ⟨fun _ k ↦ k.elim0,
    fun i j hij ↦ by rw [show j = i from Fin.ext (by omega)],
    fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  sigma_seam := ⟨fun _ k ↦ k.elim0,
    fun i j hij ↦ by rw [show j = i from Fin.ext (by omega)],
    fun k ↦ k.elim0, fun k ↦ k.elim0⟩
private lemma isEmpty_hexHelicoidTiling_zero_of_ne {Γ S Θ : Type*} {m : ℕ}
    {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))} (hne : botState ≠ topState) :
    IsEmpty (HexHelicoidTiling Γ S Θ m 0 topState botState) := by
  refine ⟨fun t ↦ hne ((hexFrontierEquivPins Γ S Θ m).injective ?_)⟩
  refine Prod.ext (t.gamma_seam.zero_eq rfl).symm (Prod.ext ?_ ?_)
  · ext j; exact t.sigma_seam.bot_eq_top j j (Nat.zero_add j.val)
  · ext j; exact t.theta_seam.bot_eq_top j j (Nat.zero_add j.val)
private lemma subsingleton_hexHelicoidTiling_zero {Γ S Θ : Type*} {m : ℕ}
    {topState botState : Γ × S × (Fin (m + 1) → (Θ × S))} :
    Subsingleton (HexHelicoidTiling Γ S Θ m 0 topState botState) :=
  ⟨fun _ _ ↦ HexHelicoidTiling.ext (funext fun k ↦ k.elim0)⟩
private lemma hexHelicoidTiling_heq {Γ S Θ : Type*} {m M : ℕ}
    {topState bot₁ bot₂ : Γ × S × (Fin (m + 1) → (Θ × S))} (hbot : bot₁ = bot₂)
    (t₁ : HexHelicoidTiling Γ S Θ m M topState bot₁)
    (t₂ : HexHelicoidTiling Γ S Θ m M topState bot₂)
    (hcells : t₁.cells = t₂.cells) : HEq t₁ t₂ := by
  subst hbot; exact heq_of_eq (HexHelicoidTiling.ext hcells)
private lemma hexThetaPins_mid_eq {Γ S Θ : Type*} {m : ℕ}
    (γ₁ γ₂ : Γ) (a₁ a' : S) (α₁ : Θ) (rest' : Fin (m + 1) → (Θ × S)) :
    hexThetaPins (γ₁, a₁, Fin.cons (α₁, a') (Fin.init rest')) =
      Fin.cons α₁ (Fin.init (hexThetaPins (γ₂, a', rest'))) := by
  ext j; refine Fin.cases rfl (fun i ↦ ?_) j; simp [hexThetaPins, Fin.init_def]
private lemma hexSigmaPins_mid_eq {Γ S Θ : Type*} {m : ℕ}
    (γ₁ γ₂ : Γ) (a₁ a' : S) (α₁ : Θ) (rest' : Fin (m + 1) → (Θ × S)) :
    hexSigmaPins (γ₁, a₁, Fin.cons (α₁, a') (Fin.init rest')) =
      Fin.cons a₁ (Fin.init (hexSigmaPins (γ₂, a', rest'))) := by
  ext j
  refine Fin.cases rfl (fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k) j
  · simp [hexSigmaPins, Fin.init_def]
  · have hcs : (i.succ).castSucc = (i.castSucc).succ := Fin.ext (by simp [Fin.val_castSucc])
    simp only [hexSigmaPins_succ, Fin.cons_succ, Fin.init_def, hcs]
private lemma hexSigmaPins_last_eq {Γ S Θ : Type*} {m : ℕ}
    (γ₂ : Γ) (a' : S) (rest' : Fin (m + 1) → (Θ × S)) :
    hexSigmaPins (γ₂, a', rest') (Fin.last (m + 1)) = (rest' (Fin.last m)).2 := by
  rw [show Fin.last (m + 1) = (Fin.last m).succ from Fin.ext (by simp [Fin.val_last]),
    hexSigmaPins_succ]
/-- Truncates an `(M + 1)`-cell hexagonal helicoid tiling to its first `M` cells. -/
def HexHelicoidTiling.init {Γ S Θ : Type*} {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))} {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)}
    (t : HexHelicoidTiling Γ S Θ m (M + 1) topState (γ₂, a', rest')) :
    HexHelicoidTiling Γ S Θ m M topState
      ((t.cells (Fin.last M)).topLeft, (t.cells (Fin.last M)).top,
        Fin.cons ((t.cells (Fin.last M)).topRight, a') (Fin.init rest')) where
  cells := Fin.init t.cells
  gamma_seam := (isStepSeam_succ_iff.mp t.gamma_seam).2
  theta_seam := by
    rw [hexThetaPins_mid_eq _ γ₂ _ a' _ rest']; exact (isLagSeam_succ_iff.mp t.theta_seam).2
  sigma_seam := by
    rw [hexSigmaPins_mid_eq _ γ₂ _ a' _ rest']; exact (isLagSeam_succ_iff.mp t.sigma_seam).2
@[simp] lemma HexHelicoidTiling.cells_init {Γ S Θ : Type*} {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))} {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)}
    (t : HexHelicoidTiling Γ S Θ m (M + 1) topState (γ₂, a', rest')) :
    t.init.cells = Fin.init t.cells := rfl

/-- Appends one hexagonal tile `⟨γ₁, a₁, α₁, γ₂, β₁, b₁⟩` (with `(β₁, b₁) = rest' (Fin.last m)`)
to a valid `M`-cell hexagonal helicoid tiling. -/
def HexHelicoidTiling.snoc {Γ S Θ : Type*} {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))}
    {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)} (γ₁ : Γ) (a₁ : S) (α₁ : Θ)
    (t₀ : HexHelicoidTiling Γ S Θ m M topState (γ₁, a₁, Fin.cons (α₁, a') (Fin.init rest'))) :
    HexHelicoidTiling Γ S Θ m (M + 1) topState (γ₂, a', rest') where
  cells := Fin.snoc t₀.cells ⟨γ₁, a₁, α₁, γ₂, (rest' (Fin.last m)).1, (rest' (Fin.last m)).2⟩
  gamma_seam := by
    rw [isStepSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ HexTile.topLeft, init_comp_snoc _ _ HexTile.bottomRight, Fin.snoc_last]
    exact t₀.gamma_seam
  theta_seam := by
    rw [isLagSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ HexTile.topRight, init_comp_snoc _ _ HexTile.bottomLeft, Fin.snoc_last,
      ← hexThetaPins_mid_eq γ₁ γ₂ a₁ a' α₁ rest']; exact t₀.theta_seam
  sigma_seam := by
    rw [isLagSeam_succ_iff]; refine ⟨by rw [hexSigmaPins_last_eq]; simp, ?_⟩
    rw [init_comp_snoc _ _ HexTile.top, init_comp_snoc _ _ HexTile.bottom, Fin.snoc_last,
      ← hexSigmaPins_mid_eq γ₁ γ₂ a₁ a' α₁ rest']; exact t₀.sigma_seam
@[simp] lemma HexHelicoidTiling.cells_snoc {Γ S Θ : Type*} {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))}
    {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)} (γ₁ : Γ) (a₁ : S) (α₁ : Θ)
    (t₀ : HexHelicoidTiling Γ S Θ m M topState (γ₁, a₁, Fin.cons (α₁, a') (Fin.init rest'))) :
    (t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells = Fin.snoc t₀.cells
      (⟨γ₁, a₁, α₁, γ₂, (rest' (Fin.last m)).1, (rest' (Fin.last m)).2⟩ : HexTile Γ S Θ) := rfl

/-- Recursive decomposition equivalence peeling the final `(M)`-th unit hexagon off a valid
`(M + 1)`-cell hexagonal helicoid tiling. -/
def hexTilingSuccEquiv {Γ S Θ : Type*} (m M : ℕ)
    (topState : Γ × S × (Fin (m + 1) → (Θ × S)))
    (γ₂ : Γ) (a' : S) (rest' : Fin (m + 1) → (Θ × S)) :
    HexHelicoidTiling Γ S Θ m (M + 1) topState (γ₂, a', rest') ≃
      Σ p : Γ × S × Θ,
        HexHelicoidTiling Γ S Θ m M topState
          (p.1, p.2.1, Fin.cons (p.2.2, a') (Fin.init rest')) where
  toFun t :=
    ⟨((t.cells (Fin.last M)).topLeft, (t.cells (Fin.last M)).top,
        (t.cells (Fin.last M)).topRight), t.init⟩
  invFun s := s.2.snoc s.1.1 s.1.2.1 s.1.2.2
  left_inv t := by
    have hbr : (t.cells (Fin.last M)).bottomRight = γ₂ :=
      t.gamma_seam.prod_last_eq (Fin.last M) (by simp [Fin.val_last])
    have hbl : (t.cells (Fin.last M)).bottomLeft = (rest' (Fin.last m)).1 :=
      (t.theta_seam.bot_eq_prod (Fin.last M) (Fin.last m) (by simp only [Fin.val_last]; omega)).symm
    have hbot : (t.cells (Fin.last M)).bottom = (rest' (Fin.last m)).2 := by
      have h := (t.sigma_seam.bot_eq_prod (Fin.last M) (Fin.last (m + 1))
        (by simp only [Fin.val_last]; omega)).symm
      rwa [hexSigmaPins_last_eq] at h
    have hLast : (⟨(t.cells (Fin.last M)).topLeft, (t.cells (Fin.last M)).top,
        (t.cells (Fin.last M)).topRight, γ₂, (rest' (Fin.last m)).1,
        (rest' (Fin.last m)).2⟩ : HexTile Γ S Θ) = t.cells (Fin.last M) := by
      ext <;> simp [hbr, hbl, hbot]
    refine HexHelicoidTiling.ext ?_
    rw [HexHelicoidTiling.cells_snoc, HexHelicoidTiling.cells_init, hLast, Fin.snoc_init_self]
  right_inv := fun ⟨⟨γ₁, a₁, α₁⟩, t₀⟩ ↦ by
    dsimp only
    have hp1 : ((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).topLeft = γ₁ := by
      rw [HexHelicoidTiling.cells_snoc, Fin.snoc_last]
    have hp2 : ((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).top = a₁ := by
      rw [HexHelicoidTiling.cells_snoc, Fin.snoc_last]
    have hp3 : ((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).topRight = α₁ := by
      rw [HexHelicoidTiling.cells_snoc, Fin.snoc_last]
    have hbot :
        (((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).topLeft,
          ((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).top,
          Fin.cons (α := fun _ ↦ Θ × S)
            (((t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).cells (Fin.last M)).topRight, a') (Fin.init rest')) =
        (γ₁, a₁, Fin.cons (α := fun _ ↦ Θ × S) (α₁, a') (Fin.init rest')) := by rw [hp1, hp2, hp3]
    exact Sigma.ext (Prod.ext hp1 (Prod.ext hp2 hp3))
      (hexHelicoidTiling_heq hbot (t₀.snoc (γ₂ := γ₂) γ₁ a₁ α₁).init t₀
        (by rw [HexHelicoidTiling.cells_init, HexHelicoidTiling.cells_snoc, Fin.init_snoc]))
@[simp] lemma hexTilingSuccEquiv_symm_apply {Γ S Θ : Type*} {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))}
    {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)} (p : Γ × S × Θ)
    (t₀ : HexHelicoidTiling Γ S Θ m M topState
      (p.1, p.2.1, Fin.cons (p.2.2, a') (Fin.init rest'))) :
    (hexTilingSuccEquiv m M topState γ₂ a' rest').symm ⟨p, t₀⟩ = t₀.snoc p.1 p.2.1 p.2.2 := rfl
lemma weight_hexTilingSuccEquiv_symm {Γ S Θ K : Type*} [CommSemiring K] {m M : ℕ}
    {topState : Γ × S × (Fin (m + 1) → (Θ × S))}
    {γ₂ : Γ} {a' : S} {rest' : Fin (m + 1) → (Θ × S)} (p : Γ × S × Θ)
    (t₀ : HexHelicoidTiling Γ S Θ m M topState
      (p.1, p.2.1, Fin.cons (p.2.2, a') (Fin.init rest')))
    (T : HexTile Γ S Θ → K) :
    ((hexTilingSuccEquiv m M topState γ₂ a' rest').symm ⟨p, t₀⟩).weight T =
      t₀.weight T *
        T ⟨p.1, p.2.1, p.2.2, γ₂, (rest' (Fin.last m)).1, (rest' (Fin.last m)).2⟩ := by
  rw [hexTilingSuccEquiv_symm_apply, HexHelicoidTiling.weight_def, HexHelicoidTiling.cells_snoc,
    Fin.prod_univ_castSucc]
  simp [HexHelicoidTiling.weight_def]

section HexagonalEnumeration

variable {Γ S Θ K : Type*} [Fintype Γ] [Fintype S] [Fintype Θ] [CommSemiring K]

/-- Iterating `hexStep` `M` times from an arbitrary initial frontier state `W₀` evaluates at
`botState` to the `W₀`-weighted sum of total tiling weights over all top boundaries and valid
`M`-cell hexagonal helicoid tilings. -/
theorem iterated_hexStep_eq_sum_topState {m : ℕ} (M : ℕ)
    (W₀ : HexState Γ S Θ m K) (T : HexTile Γ S Θ → K)
    (botState : Γ × S × (Fin (m + 1) → (Θ × S))) :
    ((fun W ↦ hexStep W T)^[M] W₀) botState =
      ∑ topState : Γ × S × (Fin (m + 1) → (Θ × S)),
        W₀ topState * ∑ t : HexHelicoidTiling Γ S Θ m M topState botState, t.weight T := by
  induction M generalizing botState with
  | zero =>
    rw [Function.iterate_zero_apply]; symm
    rw [Finset.sum_eq_single botState]
    · have hsub : Subsingleton (HexHelicoidTiling Γ S Θ m 0 botState botState) :=
        subsingleton_hexHelicoidTiling_zero
      rw [Finset.sum_eq_single (HexHelicoidTiling.empty m botState)]
      · simp [HexHelicoidTiling.weight]
      · intro t _ hne; exact absurd (Subsingleton.elim t _) hne
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro topState _ hne
      have hempty : IsEmpty (HexHelicoidTiling Γ S Θ m 0 topState botState) :=
        isEmpty_hexHelicoidTiling_zero_of_ne hne.symm
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | succ M ih =>
    rcases botState with ⟨γ₂, a', rest'⟩
    rw [Function.iterate_succ_apply', hexStep_apply]
    simp_rw [← Fintype.sum_prod_type', ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun topState _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; symm
    rw [← (hexTilingSuccEquiv m M topState γ₂ a' rest').symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₀ _ ↦ weight_hexTilingSuccEquiv_symm p t₀ T

/-- `M`-step iterated `hexStep` starting from `hexInitialState sharpΓ sharpS sharpΘ` evaluates at
`botState` to the exact total `K`-weight of all valid `M`-cell hexagonal helicoid tilings with top
boundary `(sharpΓ, sharpS, const (sharpΘ, sharpS))` and bottom frontier `botState`. -/
theorem iterated_hexStep_eq_sum_weight {m : ℕ} (M : ℕ) (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ)
    (T : HexTile Γ S Θ → K) (botState : Γ × S × (Fin (m + 1) → (Θ × S))) :
    ((fun W ↦ hexStep W T)^[M] (hexInitialState sharpΓ sharpS sharpΘ)) botState =
      ∑ t : HexHelicoidTiling Γ S Θ m M
          (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS)) botState, t.weight T := by
  rw [iterated_hexStep_eq_sum_topState,
    Finset.sum_eq_single (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS))]
  · rw [hexInitialState_self, one_mul]
  · intro topState _ hne; rw [hexInitialState_of_ne hne, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

end HexagonalEnumeration

/-- Modular `ZMod p` enumeration invariance for hexagonal helicoid tilings: running `M` steps of
`hexStep` directly over `ZMod p` equals the `ZMod p` residue class of the exact `ℤ`-weighted
tiling sum. -/
theorem intCast_iterated_hexStep_zmod {Γ S Θ : Type*} [Fintype Γ] [Fintype S] [Fintype Θ]
    {m : ℕ} (p M : ℕ) (sharpΓ : Γ) (sharpS : S) (sharpΘ : Θ) (T : HexTile Γ S Θ → ℤ)
    (botState : Γ × S × (Fin (m + 1) → (Θ × S))) :
    ((fun W ↦ hexStep W (Int.castRingHom (ZMod p) ∘ T))^[M]
        (hexInitialState sharpΓ sharpS sharpΘ)) botState =
      ((∑ t : HexHelicoidTiling Γ S Θ m M
          (sharpΓ, sharpS, fun _ ↦ (sharpΘ, sharpS)) botState, t.weight T : ℤ) : ZMod p) := by
  have hinit :
      Int.castRingHom (ZMod p) ∘ hexInitialState (m := m) (K := ℤ) sharpΓ sharpS sharpΘ =
        hexInitialState (m := m) (K := ZMod p) sharpΓ sharpS sharpΘ :=
    funext (map_hexInitialState (Int.castRingHom (ZMod p)) sharpΓ sharpS sharpΘ)
  rw [← hinit, ← map_iterated_hexStep (Int.castRingHom (ZMod p)),
    iterated_hexStep_eq_sum_weight]
  rfl

/-! #### Concrete non-degenerate polyhex witness (`Bool` alphabets, circumference `3`, `M = 3`) -/

/-- Six-edge hexagonal tile weights for a Wang decomposition of monohexes (`1`-hexes) and dihexes
(`2`-hexes along either `Γ` or `Θ`) over `Bool` (`false` = boundary `♯`, `true` = internal bond). -/
def polyhexWitnessWeight (h : HexTile Bool Bool Bool) : ℕ :=
  match h.topLeft, h.top, h.topRight, h.bottomRight, h.bottomLeft, h.bottom with
  | false, false, false, false, false, false
  | false, false, false, true, false, false
  | true, false, false, false, false, false
  | false, false, false, false, true, false
  | false, false, true, false, false, false => 1
  | _, _, _, _, _, _ => 0
private lemma polyhexStep1_eval (γ₁ a₁ : Bool) (rest₁ : Fin 2 → (Bool × Bool)) :
    hexStep (m := 1) (hexInitialState (K := ℕ) false false false) polyhexWitnessWeight
      (γ₁, a₁, rest₁) =
      if a₁ = false ∧ rest₁ 0 = (false, false) ∧ (rest₁ 1).2 = false then
        (if γ₁ && (rest₁ 1).1 then 0 else 1)
      else 0 := by
  rw [hexStep_apply]
  by_cases hcond : a₁ = false ∧ rest₁ 0 = (false, false) ∧ (rest₁ 1).2 = false
  · simp only [hcond]
    rcases hcond with ⟨rfl, hr0, hr1⟩
    have hcons : Fin.cons (α := fun _ ↦ Bool × Bool) (false, false) (Fin.init rest₁) =
        fun _ : Fin 2 ↦ (false, false) :=
      funext fun i ↦ Fin.cases rfl
        (fun j ↦ by rw [Subsingleton.elim j 0, Fin.cons_succ]; exact hr0) i
    rcases h1 : rest₁ 1 with ⟨β₀, b₀⟩
    have hb0 : b₀ = false := by simpa [h1] using hr1
    subst hb0
    have hlast : rest₁ (Fin.last 1) = (β₀, false) := h1
    rw [hlast]; simp_rw [← Fintype.sum_prod_type']
    rw [Finset.sum_eq_single (false, false, false)]
    · rw [hcons, hexInitialState_self, one_mul]; cases γ₁ <;> cases β₀ <;> rfl
    · rintro ⟨γ₀, a₀, α₀⟩ _ hne
      have hst : (γ₀, a₀, Fin.cons (α := fun _ ↦ Bool × Bool) (α₀, false) (Fin.init rest₁)) ≠
          (false, false, fun _ : Fin 2 ↦ (false, false)) := by
        intro hc; rcases Prod.mk.inj hc with ⟨rfl, hc2⟩
        rcases Prod.mk.inj hc2 with ⟨rfl, hc3⟩
        rcases Prod.mk.inj (congr_fun hc3 0) with ⟨rfl, _⟩; exact hne rfl
      rw [hexInitialState_of_ne hst, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun γ₀ _ ↦ Finset.sum_eq_zero fun a₀ _ ↦
      Finset.sum_eq_zero fun α₀ _ ↦ ?_
    by_cases hst : (γ₀, a₀, Fin.cons (α := fun _ ↦ Bool × Bool) (α₀, a₁) (Fin.init rest₁)) =
        (false, false, fun _ : Fin 2 ↦ (false, false))
    · have hcons := congr_arg (fun q ↦ q.2.2) hst
      have hb0 : (rest₁ (Fin.last 1)).2 = true := Bool.eq_true_of_not_eq_false fun h2 ↦
        hcond ⟨congr_arg Prod.snd (congr_fun hcons 0), congr_fun hcons 1, h2⟩
      rw [hb0]; simp [polyhexWitnessWeight]
    · rw [hexInitialState_of_ne hst, zero_mul]
private lemma polyhexStep2_eval (γ₂ a₂ α₂ : Bool) :
    hexStep (m := 1)
      (hexStep (hexInitialState (K := ℕ) false false false) polyhexWitnessWeight)
      polyhexWitnessWeight
      (γ₂, a₂, Fin.cons (α₂, false) (Fin.init (fun _ : Fin 2 ↦ (false, false)))) =
      if a₂ = false then (if γ₂ = false ∧ α₂ = false then 2 else 1) else 0 := by
  rw [hexStep_apply]; simp_rw [polyhexStep1_eval]; simp only [Fintype.sum_bool, Fin.last]
  cases γ₂ <;> cases a₂ <;> cases α₂ <;> simp [polyhexWitnessWeight, Fin.init_def]

/-- Three-step iterated `hexStep` for the monohex-and-dihex tile set on circumference `3` (`m = 1`,
`M = 3` cells with pairwise distinct lags `1, 2, 3`) evaluates to `4`. -/
theorem iterated_hexStep_polyhexWitnessWeight_eq_four :
    ((fun W ↦ hexStep (m := 1) W polyhexWitnessWeight)^[3] (hexInitialState false false false))
      (false, false, fun _ ↦ (false, false)) = 4 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hexStep_apply]; simp_rw [polyhexStep2_eval]; simp [polyhexWitnessWeight]

/-- Non-degenerate positive enumeration witness: there are `4` weighted monohex/dihex tilings of the
`3`-cell circumference-`3` hexagonal helicoid with `false` (`♯`) outer boundary. -/
theorem sum_weight_polyhexWitnessWeight_eq_four :
    (∑ t : HexHelicoidTiling Bool Bool Bool 1 3 (false, false, fun _ ↦ (false, false))
      (false, false, fun _ ↦ (false, false)), t.weight polyhexWitnessWeight) = 4 := by
  rw [← iterated_hexStep_eq_sum_weight, iterated_hexStep_polyhexWitnessWeight_eq_four]

/-- Joint non-vacuity of `HexHelicoidTiling` on multi-character (`Bool`) alphabets and circumference
`3`. -/
theorem nonempty_hexHelicoidTiling_polyhex :
    Nonempty (HexHelicoidTiling Bool Bool Bool 1 3 (false, false, fun _ ↦ (false, false))
      (false, false, fun _ ↦ (false, false))) := by
  by_contra h; rw [not_nonempty_iff] at h
  have h4 := sum_weight_polyhexWitnessWeight_eq_four
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h4; omega


end Papers.arxiv_2503_17698

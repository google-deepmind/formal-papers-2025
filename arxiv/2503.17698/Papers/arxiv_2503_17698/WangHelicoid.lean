module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_17698.LatticeSeams
public import Papers.arxiv_2503_17698.ModularCrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Wang Tiles and Helicoid Tensor Network Contraction

This module formalizes `K`-Wang tiles, horizontal concatenation, helicoid frontier state tensors,
the contraction operator `W ⋉ T`, `b*`-sliced matrix multiplication and co-lexicographic indexing,
valid `n`-tile helicoid tilings, the exact contraction-equals-weighted-sum theorem, and `ZMod p`
modular projection invariance (`arXiv:2503.17698`, Sections 2.1 & 3.1a).

## Main declarations

* `WangTile`, `WangTile.transpose`, `WangTileSet`, `horizConcat`, `horizConcatProp`,
  `horizConcatBool`.
* `HelicoidState`, `helicoidRotate`, `helicoidInitialState`, `helicoidStep`, `helicoidFold`,
  `stateToMatrix`, `tileSliceMatrix`, `helicoidStep_snoc_eq_mul_sliceMatrix`,
  `helicoidStateColexIndex_snoc`, `map_helicoidFold`.
* `HelicoidTiling`, `HelicoidTiling.weight`, `helicoidTilingSuccEquiv`,
  `helicoidFold_eq_sum_topState`, `helicoidFold_initial_eq_sum_weight`,
  `intCast_helicoidFold_zmod`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Section 2.1 (lines 165–186) and Section 3.1a (lines 405–602).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Part 1: Wang Tiles and Weighted `K`-Wang Tile Sets -/

section WangTiles

/-- A unit square Wang tile with horizontal edge characters (`left`, `right`) in `Θ` and
vertical edge characters (`top`, `bottom`) in `S`. -/
@[ext]
structure WangTile (Θ S : Type*) where
  /-- Left edge character (`α`). -/
  left : Θ
  /-- Top edge character (`a`). -/
  top : S
  /-- Bottom edge character (`b`). -/
  bottom : S
  /-- Right edge character (`β`). -/
  right : Θ
  deriving DecidableEq

/-- Canonical equivalence between `WangTile Θ S` and `Θ × S × S × Θ`. -/
def WangTile.equivProd (Θ S : Type*) : WangTile Θ S ≃ Θ × S × S × Θ where
  toFun t := (t.left, t.top, t.bottom, t.right)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

@[simp, grind =] lemma WangTile.equivProd_apply {Θ S : Type*} (t : WangTile Θ S) :
    WangTile.equivProd Θ S t = (t.left, t.top, t.bottom, t.right) := rfl
@[simp, grind =] lemma WangTile.equivProd_symm_apply {Θ S : Type*} (p : Θ × S × S × Θ) :
    (WangTile.equivProd Θ S).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Finite enumeration of Wang tiles over finite horizontal and vertical alphabets. -/
instance instFintypeWangTile {Θ S : Type*} [Fintype Θ] [Fintype S] :
    Fintype (WangTile Θ S) :=
  Fintype.ofEquiv (Θ × S × S × Θ) (WangTile.equivProd Θ S).symm

/-- Transposing a Wang tile swaps horizontal and vertical edge alphabets via
`(left, top, bottom, right) ↦ (top, left, right, bottom)`, matching matrix/chessboard
transposition `(col, row) ↦ (row, col)` (left ↔ top, right ↔ bottom). -/
def WangTile.transpose {Θ S : Type*} : WangTile Θ S ≃ WangTile S Θ where
  toFun t := ⟨t.top, t.left, t.right, t.bottom⟩
  invFun t := ⟨t.top, t.left, t.right, t.bottom⟩
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl
lemma WangTile.transpose_def {Θ S : Type*} (t : WangTile Θ S) :
    WangTile.transpose t = ⟨t.top, t.left, t.right, t.bottom⟩ := rfl
@[simp, grind =] lemma WangTile.transpose_left {Θ S : Type*} (t : WangTile Θ S) :
    (WangTile.transpose t).left = t.top := rfl
@[simp, grind =] lemma WangTile.transpose_top {Θ S : Type*} (t : WangTile Θ S) :
    (WangTile.transpose t).top = t.left := rfl
@[simp, grind =] lemma WangTile.transpose_bottom {Θ S : Type*} (t : WangTile Θ S) :
    (WangTile.transpose t).bottom = t.right := rfl
@[simp, grind =] lemma WangTile.transpose_right {Θ S : Type*} (t : WangTile Θ S) :
    (WangTile.transpose t).right = t.bottom := rfl
@[simp, grind =] lemma WangTile.transpose_symm {Θ S : Type*} :
    (WangTile.transpose (Θ := Θ) (S := S)).symm = WangTile.transpose := rfl
@[simp, grind =] lemma WangTile.transpose_transpose {Θ S : Type*} (t : WangTile Θ S) :
    WangTile.transpose (WangTile.transpose t) = t := by cases t; rfl

/-- A weighted `K`-Wang tile set, assigning each Wang tile `⟨α, a, b, β⟩` a weight in `K`. -/
abbrev WangTileSet (Θ S K : Type*) : Type _ := WangTile Θ S → K

/-- Horizontal concatenation `T₁ ∘ T₂` of two `K`-Wang tile sets, summing over the shared
internal horizontal edge character `γ : Θ`. -/
def horizConcat {Θ S K : Type*} [Fintype Θ] [CommSemiring K]
    (T₁ T₂ : WangTileSet Θ S K) : WangTileSet Θ (S × S) K :=
  fun t ↦ ∑ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ * T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩
lemma horizConcat_def {Θ S K : Type*} [Fintype Θ] [CommSemiring K]
    (T₁ T₂ : WangTileSet Θ S K) :
    horizConcat T₁ T₂ = fun t ↦
      ∑ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ * T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩ := rfl
@[simp, grind =] lemma horizConcat_apply {Θ S K : Type*} [Fintype Θ] [CommSemiring K]
    (T₁ T₂ : WangTileSet Θ S K) (t : WangTile Θ (S × S)) :
    horizConcat T₁ T₂ t =
      ∑ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ * T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩ := rfl

/-- Semiring homomorphisms commute with horizontal concatenation of `K`-Wang tile sets. -/
theorem map_horizConcat {Θ S K₁ K₂ : Type*} [Fintype Θ] [CommSemiring K₁] [CommSemiring K₂]
    (f : K₁ →+* K₂) (T₁ T₂ : WangTileSet Θ S K₁) (t : WangTile Θ (S × S)) :
    f (horizConcat T₁ T₂ t) = horizConcat (f ∘ T₁) (f ∘ T₂) t := by simp [map_sum, map_mul]

/-- Unweighted (`Prop`-valued) horizontal concatenation of two Wang tile sets. -/
def horizConcatProp {Θ S : Type*} (T₁ T₂ : WangTile Θ S → Prop) : WangTile Θ (S × S) → Prop :=
  fun t ↦ ∃ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ ∧ T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩
lemma horizConcatProp_iff {Θ S : Type*} (T₁ T₂ : WangTile Θ S → Prop) (t : WangTile Θ (S × S)) :
    horizConcatProp T₁ T₂ t ↔
      ∃ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ ∧ T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩ :=
  Iff.rfl

/-- Boolean semiring horizontal concatenation of two unweighted `Bool`-valued Wang tile sets. -/
def horizConcatBool {Θ S : Type*} [Fintype Θ] (T₁ T₂ : WangTileSet Θ S Bool) :
    WangTileSet Θ (S × S) Bool :=
  fun t ↦ decide (∃ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ = true ∧
    T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩ = true)
lemma horizConcatBool_def {Θ S : Type*} [Fintype Θ] (T₁ T₂ : WangTileSet Θ S Bool)
    (t : WangTile Θ (S × S)) :
    horizConcatBool T₁ T₂ t =
      decide (∃ γ : Θ, T₁ ⟨t.left, t.top.1, t.bottom.1, γ⟩ = true ∧
        T₂ ⟨γ, t.top.2, t.bottom.2, t.right⟩ = true) := rfl

/-- Boolean horizontal concatenation holds iff some shared seam character matches two present
tiles, agreeing with `horizConcatProp`. -/
theorem horizConcatBool_iff {Θ S : Type*} [Fintype Θ] (T₁ T₂ : WangTileSet Θ S Bool)
    (t : WangTile Θ (S × S)) :
    horizConcatBool T₁ T₂ t = true ↔
      horizConcatProp (fun u ↦ T₁ u = true) (fun u ↦ T₂ u = true) t := by
  simp [horizConcatBool, horizConcatProp]

/-- Non-vanishing of `ℕ`-weighted horizontal concatenation of `{0, 1}` indicator tile sets agrees
with Boolean horizontal concatenation `horizConcatBool`. -/
theorem horizConcat_indicator_ne_zero_iff {Θ S : Type*} [Fintype Θ]
    (T₁ T₂ : WangTileSet Θ S Bool) (t : WangTile Θ (S × S)) :
    horizConcat (fun u ↦ if T₁ u then (1 : ℕ) else 0) (fun u ↦ if T₂ u then (1 : ℕ) else 0) t ≠ 0 ↔
      horizConcatBool T₁ T₂ t = true := by
  rw [horizConcat_apply, horizConcatBool_iff, horizConcatProp_iff]
  simp only [ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero,
    ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, not_forall, not_or]
  constructor
  · rintro ⟨γ, h1, h2⟩; exact ⟨γ, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
  · rintro ⟨γ, h1, h2⟩; exact ⟨γ, by simp [h1], by simp [h2]⟩

end WangTiles

/-! ### Part 2: Helicoid Frontier States, Contraction `W ⋉ T`, and Batched Matrix Multiplication -/

section HelicoidContraction

/-- Helicoid frontier state tensor `(α, a_1, ..., a_l) ↦ K` representing a `K`-weighted word set
over `Θ × S^l` along the circumference-`l` boundary of a square helicoid. -/
abbrev HelicoidState (Θ S : Type*) (l : ℕ) (K : Type*) : Type _ := (Θ × (Fin l → S)) → K

/-- Left-shift rotation on vertical frontier words of circumference `l + 1`, dropping `a 0` and
appending the newly exposed bottom edge character `b` at the last slot. -/
def helicoidRotate {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b : S) : Fin (l + 1) → S :=
  Fin.snoc (Fin.tail a) b
lemma helicoidRotate_def {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b : S) :
    helicoidRotate a b = Fin.snoc (Fin.tail a) b := rfl
@[simp, grind =] lemma helicoidRotate_castSucc {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b : S)
    (i : Fin l) : helicoidRotate a b i.castSucc = a i.succ := by simp [helicoidRotate, Fin.tail]
@[simp, grind =] lemma helicoidRotate_last {S : Type*} {l : ℕ} (a : Fin (l + 1) → S) (b : S) :
    helicoidRotate a b (Fin.last l) = b := by simp [helicoidRotate]

/-- Unique reconstruction of `(a, b)` from `a 0 = a₁` and `helicoidRotate a b = w`. -/
lemma helicoidRotate_eq_iff {S : Type*} {l : ℕ} {a w : Fin (l + 1) → S} {a₁ b : S} :
    a 0 = a₁ ∧ helicoidRotate a b = w ↔
      a = Fin.cons a₁ (Fin.init w) ∧ b = w (Fin.last l) := by
  constructor
  · rintro ⟨ha0, hrot⟩
    have htail : Fin.tail a = Fin.init w := by rw [← hrot, helicoidRotate, Fin.init_snoc]
    have hlast : b = w (Fin.last l) := by rw [← hrot, helicoidRotate_last]
    refine ⟨?_, hlast⟩; rw [← Fin.cons_self_tail a, ha0, htail]
  · rintro ⟨rfl, rfl⟩; exact ⟨Fin.cons_zero _ _, by simp [helicoidRotate]⟩

/-- Initial basis state tensor `δ_{(sharpΘ, const sharpS)}` assigning weight `1` to the uniform
boundary word `(sharpΘ, sharpS, ..., sharpS)` and `0` to all other frontier words. -/
noncomputable def helicoidInitialState {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) : HelicoidState Θ S l K :=
  fun s ↦ by classical exact if s = (sharpΘ, fun _ ↦ sharpS) then 1 else 0
lemma helicoidInitialState_def {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    [DecidableEq Θ] [DecidableEq S] (sharpΘ : Θ) (sharpS : S) (s : Θ × (Fin l → S)) :
    helicoidInitialState sharpΘ sharpS s =
      (if s = (sharpΘ, fun _ ↦ sharpS) then (1 : K) else 0) := by unfold helicoidInitialState; congr
@[simp, grind =] lemma helicoidInitialState_self {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) :
    helicoidInitialState (l := l) (K := K) sharpΘ sharpS (sharpΘ, fun _ ↦ sharpS) = 1 := by
  simp [helicoidInitialState]
lemma helicoidInitialState_of_ne {Θ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    {sharpΘ : Θ} {sharpS : S} {s : Θ × (Fin l → S)} (hs : s ≠ (sharpΘ, fun _ ↦ sharpS)) :
    helicoidInitialState (K := K) sharpΘ sharpS s = 0 := by simp [helicoidInitialState, hs]

/-- Single-tile helicoid contraction operator `W ⋉ T` on circumference `l + 1`, contracting the
exposed `(α₁, a₁)` seam against `T ⟨α₁, a₁, b₁, α₂⟩` and rotating `b₁` to the end. -/
def helicoidStep {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ}
    (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K) :
    HelicoidState Θ S (l + 1) K :=
  fun s ↦ ∑ α₁ : Θ, ∑ a₁ : S, W (α₁, Fin.cons a₁ (Fin.init s.2)) * T ⟨α₁, a₁, s.2 (Fin.last l), s.1⟩
lemma helicoidStep_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ}
    (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K) :
    helicoidStep W T = fun s ↦
      ∑ α₁ : Θ, ∑ a₁ : S, W (α₁, Fin.cons a₁ (Fin.init s.2)) * T ⟨α₁, a₁, s.2 (Fin.last l), s.1⟩ :=
  rfl
@[simp, grind =] lemma helicoidStep_apply {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {l : ℕ} (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K)
    (α₂ : Θ) (w : Fin (l + 1) → S) :
    helicoidStep W T (α₂, w) =
      ∑ α₁ : Θ, ∑ a₁ : S, W (α₁, Fin.cons a₁ (Fin.init w)) * T ⟨α₁, a₁, w (Fin.last l), α₂⟩ :=
  rfl

/-- Equivalence between `helicoidStep` and summing over pre-step states rotating to `w`. -/
theorem helicoidStep_eq_sum_helicoidRotate {Θ S K : Type*} [Fintype Θ] [Fintype S] [DecidableEq S]
    [CommSemiring K] {l : ℕ} (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K)
    (α₂ : Θ) (w : Fin (l + 1) → S) :
    helicoidStep W T (α₂, w) =
      ∑ α₁ : Θ, ∑ a : Fin (l + 1) → S, ∑ b : S,
        if helicoidRotate a b = w then W (α₁, a) * T ⟨α₁, a 0, b, α₂⟩ else 0 := by
  rw [helicoidStep_apply]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  have hsum :
      (∑ a : Fin (l + 1) → S, ∑ b : S,
        if helicoidRotate a b = w then W (α₁, a) * T ⟨α₁, a 0, b, α₂⟩ else (0 : K)) =
      ∑ a₁ : S, ∑ a : Fin (l + 1) → S, ∑ b : S,
        if a 0 = a₁ ∧ helicoidRotate a b = w then W (α₁, a) * T ⟨α₁, a₁, b, α₂⟩ else (0 : K) := by
    symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ by simp [ite_and]
  rw [hsum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  simp_rw [helicoidRotate_eq_iff, ← Fintype.sum_prod_type']; symm
  let p₀ : (Fin (l + 1) → S) × S := (Fin.cons a₁ (Fin.init w), w (Fin.last l))
  rw [Finset.sum_eq_single p₀]
  · simp [p₀]
  · rintro ⟨a, b⟩ _ hne; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hne rfl).elim
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Position-dependent helicoid contraction fold `W_{i+1} = W_i ⋉ T_i`. -/
def helicoidFold {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ} :
    {n : ℕ} → HelicoidState Θ S (l + 1) K → (Fin n → WangTileSet Θ S K) →
      HelicoidState Θ S (l + 1) K
  | 0, W₀, _ => W₀
  | _ + 1, W₀, Ts => helicoidStep (helicoidFold W₀ (Fin.init Ts)) (Ts (Fin.last _))
@[simp, grind =] lemma helicoidFold_zero {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {l : ℕ} (W₀ : HelicoidState Θ S (l + 1) K) (Ts : Fin 0 → WangTileSet Θ S K) :
    helicoidFold W₀ Ts = W₀ := rfl
lemma helicoidFold_succ {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l n : ℕ}
    (W₀ : HelicoidState Θ S (l + 1) K) (Ts : Fin (n + 1) → WangTileSet Θ S K) :
    helicoidFold W₀ Ts = helicoidStep (helicoidFold W₀ (Fin.init Ts)) (Ts (Fin.last n)) := rfl
@[simp, grind =] lemma helicoidFold_snoc {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {l n : ℕ} (W₀ : HelicoidState Θ S (l + 1) K) (Ts : Fin n → WangTileSet Θ S K)
    (T : WangTileSet Θ S K) :
    helicoidFold W₀ (Fin.snoc Ts T) = helicoidStep (helicoidFold W₀ Ts) T := by
  rw [helicoidFold_succ, Fin.init_snoc, Fin.snoc_last]

/-- Uniform tile-set specialization: folding a constant tile set `T` for `n` steps coincides with
`n`-fold iteration of `fun W ↦ helicoidStep W T`. -/
theorem helicoidFold_const {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ}
    (n : ℕ) (W₀ : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K) :
    helicoidFold W₀ (fun _ : Fin n ↦ T) = (fun W ↦ helicoidStep W T)^[n] W₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [helicoidFold_succ, Function.iterate_succ_apply']
    exact congrArg (fun W ↦ helicoidStep W T) ih

/-- Folding along a concatenated schedule `Fin.append Ts₁ Ts₂` composes the two folds. -/
theorem helicoidFold_append {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l m n : ℕ}
    (W₀ : HelicoidState Θ S (l + 1) K) (Ts₁ : Fin m → WangTileSet Θ S K)
    (Ts₂ : Fin n → WangTileSet Θ S K) :
    helicoidFold W₀ (Fin.append Ts₁ Ts₂) = helicoidFold (helicoidFold W₀ Ts₁) Ts₂ := by
  induction n with
  | zero =>
    have happ : Fin.append Ts₁ Ts₂ = Ts₁ ∘ finCongr (Nat.add_zero m) := by
      ext k t; simp only [Function.comp_apply, Fin.append, Fin.addCases, finCongr_apply]
      split_ifs with hk <;> [rfl; omega]
    have hfold : helicoidFold W₀ (Ts₁ ∘ finCongr (Nat.add_zero m)) = helicoidFold W₀ Ts₁ := rfl
    rw [helicoidFold_zero, happ, hfold]
  | succ n ih =>
    have hmul : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    have hinit : Fin.init ((Fin.append Ts₁ Ts₂) ∘ finCongr hmul.symm) =
        Fin.append Ts₁ (Fin.init Ts₂) := by
      ext k t
      have hsubgoal : (Fin.append Ts₁ Ts₂) ((finCongr hmul.symm) k.castSucc) =
          Fin.append Ts₁ (Fin.init Ts₂) k := by
        by_cases h1 : k.1 < m
        · have hcast : ((finCongr hmul.symm) k.castSucc) = Fin.castAdd (n + 1) ⟨k.1, h1⟩ := by
            apply Fin.ext; simp
          have hcast' : k = Fin.castAdd n ⟨k.1, h1⟩ := by apply Fin.ext; rfl
          rw [hcast, Fin.append_left]; conv_rhs => rw [hcast', Fin.append_left]
        · have hkge : m ≤ k.1 := not_lt.mp h1
          have hsub : k.1 - m < n := by omega
          have hcast : ((finCongr hmul.symm) k.castSucc) =
              Fin.natAdd m (Fin.castSucc ⟨k.1 - m, hsub⟩) := by
            apply Fin.ext; simp [Fin.val_castSucc]; omega
          have hcast' : k = Fin.natAdd m ⟨k.1 - m, hsub⟩ := by apply Fin.ext; simp; omega
          rw [hcast, Fin.append_right]; conv_rhs => rw [hcast', Fin.append_right]
          rfl
      exact congrArg (fun f ↦ f t) hsubgoal
    have hlast : (Fin.append Ts₁ Ts₂ ∘ finCongr hmul.symm) (Fin.last (m + n)) =
        Ts₂ (Fin.last n) := by
      rw [Function.comp_apply]
      have hcast : ((finCongr hmul.symm) (Fin.last (m + n))) = Fin.natAdd m (Fin.last n) := by
        apply Fin.ext; simp [Fin.val_last]
      rw [hcast, Fin.append_right]
    have hcong : helicoidFold W₀ (Fin.append Ts₁ Ts₂) =
        helicoidFold W₀ ((Fin.append Ts₁ Ts₂) ∘ finCongr hmul.symm) := by
      clear ih hinit hlast; cases hmul; rfl
    rw [hcong, helicoidFold_succ, helicoidFold_succ, hinit, hlast, ih (Fin.init Ts₂)]

/-! #### Batched `b*`-slice matrix multiplication and co-lexicographic contiguous indexing -/

/-- Reshapes a helicoid frontier state `W` into a `(Fin l → S) × (Θ × S)` matrix. -/
def stateToMatrix {Θ S K : Type*} {l : ℕ} (W : HelicoidState Θ S (l + 1) K) :
    Matrix (Fin l → S) (Θ × S) K :=
  Matrix.of fun rest p ↦ W (p.1, Fin.cons p.2 rest)
lemma stateToMatrix_def {Θ S K : Type*} {l : ℕ} (W : HelicoidState Θ S (l + 1) K) :
    stateToMatrix W = Matrix.of fun rest p ↦ W (p.1, Fin.cons p.2 rest) := rfl
@[simp, grind =] lemma stateToMatrix_apply {Θ S K : Type*} {l : ℕ}
    (W : HelicoidState Θ S (l + 1) K) (rest : Fin l → S) (p : Θ × S) :
    stateToMatrix W rest p = W (p.1, Fin.cons p.2 rest) := rfl

/-- Slices a `K`-Wang tile set `T` at a fixed bottom edge character `b : S`. -/
def tileSliceMatrix {Θ S K : Type*} (T : WangTileSet Θ S K) (b : S) : Matrix (Θ × S) Θ K :=
  Matrix.of fun p α₂ ↦ T ⟨p.1, p.2, b, α₂⟩
lemma tileSliceMatrix_def {Θ S K : Type*} (T : WangTileSet Θ S K) (b : S) :
    tileSliceMatrix T b = Matrix.of fun p α₂ ↦ T ⟨p.1, p.2, b, α₂⟩ := rfl
@[simp, grind =] lemma tileSliceMatrix_apply {Θ S K : Type*} (T : WangTileSet Θ S K) (b : S)
    (p : Θ × S) (α₂ : Θ) : tileSliceMatrix T b p α₂ = T ⟨p.1, p.2, b, α₂⟩ := rfl

/-- Exact `b*`-slice matrix-multiplication identity for `helicoidStep`. -/
theorem helicoidStep_eq_mul_sliceMatrix {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {l : ℕ} (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K)
    (α₂ : Θ) (w : Fin (l + 1) → S) :
    helicoidStep W T (α₂, w) =
      (stateToMatrix W * tileSliceMatrix T (w (Fin.last l))) (Fin.init w) α₂ := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Explicit `Fin.snoc` form of batched `b*`-slice matrix multiplication for `helicoidStep`. -/
theorem helicoidStep_snoc_eq_mul_sliceMatrix {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {l : ℕ} (W : HelicoidState Θ S (l + 1) K) (T : WangTileSet Θ S K)
    (α₂ : Θ) (rest : Fin l → S) (b : S) :
    helicoidStep W T (α₂, Fin.snoc rest b) =
      (stateToMatrix W * tileSliceMatrix T b) rest α₂ := by
  rw [helicoidStep_eq_mul_sliceMatrix, Fin.snoc_last, Fin.init_snoc]

/-- Alphabet-size profile `(θ, σ, ..., σ)` of length `l + 1` for a helicoid frontier state. -/
def helicoidShape (θ σ l : ℕ) : Fin (l + 1) → ℕ := Fin.cons θ (fun _ ↦ σ)
@[simp, grind =] lemma helicoidShape_zero (θ σ l : ℕ) : helicoidShape θ σ l 0 = θ := rfl
@[simp, grind =] lemma helicoidShape_succ (θ σ l : ℕ) (i : Fin l) :
    helicoidShape θ σ l i.succ = σ := rfl
@[simp, grind =] lemma prod_helicoidShape (θ σ l : ℕ) :
    (∏ i : Fin (l + 1), helicoidShape θ σ l i) = θ * σ ^ l := by
  rw [Fin.prod_univ_succ]; simp [helicoidShape]

/-- Dependent tuple `(α, w₀, ..., w_{l-1})` corresponding to `(α, w)` along `helicoidShape`. -/
def helicoidFrontierTuple {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ) :
    (i : Fin (l + 1)) → Fin (helicoidShape θ σ l i) := Fin.cases α w
@[simp, grind =] lemma helicoidFrontierTuple_zero {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ) :
    helicoidFrontierTuple α w 0 = α := rfl
@[simp, grind =] lemma helicoidFrontierTuple_succ {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ)
    (i : Fin l) : helicoidFrontierTuple α w i.succ = w i := rfl

/-- Co-lexicographic flat index of `(α, w) : Fin θ × (Fin l → Fin σ)`. -/
def helicoidStateColexIndex {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ) : ℕ :=
  colexIndex (helicoidShape θ σ l) (helicoidFrontierTuple α w)
lemma helicoidStateColexIndex_def {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ) :
    helicoidStateColexIndex α w =
      colexIndex (helicoidShape θ σ l) (helicoidFrontierTuple α w) := rfl

/-- Exact mixed-radix expansion `α + θ * colexIndex (const σ) w` of `helicoidStateColexIndex`. -/
theorem helicoidStateColexIndex_eq {θ σ l : ℕ} (α : Fin θ) (w : Fin l → Fin σ) :
    helicoidStateColexIndex α w = α.1 + θ * colexIndex (fun _ : Fin l ↦ σ) w := by
  have hcons : helicoidFrontierTuple α w =
      Fin.cons (α := fun i ↦ Fin (helicoidShape θ σ l i)) α w := by
    ext i; cases i using Fin.cases <;> rfl
  rw [helicoidStateColexIndex_def, hcons]; exact colexIndex_cons (helicoidShape θ σ l) α w

/-- Contiguous-block `b*`-slice co-lexicographic indexing theorem. -/
theorem helicoidStateColexIndex_snoc {θ σ l : ℕ} (α : Fin θ) (rest : Fin l → Fin σ) (b : Fin σ) :
    helicoidStateColexIndex α (Fin.snoc rest b) =
      helicoidStateColexIndex α rest + (θ * σ ^ l) * b.1 := by
  rw [helicoidStateColexIndex_eq, helicoidStateColexIndex_eq, colexIndex_snoc_const]; ring

/-- Input-state matrix reshaping co-lexicographic identity. -/
theorem helicoidStateColexIndex_cons {θ σ l : ℕ} (α₁ : Fin θ) (a₁ : Fin σ) (rest : Fin l → Fin σ) :
    helicoidStateColexIndex α₁ (Fin.cons a₁ rest) =
      (α₁.1 + θ * a₁.1) + (θ * σ) * colexIndex (fun _ : Fin l ↦ σ) rest := by
  rw [helicoidStateColexIndex_eq, colexIndex_cons (fun _ : Fin (l + 1) ↦ σ) a₁ rest]
  change α₁.1 + θ * (a₁.1 + σ * colexIndex (fun _ : Fin l ↦ σ) rest) = _; ring

/-- When `♯ = 0` is the first character, `(0, fun _ ↦ 0)` sits at flat co-lexicographic index 0. -/
@[simp, grind =] theorem helicoidStateColexIndex_zero {θ σ l : ℕ} [NeZero θ] [NeZero σ] :
    helicoidStateColexIndex (0 : Fin θ) (fun _ : Fin l ↦ (0 : Fin σ)) = 0 := by
  rw [helicoidStateColexIndex_eq]
  have hzero : colexIndex (fun _ : Fin l ↦ σ) (fun _ : Fin l ↦ (0 : Fin σ)) = 0 := by
    rw [colexIndex_def]; exact Finset.sum_eq_zero fun k _ ↦ by simp
  simp [hzero]

/-- Equivalence between `Fin θ × (Fin l → Fin σ)` and dependent tuples along `helicoidShape`. -/
def helicoidFrontierTupleEquiv (θ σ l : ℕ) :
    (Fin θ × (Fin l → Fin σ)) ≃ ((i : Fin (l + 1)) → Fin (helicoidShape θ σ l i)) where
  toFun p := helicoidFrontierTuple p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := by ext i; cases i using Fin.cases <;> rfl

/-- Co-lexicographic bijection between `Fin θ × (Fin l → Fin σ)` and `Fin (θ * σ ^ l)`. -/
def helicoidFrontierEquiv (θ σ l : ℕ) : (Fin θ × (Fin l → Fin σ)) ≃ Fin (θ * σ ^ l) :=
  (helicoidFrontierTupleEquiv θ σ l).trans
    ((colexEquiv (helicoidShape θ σ l)).trans (finCongr (prod_helicoidShape θ σ l)))

@[simp, grind =] lemma val_helicoidFrontierEquiv_apply {θ σ l : ℕ} (α : Fin θ)
    (w : Fin l → Fin σ) :
    (helicoidFrontierEquiv θ σ l (α, w)).1 = helicoidStateColexIndex α w := rfl

/-! #### Semiring homomorphism functoriality -/

/-- Applying a semiring homomorphism `f` entrywise preserves `helicoidInitialState`. -/
theorem map_helicoidInitialState {Θ S K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂] {l : ℕ}
    (f : K₁ →+* K₂) (sharpΘ : Θ) (sharpS : S) (s : Θ × (Fin l → S)) :
    f (helicoidInitialState sharpΘ sharpS s) = helicoidInitialState sharpΘ sharpS s := by
  classical simp only [helicoidInitialState_def]; split_ifs <;> simp

/-- Semiring homomorphisms commute with the single-tile helicoid contraction `helicoidStep`. -/
theorem map_helicoidStep {Θ S K₁ K₂ : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K₁] [CommSemiring K₂] {l : ℕ} (f : K₁ →+* K₂)
    (W : HelicoidState Θ S (l + 1) K₁) (T : WangTileSet Θ S K₁)
    (s : Θ × (Fin (l + 1) → S)) :
    f (helicoidStep W T s) = helicoidStep (f ∘ W) (f ∘ T) s := by
  rcases s with ⟨α₂, w⟩; simp [map_sum, map_mul]

/-- Semiring homomorphisms commute with the position-dependent contraction fold `helicoidFold`. -/
theorem map_helicoidFold {Θ S K₁ K₂ : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K₁] [CommSemiring K₂] {l n : ℕ} (f : K₁ →+* K₂)
    (W₀ : HelicoidState Θ S (l + 1) K₁) (Ts : Fin n → WangTileSet Θ S K₁)
    (s : Θ × (Fin (l + 1) → S)) :
    f (helicoidFold W₀ Ts s) = helicoidFold (f ∘ W₀) (fun k ↦ f ∘ Ts k) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [helicoidFold_succ, helicoidFold_succ, map_helicoidStep]
    have hfn : (f ∘ helicoidFold W₀ (Fin.init Ts)) =
        helicoidFold (f ∘ W₀) (Fin.init (fun k ↦ f ∘ Ts k)) :=
      funext (ih (Fin.init Ts))
    rw [hfn]

end HelicoidContraction

/-! ### Part 3: Helicoid Tilings and Exact Contraction-Equals-Weighted-Sum Theorem -/

section HelicoidTilings

/-- A valid `n`-tile square helicoid Wang tiling of circumference `l + 1` between top frontier
`topState` and bottom frontier `botState`, enforcing lag-`1` horizontal matching (`IsStepSeam`)
and lag-`(l + 1)` vertical matching (`IsLagSeam`). Covers both `n ≥ l + 1` and the degenerate
regime `n < l + 1` where unconsumed top pins pass directly to the bottom frontier. -/
@[ext]
structure HelicoidTiling (Θ S : Type*) (l n : ℕ)
    (topState botState : Θ × (Fin (l + 1) → S)) where
  /-- Sequence of `n` Wang tiles placed along the helicoid strip. -/
  cells : Fin n → WangTile Θ S
  /-- Lag-`1` horizontal seam matching (`right` to `left`). -/
  horiz_seam : IsStepSeam n topState.1 botState.1
    (fun k ↦ (cells k).left) (fun k ↦ (cells k).right)
  /-- Lag-`(l + 1)` vertical seam matching around circumference `l + 1` (`bottom` to `top`). -/
  vert_seam : IsLagSeam l n topState.2 botState.2
    (fun k ↦ (cells k).top) (fun k ↦ (cells k).bottom)

/-- Finite enumeration of valid `n`-tile helicoid Wang tilings over finite alphabets. -/
noncomputable instance instFintypeHelicoidTiling {Θ S : Type*} [Fintype Θ] [Fintype S]
    {l n : ℕ} {topState botState : Θ × (Fin (l + 1) → S)} :
    Fintype (HelicoidTiling Θ S l n topState botState) := by
  classical
  let P : (Fin n → WangTile Θ S) → Prop := fun c ↦
    IsStepSeam n topState.1 botState.1 (fun k ↦ (c k).left) (fun k ↦ (c k).right) ∧
      IsLagSeam l n topState.2 botState.2 (fun k ↦ (c k).top) (fun k ↦ (c k).bottom)
  exact Fintype.ofEquiv {c // P c}
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, hc.1, hc.2⟩
      invFun := fun t ↦ ⟨t.cells, t.horiz_seam, t.vert_seam⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ by cases t; rfl }

/-- Position-dependent multiplicative `K`-weight `∏ k, Ts k (t.cells k)` of a helicoid tiling. -/
def HelicoidTiling.weight {Θ S K : Type*} [CommSemiring K] {l n : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)}
    (t : HelicoidTiling Θ S l n topState botState) (Ts : Fin n → WangTileSet Θ S K) : K :=
  ∏ k : Fin n, Ts k (t.cells k)
lemma HelicoidTiling.weight_def {Θ S K : Type*} [CommSemiring K] {l n : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)}
    (t : HelicoidTiling Θ S l n topState botState) (Ts : Fin n → WangTileSet Θ S K) :
    t.weight Ts = ∏ k : Fin n, Ts k (t.cells k) := rfl

/-- Semiring homomorphisms preserve the multiplicative weight of any helicoid tiling. -/
theorem HelicoidTiling.map_weight {Θ S K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    {l n : ℕ} {topState botState : Θ × (Fin (l + 1) → S)}
    (f : K₁ →+* K₂) (t : HelicoidTiling Θ S l n topState botState)
    (Ts : Fin n → WangTileSet Θ S K₁) :
    f (t.weight Ts) = t.weight (fun k ↦ f ∘ Ts k) := by
  simp [HelicoidTiling.weight, map_prod]

/-- Canonical empty `0`-tile helicoid tiling when `botState = topState`. -/
def HelicoidTiling.empty {Θ S : Type*} (l : ℕ) (s : Θ × (Fin (l + 1) → S)) :
    HelicoidTiling Θ S l 0 s s where
  cells := Fin.elim0
  horiz_seam := ⟨fun _ ↦ rfl, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  vert_seam := ⟨fun _ k ↦ k.elim0,
    fun i j hij ↦ by rw [show j = i from Fin.ext (by omega)],
    fun k ↦ k.elim0, fun k ↦ k.elim0⟩
private lemma isEmpty_helicoidTiling_zero_of_ne {Θ S : Type*} {l : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)} (hne : botState ≠ topState) :
    IsEmpty (HelicoidTiling Θ S l 0 topState botState) := by
  refine ⟨fun t ↦ hne (Prod.ext (t.horiz_seam.zero_eq rfl).symm ?_)⟩
  ext j; exact t.vert_seam.bot_eq_top j j (Nat.zero_add j.val)
private lemma subsingleton_helicoidTiling_zero {Θ S : Type*} {l : ℕ}
    {topState botState : Θ × (Fin (l + 1) → S)} :
    Subsingleton (HelicoidTiling Θ S l 0 topState botState) :=
  ⟨fun _ _ ↦ HelicoidTiling.ext (funext fun k ↦ k.elim0)⟩
private lemma helicoidTiling_heq {Θ S : Type*} {l n : ℕ}
    {topState bot₁ bot₂ : Θ × (Fin (l + 1) → S)} (hbot : bot₁ = bot₂)
    (t₁ : HelicoidTiling Θ S l n topState bot₁)
    (t₂ : HelicoidTiling Θ S l n topState bot₂)
    (hcells : t₁.cells = t₂.cells) : HEq t₁ t₂ := by
  subst hbot; exact heq_of_eq (HelicoidTiling.ext hcells)

/-- Truncates an `(n + 1)`-tile helicoid tiling to its first `n` tiles. -/
def HelicoidTiling.init {Θ S : Type*} {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (t : HelicoidTiling Θ S l (n + 1) topState (α₂, w)) :
    HelicoidTiling Θ S l n topState
      ((t.cells (Fin.last n)).left, Fin.cons (t.cells (Fin.last n)).top (Fin.init w)) where
  cells := Fin.init t.cells
  horiz_seam := (isStepSeam_succ_iff.mp t.horiz_seam).2
  vert_seam := (isLagSeam_succ_iff.mp t.vert_seam).2
@[simp, grind =] lemma HelicoidTiling.cells_init {Θ S : Type*} {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (t : HelicoidTiling Θ S l (n + 1) topState (α₂, w)) : t.init.cells = Fin.init t.cells := rfl

/-- Appends one Wang tile `⟨α₁, a₁, w (Fin.last l), α₂⟩` to a valid `n`-tile helicoid tiling. -/
def HelicoidTiling.snoc {Θ S : Type*} {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (α₁ : Θ) (a₁ : S)
    (t₀ : HelicoidTiling Θ S l n topState (α₁, Fin.cons a₁ (Fin.init w))) :
    HelicoidTiling Θ S l (n + 1) topState (α₂, w) where
  cells := Fin.snoc t₀.cells ⟨α₁, a₁, w (Fin.last l), α₂⟩
  horiz_seam := by
    rw [isStepSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ WangTile.left, init_comp_snoc _ _ WangTile.right, Fin.snoc_last]
    exact t₀.horiz_seam
  vert_seam := by
    rw [isLagSeam_succ_iff]; refine ⟨by simp, ?_⟩
    rw [init_comp_snoc _ _ WangTile.top, init_comp_snoc _ _ WangTile.bottom, Fin.snoc_last]
    exact t₀.vert_seam
@[simp, grind =] lemma HelicoidTiling.cells_snoc {Θ S : Type*} {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (α₁ : Θ) (a₁ : S)
    (t₀ : HelicoidTiling Θ S l n topState (α₁, Fin.cons a₁ (Fin.init w))) :
    (t₀.snoc (α₂ := α₂) α₁ a₁).cells =
      Fin.snoc t₀.cells (⟨α₁, a₁, w (Fin.last l), α₂⟩ : WangTile Θ S) := rfl

/-- Recursive peeling equivalence decomposing an `(n + 1)`-tile helicoid tiling into its final
consumed seam `(α₁, a₁)` and the preceding `n`-tile helicoid tiling. -/
def helicoidTilingSuccEquiv {Θ S : Type*} (l n : ℕ)
    (topState : Θ × (Fin (l + 1) → S)) (α₂ : Θ) (w : Fin (l + 1) → S) :
    HelicoidTiling Θ S l (n + 1) topState (α₂, w) ≃
      Σ p : Θ × S, HelicoidTiling Θ S l n topState (p.1, Fin.cons p.2 (Fin.init w)) where
  toFun t := ⟨((t.cells (Fin.last n)).left, (t.cells (Fin.last n)).top), t.init⟩
  invFun s := s.2.snoc s.1.1 s.1.2
  left_inv t := by
    have hright : (t.cells (Fin.last n)).right = α₂ :=
      t.horiz_seam.prod_last_eq (Fin.last n) (by simp [Fin.val_last])
    have hbot : (t.cells (Fin.last n)).bottom = w (Fin.last l) :=
      (t.vert_seam.bot_eq_prod (Fin.last n) (Fin.last l) (by simp only [Fin.val_last]; omega)).symm
    have hLast : (⟨(t.cells (Fin.last n)).left, (t.cells (Fin.last n)).top, w (Fin.last l),
        α₂⟩ : WangTile Θ S) = t.cells (Fin.last n) := by ext <;> simp [hright, hbot]
    refine HelicoidTiling.ext ?_
    rw [HelicoidTiling.cells_snoc, HelicoidTiling.cells_init, hLast, Fin.snoc_init_self]
  right_inv := fun ⟨⟨α₁, a₁⟩, t₀⟩ ↦ by
    dsimp only
    have hp1 : ((t₀.snoc (α₂ := α₂) α₁ a₁).cells (Fin.last n)).left = α₁ := by
      rw [HelicoidTiling.cells_snoc, Fin.snoc_last]
    have hp2 : ((t₀.snoc (α₂ := α₂) α₁ a₁).cells (Fin.last n)).top = a₁ := by
      rw [HelicoidTiling.cells_snoc, Fin.snoc_last]
    have hbot : (((t₀.snoc (α₂ := α₂) α₁ a₁).cells (Fin.last n)).left,
        Fin.cons (α := fun _ ↦ S) ((t₀.snoc (α₂ := α₂) α₁ a₁).cells (Fin.last n)).top
          (Fin.init w)) = (α₁, Fin.cons (α := fun _ ↦ S) a₁ (Fin.init w)) := by rw [hp1, hp2]
    exact Sigma.ext (Prod.ext hp1 hp2) (helicoidTiling_heq hbot (t₀.snoc (α₂ := α₂) α₁ a₁).init t₀
      (by rw [HelicoidTiling.cells_init, HelicoidTiling.cells_snoc, Fin.init_snoc]))

@[simp, grind =] lemma helicoidTilingSuccEquiv_symm_apply {Θ S : Type*} {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (p : Θ × S) (t₀ : HelicoidTiling Θ S l n topState (p.1, Fin.cons p.2 (Fin.init w))) :
    (helicoidTilingSuccEquiv l n topState α₂ w).symm ⟨p, t₀⟩ = t₀.snoc p.1 p.2 := rfl

lemma weight_helicoidTilingSuccEquiv_symm {Θ S K : Type*} [CommSemiring K] {l n : ℕ}
    {topState : Θ × (Fin (l + 1) → S)} {α₂ : Θ} {w : Fin (l + 1) → S}
    (p : Θ × S) (t₀ : HelicoidTiling Θ S l n topState (p.1, Fin.cons p.2 (Fin.init w)))
    (Ts : Fin (n + 1) → WangTileSet Θ S K) :
    ((helicoidTilingSuccEquiv l n topState α₂ w).symm ⟨p, t₀⟩).weight Ts =
      t₀.weight (Fin.init Ts) * Ts (Fin.last n) ⟨p.1, p.2, w (Fin.last l), α₂⟩ := by
  rw [helicoidTilingSuccEquiv_symm_apply, HelicoidTiling.weight_def, HelicoidTiling.cells_snoc,
    Fin.prod_univ_castSucc]; simp [Fin.init_def]; rfl

section HelicoidEnumeration
variable {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]

/-- Folding `helicoidStep` along `Ts` from `W₀` evaluates at `botState` to the `W₀`-weighted sum
over top boundaries and valid `n`-tile helicoid tilings. -/
theorem helicoidFold_eq_sum_topState {l n : ℕ}
    (W₀ : HelicoidState Θ S (l + 1) K) (Ts : Fin n → WangTileSet Θ S K)
    (botState : Θ × (Fin (l + 1) → S)) :
    helicoidFold W₀ Ts botState =
      ∑ topState : Θ × (Fin (l + 1) → S),
        W₀ topState * ∑ t : HelicoidTiling Θ S l n topState botState, t.weight Ts := by
  induction n generalizing botState with
  | zero =>
    rw [helicoidFold_zero]; symm; rw [Finset.sum_eq_single botState]
    · have hsub : Subsingleton (HelicoidTiling Θ S l 0 botState botState) :=
        subsingleton_helicoidTiling_zero
      rw [Finset.sum_eq_single (HelicoidTiling.empty l botState)]
      · simp [HelicoidTiling.weight]
      · intro t _ hne; exact absurd (Subsingleton.elim t _) hne
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro topState _ hne
      have hempty : IsEmpty (HelicoidTiling Θ S l 0 topState botState) :=
        isEmpty_helicoidTiling_zero_of_ne hne.symm
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | succ n ih =>
    rcases botState with ⟨α₂, w⟩; rw [helicoidFold_succ, helicoidStep_apply]
    simp_rw [← Fintype.sum_prod_type', ih (Fin.init Ts), Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun topState _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; symm
    rw [← (helicoidTilingSuccEquiv l n topState α₂ w).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₀ _ ↦ weight_helicoidTilingSuccEquiv_symm p t₀ Ts

/-- Exact contraction-equals-weighted-sum theorem for `helicoidFold`. -/
theorem helicoidFold_initial_eq_sum_weight {l n : ℕ} (sharpΘ : Θ) (sharpS : S)
    (Ts : Fin n → WangTileSet Θ S K) (botState : Θ × (Fin (l + 1) → S)) :
    helicoidFold (helicoidInitialState sharpΘ sharpS) Ts botState =
      ∑ t : HelicoidTiling Θ S l n (sharpΘ, fun _ ↦ sharpS) botState, t.weight Ts := by
  rw [helicoidFold_eq_sum_topState, Finset.sum_eq_single (sharpΘ, fun _ ↦ sharpS)]
  · rw [helicoidInitialState_self, one_mul]
  · intro topState _ hne; rw [helicoidInitialState_of_ne hne, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

end HelicoidEnumeration

/-- Modular `ZMod p` projection corollary for `helicoidFold`. -/
theorem intCast_helicoidFold_zmod {Θ S : Type*} [Fintype Θ] [Fintype S] {l n : ℕ}
    (p : ℕ) (sharpΘ : Θ) (sharpS : S) (Ts : Fin n → WangTileSet Θ S ℤ)
    (botState : Θ × (Fin (l + 1) → S)) :
    helicoidFold (helicoidInitialState (K := ZMod p) sharpΘ sharpS)
        (fun k ↦ Int.castRingHom (ZMod p) ∘ Ts k) botState =
      ((∑ t : HelicoidTiling Θ S l n (sharpΘ, fun _ ↦ sharpS) botState, t.weight Ts : ℤ) :
        ZMod p) := by
  have hinit :
      Int.castRingHom (ZMod p) ∘ helicoidInitialState (l := l + 1) (K := ℤ) sharpΘ sharpS =
        helicoidInitialState (l := l + 1) (K := ZMod p) sharpΘ sharpS :=
    funext (map_helicoidInitialState (Int.castRingHom (ZMod p)) sharpΘ sharpS)
  rw [← hinit, ← map_helicoidFold (Int.castRingHom (ZMod p)),
    helicoidFold_initial_eq_sum_weight]; rfl

end HelicoidTilings

end Papers.arxiv_2503_17698

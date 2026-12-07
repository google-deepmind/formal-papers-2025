module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2503_17698.WangHelicoid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Rectangular Chessboard Wang Tilings, Transpose Symmetry, and Domino Benchmarks

This module formalizes general finite-region Wang tilings, the rectangular chessboard-to-helicoid
reduction, layer-by-layer extraction, transpose invariance, frontier state cardinality, and the
concrete `2 × 2`, `2 × 3`, and `4 × 3` domino benchmarks from `arXiv:2503.17698`.

## Main declarations

* `rectRegion`, `RegionWangTiling`, `regionWangSumPos`, `regionWangSum`, `restrictLeft`,
  `restrictRight`, `restrictLR`, `rectStepEquiv`, `rectHelicoidTileSetsPos`, `rectLayerStep`.
* `rectTilingEquivHelicoid`, `helicoidFold_rect_eq_regionWangSumPos`,
  `iterated_rectLayerStep_eq_regionWangSum`, `rectWangTilingTransposeEquiv`,
  `regionWangSum_rect_transpose`, `card_helicoidFrontier`.
* `dominoWangSet`, `regionWangSum_domino_2x2`, `regionWangSum_domino_2x3`, `dominoTiling4x3`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Section 2.1 (lines 187–213) and Section 3.2 (lines 713–808).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Part 4: General Finite-Region Wang Tilings and Rectangular Chessboard Reduction -/

section RegionWangTilings

/-- Rectangular chessboard region `[0, l) × [0, h)` in `ℤ × ℤ` (width `l`, height `h`), with `x`
increasing rightward and `y` increasing upward. -/
def rectRegion (l h : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 (l : ℤ) ×ˢ Finset.Ico 0 (h : ℤ)
lemma rectRegion_def (l h : ℕ) :
    rectRegion l h = Finset.Ico 0 (l : ℤ) ×ˢ Finset.Ico 0 (h : ℤ) := rfl
@[simp, grind =] lemma mem_rectRegion {l h : ℕ} {p : ℤ × ℤ} :
    p ∈ rectRegion l h ↔ (0 ≤ p.1 ∧ p.1 < l) ∧ (0 ≤ p.2 ∧ p.2 < h) := by simp [rectRegion]
@[simp, grind =] lemma card_rectRegion (l h : ℕ) : (rectRegion l h).card = l * h := by
  simp [rectRegion]

/-- A valid Wang tiling of a finite planar grid region `R : Finset (ℤ × ℤ)` with uniform outer
boundary characters `sharpΘ` (left/right) and `sharpS` (top/bottom). -/
@[ext]
structure RegionWangTiling (Θ S : Type*) (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) where
  /-- Assignment of a Wang tile to each cell of `R`. -/
  tile : R → WangTile Θ S
  /-- Adjacent horizontal neighbors match `right = left`. -/
  match_right : ∀ (p q : R), q.1 = (p.1.1 + 1, p.1.2) → (tile p).right = (tile q).left
  /-- Adjacent vertical neighbors match `top = bottom`. -/
  match_top : ∀ (p q : R), q.1 = (p.1.1, p.1.2 + 1) → (tile p).top = (tile q).bottom
  /-- Exposed left boundary edges carry `sharpΘ`. -/
  bdry_left : ∀ p : R, (p.1.1 - 1, p.1.2) ∉ R → (tile p).left = sharpΘ
  /-- Exposed right boundary edges carry `sharpΘ`. -/
  bdry_right : ∀ p : R, (p.1.1 + 1, p.1.2) ∉ R → (tile p).right = sharpΘ
  /-- Exposed top boundary edges carry `sharpS`. -/
  bdry_top : ∀ p : R, (p.1.1, p.1.2 + 1) ∉ R → (tile p).top = sharpS
  /-- Exposed bottom boundary edges carry `sharpS`. -/
  bdry_bottom : ∀ p : R, (p.1.1, p.1.2 - 1) ∉ R → (tile p).bottom = sharpS

/-- Finite enumeration of valid Wang tilings on any finite region `R` over finite alphabets. -/
noncomputable instance instFintypeRegionWangTiling {Θ S : Type*} [Fintype Θ] [Fintype S]
    {R : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S} :
    Fintype (RegionWangTiling Θ S R sharpΘ sharpS) := by
  classical
  let P : (R → WangTile Θ S) → Prop := fun f ↦
    (∀ (p q : R), q.1 = (p.1.1 + 1, p.1.2) → (f p).right = (f q).left) ∧
    (∀ (p q : R), q.1 = (p.1.1, p.1.2 + 1) → (f p).top = (f q).bottom) ∧
    (∀ p : R, (p.1.1 - 1, p.1.2) ∉ R → (f p).left = sharpΘ) ∧
    (∀ p : R, (p.1.1 + 1, p.1.2) ∉ R → (f p).right = sharpΘ) ∧
    (∀ p : R, (p.1.1, p.1.2 + 1) ∉ R → (f p).top = sharpS) ∧
    (∀ p : R, (p.1.1, p.1.2 - 1) ∉ R → (f p).bottom = sharpS)
  exact Fintype.ofEquiv {f // P f}
    { toFun := fun ⟨f, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨f, h1, h2, h3, h4, h5, h6⟩
      invFun := fun t ↦
        ⟨t.tile, t.match_right, t.match_top, t.bdry_left, t.bdry_right, t.bdry_top, t.bdry_bottom⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ by cases t; rfl }

/-- Position-dependent multiplicative `K`-weight `∏ p : R, Ts p (t.tile p)` of a region tiling. -/
def RegionWangTiling.weightPos {Θ S K : Type*} [CommSemiring K] {R : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S}
    (t : RegionWangTiling Θ S R sharpΘ sharpS) (Ts : R → WangTileSet Θ S K) : K :=
  ∏ p : R, Ts p (t.tile p)
lemma RegionWangTiling.weightPos_def {Θ S K : Type*} [CommSemiring K] {R : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (Ts : R → WangTileSet Θ S K) : t.weightPos Ts = ∏ p : R, Ts p (t.tile p) := rfl
/-- Uniform multiplicative `K`-weight `∏ p : R, T (t.tile p)` of a region Wang tiling. -/
def RegionWangTiling.weight {Θ S K : Type*} [CommSemiring K] {R : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (T : WangTileSet Θ S K) : K := ∏ p : R, T (t.tile p)
lemma RegionWangTiling.weight_def {Θ S K : Type*} [CommSemiring K] {R : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (T : WangTileSet Θ S K) : t.weight T = ∏ p : R, T (t.tile p) := rfl
lemma RegionWangTiling.weightPos_const {Θ S K : Type*} [CommSemiring K] {R : Finset (ℤ × ℤ)}
    {sharpΘ : Θ} {sharpS : S} (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (T : WangTileSet Θ S K) : t.weightPos (fun _ ↦ T) = t.weight T := rfl
/-- Total position-dependent weighted sum over all valid Wang tilings of `R`. -/
noncomputable def regionWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (Ts : R → WangTileSet Θ S K) : K :=
  ∑ t : RegionWangTiling Θ S R sharpΘ sharpS, t.weightPos Ts
lemma regionWangSumPos_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (Ts : R → WangTileSet Θ S K) :
    regionWangSumPos R sharpΘ sharpS Ts =
      ∑ t : RegionWangTiling Θ S R sharpΘ sharpS, t.weightPos Ts := rfl
/-- Total uniformly weighted sum over all valid Wang tilings of `R`. -/
noncomputable def regionWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) : K :=
  ∑ t : RegionWangTiling Θ S R sharpΘ sharpS, t.weight T
lemma regionWangSum_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSum R sharpΘ sharpS T = ∑ t : RegionWangTiling Θ S R sharpΘ sharpS, t.weight T := rfl
lemma regionWangSumPos_const {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSumPos R sharpΘ sharpS (fun _ ↦ T) = regionWangSum R sharpΘ sharpS T := rfl

/-- Semiring homomorphisms commute with `regionWangSumPos`. -/
theorem map_regionWangSumPos {Θ S K₁ K₂ : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K₁] [CommSemiring K₂] (f : K₁ →+* K₂)
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (Ts : R → WangTileSet Θ S K₁) :
    f (regionWangSumPos R sharpΘ sharpS Ts) =
      regionWangSumPos R sharpΘ sharpS (fun p ↦ f ∘ Ts p) := by
  simp [regionWangSumPos, RegionWangTiling.weightPos, map_sum, map_prod]
/-- Semiring homomorphisms commute with `regionWangSum`. -/
theorem map_regionWangSum {Θ S K₁ K₂ : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K₁] [CommSemiring K₂] (f : K₁ →+* K₂)
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K₁) :
    f (regionWangSum R sharpΘ sharpS T) = regionWangSum R sharpΘ sharpS (f ∘ T) := by
  simp [regionWangSum, RegionWangTiling.weight, map_sum, map_prod]

/-! #### Boundary-filtered tile sets and rectangular helicoid reading schedule -/

/-- Retains only tiles whose left edge equals `sharpΘ`, zeroing all others. -/
noncomputable def restrictLeft {Θ S K : Type*} [Zero K] (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    WangTileSet Θ S K := fun t ↦ by classical exact if t.left = sharpΘ then T t else 0
lemma restrictLeft_def {Θ S K : Type*} [Zero K] [DecidableEq Θ]
    (sharpΘ : Θ) (T : WangTileSet Θ S K) (t : WangTile Θ S) :
    restrictLeft sharpΘ T t = if t.left = sharpΘ then T t else 0 := by unfold restrictLeft; congr
@[simp, grind =] lemma restrictLeft_of_eq {Θ S K : Type*} [Zero K] {sharpΘ : Θ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S} (h : t.left = sharpΘ) :
    restrictLeft sharpΘ T t = T t := by simp [restrictLeft, h]
lemma restrictLeft_of_ne {Θ S K : Type*} [Zero K] {sharpΘ : Θ} {T : WangTileSet Θ S K}
    {t : WangTile Θ S} (h : t.left ≠ sharpΘ) : restrictLeft sharpΘ T t = 0 := by
  simp [restrictLeft, h]
/-- Retains only tiles whose right edge equals `sharpΘ`, zeroing all others. -/
noncomputable def restrictRight {Θ S K : Type*} [Zero K] (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    WangTileSet Θ S K := fun t ↦ by classical exact if t.right = sharpΘ then T t else 0
lemma restrictRight_def {Θ S K : Type*} [Zero K] [DecidableEq Θ]
    (sharpΘ : Θ) (T : WangTileSet Θ S K) (t : WangTile Θ S) :
    restrictRight sharpΘ T t = if t.right = sharpΘ then T t else 0 := by unfold restrictRight; congr
@[simp, grind =] lemma restrictRight_of_eq {Θ S K : Type*} [Zero K] {sharpΘ : Θ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S} (h : t.right = sharpΘ) :
    restrictRight sharpΘ T t = T t := by simp [restrictRight, h]
lemma restrictRight_of_ne {Θ S K : Type*} [Zero K] {sharpΘ : Θ} {T : WangTileSet Θ S K}
    {t : WangTile Θ S} (h : t.right ≠ sharpΘ) : restrictRight sharpΘ T t = 0 := by
  simp [restrictRight, h]
/-- Retains only tiles whose left and right edges both equal `sharpΘ`, zeroing all others. -/
noncomputable def restrictLR {Θ S K : Type*} [Zero K] (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    WangTileSet Θ S K := restrictLeft sharpΘ (restrictRight sharpΘ T)
lemma restrictLR_def {Θ S K : Type*} [Zero K] [DecidableEq Θ]
    (sharpΘ : Θ) (T : WangTileSet Θ S K) (t : WangTile Θ S) :
    restrictLR sharpΘ T t = if t.left = sharpΘ ∧ t.right = sharpΘ then T t else 0 := by
  simp only [restrictLR, restrictLeft_def, restrictRight_def]; split_ifs <;> tauto
@[simp, grind =] lemma restrictLR_of_eq {Θ S K : Type*} [Zero K] {sharpΘ : Θ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S} (hl : t.left = sharpΘ) (hr : t.right = sharpΘ) :
    restrictLR sharpΘ T t = T t := by simp [restrictLR, hl, hr]

/-- Row-major top-to-bottom, left-to-right reading-order bijection between helicoid step indices
`Fin ((l + 1) * h)` and cells of `rectRegion (l + 1) h`. -/
def rectStepEquiv (l h : ℕ) : Fin ((l + 1) * h) ≃ rectRegion (l + 1) h where
  toFun k :=
    ⟨((k.1 % (l + 1) : ℕ), (h : ℤ) - 1 - (k.1 / (l + 1) : ℕ)), by
      have hl : 0 < l + 1 := Nat.succ_pos l
      have hc : k.1 % (l + 1) < l + 1 := Nat.mod_lt k.1 hl
      have hr : k.1 / (l + 1) < h := by
        rw [Nat.div_lt_iff_lt_mul hl, Nat.mul_comm h (l + 1)]; exact k.2
      have hk1 : (0 : ℤ) ≤ (k.1 % (l + 1) : ℕ) ∧ ((k.1 % (l + 1) : ℕ) : ℤ) < l + 1 := by
        constructor <;> [exact Int.natCast_nonneg _; exact Int.ofNat_lt.mpr hc]
      have hk2 : (0 : ℤ) ≤ (h : ℤ) - 1 - (k.1 / (l + 1) : ℕ) ∧
          (h : ℤ) - 1 - (k.1 / (l + 1) : ℕ) < h := by
        have hle : ((k.1 / (l + 1) + 1 : ℕ) : ℤ) ≤ (h : ℤ) := Int.ofNat_le.mpr hr
        have hnn : (0 : ℤ) ≤ (k.1 / (l + 1) : ℕ) := Int.natCast_nonneg _; omega
      exact mem_rectRegion.mpr ⟨hk1, hk2⟩⟩
  invFun p :=
    ⟨(l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat, by
      have hp := mem_rectRegion.mp p.2
      have hx : p.1.1.toNat < l + 1 := by omega
      have hy : p.1.2.toNat < h := by omega
      have hsub : h - 1 - p.1.2.toNat + 1 ≤ h := by omega
      calc (l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat
          < (l + 1) * (h - 1 - p.1.2.toNat) + (l + 1) := Nat.add_lt_add_left hx _
        _ = (l + 1) * (h - 1 - p.1.2.toNat + 1) := by ring
        _ ≤ (l + 1) * h := Nat.mul_le_mul_left _ hsub⟩
  left_inv k := by
    apply Fin.ext; have hl : 0 < l + 1 := Nat.succ_pos l
    have hr : k.1 / (l + 1) < h := by
      rw [Nat.div_lt_iff_lt_mul hl, Nat.mul_comm h (l + 1)]; exact k.2
    have htoNat : ((h : ℤ) - 1 - (k.1 / (l + 1) : ℕ)).toNat = h - 1 - k.1 / (l + 1) := by
      have h1 : 1 ≤ h := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
      have h2 : k.1 / (l + 1) ≤ h - 1 := Nat.le_sub_one_of_lt hr
      have h3 : (h : ℤ) - 1 - (k.1 / (l + 1) : ℕ) = ((h - 1 - k.1 / (l + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
      rw [h3, Int.toNat_natCast]
    have hsub : h - 1 - (h - 1 - k.1 / (l + 1)) = k.1 / (l + 1) :=
      Nat.sub_sub_self (Nat.le_sub_one_of_lt hr)
    change (l + 1) * (h - 1 - ((h : ℤ) - 1 - (k.1 / (l + 1) : ℕ)).toNat) + k.1 % (l + 1) = k.1
    rw [htoNat, hsub]; exact Nat.div_add_mod k.1 (l + 1)
  right_inv p := by
    apply Subtype.ext; have hp := mem_rectRegion.mp p.2; have hl : 0 < l + 1 := Nat.succ_pos l
    have hx : p.1.1.toNat < l + 1 := by omega
    have hy : p.1.2.toNat < h := by omega
    have hmod : ((l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat) % (l + 1) = p.1.1.toNat := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hdiv : ((l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat) / (l + 1) =
        h - 1 - p.1.2.toNat := by rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hx, add_zero]
    apply Prod.ext
    · change ((((l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat) % (l + 1) : ℕ) : ℤ) = p.1.1
      rw [hmod]; omega
    · change (h : ℤ) - 1 - (((l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat) / (l + 1) : ℕ) = p.1.2
      rw [hdiv]
      have h1 : 1 ≤ h := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
      have h2 : p.1.2.toNat ≤ h - 1 := Nat.le_sub_one_of_lt hy
      have hp2 : (p.1.2.toNat : ℤ) = p.1.2 := Int.toNat_of_nonneg hp.2.1
      have h3 : (h : ℤ) - 1 - ((h - 1 - p.1.2.toNat : ℕ) : ℤ) = (p.1.2.toNat : ℤ) := by
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]; ring
      rw [h3, hp2]
@[simp, grind =] lemma rectStepEquiv_fst (l h : ℕ) (k : Fin ((l + 1) * h)) :
    (rectStepEquiv l h k).1.1 = ((k.1 % (l + 1) : ℕ) : ℤ) := rfl
@[simp, grind =] lemma rectStepEquiv_snd (l h : ℕ) (k : Fin ((l + 1) * h)) :
    (rectStepEquiv l h k).1.2 = (h : ℤ) - 1 - ((k.1 / (l + 1) : ℕ) : ℤ) := rfl

/-- Boundary filter for column `c` of a width-`(l + 1)` rectangular chessboard. -/
noncomputable def rectColumnFilter {Θ S K : Type*} [Zero K]
    (l : ℕ) (sharpΘ : Θ) (c : ℕ) (T : WangTileSet Θ S K) : WangTileSet Θ S K :=
  let T₁ := if c = 0 then restrictLeft sharpΘ T else T
  if c = l then restrictRight sharpΘ T₁ else T₁
lemma rectColumnFilter_of_valid {Θ S K : Type*} [Zero K] {l : ℕ} {sharpΘ : Θ} {c : ℕ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S}
    (hL : c = 0 → t.left = sharpΘ) (hR : c = l → t.right = sharpΘ) :
    rectColumnFilter l sharpΘ c T t = T t := by
  unfold rectColumnFilter; by_cases hc0 : c = 0
  · subst hc0; by_cases hcl : 0 = l
    · simp only [↓reduceIte, hcl, restrictRight_of_eq (hR hcl), restrictLeft_of_eq (hL rfl)]
    · simp only [↓reduceIte, hcl, restrictLeft_of_eq (hL rfl)]
  · by_cases hcl : c = l
    · subst hcl; simp only [hc0, ↓reduceIte, restrictRight_of_eq (hR rfl)]
    · simp only [hc0, ↓reduceIte, hcl]
lemma rectColumnFilter_eq_zero_of_left_ne {Θ S K : Type*} [Zero K] {l : ℕ} {sharpΘ : Θ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S} (h : t.left ≠ sharpΘ) :
    rectColumnFilter l sharpΘ 0 T t = 0 := by
  unfold rectColumnFilter; by_cases h0l : 0 = l
  · simp only [↓reduceIte, h0l]; by_cases hr : t.right = sharpΘ
    · rw [restrictRight_of_eq hr, restrictLeft_of_ne h]
    · exact restrictRight_of_ne hr
  · simp only [↓reduceIte, h0l, restrictLeft_of_ne h]
lemma rectColumnFilter_eq_zero_of_right_ne {Θ S K : Type*} [Zero K] {l : ℕ} {sharpΘ : Θ}
    {T : WangTileSet Θ S K} {t : WangTile Θ S} (h : t.right ≠ sharpΘ) :
    rectColumnFilter l sharpΘ l T t = 0 := by
  unfold rectColumnFilter; simp only [↓reduceIte, restrictRight_of_ne h]

/-- Position-dependent helicoid tile-set schedule for `rectRegion (l + 1) h`. -/
noncomputable def rectHelicoidTileSetsPos {Θ S K : Type*} [Zero K]
    (l h : ℕ) (sharpΘ : Θ) (Ts : rectRegion (l + 1) h → WangTileSet Θ S K) :
    Fin ((l + 1) * h) → WangTileSet Θ S K :=
  fun k ↦ rectColumnFilter l sharpΘ (k.1 % (l + 1)) (Ts (rectStepEquiv l h k))
/-- Uniform-tile-set helicoid schedule for `rectRegion (l + 1) h`. -/
noncomputable def rectHelicoidTileSets {Θ S K : Type*} [Zero K]
    (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    Fin ((l + 1) * h) → WangTileSet Θ S K := rectHelicoidTileSetsPos l h sharpΘ (fun _ ↦ T)
/-- Single-layer (width `l + 1`, height `1`) helicoid schedule for a uniform tile set `T`. -/
noncomputable def rectLayerTileSets {Θ S K : Type*} [Zero K]
    (l : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) : Fin (l + 1) → WangTileSet Θ S K :=
  fun c ↦ rectColumnFilter l sharpΘ c.1 T
/-- Single-layer contraction operator advancing across one full row of width `l + 1`. -/
noncomputable def rectLayerStep {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) (W : HelicoidState Θ S (l + 1) K) :
    HelicoidState Θ S (l + 1) K := helicoidFold W (rectLayerTileSets l sharpΘ T)
/-- Left/right boundary validity predicate for a rectangular helicoid cell sequence. -/
def IsRectBoundaryValid {Θ S : Type*} {l h : ℕ} (sharpΘ : Θ)
    (cells : Fin ((l + 1) * h) → WangTile Θ S) : Prop :=
  (∀ k : Fin ((l + 1) * h), k.1 % (l + 1) = 0 → (cells k).left = sharpΘ) ∧
  (∀ k : Fin ((l + 1) * h), k.1 % (l + 1) = l → (cells k).right = sharpΘ)
@[simp, grind =] lemma isRectBoundaryValid_iff {Θ S : Type*} {l h : ℕ} (sharpΘ : Θ)
    (cells : Fin ((l + 1) * h) → WangTile Θ S) :
    IsRectBoundaryValid sharpΘ cells ↔
      (∀ k : Fin ((l + 1) * h), k.1 % (l + 1) = 0 → (cells k).left = sharpΘ) ∧
      (∀ k : Fin ((l + 1) * h), k.1 % (l + 1) = l → (cells k).right = sharpΘ) := Iff.rfl
/-- Horizontal step relation for `rectStepEquiv.symm` along `x ↦ x + 1`. -/
lemma rectStepEquiv_symm_right_step {l h : ℕ} {p q : rectRegion (l + 1) h}
    (hq : q.1 = (p.1.1 + 1, p.1.2)) :
    ((rectStepEquiv l h).symm q).1 = ((rectStepEquiv l h).symm p).1 + 1 := by
  have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
  have hx : q.1.1.toNat = p.1.1.toNat + 1 := by rw [hq]; omega
  have hy : q.1.2.toNat = p.1.2.toNat := by rw [hq]
  change (l + 1) * (h - 1 - q.1.2.toNat) + q.1.1.toNat =
    (l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat + 1; rw [hx, hy]; omega
/-- Vertical step relation for `rectStepEquiv.symm` along `y ↦ y + 1` (lag `l + 1`). -/
lemma rectStepEquiv_symm_top_step {l h : ℕ} {p q : rectRegion (l + 1) h}
    (hq : q.1 = (p.1.1, p.1.2 + 1)) :
    ((rectStepEquiv l h).symm p).1 = ((rectStepEquiv l h).symm q).1 + (l + 1) := by
  have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
  have hx : q.1.1.toNat = p.1.1.toNat := by rw [hq]
  have hy : q.1.2.toNat = p.1.2.toNat + 1 := by rw [hq]; omega
  change (l + 1) * (h - 1 - p.1.2.toNat) + p.1.1.toNat =
    (l + 1) * (h - 1 - q.1.2.toNat) + q.1.1.toNat + (l + 1)
  have hsub : h - 1 - p.1.2.toNat = (h - 1 - q.1.2.toNat) + 1 := by omega
  rw [hx, hsub]; ring

/-- Exact bijection between rectangular Wang tilings on `rectRegion (l + 1) h` and left/right
boundary-valid helicoid tilings of circumference `l + 1` and length `(l + 1) * h` from
`(sharpΘ, const sharpS)` to `(sharpΘ, const sharpS)`. -/
def rectTilingEquivHelicoid (Θ S : Type*) (l h : ℕ) (sharpΘ : Θ) (sharpS : S) :
    RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS ≃
      { t : HelicoidTiling Θ S l ((l + 1) * h) (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS) //
        IsRectBoundaryValid sharpΘ t.cells } where
  toFun r :=
    ⟨{ cells := fun k ↦ r.tile (rectStepEquiv l h k)
       horiz_seam :=
         { zero_eq := fun _ ↦ rfl
           cons_zero_eq := fun k hk ↦ by
             apply r.bdry_left (rectStepEquiv l h k)
             simp only [rectStepEquiv_fst, hk, Nat.zero_mod, Nat.cast_zero, zero_sub,
               mem_rectRegion]; omega
           prod_eq_cons := fun k k' hkk' ↦ by
             by_cases hmod : k.1 % (l + 1) = l
             · have hL : (r.tile (rectStepEquiv l h k')).left = sharpΘ := by
                 apply r.bdry_left (rectStepEquiv l h k')
                 have hk'mod : k'.1 % (l + 1) = 0 := by rw [hkk', Nat.add_mod, hmod]; simp
                 simp only [rectStepEquiv_fst, hk'mod, Nat.cast_zero, zero_sub,
                   mem_rectRegion]; omega
               have hR : (r.tile (rectStepEquiv l h k)).right = sharpΘ := by
                 apply r.bdry_right (rectStepEquiv l h k)
                 simp only [rectStepEquiv_fst, hmod, mem_rectRegion]; omega
               rw [hR, hL]
             · apply r.match_right (rectStepEquiv l h k) (rectStepEquiv l h k')
               have hlt : k.1 % (l + 1) < l :=
                 Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.mod_lt k.1 (Nat.succ_pos l))) hmod
               have h1 : k.1 % (l + 1) + 1 < l + 1 := Nat.succ_lt_succ hlt
               have hmod' : k'.1 % (l + 1) = k.1 % (l + 1) + 1 := by
                 rw [hkk', Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 1),
                   Nat.mod_eq_of_lt h1]
               have hdiv' : k'.1 / (l + 1) = k.1 / (l + 1) := by
                 have hkdm := Nat.div_add_mod k.1 (l + 1)
                 have hk'eq : k'.1 = (l + 1) * (k.1 / (l + 1)) + (k.1 % (l + 1) + 1) := by omega
                 rw [hk'eq, Nat.mul_add_div (Nat.succ_pos l), Nat.div_eq_of_lt h1, add_zero]
               apply Prod.ext
               · simp only [rectStepEquiv_fst, hmod', Nat.cast_add, Nat.cast_one]
               · simp only [rectStepEquiv_snd, hdiv']
           prod_last_eq := fun k hk ↦ by
             apply r.bdry_right (rectStepEquiv l h k)
             have hmod : k.1 % (l + 1) = l := by
               have hlt := Nat.mod_lt k.1 (Nat.succ_pos l)
               have hkdm := Nat.div_add_mod k.1 (l + 1)
               have h1 : (k.1 + 1) % (l + 1) = 0 := by rw [hk, Nat.mul_mod_right]
               have h2 : (l + 1) * (k.1 / (l + 1)) + (k.1 % (l + 1) + 1) = k.1 + 1 := by omega
               have h3 : (k.1 % (l + 1) + 1) % (l + 1) = 0 := by
                 rwa [← h2, Nat.mul_add_mod] at h1
               by_cases hlt' : k.1 % (l + 1) + 1 < l + 1
               · rw [Nat.mod_eq_of_lt hlt'] at h3
                 have h4 : k.1 % (l + 1) + 1 = 0 := h3; exact absurd h4 (Nat.succ_ne_zero _)
               · exact Nat.le_antisymm (Nat.le_of_lt_succ hlt)
                   (Nat.le_of_not_lt fun hlt'' ↦ hlt' (Nat.succ_lt_succ hlt''))
             simp only [rectStepEquiv_fst, hmod, mem_rectRegion]; omega }
       vert_seam :=
         { cons_eq_top := fun i k hik ↦ by
             apply r.bdry_top (rectStepEquiv l h k)
             have hdiv : k.1 / (l + 1) = 0 := Nat.div_eq_of_lt (hik ▸ i.2)
             simp only [rectStepEquiv_snd, hdiv, Nat.cast_zero, sub_zero, sub_add_cancel,
               mem_rectRegion]; omega
           bot_eq_top := fun _ _ _ ↦ rfl
           prod_eq_cons := fun k k' hkk' ↦ by
             symm; apply r.match_top (rectStepEquiv l h k') (rectStepEquiv l h k)
             have hmod' : k'.1 % (l + 1) = k.1 % (l + 1) := by rw [hkk', Nat.add_mod_right]
             have hdiv' : k'.1 / (l + 1) = k.1 / (l + 1) + 1 := by
               rw [hkk', Nat.add_div_right _ (Nat.succ_pos l)]
             apply Prod.ext
             · simp only [rectStepEquiv_fst, hmod']
             · simp only [rectStepEquiv_snd, hdiv', Nat.cast_add, Nat.cast_one]; ring
           bot_eq_prod := fun k j hkj ↦ by
             symm; apply r.bdry_bottom (rectStepEquiv l h k)
             have hdiv : k.1 / (l + 1) = h - 1 := by
               have hj := j.2
               have hpos : 0 < h := by
                 by_contra h0; push Not at h0
                 have h0' : h = 0 := Nat.eq_zero_of_le_zero h0
                 subst h0'; exact Nat.not_lt_zero k.1 (by simpa using k.2)
               have hlo : (l + 1) * (h - 1) ≤ k.1 := by
                 have : (l + 1) * h = (l + 1) * (h - 1) + (l + 1) := by
                   conv_lhs => rw [show h = h - 1 + 1 by omega, mul_add, mul_one]
                 omega
               have hhi : k.1 < (l + 1) * h := k.2
               have h1 : h - 1 ≤ k.1 / (l + 1) := by
                 rw [Nat.le_div_iff_mul_le (Nat.succ_pos l), mul_comm]; exact hlo
               have h2 : k.1 / (l + 1) < h := by
                 rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos l), Nat.mul_comm h (l + 1)]; exact hhi
               omega
             have hpos : 1 ≤ h := by
               by_contra h0; push Not at h0; have h0' : h = 0 := by omega
               subst h0'; exact Nat.not_lt_zero k.1 (by simpa using k.2)
             simp only [rectStepEquiv_snd, hdiv, mem_rectRegion]; omega } },
     ⟨fun k hk ↦ by
        apply r.bdry_left (rectStepEquiv l h k)
        simp only [rectStepEquiv_fst, hk, Nat.cast_zero, zero_sub, mem_rectRegion]; omega,
      fun k hk ↦ by
        apply r.bdry_right (rectStepEquiv l h k)
        simp only [rectStepEquiv_fst, hk, mem_rectRegion]; omega⟩⟩
  invFun s :=
    { tile := fun p ↦ s.1.cells ((rectStepEquiv l h).symm p)
      match_right := fun p q hq ↦ s.1.horiz_seam.prod_eq_cons _ _ (rectStepEquiv_symm_right_step hq)
      match_top := fun p q hq ↦
        (s.1.vert_seam.prod_eq_cons _ _ (rectStepEquiv_symm_top_step hq)).symm
      bdry_left := fun p hp ↦ by
        apply s.2.1 ((rectStepEquiv l h).symm p); have hpm := mem_rectRegion.mp p.2
        have hx0 : p.1.1 = 0 := by by_contra hne; exact hp (mem_rectRegion.mpr (by omega))
        have hfst : (rectStepEquiv l h ((rectStepEquiv l h).symm p)).1.1 = p.1.1 := by simp
        rw [rectStepEquiv_fst, hx0] at hfst; exact Int.ofNat.inj hfst
      bdry_right := fun p hp ↦ by
        apply s.2.2 ((rectStepEquiv l h).symm p); have hpm := mem_rectRegion.mp p.2
        have hxl : p.1.1 = l := by by_contra hne; exact hp (mem_rectRegion.mpr (by omega))
        have hfst : (rectStepEquiv l h ((rectStepEquiv l h).symm p)).1.1 = p.1.1 := by simp
        rw [rectStepEquiv_fst, hxl] at hfst; exact Int.ofNat.inj hfst
      bdry_top := fun p hp ↦ by
        have hpm := mem_rectRegion.mp p.2
        have hy : p.1.2 = (h : ℤ) - 1 := by by_contra hne; exact hp (mem_rectRegion.mpr (by omega))
        have hlt : ((rectStepEquiv l h).symm p).1 < l + 1 := by
          have hsnd : (rectStepEquiv l h ((rectStepEquiv l h).symm p)).1.2 = p.1.2 := by simp
          rw [rectStepEquiv_snd, hy] at hsnd
          have hdiv0 : ((rectStepEquiv l h).symm p).1 / (l + 1) = 0 := by omega
          exact (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.succ_ne_zero l)
        exact s.1.vert_seam.cons_eq_top ⟨((rectStepEquiv l h).symm p).1, hlt⟩ _ rfl
      bdry_bottom := fun p hp ↦ by
        have hpm := mem_rectRegion.mp p.2
        have hy0 : p.1.2 = 0 := by by_contra hne; exact hp (mem_rectRegion.mpr (by omega))
        have hsnd : (rectStepEquiv l h ((rectStepEquiv l h).symm p)).1.2 = p.1.2 := by simp
        rw [rectStepEquiv_snd, hy0] at hsnd
        have hdiv : ((rectStepEquiv l h).symm p).1 / (l + 1) = h - 1 := by omega
        let k := (rectStepEquiv l h).symm p
        let j : Fin (l + 1) := ⟨k.1 % (l + 1), Nat.mod_lt k.1 (Nat.succ_pos l)⟩
        have hkj : (l + 1) * h + j.1 = k.1 + (l + 1) := by
          have hdm := Nat.div_add_mod k.1 (l + 1)
          have h1 : (l + 1) * h = (l + 1) * (h - 1) + (l + 1) := by
            conv_lhs => rw [show h = h - 1 + 1 by omega, mul_add, mul_one]
          have h2 : (l + 1) * (k.1 / (l + 1)) = (l + 1) * (h - 1) :=
            congrArg ((l + 1) * ·) hdiv
          change (l + 1) * h + k.1 % (l + 1) = k.1 + (l + 1); omega
        exact (s.1.vert_seam.bot_eq_prod k j hkj).symm }
  left_inv r := by ext p <;> simp
  right_inv s := by apply Subtype.ext; ext k <;> simp

/-- Position-dependent rectangular chessboard reduction theorem. -/
theorem helicoidFold_rect_eq_regionWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion (l + 1) h → WangTileSet Θ S K) :
    helicoidFold (helicoidInitialState (l := l + 1) sharpΘ sharpS)
        (rectHelicoidTileSetsPos l h sharpΘ Ts) (sharpΘ, fun _ ↦ sharpS) =
      regionWangSumPos (rectRegion (l + 1) h) sharpΘ sharpS Ts := by
  classical
  rw [helicoidFold_initial_eq_sum_weight, regionWangSumPos_def]
  have hzero : ∀ t : HelicoidTiling Θ S l ((l + 1) * h)
      (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS),
      ¬ IsRectBoundaryValid sharpΘ t.cells →
        t.weight (rectHelicoidTileSetsPos l h sharpΘ Ts) = 0 := by
    intro t hnot; unfold IsRectBoundaryValid at hnot; rw [not_and_or] at hnot
    rcases hnot with hL | hR
    · push Not at hL; rcases hL with ⟨k, hk, hne⟩; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [rectHelicoidTileSetsPos, hk]; exact rectColumnFilter_eq_zero_of_left_ne hne
    · push Not at hR; rcases hR with ⟨k, hk, hne⟩; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [rectHelicoidTileSetsPos, hk]; exact rectColumnFilter_eq_zero_of_right_ne hne
  have hsub :
      (∑ t : HelicoidTiling Θ S l ((l + 1) * h) (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS),
        t.weight (rectHelicoidTileSetsPos l h sharpΘ Ts)) =
      ∑ t ∈ Finset.univ.filter (fun t : HelicoidTiling Θ S l ((l + 1) * h)
          (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS) ↦ IsRectBoundaryValid sharpΘ t.cells),
        t.weight (rectHelicoidTileSetsPos l h sharpΘ Ts) := by
    symm; exact Finset.sum_filter_of_ne (fun t _ hne ↦ by by_contra hn; exact hne (hzero t hn))
  rw [hsub]
  let F := Finset.univ.filter (fun t : HelicoidTiling Θ S l ((l + 1) * h)
    (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS) ↦ IsRectBoundaryValid sharpΘ t.cells)
  have hsub' : (∑ t ∈ F, t.weight (rectHelicoidTileSetsPos l h sharpΘ Ts)) =
      ∑ s : { t : HelicoidTiling Θ S l ((l + 1) * h) (sharpΘ, fun _ ↦ sharpS)
          (sharpΘ, fun _ ↦ sharpS) // IsRectBoundaryValid sharpΘ t.cells },
        s.1.weight (rectHelicoidTileSetsPos l h sharpΘ Ts) := by
    rw [Finset.sum_subtype (p := fun t ↦ IsRectBoundaryValid sharpΘ t.cells) F
      (fun t ↦ by simp [F])]
  rw [hsub']; symm; rw [← (rectTilingEquivHelicoid Θ S l h sharpΘ sharpS).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RegionWangTiling.weightPos_def, HelicoidTiling.weight_def, ← (rectStepEquiv l h).prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hvalid := (rectTilingEquivHelicoid Θ S l h sharpΘ sharpS r).2
  change Ts (rectStepEquiv l h k) (r.tile (rectStepEquiv l h k)) =
    rectColumnFilter l sharpΘ (k.1 % (l + 1)) (Ts (rectStepEquiv l h k))
      (r.tile (rectStepEquiv l h k))
  exact (rectColumnFilter_of_valid (hvalid.1 k) (hvalid.2 k)).symm

/-- Uniform-tile-set rectangular chessboard reduction theorem. -/
theorem helicoidFold_rect_eq_regionWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    helicoidFold (helicoidInitialState (l := l + 1) sharpΘ sharpS)
        (rectHelicoidTileSets l h sharpΘ T) (sharpΘ, fun _ ↦ sharpS) =
      regionWangSum (rectRegion (l + 1) h) sharpΘ sharpS T := by
  rw [← regionWangSumPos_const]; exact helicoidFold_rect_eq_regionWangSumPos l h sharpΘ sharpS _

/-- Iterating `rectLayerStep` `h` times coincides with `helicoidFold` on `rectHelicoidTileSets`. -/
theorem iterated_rectLayerStep_eq_helicoidFold {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K)
    (W₀ : HelicoidState Θ S (l + 1) K) :
    (rectLayerStep l sharpΘ T)^[h] W₀ = helicoidFold W₀ (rectHelicoidTileSets l h sharpΘ T) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, rectLayerStep]
    have hmul : (l + 1) * (h + 1) = (l + 1) * h + (l + 1) := by ring
    have happ : rectHelicoidTileSets l (h + 1) sharpΘ T =
        (Fin.append (rectHelicoidTileSets l h sharpΘ T) (rectLayerTileSets l sharpΘ T)) ∘
          finCongr hmul := by
      ext k; rw [Function.comp_apply]
      by_cases hk : k.1 < (l + 1) * h
      · have hcast : (finCongr hmul) k = Fin.castAdd (l + 1) ⟨k.1, hk⟩ := by apply Fin.ext; rfl
        rw [hcast, Fin.append_left]; rfl
      · have hkge : (l + 1) * h ≤ k.1 := not_lt.mp hk
        have hklt : k.1 < (l + 1) * h + (l + 1) := hmul ▸ k.2
        have hsub : k.1 - (l + 1) * h < l + 1 := by omega
        have hcast : (finCongr hmul) k = Fin.natAdd ((l + 1) * h) ⟨k.1 - (l + 1) * h, hsub⟩ := by
          apply Fin.ext; simp; omega
        have hmod : (k.1 - (l + 1) * h) = k.1 % (l + 1) := by
          have heq : k.1 = (l + 1) * h + (k.1 - (l + 1) * h) := by omega
          conv_rhs => rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
        rw [hcast, Fin.append_right]
        simp only [rectHelicoidTileSets, rectHelicoidTileSetsPos, rectLayerTileSets, hmod]
    have hfold_congr : ∀ {a b : ℕ} (hab : a = b) (Ts : Fin b → WangTileSet Θ S K),
        helicoidFold W₀ (Ts ∘ finCongr hab) = helicoidFold W₀ Ts := by
      intro a b hab; subst hab; intro Ts; rfl
    rw [happ, hfold_congr hmul, helicoidFold_append]

/-- Simultaneous layer-by-layer extraction theorem on `rectRegion (l + 1) h`. -/
theorem iterated_rectLayerStep_eq_regionWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    ((rectLayerStep l sharpΘ T)^[h] (helicoidInitialState sharpΘ sharpS))
        (sharpΘ, fun _ ↦ sharpS) = regionWangSum (rectRegion (l + 1) h) sharpΘ sharpS T := by
  rw [iterated_rectLayerStep_eq_helicoidFold, helicoidFold_rect_eq_regionWangSum]

/-! #### Transpose symmetry and state-tensor cardinality -/

/-- Anti-diagonal reflection `(x, y) ↦ (h - 1 - y, l - 1 - x)` from `rectRegion l h` to
`rectRegion h l`. -/
def rectTransposeCoord (l h : ℕ) : rectRegion l h ≃ rectRegion h l where
  toFun p := ⟨((h : ℤ) - 1 - p.1.2, (l : ℤ) - 1 - p.1.1), by
    have hp := mem_rectRegion.mp p.2; simp only [mem_rectRegion]; omega⟩
  invFun q := ⟨((l : ℤ) - 1 - q.1.2, (h : ℤ) - 1 - q.1.1), by
    have hq := mem_rectRegion.mp q.2; simp only [mem_rectRegion]; omega⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp only <;> ring
  right_inv q := by apply Subtype.ext; apply Prod.ext <;> dsimp only <;> ring

/-- Transpose symmetry equivalence for rectangular Wang tilings on `rectRegion`. -/
def rectWangTilingTransposeEquiv (Θ S : Type*) (l h : ℕ) (sharpΘ : Θ) (sharpS : S) :
    RegionWangTiling Θ S (rectRegion l h) sharpΘ sharpS ≃
      RegionWangTiling S Θ (rectRegion h l) sharpS sharpΘ where
  toFun r :=
    { tile := fun q ↦ WangTile.transpose (r.tile ((rectTransposeCoord l h).symm q))
      match_right := fun p q hq ↦ by
        simp only [WangTile.transpose_right, WangTile.transpose_left]
        symm; apply r.match_top ((rectTransposeCoord l h).symm q) ((rectTransposeCoord l h).symm p)
        exact Prod.ext (by change (l : ℤ) - 1 - p.1.2 = (l : ℤ) - 1 - q.1.2; rw [hq])
          (by change (h : ℤ) - 1 - p.1.1 = (h : ℤ) - 1 - q.1.1 + 1; rw [hq]; dsimp; ring)
      match_top := fun p q hq ↦ by
        simp only [WangTile.transpose_top, WangTile.transpose_bottom]
        symm
        apply r.match_right ((rectTransposeCoord l h).symm q) ((rectTransposeCoord l h).symm p)
        exact Prod.ext
          (by change (l : ℤ) - 1 - p.1.2 = (l : ℤ) - 1 - q.1.2 + 1; rw [hq]; dsimp; ring)
          (by change (h : ℤ) - 1 - p.1.1 = (h : ℤ) - 1 - q.1.1; rw [hq])
      bdry_left := fun q hq ↦ by
        simp only [WangTile.transpose_left]; apply r.bdry_top; intro hm; apply hq
        have h' := mem_rectRegion.mp hm; simp only [rectTransposeCoord, Equiv.coe_fn_symm_mk] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_right := fun q hq ↦ by
        simp only [WangTile.transpose_right]; apply r.bdry_bottom; intro hm; apply hq
        have h' := mem_rectRegion.mp hm; simp only [rectTransposeCoord, Equiv.coe_fn_symm_mk] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_top := fun q hq ↦ by
        simp only [WangTile.transpose_top]; apply r.bdry_left; intro hm; apply hq
        have h' := mem_rectRegion.mp hm; simp only [rectTransposeCoord, Equiv.coe_fn_symm_mk] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_bottom := fun q hq ↦ by
        simp only [WangTile.transpose_bottom]; apply r.bdry_right; intro hm; apply hq
        have h' := mem_rectRegion.mp hm; simp only [rectTransposeCoord, Equiv.coe_fn_symm_mk] at h'
        exact mem_rectRegion.mpr (by omega) }
  invFun r :=
    { tile := fun p ↦ WangTile.transpose (r.tile (rectTransposeCoord l h p))
      match_right := fun p q hq ↦ by
        simp only [WangTile.transpose_right, WangTile.transpose_left]
        symm; apply r.match_top (rectTransposeCoord l h q) (rectTransposeCoord l h p)
        exact Prod.ext (by change (h : ℤ) - 1 - p.1.2 = (h : ℤ) - 1 - q.1.2; rw [hq])
          (by change (l : ℤ) - 1 - p.1.1 = (l : ℤ) - 1 - q.1.1 + 1; rw [hq]; dsimp; ring)
      match_top := fun p q hq ↦ by
        simp only [WangTile.transpose_top, WangTile.transpose_bottom]
        symm; apply r.match_right (rectTransposeCoord l h q) (rectTransposeCoord l h p)
        exact Prod.ext
          (by change (h : ℤ) - 1 - p.1.2 = (h : ℤ) - 1 - q.1.2 + 1; rw [hq]; dsimp; ring)
          (by change (l : ℤ) - 1 - p.1.1 = (l : ℤ) - 1 - q.1.1; rw [hq])
      bdry_left := fun p hp ↦ by
        simp only [WangTile.transpose_left]; apply r.bdry_top; intro hm; apply hp
        have h' := mem_rectRegion.mp hm; dsimp [rectTransposeCoord] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_right := fun p hp ↦ by
        simp only [WangTile.transpose_right]; apply r.bdry_bottom; intro hm; apply hp
        have h' := mem_rectRegion.mp hm; dsimp [rectTransposeCoord] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_top := fun p hp ↦ by
        simp only [WangTile.transpose_top]; apply r.bdry_left; intro hm; apply hp
        have h' := mem_rectRegion.mp hm; dsimp [rectTransposeCoord] at h'
        exact mem_rectRegion.mpr (by omega)
      bdry_bottom := fun p hp ↦ by
        simp only [WangTile.transpose_bottom]; apply r.bdry_right; intro hm; apply hp
        have h' := mem_rectRegion.mp hm; dsimp [rectTransposeCoord] at h'
        exact mem_rectRegion.mpr (by omega) }
  left_inv r := by
    apply RegionWangTiling.ext; funext p
    dsimp only; rw [Equiv.symm_apply_apply, WangTile.transpose_transpose]
  right_inv r := by
    apply RegionWangTiling.ext; funext q
    dsimp only; rw [Equiv.apply_symm_apply, WangTile.transpose_transpose]

/-- Transpose invariance of rectangular Wang tiling enumeration. -/
theorem regionWangSum_rect_transpose {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSum (rectRegion l h) sharpΘ sharpS T =
      regionWangSum (rectRegion h l) sharpS sharpΘ (T ∘ WangTile.transpose) := by
  rw [regionWangSum_def, regionWangSum_def,
    ← (rectWangTilingTransposeEquiv Θ S l h sharpΘ sharpS).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RegionWangTiling.weight_def, RegionWangTiling.weight_def,
    ← (rectTransposeCoord l h).prod_comp]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; simp [rectWangTilingTransposeEquiv]

/-- Exact state-tensor cardinality: `Fintype.card (Θ × (Fin l → S)) = card Θ * (card S)^l`. -/
theorem card_helicoidFrontier (Θ S : Type*) [Fintype Θ] [Fintype S] (l : ℕ) :
    Fintype.card (Θ × (Fin l → S)) = Fintype.card Θ * (Fintype.card S) ^ l := by
  simp [Fintype.card_prod, Fintype.card_fin]
end RegionWangTilings

/-! ### Part 5: Non-Degenerate Domino Benchmark Witnesses -/
section DominoBenchmark

/-- The 4-tile domino Wang tile set on `Bool` (`false = ♯`, `true = 1`). -/
def dominoWangSet {K : Type*} [Zero K] [One K] : WangTileSet Bool Bool K := fun t ↦
  match t.left, t.top, t.bottom, t.right with
  | false, false, true, false | false, false, false, true
  | false, true, false, false | true, false, false, false => 1
  | _, _, _, _ => 0
private lemma rectLayerTileSets_one_zero {K : Type*} [Zero K] [One K] (t : WangTile Bool Bool) :
    rectLayerTileSets 1 false (dominoWangSet (K := K)) 0 t =
      if t.left = false then dominoWangSet t else 0 := by
  simp [rectLayerTileSets, rectColumnFilter, restrictLeft_def]
private lemma rectLayerTileSets_one_one {K : Type*} [Zero K] [One K] (t : WangTile Bool Bool) :
    rectLayerTileSets 1 false (dominoWangSet (K := K)) 1 t =
      if t.right = false then dominoWangSet t else 0 := by
  simp [rectLayerTileSets, rectColumnFilter, restrictRight_def]
private lemma rectLayerStep_domino_width2 (W : HelicoidState Bool Bool 2 ℕ)
    (α : Bool) (w : Fin 2 → Bool) :
    rectLayerStep 1 false (dominoWangSet (K := ℕ)) W (α, w) =
      if α = false then
        if w 0 = false ∧ w 1 = false then W (false, ![false, false]) + W (false, ![true, true])
        else if w 0 = false ∧ w 1 = true then W (false, ![true, false])
        else if w 0 = true ∧ w 1 = false then W (false, ![false, true])
        else W (false, ![false, false])
      else 0 := by
  rw [rectLayerStep, helicoidFold_succ, helicoidFold_succ, helicoidFold_zero]
  simp only [helicoidStep_apply, Fintype.sum_bool]
  have hlast1 : Fin.last 1 = (1 : Fin 2) := rfl
  have hinit_last : Fin.init (rectLayerTileSets 1 false (dominoWangSet (K := ℕ))) (Fin.last 0) =
      rectLayerTileSets 1 false (dominoWangSet (K := ℕ)) 0 := rfl
  rw [hinit_last, hlast1]; simp only [rectLayerTileSets_one_zero, rectLayerTileSets_one_one]
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw]; have hinit0 : ∀ (a b : Bool), Fin.init ![a, b] 0 = a := fun _ _ ↦ rfl
  have hcons' : ∀ (x y z : Bool), Fin.cons (α := fun _ ↦ Bool) x (Fin.init ![y, z]) = ![x, y] :=
    fun x y z ↦ by ext i; fin_cases i <;> rfl
  cases α <;> cases h0 : w 0 <;> cases h1 : w 1 <;> simp [dominoWangSet, hinit0, hcons', add_comm]
private lemma rectLayerStep_domino_1 (α : Bool) (w : Fin 2 → Bool) :
    rectLayerStep 1 false (dominoWangSet (K := ℕ)) (helicoidInitialState false false) (α, w) =
      if α = false ∧ ((w 0 = false ∧ w 1 = false) ∨ (w 0 = true ∧ w 1 = true)) then 1 else 0 := by
  rw [rectLayerStep_domino_width2]
  have hne1 : ((false : Bool), ![true, true]) ≠ (false, fun _ : Fin 2 ↦ false) := by
    intro hc; exact Bool.false_ne_true (congr_fun (congr_arg Prod.snd hc) 0).symm
  have hne2 : ((false : Bool), ![true, false]) ≠ (false, fun _ : Fin 2 ↦ false) := by
    intro hc; exact Bool.false_ne_true (congr_fun (congr_arg Prod.snd hc) 0).symm
  have hne3 : ((false : Bool), ![false, true]) ≠ (false, fun _ : Fin 2 ↦ false) := by
    intro hc; exact Bool.false_ne_true (congr_fun (congr_arg Prod.snd hc) 1).symm
  have heq : ((false : Bool), ![false, false]) = (false, fun _ : Fin 2 ↦ false) := by
    ext i <;> [rfl; fin_cases i <;> rfl]
  rw [heq, helicoidInitialState_self, helicoidInitialState_of_ne hne1,
    helicoidInitialState_of_ne hne2, helicoidInitialState_of_ne hne3, add_zero]
  cases α <;> cases w 0 <;> cases w 1 <;> rfl
private lemma rectLayerStep_domino_2 (α : Bool) (w : Fin 2 → Bool) :
    ((rectLayerStep 1 false (dominoWangSet (K := ℕ)))^[2] (helicoidInitialState false false))
        (α, w) =
      if α = false then
        if w 0 = false ∧ w 1 = false then 2 else if w 0 = true ∧ w 1 = true then 1 else 0
      else 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, rectLayerStep_domino_width2]
  simp only [rectLayerStep_domino_1]; cases α <;> cases w 0 <;> cases w 1 <;> rfl
/-- Exact `2 × 2` domino Wang tiling count via `helicoidFold`: `2` tilings. -/
theorem helicoidFold_domino_2x2 :
    helicoidFold (helicoidInitialState (l := 2) (K := ℕ) false false)
        (rectHelicoidTileSets 1 2 false dominoWangSet) (false, fun _ ↦ false) = 2 := by
  rw [← iterated_rectLayerStep_eq_helicoidFold, rectLayerStep_domino_2]; rfl
/-- Exact `2 × 2` domino Wang tiling enumeration on `rectRegion 2 2` equals `2`. -/
theorem regionWangSum_domino_2x2 :
    regionWangSum (rectRegion 2 2) false false (dominoWangSet (K := ℕ)) = 2 := by
  rw [← helicoidFold_rect_eq_regionWangSum 1 2, helicoidFold_domino_2x2]
/-- Exact `2 × 3` domino Wang tiling count via `helicoidFold`: `3` tilings. -/
theorem helicoidFold_domino_2x3 :
    helicoidFold (helicoidInitialState (l := 2) (K := ℕ) false false)
        (rectHelicoidTileSets 1 3 false dominoWangSet) (false, fun _ ↦ false) = 3 := by
  rw [← iterated_rectLayerStep_eq_helicoidFold, Function.iterate_succ_apply',
    rectLayerStep_domino_width2, rectLayerStep_domino_2, rectLayerStep_domino_2]; rfl
/-- Exact `2 × 3` domino Wang tiling enumeration on `rectRegion 2 3` equals `3`. -/
theorem regionWangSum_domino_2x3 :
    regionWangSum (rectRegion 2 3) false false (dominoWangSet (K := ℕ)) = 3 := by
  rw [← helicoidFold_rect_eq_regionWangSum 1 3, helicoidFold_domino_2x3]
/-- Tile lookup table for the concrete `4 × 3` domino Wang tiling illustrated in Section 2.1. -/
def dominoTile4x3At (x y : ℤ) : WangTile Bool Bool :=
  if y = 2 then
    if x = 0 ∨ x = 2 then ⟨false, false, false, true⟩ else ⟨true, false, false, false⟩
  else if y = 1 then
    if x = 0 ∨ x = 1 then ⟨false, false, true, false⟩
    else if x = 2 then ⟨false, false, false, true⟩ else ⟨true, false, false, false⟩
  else
    if x = 0 ∨ x = 1 then ⟨false, true, false, false⟩
    else if x = 2 then ⟨false, false, false, true⟩ else ⟨true, false, false, false⟩
/-- Concrete `4 × 3` domino Wang tiling witness in
`RegionWangTiling Bool Bool (rectRegion 4 3) false false`. -/
def dominoTiling4x3 : RegionWangTiling Bool Bool (rectRegion 4 3) false false where
  tile p := dominoTile4x3At p.1.1 p.1.2
  match_right := by
    rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hq⟩ heq
    have hpm := mem_rectRegion.mp hp; have hqm := mem_rectRegion.mp hq
    rcases Prod.mk.inj heq with ⟨hx', hy'⟩; dsimp only at hx' hy'
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    change (dominoTile4x3At x y).right = (dominoTile4x3At x' y').left; rw [hx', hy']
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
  match_top := by
    rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hq⟩ heq
    have hpm := mem_rectRegion.mp hp; have hqm := mem_rectRegion.mp hq
    rcases Prod.mk.inj heq with ⟨hx', hy'⟩; dsimp only at hx' hy'
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    change (dominoTile4x3At x y).top = (dominoTile4x3At x' y').bottom; rw [hx', hy']
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
  bdry_left := by
    rintro ⟨⟨x, y⟩, hp⟩ hout; have hpm := mem_rectRegion.mp hp
    have hx0 : x = 0 := by by_contra; exact hout (mem_rectRegion.mpr (by simp at hpm ⊢; omega))
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    change (dominoTile4x3At x y).left = false; rw [hx0]; rcases hy with rfl | rfl | rfl <;> rfl
  bdry_right := by
    rintro ⟨⟨x, y⟩, hp⟩ hout; have hpm := mem_rectRegion.mp hp
    have hx3 : x = 3 := by by_contra; exact hout (mem_rectRegion.mpr (by simp at hpm ⊢; omega))
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    change (dominoTile4x3At x y).right = false; rw [hx3]; rcases hy with rfl | rfl | rfl <;> rfl
  bdry_top := by
    rintro ⟨⟨x, y⟩, hp⟩ hout; have hpm := mem_rectRegion.mp hp
    have hy2 : y = 2 := by by_contra; exact hout (mem_rectRegion.mpr (by simp at hpm ⊢; omega))
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    change (dominoTile4x3At x y).top = false; rw [hy2]; rcases hx with rfl | rfl | rfl | rfl <;> rfl
  bdry_bottom := by
    rintro ⟨⟨x, y⟩, hp⟩ hout; have hpm := mem_rectRegion.mp hp
    have hy0 : y = 0 := by by_contra; exact hout (mem_rectRegion.mpr (by simp at hpm ⊢; omega))
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    change (dominoTile4x3At x y).bottom = false
    rw [hy0]; rcases hx with rfl | rfl | rfl | rfl <;> rfl
/-- The explicit `4 × 3` domino Wang tiling witness `dominoTiling4x3` uses only tiles from
`dominoWangSet` and has weight `1`. -/
theorem dominoTiling4x3_weight : dominoTiling4x3.weight (dominoWangSet (K := ℕ)) = 1 := by
  rw [RegionWangTiling.weight_def]; refine Finset.prod_eq_one fun ⟨⟨x, y⟩, hp⟩ _ ↦ ?_
  have hpm := mem_rectRegion.mp hp; have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  change dominoWangSet (dominoTile4x3At x y) = 1
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
end DominoBenchmark

end Papers.arxiv_2503_17698

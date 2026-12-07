module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.RectWang

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Wang Tilings in Irregular Regions, Cylinders, and Tori

This module formalizes Subsection 3.3 of `arXiv:2503.17698v4`, reducing Wang tiling enumeration
on irregular planar regions, vertically and horizontally oriented `l × h` cylinders, and `l × h`
tori to helicoid tensor network contractions under standard Lean axioms.

## Main declarations

* `blankTileSet`, `irregularPadTileSets`, `irregularRegionEquiv`,
  `regionWangSumPos_irregular_eq_ambient`, `helicoidFold_irregular_eq_regionWangSumPos`,
  `pillow3Region`, `regionWangSum_pillow3_domino_pos`, `snakeRegion`,
  `snake_contraction_state_lt`: irregular chessboard padding and concrete benchmark regions.
* `VertCylinderWangTiling`, `HorizCylinderWangTiling`, `horizCylinderTransposeEquiv`,
  `cylSeamTileSet`, `SeamHelicoidState`, `seamStep`, `seamCellStep`, `vertCylLayerStep`,
  `vertCylContractionPos_eq_vertCylinderWangSumPos`, `card_vertCylSeamFrontier`,
  `horizCylRectTileSets`, `regionWangSumPos_horizCylRectTileSets`, `card_horizCylDoubledFrontier`,
  `horizCyl_method2_lt_method1_iff`: cylinder reductions (Methods 1 and 2) and transpose duality.
* `TorusWangTiling`, `torusWangSum_transpose`, `torusContractionPos_eq_torusWangSumPos`,
  `card_torusSeamFrontier`, `card_torusTransposeSeamFrontier`, `torus_transpose_lt_iff`: torus
  contraction, transpose invariance, frontier cardinalities, and transpose-efficiency threshold.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`):
  Subsection 3.3, Examples 3.1–3.3 (lines 809–968).

## Formalization Notes

* In `arXiv:2503.17698v4`, Subsection 3.3, Example 3.3 (lines 963 and 967), the torus state tensor
  size is stated as `θ^2 σ^(2h)` (and `θ^(2l) σ^2` after transposition, claiming transposition
  shrinks the tensor when `σ^(2h - 2) > θ^(2l - 2)`). Because the helicoid circumference equals
  the horizontal width `l` while `h` is the layer count, the true frontier `Θ × Θ × (Fin l → S × S)`
  has cardinality `θ^2 σ^(2l)` (`card_torusSeamFrontier`), its transpose has cardinality
  `σ^2 θ^(2h)` (`card_torusTransposeSeamFrontier`), and transposition shrinks the frontier iff
  `θ^(2h - 2) < σ^(2l - 2)` (`torus_transpose_lt_iff`). Counterexamples on `Θ = Bool`, `S = Fin 3`
  are proved in `torus_frontier_card_counterexample`, `torus_transpose_shrink_counterexample`, and
  `torus_transpose_inflate_counterexample`.
-/

public section

namespace Papers.arxiv_2503_17698

private lemma sum_equiv_subtype_ite {α β K : Type*} [Fintype α] [Fintype β] [AddCommMonoid K]
    {P : β → Prop} {inst : DecidablePred P} (e : α ≃ {b : β // P b}) (w : β → K) :
    (∑ a : α, w (e a).1) = ∑ b : β, @ite K (P b) (inst b) (w b) 0 := by
  let _ : DecidablePred P := inst; rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun a _ ↦ (e a).1)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).2⟩)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
    (fun b hb ↦ ⟨e.symm ⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _,
      congrArg Subtype.val (e.apply_symm_apply _)⟩) (fun _ _ ↦ rfl)

private def gridCoordEquiv (l h : ℕ) : Fin l × Fin h ≃ rectRegion l h where
  toFun xy := ⟨(xy.1.1, xy.2.1), by have := xy.1.2; have := xy.2.2; rw [mem_rectRegion]; omega⟩
  invFun p := have := mem_rectRegion.mp p.2; (⟨p.1.1.toNat, by omega⟩, ⟨p.1.2.toNat, by omega⟩)
  left_inv := fun ⟨x, y⟩ ↦ Prod.ext (Fin.ext (Int.toNat_natCast x.1))
    (Fin.ext (Int.toNat_natCast y.1))
  right_inv p := by
    have := mem_rectRegion.mp p.2; exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

private def rowColCoordEquiv (l h : ℕ) : Fin h × Fin l ≃ rectRegion l h where
  toFun rc := ⟨(rc.2.1, (h : ℤ) - 1 - rc.1.1), by
    have := rc.1.2; have := rc.2.2; rw [mem_rectRegion]; omega⟩
  invFun p :=
    have := mem_rectRegion.mp p.2; (⟨h - 1 - p.1.2.toNat, by omega⟩, ⟨p.1.1.toNat, by omega⟩)
  left_inv := fun ⟨r, c⟩ ↦ by
    have := r.2; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (Int.toNat_natCast c.1))
  right_inv p := by
    have := mem_rectRegion.mp p.2; exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma reflect_mod_succ {d : ℕ} {u v : ℤ} (hu0 : 0 ≤ u) (hud : u < d)
    (hv : v = (u + 1) % (d : ℤ)) : ((d : ℤ) - 1 - v + 1) % (d : ℤ) = (d : ℤ) - 1 - u := by
  by_cases htop : u + 1 < d
  · rw [hv, Int.emod_eq_of_lt (by omega) htop, show (d : ℤ) - 1 - (u + 1) + 1 = d - 1 - u by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [hv, show u + 1 = d by omega, Int.emod_self, show (d : ℤ) - 1 - 0 + 1 = d by ring,
      Int.emod_self]; omega

private def splitTileEquiv (Θ V : Type*) (l h : ℕ) :
    ((rectRegion l h → Θ × Θ) × (Fin l → Fin h → V × V)) ≃ (rectRegion l h → WangTile Θ V) where
  toFun := fun ⟨hz, cols⟩ p ↦
    let xy := (gridCoordEquiv l h).symm p
    ⟨(hz p).1, (cols xy.1 xy.2).1, (cols xy.1 xy.2).2, (hz p).2⟩
  invFun f := (fun p ↦ ((f p).left, (f p).right),
    fun x y ↦ ((f (gridCoordEquiv l h (x, y))).top, (f (gridCoordEquiv l h (x, y))).bottom))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ by dsimp; rw [Equiv.symm_apply_apply])
  right_inv f := funext fun p ↦ by dsimp; rw [Equiv.apply_symm_apply]

/-! ### Part 1: Example 3.1 — Irregular Chessboards -/
section IrregularRegions

/-- Singleton `K`-Wang tile set giving weight `1` to `⟨sharpΘ, sharpS, sharpS, sharpΘ⟩`. -/
noncomputable def blankTileSet {Θ S K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) : WangTileSet Θ S K :=
  fun t ↦ by classical exact if t = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ then 1 else 0
lemma blankTileSet_def {Θ S K : Type*} [Zero K] [One K] [DecidableEq Θ] [DecidableEq S]
    (sharpΘ : Θ) (sharpS : S) (t : WangTile Θ S) :
    blankTileSet sharpΘ sharpS t =
      if t = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ then (1 : K) else 0 := by unfold blankTileSet; congr
@[simp, grind =] lemma blankTileSet_self {Θ S K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS : S) :
    blankTileSet (K := K) sharpΘ sharpS ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ = 1 := by
  simp [blankTileSet]
lemma blankTileSet_of_ne {Θ S K : Type*} [Zero K] [One K] {sharpΘ : Θ} {sharpS : S}
    {t : WangTile Θ S} (ht : t ≠ ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩) :
    blankTileSet (K := K) sharpΘ sharpS t = 0 := by simp [blankTileSet, ht]

/-- Pads position-dependent tile sets `Ts` from `R ⊆ R_amb` to `R_amb` via `blankTileSet`. -/
noncomputable def irregularPadTileSets {Θ S K : Type*} [Zero K] [One K]
    {R R_amb : Finset (ℤ × ℤ)} (_hSub : R ⊆ R_amb) (sharpΘ : Θ) (sharpS : S)
    (Ts : R → WangTileSet Θ S K) : R_amb → WangTileSet Θ S K :=
  fun p ↦ if hp : p.1 ∈ R then Ts ⟨p.1, hp⟩ else blankTileSet sharpΘ sharpS
lemma irregularPadTileSets_def {Θ S K : Type*} [Zero K] [One K]
    {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb) (sharpΘ : Θ) (sharpS : S)
    (Ts : R → WangTileSet Θ S K) (p : R_amb) :
    irregularPadTileSets hSub sharpΘ sharpS Ts p =
      if hp : p.1 ∈ R then Ts ⟨p.1, hp⟩ else blankTileSet sharpΘ sharpS := by rfl
@[simp, grind =] lemma irregularPadTileSets_of_mem {Θ S K : Type*} [Zero K] [One K]
    {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb) (sharpΘ : Θ) (sharpS : S)
    (Ts : R → WangTileSet Θ S K) (p : R_amb) (hp : p.1 ∈ R) :
    irregularPadTileSets hSub sharpΘ sharpS Ts p = Ts ⟨p.1, hp⟩ := by
  simp [irregularPadTileSets, hp]
@[simp, grind =] lemma irregularPadTileSets_of_notMem {Θ S K : Type*} [Zero K] [One K]
    {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb) (sharpΘ : Θ) (sharpS : S)
    (Ts : R → WangTileSet Θ S K) (p : R_amb) (hp : p.1 ∉ R) :
    irregularPadTileSets hSub sharpΘ sharpS Ts p = blankTileSet sharpΘ sharpS := by
  simp [irregularPadTileSets, hp]

/-- Bijection between Wang tilings of `R` and tilings of `R_amb` (`R ⊆ R_amb`) blank outside `R`. -/
def irregularRegionEquiv {Θ S : Type*} {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb)
    (sharpΘ : Θ) (sharpS : S) : RegionWangTiling Θ S R sharpΘ sharpS ≃
      { t : RegionWangTiling Θ S R_amb sharpΘ sharpS //
        ∀ q : R_amb, q.1 ∉ R → t.tile q = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ } where
  toFun r :=
    ⟨{ tile := fun q ↦ if hq : q.1 ∈ R then r.tile ⟨q.1, hq⟩ else ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩
       match_right := fun p q hq ↦ by
         by_cases hpR : p.1 ∈ R <;> by_cases hqR : q.1 ∈ R <;> simp only [hpR, hqR, ↓reduceDIte]
         · exact r.match_right ⟨p.1, hpR⟩ ⟨q.1, hqR⟩ hq
         · exact r.bdry_right ⟨p.1, hpR⟩ (hq ▸ hqR)
         · exact (r.bdry_left ⟨q.1, hqR⟩ ((show (q.1.1 - 1, q.1.2) = p.1 by
             rw [hq]; exact Prod.ext (by dsimp; ring) rfl) ▸ hpR)).symm
       match_top := fun p q hq ↦ by
         by_cases hpR : p.1 ∈ R <;> by_cases hqR : q.1 ∈ R <;> simp only [hpR, hqR, ↓reduceDIte]
         · exact r.match_top ⟨p.1, hpR⟩ ⟨q.1, hqR⟩ hq
         · exact r.bdry_top ⟨p.1, hpR⟩ (hq ▸ hqR)
         · exact (r.bdry_bottom ⟨q.1, hqR⟩ ((show (q.1.1, q.1.2 - 1) = p.1 by
             rw [hq]; exact Prod.ext rfl (by dsimp; ring)) ▸ hpR)).symm
       bdry_left := fun p h ↦ by
         split_ifs with hp
         · exact r.bdry_left ⟨p.1, hp⟩ fun m ↦ h (hSub m)
         · rfl
       bdry_right := fun p h ↦ by
         split_ifs with hp
         · exact r.bdry_right ⟨p.1, hp⟩ fun m ↦ h (hSub m)
         · rfl
       bdry_top := fun p h ↦ by
         split_ifs with hp
         · exact r.bdry_top ⟨p.1, hp⟩ fun m ↦ h (hSub m)
         · rfl
       bdry_bottom := fun p h ↦ by
         split_ifs with hp
         · exact r.bdry_bottom ⟨p.1, hp⟩ fun m ↦ h (hSub m)
         · rfl },
     fun q hq ↦ by simp [hq]⟩
  invFun s :=
    { tile := fun p ↦ s.1.tile ⟨p.1, hSub p.2⟩
      match_right := fun p q hq ↦ s.1.match_right ⟨p.1, hSub p.2⟩ ⟨q.1, hSub q.2⟩ hq
      match_top := fun p q hq ↦ s.1.match_top ⟨p.1, hSub p.2⟩ ⟨q.1, hSub q.2⟩ hq
      bdry_left := fun p hout ↦ if hm : (p.1.1 - 1, p.1.2) ∈ R_amb then by
        have h := s.1.match_right ⟨_, hm⟩ ⟨p.1, hSub p.2⟩ (Prod.ext (by dsimp; ring) rfl)
        rw [s.2 ⟨_, hm⟩ hout] at h; exact h.symm else s.1.bdry_left ⟨p.1, hSub p.2⟩ hm
      bdry_right := fun p hout ↦ if hm : (p.1.1 + 1, p.1.2) ∈ R_amb then by
        have h := s.1.match_right ⟨p.1, hSub p.2⟩ ⟨_, hm⟩ rfl; rwa [s.2 ⟨_, hm⟩ hout] at h
        else s.1.bdry_right ⟨p.1, hSub p.2⟩ hm
      bdry_top := fun p hout ↦ if hm : (p.1.1, p.1.2 + 1) ∈ R_amb then by
        have h := s.1.match_top ⟨p.1, hSub p.2⟩ ⟨_, hm⟩ rfl; rwa [s.2 ⟨_, hm⟩ hout] at h
        else s.1.bdry_top ⟨p.1, hSub p.2⟩ hm
      bdry_bottom := fun p hout ↦ if hm : (p.1.1, p.1.2 - 1) ∈ R_amb then by
        have h := s.1.match_top ⟨_, hm⟩ ⟨p.1, hSub p.2⟩ (Prod.ext rfl (by dsimp; ring))
        rw [s.2 ⟨_, hm⟩ hout] at h; exact h.symm else s.1.bdry_bottom ⟨p.1, hSub p.2⟩ hm }
  left_inv r := by apply RegionWangTiling.ext; ext p <;> simp [p.2]
  right_inv s := Subtype.ext <| RegionWangTiling.ext <| funext fun q ↦ by
    dsimp only; split_ifs with hq
    · rfl
    · exact (s.2 q hq).symm

/-- Position-dependent enumeration on `R ⊆ R_amb` equals padded enumeration on `R_amb`. -/
theorem regionWangSumPos_irregular_eq_ambient {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb)
    (sharpΘ : Θ) (sharpS : S) (Ts : R → WangTileSet Θ S K) :
    regionWangSumPos R sharpΘ sharpS Ts =
      regionWangSumPos R_amb sharpΘ sharpS (irregularPadTileSets hSub sharpΘ sharpS Ts) := by
  classical
  rw [regionWangSumPos_def, regionWangSumPos_def]
  let P (t : RegionWangTiling Θ S R_amb sharpΘ sharpS) : Prop :=
    ∀ q : R_amb, q.1 ∉ R → t.tile q = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩
  have hzero : (∑ t : RegionWangTiling Θ S R_amb sharpΘ sharpS,
      t.weightPos (irregularPadTileSets hSub sharpΘ sharpS Ts)) =
      ∑ t, if P t then t.weightPos (irregularPadTileSets hSub sharpΘ sharpS Ts) else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      by_cases hP : P t
      · simp [hP]
      · simp only [hP, ↓reduceIte]; simp only [P, not_forall] at hP; rcases hP with ⟨q, hq, hne⟩
        exact Finset.prod_eq_zero (Finset.mem_univ q) (by
          rw [irregularPadTileSets_of_notMem hSub sharpΘ sharpS Ts q hq, blankTileSet_of_ne hne])
  rw [hzero, ← sum_equiv_subtype_ite (irregularRegionEquiv hSub sharpΘ sharpS)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RegionWangTiling.weightPos_def, RegionWangTiling.weightPos_def]; symm
  let emb : R ↪ R_amb := ⟨fun p ↦ ⟨p.1, hSub p.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsplit : (∏ q : R_amb, irregularPadTileSets hSub sharpΘ sharpS Ts q
      (((irregularRegionEquiv hSub sharpΘ sharpS) r).1.tile q)) =
      ∏ q ∈ Finset.univ.map emb, irregularPadTileSets hSub sharpΘ sharpS Ts q
        (((irregularRegionEquiv hSub sharpΘ sharpS) r).1.tile q) := by
    have himg : Finset.univ.map emb = Finset.univ.filter (fun q : R_amb ↦ q.1 ∈ R) := by
      ext q; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
      exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.2, fun hq ↦ ⟨⟨q.1, hq⟩, rfl⟩⟩
    rw [himg]; symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hqf ↦ ?_
    have hq : q.1 ∉ R := by simpa using hqf
    simp [irregularRegionEquiv, hq]
  rw [hsplit, Finset.prod_map]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [irregularPadTileSets_of_mem hSub sharpΘ sharpS Ts (emb p) p.2]
  change Ts p (if hq : p.1 ∈ R then r.tile ⟨p.1, hq⟩ else _) = Ts p (r.tile p); simp [p.2]

/-- Uniform-tile-set irregular region enumeration reduction to an ambient region `R_amb`. -/
theorem regionWangSum_irregular_eq_ambient {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {R R_amb : Finset (ℤ × ℤ)} (hSub : R ⊆ R_amb)
    (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSum R sharpΘ sharpS T =
      regionWangSumPos R_amb sharpΘ sharpS (irregularPadTileSets hSub sharpΘ sharpS (fun _ ↦ T)) :=
  by rw [← regionWangSumPos_const, regionWangSumPos_irregular_eq_ambient]

/-- Direct helicoid contraction formula for any irregular region `R ⊆ rectRegion (l + 1) h`. -/
theorem helicoidFold_irregular_eq_regionWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {l h : ℕ} {R : Finset (ℤ × ℤ)} (hSub : R ⊆ rectRegion (l + 1) h)
    (sharpΘ : Θ) (sharpS : S) (Ts : R → WangTileSet Θ S K) :
    helicoidFold (helicoidInitialState (l := l + 1) sharpΘ sharpS)
        (rectHelicoidTileSetsPos l h sharpΘ (irregularPadTileSets hSub sharpΘ sharpS Ts))
        (sharpΘ, fun _ ↦ sharpS) = regionWangSumPos R sharpΘ sharpS Ts := by
  rw [helicoidFold_rect_eq_regionWangSumPos, ← regionWangSumPos_irregular_eq_ambient]

/-- The 3rd-order 3-pillow region (36 unit squares inside `[0, 6) × [0, 10)`). -/
def pillow3Region : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 1 ×ˢ Finset.Ico 6 8) ∪ (Finset.Ico 1 2 ×ˢ Finset.Ico 3 9) ∪
    (Finset.Ico 2 4 ×ˢ Finset.Ico 0 10) ∪ (Finset.Ico 4 5 ×ˢ Finset.Ico 1 7) ∪
    (Finset.Ico 5 6 ×ˢ Finset.Ico 2 4)
private lemma mem_pillow3Region_iff {p : ℤ × ℤ} :
    p ∈ pillow3Region ↔ (p.1 = 0 ∧ 6 ≤ p.2 ∧ p.2 < 8) ∨ (p.1 = 1 ∧ 3 ≤ p.2 ∧ p.2 < 9) ∨
      ((p.1 = 2 ∨ p.1 = 3) ∧ 0 ≤ p.2 ∧ p.2 < 10) ∨ (p.1 = 4 ∧ 1 ≤ p.2 ∧ p.2 < 7) ∨
      (p.1 = 5 ∧ 2 ≤ p.2 ∧ p.2 < 4) := by
  simp only [pillow3Region, Finset.mem_union, Finset.mem_product, Finset.mem_Ico]; omega
/-- `pillow3Region` embeds inside the ambient `6 × 10` rectangular chessboard. -/
theorem pillow3Region_subset_rectRegion : pillow3Region ⊆ rectRegion 6 10 := fun _ hp ↦ by
  rw [mem_pillow3Region_iff] at hp; rw [mem_rectRegion]; omega
/-- Exact area of the 3rd-order 3-pillow: `36` unit squares. -/
@[simp] theorem card_pillow3Region : pillow3Region.card = 36 := by decide

private def pillow3DominoTileAt (x y : ℤ) : WangTile Bool Bool :=
  if (if x = 1 ∨ x = 4 then (y - 1) % 2 = 0 else y % 2 = 0) then ⟨false, true, false, false⟩
  else ⟨false, false, true, false⟩

/-- Explicit valid vertical-domino Wang tiling of `pillow3Region`. -/
def pillow3DominoTiling : RegionWangTiling Bool Bool pillow3Region false false where
  tile p := pillow3DominoTileAt p.1.1 p.1.2
  match_right _ _ _ := by dsimp [pillow3DominoTileAt]; split_ifs <;> rfl
  match_top := fun ⟨⟨x, y⟩, _⟩ ⟨⟨x', y'⟩, _⟩ hq ↦ by
    rcases Prod.mk.inj hq with ⟨hx', hy'⟩; dsimp only at hx' hy'
    dsimp [pillow3DominoTileAt]; rw [hx', hy']
    by_cases hx : x = 1 ∨ x = 4 <;> simp only [hx, ↓reduceIte] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  bdry_left _ _ := by dsimp [pillow3DominoTileAt]; split_ifs <;> rfl
  bdry_right _ _ := by dsimp [pillow3DominoTileAt]; split_ifs <;> rfl
  bdry_top := fun ⟨⟨x, y⟩, hp⟩ hout ↦ by
    have hp' := mem_pillow3Region_iff.mp hp; rw [mem_pillow3Region_iff] at hout
    dsimp only at hp' hout
    dsimp [pillow3DominoTileAt]; by_cases hx : x = 1 ∨ x = 4 <;> simp only [hx, ↓reduceIte] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  bdry_bottom := fun ⟨⟨x, y⟩, hp⟩ hout ↦ by
    have hp' := mem_pillow3Region_iff.mp hp; rw [mem_pillow3Region_iff] at hout
    dsimp only at hp' hout
    dsimp [pillow3DominoTileAt]; by_cases hx : x = 1 ∨ x = 4 <;> simp only [hx, ↓reduceIte] <;>
      split_ifs <;> first | rfl | (exfalso; omega)

private lemma regionWangSum_pos_of_witness {Θ S : Type*} [Fintype Θ] [Fintype S]
    {R : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S} {T : WangTileSet Θ S ℕ}
    (t : RegionWangTiling Θ S R sharpΘ sharpS) (ht : 0 < t.weight T) :
    0 < regionWangSum R sharpΘ sharpS T := by
  rw [regionWangSum_def]; exact lt_of_lt_of_le ht
    (Finset.single_le_sum (f := fun s : RegionWangTiling Θ S R sharpΘ sharpS ↦ s.weight T)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))

/-- Non-vacuity of domino Wang tilings on `pillow3Region`. -/
theorem regionWangSum_pillow3_domino_pos :
    0 < regionWangSum pillow3Region false false (dominoWangSet (K := ℕ)) := by
  have hw : pillow3DominoTiling.weight (dominoWangSet (K := ℕ)) = 1 := by
    rw [RegionWangTiling.weight_def]; refine Finset.prod_eq_one fun p _ ↦ ?_
    dsimp [pillow3DominoTiling, pillow3DominoTileAt]; split_ifs <;> rfl
  exact regionWangSum_pos_of_witness pillow3DominoTiling (by rw [hw]; decide)

/-- The `5 × 5` snake-shaped region (17 unit squares). -/
def snakeRegion : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 1 ×ˢ Finset.Ico 0 5) ∪ (Finset.Ico 1 2 ×ˢ Finset.Ico 0 1) ∪
    (Finset.Ico 2 3 ×ˢ Finset.Ico 0 5) ∪ (Finset.Ico 3 4 ×ˢ Finset.Ico 4 5) ∪
    (Finset.Ico 4 5 ×ˢ Finset.Ico 0 5)
/-- `snakeRegion` embeds inside `rectRegion 5 5`. -/
theorem snakeRegion_subset_rectRegion : snakeRegion ⊆ rectRegion 5 5 := fun _ hp ↦ by
  simp only [snakeRegion, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at hp
  rw [mem_rectRegion]; omega
/-- Exact area of `snakeRegion`: `17` unit squares. -/
@[simp] theorem card_snakeRegion : snakeRegion.card = 17 := by decide
/-- Along the snake path, `max θ σ < θ * σ ^ 5` for all nontrivial alphabets `2 ≤ θ, σ`. -/
theorem snake_contraction_state_lt {θ σ : ℕ} (hθ : 2 ≤ θ) (hσ : 2 ≤ σ) :
    max θ σ < θ * σ ^ 5 := by
  have : 32 ≤ σ ^ 5 := Nat.pow_le_pow_left hσ 5
  have hlt : σ < σ ^ 5 := by
    simpa [pow_one] using Nat.pow_lt_pow_right (by omega) (by omega : 1 < 5)
  exact max_lt (lt_mul_of_one_lt_right (by omega) (by omega))
    (lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (by omega)))
end IrregularRegions

/-! ### Part 2: Example 3.2 — Vertically and Horizontally Oriented Cylinders -/
section Cylinders

/-- Wang tiling of a vertically oriented `l × h` cylinder (`x ↦ (x + 1) % l`, boundary `sharpS`). -/
@[ext] structure VertCylinderWangTiling (Θ S : Type*) (l h : ℕ) (sharpS : S) where
  /-- Assignment of a Wang tile to each cell of `rectRegion l h`. -/
  tile : rectRegion l h → WangTile Θ S
  match_horiz : ∀ p q : rectRegion l h,
    q.1 = ((p.1.1 + 1) % (l : ℤ), p.1.2) → (tile p).right = (tile q).left
  match_top : ∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) → (tile p).top = (tile q).bottom
  bdry_top : ∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h → (tile p).top = sharpS
  bdry_bottom : ∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h → (tile p).bottom = sharpS

noncomputable instance instFintypeVertCylinderWangTiling {Θ S : Type*} [Fintype Θ] [Fintype S]
    {l h : ℕ} {sharpS : S} : Fintype (VertCylinderWangTiling Θ S l h sharpS) := by
  classical
  exact Fintype.ofEquiv { f : rectRegion l h → WangTile Θ S //
    (∀ p q : rectRegion l h, q.1 = ((p.1.1 + 1) % (l : ℤ), p.1.2) → (f p).right = (f q).left) ∧
    (∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) → (f p).top = (f q).bottom) ∧
    (∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h → (f p).top = sharpS) ∧
    (∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h → (f p).bottom = sharpS) }
    { toFun := fun ⟨f, h1, h2, h3, h4⟩ ↦ ⟨f, h1, h2, h3, h4⟩
      invFun := fun t ↦ ⟨t.tile, t.match_horiz, t.match_top, t.bdry_top, t.bdry_bottom⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun t ↦ by cases t; rfl }

/-- Position-dependent multiplicative weight of a vertically oriented cylinder tiling. -/
def VertCylinderWangTiling.weightPos {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpS : S}
    (t : VertCylinderWangTiling Θ S l h sharpS) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∏ p : rectRegion l h, Ts p (t.tile p)
lemma VertCylinderWangTiling.weightPos_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpS : S}
    (t : VertCylinderWangTiling Θ S l h sharpS) (Ts : rectRegion l h → WangTileSet Θ S K) :
    t.weightPos Ts = ∏ p : rectRegion l h, Ts p (t.tile p) := by rfl
/-- Uniform multiplicative weight of a vertically oriented cylinder tiling. -/
def VertCylinderWangTiling.weight {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpS : S}
    (t : VertCylinderWangTiling Θ S l h sharpS) (T : WangTileSet Θ S K) : K :=
  ∏ p : rectRegion l h, T (t.tile p)
lemma VertCylinderWangTiling.weight_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpS : S}
    (t : VertCylinderWangTiling Θ S l h sharpS) (T : WangTileSet Θ S K) :
    t.weight T = ∏ p : rectRegion l h, T (t.tile p) := by rfl
/-- Position-dependent weighted sum over vertically oriented `l × h` cylinder Wang tilings. -/
noncomputable def vertCylinderWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpS : S) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∑ t : VertCylinderWangTiling Θ S l h sharpS, t.weightPos Ts
lemma vertCylinderWangSumPos_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpS : S) (Ts : rectRegion l h → WangTileSet Θ S K) :
    vertCylinderWangSumPos l h sharpS Ts =
      ∑ t : VertCylinderWangTiling Θ S l h sharpS, t.weightPos Ts := by rfl
/-- Uniform weighted sum over vertically oriented `l × h` cylinder Wang tilings. -/
noncomputable def vertCylinderWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpS : S) (T : WangTileSet Θ S K) : K :=
  ∑ t : VertCylinderWangTiling Θ S l h sharpS, t.weight T
lemma vertCylinderWangSum_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpS : S) (T : WangTileSet Θ S K) :
    vertCylinderWangSum l h sharpS T =
      ∑ t : VertCylinderWangTiling Θ S l h sharpS, t.weight T := by rfl
lemma vertCylinderWangSumPos_const {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpS : S) (T : WangTileSet Θ S K) :
    vertCylinderWangSumPos l h sharpS (fun _ ↦ T) = vertCylinderWangSum l h sharpS T := by rfl

/-- Wang tiling of a horizontally oriented `l × h` cylinder
(`y ↦ (y + 1) % h`, boundary `sharpΘ`). -/
@[ext] structure HorizCylinderWangTiling (Θ S : Type*) (l h : ℕ) (sharpΘ : Θ) where
  /-- Assignment of a Wang tile to each cell of `rectRegion l h`. -/
  tile : rectRegion l h → WangTile Θ S
  match_right : ∀ p q : rectRegion l h, q.1 = (p.1.1 + 1, p.1.2) → (tile p).right = (tile q).left
  bdry_left : ∀ p : rectRegion l h, (p.1.1 - 1, p.1.2) ∉ rectRegion l h → (tile p).left = sharpΘ
  bdry_right : ∀ p : rectRegion l h, (p.1.1 + 1, p.1.2) ∉ rectRegion l h → (tile p).right = sharpΘ
  match_vert : ∀ p q : rectRegion l h,
    q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) → (tile p).top = (tile q).bottom

noncomputable instance instFintypeHorizCylinderWangTiling {Θ S : Type*} [Fintype Θ] [Fintype S]
    {l h : ℕ} {sharpΘ : Θ} : Fintype (HorizCylinderWangTiling Θ S l h sharpΘ) := by
  classical
  exact Fintype.ofEquiv { f : rectRegion l h → WangTile Θ S //
    (∀ p q : rectRegion l h, q.1 = (p.1.1 + 1, p.1.2) → (f p).right = (f q).left) ∧
    (∀ p : rectRegion l h, (p.1.1 - 1, p.1.2) ∉ rectRegion l h → (f p).left = sharpΘ) ∧
    (∀ p : rectRegion l h, (p.1.1 + 1, p.1.2) ∉ rectRegion l h → (f p).right = sharpΘ) ∧
    (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) → (f p).top = (f q).bottom) }
    { toFun := fun ⟨f, h1, h2, h3, h4⟩ ↦ ⟨f, h1, h2, h3, h4⟩
      invFun := fun t ↦ ⟨t.tile, t.match_right, t.bdry_left, t.bdry_right, t.match_vert⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun t ↦ by cases t; rfl }

/-- Position-dependent multiplicative weight of a horizontally oriented cylinder tiling. -/
def HorizCylinderWangTiling.weightPos {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpΘ : Θ}
    (t : HorizCylinderWangTiling Θ S l h sharpΘ) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∏ p : rectRegion l h, Ts p (t.tile p)
lemma HorizCylinderWangTiling.weightPos_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpΘ : Θ}
    (t : HorizCylinderWangTiling Θ S l h sharpΘ) (Ts : rectRegion l h → WangTileSet Θ S K) :
    t.weightPos Ts = ∏ p : rectRegion l h, Ts p (t.tile p) := by rfl
/-- Uniform multiplicative weight of a horizontally oriented cylinder tiling. -/
def HorizCylinderWangTiling.weight {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpΘ : Θ}
    (t : HorizCylinderWangTiling Θ S l h sharpΘ) (T : WangTileSet Θ S K) : K :=
  ∏ p : rectRegion l h, T (t.tile p)
lemma HorizCylinderWangTiling.weight_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ} {sharpΘ : Θ}
    (t : HorizCylinderWangTiling Θ S l h sharpΘ) (T : WangTileSet Θ S K) :
    t.weight T = ∏ p : rectRegion l h, T (t.tile p) := by rfl
/-- Position-dependent weighted sum over horizontally oriented `l × h` cylinder Wang tilings. -/
noncomputable def horizCylinderWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∑ t : HorizCylinderWangTiling Θ S l h sharpΘ, t.weightPos Ts
lemma horizCylinderWangSumPos_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (Ts : rectRegion l h → WangTileSet Θ S K) :
    horizCylinderWangSumPos l h sharpΘ Ts =
      ∑ t : HorizCylinderWangTiling Θ S l h sharpΘ, t.weightPos Ts := by rfl
/-- Uniform weighted sum over horizontally oriented `l × h` cylinder Wang tilings. -/
noncomputable def horizCylinderWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) : K :=
  ∑ t : HorizCylinderWangTiling Θ S l h sharpΘ, t.weight T
lemma horizCylinderWangSum_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    horizCylinderWangSum l h sharpΘ T =
      ∑ t : HorizCylinderWangTiling Θ S l h sharpΘ, t.weight T := by rfl
lemma horizCylinderWangSumPos_const {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    horizCylinderWangSumPos l h sharpΘ (fun _ ↦ T) = horizCylinderWangSum l h sharpΘ T := by rfl

/-- Transpose equivalence between horizontally (`l × h`) and vertically (`h × l`) oriented
cylinders. -/
def horizCylinderTransposeEquiv (Θ S : Type*) (l h : ℕ) (sharpΘ : Θ) :
    HorizCylinderWangTiling Θ S l h sharpΘ ≃ VertCylinderWangTiling S Θ h l sharpΘ where
  toFun r :=
    { tile := fun q ↦ WangTile.transpose (r.tile ((rectTransposeCoord l h).symm q))
      match_horiz := fun p q hq ↦ by
        have hp := mem_rectRegion.mp p.2; rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
        exact (r.match_vert _ _ (Prod.ext (by change (l : ℤ) - 1 - p.1.2 = l - 1 - q.1.2; rw [hq2])
          (reflect_mod_succ hp.1.1 hp.1.2 hq1).symm)).symm
      match_top := fun p q hq ↦ (r.match_right _ _ (Prod.ext
        (by change (l : ℤ) - 1 - p.1.2 = l - 1 - q.1.2 + 1; rw [hq]; dsimp; ring)
        (by change (h : ℤ) - 1 - p.1.1 = h - 1 - q.1.1; rw [hq]))).symm
      bdry_top := fun q hq ↦ r.bdry_left _ fun hm ↦ hq (mem_rectRegion.mpr (by
        have h' : ((l : ℤ) - 1 - q.1.2 - 1, (h : ℤ) - 1 - q.1.1) ∈ rectRegion l h := hm
        rw [mem_rectRegion] at h'; omega))
      bdry_bottom := fun q hq ↦ r.bdry_right _ fun hm ↦ hq (mem_rectRegion.mpr (by
        have h' : ((l : ℤ) - 1 - q.1.2 + 1, (h : ℤ) - 1 - q.1.1) ∈ rectRegion l h := hm
        rw [mem_rectRegion] at h'; omega)) }
  invFun r :=
    { tile := fun p ↦ WangTile.transpose (r.tile (rectTransposeCoord l h p))
      match_right := fun p q hq ↦ (r.match_top _ _ (Prod.ext
        (by change (h : ℤ) - 1 - p.1.2 = h - 1 - q.1.2; rw [hq])
        (by change (l : ℤ) - 1 - p.1.1 = l - 1 - q.1.1 + 1; rw [hq]; dsimp; ring))).symm
      bdry_left := fun p hp ↦ r.bdry_top _ fun hm ↦ hp (mem_rectRegion.mpr (by
        have h' : ((h : ℤ) - 1 - p.1.2, (l : ℤ) - 1 - p.1.1 + 1) ∈ rectRegion h l := hm
        rw [mem_rectRegion] at h'; omega))
      bdry_right := fun p hp ↦ r.bdry_bottom _ fun hm ↦ hp (mem_rectRegion.mpr (by
        have h' : ((h : ℤ) - 1 - p.1.2, (l : ℤ) - 1 - p.1.1 - 1) ∈ rectRegion h l := hm
        rw [mem_rectRegion] at h'; omega))
      match_vert := fun p q hq ↦ by
        have hp := mem_rectRegion.mp p.2; rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
        exact (r.match_horiz _ _ (Prod.ext (reflect_mod_succ hp.2.1 hp.2.2 hq2).symm
          (by change (l : ℤ) - 1 - p.1.1 = l - 1 - q.1.1; rw [hq1]))).symm }
  left_inv r := HorizCylinderWangTiling.ext <| funext fun _ ↦ by
    dsimp only; rw [Equiv.symm_apply_apply, WangTile.transpose_transpose]
  right_inv r := VertCylinderWangTiling.ext <| funext fun _ ↦ by
    dsimp only; rw [Equiv.apply_symm_apply, WangTile.transpose_transpose]

/-- Transpose duality of horizontally and vertically oriented cylinder enumeration. -/
theorem horizCylinderWangSum_transpose {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (T : WangTileSet Θ S K) :
    horizCylinderWangSum l h sharpΘ T =
      vertCylinderWangSum h l sharpΘ (T ∘ WangTile.transpose) := by
  rw [horizCylinderWangSum_def, vertCylinderWangSum_def,
    ← (horizCylinderTransposeEquiv Θ S l h sharpΘ).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [HorizCylinderWangTiling.weight_def, VertCylinderWangTiling.weight_def,
    ← (rectTransposeCoord l h).prod_comp]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [horizCylinderTransposeEquiv]

/-! #### Method 1: Seam-Column Helicoid Reduction for Vertically Oriented Cylinders -/

/-- Seam-offset `K`-Wang tile set `∑_{α, β ∈ Θ} wtile(α, α, β, β)`. -/
noncomputable def cylSeamTileSet {Θ K : Type*} [Zero K] [One K] : WangTileSet Θ Θ K :=
  fun t ↦ by classical exact if t.left = t.top ∧ t.bottom = t.right then 1 else 0
lemma cylSeamTileSet_def {Θ K : Type*} [Zero K] [One K] [DecidableEq Θ] (t : WangTile Θ Θ) :
    cylSeamTileSet t = if t.left = t.top ∧ t.bottom = t.right then (1 : K) else 0 := by
  unfold cylSeamTileSet; congr
/-- Layer-`r` seam tile set: restricts `left = sharpΘ ∧ top = sharpΘ` on layer `0`. -/
noncomputable def cylLayerSeamTileSet {Θ K : Type*} [Zero K] [One K] (sharpΘ : Θ) (r : ℕ) :
    WangTileSet Θ Θ K :=
  if r = 0 then
    fun t ↦ by classical exact if t.left = sharpΘ ∧ t.top = sharpΘ then cylSeamTileSet t else 0
  else cylSeamTileSet
/-- Closing `(h + 1)`-st seam tile set restricting `bottom = sharpΘ ∧ right = sharpΘ`. -/
noncomputable def cylFinalSeamTileSet {Θ K : Type*} [Zero K] [One K] (sharpΘ : Θ) :
    WangTileSet Θ Θ K :=
  fun t ↦ by classical exact if t.bottom = sharpΘ ∧ t.right = sharpΘ then cylSeamTileSet t else 0

/-- Heterogeneous-seam helicoid frontier state tensor `(α, s₀, w) ↦ K` over `Θ × S₀ × S^l`. -/
abbrev SeamHelicoidState (Θ S₀ S : Type*) (l : ℕ) (K : Type*) : Type _ :=
  (Θ × S₀ × (Fin l → S)) → K
/-- Initial basis state concentrated at `(sharpΘ, sharpS₀, const sharpS)`. -/
noncomputable def seamHelicoidInitialState {Θ S₀ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    (sharpΘ : Θ) (sharpS₀ : S₀) (sharpS : S) : SeamHelicoidState Θ S₀ S l K :=
  fun s ↦ by classical exact if s = (sharpΘ, sharpS₀, fun _ ↦ sharpS) then 1 else 0
@[simp, grind =] lemma seamHelicoidInitialState_self {Θ S₀ S : Type*} {l : ℕ} {K : Type*}
    [Zero K] [One K] (sharpΘ : Θ) (sharpS₀ : S₀) (sharpS : S) :
    seamHelicoidInitialState (l := l) (K := K) sharpΘ sharpS₀ sharpS
      (sharpΘ, sharpS₀, fun _ ↦ sharpS) = 1 := by simp [seamHelicoidInitialState]
lemma seamHelicoidInitialState_of_ne {Θ S₀ S : Type*} {l : ℕ} {K : Type*} [Zero K] [One K]
    {sharpΘ : Θ} {sharpS₀ : S₀} {sharpS : S} {s : Θ × S₀ × (Fin l → S)}
    (hs : s ≠ (sharpΘ, sharpS₀, fun _ ↦ sharpS)) :
    seamHelicoidInitialState (K := K) sharpΘ sharpS₀ sharpS s = 0 := by
  simp [seamHelicoidInitialState, hs]

/-- Single seam-column contraction step preserving `Fin l → S`. -/
def seamStep {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S₀] [CommSemiring K] {l : ℕ}
    (W : SeamHelicoidState Θ S₀ S l K) (T_seam : WangTileSet Θ S₀ K) :
    SeamHelicoidState Θ S₀ S l K :=
  fun s ↦ ∑ α : Θ, ∑ s₀ : S₀, W (α, s₀, s.2.2) * T_seam ⟨α, s₀, s.2.1, s.1⟩
lemma seamStep_def {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S₀] [CommSemiring K] {l : ℕ}
    (W : SeamHelicoidState Θ S₀ S l K) (T_seam : WangTileSet Θ S₀ K) :
    seamStep W T_seam =
      fun s ↦ ∑ α : Θ, ∑ s₀ : S₀, W (α, s₀, s.2.2) * T_seam ⟨α, s₀, s.2.1, s.1⟩ := by rfl
@[simp, grind =] lemma seamStep_apply {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S₀]
    [CommSemiring K] {l : ℕ} (W : SeamHelicoidState Θ S₀ S l K) (T_seam : WangTileSet Θ S₀ K)
    (β : Θ) (s₀' : S₀) (w : Fin l → S) :
    seamStep W T_seam (β, s₀', w) =
      ∑ α : Θ, ∑ s₀ : S₀, W (α, s₀, w) * T_seam ⟨α, s₀, s₀', β⟩ := by rfl

/-- Single data-cell contraction step (`1 ≤ l`) rotating `Fin l → S` while preserving `S₀`. -/
def seamCellStep {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ}
    (hl : 1 ≤ l) (W : SeamHelicoidState Θ S₀ S l K) (T_cell : WangTileSet Θ S K) :
    SeamHelicoidState Θ S₀ S l K :=
  fun s ↦ ∑ α₁ : Θ, ∑ a₁ : S,
    W (α₁, s.2.1, fun i ↦ if i.1 = 0 then a₁ else s.2.2 ⟨i.1 - 1, by omega⟩) *
      T_cell ⟨α₁, a₁, s.2.2 ⟨l - 1, by omega⟩, s.1⟩
@[simp, grind =] lemma seamCellStep_succ_eq_helicoidStep {Θ S₀ S K : Type*}
    [Fintype Θ] [Fintype S] [CommSemiring K] {m : ℕ} (hm : 1 ≤ m + 1)
    (W : SeamHelicoidState Θ S₀ S (m + 1) K) (T_cell : WangTileSet Θ S K)
    (α₂ : Θ) (s₀ : S₀) (w : Fin (m + 1) → S) :
    seamCellStep hm W T_cell (α₂, s₀, w) =
      helicoidStep (fun p ↦ W (p.1, s₀, p.2)) T_cell (α₂, w) := by
  rw [helicoidStep_apply]; dsimp [seamCellStep]
  refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [show (fun i : Fin (m + 1) ↦ if i.1 = 0 then a₁ else w ⟨i.1 - 1, by omega⟩) =
    Fin.cons a₁ (Fin.init w) by ext i; cases i using Fin.cases <;> rfl]; rfl

/-- Folds `seamCellStep` across an `n`-cell schedule while preserving `S₀`. -/
def seamCellFold {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K] {l : ℕ} (hl : 1 ≤ l) :
    {n : ℕ} → SeamHelicoidState Θ S₀ S l K → (Fin n → WangTileSet Θ S K) →
      SeamHelicoidState Θ S₀ S l K
  | 0, W, _ => W
  | _ + 1, W, Ts => seamCellStep hl (seamCellFold hl W (Fin.init Ts)) (Ts (Fin.last _))

private lemma seamCellFold_succ_eq_helicoidFold {Θ S₀ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {m n : ℕ} (hm : 1 ≤ m + 1)
    (W : SeamHelicoidState Θ S₀ S (m + 1) K) (Ts : Fin n → WangTileSet Θ S K)
    (α : Θ) (s₀ : S₀) (w : Fin (m + 1) → S) :
    seamCellFold hm W Ts (α, s₀, w) = helicoidFold (fun p ↦ W (p.1, s₀, p.2)) Ts (α, w) := by
  induction n generalizing α w with
  | zero => rfl
  | succ n ih =>
    change seamCellStep hm (seamCellFold hm W (Fin.init Ts)) (Ts (Fin.last n)) (α, s₀, w) = _
    rw [seamCellStep_succ_eq_helicoidStep, helicoidFold_succ,
      show (fun p : Θ × (Fin (m + 1) → S) ↦ seamCellFold hm W (Fin.init Ts) (p.1, s₀, p.2)) =
        helicoidFold (fun p ↦ W (p.1, s₀, p.2)) (Fin.init Ts) by
          ext ⟨α', w'⟩; exact ih (Fin.init Ts) α' w']

/-- One layer step for a vertically oriented width-`l` cylinder (`seamStep` + `l`
`seamCellStep`s). -/
noncomputable def vertCylLayerStep {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {l : ℕ} (hl : 1 ≤ l) (sharpΘ : Θ) (r : ℕ) (rowTs : Fin l → WangTileSet Θ S K)
    (W : SeamHelicoidState Θ Θ S l K) : SeamHelicoidState Θ Θ S l K :=
  seamCellFold hl (seamStep W (cylLayerSeamTileSet sharpΘ r)) rowTs
/-- Folds `vertCylLayerStep` across `n` cylinder layers `0, ..., n - 1`. -/
noncomputable def vertCylLayersFold {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {l : ℕ} (hl : 1 ≤ l) (sharpΘ : Θ) :
    {n : ℕ} → SeamHelicoidState Θ Θ S l K → (Fin n → Fin l → WangTileSet Θ S K) →
      SeamHelicoidState Θ Θ S l K
  | 0, W, _ => W
  | r + 1, W, rows =>
      vertCylLayerStep hl sharpΘ r (rows (Fin.last r))
        (vertCylLayersFold hl sharpΘ W (Fin.init rows))
/-- Extracts row `r` (`y = h - 1 - r`, `x = 0, ..., l - 1`) of `Ts`. -/
def vertCylRowTileSets {Θ S K : Type*} (l h : ℕ) (Ts : rectRegion l h → WangTileSet Θ S K)
    (r : Fin h) (c : Fin l) : WangTileSet Θ S K := Ts (rowColCoordEquiv l h (r, c))
/-- Full Method 1 contraction state for a vertically oriented `l × h` cylinder. -/
noncomputable def vertCylContractionPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (hl : 1 ≤ l) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion l h → WangTileSet Θ S K) : SeamHelicoidState Θ Θ S l K :=
  seamStep (vertCylLayersFold hl sharpΘ (seamHelicoidInitialState sharpΘ sharpΘ sharpS)
    (vertCylRowTileSets l h Ts)) (cylFinalSeamTileSet sharpΘ)
/-- Uniform-tile-set Method 1 contraction state on `SeamHelicoidState Θ Θ S l K`. -/
noncomputable def vertCylContraction {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (hl : 1 ≤ l) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    SeamHelicoidState Θ Θ S l K := vertCylContractionPos l h hl sharpΘ sharpS (fun _ ↦ T)
/-- Exact frontier state-tensor cardinality `θ^2 * σ^l` for Method 1 on width `l`. -/
theorem card_vertCylSeamFrontier (Θ S : Type*) [Fintype Θ] [Fintype S] (l : ℕ) :
    Fintype.card (Θ × Θ × (Fin l → S)) = (Fintype.card Θ) ^ 2 * (Fintype.card S) ^ l := by
  simp [Fintype.card_prod, Fintype.card_fin, sq, mul_assoc]

private def IsPeriodicRow {Θ S : Type*} {m : ℕ} (wTop wBot : Fin (m + 1) → S)
    (row : Fin (m + 1) → WangTile Θ S) : Prop :=
  (∀ c : Fin (m + 1),
    (row c).right = (row ⟨(c.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).left) ∧
  (∀ c : Fin (m + 1), (row c).top = wTop c) ∧ (∀ c : Fin (m + 1), (row c).bottom = wBot c)

private lemma helicoidTiling_heq {Θ S : Type*} {l n : ℕ} {α₁ α₂ : Θ} {wTop wBot : Fin (l + 1) → S}
    (hα : α₁ = α₂) (t₁ : HelicoidTiling Θ S l n (α₁, wTop) (α₁, wBot))
    (t₂ : HelicoidTiling Θ S l n (α₂, wTop) (α₂, wBot)) (hc : t₁.cells = t₂.cells) :
    HEq t₁ t₂ := by
  subst hα; exact heq_of_eq (HelicoidTiling.ext hc)

private def periodicRowEquiv {Θ S : Type*} {m : ℕ} (wTop wBot : Fin (m + 1) → S) :
    { row : Fin (m + 1) → WangTile Θ S // IsPeriodicRow wTop wBot row } ≃
      Σ γ : Θ, HelicoidTiling Θ S m (m + 1) (γ, wTop) (γ, wBot) where
  toFun s :=
    ⟨(s.1 0).left,
     { cells := s.1
       horiz_seam :=
         { zero_eq := fun h ↦ absurd h (Nat.succ_ne_zero m)
           cons_zero_eq := fun k hk ↦ by rw [show k = 0 from Fin.ext hk]
           prod_eq_cons := fun k k' hkk' ↦ by
             have hp := s.2.1 k
             rwa [show (⟨(k.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
               k' from Fin.ext (by dsimp; rw [← hkk', Nat.mod_eq_of_lt k'.2])] at hp
           prod_last_eq := fun k hk ↦ by
             have hp := s.2.1 k
             rwa [show (⟨(k.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
               0 from Fin.ext (by dsimp; rw [hk, Nat.mod_self])] at hp }
       vert_seam :=
         { cons_eq_top := fun i k hik ↦ by rw [show k = i from Fin.ext hik]; exact s.2.2.1 i
           bot_eq_top := fun i _ _ ↦ by have := i.2; omega
           prod_eq_cons := fun _ k' _ ↦ by have := k'.2; omega
           bot_eq_prod := fun k j _ ↦ by
             rw [show k = j from Fin.ext (by omega)]; exact (s.2.2.2 j).symm } }⟩
  invFun p := ⟨p.2.cells, ⟨fun c ↦ by
    by_cases hlt : c.1 + 1 < m + 1
    · rw [show (⟨(c.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨c.1 + 1, hlt⟩
        from Fin.ext (Nat.mod_eq_of_lt hlt)]; exact p.2.horiz_seam.prod_eq_cons c ⟨c.1 + 1, hlt⟩ rfl
    · have hc : c.1 + 1 = m + 1 := by have := c.2; omega
      rw [show (⟨(c.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0
        from Fin.ext (by dsimp; rw [hc, Nat.mod_self]), p.2.horiz_seam.prod_last_eq c hc,
        p.2.horiz_seam.cons_zero_eq 0 rfl],
    fun c ↦ p.2.vert_seam.cons_eq_top c c rfl,
    fun c ↦ (p.2.vert_seam.bot_eq_prod c c (by omega)).symm⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨_, t⟩ ↦
    let hγ := t.horiz_seam.cons_zero_eq 0 rfl
    Sigma.ext hγ (helicoidTiling_heq hγ _ t rfl)

private def IsCylStrip {Θ S : Type*} {m : ℕ} :
    {n : ℕ} → (Fin (m + 1) → S) → (Fin (m + 1) → S) →
      (Fin n → Fin (m + 1) → WangTile Θ S) → Prop
  | 0, wTop, wBot, _ => wBot = wTop
  | n + 1, wTop, wBot, g => ∃ wMid, IsCylStrip wTop wMid (Fin.init g) ∧
      IsPeriodicRow wMid wBot (g (Fin.last n))

private lemma cylStrip_step_sum {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    {m n : ℕ} (hm : 1 ≤ m + 1) (sharpΘ : Θ) (sharpS : S)
    (rows : Fin n → Fin (m + 1) → WangTileSet Θ S K) (wBot : Fin (m + 1) → S)
    {inst : DecidablePred (IsCylStrip (Θ := Θ) (fun _ ↦ sharpS) wBot)} :
    (∑ γ : Θ, vertCylLayersFold hm sharpΘ
        (seamHelicoidInitialState sharpΘ sharpΘ sharpS) rows (γ, γ, wBot)) =
      ∑ g : Fin n → Fin (m + 1) → WangTile Θ S,
        @ite K (IsCylStrip (fun _ ↦ sharpS) wBot g) (inst g)
          (∏ r : Fin n, ∏ c : Fin (m + 1), rows r c (g r c)) 0 := by
  classical
  obtain rfl : inst = fun _ ↦ Classical.propDecidable _ := funext fun _ ↦ Subsingleton.elim _ _
  induction n generalizing wBot with
  | zero =>
    dsimp [vertCylLayersFold, IsCylStrip]; conv_rhs => rw [Fintype.sum_unique]
    by_cases hw : wBot = (fun _ ↦ sharpS)
    · subst hw; rw [Finset.sum_eq_single sharpΘ
        (fun γ _ hne ↦ seamHelicoidInitialState_of_ne fun hc ↦ hne (Prod.mk.inj hc).1)
        (fun h ↦ absurd (Finset.mem_univ _) h), seamHelicoidInitialState_self]; simp
    · simp only [hw, ↓reduceIte]
      exact Finset.sum_eq_zero fun γ _ ↦ seamHelicoidInitialState_of_ne (K := K)
        (sharpΘ := sharpΘ) (sharpS₀ := sharpΘ) fun hc ↦
          hw (Prod.mk.inj (Prod.mk.inj hc).2).2
  | succ n ih =>
    let Wprev := vertCylLayersFold hm sharpΘ (seamHelicoidInitialState sharpΘ sharpΘ sharpS)
      (Fin.init rows)
    change (∑ γ : Θ, vertCylLayerStep hm sharpΘ n (rows (Fin.last n)) Wprev (γ, γ, wBot)) = _
    have hseam : ∀ (β s₀ : Θ) (w : Fin (m + 1) → S),
        seamStep Wprev (cylLayerSeamTileSet sharpΘ n) (β, s₀, w) =
          if s₀ = β then ∑ δ : Θ, Wprev (δ, δ, w) else 0 := fun β s₀ w ↦ by
      rw [seamStep_apply]
      have hterm : ∀ α τ : Θ, Wprev (α, τ, w) * cylLayerSeamTileSet sharpΘ n ⟨α, τ, s₀, β⟩ =
          if α = τ ∧ s₀ = β then Wprev (α, τ, w) else 0 := fun α τ ↦ by
        by_cases hn0 : n = 0
        · subst hn0; dsimp [Wprev, vertCylLayersFold, cylLayerSeamTileSet]
          by_cases hα : α = sharpΘ ∧ τ = sharpΘ
          · rcases hα with ⟨rfl, rfl⟩; simp [cylSeamTileSet]
          · simp [seamHelicoidInitialState_of_ne (K := K) fun hc ↦
              hα ⟨(Prod.mk.inj hc).1, (Prod.mk.inj (Prod.mk.inj hc).2).1⟩]
        · simp only [cylLayerSeamTileSet, hn0, ↓reduceIte, cylSeamTileSet_def]; split_ifs <;> simp
      simp_rw [hterm]
      by_cases hsβ : s₀ = β
      · subst hsβ; simp only [and_true, ↓reduceIte]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · simp [hsβ]
    simp_rw [vertCylLayerStep, seamCellFold_succ_eq_helicoidFold, helicoidFold_eq_sum_topState,
      Fintype.sum_prod_type, hseam]
    have hcollapse : ∀ γ : Θ, (∑ αIn : Θ, ∑ wMid : Fin (m + 1) → S,
        (if γ = αIn then ∑ δ : Θ, Wprev (δ, δ, wMid) else 0) *
          ∑ t : HelicoidTiling Θ S m (m + 1) (αIn, wMid) (γ, wBot), t.weight (rows (Fin.last n))) =
        ∑ wMid, (∑ δ, Wprev (δ, δ, wMid)) *
          ∑ t : HelicoidTiling Θ S m (m + 1) (γ, wMid) (γ, wBot), t.weight (rows (Fin.last n)) :=
      fun γ ↦ by rw [Finset.sum_eq_single γ (fun _ _ hne ↦ by simp [hne.symm])
                   (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    simp_rw [hcollapse]; rw [Finset.sum_comm]
    have hrow : ∀ wMid : Fin (m + 1) → S,
        (∑ γ : Θ, ∑ t : HelicoidTiling Θ S m (m + 1) (γ, wMid) (γ, wBot),
          t.weight (rows (Fin.last n))) = ∑ row : Fin (m + 1) → WangTile Θ S,
            if IsPeriodicRow wMid wBot row then ∏ c, rows (Fin.last n) c (row c) else 0 :=
      fun wMid ↦ by
        rw [← Fintype.sum_sigma (f := fun p : Σ γ : Θ, HelicoidTiling Θ S m (m + 1) (γ, wMid)
          (γ, wBot) ↦ p.2.weight (rows (Fin.last n))),
          ← sum_equiv_subtype_ite (periodicRowEquiv (Θ := Θ) wMid wBot).symm]; rfl
    dsimp only [Wprev]; simp_rw [← Finset.mul_sum, hrow, ih (Fin.init rows), Finset.sum_mul]
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    let snocE : ((Fin n → Fin (m + 1) → WangTile Θ S) × (Fin (m + 1) → WangTile Θ S)) ≃
        (Fin (n + 1) → Fin (m + 1) → WangTile Θ S) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun g ↦ (Fin.init g, g (Fin.last n)),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := Fin.snoc_init_self }
    symm; rw [← snocE.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    simp only [snocE, Equiv.coe_fn_mk, IsCylStrip, Fin.init_snoc, Fin.snoc_last]
    have hex : (∃ wMid, IsCylStrip (fun _ ↦ sharpS) wMid g₀ ∧ IsPeriodicRow wMid wBot row) ↔
        IsCylStrip (fun _ ↦ sharpS) (fun c ↦ (row c).top) g₀ ∧
          IsPeriodicRow (fun c ↦ (row c).top) wBot row :=
      ⟨fun ⟨_, h1, h2⟩ ↦ by cases (funext h2.2.1).symm; exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨_, h1, h2⟩⟩
    rw [Finset.sum_eq_single (fun c ↦ (row c).top) (fun wMid _ hne ↦ by
      have hnot : ¬ IsPeriodicRow wMid wBot row := fun hp ↦ hne (funext hp.2.1).symm; simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hv : IsCylStrip (fun _ ↦ sharpS) (fun c ↦ (row c).top) g₀ ∧
        IsPeriodicRow (fun c ↦ (row c).top) wBot row
    · simp only [hex.mpr hv, hv.1, hv.2, ↓reduceIte]
      rw [Fin.prod_univ_castSucc]; simp [Fin.init_def]
    · simp only [show ¬ ∃ wMid, IsCylStrip (fun _ ↦ sharpS) wMid g₀ ∧ IsPeriodicRow wMid wBot row
        from fun h ↦ hv (hex.mp h), ↓reduceIte]; split_ifs <;> simp_all

private lemma strip_iff_all_rows {Θ S : Type*} {m : ℕ} :
    ∀ {n : ℕ} {wTop wBot : Fin (m + 1) → S} {g : Fin n → Fin (m + 1) → WangTile Θ S},
      IsCylStrip wTop wBot g ↔ (n = 0 → wBot = wTop) ∧
        (∀ r : Fin n, ∀ c : Fin (m + 1),
          (g r c).right = (g r ⟨(c.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).left) ∧
        (∀ r : Fin n, r.1 = 0 → ∀ c : Fin (m + 1), (g r c).top = wTop c) ∧
        (∀ r r' : Fin n, r'.1 = r.1 + 1 → ∀ c : Fin (m + 1), (g r c).bottom = (g r' c).top) ∧
        (∀ r : Fin n, r.1 + 1 = n → ∀ c : Fin (m + 1), (g r c).bottom = wBot c)
  | 0, _, _, _ => by simp [IsCylStrip]
  | n + 1, wTop, wBot, g => by
      dsimp [IsCylStrip]; constructor
      · rintro ⟨wMid, hinit, hper⟩; rw [strip_iff_all_rows] at hinit
        rcases hinit with ⟨hz, h1, h2, h3, h4⟩
        refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero n),
          fun r ↦ Fin.lastCases hper.1 (fun r₀ ↦ h1 r₀) r, ?_, ?_, ?_⟩
        · intro r hr c; refine Fin.lastCases (fun hl ↦ ?_) (fun r₀ hr₀ ↦ h2 r₀ hr₀ c) r hr
          simp only [Fin.val_last] at hl; subst hl; rw [hper.2.1 c, hz rfl]
        · intro r r' hrr' c; refine Fin.lastCases (fun hl ↦ ?_) (fun r₀ hr₀ ↦ ?_) r hrr'
          · have := r'.2; simp only [Fin.val_last] at hl; omega
          · refine Fin.lastCases (fun hl' ↦ ?_) (fun r₀' hstep ↦ ?_) r' hr₀
            · rw [hper.2.1 c]
              exact h4 r₀ (by simp [Fin.val_last, Fin.val_castSucc] at hl'; omega) c
            · exact h3 r₀ r₀' (by simpa [Fin.val_castSucc] using hstep) c
        · intro r hr c
          rw [show r = Fin.last n from Fin.ext (by simp [Fin.val_last]; omega)]; exact hper.2.2 c
      · rintro ⟨_, h1, h2, h3, h4⟩
        refine ⟨fun c ↦ (g (Fin.last n) c).top, strip_iff_all_rows.mpr
          ⟨fun hn ↦ by subst hn; funext c; exact h2 (Fin.last 0) rfl c,
           fun r₀ c ↦ h1 r₀.castSucc c, fun r₀ hr₀ c ↦ h2 r₀.castSucc hr₀ c,
           fun r₀ r₀' hstep c ↦ h3 r₀.castSucc r₀'.castSucc hstep c,
           fun r₀ hr₀ c ↦ h3 r₀.castSucc (Fin.last n)
             (by simp [Fin.val_last, Fin.val_castSucc]; omega) c⟩,
          ⟨h1 (Fin.last n), fun _ ↦ rfl, h4 (Fin.last n) (by simp [Fin.val_last])⟩⟩

private def vertCylEquivStrip {Θ S : Type*} (m h : ℕ) (sharpS : S) :
    VertCylinderWangTiling Θ S (m + 1) h sharpS ≃
      { g : Fin h → Fin (m + 1) → WangTile Θ S //
        IsCylStrip (fun _ ↦ sharpS) (fun _ ↦ sharpS) g } where
  toFun t := ⟨fun r c ↦ t.tile (rowColCoordEquiv (m + 1) h (r, c)), strip_iff_all_rows.mpr
    ⟨fun _ ↦ rfl,
     fun _ _ ↦ t.match_horiz _ _ (Prod.ext (by dsimp [rowColCoordEquiv]) rfl),
     fun _ hr _ ↦ t.bdry_top _ (by simp only [rowColCoordEquiv, Equiv.coe_fn_mk, hr, Nat.cast_zero,
       sub_zero, sub_add_cancel, mem_rectRegion]; omega),
     fun r r' hrr' c ↦ (t.match_top (rowColCoordEquiv (m + 1) h (r', c))
       (rowColCoordEquiv (m + 1) h (r, c)) (Prod.ext rfl (by
         dsimp [rowColCoordEquiv]; rw [hrr', Nat.cast_add, Nat.cast_one]; ring))).symm,
     fun r hr _ ↦ t.bdry_bottom _ (by
       have : ((r.1 : ℤ) + 1) = (h : ℤ) := by exact_mod_cast hr
       simp only [rowColCoordEquiv, Equiv.coe_fn_mk, mem_rectRegion]; omega)⟩⟩
  invFun s :=
    { tile := fun p ↦ let rc := (rowColCoordEquiv (m + 1) h).symm p; s.1 rc.1 rc.2
      match_horiz := fun ⟨⟨px, py⟩, hpm⟩ ⟨⟨qx, qy⟩, hqm⟩ hq ↦ by
        have hall := strip_iff_all_rows.mp s.2
        have hp := mem_rectRegion.mp hpm; have hq' := mem_rectRegion.mp hqm
        rcases Prod.mk.inj hq with ⟨hq1, hq2⟩; dsimp only at hp hq' hq1 hq2
        dsimp [rowColCoordEquiv]
        rw [show (⟨h - 1 - qy.toNat, by omega⟩ : Fin h) = ⟨h - 1 - py.toNat, by omega⟩
            from Fin.ext (by dsimp; rw [hq2]),
          show (⟨qx.toNat, by omega⟩ : Fin (m + 1)) =
            ⟨(px.toNat + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
            from Fin.ext (by dsimp; rw [hq1, show px + 1 = ((px.toNat + 1 : ℕ) : ℤ) by omega,
              ← Int.natCast_emod, Int.toNat_natCast])]
        exact hall.2.1 _ _
      match_top := fun ⟨⟨px, py⟩, hpm⟩ ⟨⟨qx, qy⟩, hqm⟩ hq ↦ by
        have hall := strip_iff_all_rows.mp s.2
        have hp := mem_rectRegion.mp hpm; have hq' := mem_rectRegion.mp hqm
        rcases Prod.mk.inj hq with ⟨hq1, hq2⟩; dsimp only at hp hq' hq1 hq2
        dsimp [rowColCoordEquiv]
        rw [show (⟨qx.toNat, by omega⟩ : Fin (m + 1)) = ⟨px.toNat, by omega⟩
          from Fin.ext (by dsimp; rw [hq1])]
        exact (hall.2.2.2.1 ⟨h - 1 - qy.toNat, by omega⟩ ⟨h - 1 - py.toNat, by omega⟩
          (by dsimp; omega) _).symm
      bdry_top := fun p hout ↦ by
        have hall := strip_iff_all_rows.mp s.2; have hp := mem_rectRegion.mp p.2
        have : p.1.2 = (h : ℤ) - 1 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
        exact hall.2.2.1 _ (by dsimp [rowColCoordEquiv]; omega) _
      bdry_bottom := fun p hout ↦ by
        have hall := strip_iff_all_rows.mp s.2; have hp := mem_rectRegion.mp p.2
        have : p.1.2 = 0 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
        exact hall.2.2.2.2 _ (by dsimp [rowColCoordEquiv]; omega) _ }
  left_inv t := VertCylinderWangTiling.ext <| funext fun p ↦ by
    dsimp only; congr 1; exact (rowColCoordEquiv (m + 1) h).apply_symm_apply p
  right_inv s := Subtype.ext <| funext fun r ↦ funext fun c ↦ by
    dsimp only; rw [Equiv.symm_apply_apply]

/-- **Method 1 Enumeration Theorem (position-dependent)** (`1 ≤ l`). -/
theorem vertCylContractionPos_eq_vertCylinderWangSumPos {Θ S K : Type*}
    [Fintype Θ] [Fintype S] [CommSemiring K] (l h : ℕ) (hl : 1 ≤ l)
    (sharpΘ : Θ) (sharpS : S) (Ts : rectRegion l h → WangTileSet Θ S K) :
    vertCylContractionPos l h hl sharpΘ sharpS Ts (sharpΘ, sharpΘ, fun _ ↦ sharpS) =
      vertCylinderWangSumPos l h sharpS Ts := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
  dsimp [vertCylContractionPos]; rw [seamStep_apply]
  let Wf := vertCylLayersFold hl sharpΘ (seamHelicoidInitialState sharpΘ sharpΘ sharpS)
    (vertCylRowTileSets (m + 1) h Ts)
  have hfinal : ∀ α τ : Θ,
      Wf (α, τ, fun _ ↦ sharpS) * cylFinalSeamTileSet sharpΘ ⟨α, τ, sharpΘ, sharpΘ⟩ =
        if α = τ then Wf (α, τ, fun _ ↦ sharpS) else 0 := fun α τ ↦ by
    by_cases h : α = τ <;> simp [cylFinalSeamTileSet, cylSeamTileSet, h]
  have hdiag : ∀ α : Θ, (∑ τ : Θ, if α = τ then Wf (α, τ, fun _ ↦ sharpS) else 0) =
      Wf (α, α, fun _ ↦ sharpS) := fun α ↦ by
    rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne.symm])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]; simp
  dsimp only [Wf] at hfinal hdiag ⊢; simp_rw [hfinal, hdiag]
  rw [cylStrip_step_sum, vertCylinderWangSumPos_def,
    ← sum_equiv_subtype_ite (vertCylEquivStrip m h sharpS)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [VertCylinderWangTiling.weightPos_def,
    ← Fintype.prod_prod_type (f := fun q : Fin h × Fin (m + 1) ↦
      vertCylRowTileSets (m + 1) h Ts q.1 q.2 (((vertCylEquivStrip m h sharpS) t).1 q.1 q.2)),
    ← (rowColCoordEquiv (m + 1) h).prod_comp]
  exact Finset.prod_congr rfl fun ⟨_, _⟩ _ ↦ rfl

/-- **Method 1 Enumeration Theorem (uniform tile set)** (`1 ≤ l`). -/
theorem vertCylContraction_eq_vertCylinderWangSum {Θ S K : Type*}
    [Fintype Θ] [Fintype S] [CommSemiring K] (l h : ℕ) (hl : 1 ≤ l)
    (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    vertCylContraction l h hl sharpΘ sharpS T (sharpΘ, sharpΘ, fun _ ↦ sharpS) =
      vertCylinderWangSum l h sharpS T := by
  rw [vertCylContraction, vertCylContractionPos_eq_vertCylinderWangSumPos,
    vertCylinderWangSumPos_const]

/-! #### Method 2: Vertical-Alphabet Doubling (`S × S`) for Horizontally Oriented Cylinders -/

/-- Top-row (`y = h - 1`, `h ≥ 2`) doubled-alphabet tile set over `S × S`. -/
noncomputable def horizCylTopTileSet {Θ S K : Type*} [Zero K] (sharpS : S)
    (T : WangTileSet Θ S K) : WangTileSet Θ (S × S) K := fun t ↦ by classical
  exact if t.top = (sharpS, sharpS) then T ⟨t.left, t.bottom.2, t.bottom.1, t.right⟩ else 0
/-- Interior-row (`0 < y < h - 1`) doubled-alphabet tile set transmitting `top.2 = bottom.2`. -/
noncomputable def horizCylIntTileSet {Θ S K : Type*} [Zero K]
    (T : WangTileSet Θ S K) : WangTileSet Θ (S × S) K := fun t ↦ by classical
  exact if t.top.2 = t.bottom.2 then T ⟨t.left, t.top.1, t.bottom.1, t.right⟩ else 0
/-- Bottom-row (`y = 0`, `h ≥ 2`) doubled-alphabet tile set closing the periodic column. -/
noncomputable def horizCylBotTileSet {Θ S K : Type*} [Zero K] (sharpS : S)
    (T : WangTileSet Θ S K) : WangTileSet Θ (S × S) K := fun t ↦ by classical
  exact if t.bottom = (sharpS, sharpS) then T ⟨t.left, t.top.1, t.top.2, t.right⟩ else 0
/-- Degenerate `h = 1` self-gluing tile set summing `T ⟨left, a, a, right⟩` over `a : S`. -/
noncomputable def horizCylSelfTileSet {Θ S K : Type*} [Fintype S] [AddCommMonoid K]
    (sharpS : S) (T : WangTileSet Θ S K) : WangTileSet Θ (S × S) K := fun t ↦ by classical
  exact if t.top = (sharpS, sharpS) ∧ t.bottom = (sharpS, sharpS) then
    ∑ a : S, T ⟨t.left, a, a, t.right⟩ else 0
/-- Position-dependent Method 2 tile-set substitution on `rectRegion l h` over `S × S`. -/
noncomputable def horizCylRectTileSets {Θ S K : Type*} [Fintype S] [AddCommMonoid K]
    (l h : ℕ) (sharpS : S) (Ts : rectRegion l h → WangTileSet Θ S K)
    (p : rectRegion l h) : WangTileSet Θ (S × S) K :=
  if h = 1 then horizCylSelfTileSet sharpS (Ts p)
  else if p.1.2 = (h : ℤ) - 1 then horizCylTopTileSet sharpS (Ts p)
  else if p.1.2 = 0 then horizCylBotTileSet sharpS (Ts p) else horizCylIntTileSet (Ts p)

private def IsColOpen {V : Type*} {h : ℕ} (sharpV : V) (col : Fin h → V × V) : Prop :=
  (∀ i j : Fin h, j.1 = i.1 + 1 → (col i).1 = (col j).2) ∧
  (∀ i : Fin h, i.1 + 1 = h → (col i).1 = sharpV) ∧ (∀ i : Fin h, i.1 = 0 → (col i).2 = sharpV)
private def IsColPer {S : Type*} (h : ℕ) (hh : 1 ≤ h) (col : Fin h → S × S) : Prop :=
  ∀ i : Fin h, (col i).1 = (col ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩).2
private noncomputable def colDoubledWeight {S K : Type*} [Fintype S] [AddCommMonoid K] {h : ℕ}
    (sharpS : S) (W : Fin h → S → S → K) (i : Fin h) (ab : (S × S) × (S × S)) : K := by
  classical
  exact if h = 1 then
    if ab.1 = (sharpS, sharpS) ∧ ab.2 = (sharpS, sharpS) then ∑ a : S, W i a a else 0
  else if i.1 + 1 = h then if ab.1 = (sharpS, sharpS) then W i ab.2.2 ab.2.1 else 0
  else if i.1 = 0 then if ab.2 = (sharpS, sharpS) then W i ab.1.1 ab.1.2 else 0
  else if ab.1.2 = ab.2.2 then W i ab.1.1 ab.2.1 else 0

private lemma colVertDoubled_eq_colVertPeriodic {S K : Type*} [Fintype S] [CommSemiring K]
    {h : ℕ} (hh : 1 ≤ h) (sharpS : S) (W : Fin h → S → S → K)
    {instL : DecidablePred (IsColOpen (h := h) (sharpS, sharpS))}
    {instR : DecidablePred (IsColPer (S := S) h hh)} :
    (∑ col : Fin h → (S × S) × (S × S), @ite K (IsColOpen (sharpS, sharpS) col) (instL col)
      (∏ i : Fin h, colDoubledWeight sharpS W i (col i)) 0) =
    ∑ col : Fin h → S × S, @ite K (IsColPer h hh col) (instR col)
      (∏ i : Fin h, W i (col i).1 (col i).2) 0 := by
  classical
  obtain rfl : instL = fun _ ↦ Classical.propDecidable _ := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : instR = fun _ ↦ Classical.propDecidable _ := funext fun _ ↦ Subsingleton.elim _ _
  let perEquiv : (Fin h → S) ≃ { col : Fin h → S × S // IsColPer h hh col } :=
    { toFun := fun a ↦
        ⟨fun i ↦ (a i, if hi : i.1 = 0 then a ⟨h - 1, by omega⟩ else a ⟨i.1 - 1, by omega⟩),
         fun i ↦ by
           dsimp; split_ifs with h0
           · have : i.1 + 1 = h := by
               by_contra hne; rw [Nat.mod_eq_of_lt (by have := i.2; omega)] at h0; omega
             exact congrArg a (Fin.ext (by dsimp; omega))
           · have hlt : i.1 + 1 < h := by
               by_contra hge; rw [show i.1 + 1 = h by have := i.2; omega, Nat.mod_self] at h0
               exact h0 rfl
             exact congrArg a (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega))⟩
      invFun := fun s i ↦ (s.1 i).1, left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext <| funext fun i ↦ Prod.ext rfl <| by
        dsimp; by_cases hi0 : i.1 = 0 <;> simp only [hi0]
        · have hs := s.2 ⟨h - 1, by omega⟩
          rwa [show (⟨(h - 1 + 1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = i
            from Fin.ext (by dsimp; rw [Nat.sub_add_cancel hh, Nat.mod_self]; omega)] at hs
        · have hs := s.2 ⟨i.1 - 1, by omega⟩
          rwa [show (⟨(i.1 - 1 + 1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = i
            from Fin.ext (by
              dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])] at hs }
  rw [← sum_equiv_subtype_ite perEquiv, show (∑ a : Fin h → S,
      ∏ i : Fin h, W i ((perEquiv a).1 i).1 ((perEquiv a).1 i).2) =
      ∑ a : Fin h → S, ∏ i : Fin h,
        W i (a i) (if i.1 = 0 then a ⟨h - 1, by omega⟩ else a ⟨i.1 - 1, by omega⟩) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl]
  by_cases hh1 : h = 1
  · subst hh1
    let c₀ : Fin 1 → (S × S) × (S × S) := fun _ ↦ ((sharpS, sharpS), (sharpS, sharpS))
    rw [Finset.sum_eq_single c₀ (fun col _ hne ↦ by
      have hnot : ¬ IsColOpen (sharpS, sharpS) col := fun ho ↦ hne (funext fun i ↦ by
        fin_cases i; exact Prod.ext (ho.2.1 0 rfl) (ho.2.2 0 rfl)); simp [hnot])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    have hc₀ : IsColOpen (sharpS, sharpS) c₀ :=
      ⟨fun _ j _ ↦ by have := j.2; omega, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    simp only [hc₀, ↓reduceIte, Fin.prod_univ_one, colDoubledWeight, c₀, and_self]
    let e1 : S ≃ (Fin 1 → S) :=
      { toFun := fun a _ ↦ a, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← e1.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [e1]
  · obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
    let IsValidD (col : Fin (m + 2) → (S × S) × (S × S)) : Prop :=
      IsColOpen (sharpS, sharpS) col ∧
        ∀ i : Fin (m + 2), i.1 ≠ m + 1 → i.1 ≠ 0 → (col i).1.2 = (col i).2.2
    have hlhs : (∑ col : Fin (m + 2) → (S × S) × (S × S),
        if IsColOpen (sharpS, sharpS) col then
          ∏ i : Fin (m + 2), colDoubledWeight sharpS W i (col i) else 0) =
        ∑ col, if IsValidD col then
          ∏ i : Fin (m + 2), colDoubledWeight sharpS W i (col i) else 0 :=
      Finset.sum_congr rfl fun col _ ↦ by
        by_cases hv : IsValidD col
        · simp [hv, hv.1]
        · by_cases ho : IsColOpen (sharpS, sharpS) col
          · simp only [ho, hv, ↓reduceIte]; dsimp [IsValidD] at hv; push Not at hv
            rcases hv ho with ⟨i, htop, hi0, hne⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by
              have hne1 : m + 2 ≠ 1 := by omega
              simp [colDoubledWeight, hne1, htop, hi0, hne])
          · simp [ho, hv]
    let dEquiv : (Fin (m + 2) → S) ≃
        { col : Fin (m + 2) → (S × S) × (S × S) // IsValidD col } :=
      { toFun := fun a ↦
          ⟨fun i ↦ (if i.1 = m + 1 then (sharpS, sharpS) else (a i, a (Fin.last (m + 1))),
             if hi0 : i.1 = 0 then (sharpS, sharpS)
             else (a ⟨i.1 - 1, by omega⟩, a (Fin.last (m + 1)))),
           ⟨⟨fun i j hij ↦ by
               have h1 : i.1 ≠ m + 1 := by have := j.2; omega
               simp only [h1, show j.1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte]
               exact Prod.ext (congrArg a (Fin.ext (by dsimp; omega))) rfl,
             fun i hi ↦ by simp [show i.1 = m + 1 by omega],
             fun i hi ↦ by simp [hi]⟩,
            fun i htop hi0 ↦ by simp [htop, hi0]⟩⟩
        invFun := fun s k ↦
          if k.1 = m + 1 then (s.1 (Fin.last (m + 1))).2.2 else (s.1 k).1.1
        left_inv := fun a ↦ funext fun k ↦ by
          dsimp; by_cases hk : k.1 = m + 1
          · rw [show k = Fin.last (m + 1) from Fin.ext hk]; simp [Fin.val_last]
          · simp [hk]
        right_inv := fun s ↦ Subtype.ext <| funext fun i ↦ by
          dsimp only [Fin.val_last]; have ho := s.2.1; have hc := s.2.2
          have hcarry : ∀ (d : ℕ) (_ : d < m + 1),
              (s.1 ⟨m - d, by omega⟩).1.2 = (s.1 (Fin.last (m + 1))).2.2 := by
            intro d; induction d with
            | zero =>
              intro _; exact congrArg Prod.snd
                (ho.1 ⟨m, by omega⟩ (Fin.last (m + 1)) (by simp [Fin.val_last]))
            | succ d ihd =>
              intro _
              rw [congrArg Prod.snd
                  (ho.1 ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ (by dsimp; omega)),
                ← hc ⟨m - d, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; exact ihd (by omega)
          have htop_carry : ∀ j : Fin (m + 2), j.1 ≠ m + 1 →
              (s.1 j).1.2 = (s.1 (Fin.last (m + 1))).2.2 := fun j _ ↦ by
            rw [show j = ⟨m - (m - j.1), by omega⟩ from Fin.ext (by have := j.2; dsimp; omega)]
            exact hcarry (m - j.1) (by have := j.2; omega)
          apply Prod.ext
          · by_cases htop : i.1 = m + 1 <;> simp only [htop, ↓reduceIte]
            · exact (ho.2.1 i (by omega)).symm
            · exact Prod.ext rfl (htop_carry i htop).symm
          · by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceDIte]
            · exact (ho.2.2 i hi0).symm
            · have hne_prev : i.1 - 1 ≠ m + 1 := by have := i.2; omega
              simp only [hne_prev, ↓reduceIte]
              rw [← ho.1 ⟨i.1 - 1, by omega⟩ i (by dsimp; omega)]
              exact Prod.ext rfl (htop_carry ⟨i.1 - 1, by omega⟩ hne_prev).symm }
    rw [hlhs, ← sum_equiv_subtype_ite dEquiv]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hne1 : m + 2 ≠ 1 := by omega
    dsimp [dEquiv]; simp only [colDoubledWeight, hne1, Nat.add_right_cancel_iff, ↓reduceIte]
    by_cases htop : i.1 = m + 1
    · obtain rfl : i = Fin.last (m + 1) := Fin.ext htop; simp [Fin.val_last]
    · by_cases hi0 : i.1 = 0 <;> simp [htop, hi0, Fin.last]

private lemma sum_pi_ite_eq_prod_sum {l h : ℕ} {α K : Type*} [Fintype α] [CommSemiring K]
    (P : Fin l → (Fin h → α) → Prop)
    [DecidablePred fun cols : Fin l → Fin h → α ↦ ∀ x, P x (cols x)]
    [∀ x, DecidablePred (P x)] (Fw : Fin l → Fin h → α → K) :
    (∑ cols : Fin l → Fin h → α,
        if ∀ x : Fin l, P x (cols x) then ∏ x, ∏ y, Fw x y (cols x y) else 0) =
      ∏ x : Fin l, ∑ col : Fin h → α, if P x col then ∏ y, Fw x y (col y) else 0 := by
  rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun cols _ ↦ ?_
  by_cases hall : ∀ x : Fin l, P x (cols x)
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; rcases hall with ⟨x, hx⟩
    symm; exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

private lemma sum_vertDoubled_eq_sum_vertPeriodic {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hh : 1 ≤ h) (sharpS : S)
    (H : (rectRegion l h → Θ × Θ) → Prop) (Ts : rectRegion l h → WangTileSet Θ S K)
    {instL : DecidablePred fun f : rectRegion l h → WangTile Θ (S × S) ↦
      H (fun p ↦ ((f p).left, (f p).right)) ∧
      (∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) → (f p).top = (f q).bottom) ∧
      (∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h → (f p).top = (sharpS, sharpS)) ∧
      (∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h →
        (f p).bottom = (sharpS, sharpS))}
    {instR : DecidablePred fun g : rectRegion l h → WangTile Θ S ↦
      H (fun p ↦ ((g p).left, (g p).right)) ∧
      (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) →
        (g p).top = (g q).bottom)} :
    (∑ f : rectRegion l h → WangTile Θ (S × S), @ite K _ (instL f)
      (∏ p : rectRegion l h, horizCylRectTileSets l h sharpS Ts p (f p)) 0) =
    ∑ g : rectRegion l h → WangTile Θ S, @ite K _ (instR g) (∏ p : rectRegion l h, Ts p (g p)) 0 :=
  by
  classical
  obtain rfl : instL = fun _ ↦ Classical.propDecidable _ := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : instR = fun _ ↦ Classical.propDecidable _ := funext fun _ ↦ Subsingleton.elim _ _
  rw [← (splitTileEquiv Θ (S × S) l h).sum_comp, ← (splitTileEquiv Θ S l h).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hz _ ↦ ?_
  have hH_L : ∀ cols : Fin l → Fin h → (S × S) × (S × S),
      (fun p ↦ ((splitTileEquiv Θ (S × S) l h (hz, cols) p).left,
        (splitTileEquiv Θ (S × S) l h (hz, cols) p).right)) = hz := fun _ ↦ rfl
  have hH_R : ∀ cols : Fin l → Fin h → S × S,
      (fun p ↦ ((splitTileEquiv Θ S l h (hz, cols) p).left,
        (splitTileEquiv Θ S l h (hz, cols) p).right)) = hz := fun _ ↦ rfl
  by_cases hH : H hz
  · have hopen_iff : ∀ cols : Fin l → Fin h → (S × S) × (S × S),
        ((∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) →
            (splitTileEquiv Θ (S × S) l h (hz, cols) p).top =
              (splitTileEquiv Θ (S × S) l h (hz, cols) q).bottom) ∧
          (∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h →
            (splitTileEquiv Θ (S × S) l h (hz, cols) p).top = (sharpS, sharpS)) ∧
          (∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h →
            (splitTileEquiv Θ (S × S) l h (hz, cols) p).bottom = (sharpS, sharpS))) ↔
        ∀ x : Fin l, IsColOpen (sharpS, sharpS) (cols x) := fun cols ↦
      ⟨fun ⟨hm, htop, hbot⟩ x ↦
        ⟨fun i j hij ↦ by
           simpa [splitTileEquiv] using hm (gridCoordEquiv l h (x, i)) (gridCoordEquiv l h (x, j))
             (Prod.ext rfl (by dsimp [gridCoordEquiv]; rw [hij, Nat.cast_add, Nat.cast_one])),
         fun i hi ↦ by
           have : (i.1 : ℤ) + 1 = (h : ℤ) := by exact_mod_cast hi
           simpa [splitTileEquiv] using htop (gridCoordEquiv l h (x, i))
             (by dsimp [gridCoordEquiv]; rw [mem_rectRegion]; omega),
         fun i hi ↦ by
           simpa [splitTileEquiv] using hbot (gridCoordEquiv l h (x, i))
             (by dsimp [gridCoordEquiv]; rw [mem_rectRegion]; omega)⟩,
       fun hx ↦
        ⟨fun ⟨⟨px, py⟩, hpm⟩ ⟨⟨qx, qy⟩, hqm⟩ hq ↦ by
           have hp := mem_rectRegion.mp hpm; have hq' := mem_rectRegion.mp hqm
           rcases Prod.mk.inj hq with ⟨hq1, hq2⟩; dsimp only at hp hq' hq1 hq2
           simp only [splitTileEquiv, gridCoordEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           rw [show (⟨qx.toNat, by omega⟩ : Fin l) = ⟨px.toNat, by omega⟩
             from Fin.ext (by dsimp; rw [hq1])]
           exact (hx _).1 ⟨py.toNat, by omega⟩ ⟨qy.toNat, by omega⟩ (by dsimp; omega),
         fun ⟨⟨px, py⟩, hpm⟩ hout ↦ by
           have hp := mem_rectRegion.mp hpm
           have : py = (h : ℤ) - 1 := by
             by_contra hne; exact hout (mem_rectRegion.mpr (by dsimp at hp ⊢; omega))
           exact (hx _).2.1 ⟨py.toNat, by omega⟩ (by dsimp at hp ⊢; omega),
         fun ⟨⟨px, py⟩, hpm⟩ hout ↦ by
           have hp := mem_rectRegion.mp hpm
           have : py = 0 := by
             by_contra hne; exact hout (mem_rectRegion.mpr (by dsimp at hp ⊢; omega))
           exact (hx _).2.2 ⟨py.toNat, by omega⟩ (by dsimp at hp ⊢; omega)⟩⟩
    have hper_iff : ∀ cols : Fin l → Fin h → S × S,
        (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) →
          (splitTileEquiv Θ S l h (hz, cols) p).top =
            (splitTileEquiv Θ S l h (hz, cols) q).bottom) ↔
        ∀ x : Fin l, IsColPer h hh (cols x) := fun cols ↦
      ⟨fun hm x i ↦ by
         simpa [splitTileEquiv] using hm (gridCoordEquiv l h (x, i))
           (gridCoordEquiv l h (x, ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩))
           (Prod.ext rfl (by dsimp [gridCoordEquiv])),
       fun hx ⟨⟨px, py⟩, hpm⟩ ⟨⟨qx, qy⟩, hqm⟩ hq ↦ by
         have hp := mem_rectRegion.mp hpm; have hq' := mem_rectRegion.mp hqm
         rcases Prod.mk.inj hq with ⟨hq1, hq2⟩; dsimp only at hp hq' hq1 hq2
         simp only [splitTileEquiv, gridCoordEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
         rw [show (⟨qx.toNat, by omega⟩ : Fin l) = ⟨px.toNat, by omega⟩
             from Fin.ext (by dsimp; rw [hq1]),
           show (⟨qy.toNat, by omega⟩ : Fin h) = ⟨(py.toNat + 1) % h, Nat.mod_lt _ (by omega)⟩
             from Fin.ext (by dsimp; rw [hq2, show py + 1 = ((py.toNat + 1 : ℕ) : ℤ) by omega,
               ← Int.natCast_emod, Int.toNat_natCast])]
         exact hx ⟨px.toNat, by omega⟩ ⟨py.toNat, by omega⟩⟩
    dsimp only [Function.comp_def]
    simp_rw [hH_L, hH_R, hH, true_and, hopen_iff, hper_iff]
    let Wx (x : Fin l) (y : Fin h) (a b : S) : K :=
      Ts (gridCoordEquiv l h (x, y))
        ⟨(hz (gridCoordEquiv l h (x, y))).1, a, b, (hz (gridCoordEquiv l h (x, y))).2⟩
    have hprodL : ∀ cols : Fin l → Fin h → (S × S) × (S × S),
        (∏ p : rectRegion l h, horizCylRectTileSets l h sharpS Ts p
          (splitTileEquiv Θ (S × S) l h (hz, cols) p)) =
        ∏ x : Fin l, ∏ y : Fin h, colDoubledWeight sharpS (Wx x) y (cols x y) := fun cols ↦ by
      rw [← (gridCoordEquiv l h).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
      rw [show splitTileEquiv Θ (S × S) l h (hz, cols) (gridCoordEquiv l h (x, y)) =
        ⟨(hz (gridCoordEquiv l h (x, y))).1, (cols x y).1, (cols x y).2,
          (hz (gridCoordEquiv l h (x, y))).2⟩ by simp [splitTileEquiv]]
      dsimp only [horizCylRectTileSets, colDoubledWeight, Wx]
      have hyZ : (gridCoordEquiv l h (x, y)).1.2 = (y.1 : ℤ) := rfl
      by_cases hh1 : h = 1
      · simp [hh1, horizCylSelfTileSet]
      · have htop_iff : (gridCoordEquiv l h (x, y)).1.2 = (h : ℤ) - 1 ↔ y.1 + 1 = h := by omega
        have hbot_iff : (gridCoordEquiv l h (x, y)).1.2 = 0 ↔ y.1 = 0 := by omega
        rw [ite_eq_right hh1, ite_eq_right hh1]
        by_cases ht : y.1 + 1 = h
        · rw [ite_eq_left (htop_iff.mpr ht), ite_eq_left ht]; rfl
        · rw [ite_eq_right (htop_iff.not.mpr ht), ite_eq_right ht]
          by_cases h0 : y.1 = 0
          · rw [ite_eq_left (hbot_iff.mpr h0), ite_eq_left h0]; rfl
          · rw [ite_eq_right (hbot_iff.not.mpr h0), ite_eq_right h0]; rfl
    have hprodR : ∀ cols : Fin l → Fin h → S × S,
        (∏ p : rectRegion l h, Ts p (splitTileEquiv Θ S l h (hz, cols) p)) =
        ∏ x : Fin l, ∏ y : Fin h, Wx x y (cols x y).1 (cols x y).2 := fun cols ↦ by
      rw [← (gridCoordEquiv l h).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
      dsimp [splitTileEquiv, Wx]; rw [(gridCoordEquiv l h).symm_apply_apply (x, y)]
    simp_rw [hprodL, hprodR]
    rw [sum_pi_ite_eq_prod_sum (fun _ ↦ IsColOpen (sharpS, sharpS))
        (fun x y ab ↦ colDoubledWeight sharpS (Wx x) y ab),
      sum_pi_ite_eq_prod_sum (fun _ ↦ IsColPer h hh) (fun x y ab ↦ Wx x y ab.1 ab.2)]
    exact Finset.prod_congr rfl fun x _ ↦ colVertDoubled_eq_colVertPeriodic hh sharpS (Wx x)
  · dsimp only [Function.comp_def]; simp_rw [hH_L, hH_R]; simp [hH]

/-- **Method 2 Enumeration Theorem (position-dependent)** (`1 ≤ h`). -/
theorem regionWangSumPos_horizCylRectTileSets {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hh : 1 ≤ h) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion l h → WangTileSet Θ S K) :
    regionWangSumPos (rectRegion l h) sharpΘ (sharpS, sharpS)
        (horizCylRectTileSets l h sharpS Ts) = horizCylinderWangSumPos l h sharpΘ Ts := by
  let H (hz : rectRegion l h → Θ × Θ) : Prop :=
    (∀ p q : rectRegion l h, q.1 = (p.1.1 + 1, p.1.2) → (hz p).2 = (hz q).1) ∧
    (∀ p : rectRegion l h, (p.1.1 - 1, p.1.2) ∉ rectRegion l h → (hz p).1 = sharpΘ) ∧
    (∀ p : rectRegion l h, (p.1.1 + 1, p.1.2) ∉ rectRegion l h → (hz p).2 = sharpΘ)
  let eR : RegionWangTiling Θ (S × S) (rectRegion l h) sharpΘ (sharpS, sharpS) ≃
      { f : rectRegion l h → WangTile Θ (S × S) //
        H (fun p ↦ ((f p).left, (f p).right)) ∧
        (∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) → (f p).top = (f q).bottom) ∧
        (∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h →
          (f p).top = (sharpS, sharpS)) ∧
        (∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h →
          (f p).bottom = (sharpS, sharpS)) } :=
    { toFun := fun t ↦ ⟨t.tile, ⟨t.match_right, t.bdry_left, t.bdry_right⟩,
        t.match_top, t.bdry_top, t.bdry_bottom⟩
      invFun := fun ⟨f, ⟨h1, h2, h3⟩, h4, h5, h6⟩ ↦ ⟨f, h1, h4, h2, h3, h5, h6⟩
      left_inv := fun t ↦ by cases t; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eC : HorizCylinderWangTiling Θ S l h sharpΘ ≃
      { g : rectRegion l h → WangTile Θ S // H (fun p ↦ ((g p).left, (g p).right)) ∧
        (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) →
          (g p).top = (g q).bottom) } :=
    { toFun := fun t ↦ ⟨t.tile, ⟨t.match_right, t.bdry_left, t.bdry_right⟩, t.match_vert⟩
      invFun := fun ⟨g, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨g, h1, h2, h3, h4⟩
      left_inv := fun t ↦ by cases t; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [regionWangSumPos_def, horizCylinderWangSumPos_def,
    show (∑ t : RegionWangTiling Θ (S × S) (rectRegion l h) sharpΘ (sharpS, sharpS),
        t.weightPos (horizCylRectTileSets l h sharpS Ts)) =
      ∑ t, (fun f ↦ ∏ p, horizCylRectTileSets l h sharpS Ts p (f p)) (eR t).1 from
      Finset.sum_congr rfl fun _ _ ↦ RegionWangTiling.weightPos_def _ _,
    show (∑ t : HorizCylinderWangTiling Θ S l h sharpΘ, t.weightPos Ts) =
      ∑ t, (fun g ↦ ∏ p, Ts p (g p)) (eC t).1 from
      Finset.sum_congr rfl fun _ _ ↦ HorizCylinderWangTiling.weightPos_def _ _,
    sum_equiv_subtype_ite (inst := Classical.decPred _) eR
      (fun f ↦ ∏ p, horizCylRectTileSets l h sharpS Ts p (f p)),
    sum_equiv_subtype_ite (inst := Classical.decPred _) eC (fun g ↦ ∏ p, Ts p (g p))]
  exact sum_vertDoubled_eq_sum_vertPeriodic l h hh sharpS H Ts

/-- **Method 2 Enumeration Theorem (uniform tile set)** (`1 ≤ h`). -/
theorem regionWangSum_horizCylRectTileSets {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hh : 1 ≤ h) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSumPos (rectRegion l h) sharpΘ (sharpS, sharpS)
        (horizCylRectTileSets l h sharpS (fun _ ↦ T)) = horizCylinderWangSum l h sharpΘ T := by
  rw [regionWangSumPos_horizCylRectTileSets l h hh sharpΘ sharpS, horizCylinderWangSumPos_const]

/-- Direct `helicoidFold` reduction for a horizontally oriented `(l + 1) × h` cylinder (`1 ≤ h`). -/
theorem helicoidFold_horizCyl_eq_horizCylinderWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hh : 1 ≤ h) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion (l + 1) h → WangTileSet Θ S K) :
    helicoidFold (helicoidInitialState (l := l + 1) sharpΘ (sharpS, sharpS))
        (rectHelicoidTileSetsPos l h sharpΘ (horizCylRectTileSets (l + 1) h sharpS Ts))
        (sharpΘ, fun _ ↦ (sharpS, sharpS)) = horizCylinderWangSumPos (l + 1) h sharpΘ Ts := by
  rw [helicoidFold_rect_eq_regionWangSumPos, regionWangSumPos_horizCylRectTileSets _ h hh]

/-- Exact frontier state-tensor cardinality `θ * σ^(2l)` for Method 2 on width `l`. -/
theorem card_horizCylDoubledFrontier (Θ S : Type*) [Fintype Θ] [Fintype S] (l : ℕ) :
    Fintype.card (Θ × (Fin l → S × S)) = Fintype.card Θ * (Fintype.card S) ^ (2 * l) := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_mul, sq]

/-- Efficiency threshold comparing Method 2 (`θ * σ^(2l)`) against transposed Method 1
(`σ^2 * θ^h`). -/
theorem horizCyl_method2_lt_method1_iff {l h θ σ : ℕ}
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hθ : 1 ≤ θ) (hσ : 1 ≤ σ) :
    θ * σ ^ (2 * l) < σ ^ 2 * θ ^ h ↔ σ ^ (2 * l - 2) < θ ^ (h - 1) := by
  have hpos : 0 < θ * σ ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hL : (θ * σ ^ 2) * σ ^ (2 * l - 2) = θ * σ ^ (2 * l) := by
    rw [mul_assoc, ← pow_add, show 2 + (2 * l - 2) = 2 * l by omega]
  have hR : (θ * σ ^ 2) * θ ^ (h - 1) = σ ^ 2 * θ ^ h := by
    calc (θ * σ ^ 2) * θ ^ (h - 1) = σ ^ 2 * (θ ^ 1 * θ ^ (h - 1)) := by ring
      _ = σ ^ 2 * θ ^ h := by rw [← pow_add, show 1 + (h - 1) = h by omega]
  rw [← hL, ← hR]; exact Nat.mul_lt_mul_left hpos
end Cylinders

/-! ### Part 3: Example 3.3 — `l × h` Torus and Source Erratum Analysis -/
section Torus

/-- Wang tiling of an `l × h` torus (periodic `x ↦ (x + 1) % l` and `y ↦ (y + 1) % h`). -/
@[ext] structure TorusWangTiling (Θ S : Type*) (l h : ℕ) where
  /-- Assignment of a Wang tile to each cell of `rectRegion l h`. -/
  tile : rectRegion l h → WangTile Θ S
  match_horiz : ∀ p q : rectRegion l h,
    q.1 = ((p.1.1 + 1) % (l : ℤ), p.1.2) → (tile p).right = (tile q).left
  match_vert : ∀ p q : rectRegion l h,
    q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) → (tile p).top = (tile q).bottom

noncomputable instance instFintypeTorusWangTiling {Θ S : Type*} [Fintype Θ] [Fintype S]
    {l h : ℕ} : Fintype (TorusWangTiling Θ S l h) := by
  classical
  exact Fintype.ofEquiv { f : rectRegion l h → WangTile Θ S //
    (∀ p q : rectRegion l h, q.1 = ((p.1.1 + 1) % (l : ℤ), p.1.2) → (f p).right = (f q).left) ∧
    (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) → (f p).top = (f q).bottom) }
    { toFun := fun ⟨f, h1, h2⟩ ↦ ⟨f, h1, h2⟩
      invFun := fun t ↦ ⟨t.tile, t.match_horiz, t.match_vert⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun t ↦ by cases t; rfl }

/-- Position-dependent multiplicative weight of a torus Wang tiling. -/
def TorusWangTiling.weightPos {Θ S K : Type*} [CommSemiring K] {l h : ℕ}
    (t : TorusWangTiling Θ S l h) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∏ p : rectRegion l h, Ts p (t.tile p)
lemma TorusWangTiling.weightPos_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ}
    (t : TorusWangTiling Θ S l h) (Ts : rectRegion l h → WangTileSet Θ S K) :
    t.weightPos Ts = ∏ p : rectRegion l h, Ts p (t.tile p) := by rfl
/-- Uniform multiplicative weight of a torus Wang tiling. -/
def TorusWangTiling.weight {Θ S K : Type*} [CommSemiring K] {l h : ℕ}
    (t : TorusWangTiling Θ S l h) (T : WangTileSet Θ S K) : K := ∏ p : rectRegion l h, T (t.tile p)
lemma TorusWangTiling.weight_def {Θ S K : Type*} [CommSemiring K] {l h : ℕ}
    (t : TorusWangTiling Θ S l h) (T : WangTileSet Θ S K) :
    t.weight T = ∏ p : rectRegion l h, T (t.tile p) := by rfl
/-- Position-dependent weighted sum over `l × h` torus Wang tilings. -/
noncomputable def torusWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (Ts : rectRegion l h → WangTileSet Θ S K) : K :=
  ∑ t : TorusWangTiling Θ S l h, t.weightPos Ts
lemma torusWangSumPos_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (Ts : rectRegion l h → WangTileSet Θ S K) :
    torusWangSumPos l h Ts = ∑ t : TorusWangTiling Θ S l h, t.weightPos Ts := by rfl
/-- Uniform weighted sum over `l × h` torus Wang tilings. -/
noncomputable def torusWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (T : WangTileSet Θ S K) : K := ∑ t : TorusWangTiling Θ S l h, t.weight T
lemma torusWangSum_def {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (T : WangTileSet Θ S K) :
    torusWangSum l h T = ∑ t : TorusWangTiling Θ S l h, t.weight T := by rfl
lemma torusWangSumPos_const {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (T : WangTileSet Θ S K) :
    torusWangSumPos l h (fun _ ↦ T) = torusWangSum l h T := by rfl

private def torusTransposeMap {Θ S : Type*} {l h : ℕ} (r : TorusWangTiling Θ S l h) :
    TorusWangTiling S Θ h l where
  tile q := WangTile.transpose (r.tile ((rectTransposeCoord l h).symm q))
  match_horiz p q hq := by
    have hp := mem_rectRegion.mp p.2; rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
    exact (r.match_vert _ _ (Prod.ext (by change (l : ℤ) - 1 - p.1.2 = l - 1 - q.1.2; rw [hq2])
      (reflect_mod_succ hp.1.1 hp.1.2 hq1).symm)).symm
  match_vert p q hq := by
    have hp := mem_rectRegion.mp p.2; rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
    exact (r.match_horiz _ _ (Prod.ext (reflect_mod_succ hp.2.1 hp.2.2 hq2).symm
      (by change (h : ℤ) - 1 - p.1.1 = h - 1 - q.1.1; rw [hq1]))).symm

/-- Transpose symmetry equivalence `TorusWangTiling Θ S l h ≃ TorusWangTiling S Θ h l`. -/
def torusTransposeEquiv (Θ S : Type*) (l h : ℕ) :
    TorusWangTiling Θ S l h ≃ TorusWangTiling S Θ h l where
  toFun := torusTransposeMap
  invFun := torusTransposeMap
  left_inv r := TorusWangTiling.ext <| funext fun p ↦ by
    dsimp [torusTransposeMap]
    have hsymm : (rectTransposeCoord l h).symm ((rectTransposeCoord h l).symm p) = p :=
      Subtype.ext (Prod.ext (by change (l : ℤ) - 1 - ((l : ℤ) - 1 - p.1.1) = p.1.1; ring)
        (by change (h : ℤ) - 1 - ((h : ℤ) - 1 - p.1.2) = p.1.2; ring))
    rw [hsymm, WangTile.transpose_transpose]
  right_inv r := TorusWangTiling.ext <| funext fun q ↦ by
    dsimp [torusTransposeMap]
    have hsymm : (rectTransposeCoord h l).symm ((rectTransposeCoord l h).symm q) = q :=
      Subtype.ext (Prod.ext (by change (h : ℤ) - 1 - ((h : ℤ) - 1 - q.1.1) = q.1.1; ring)
        (by change (l : ℤ) - 1 - ((l : ℤ) - 1 - q.1.2) = q.1.2; ring))
    rw [hsymm, WangTile.transpose_transpose]

/-- Transpose invariance of `l × h` torus Wang tiling enumeration. -/
theorem torusWangSum_transpose {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (T : WangTileSet Θ S K) :
    torusWangSum l h T = torusWangSum h l (T ∘ WangTile.transpose) := by
  rw [torusWangSum_def, torusWangSum_def, ← (torusTransposeEquiv Θ S l h).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [TorusWangTiling.weight_def, TorusWangTiling.weight_def, ← (rectTransposeCoord l h).prod_comp]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [torusTransposeEquiv, torusTransposeMap]

/-- Vertical alphabet doubling on a vertically oriented cylinder yields the `l × h` torus
(`1 ≤ h`). -/
theorem vertCylinderWangSumPos_horizCylRectTileSets {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hh : 1 ≤ h) (sharpS : S)
    (Ts : rectRegion l h → WangTileSet Θ S K) :
    vertCylinderWangSumPos l h (sharpS, sharpS) (horizCylRectTileSets l h sharpS Ts) =
      torusWangSumPos l h Ts := by
  let H (hz : rectRegion l h → Θ × Θ) : Prop :=
    ∀ p q : rectRegion l h, q.1 = ((p.1.1 + 1) % (l : ℤ), p.1.2) → (hz p).2 = (hz q).1
  let eV : VertCylinderWangTiling Θ (S × S) l h (sharpS, sharpS) ≃
      { f : rectRegion l h → WangTile Θ (S × S) //
        H (fun p ↦ ((f p).left, (f p).right)) ∧
        (∀ p q : rectRegion l h, q.1 = (p.1.1, p.1.2 + 1) → (f p).top = (f q).bottom) ∧
        (∀ p : rectRegion l h, (p.1.1, p.1.2 + 1) ∉ rectRegion l h →
          (f p).top = (sharpS, sharpS)) ∧
        (∀ p : rectRegion l h, (p.1.1, p.1.2 - 1) ∉ rectRegion l h →
          (f p).bottom = (sharpS, sharpS)) } :=
    { toFun := fun t ↦ ⟨t.tile, t.match_horiz, t.match_top, t.bdry_top, t.bdry_bottom⟩
      invFun := fun ⟨f, h1, h2, h3, h4⟩ ↦ ⟨f, h1, h2, h3, h4⟩
      left_inv := fun t ↦ by cases t; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eT : TorusWangTiling Θ S l h ≃ { g : rectRegion l h → WangTile Θ S //
      H (fun p ↦ ((g p).left, (g p).right)) ∧
      (∀ p q : rectRegion l h, q.1 = (p.1.1, (p.1.2 + 1) % (h : ℤ)) →
        (g p).top = (g q).bottom) } :=
    { toFun := fun t ↦ ⟨t.tile, t.match_horiz, t.match_vert⟩
      invFun := fun ⟨g, h1, h2⟩ ↦ ⟨g, h1, h2⟩
      left_inv := fun t ↦ by cases t; rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [vertCylinderWangSumPos_def, torusWangSumPos_def,
    show (∑ t : VertCylinderWangTiling Θ (S × S) l h (sharpS, sharpS),
        t.weightPos (horizCylRectTileSets l h sharpS Ts)) =
      ∑ t, (fun f ↦ ∏ p, horizCylRectTileSets l h sharpS Ts p (f p)) (eV t).1 from
      Finset.sum_congr rfl fun _ _ ↦ VertCylinderWangTiling.weightPos_def _ _,
    show (∑ t : TorusWangTiling Θ S l h, t.weightPos Ts) =
      ∑ t, (fun g ↦ ∏ p, Ts p (g p)) (eT t).1 from
      Finset.sum_congr rfl fun _ _ ↦ TorusWangTiling.weightPos_def _ _,
    sum_equiv_subtype_ite (inst := Classical.decPred _) eV
      (fun f ↦ ∏ p, horizCylRectTileSets l h sharpS Ts p (f p)),
    sum_equiv_subtype_ite (inst := Classical.decPred _) eT (fun g ↦ ∏ p, Ts p (g p))]
  exact sum_vertDoubled_eq_sum_vertPeriodic l h hh sharpS H Ts

/-- Combined Method 1 + Method 2 contraction state on `SeamHelicoidState Θ Θ (S × S) l K`. -/
noncomputable def torusContractionPos {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (hl : 1 ≤ l) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion l h → WangTileSet Θ S K) : SeamHelicoidState Θ Θ (S × S) l K :=
  vertCylContractionPos l h hl sharpΘ (sharpS, sharpS) (horizCylRectTileSets l h sharpS Ts)
/-- Uniform-tile-set torus contraction state on `SeamHelicoidState Θ Θ (S × S) l K`. -/
noncomputable def torusContraction {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (hl : 1 ≤ l) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    SeamHelicoidState Θ Θ (S × S) l K := torusContractionPos l h hl sharpΘ sharpS (fun _ ↦ T)

/-- **Torus Enumeration Theorem (position-dependent)** (`1 ≤ l`, `1 ≤ h`). -/
theorem torusContractionPos_eq_torusWangSumPos {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hl : 1 ≤ l) (hh : 1 ≤ h) (sharpΘ : Θ) (sharpS : S)
    (Ts : rectRegion l h → WangTileSet Θ S K) :
    torusContractionPos l h hl sharpΘ sharpS Ts (sharpΘ, sharpΘ, fun _ ↦ (sharpS, sharpS)) =
      torusWangSumPos l h Ts := by
  rw [torusContractionPos, vertCylContractionPos_eq_vertCylinderWangSumPos,
    vertCylinderWangSumPos_horizCylRectTileSets l h hh sharpS Ts]

/-- **Torus Enumeration Theorem (uniform tile set)** (`1 ≤ l`, `1 ≤ h`). -/
theorem torusContraction_eq_torusWangSum {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] (l h : ℕ) (hl : 1 ≤ l) (hh : 1 ≤ h) (sharpΘ : Θ) (sharpS : S)
    (T : WangTileSet Θ S K) :
    torusContraction l h hl sharpΘ sharpS T (sharpΘ, sharpΘ, fun _ ↦ (sharpS, sharpS)) =
      torusWangSum l h T := by
  rw [torusContraction, torusContractionPos_eq_torusWangSumPos l h hl hh, torusWangSumPos_const]

/-- True frontier state-tensor cardinality `θ^2 * σ^(2l)` for the `l × h` torus contraction. -/
theorem card_torusSeamFrontier (Θ S : Type*) [Fintype Θ] [Fintype S] (l : ℕ) :
    Fintype.card (Θ × Θ × (Fin l → S × S)) = (Fintype.card Θ) ^ 2 * (Fintype.card S) ^ (2 * l) := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_mul, sq, mul_assoc]
/-- True frontier state-tensor cardinality `σ^2 * θ^(2h)` for the transposed `h × l` torus. -/
theorem card_torusTransposeSeamFrontier (Θ S : Type*) [Fintype Θ] [Fintype S] (h : ℕ) :
    Fintype.card (S × S × (Fin h → Θ × Θ)) = (Fintype.card S) ^ 2 * (Fintype.card Θ) ^ (2 * h) := by
  simp [Fintype.card_prod, Fintype.card_fin, pow_mul, sq, mul_assoc]

/-- Counterexample (`Θ = Bool`, `S = Fin 3`, `l = 2`, `h = 1`): `324 ≠ 2^2 * 3^(2 * 1) = 36`. -/
theorem torus_frontier_card_counterexample :
    Fintype.card (Bool × Bool × (Fin 2 → Fin 3 × Fin 3)) = 324 ∧
      Fintype.card (Bool × Bool × (Fin 2 → Fin 3 × Fin 3)) ≠
        (Fintype.card Bool) ^ 2 * (Fintype.card (Fin 3)) ^ (2 * 1) := by
  rw [card_torusSeamFrontier]; decide
/-- Counterexample (`l = 2`, `h = 1`, `Θ = Bool`, `S = Fin 3`): transposition shrinks `324 → 36`
even though `σ^(2h - 2) > θ^(2l - 2)` (`1 > 4`) is false. -/
theorem torus_transpose_shrink_counterexample :
    Fintype.card (Fin 3 × Fin 3 × (Fin 1 → Bool × Bool)) <
        Fintype.card (Bool × Bool × (Fin 2 → Fin 3 × Fin 3)) ∧
      ¬ ((Fintype.card (Fin 3)) ^ (2 * 1 - 2) > (Fintype.card Bool) ^ (2 * 2 - 2)) := by
  rw [card_torusTransposeSeamFrontier, card_torusSeamFrontier]; decide
/-- Counterexample (`l = 1`, `h = 2`, `Θ = Bool`, `S = Fin 3`): `σ^(2h - 2) > θ^(2l - 2)` (`9 > 1`)
holds even though transposition inflates `36 → 324`. -/
theorem torus_transpose_inflate_counterexample :
    (Fintype.card (Fin 3)) ^ (2 * 2 - 2) > (Fintype.card Bool) ^ (2 * 1 - 2) ∧
      Fintype.card (Bool × Bool × (Fin 1 → Fin 3 × Fin 3)) <
        Fintype.card (Fin 3 × Fin 3 × (Fin 2 → Bool × Bool)) := by
  rw [card_torusSeamFrontier, card_torusTransposeSeamFrontier]; decide

/-- Repaired torus transpose-efficiency criterion:
`σ^2 * θ^(2h) < θ^2 * σ^(2l) ↔ θ^(2h - 2) < σ^(2l - 2)`. -/
theorem torus_transpose_lt_iff {l h θ σ : ℕ}
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hθ : 1 ≤ θ) (hσ : 1 ≤ σ) :
    σ ^ 2 * θ ^ (2 * h) < θ ^ 2 * σ ^ (2 * l) ↔ θ ^ (2 * h - 2) < σ ^ (2 * l - 2) := by
  have hpos : 0 < θ ^ 2 * σ ^ 2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hL : (θ ^ 2 * σ ^ 2) * θ ^ (2 * h - 2) = σ ^ 2 * θ ^ (2 * h) := by
    rw [mul_comm (θ ^ 2), mul_assoc, ← pow_add, show 2 + (2 * h - 2) = 2 * h by omega]
  have hR : (θ ^ 2 * σ ^ 2) * σ ^ (2 * l - 2) = θ ^ 2 * σ ^ (2 * l) := by
    rw [mul_assoc, ← pow_add, show 2 + (2 * l - 2) = 2 * l by omega]
  rw [← hL, ← hR]; exact Nat.mul_lt_mul_left hpos
end Torus

end Papers.arxiv_2503_17698

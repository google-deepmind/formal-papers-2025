module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.Additive.SidonDiscrepancy.Singer
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Costas Arrays, Aperiodic Cross-Correlation, Fixed Points, and Cilleruelo's Sidon Bound

This module formalizes the foundational definitions and preliminary results on permutation
matrices, aperiodic cross-correlation and auto-correlation, Costas arrays, the order-$6$ Costas
example, fixed points of Costas arrays, and Cilleruelo's Sidon set bound from Section 2
(`arXiv:2506.12559v2`, `fca-rev.tex`):
* `permMatrix`, `transpose_permMatrix`: $n \times n$ permutation matrix associated to an order-$n$
  permutation and transpose-inverse compatibility.
* `crossCorr`, `autoCorr`, `maxCrossCorr`, `maxCrossCorrAtV`, `maxCrossCorrAtU`: aperiodic
  cross-correlation, auto-correlation, and maximal family cross-correlation (globally and at fixed
  vertical or horizontal shifts).
* `IsCostas`, `fixedPoints`, `IsCostas.isAddSidon_fixedPoints`: Costas array predicate and the
  additive Sidon (Golomb ruler) property of Costas fixed points.
* `examplePerm6`, `isCostas_examplePerm6`: the order-$6$ Costas permutation `[3, 2, 6, 4, 5, 1]`.
* `card_lt_cilleruelo_of_isAddSidon`, `maxSidonCardIcc_lt_cilleruelo`,
  `IsCostas.card_fixedPoints_lt`: Cilleruelo's bound $F(n) < n^{1/2} + n^{1/4} + 1/2$ and its
  specialization to Costas fixed points.

## Main declarations

* `Papers.«arxiv-2506.12559».permMatrix`
* `Papers.«arxiv-2506.12559».transpose_permMatrix`
* `Papers.«arxiv-2506.12559».crossCorr`
* `Papers.«arxiv-2506.12559».autoCorr`
* `Papers.«arxiv-2506.12559».maxCrossCorr`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtV`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtU`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtU_image_inv`
* `Papers.«arxiv-2506.12559».IsCostas`
* `Papers.«arxiv-2506.12559».fixedPoints`
* `Papers.«arxiv-2506.12559».IsCostas.isAddSidon_fixedPoints`
* `Papers.«arxiv-2506.12559».examplePerm6`
* `Papers.«arxiv-2506.12559».isCostas_examplePerm6`
* `Papers.«arxiv-2506.12559».card_lt_cilleruelo_of_isAddSidon`
* `Papers.«arxiv-2506.12559».maxSidonCardIcc_lt_cilleruelo`
* `Papers.«arxiv-2506.12559».IsCostas.card_fixedPoints_lt`

## Source correspondence

Section `\label{sec-pre}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Permutation matrices (line 133): `permMatrix`, `permMatrix_def`, `permMatrix_apply`,
  `transpose_permMatrix`.
* Definition 1 (lines 135–140 & 294): `crossCorr`, `autoCorr`, `maxCrossCorr`,
  `maxCrossCorrAtV`, `maxCrossCorrAtU`.
* Definition 2 & fixed points (lines 144–147 & 206): `IsCostas`, `fixedPoints`,
  `IsCostas.isAddSidon_fixedPoints`.
* Example 1 (lines 149–184): `examplePerm6`, `isCostas_examplePerm6`.
* Lemma 1 (`\label{size_sidon}`, lines 208–214): `card_lt_cilleruelo_of_isAddSidon`,
  `maxSidonCardIcc_lt_cilleruelo`, `IsCostas.card_fixedPoints_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

section MatrixAndCrossCorr

open scoped Matrix

/-- The $n \times n$ permutation matrix associated to `f : Equiv.Perm (Fin n)`, having `1` at
entry `(i, j)` when `f j = i` and `0` otherwise. -/
def permMatrix {n : ℕ} (f : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if f j = i then 1 else 0

/-- Definitional equality unfolding `permMatrix`. -/
theorem permMatrix_def {n : ℕ} (f : Equiv.Perm (Fin n)) :
    permMatrix f = Matrix.of fun i j ↦ if f j = i then 1 else 0 :=
  rfl

/-- Evaluation formula for entries of `permMatrix`. -/
@[simp, grind =]
theorem permMatrix_apply {n : ℕ} (f : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix f i j = if f j = i then 1 else 0 :=
  rfl

/-- Transposing the permutation matrix of `f` yields the permutation matrix of `f⁻¹`. -/
@[simp, grind =]
theorem transpose_permMatrix {n : ℕ} (f : Equiv.Perm (Fin n)) :
    (permMatrix f)ᵀ = permMatrix f⁻¹ := by
  ext i j
  simp [f.eq_symm_apply, eq_comm]

/-- The aperiodic cross-correlation between two order-$n$ permutations `f` and `g` at shift
`(u, v) : ℤ × ℤ`, counting the coincidences between shifted dots `(f(i) + v, i + u)` and dots
`(g(i), i)`. -/
def crossCorr {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).image fun i ↦
      (((f i : ℕ) + 1 : ℤ) + v, ((i : ℕ) + 1 : ℤ) + u)) ∩
    ((Finset.univ : Finset (Fin n)).image fun i ↦
      (((g i : ℕ) + 1 : ℤ), ((i : ℕ) + 1 : ℤ)))).card

/-- The aperiodic auto-correlation of an order-$n$ permutation `f` at shift `(u, v) : ℤ × ℤ`. -/
abbrev autoCorr {n : ℕ} (f : Equiv.Perm (Fin n)) (u v : ℤ) : ℕ :=
  crossCorr f f u v

/-- Definitional equality unfolding `crossCorr`. -/
theorem crossCorr_def {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f g u v =
      (((Finset.univ : Finset (Fin n)).image fun i ↦
          (((f i : ℕ) + 1 : ℤ) + v, ((i : ℕ) + 1 : ℤ) + u)) ∩
        ((Finset.univ : Finset (Fin n)).image fun i ↦
          (((g i : ℕ) + 1 : ℤ), ((i : ℕ) + 1 : ℤ)))).card :=
  rfl

/-- Rewriting `crossCorr` as a filtered cardinality over `Fin n`. -/
theorem crossCorr_eq_card_filter {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f g u v =
      ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦
        ∃ j : Fin n, (j : ℤ) = (i : ℤ) + u ∧ (g j : ℤ) = (f i : ℤ) + v).card := by
  classical
  symm
  let φ : Fin n → ℤ × ℤ := fun i ↦ (((f i : ℕ) + 1 : ℤ) + v, ((i : ℕ) + 1 : ℤ) + u)
  refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hj1, hj2⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    ext <;> dsimp [φ] <;> omega
  · have h2 : (((i₁ : ℕ) + 1 : ℤ) + u) = (((i₂ : ℕ) + 1 : ℤ) + u) := congrArg Prod.snd h
    exact Fin.ext (by omega)
  · intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_image.mp hp1 with ⟨i, _, hi_eq⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hj_eq⟩
    have hp_eq := hi_eq.trans hj_eq.symm
    have h1 : (((f i : ℕ) + 1 : ℤ) + v) = (((g j : ℕ) + 1 : ℤ)) := congrArg Prod.fst hp_eq
    have h2 : (((i : ℕ) + 1 : ℤ) + u) = (((j : ℕ) + 1 : ℤ)) := congrArg Prod.snd hp_eq
    refine ⟨i, ?_, hi_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, by omega, by omega⟩

/-- Rewriting `crossCorr` as a filtered cardinality over `Fin n × Fin n`. -/
theorem crossCorr_eq_card_filter_prod {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f g u v =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n ↦
        (p.2 : ℤ) = (p.1 : ℤ) + u ∧ (g p.2 : ℤ) = (f p.1 : ℤ) + v).card := by
  rw [crossCorr_eq_card_filter]
  refine Finset.card_bij
    (fun i hi ↦ (i, (Finset.mem_filter.mp hi).2.choose))
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1) ?_
  · have hspec := (Finset.mem_filter.mp hi).2.choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec⟩
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hi : i ∈ (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦
        ∃ j : Fin n, (j : ℤ) = (i : ℤ) + u ∧ (g j : ℤ) = (f i : ℤ) + v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hp⟩
    refine ⟨i, hi, Prod.ext rfl ?_⟩
    have hspec1 : ((Finset.mem_filter.mp hi).2.choose : ℤ) = (i : ℤ) + u :=
      (Finset.mem_filter.mp hi).2.choose_spec.1
    have hp1 : (j : ℤ) = (i : ℤ) + u := hp.1
    exact Fin.ext (by exact_mod_cast hspec1.trans hp1.symm)

/-- Inverting both permutations swaps the shift coordinates `(u, v)` in `crossCorr`. -/
theorem crossCorr_inv_inv {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f⁻¹ g⁻¹ u v = crossCorr f g v u := by
  rw [crossCorr_eq_card_filter_prod, crossCorr_eq_card_filter_prod]
  refine Finset.card_equiv (Equiv.prodCongr f⁻¹ g⁻¹) ?_
  intro ⟨i, j⟩
  have hf' : f (f⁻¹ i) = i := f.apply_symm_apply i
  have hg' : g (g⁻¹ j) = j := g.apply_symm_apply j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_apply,
    hf', hg']
  exact and_comm

/-- Swapping `f` and `g` in `crossCorr` negates the shift `(u, v)`. -/
theorem crossCorr_comm {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f g u v = crossCorr g f (-u) (-v) := by
  rw [crossCorr_eq_card_filter_prod, crossCorr_eq_card_filter_prod]
  refine Finset.card_equiv (Equiv.prodComm (Fin n) (Fin n)) ?_
  intro ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_prodComm, Prod.swap_prod_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- At the zero shift `(0, 0)`, the auto-correlation of an order-$n$ permutation equals `n`. -/
@[simp, grind =]
theorem crossCorr_self_zero_zero {n : ℕ} (f : Equiv.Perm (Fin n)) :
    crossCorr f f 0 0 = n := by
  rw [crossCorr_eq_card_filter]
  have h :
      ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦
        ∃ j : Fin n, (j : ℤ) = (i : ℤ) + 0 ∧ (f j : ℤ) = (f i : ℤ) + 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, by omega, by omega⟩
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- For nonzero horizontal shift `u ≠ 0` and vertical shift `v = 0`, auto-correlation vanishes. -/
theorem crossCorr_self_eq_zero_of_v_eq_zero {n : ℕ} (f : Equiv.Perm (Fin n)) {u : ℤ}
    (hu : u ≠ 0) : crossCorr f f u 0 = 0 := by
  rw [crossCorr_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨j, hj1, hj2⟩
  have hfj : f j = f i := Fin.ext (by omega)
  have hji : j = i := f.injective hfj
  subst hji
  exact hu (by omega)

/-- For horizontal shift `u = 0` and nonzero vertical shift `v ≠ 0`, auto-correlation vanishes. -/
theorem crossCorr_self_eq_zero_of_u_eq_zero {n : ℕ} (f : Equiv.Perm (Fin n)) {v : ℤ}
    (hv : v ≠ 0) : crossCorr f f 0 v = 0 := by
  rw [← crossCorr_inv_inv]
  exact crossCorr_self_eq_zero_of_v_eq_zero f⁻¹ hv

/-- Cross-correlation vanishes when `n ≤ u.natAbs`. -/
theorem crossCorr_eq_zero_of_le_natAbs_left {n : ℕ} (f g : Equiv.Perm (Fin n)) {u : ℤ} (v : ℤ)
    (hu : n ≤ u.natAbs) : crossCorr f g u v = 0 := by
  rw [crossCorr_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨j, hj1, -⟩
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  omega

/-- Cross-correlation vanishes when `n ≤ v.natAbs`. -/
theorem crossCorr_eq_zero_of_le_natAbs_right {n : ℕ} (f g : Equiv.Perm (Fin n)) (u : ℤ) {v : ℤ}
    (hv : n ≤ v.natAbs) : crossCorr f g u v = 0 := by
  rw [← crossCorr_inv_inv]
  exact crossCorr_eq_zero_of_le_natAbs_left f⁻¹ g⁻¹ u hv

/-- Cross-correlation between two order-$n$ permutations never exceeds `n`. -/
theorem crossCorr_le {n : ℕ} (f g : Equiv.Perm (Fin n)) (u v : ℤ) :
    crossCorr f g u v ≤ n := by
  rw [crossCorr_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Maximal cross-correlation over all pairs of distinct permutations `f ≠ g` in a family `F`
and all shifts `(u, v)`. -/
def maxCrossCorr {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) : ℕ :=
  F.offDiag.sup fun p ↦
    (Finset.Ioo (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun uv ↦
      crossCorr p.1 p.2 uv.1 uv.2

/-- Maximal cross-correlation over all pairs of distinct permutations `f ≠ g` in a family `F`
at a fixed vertical shift `v`. -/
def maxCrossCorrAtV {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) (v : ℤ) : ℕ :=
  F.offDiag.sup fun p ↦
    (Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun u ↦ crossCorr p.1 p.2 u v

/-- Maximal cross-correlation over all pairs of distinct permutations `f ≠ g` in a family `F`
at a fixed horizontal shift `u`. -/
def maxCrossCorrAtU {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) (u : ℤ) : ℕ :=
  F.offDiag.sup fun p ↦
    (Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun v ↦ crossCorr p.1 p.2 u v

/-- Definitional equality unfolding `maxCrossCorr`. -/
theorem maxCrossCorr_def {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) :
    maxCrossCorr F =
      F.offDiag.sup fun p ↦
        (Finset.Ioo (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun uv ↦
          crossCorr p.1 p.2 uv.1 uv.2 :=
  rfl

/-- Definitional equality unfolding `maxCrossCorrAtV`. -/
theorem maxCrossCorrAtV_def {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) (v : ℤ) :
    maxCrossCorrAtV F v =
      F.offDiag.sup fun p ↦
        (Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun u ↦ crossCorr p.1 p.2 u v :=
  rfl

/-- Definitional equality unfolding `maxCrossCorrAtU`. -/
theorem maxCrossCorrAtU_def {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) (u : ℤ) :
    maxCrossCorrAtU F u =
      F.offDiag.sup fun p ↦
        (Finset.Ioo (-(n : ℤ)) (n : ℤ)).sup fun v ↦ crossCorr p.1 p.2 u v :=
  rfl

/-- Every cross-correlation between distinct members `f, g ∈ F` is bounded by
`maxCrossCorr F`. -/
theorem crossCorr_le_maxCrossCorr {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {f g : Equiv.Perm (Fin n)} (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g) (u v : ℤ) :
    crossCorr f g u v ≤ maxCrossCorr F := by
  by_cases hu : u ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
  · by_cases hv : v ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
    · have hp : (f, g) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hf, hg, hfg⟩
      have huv : (u, v) ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Ioo (-(n : ℤ)) (n : ℤ) :=
        Finset.mem_product.mpr ⟨hu, hv⟩
      rw [maxCrossCorr_def]
      exact Finset.le_sup_of_le hp (Finset.le_sup_of_le huv le_rfl)
    · rw [Finset.mem_Ioo] at hv
      rw [crossCorr_eq_zero_of_le_natAbs_right f g u (by omega)]
      exact Nat.zero_le _
  · rw [Finset.mem_Ioo] at hu
    rw [crossCorr_eq_zero_of_le_natAbs_left f g v (by omega)]
    exact Nat.zero_le _

/-- Characterization of `maxCrossCorr F ≤ k` via pairwise cross-correlation bounds. -/
theorem maxCrossCorr_le_iff {n : ℕ} {F : Finset (Equiv.Perm (Fin n))} {k : ℕ} :
    maxCrossCorr F ≤ k ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ u v : ℤ, crossCorr f g u v ≤ k := by
  refine ⟨fun h f hf g hg hfg u v ↦ (crossCorr_le_maxCrossCorr hf hg hfg u v).trans h, fun h ↦ ?_⟩
  refine Finset.sup_le fun p hp ↦ Finset.sup_le fun uv _ ↦ ?_
  rw [Finset.mem_offDiag] at hp
  exact h p.1 hp.1 p.2 hp.2.1 hp.2.2 uv.1 uv.2

/-- Every cross-correlation between distinct members `f, g ∈ F` at vertical shift `v` is bounded
by `maxCrossCorrAtV F v`. -/
theorem crossCorr_le_maxCrossCorrAtV {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {f g : Equiv.Perm (Fin n)} (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g) (u v : ℤ) :
    crossCorr f g u v ≤ maxCrossCorrAtV F v := by
  by_cases hu : u ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
  · have hp : (f, g) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hf, hg, hfg⟩
    rw [maxCrossCorrAtV_def]
    exact Finset.le_sup_of_le hp (Finset.le_sup_of_le hu le_rfl)
  · rw [Finset.mem_Ioo] at hu
    rw [crossCorr_eq_zero_of_le_natAbs_left f g v (by omega)]
    exact Nat.zero_le _

/-- Characterization of `maxCrossCorrAtV F v ≤ k` via pairwise cross-correlation bounds. -/
theorem maxCrossCorrAtV_le_iff {n : ℕ} {F : Finset (Equiv.Perm (Fin n))} {v : ℤ} {k : ℕ} :
    maxCrossCorrAtV F v ≤ k ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ u : ℤ, crossCorr f g u v ≤ k := by
  refine ⟨fun h f hf g hg hfg u ↦ (crossCorr_le_maxCrossCorrAtV hf hg hfg u v).trans h, fun h ↦ ?_⟩
  refine Finset.sup_le fun p hp ↦ Finset.sup_le fun u _ ↦ ?_
  rw [Finset.mem_offDiag] at hp
  exact h p.1 hp.1 p.2 hp.2.1 hp.2.2 u

/-- Every cross-correlation between distinct members `f, g ∈ F` at horizontal shift `u` is
bounded by `maxCrossCorrAtU F u`. -/
theorem crossCorr_le_maxCrossCorrAtU {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    {f g : Equiv.Perm (Fin n)} (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g) (u v : ℤ) :
    crossCorr f g u v ≤ maxCrossCorrAtU F u := by
  by_cases hv : v ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ)
  · have hp : (f, g) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hf, hg, hfg⟩
    rw [maxCrossCorrAtU_def]
    exact Finset.le_sup_of_le hp (Finset.le_sup_of_le hv le_rfl)
  · rw [Finset.mem_Ioo] at hv
    rw [crossCorr_eq_zero_of_le_natAbs_right f g u (by omega)]
    exact Nat.zero_le _

/-- Characterization of `maxCrossCorrAtU F u ≤ k` via pairwise cross-correlation bounds. -/
theorem maxCrossCorrAtU_le_iff {n : ℕ} {F : Finset (Equiv.Perm (Fin n))} {u : ℤ} {k : ℕ} :
    maxCrossCorrAtU F u ≤ k ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ v : ℤ, crossCorr f g u v ≤ k := by
  refine ⟨fun h f hf g hg hfg v ↦ (crossCorr_le_maxCrossCorrAtU hf hg hfg u v).trans h, fun h ↦ ?_⟩
  refine Finset.sup_le fun p hp ↦ Finset.sup_le fun v _ ↦ ?_
  rw [Finset.mem_offDiag] at hp
  exact h p.1 hp.1 p.2 hp.2.1 hp.2.2 v

/-- Pointwise inversion of a permutation family exchanges fixed-horizontal and fixed-vertical
maximal cross-correlation. -/
theorem maxCrossCorrAtU_image_inv {n : ℕ} (F : Finset (Equiv.Perm (Fin n))) (u : ℤ) :
    maxCrossCorrAtU (F.image (·⁻¹)) u = maxCrossCorrAtV F u := by
  apply le_antisymm
  · rw [maxCrossCorrAtU_le_iff]
    intro f' hf' g' hg' hfg' v
    rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
    have hfg : f ≠ g := fun h ↦ hfg' (congrArg (·⁻¹) h)
    rw [crossCorr_inv_inv]
    exact crossCorr_le_maxCrossCorrAtV hf hg hfg v u
  · rw [maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg v
    have hf' : f⁻¹ ∈ F.image (·⁻¹) := Finset.mem_image_of_mem _ hf
    have hg' : g⁻¹ ∈ F.image (·⁻¹) := Finset.mem_image_of_mem _ hg
    have hfg' : f⁻¹ ≠ g⁻¹ := inv_injective.ne hfg
    rw [← crossCorr_inv_inv]
    exact crossCorr_le_maxCrossCorrAtU hf' hg' hfg' u v

end MatrixAndCrossCorr

section CostasAndFixedPoints

/-- An order-$n$ permutation `f : Equiv.Perm (Fin n)` is a *Costas array* if its aperiodic
auto-correlation satisfies `crossCorr f f u v ≤ 1` for every nonzero shift `(u, v) ≠ (0, 0)`. -/
def IsCostas {n : ℕ} (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v : ℤ, (u, v) ≠ (0, 0) → crossCorr f f u v ≤ 1

/-- Definitional equality unfolding `IsCostas`. -/
theorem isCostas_def {n : ℕ} (f : Equiv.Perm (Fin n)) :
    IsCostas f = (∀ u v : ℤ, (u, v) ≠ (0, 0) → crossCorr f f u v ≤ 1) :=
  rfl

/-- Logical characterization of `IsCostas`. -/
@[simp, grind =]
theorem isCostas_iff {n : ℕ} {f : Equiv.Perm (Fin n)} :
    IsCostas f ↔ ∀ u v : ℤ, (u, v) ≠ (0, 0) → crossCorr f f u v ≤ 1 :=
  Iff.rfl

/-- The inverse of a Costas permutation is again a Costas permutation. -/
theorem IsCostas.inv {n : ℕ} {f : Equiv.Perm (Fin n)} (hf : IsCostas f) : IsCostas f⁻¹ := by
  intro u v huv
  rw [crossCorr_inv_inv]
  exact hf v u fun h ↦ huv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

/-- The $1$-indexed set of fixed points `{i + 1 | f i = i} ⊆ {1, ..., n}` of a permutation
`f : Equiv.Perm (Fin n)`. -/
def fixedPoints {n : ℕ} (f : Equiv.Perm (Fin n)) : Finset ℤ :=
  ((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = i).image
    fun i : Fin n ↦ ((i : ℕ) + 1 : ℤ)

/-- Definitional equality unfolding `fixedPoints`. -/
theorem fixedPoints_def {n : ℕ} (f : Equiv.Perm (Fin n)) :
    fixedPoints f =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = i).image
        fun i : Fin n ↦ ((i : ℕ) + 1 : ℤ) :=
  rfl

/-- The cardinality of `fixedPoints f` equals the number of fixed indices `i : Fin n` with
`f i = i`. -/
theorem card_fixedPoints_eq_card_filter {n : ℕ} (f : Equiv.Perm (Fin n)) :
    (fixedPoints f).card = ((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = i).card := by
  refine Finset.card_image_of_injective _ fun i₁ i₂ h ↦ ?_
  exact Fin.ext (by omega)

/-- Every $1$-indexed fixed point of `f : Equiv.Perm (Fin n)` lies in `Finset.Icc 1 (n : ℤ)`. -/
theorem fixedPoints_subset_Icc {n : ℕ} (f : Equiv.Perm (Fin n)) :
    fixedPoints f ⊆ Finset.Icc 1 (n : ℤ) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rw [Finset.mem_Icc]
  have hi : (i : ℕ) < n := i.isLt
  omega

/-- The $1$-indexed fixed points of a Costas permutation form an additive Sidon set (Golomb
ruler). -/
theorem IsCostas.isAddSidon_fixedPoints {n : ℕ} {f : Equiv.Perm (Fin n)} (hf : IsCostas f) :
    Set.IsAddSidon (fixedPoints f : Set ℤ) := by
  rw [Set.isAddSidon_iff_sub_eq_sub]
  intro a ha b hb c hc d hd hab hsub
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i₁, hi₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨i₂, hi₂, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨i₃, hi₃, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hd) with ⟨i₄, hi₄, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂ hi₃ hi₄
  let u : ℤ := ((i₂ : ℕ) + 1 : ℤ) - ((i₁ : ℕ) + 1 : ℤ)
  have hu : u ≠ 0 := by
    intro h0
    apply hab
    omega
  have huv : (u, u) ≠ (0, 0) := fun h ↦ hu (congrArg Prod.fst h)
  have hle : crossCorr f f u u ≤ 1 := hf u u huv
  rw [crossCorr_eq_card_filter_prod] at hle
  have hm12 : (i₁, i₂) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n ↦
      (p.2 : ℤ) = (p.1 : ℤ) + u ∧ (f p.2 : ℤ) = (f p.1 : ℤ) + u := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi₁, hi₂]
    exact ⟨by omega, by omega⟩
  have hm34 : (i₃, i₄) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n ↦
      (p.2 : ℤ) = (p.1 : ℤ) + u ∧ (f p.2 : ℤ) = (f p.1 : ℤ) + u := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi₃, hi₄]
    exact ⟨by omega, by omega⟩
  have heq := Finset.card_le_one.mp hle (i₁, i₂) hm12 (i₃, i₄) hm34
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The order-$6$ Costas permutation `[3, 2, 6, 4, 5, 1]` (zero-indexed `![2, 1, 5, 3, 4, 0]`). -/
def examplePerm6 : Equiv.Perm (Fin 6) where
  toFun := ![2, 1, 5, 3, 4, 0]
  invFun := ![5, 1, 0, 3, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- The order-$6$ permutation `[3, 2, 6, 4, 5, 1]` is a Costas array. -/
theorem isCostas_examplePerm6 : IsCostas examplePerm6 := by
  let P : Finset (Fin 6 × Fin 6) :=
    (Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p ↦ p.1 < p.2
  let diff : Fin 6 × Fin 6 → ℤ × ℤ :=
    fun p ↦ ((p.2 : ℤ) - p.1, (examplePerm6 p.2 : ℤ) - examplePerm6 p.1)
  have hcard : (P.image diff).card = P.card := by decide
  have hinj : (P : Set (Fin 6 × Fin 6)).InjOn diff := Finset.card_image_iff.mp hcard
  intro u v huv
  rw [crossCorr_eq_card_filter_prod, Finset.card_le_one]
  rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hne1 : i₁ ≠ j₁ := by
    rintro rfl
    exact huv (Prod.ext (by omega) (by omega))
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hp1 : (i₁, j₁) ∈ (P : Set (Fin 6 × Fin 6)) := by
      simp [P, hlt]
    have hp2 : (i₂, j₂) ∈ (P : Set (Fin 6 × Fin 6)) := by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P]
      exact Fin.lt_def.mpr (by have : (i₁ : ℕ) < (j₁ : ℕ) := hlt; omega)
    have hdiff : diff (i₁, j₁) = diff (i₂, j₂) := by
      ext <;> dsimp [diff] <;> omega
    exact hinj hp1 hp2 hdiff
  · have hp1 : (j₁, i₁) ∈ (P : Set (Fin 6 × Fin 6)) := by
      simp [P, hgt]
    have hp2 : (j₂, i₂) ∈ (P : Set (Fin 6 × Fin 6)) := by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P]
      exact Fin.lt_def.mpr (by have : (j₁ : ℕ) < (i₁ : ℕ) := hgt; omega)
    have hdiff : diff (j₁, i₁) = diff (j₂, i₂) := by
      ext <;> dsimp [diff] <;> omega
    have heq := hinj hp1 hp2 hdiff
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rfl

end CostasAndFixedPoints

section Cilleruelo

/-- Cilleruelo's bound for additive Sidon sets in `{1, ..., n}`: every additive Sidon subset
`S ⊆ Finset.Icc 1 (n : ℤ)` for `n ≥ 1` satisfies
`(S.card : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2`. -/
theorem card_lt_cilleruelo_of_isAddSidon {n : ℕ} (hn : 1 ≤ n) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc 1 (n : ℤ)) (hSidon : Set.IsAddSidon (S : Set ℤ)) :
    (S.card : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  let A : Finset ℕ := S.image fun x ↦ (x - 1).toNat
  have hA_sub : A ⊆ Finset.range n := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    have hxI := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_range]
    omega
  have hA_card : A.card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hxI := Finset.mem_Icc.mp (hS hx)
    have hyI := Finset.mem_Icc.mp (hS hy)
    have hxy' : ((x - 1).toNat : ℤ) = ((y - 1).toNat : ℤ) := congrArg Int.ofNat hxy
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hxy'
    omega
  have hA_sidon : Set.IsAddSidon (A : Set ℕ) := by
    rw [Set.isAddSidon_iff] at hSidon ⊢
    intro a ha b hb c hc d hd habcd
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨x₃, hx₃, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hd) with ⟨x₄, hx₄, rfl⟩
    have hx₁I := Finset.mem_Icc.mp (hS hx₁)
    have hx₂I := Finset.mem_Icc.mp (hS hx₂)
    have hx₃I := Finset.mem_Icc.mp (hS hx₃)
    have hx₄I := Finset.mem_Icc.mp (hS hx₄)
    have habcd' : ((x₁ - 1).toNat : ℤ) + ((x₂ - 1).toNat : ℤ) =
        ((x₃ - 1).toNat : ℤ) + ((x₄ - 1).toNat : ℤ) := by
      exact_mod_cast habcd
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at habcd'
    have hsum : x₁ + x₂ = x₃ + x₄ := by omega
    rcases hSidon (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂)
        (Finset.mem_coe.mpr hx₃) (Finset.mem_coe.mpr hx₄) hsum with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  rw [← hA_card]
  let u : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hu2 : u ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hn0]
    norm_num
  have hu4 : u ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hn0]
    norm_num
  let x₀ : ℝ := u ^ 3 + u ^ 2 / 2 + 7 / 8
  let m : ℕ := ⌊x₀⌋₊
  have hx₀_ge : (2 : ℝ) ≤ x₀ := by
    dsimp [x₀]
    nlinarith [sq_nonneg (u - 1)]
  have hm2 : 2 ≤ m := Nat.le_floor hx₀_ge
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm2
  let s : ℝ := x₀ - (m : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hs1 : s < 1 := by
    have hlt := Nat.lt_floor_add_one x₀
    dsimp [s, m]
    linarith
  have het_nat := Finset.mul_card_sq_le_erdos_turan hm1 hA_sub hA_sidon
  have het :
      (m : ℝ) * (A.card : ℝ) ^ 2 ≤ (u ^ 4 + (m : ℝ) - 1) * ((A.card : ℝ) + (m : ℝ) - 1) := by
    have hle1 : 1 ≤ n + m := by omega
    have hle2 : 1 ≤ A.card + m := by omega
    have hcast : ((m : ℕ) : ℝ) * (A.card : ℝ) ^ 2 ≤
        ((n + m - 1 : ℕ) : ℝ) * ((A.card + m - 1 : ℕ) : ℝ) := by
      exact_mod_cast het_nat
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      ← hu4] at hcast
    linarith
  rw [← hu2]
  by_contra! hge
  let y : ℝ := u ^ 2 + u + 1 / 2
  let d : ℝ := (A.card : ℝ) - y
  have hd0 : 0 ≤ d := sub_nonneg.mpr hge
  have hm_eq : (m : ℝ) = u ^ 3 + u ^ 2 / 2 + 7 / 8 - s := by
    dsimp [s, x₀]
    ring
  have hdiff_id :
      (m : ℝ) * (A.card : ℝ) ^ 2 - (u ^ 4 + (m : ℝ) - 1) * ((A.card : ℝ) + (m : ℝ) - 1) =
        (3 / 4 * u ^ 4 + 7 / 4 * u ^ 3 + 15 / 8 * u ^ 2 + u - 47 / 64) + (1 - s) * (1 + s) +
          d * ((1 - s) * (2 * u ^ 2 + 2 * u) + 2 * u ^ 5 + 2 * u ^ 4 +
            u * ((u - 1) * (u + 3 / 4) + 1 / 2) + 1 + (m : ℝ) * d) := by
    have hA_eq : (A.card : ℝ) = y + d := by dsimp [d]; ring
    rw [hA_eq, hm_eq]
    dsimp [y]
    ring
  have hpoly1 : 0 < 3 / 4 * u ^ 4 + 7 / 4 * u ^ 3 + 15 / 8 * u ^ 2 + u - 47 / 64 := by
    have hpow2 : 1 ≤ u ^ 2 := by nlinarith
    have hpow3 : 1 ≤ u ^ 3 := by nlinarith
    have hpow4 : 1 ≤ u ^ 4 := by nlinarith
    linarith
  have hlin1 : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
  have hlin2 : 0 ≤ d * ((1 - s) * (2 * u ^ 2 + 2 * u) + 2 * u ^ 5 + 2 * u ^ 4 +
      u * ((u - 1) * (u + 3 / 4) + 1 / 2) + 1 + (m : ℝ) * d) := by
    have h1s : 0 ≤ 1 - s := by linarith
    have hu_sub : 0 ≤ u - 1 := by linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    positivity
  linarith

/-- Maximal cardinality of an additive Sidon subset of `Finset.Icc 1 (n : ℤ)`. -/
noncomputable def Int.maxSidonCardIcc (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (n : ℤ) ∧ Set.IsAddSidon (S : Set ℤ) ∧ S.card = k}

/-- Existence of an additive Sidon subset of `Finset.Icc 1 (n : ℤ)` attaining
`Int.maxSidonCardIcc n`. -/
theorem Int.exists_isAddSidon_card_eq_maxSidonCardIcc (n : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (n : ℤ) ∧ Set.IsAddSidon (S : Set ℤ) ∧
      S.card = Int.maxSidonCardIcc n := by
  let K : Set ℕ :=
    {k : ℕ | ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (n : ℤ) ∧ Set.IsAddSidon (S : Set ℤ) ∧ S.card = k}
  have hne : K.Nonempty := ⟨0, ∅, Finset.empty_subset _, by simp [Set.isAddSidon_iff], rfl⟩
  have hbdd : BddAbove K := ⟨(Finset.Icc 1 (n : ℤ)).card, by
    rintro k ⟨S, hSn, -, rfl⟩
    exact Finset.card_le_card hSn⟩
  exact Nat.sSup_mem hne hbdd

/-- Cilleruelo's upper bound on the extremal Sidon cardinality `Int.maxSidonCardIcc n` on
`{1, ..., n}` for `n ≥ 1`. -/
theorem maxSidonCardIcc_lt_cilleruelo {n : ℕ} (hn : 1 ≤ n) :
    (Int.maxSidonCardIcc n : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  obtain ⟨S, hSn, hSidon, hcard⟩ := Int.exists_isAddSidon_card_eq_maxSidonCardIcc n
  rw [← hcard]
  exact card_lt_cilleruelo_of_isAddSidon hn hSn hSidon

/-- The number of fixed points of any order-$n$ Costas permutation with `n ≥ 1` is strictly less
than `n ^ (1 / 2) + n ^ (1 / 4) + 1 / 2`. -/
theorem IsCostas.card_fixedPoints_lt {n : ℕ} (hn : 1 ≤ n)
    {f : Equiv.Perm (Fin n)} (hf : IsCostas f) :
    ((fixedPoints f).card : ℝ) <
      (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 :=
  card_lt_cilleruelo_of_isAddSidon hn (fixedPoints_subset_Icc f) hf.isAddSidon_fixedPoints

end Cilleruelo

end Papers.arxiv_2506_12559

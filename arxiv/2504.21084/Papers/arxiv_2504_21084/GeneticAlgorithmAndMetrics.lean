module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Genetic Algorithm Operators and Uniformity Metrics

This module formalizes Sections 4, 4.2.1, and Appendix B of Sebastián Roca-Jerat and Juan
Román-Roche, *A genetic algorithm to generate maximally orthogonal frames in complex space*
(`arXiv:2504.21084v2` / `main_v2.tex`):

- **Gauge-fixed canonical representation & real coordinate encoding** (Section 4):
  `IsGaugeFixedFrame`, `exists_unitary_phase_gaugeFixed`, `encodeRealCoords`,
  `decodeRealCoords`, and `decodeRealCoords_encodeRealCoords`.
- **Genetic algorithm operators & elitism** (Section 4):
  fitness `gaFitness` (and `ε`-truncated `gaTruncatedFitness`), reference-overlap sorting
  `sortByReferenceOverlap` (with `monotone_vecChordalDistance_zero_sortByReferenceOverlap`),
  ordered crossover `gaCrossover`, relative-phase rotation mutation `gaMutate`, and the
  20-individual elitist memetic generation step `gaGenerationStep` with monotonicity
  `bestFitness_le_gaGenerationStep`.
- **Uniformity metrics & Eq. (20) erratum** (Section 4.2.1 & Appendix B):
  mesh norm `meshNorm` (Eq. (20)), compactness attainment, unitary/phase invariance, finite-frame
  lower bound `sqrt_div_le_meshNorm_of_isFiniteFrame`, Case-1 erratum
  `sInf_unconstrained_meshNorm_eq_zero` (`eq:meshnorm`, `main_v2.tex:419`), projective Voronoi
  cells `voronoiCell` (Eq. (22)), normalized Voronoi shares `normalizedShare` (Eq. (21)),
  normalization `sum_normalizedShare_eq`, and share mean/standard deviation `shareMean`,
  `shareStdDev`, `shareMean_eq_one`, `shareStdDev_eq_sqrt_sum_sub_one_sq`, and
  `shareStdDev_eq_zero_iff_eq_one`.
-/

public section

namespace Papers.arxiv_2504_21084

open scoped BigOperators InnerProductSpace LinearAlgebra.Projectivization

/-! ### 1. Gauge-Fixed Canonical Representation and Real Coordinate Encoding -/

/-- A unit-norm `n`-tuple in `ℂ^d` is in canonical gauge-fixed form (Section 4) if its first
vector is the first standard basis vector `e_0 = (1, 0, …, 0)` and the `0`-th coordinate of every
other vector has zero imaginary part and nonnegative real part. -/
def IsGaugeFixedFrame {d n : ℕ} [NeZero d] [NeZero n]
    (Φ : Fin n → ComplexSpace d) : Prop :=
  IsUnitNormVectors Φ ∧ Φ 0 = EuclideanSpace.single 0 1 ∧
    ∀ i : Fin n, i ≠ 0 → (Φ i 0).im = 0 ∧ 0 ≤ (Φ i 0).re

theorem isGaugeFixedFrame_def {d n : ℕ} [NeZero d] [NeZero n] (Φ : Fin n → ComplexSpace d) :
    IsGaugeFixedFrame Φ =
      (IsUnitNormVectors Φ ∧ Φ 0 = EuclideanSpace.single 0 1 ∧
        ∀ i : Fin n, i ≠ 0 → (Φ i 0).im = 0 ∧ 0 ≤ (Φ i 0).re) := by rfl

@[simp]
theorem isGaugeFixedFrame_iff {d n : ℕ} [NeZero d] [NeZero n] {Φ : Fin n → ComplexSpace d} :
    IsGaugeFixedFrame Φ ↔
      IsUnitNormVectors Φ ∧ Φ 0 = EuclideanSpace.single 0 1 ∧
        ∀ i : Fin n, i ≠ 0 → (Φ i 0).im = 0 ∧ 0 ≤ (Φ i 0).re := Iff.rfl

/-- Every unit-norm configuration `Φ : Fin n → ℂ^d` (`1 ≤ d`, `1 ≤ n`) can be brought into
canonical gauge-fixed form by a global unitary `U` and individual unit phases `θ i` without
changing any overlap energy `E_W(Φ)`. -/
theorem exists_unitary_phase_gaugeFixed {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (W : ℝ → ℝ)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    ∃ (U : ComplexSpace d ≃ₗᵢ[ℂ] ComplexSpace d) (θ : Fin n → ℂ),
      (∀ i : Fin n, ‖θ i‖ = 1) ∧
      have : NeZero d := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      IsGaugeFixedFrame (fun i => θ i • U (Φ i)) ∧
      overlapEnergy W (fun i => θ i • U (Φ i)) = overlapEnergy W Φ := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have horth0 : Orthonormal ℂ (({0} : Set (Fin d)).domRestrict fun _ : Fin d => Φ 0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    have hij : (⟨i, hi⟩ : ({0} : Set (Fin d))) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
    simp only [Set.domRestrict_apply, hij, ↓reduceIte]
    exact hΦ.inner_self_eq_one 0
  have hcard : Module.finrank ℂ (ComplexSpace d) = Fintype.card (Fin d) := by
    simp
  obtain ⟨b, hb⟩ := horth0.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = Φ 0 := hb 0 (Set.mem_singleton 0)
  let U : ComplexSpace d ≃ₗᵢ[ℂ] ComplexSpace d := b.repr
  let θ : Fin n → ℂ := fun i =>
    if i = 0 then 1
    else if U (Φ i) 0 = 0 then 1
    else star (U (Φ i) 0) / (‖U (Φ i) 0‖ : ℂ)
  have hθ_norm : ∀ i : Fin n, ‖θ i‖ = 1 := by
    intro i
    dsimp only [θ]
    split_ifs with h0 hz
    · exact norm_one
    · exact norm_one
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨U, θ, hθ_norm, ?_, ?_⟩
  · rw [isGaugeFixedFrame_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isUnitNormVectors_iff]
      intro i
      rw [norm_smul, hθ_norm i, one_mul, LinearIsometryEquiv.norm_map, hΦ.norm_eq_one i]
    · have h0 : θ 0 = 1 := ite_eq_left_iff.mpr fun h => absurd rfl h
      rw [h0, one_smul]
      change b.repr (Φ 0) = EuclideanSpace.single 0 1
      rw [← hb0, b.repr_self]
    · intro i hi
      have hθi : θ i = if U (Φ i) 0 = 0 then 1 else star (U (Φ i) 0) / (‖U (Φ i) 0‖ : ℂ) :=
        ite_eq_right_iff.mpr fun h => absurd h hi
      change ((θ i • U (Φ i)) 0).im = 0 ∧ 0 ≤ ((θ i • U (Φ i)) 0).re
      rw [PiLp.smul_apply, smul_eq_mul, hθi]
      split_ifs with hz
      · rw [hz, mul_zero]
        exact ⟨rfl, le_rfl⟩
      · set z : ℂ := U (Φ i) 0
        have hnr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        have hmul : star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ hnr]
        rw [hmul, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, norm_nonneg z⟩
  · rw [overlapEnergy_phase_invariant W (fun i => U (Φ i)) hθ_norm,
      overlapEnergy_unitary_invariant W U Φ]

/-- Real coordinate encoding (Section 4) mapping `Φ : Fin n → ℂ^d` to the `(n - 1) × d × 2` real
vector of real and imaginary parts of coordinates of vectors `1, …, n - 1`. -/
def encodeRealCoords {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    Fin (n - 1) × Fin d × Fin 2 → ℝ :=
  fun p =>
    if p.2.2 = 0 then (Φ ⟨p.1.1 + 1, by omega⟩ p.2.1).re
    else (Φ ⟨p.1.1 + 1, by omega⟩ p.2.1).im

theorem encodeRealCoords_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    encodeRealCoords Φ =
      fun p =>
        if p.2.2 = 0 then (Φ ⟨p.1.1 + 1, by omega⟩ p.2.1).re
        else (Φ ⟨p.1.1 + 1, by omega⟩ p.2.1).im := by rfl

@[simp]
theorem encodeRealCoords_apply_zero {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    (i : Fin (n - 1)) (j : Fin d) :
    encodeRealCoords Φ (i, j, 0) = (Φ ⟨i.1 + 1, by omega⟩ j).re := by rfl

@[simp]
theorem encodeRealCoords_apply_one {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    (i : Fin (n - 1)) (j : Fin d) :
    encodeRealCoords Φ (i, j, 1) = (Φ ⟨i.1 + 1, by omega⟩ j).im := by rfl

/-- Inverse decoding from `(n - 1) × d × 2` real coordinates back to a gauge-fixed frame with
`Φ 0 = e_0`. -/
noncomputable def decodeRealCoords {d n : ℕ} [NeZero d] [NeZero n]
    (x : Fin (n - 1) × Fin d × Fin 2 → ℝ) : Fin n → ComplexSpace d :=
  fun i : Fin n =>
    if hi : i = 0 then EuclideanSpace.single 0 1
    else
      have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr fun h0 => hi (Fin.ext h0)
      (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
        ⟨x (⟨i.1 - 1, by omega⟩, j, 0), x (⟨i.1 - 1, by omega⟩, j, 1)⟩

theorem decodeRealCoords_def {d n : ℕ} [NeZero d] [NeZero n]
    (x : Fin (n - 1) × Fin d × Fin 2 → ℝ) :
    decodeRealCoords x =
      fun i : Fin n =>
        if hi : i = 0 then EuclideanSpace.single 0 1
        else
          have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr fun h0 => hi (Fin.ext h0)
          (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
            ⟨x (⟨i.1 - 1, by omega⟩, j, 0), x (⟨i.1 - 1, by omega⟩, j, 1)⟩ := by rfl

@[simp]
theorem decodeRealCoords_zero {d n : ℕ} [NeZero d] [NeZero n]
    (x : Fin (n - 1) × Fin d × Fin 2 → ℝ) :
    decodeRealCoords x 0 = EuclideanSpace.single 0 1 := by
  simp [decodeRealCoords_def]

/-- Round-trip identity `decodeRealCoords (encodeRealCoords Φ) = Φ` for any configuration with
first vector `Φ 0 = e_0`. -/
theorem decodeRealCoords_encodeRealCoords {d n : ℕ} [NeZero d] [NeZero n]
    {Φ : Fin n → ComplexSpace d} (h0 : Φ 0 = EuclideanSpace.single 0 1) :
    decodeRealCoords (encodeRealCoords Φ) = Φ := by
  ext i j
  rw [decodeRealCoords_def]
  dsimp only
  split_ifs with hi
  · subst hi
    rw [h0]
  · have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr fun h => hi (Fin.ext h)
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    simp only [encodeRealCoords_apply_zero, encodeRealCoords_apply_one, hidx]
    rfl

/-! ### 2. Genetic Algorithm Operators and Generation Elitism -/

/-- Genetic algorithm fitness function `F(Φ) = -RE_s(Φ)` (Section 4). -/
noncomputable def gaFitness {d n : ℕ} (s : ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  -rieszEnergy s Φ

theorem gaFitness_def {d n : ℕ} (s : ℝ) (Φ : Fin n → ComplexSpace d) :
    gaFitness s Φ = -rieszEnergy s Φ := by rfl

/-- Regularized genetic algorithm fitness `F_ε(Φ) = -RE_{s,ε}(Φ)` matching the `ε`-clamped
Riesz energy used in numerical implementation (`main_v2.tex:185, 352`). -/
noncomputable def gaTruncatedFitness {d n : ℕ} (ε s : ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  -truncatedRieszEnergy ε s Φ

theorem gaTruncatedFitness_def {d n : ℕ} (ε s : ℝ) (Φ : Fin n → ComplexSpace d) :
    gaTruncatedFitness ε s Φ = -truncatedRieszEnergy ε s Φ := by rfl

/-- When `coherence Φ ≤ 1 - ε`, regularized fitness `gaTruncatedFitness ε s Φ` equals
`gaFitness s Φ`. -/
theorem gaTruncatedFitness_eq_gaFitness_of_coherence_le {d n : ℕ} {ε : ℝ} (s : ℝ)
    {Φ : Fin n → ComplexSpace d} (hcoh : coherence Φ ≤ 1 - ε) :
    gaTruncatedFitness ε s Φ = gaFitness s Φ := by
  rw [gaTruncatedFitness_def, gaFitness_def, truncatedRieszEnergy_def, rieszEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [min_eq_left ((overlap_le_coherence Φ (Finset.ne_of_mem_erase hj).symm).trans hcoh)]

/-- Canonical permutation sorting vectors `Φ 0, …, Φ (n - 1)` in descending order of overlap
`|⟨φ_0 | φ_i⟩|` with the reference vector `Φ 0` (breaking ties by index). -/
noncomputable def sortPermByReferenceOverlap {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    Tuple.sort fun i : Fin n => toLex (-overlap (Φ ⟨0, hn⟩) (Φ i), i)
  else
    Equiv.refl (Fin n)

private lemma sortPermByReferenceOverlap_of_pos {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    (hn : 0 < n) :
    sortPermByReferenceOverlap Φ =
      Tuple.sort fun i : Fin n => toLex (-overlap (Φ ⟨0, hn⟩) (Φ i), i) := by
  simp [sortPermByReferenceOverlap, hn]

/-- Reorder the vectors of `Φ` in descending order of overlap with `Φ 0` (equivalently ascending
chordal distance to `Φ 0`, Section 4). -/
noncomputable def sortByReferenceOverlap {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    Fin n → ComplexSpace d :=
  Φ ∘ sortPermByReferenceOverlap Φ

theorem sortByReferenceOverlap_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    sortByReferenceOverlap Φ = Φ ∘ sortPermByReferenceOverlap Φ := by rfl

@[simp]
theorem sortByReferenceOverlap_apply {d n : ℕ} (Φ : Fin n → ComplexSpace d) (i : Fin n) :
    sortByReferenceOverlap Φ i = Φ (sortPermByReferenceOverlap Φ i) := by rfl

/-- Sorting by overlap with `Φ 0` orders `i ↦ overlap (Φ 0) (sortByReferenceOverlap Φ i)`
antitonely. -/
theorem antitone_overlap_zero_sortByReferenceOverlap {d n : ℕ} [NeZero n]
    (Φ : Fin n → ComplexSpace d) :
    Antitone fun i : Fin n => overlap (Φ 0) (sortByReferenceOverlap Φ i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let f : Fin n → Lex (ℝ × Fin n) := fun i => toLex (-overlap (Φ ⟨0, hn⟩) (Φ i), i)
  let σ := Tuple.sort f
  have hperm : sortPermByReferenceOverlap Φ = σ := sortPermByReferenceOverlap_of_pos Φ hn
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  intro i j hij
  have hle : f (σ i) ≤ f (σ j) := hmono hij
  have h0eq : (⟨0, hn⟩ : Fin n) = 0 := Fin.ext rfl
  dsimp only [f] at hle
  simp only [Prod.Lex.le_iff, ofLex_toLex] at hle
  dsimp only
  rw [sortByReferenceOverlap_apply, sortByReferenceOverlap_apply, hperm]
  rcases hle with hlt | ⟨heq, _⟩
  · rw [h0eq] at hlt
    linarith
  · rw [h0eq] at heq
    linarith

/-- Sorting by overlap with `Φ 0` equivalently orders `i ↦ vecChordalDistance (Φ 0)
(sortByReferenceOverlap Φ i)` monotonely (ascending chordal distance to `Φ 0`, Section 4). -/
theorem monotone_vecChordalDistance_zero_sortByReferenceOverlap {d n : ℕ} [NeZero n]
    (Φ : Fin n → ComplexSpace d) :
    Monotone fun i : Fin n => vecChordalDistance (Φ 0) (sortByReferenceOverlap Φ i) := by
  intro i j hij
  have hov : overlap (Φ 0) (sortByReferenceOverlap Φ j) ≤
      overlap (Φ 0) (sortByReferenceOverlap Φ i) :=
    antitone_overlap_zero_sortByReferenceOverlap Φ hij
  have hsq : overlap (Φ 0) (sortByReferenceOverlap Φ j) ^ 2 ≤
      overlap (Φ 0) (sortByReferenceOverlap Φ i) ^ 2 :=
    pow_le_pow_left₀ (overlap_nonneg _ _) hov 2
  dsimp only
  rw [vecChordalDistance_def, vecChordalDistance_def, chordalDistance_def, chordalDistance_def]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- For any unit-norm tuple `Φ`, sorting by overlap with `Φ 0` keeps `Φ 0` at index `0`. -/
theorem sortByReferenceOverlap_zero {d n : ℕ} [NeZero n] {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    sortByReferenceOverlap Φ 0 = Φ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let f : Fin n → Lex (ℝ × Fin n) := fun i => toLex (-overlap (Φ ⟨0, hn⟩) (Φ i), i)
  let σ := Tuple.sort f
  have hperm : sortPermByReferenceOverlap Φ = σ := sortPermByReferenceOverlap_of_pos Φ hn
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hle : f (σ 0) ≤ f 0 := by
    simpa [Function.comp_apply] using hmono (Fin.zero_le (σ.symm 0))
  have h0eq : (⟨0, hn⟩ : Fin n) = 0 := Fin.ext rfl
  have hov0 : overlap (Φ 0) (Φ 0) = 1 := overlap_self_of_norm_eq_one (hΦ.norm_eq_one 0)
  have hovσ0 : overlap (Φ 0) (Φ (σ 0)) ≤ 1 :=
    overlap_le_one (hΦ.norm_eq_one 0) (hΦ.norm_eq_one (σ 0))
  dsimp only [f] at hle
  simp only [Prod.Lex.le_iff, ofLex_toLex] at hle
  have hσ0 : σ 0 = 0 := by
    rcases hle with hlt | ⟨_, hidx⟩
    · rw [h0eq, hov0] at hlt
      linarith
    · exact le_antisymm hidx (Fin.zero_le _)
  rw [sortByReferenceOverlap_apply, hperm, hσ0]

/-- Reference-overlap sorting preserves unit norms. -/
theorem isUnitNormVectors_sortByReferenceOverlap {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    IsUnitNormVectors (sortByReferenceOverlap Φ) := by
  rw [isUnitNormVectors_iff]
  intro i
  exact hΦ.norm_eq_one (sortPermByReferenceOverlap Φ i)

/-- Permuting the vectors of a frame preserves any overlap energy `E_W(Φ)`. -/
theorem overlapEnergy_comp_perm {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d)
    (σ : Equiv.Perm (Fin n)) :
    overlapEnergy W (Φ ∘ σ) = overlapEnergy W Φ := by
  rw [overlapEnergy_def, overlapEnergy_def]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp σ fun i => ∑ j ∈ Finset.univ.erase i, W (overlap (Φ i) (Φ j)))
  have hmap : Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hx
      exact ⟨σ.symm x, fun h => hx (by rw [← h, Equiv.apply_symm_apply]),
        Equiv.apply_symm_apply _ _⟩
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy (σ.injective h)
  rw [hmap, Finset.sum_map]
  rfl

/-- Reference-overlap sorting preserves every overlap energy `E_W(Φ)`. -/
theorem overlapEnergy_sortByReferenceOverlap {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d) :
    overlapEnergy W (sortByReferenceOverlap Φ) = overlapEnergy W Φ :=
  overlapEnergy_comp_perm W Φ (sortPermByReferenceOverlap Φ)

/-- Ordered crossover (Section 4): take the first `cut` vectors from `sortByReferenceOverlap ΦA`
and the remaining `n - cut` vectors from `sortByReferenceOverlap ΦB`. -/
noncomputable def gaCrossover {d n : ℕ} (ΦA ΦB : Fin n → ComplexSpace d) (cut : ℕ) :
    Fin n → ComplexSpace d :=
  fun i => if i.1 < cut then sortByReferenceOverlap ΦA i else sortByReferenceOverlap ΦB i

theorem gaCrossover_def {d n : ℕ} (ΦA ΦB : Fin n → ComplexSpace d) (cut : ℕ) :
    gaCrossover ΦA ΦB cut =
      fun i => if i.1 < cut then sortByReferenceOverlap ΦA i else sortByReferenceOverlap ΦB i := by
  rfl

@[simp]
theorem gaCrossover_apply {d n : ℕ} (ΦA ΦB : Fin n → ComplexSpace d) (cut : ℕ) (i : Fin n) :
    gaCrossover ΦA ΦB cut i =
      if i.1 < cut then sortByReferenceOverlap ΦA i else sortByReferenceOverlap ΦB i := by rfl

/-- Ordered crossover of two unit-norm configurations produces a unit-norm configuration. -/
theorem isUnitNormVectors_gaCrossover {d n : ℕ} {ΦA ΦB : Fin n → ComplexSpace d}
    (hA : IsUnitNormVectors ΦA) (hB : IsUnitNormVectors ΦB) (cut : ℕ) :
    IsUnitNormVectors (gaCrossover ΦA ΦB cut) := by
  rw [isUnitNormVectors_iff]
  intro i
  rw [gaCrossover_apply]
  split_ifs
  · exact (isUnitNormVectors_sortByReferenceOverlap hA).norm_eq_one i
  · exact (isUnitNormVectors_sortByReferenceOverlap hB).norm_eq_one i

/-- Relative-phase rotation `(z_0, z_1, …, z_{d-1}) ↦ (z_0, e^{iθ} z_1, …, e^{iθ} z_{d-1})`
leaving the `0`-th coordinate fixed (Section 4). -/
noncomputable def phaseRotateCoordZero {d : ℕ} [NeZero d] (θ : ℝ) (v : ComplexSpace d) :
    ComplexSpace d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
    if j = 0 then v j else Complex.exp ((θ : ℂ) * Complex.I) * v j

theorem phaseRotateCoordZero_def {d : ℕ} [NeZero d] (θ : ℝ) (v : ComplexSpace d) :
    phaseRotateCoordZero θ v =
      (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
        if j = 0 then v j else Complex.exp ((θ : ℂ) * Complex.I) * v j := by rfl

@[simp]
theorem phaseRotateCoordZero_apply_zero {d : ℕ} [NeZero d] (θ : ℝ) (v : ComplexSpace d) :
    phaseRotateCoordZero θ v 0 = v 0 := by
  simp [phaseRotateCoordZero_def]

@[simp]
theorem phaseRotateCoordZero_apply_of_ne_zero {d : ℕ} [NeZero d] (θ : ℝ) (v : ComplexSpace d)
    {j : Fin d} (hj : j ≠ 0) :
    phaseRotateCoordZero θ v j = Complex.exp ((θ : ℂ) * Complex.I) * v j := by
  simp [phaseRotateCoordZero_def, hj]

/-- Rotating coordinates `j ≠ 0` by `e^{iθ}` preserves Euclidean norm. -/
theorem norm_phaseRotateCoordZero {d : ℕ} [NeZero d] (θ : ℝ) (v : ComplexSpace d) :
    ‖phaseRotateCoordZero θ v‖ = ‖v‖ := by
  have hsq : ‖phaseRotateCoordZero θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      rw [phaseRotateCoordZero_apply_zero]
    · rw [phaseRotateCoordZero_apply_of_ne_zero θ v hj, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  nlinarith [norm_nonneg (phaseRotateCoordZero θ v), norm_nonneg v]

/-- Genetic algorithm mutation (Section 4): sort `Φ` by overlap with `Φ 0` and rotate the last
`n - cut` vectors by relative phase `e^{iθ}` on coordinates `j ≠ 0`. -/
noncomputable def gaMutate {d n : ℕ} [NeZero d] (Φ : Fin n → ComplexSpace d) (cut : ℕ)
    (θ : ℝ) : Fin n → ComplexSpace d :=
  fun i =>
    if i.1 < cut then sortByReferenceOverlap Φ i
    else phaseRotateCoordZero θ (sortByReferenceOverlap Φ i)

theorem gaMutate_def {d n : ℕ} [NeZero d] (Φ : Fin n → ComplexSpace d) (cut : ℕ) (θ : ℝ) :
    gaMutate Φ cut θ =
      fun i =>
        if i.1 < cut then sortByReferenceOverlap Φ i
        else phaseRotateCoordZero θ (sortByReferenceOverlap Φ i) := by rfl

@[simp]
theorem gaMutate_apply {d n : ℕ} [NeZero d] (Φ : Fin n → ComplexSpace d) (cut : ℕ) (θ : ℝ)
    (i : Fin n) :
    gaMutate Φ cut θ i =
      if i.1 < cut then sortByReferenceOverlap Φ i
      else phaseRotateCoordZero θ (sortByReferenceOverlap Φ i) := by rfl

/-- Genetic algorithm mutation preserves unit norms. -/
theorem isUnitNormVectors_gaMutate {d n : ℕ} [NeZero d] {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (cut : ℕ) (θ : ℝ) :
    IsUnitNormVectors (gaMutate Φ cut θ) := by
  rw [isUnitNormVectors_iff]
  intro i
  rw [gaMutate_apply]
  split_ifs
  · exact (isUnitNormVectors_sortByReferenceOverlap hΦ).norm_eq_one i
  · rw [norm_phaseRotateCoordZero]
    exact (isUnitNormVectors_sortByReferenceOverlap hΦ).norm_eq_one i

/-- For a gauge-fixed configuration `Φ`, mutation preserves the overlap `|⟨φ_0 | φ_i⟩|` of every
sorted vector with the reference vector `Φ 0`. -/
theorem overlap_zero_gaMutate_eq {d n : ℕ} [NeZero d] [NeZero n] {Φ : Fin n → ComplexSpace d}
    (hΦ : IsGaugeFixedFrame Φ) (cut : ℕ) (θ : ℝ) (i : Fin n) :
    overlap (Φ 0) (gaMutate Φ cut θ i) = overlap (Φ 0) (sortByReferenceOverlap Φ i) := by
  rcases hΦ with ⟨_, h0, _⟩
  rw [gaMutate_apply]
  split_ifs with hcut
  · rfl
  · rw [overlap_def, overlap_def, h0]
    congr 1
    simp only [EuclideanSpace.inner_single_left, phaseRotateCoordZero_apply_zero]

/-- Fixed population size in Section 4 (`20` candidate frames). -/
def gaPopulationSize : ℕ := 20

/-- Fixed number of selected parents per generation (`4`). -/
def gaNumParents : ℕ := 4

/-- Fixed number of crossover children generated per generation (`12`). -/
def gaNumCrossovers : ℕ := 12

/-- Fixed number of mutated children generated per generation (`4`). -/
def gaNumMutations : ℕ := 4

/-- A population of `20` candidate frames in `ℂ^d`. -/
abbrev GAPopulation (d n : ℕ) : Type := Fin 20 → (Fin n → ComplexSpace d)

/-- Best fitness `max_{k} F(Φ^k)` across a population of `20` frames. -/
noncomputable def bestFitness {d n : ℕ} (s : ℝ) (pop : GAPopulation d n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 20 => gaFitness s (pop k)

theorem bestFitness_def {d n : ℕ} (s : ℝ) (pop : GAPopulation d n) :
    bestFitness s pop =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 20 => gaFitness s (pop k) := by rfl

theorem le_bestFitness {d n : ℕ} (s : ℝ) (pop : GAPopulation d n) (k : Fin 20) :
    gaFitness s (pop k) ≤ bestFitness s pop :=
  Finset.le_sup' (fun j : Fin 20 => gaFitness s (pop j)) (Finset.mem_univ k)

/-- Population sorted in descending order of fitness `gaFitness s`. -/
noncomputable def sortedPopulation {d n : ℕ} (s : ℝ) (pop : GAPopulation d n) :
    GAPopulation d n :=
  pop ∘ Tuple.sort fun k : Fin 20 => toLex (-gaFitness s (pop k), k)

/-- The `0`-th individual of `sortedPopulation s pop` achieves `bestFitness s pop`. -/
theorem gaFitness_sortedPopulation_zero_eq_bestFitness {d n : ℕ} (s : ℝ)
    (pop : GAPopulation d n) :
    gaFitness s (sortedPopulation s pop 0) = bestFitness s pop := by
  let f : Fin 20 → Lex (ℝ × Fin 20) := fun k => toLex (-gaFitness s (pop k), k)
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  apply le_antisymm
  · exact le_bestFitness s pop (σ 0)
  · rw [bestFitness_def, Finset.sup'_le_iff]
    intro k _
    have hle : f (σ 0) ≤ f k := by
      simpa [Function.comp_apply] using hmono (Fin.zero_le (σ.symm k))
    dsimp only [f] at hle
    simp only [Prod.Lex.le_iff, ofLex_toLex] at hle
    change gaFitness s (pop k) ≤ gaFitness s (pop (σ 0))
    rcases hle with hlt | ⟨heq, _⟩
    · linarith
    · linarith

/-- Greedy fitness-gap parent selection (Section 4): starting from the fittest individual `0` in
`sortedPopulation s pop`, select the next index `j > prev` whose fitness is at least
`ΔF = |α_div * F_max|` smaller than `prev`, falling back to the next sorted index if fewer than
four individuals satisfy the gap. -/
noncomputable def nextParentIndex {d n : ℕ} (s α_div : ℝ) (pop : GAPopulation d n)
    (prev : Fin 20) : Fin 20 := by
  classical
  let sp := sortedPopulation s pop
  let gap := |α_div * gaFitness s (sp 0)|
  let cand := Finset.univ.filter fun j : Fin 20 =>
    prev < j ∧ gaFitness s (sp j) ≤ gaFitness s (sp prev) - gap
  exact if h : cand.Nonempty then cand.min' h else ⟨min (prev.1 + 1) 19, by omega⟩

/-- Select the `4` parent indices from `sortedPopulation s pop`. -/
noncomputable def selectParentIndices {d n : ℕ} (s α_div : ℝ) (pop : GAPopulation d n) :
    Fin 4 → Fin 20
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => nextParentIndex s α_div pop 0
  | ⟨2, _⟩ => nextParentIndex s α_div pop (nextParentIndex s α_div pop 0)
  | ⟨3, _⟩ =>
      nextParentIndex s α_div pop (nextParentIndex s α_div pop (nextParentIndex s α_div pop 0))

/-- Enumeration of the `12` ordered pairs `(a, b)` of distinct parents `a ≠ b` in `Fin 4`
(Step 5 of Section 4). -/
def orderedParentPairs : Fin 12 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (2, 0)
  | ⟨7, _⟩ => (2, 1)
  | ⟨8, _⟩ => (2, 3)
  | ⟨9, _⟩ => (3, 0)
  | ⟨10, _⟩ => (3, 1)
  | ⟨11, _⟩ => (3, 2)

theorem orderedParentPairs_ne (k : Fin 12) :
    (orderedParentPairs k).1 ≠ (orderedParentPairs k).2 := by
  fin_cases k <;> decide

/-- One full elitist memetic generation step (Steps 3–7 of Section 4):
select `4` parents respecting the fitness gap `α_div`, apply local optimization `localOpt` to
each parent, form `12` crossover children from all ordered distinct parent pairs and `4` mutated
children from the `4` parents, and combine the `4` optimized parents with the `16` children into
the next `20`-individual population. -/
noncomputable def gaGenerationStep {d n : ℕ} [NeZero d]
    (s α_div : ℝ)
    (localOpt : (Fin n → ComplexSpace d) → (Fin n → ComplexSpace d))
    (crossoverCuts : Fin 12 → ℕ)
    (mutationCuts : Fin 4 → ℕ)
    (mutationAngles : Fin 4 → ℝ)
    (pop : GAPopulation d n) : GAPopulation d n :=
  let sp := sortedPopulation s pop
  let pidx := selectParentIndices s α_div pop
  let parents : Fin 4 → (Fin n → ComplexSpace d) := fun a => localOpt (sp (pidx a))
  fun k =>
    if h4 : k.1 < 4 then
      parents ⟨k.1, h4⟩
    else if h16 : k.1 < 16 then
      let pair := orderedParentPairs ⟨k.1 - 4, by omega⟩
      gaCrossover (parents pair.1) (parents pair.2) (crossoverCuts ⟨k.1 - 4, by omega⟩)
    else
      let m : Fin 4 := ⟨k.1 - 16, by omega⟩
      gaMutate (parents m) (mutationCuts m) (mutationAngles m)

/-- If every individual in `pop` has unit-norm vectors and `localOpt` preserves unit norms,
then every individual in `gaGenerationStep ... pop` has unit-norm vectors. -/
theorem isUnitNormVectors_gaGenerationStep {d n : ℕ} [NeZero d]
    (s α_div : ℝ)
    {localOpt : (Fin n → ComplexSpace d) → (Fin n → ComplexSpace d)}
    (hlocal : ∀ Φ : Fin n → ComplexSpace d, IsUnitNormVectors Φ → IsUnitNormVectors (localOpt Φ))
    (crossoverCuts : Fin 12 → ℕ) (mutationCuts : Fin 4 → ℕ) (mutationAngles : Fin 4 → ℝ)
    {pop : GAPopulation d n} (hpop : ∀ k : Fin 20, IsUnitNormVectors (pop k)) :
    ∀ k : Fin 20, IsUnitNormVectors
      (gaGenerationStep s α_div localOpt crossoverCuts mutationCuts mutationAngles pop k) := by
  have hsp : ∀ k : Fin 20, IsUnitNormVectors (sortedPopulation s pop k) := fun k => hpop _
  have hpar : ∀ a : Fin 4, IsUnitNormVectors
      (localOpt (sortedPopulation s pop (selectParentIndices s α_div pop a))) :=
    fun a => hlocal _ (hsp _)
  intro k
  dsimp only [gaGenerationStep]
  split_ifs with h4 h16
  · exact hpar ⟨k.1, h4⟩
  · exact isUnitNormVectors_gaCrossover (hpar _) (hpar _) _
  · exact isUnitNormVectors_gaMutate (hpar _) _ _

/-- Elitist survival monotonicity (Section 4): whenever local optimization does not decrease the
fitness of the fittest parent (`localOpt = id` or any ascent/descent local optimizer), the best
fitness of the population never decreases across a generation step. -/
theorem bestFitness_le_gaGenerationStep {d n : ℕ} [NeZero d]
    (s α_div : ℝ)
    {localOpt : (Fin n → ComplexSpace d) → (Fin n → ComplexSpace d)}
    (hlocal : ∀ Φ : Fin n → ComplexSpace d, gaFitness s Φ ≤ gaFitness s (localOpt Φ))
    (crossoverCuts : Fin 12 → ℕ) (mutationCuts : Fin 4 → ℕ) (mutationAngles : Fin 4 → ℝ)
    (pop : GAPopulation d n) :
    bestFitness s pop ≤
      bestFitness s
        (gaGenerationStep s α_div localOpt crossoverCuts mutationCuts mutationAngles pop) := by
  have h0 : gaGenerationStep s α_div localOpt crossoverCuts mutationCuts mutationAngles pop 0 =
      localOpt (sortedPopulation s pop 0) := by
    simp [gaGenerationStep, selectParentIndices]
  calc
    bestFitness s pop = gaFitness s (sortedPopulation s pop 0) :=
      (gaFitness_sortedPopulation_zero_eq_bestFitness s pop).symm
    _ ≤ gaFitness s (localOpt (sortedPopulation s pop 0)) :=
      hlocal (sortedPopulation s pop 0)
    _ = gaFitness s
          (gaGenerationStep s α_div localOpt crossoverCuts mutationCuts mutationAngles pop 0) := by
      rw [h0]
    _ ≤ bestFitness s
          (gaGenerationStep s α_div localOpt crossoverCuts mutationCuts mutationAngles pop) :=
      le_bestFitness s _ 0

/-! ### 3. Uniformity Metrics: Mesh Norm and Normalized Voronoi Share -/

/-- Mesh norm `ρ(Φ_{d,n}) = min_{‖ψ‖ = 1} max_{k} |⟨ψ | φ_k⟩|` (Eq. (20); `0` if `n = 0`). -/
noncomputable def meshNorm {d n : ℕ} (Φ : Fin n → ComplexSpace d) : ℝ :=
  if hn : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    sInf ((fun ψ : ComplexSpace d =>
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) ''
        Metric.sphere (0 : ComplexSpace d) 1)
  else 0

theorem meshNorm_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    meshNorm Φ =
      if hn : 0 < n then
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        sInf ((fun ψ : ComplexSpace d =>
          Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) ''
            Metric.sphere (0 : ComplexSpace d) 1)
      else 0 := by rfl

theorem meshNorm_eq_sInf {d n : ℕ} [NeZero n] (Φ : Fin n → ComplexSpace d) :
    meshNorm Φ =
      sInf ((fun ψ : ComplexSpace d =>
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) ''
          Metric.sphere (0 : ComplexSpace d) 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [meshNorm_def, hn, ↓reduceDIte]

private lemma bddBelow_meshNorm_image {d n : ℕ} [NeZero n] (Φ : Fin n → ComplexSpace d) :
    BddBelow ((fun ψ : ComplexSpace d =>
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) ''
        Metric.sphere (0 : ComplexSpace d) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact le_trans (overlap_nonneg ψ (Φ 0))
    (Finset.le_sup' (fun k : Fin n => overlap ψ (Φ k)) (Finset.mem_univ 0))

/-- The mesh norm is always nonnegative. -/
@[simp]
theorem meshNorm_nonneg {d n : ℕ} (Φ : Fin n → ComplexSpace d) : 0 ≤ meshNorm Φ := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨by omega⟩
    rw [meshNorm_eq_sInf]
    by_cases hd : 0 < d
    · have : NeZero d := ⟨by omega⟩
      have hne : ((fun ψ : ComplexSpace d =>
          Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) ''
            Metric.sphere (0 : ComplexSpace d) 1).Nonempty :=
        ⟨_, ⟨EuclideanSpace.single 0 1, by simp, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨ψ, _, rfl⟩
      exact le_trans (overlap_nonneg ψ (Φ 0))
        (Finset.le_sup' (fun k : Fin n => overlap ψ (Φ k)) (Finset.mem_univ 0))
    · have hemp : Metric.sphere (0 : ComplexSpace d) 1 = ∅ := by
        ext ψ
        have hd0 : d = 0 := by omega
        subst hd0
        simp [Subsingleton.elim ψ 0]
      simp [hemp]
  · simp [meshNorm_def, hn]

/-- For unit-norm vectors `Φ`, the mesh norm is at most `1`. -/
theorem meshNorm_le_one {d n : ℕ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    meshNorm Φ ≤ 1 := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨by omega⟩
    rw [meshNorm_eq_sInf]
    by_cases hd : 0 < d
    · have : NeZero d := ⟨by omega⟩
      let ψ₀ : ComplexSpace d := EuclideanSpace.single 0 1
      have hψ₀ : ψ₀ ∈ Metric.sphere (0 : ComplexSpace d) 1 := by
        simp [ψ₀]
      refine csInf_le_of_le (bddBelow_meshNorm_image Φ) ⟨ψ₀, hψ₀, rfl⟩ ?_
      rw [Finset.sup'_le_iff]
      intro k _
      exact overlap_le_one (by simpa using hψ₀) (hΦ.norm_eq_one k)
    · have hemp : Metric.sphere (0 : ComplexSpace d) 1 = ∅ := by
        ext ψ
        have hd0 : d = 0 := by omega
        subst hd0
        simp [Subsingleton.elim ψ 0]
      simp [hemp]
  · simp [meshNorm_def, hn]

/-- **Case-1 Erratum (`eq:meshnorm`, `main_v2.tex:419`, `arXiv:2504.21084v2`)**:
Eq. (20) in the source omits the unit-norm sphere constraint `‖ψ‖ = 1`, writing
`min_{|ψ⟩ ∈ ℂ^d} max_k |⟨ψ | φ_k⟩|` (alongside the index range typo `k < 1 < N` for
`1 ≤ k ≤ N`). Without `‖ψ‖ = 1`, setting `ψ = 0` gives `max_k |⟨0 | φ_k⟩| = 0`, so the infimum
over all `ψ : ℂ^d` is identically `0` for every `[NeZero n]` and every `Φ : Fin n → ℂ^d`.
`meshNorm` restores the sphere constraint `ψ ∈ Metric.sphere 0 1`. -/
theorem sInf_unconstrained_meshNorm_eq_zero {d n : ℕ} [NeZero n]
    (Φ : Fin n → ComplexSpace d) :
    sInf (Set.range fun ψ : ComplexSpace d =>
      (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty fun k : Fin n =>
        overlap ψ (Φ k)) = 0 := by
  let g : ComplexSpace d → ℝ := fun ψ =>
    (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)
  have hg_nonneg : ∀ ψ : ComplexSpace d, 0 ≤ g ψ := fun ψ =>
    le_trans (overlap_nonneg ψ (Φ 0))
      (Finset.le_sup' (fun k : Fin n => overlap ψ (Φ k)) (Finset.mem_univ 0))
  have hg0 : g 0 = 0 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      rw [overlap_def, inner_zero_left, norm_zero]
    · exact hg_nonneg 0
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨ψ, rfl⟩; exact hg_nonneg ψ⟩ ⟨0, hg0⟩
  · refine le_csInf (Set.range_nonempty g) ?_
    rintro _ ⟨ψ, rfl⟩
    exact hg_nonneg ψ

/-- Compactness attainment of the mesh norm (Eq. (20)): for `1 ≤ d` and `1 ≤ n`, there exists a
unit vector `ψ ∈ ℂ^d` attaining `max_k |⟨ψ | φ_k⟩| = ρ(Φ)`. -/
theorem exists_unit_vector_eq_meshNorm {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (Φ : Fin n → ComplexSpace d) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ∃ ψ : ComplexSpace d, ‖ψ‖ = 1 ∧
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)) = meshNorm Φ := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let g : ComplexSpace d → ℝ := fun ψ =>
    (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)
  have hcont : Continuous g := by
    have hcont_k : ∀ k : Fin n, Continuous fun ψ : ComplexSpace d => overlap ψ (Φ k) := by
      intro k
      simp_rw [overlap_def]
      exact (continuous_id.inner continuous_const).norm
    have hsub : ∀ s : Finset (Fin n), (hs : s.Nonempty) →
        Continuous fun ψ : ComplexSpace d => s.sup' hs fun k => overlap ψ (Φ k) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro hs
        exact False.elim (Finset.not_nonempty_empty hs)
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun ψ : ComplexSpace d =>
              (insert a s).sup' (Finset.insert_nonempty a s) fun k => overlap ψ (Φ k)) =
              fun ψ => max (overlap ψ (Φ a)) (s.sup' hs fun k => overlap ψ (Φ k)) := by
            ext ψ
            exact Finset.sup'_insert hs (fun k => overlap ψ (Φ k))
          rw [heq]
          exact (hcont_k a).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          simpa using hcont_k a
    exact hsub Finset.univ Finset.univ_nonempty
  have hcomp : IsCompact (Metric.sphere (0 : ComplexSpace d) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ComplexSpace d) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  obtain ⟨ψ, hψ_mem, hψ_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hψ_norm : ‖ψ‖ = 1 := by simpa using hψ_mem
  refine ⟨ψ, hψ_norm, ?_⟩
  rw [meshNorm_eq_sInf]
  apply le_antisymm
  · refine le_csInf (hne.image g) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact hψ_min hφ
  · exact csInf_le (bddBelow_meshNorm_image Φ) ⟨ψ, hψ_mem, rfl⟩

/-- The mesh norm is invariant under global unitary transformations `U`. -/
theorem meshNorm_unitary_invariant {d n : ℕ} (U : ComplexSpace d ≃ₗᵢ[ℂ] ComplexSpace d)
    (Φ : Fin n → ComplexSpace d) :
    meshNorm (fun k => U (Φ k)) = meshNorm Φ := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨by omega⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [meshNorm_eq_sInf, meshNorm_eq_sInf]
    congr 1
    ext r
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨U.symm ψ, by simpa using hψ, ?_⟩
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [← overlap_unitary U (U.symm ψ) (Φ k), LinearIsometryEquiv.apply_symm_apply]
        exact Finset.le_sup' (fun j : Fin n => overlap ψ (U (Φ j))) (Finset.mem_univ k)
      · rw [Finset.sup'_le_iff]
        intro k _
        have heq : overlap ψ (U (Φ k)) = overlap (U.symm ψ) (Φ k) := by
          rw [← overlap_unitary U (U.symm ψ) (Φ k), LinearIsometryEquiv.apply_symm_apply]
        rw [heq]
        exact Finset.le_sup' (fun j : Fin n => overlap (U.symm ψ) (Φ j)) (Finset.mem_univ k)
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨U ψ, by simpa using hψ, ?_⟩
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [overlap_unitary]
        exact Finset.le_sup' (fun j : Fin n => overlap ψ (Φ j)) (Finset.mem_univ k)
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [← overlap_unitary U ψ (Φ k)]
        exact Finset.le_sup' (fun j : Fin n => overlap (U ψ) (U (Φ j))) (Finset.mem_univ k)
  · simp [meshNorm_def, hn]

/-- The mesh norm is invariant under individual phase rotations `θ k • Φ k` (`‖θ k‖ = 1`). -/
theorem meshNorm_phase_invariant {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    {θ : Fin n → ℂ} (hθ : ∀ k : Fin n, ‖θ k‖ = 1) :
    meshNorm (fun k => θ k • Φ k) = meshNorm Φ := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨by omega⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [meshNorm_eq_sInf, meshNorm_eq_sInf]
    congr 1
    ext r
    simp only [Set.mem_image]
    refine exists_congr fun ψ => and_congr_right fun _ => ?_
    have hpt : ∀ k : Fin n, overlap ψ (θ k • Φ k) = overlap ψ (Φ k) := by
      intro k
      have h1 : overlap ((1 : ℂ) • ψ) (θ k • Φ k) = overlap ψ (Φ k) :=
        overlap_smul_unit ψ (Φ k) norm_one (hθ k)
      simpa using h1
    have hsup : ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
          fun k : Fin n => overlap ψ (θ k • Φ k)) =
        (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
          fun k : Fin n => overlap ψ (Φ k) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [hpt k]
        exact Finset.le_sup' (fun j : Fin n => overlap ψ (Φ j)) (Finset.mem_univ k)
      · rw [Finset.sup'_le_iff]
        intro k _
        rw [← hpt k]
        exact Finset.le_sup' (fun j : Fin n => overlap ψ (θ j • Φ j)) (Finset.mem_univ k)
    rw [hsup]
  · simp [meshNorm_def, hn]

/-- Lower bound `√(A / n) ≤ ρ(Φ)` on the mesh norm of any finite frame `Φ` with lower frame bound
`A > 0` in dimension `1 ≤ d`. -/
theorem sqrt_div_le_meshNorm_of_isFiniteFrame {d n : ℕ} (hd : 1 ≤ d)
    {Φ : Fin n → ComplexSpace d} {A B : ℝ} (hframe : IsFiniteFrame Φ A B) :
    Real.sqrt (A / (n : ℝ)) ≤ meshNorm Φ := by
  rw [isFiniteFrame_iff] at hframe
  rcases hframe with ⟨hdn, _, _, hbound⟩
  have hn : 1 ≤ n := le_trans hd hdn
  obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_unit_vector_eq_meshNorm hd hn Φ
  have : NeZero n := ⟨by omega⟩
  rw [← hψ_eq]
  set M := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty fun k : Fin n => overlap ψ (Φ k)
  have hM_nonneg : 0 ≤ M :=
    le_trans (overlap_nonneg ψ (Φ 0))
      (Finset.le_sup' (fun k : Fin n => overlap ψ (Φ k)) (Finset.mem_univ 0))
  have hsum_le : ∑ k : Fin n, overlap ψ (Φ k) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc
      ∑ k : Fin n, overlap ψ (Φ k) ^ 2 ≤ ∑ _k : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact pow_le_pow_left₀ (overlap_nonneg _ _)
          (Finset.le_sup' (fun j : Fin n => overlap ψ (Φ j)) (Finset.mem_univ k)) 2
      _ = (n : ℝ) * M ^ 2 := by
        simp
  have hA_le : A ≤ (n : ℝ) * M ^ 2 := by
    have h1 := (hbound ψ).1
    rw [hψ_norm, one_pow, mul_one] at h1
    exact le_trans h1 hsum_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : A / (n : ℝ) ≤ M ^ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  calc
    Real.sqrt (A / (n : ℝ)) ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = M := Real.sqrt_sq hM_nonneg

/-- Projective line `[φ_j] ∈ ℙ ℂ (ℂ^d)` corresponding to the `j`-th vector of `Φ` (defaulting to
`[e_0]` if `Φ j = 0`). -/
noncomputable def lineOf {d n : ℕ} [NeZero d] (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    ℙ ℂ (ComplexSpace d) :=
  if hj : Φ j ≠ 0 then
    Projectivization.mk ℂ (Φ j) hj
  else
    Projectivization.mk ℂ (EuclideanSpace.single 0 1) (by
      intro h0
      have h1 := congrArg (fun v : ComplexSpace d => v 0) h0
      simp at h1)

theorem lineOf_def {d n : ℕ} [NeZero d] (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    lineOf Φ j =
      if hj : Φ j ≠ 0 then
        Projectivization.mk ℂ (Φ j) hj
      else
        Projectivization.mk ℂ (EuclideanSpace.single 0 1) (by
          intro h0
          have h1 := congrArg (fun v : ComplexSpace d => v 0) h0
          simp at h1) := by rfl

@[simp]
theorem lineOf_of_ne_zero {d n : ℕ} [NeZero d] {Φ : Fin n → ComplexSpace d} {j : Fin n}
    (hj : Φ j ≠ 0) :
    lineOf Φ j = Projectivization.mk ℂ (Φ j) hj := by
  simp [lineOf_def, hj]

theorem lineOf_of_unitNorm {d n : ℕ} [NeZero d] {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (j : Fin n) :
    lineOf Φ j = Projectivization.mk ℂ (Φ j) (hΦ.ne_zero j) :=
  lineOf_of_ne_zero (hΦ.ne_zero j)

/-- Projective Voronoi cell `Ψ_j ⊆ ℙ ℂ (ℂ^d)` (Eq. (22)) of lines whose Fubini–Study cosine
(overlap) with `[φ_j]` is at least as large as with every `[φ_k]`. -/
def voronoiCell {d n : ℕ} (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    Set (ℙ ℂ (ComplexSpace d)) :=
  {p | ∀ k : Fin n,
    have : NeZero d := ⟨by
      rintro rfl
      exact Projectivization.rep_ne_zero p (Subsingleton.elim _ _)⟩
    Projectivization.fubiniStudyCos p (lineOf Φ k) ≤
      Projectivization.fubiniStudyCos p (lineOf Φ j)}

theorem voronoiCell_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    voronoiCell Φ j =
      {p | ∀ k : Fin n,
        have : NeZero d := ⟨by
          rintro rfl
          exact Projectivization.rep_ne_zero p (Subsingleton.elim _ _)⟩
        Projectivization.fubiniStudyCos p (lineOf Φ k) ≤
          Projectivization.fubiniStudyCos p (lineOf Φ j)} := by rfl

@[simp]
theorem voronoiCell_iff {d n : ℕ} [NeZero d] {Φ : Fin n → ComplexSpace d} {j : Fin n}
    {p : ℙ ℂ (ComplexSpace d)} :
    p ∈ voronoiCell Φ j ↔
      ∀ k : Fin n,
        Projectivization.fubiniStudyCos p (lineOf Φ k) ≤
          Projectivization.fubiniStudyCos p (lineOf Φ j) := Iff.rfl

/-- Unnormalized projective Voronoi share `α_j = μ(Ψ_j)` (Section 4.2.1). -/
noncomputable def voronoiShare {d n : ℕ}
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) : ℝ :=
  @MeasureTheory.Measure.real _ m μProb (voronoiCell Φ j)

theorem voronoiShare_def {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    voronoiShare μProb Φ j = @MeasureTheory.Measure.real _ m μProb (voronoiCell Φ j) := by rfl

@[simp]
theorem voronoiShare_nonneg {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    0 ≤ voronoiShare μProb Φ j :=
  @MeasureTheory.measureReal_nonneg _ m μProb (voronoiCell Φ j)

/-- Normalized projective Voronoi share `β_j = n α_j` (Eq. (21) & Appendix B). -/
noncomputable def normalizedShare {d n : ℕ}
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) : ℝ :=
  (n : ℝ) * voronoiShare μProb Φ j

theorem normalizedShare_def {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    normalizedShare μProb Φ j = (n : ℝ) * voronoiShare μProb Φ j := by rfl

@[simp]
theorem normalizedShare_nonneg {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) (j : Fin n) :
    0 ≤ normalizedShare μProb Φ j :=
  mul_nonneg (Nat.cast_nonneg n) (voronoiShare_nonneg μProb Φ j)

/-- The projective Voronoi cells `Ψ_j` (`j : Fin n`, `1 ≤ n`) cover `ℙ ℂ (ℂ^d)`. -/
theorem iUnion_voronoiCell_eq_univ {d n : ℕ} [NeZero n] (Φ : Fin n → ComplexSpace d) :
    (⋃ j : Fin n, voronoiCell Φ j) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have : NeZero d := ⟨by
    rintro rfl
    exact Projectivization.rep_ne_zero p (Subsingleton.elim _ _)⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin n => Projectivization.fubiniStudyCos p (lineOf Φ k)) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [voronoiCell_iff]
  intro k
  exact hj k (Finset.mem_univ k)

/-- If equidistant bisectors `{p | fubiniStudyCos p [φ_j] = fubiniStudyCos p [φ_k]}` (`j ≠ k`)
have `μProb`-measure zero and Voronoi cells are measurable under a probability measure `μProb`,
then the unnormalized Voronoi shares sum to `1`. -/
theorem sum_voronoiShare_eq_one {d n : ℕ} [NeZero d] [NeZero n]
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    [hmProb : @MeasureTheory.IsProbabilityMeasure _ m μProb]
    (Φ : Fin n → ComplexSpace d)
    (hmeas : ∀ j : Fin n, @MeasurableSet _ m (voronoiCell Φ j))
    (hties : ∀ j k : Fin n, j ≠ k →
      μProb {p : ℙ ℂ (ComplexSpace d) |
        Projectivization.fubiniStudyCos p (lineOf Φ j) =
          Projectivization.fubiniStudyCos p (lineOf Φ k)} = 0) :
    ∑ j : Fin n, voronoiShare μProb Φ j = 1 := by
  have : MeasurableSpace (ℙ ℂ (ComplexSpace d)) := m
  have : MeasureTheory.IsProbabilityMeasure μProb := hmProb
  have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      fun j k => MeasureTheory.AEDisjoint μProb (voronoiCell Φ j) (voronoiCell Φ k) := by
    intro j _ k _ hjk
    rw [MeasureTheory.AEDisjoint]
    refine MeasureTheory.measure_mono_null (fun p hp => ?_) (hties j k hjk)
    rcases hp with ⟨hpj, hpk⟩
    rw [voronoiCell_iff] at hpj hpk
    exact le_antisymm (hpk j) (hpj k)
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin n)), voronoiCell Φ j) = Set.univ := by
    simpa using iUnion_voronoiCell_eq_univ Φ
  have hsum := MeasureTheory.measureReal_biUnion_finset₀ hdisj
    (fun j _ => (hmeas j).nullMeasurableSet)
  rw [hunion, MeasureTheory.probReal_univ] at hsum
  simpa [voronoiShare_def] using hsum.symm

/-- Normalization of the projective Voronoi shares `∑ j, β_j = n` (Eq. (21) & Appendix B). -/
theorem sum_normalizedShare_eq {d n : ℕ} [NeZero d] [NeZero n]
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    [hmProb : @MeasureTheory.IsProbabilityMeasure _ m μProb]
    (Φ : Fin n → ComplexSpace d)
    (hmeas : ∀ j : Fin n, @MeasurableSet _ m (voronoiCell Φ j))
    (hties : ∀ j k : Fin n, j ≠ k →
      μProb {p : ℙ ℂ (ComplexSpace d) |
        Projectivization.fubiniStudyCos p (lineOf Φ j) =
          Projectivization.fubiniStudyCos p (lineOf Φ k)} = 0) :
    ∑ j : Fin n, normalizedShare μProb Φ j = (n : ℝ) := by
  simp only [normalizedShare_def, ← Finset.mul_sum,
    sum_voronoiShare_eq_one μProb Φ hmeas hties, mul_one]

/-- Mean `(1 / n) ∑ j, β_j` of the normalized projective Voronoi shares `{β_j}`
(Section 4.2.1 & Appendix B). -/
noncomputable def shareMean {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, normalizedShare μProb Φ j

theorem shareMean_def {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) :
    shareMean μProb Φ = (n : ℝ)⁻¹ * ∑ j : Fin n, normalizedShare μProb Φ j := by
  simp only [shareMean]

/-- Standard deviation `σ_β = √((1 / n) ∑ j, (β_j - mean(β)) ^ 2)` of the normalized projective
Voronoi shares `{β_j}` (Section 4.2.1 & Appendix B, `main_v2.tex:447`, `563–575`). -/
noncomputable def shareStdDev {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ j : Fin n, (normalizedShare μProb Φ j - shareMean μProb Φ) ^ 2)

theorem shareStdDev_def {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) :
    shareStdDev μProb Φ =
      Real.sqrt ((n : ℝ)⁻¹ *
        ∑ j : Fin n, (normalizedShare μProb Φ j - shareMean μProb Φ) ^ 2) := by
  simp only [shareStdDev]

/-- Under a probability measure assigning measure zero to bisectors and measurability of Voronoi
cells, the mean normalized Voronoi share equals `1`. -/
theorem shareMean_eq_one {d n : ℕ} [NeZero d] [NeZero n]
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    [hmProb : @MeasureTheory.IsProbabilityMeasure _ m μProb]
    (Φ : Fin n → ComplexSpace d)
    (hmeas : ∀ j : Fin n, @MeasurableSet _ m (voronoiCell Φ j))
    (hties : ∀ j k : Fin n, j ≠ k →
      μProb {p : ℙ ℂ (ComplexSpace d) |
        Projectivization.fubiniStudyCos p (lineOf Φ j) =
          Projectivization.fubiniStudyCos p (lineOf Φ k)} = 0) :
    shareMean μProb Φ = 1 := by
  rw [shareMean_def, sum_normalizedShare_eq μProb Φ hmeas hties]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact inv_mul_cancel₀ hn

@[simp]
theorem shareStdDev_nonneg {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) :
    0 ≤ shareStdDev μProb Φ := by
  rw [shareStdDev_def]
  exact Real.sqrt_nonneg _

/-- Formula `σ_β = √((1 / n) ∑ j, (β_j - 1) ^ 2)` when `shareMean μProb Φ = 1`. -/
theorem shareStdDev_eq_sqrt_sum_sub_one_sq {d n : ℕ} [NeZero d] [NeZero n]
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    [hmProb : @MeasureTheory.IsProbabilityMeasure _ m μProb]
    (Φ : Fin n → ComplexSpace d)
    (hmeas : ∀ j : Fin n, @MeasurableSet _ m (voronoiCell Φ j))
    (hties : ∀ j k : Fin n, j ≠ k →
      μProb {p : ℙ ℂ (ComplexSpace d) |
        Projectivization.fubiniStudyCos p (lineOf Φ j) =
          Projectivization.fubiniStudyCos p (lineOf Φ k)} = 0) :
    shareStdDev μProb Φ =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ j : Fin n, (normalizedShare μProb Φ j - 1) ^ 2) := by
  rw [shareStdDev_def, shareMean_eq_one μProb Φ hmeas hties]

/-- The standard deviation `σ_β` vanishes if and only if all normalized Voronoi shares `β_j`
equal their mean `shareMean μProb Φ`. -/
theorem shareStdDev_eq_zero_iff {d n : ℕ} {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    (Φ : Fin n → ComplexSpace d) :
    shareStdDev μProb Φ = 0 ↔
      ∀ j : Fin n, normalizedShare μProb Φ j = shareMean μProb Φ := by
  rw [shareStdDev_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul, Real.sqrt_zero, true_iff]
    intro j
    exact Fin.elim0 j
  · have hsum_nn : 0 ≤ ∑ j : Fin n, (normalizedShare μProb Φ j - shareMean μProb Φ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have harg_nn : 0 ≤ (n : ℝ)⁻¹ *
        ∑ j : Fin n, (normalizedShare μProb Φ j - shareMean μProb Φ) ^ 2 :=
      mul_nonneg hinv_pos.le hsum_nn
    rw [Real.sqrt_eq_zero harg_nn, mul_eq_zero, or_iff_right hinv_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    refine ⟨fun h j => ?_, fun h j _ => ?_⟩
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
    · rw [h j, sub_self, sq, mul_zero]

/-- The standard deviation `σ_β` vanishes if and only if every normalized projective Voronoi
share equals `1` (uniform partition of `ℙ ℂ (ℂ^d)`). -/
theorem shareStdDev_eq_zero_iff_eq_one {d n : ℕ} [NeZero d] [NeZero n]
    {m : MeasurableSpace (ℙ ℂ (ComplexSpace d))}
    (μProb : @MeasureTheory.Measure (ℙ ℂ (ComplexSpace d)) m)
    [hmProb : @MeasureTheory.IsProbabilityMeasure _ m μProb]
    (Φ : Fin n → ComplexSpace d)
    (hmeas : ∀ j : Fin n, @MeasurableSet _ m (voronoiCell Φ j))
    (hties : ∀ j k : Fin n, j ≠ k →
      μProb {p : ℙ ℂ (ComplexSpace d) |
        Projectivization.fubiniStudyCos p (lineOf Φ j) =
          Projectivization.fubiniStudyCos p (lineOf Φ k)} = 0) :
    shareStdDev μProb Φ = 0 ↔ ∀ j : Fin n, normalizedShare μProb Φ j = 1 := by
  rw [shareStdDev_eq_zero_iff, shareMean_eq_one μProb Φ hmeas hties]

end Papers.arxiv_2504_21084

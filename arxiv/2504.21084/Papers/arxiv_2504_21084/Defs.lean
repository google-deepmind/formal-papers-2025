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

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking
public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Maximally Orthogonal Frames in Complex Space

This module formalizes Section 2.1, Section 2.2.1, Section 2.2.5, and Section 4.2.1 definitions
from Sebastián Roca-Jerat and Juan Román-Roche, *A genetic algorithm to generate maximally
orthogonal frames in complex space* (`arXiv:2504.21084v2` / `main_v2.tex`):

- Finite frames, unit-norm frames, and tight frames in `ℂ^d = EuclideanSpace ℂ (Fin d)`
  (Definition 2.1, Eq. (1)), together with exact bridges to `FiniteFrame`
  (`HasBounds`, `IsUnitNorm`, `IsUnitNormFrame`, `IsTight`, `IsUnitNormTight`, `coherence`,
  `IsGrassmannian`) and `InnerProductSpace.IsHilbertFrame`.
- Case-1 Erratum (`eq:framecondition`, `main_v2.tex:116`): `not_exists_unsquared_frameCondition`
  proves that no configuration satisfies Eq. (1) verbatim with unsquared `‖v‖`.
- Pairwise overlap `|⟪Φ i, Φ j⟫_ℂ|`, general overlap energy `E_W(Φ)` (Eq. (2)), and maximally
  orthogonal frames `IsMaximallyOrthogonalFrame W Φ` (`\bar{Φ}_{d,n}[W]`).
- Weighting functions: `p`-frame potential `FP_p(Φ)` (Eq. (5)), chordal/trace distance `D(x)`
  (Eq. (6)) and its factor-of-`2` bridge to `Projectivization.fubiniStudyChordalDist`,
  projective Riesz `s`-energy `RE_s(Φ)` (Eq. (7)), and its `ε`-truncated version.
- Frame coherence `μ(Φ)` (Eq. (11)), Grassmannian frames, and frame looseness `λ(Φ)` (Eq. (19)).
-/

public section

namespace Papers.arxiv_2504_21084

open PaperLib
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-- Abbreviations for the ambient complex inner product space `ℂ^d`. -/
abbrev ComplexSpace (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- A finite collection of `n` vectors in `ℂ^d` has unit norm if `‖Φ i‖ = 1` for every `i`. -/
def IsUnitNormVectors {d n : ℕ} (Φ : Fin n → ComplexSpace d) : Prop :=
  ∀ i : Fin n, ‖Φ i‖ = 1

theorem isUnitNormVectors_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsUnitNormVectors Φ = ∀ i : Fin n, ‖Φ i‖ = 1 := by rfl

@[simp]
theorem isUnitNormVectors_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsUnitNormVectors Φ ↔ ∀ i : Fin n, ‖Φ i‖ = 1 := Iff.rfl

theorem IsUnitNormVectors.norm_eq_one {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (i : Fin n) : ‖Φ i‖ = 1 := hΦ i

theorem IsUnitNormVectors.ne_zero {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (i : Fin n) : Φ i ≠ 0 := by
  intro h0
  have h1 := hΦ.norm_eq_one i
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem IsUnitNormVectors.inner_self_eq_one {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (i : Fin n) : ⟪Φ i, Φ i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hΦ.norm_eq_one i]
  norm_num

/-- Pairwise overlap `|⟨φ_i | φ_j⟩|` between two vectors in `ℂ^d`. -/
noncomputable def overlap {d : ℕ} (u v : ComplexSpace d) : ℝ :=
  ‖⟪u, v⟫_ℂ‖

theorem overlap_def {d : ℕ} (u v : ComplexSpace d) :
    overlap u v = ‖⟪u, v⟫_ℂ‖ := by rfl

@[simp]
theorem overlap_nonneg {d : ℕ} (u v : ComplexSpace d) : 0 ≤ overlap u v :=
  norm_nonneg _

theorem overlap_comm {d : ℕ} (u v : ComplexSpace d) : overlap u v = overlap v u := by
  rw [overlap_def, overlap_def, ← inner_conj_symm, RCLike.norm_conj]

@[simp]
theorem overlap_self_of_norm_eq_one {d : ℕ} {u : ComplexSpace d} (hu : ‖u‖ = 1) :
    overlap u u = 1 := by
  rw [overlap_def, inner_self_eq_norm_sq_to_K, hu]
  norm_num

theorem overlap_le_one {d : ℕ} {u v : ComplexSpace d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    overlap u v ≤ 1 := by
  rw [overlap_def]
  calc
    ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    _ = 1 := by rw [hu, hv, mul_one]

theorem overlap_eq_one_iff {d : ℕ} {u v : ComplexSpace d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    overlap u v = 1 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  rw [overlap_def]
  constructor
  · intro h
    have heq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by rw [h, hu, hv, mul_one]
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv
    rw [norm_inner_eq_norm_iff hu0 hv0] at heq
    rcases heq with ⟨r, _, hrv⟩
    have hr1 : ‖r‖ = 1 := by
      have hnorm := congrArg norm hrv
      rw [hv, norm_smul, hu, mul_one] at hnorm
      exact hnorm.symm
    exact ⟨r, hr1, hrv⟩
  · rintro ⟨c, hc, rfl⟩
    rw [inner_smul_right, norm_mul, hc, inner_self_eq_norm_sq_to_K, hu]
    norm_num

theorem overlap_smul_unit {d : ℕ} (u v : ComplexSpace d) {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    overlap (a • u) (b • v) = overlap u v := by
  rw [overlap_def, overlap_def, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, ha, hb, one_mul, one_mul]

theorem overlap_unitary {d : ℕ} (U : ComplexSpace d ≃ₗᵢ[ℂ] ComplexSpace d)
    (u v : ComplexSpace d) :
    overlap (U u) (U v) = overlap u v := by
  rw [overlap_def, overlap_def, LinearIsometryEquiv.inner_map_map]

theorem overlap_eq_fubiniStudyCos {d : ℕ} {u v : ComplexSpace d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
    let hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    overlap u v = Projectivization.fubiniStudyCos
      (Projectivization.mk ℂ u hu0) (Projectivization.mk ℂ v hv0) := by
  intro hu0 hv0
  rw [overlap_def, Projectivization.fubiniStudyCos_mk_of_norm_eq_one hu hv]

/-- Definition 2.1 (`def:frame`, Eq. (1)): a family `Φ : Fin n → ℂ^d` with `d ≤ n` is a finite
frame with frame bounds `0 < A ≤ B` if `A * ‖v‖^2 ≤ ∑ i, |⟨v | φ_i⟩|^2 ≤ B * ‖v‖^2` for all `v`. -/
def IsFiniteFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A B : ℝ) : Prop :=
  d ≤ n ∧ 0 < A ∧ A ≤ B ∧
    ∀ v : ComplexSpace d,
      A * ‖v‖ ^ 2 ≤ ∑ i : Fin n, overlap v (Φ i) ^ 2 ∧
      ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ B * ‖v‖ ^ 2

theorem isFiniteFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A B : ℝ) :
    IsFiniteFrame Φ A B =
      (d ≤ n ∧ 0 < A ∧ A ≤ B ∧
        ∀ v : ComplexSpace d,
          A * ‖v‖ ^ 2 ≤ ∑ i : Fin n, overlap v (Φ i) ^ 2 ∧
          ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ B * ‖v‖ ^ 2) := by rfl

@[simp]
theorem isFiniteFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} {A B : ℝ} :
    IsFiniteFrame Φ A B ↔
      d ≤ n ∧ 0 < A ∧ A ≤ B ∧
        ∀ v : ComplexSpace d,
          A * ‖v‖ ^ 2 ≤ ∑ i : Fin n, overlap v (Φ i) ^ 2 ∧
          ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ B * ‖v‖ ^ 2 := Iff.rfl

/-- Equivalence between `IsFiniteFrame` and `InnerProductSpace.IsHilbertFrame` when `d ≤ n`. -/
theorem isFiniteFrame_iff_isHilbertFrame {d n : ℕ} (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} {A B : ℝ} :
    IsFiniteFrame Φ A B ↔ InnerProductSpace.IsHilbertFrame ℂ Φ A B := by
  have hsum : ∀ v : ComplexSpace d,
      (∑ i : Fin n, ‖⟪Φ i, v⟫_ℂ‖ ^ 2) = ∑ i : Fin n, overlap v (Φ i) ^ 2 := by
    intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [overlap_comm, overlap_def]
  rw [isFiniteFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨fun ⟨_, hA, hAB, h⟩ => ⟨hA, hAB, fun v => ?_⟩,
    fun ⟨hA, hAB, h⟩ => ⟨hdn, hA, hAB, fun v => ?_⟩⟩
  · refine ⟨Summable.of_finite, ?_, ?_⟩
    · rw [tsum_fintype, hsum]; exact (h v).1
    · rw [tsum_fintype, hsum]; exact (h v).2
  · obtain ⟨_, h1, h2⟩ := h v
    rw [tsum_fintype, hsum] at h1 h2
    exact ⟨h1, h2⟩

/-- A unit-norm frame (Section 2.1): a finite frame whose vectors all have unit norm. -/
def IsUnitNormFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) : Prop :=
  IsUnitNormVectors Φ ∧ ∃ A B : ℝ, IsFiniteFrame Φ A B

theorem isUnitNormFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsUnitNormFrame Φ = (IsUnitNormVectors Φ ∧ ∃ A B : ℝ, IsFiniteFrame Φ A B) := by rfl

@[simp]
theorem isUnitNormFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsUnitNormFrame Φ ↔ IsUnitNormVectors Φ ∧ ∃ A B : ℝ, IsFiniteFrame Φ A B := Iff.rfl

/-- A tight frame (Section 2.1, `A = B` in Eq. (1)). -/
def IsTightFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A : ℝ) : Prop :=
  IsFiniteFrame Φ A A

theorem isTightFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A : ℝ) :
    IsTightFrame Φ A = IsFiniteFrame Φ A A := by rfl

@[simp]
theorem isTightFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} {A : ℝ} :
    IsTightFrame Φ A ↔ IsFiniteFrame Φ A A := Iff.rfl

/-- A tight unit-norm frame (Section 2.2.4). -/
def IsTightUnitNormFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A : ℝ) : Prop :=
  IsUnitNormVectors Φ ∧ IsTightFrame Φ A

theorem isTightUnitNormFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) (A : ℝ) :
    IsTightUnitNormFrame Φ A = (IsUnitNormVectors Φ ∧ IsTightFrame Φ A) := by rfl

@[simp]
theorem isTightUnitNormFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} {A : ℝ} :
    IsTightUnitNormFrame Φ A ↔ IsUnitNormVectors Φ ∧ IsTightFrame Φ A := Iff.rfl

/-- General overlap energy `E_W(Φ_{d,n}) = ∑_{i ≠ j} W(|⟨φ_i | φ_j⟩|)` (Eq. (2)). -/
noncomputable def overlapEnergy {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, W (overlap (Φ i) (Φ j))

theorem overlapEnergy_def {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d) :
    overlapEnergy W Φ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, W (overlap (Φ i) (Φ j)) := by rfl

theorem overlapEnergy_phase_invariant {d n : ℕ} (W : ℝ → ℝ)
    (Φ : Fin n → ComplexSpace d) {θ : Fin n → ℂ} (hθ : ∀ i, ‖θ i‖ = 1) :
    overlapEnergy W (fun i => θ i • Φ i) = overlapEnergy W Φ := by
  simp only [overlapEnergy_def, overlap_smul_unit _ _ (hθ _) (hθ _)]

theorem overlapEnergy_unitary_invariant {d n : ℕ} (W : ℝ → ℝ)
    (U : ComplexSpace d ≃ₗᵢ[ℂ] ComplexSpace d) (Φ : Fin n → ComplexSpace d) :
    overlapEnergy W (fun i => U (Φ i)) = overlapEnergy W Φ := by
  simp only [overlapEnergy_def, overlap_unitary]

/-- Maximally orthogonal frame `Φ̄_{d,n}[W]` (Section 2.1): a unit-norm `n`-tuple in `ℂ^d`
minimizing `E_W` among all unit-norm `n`-tuples. -/
def IsMaximallyOrthogonalFrame {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d) : Prop :=
  IsUnitNormVectors Φ ∧
    ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ → overlapEnergy W Φ ≤ overlapEnergy W Ψ

theorem isMaximallyOrthogonalFrame_def {d n : ℕ} (W : ℝ → ℝ) (Φ : Fin n → ComplexSpace d) :
    IsMaximallyOrthogonalFrame W Φ =
      (IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
          overlapEnergy W Φ ≤ overlapEnergy W Ψ) := by rfl

@[simp]
theorem isMaximallyOrthogonalFrame_iff {d n : ℕ} {W : ℝ → ℝ} {Φ : Fin n → ComplexSpace d} :
    IsMaximallyOrthogonalFrame W Φ ↔
      IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
          overlapEnergy W Φ ≤ overlapEnergy W Ψ := Iff.rfl

/-- `p`-frame potential `FP_p(Φ_{d,n}) = ∑_{i ≠ j} |⟨φ_i | φ_j⟩|^{2p}` (Eq. (5)). -/
noncomputable def framePotential {d n : ℕ} (p : ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  overlapEnergy (fun x => x ^ (2 * p)) Φ

theorem framePotential_def {d n : ℕ} (p : ℝ) (Φ : Fin n → ComplexSpace d) :
    framePotential p Φ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (overlap (Φ i) (Φ j)) ^ (2 * p) := by rfl

theorem framePotential_nat {d n : ℕ} (p : ℕ) (Φ : Fin n → ComplexSpace d) :
    framePotential (p : ℝ) Φ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (overlap (Φ i) (Φ j)) ^ (2 * p) := by
  rw [framePotential_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcast : (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_natCast]

theorem framePotential_nonneg {d n : ℕ} (p : ℝ) (Φ : Fin n → ComplexSpace d) :
    0 ≤ framePotential p Φ := by
  rw [framePotential_def]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact Real.rpow_nonneg (overlap_nonneg _ _) _

/-- Trace / chordal distance `D(x) = 2 √(1 - x^2)` on overlaps `x ∈ [0, 1]` (Eq. (6)). -/
noncomputable def chordalDistance (x : ℝ) : ℝ :=
  2 * Real.sqrt (1 - x ^ 2)

theorem chordalDistance_def (x : ℝ) :
    chordalDistance x = 2 * Real.sqrt (1 - x ^ 2) := by rfl

@[simp]
theorem chordalDistance_nonneg (x : ℝ) : 0 ≤ chordalDistance x :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

@[simp]
theorem chordalDistance_zero : chordalDistance 0 = 2 := by
  simp [chordalDistance_def]

@[simp]
theorem chordalDistance_one : chordalDistance 1 = 0 := by
  simp [chordalDistance_def]

theorem chordalDistance_pos_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < chordalDistance x := by
  rw [chordalDistance_def]
  have h1 : x ^ 2 < 1 := by nlinarith
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

/-- Vector chordal distance `D(|φ_i⟩, |φ_j⟩) = 2 √(1 - |⟨φ_i | φ_j⟩|^2)`. -/
noncomputable def vecChordalDistance {d : ℕ} (u v : ComplexSpace d) : ℝ :=
  chordalDistance (overlap u v)

theorem vecChordalDistance_def {d : ℕ} (u v : ComplexSpace d) :
    vecChordalDistance u v = chordalDistance (overlap u v) := by rfl

/-- Projective Riesz `s`-energy `RE_s(Φ_{d,n}) = ∑_{i ≠ j} D(|⟨φ_i | φ_j⟩|)^{-s}` (Eq. (7)). -/
noncomputable def rieszEnergy {d n : ℕ} (s : ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  overlapEnergy (fun x => (chordalDistance x) ^ (-s)) Φ

theorem rieszEnergy_def {d n : ℕ} (s : ℝ) (Φ : Fin n → ComplexSpace d) :
    rieszEnergy s Φ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (chordalDistance (overlap (Φ i) (Φ j))) ^ (-s) := by rfl

/-- `ε`-regularized projective Riesz `s`-energy (Section 2.2.1, clamping `x ≤ 1 - ε`). -/
noncomputable def truncatedRieszEnergy {d n : ℕ} (ε s : ℝ) (Φ : Fin n → ComplexSpace d) : ℝ :=
  overlapEnergy (fun x => (chordalDistance (min x (1 - ε))) ^ (-s)) Φ

theorem truncatedRieszEnergy_def {d n : ℕ} (ε s : ℝ) (Φ : Fin n → ComplexSpace d) :
    truncatedRieszEnergy ε s Φ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (chordalDistance (min (overlap (Φ i) (Φ j)) (1 - ε))) ^ (-s) := by rfl

/-- Off-diagonal index pairs `(i, j)` with `i ≠ j` in `Fin n`. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem offDiagPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs]

theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  have h1 : offDiagPairs n = Finset.univ.biUnion
      (fun i : Fin n => (Finset.univ.erase i).image fun j => (i, j)) := by
    ext ⟨i, j⟩
    simp [offDiagPairs, eq_comm]
  rw [h1, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, smul_eq_mul]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    rcases Finset.mem_image.mp ha with ⟨_, _, h1'⟩
    rcases Finset.mem_image.mp hb with ⟨_, _, h2'⟩
    exact hij ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)

/-- Frame coherence `μ(Φ_{d,n}) = max_{i ≠ j} |⟨φ_i | φ_j⟩|` (Eq. (11); `0` for `n < 2`). -/
noncomputable def coherence {d n : ℕ} (Φ : Fin n → ComplexSpace d) : ℝ :=
  if h : (offDiagPairs n).Nonempty then
    (offDiagPairs n).sup' h fun p => overlap (Φ p.1) (Φ p.2)
  else 0

theorem coherence_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    coherence Φ =
      if h : (offDiagPairs n).Nonempty then
        (offDiagPairs n).sup' h fun p => overlap (Φ p.1) (Φ p.2)
      else 0 := by rfl

theorem coherence_eq_sup' {d n : ℕ} (hn : 2 ≤ n) (Φ : Fin n → ComplexSpace d) :
    coherence Φ =
      (offDiagPairs n).sup' (offDiagPairs_nonempty hn) fun p => overlap (Φ p.1) (Φ p.2) := by
  have hne := offDiagPairs_nonempty hn
  simp only [coherence_def, hne, ↓reduceDIte]

@[simp]
theorem coherence_nonneg {d n : ℕ} (Φ : Fin n → ComplexSpace d) : 0 ≤ coherence Φ := by
  by_cases h : (offDiagPairs n).Nonempty
  · simp only [coherence_def, h, ↓reduceDIte]
    obtain ⟨p, hp⟩ := h
    let f : Fin n × Fin n → ℝ := fun q => overlap (Φ q.1) (Φ q.2)
    exact le_trans (overlap_nonneg _ _) (Finset.le_sup' f hp)
  · simp only [coherence_def, h, ↓reduceDIte, le_rfl]

theorem overlap_le_coherence {d n : ℕ} (Φ : Fin n → ComplexSpace d)
    {i j : Fin n} (hij : i ≠ j) :
    overlap (Φ i) (Φ j) ≤ coherence Φ := by
  have hp : (i, j) ∈ offDiagPairs n := by simp [offDiagPairs, hij]
  have hne : (offDiagPairs n).Nonempty := ⟨(i, j), hp⟩
  simp only [coherence_def, hne, ↓reduceDIte]
  let f : Fin n × Fin n → ℝ := fun q => overlap (Φ q.1) (Φ q.2)
  exact Finset.le_sup' f hp

theorem coherence_le_iff {d n : ℕ} (hn : 2 ≤ n) (Φ : Fin n → ComplexSpace d) {c : ℝ} :
    coherence Φ ≤ c ↔ ∀ i j : Fin n, i ≠ j → overlap (Φ i) (Φ j) ≤ c := by
  rw [coherence_eq_sup' hn, Finset.sup'_le_iff]
  simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

theorem exists_pair_overlap_eq_coherence {d n : ℕ} (hn : 2 ≤ n) (Φ : Fin n → ComplexSpace d) :
    ∃ i j : Fin n, i ≠ j ∧ overlap (Φ i) (Φ j) = coherence Φ := by
  rw [coherence_eq_sup' hn]
  obtain ⟨⟨i, j⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_sup' (offDiagPairs_nonempty hn) (fun q => overlap (Φ q.1) (Φ q.2))
  simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨i, j, hp, heq.symm⟩

theorem coherence_le_one {d n : ℕ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    coherence Φ ≤ 1 := by
  by_cases hn : 2 ≤ n
  · rw [coherence_le_iff hn]
    intro i j _
    exact overlap_le_one (hΦ.norm_eq_one i) (hΦ.norm_eq_one j)
  · have hemp : ¬ (offDiagPairs n).Nonempty := by
      rintro ⟨⟨i, j⟩, hp⟩
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      omega
    simp only [coherence_def, hemp, ↓reduceDIte, zero_le_one]

/-- Grassmannian frame (Section 2.2.5): a unit-norm `n`-tuple minimizing coherence `μ`. -/
def IsGrassmannianFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) : Prop :=
  IsUnitNormVectors Φ ∧
    ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ → coherence Φ ≤ coherence Ψ

theorem isGrassmannianFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsGrassmannianFrame Φ =
      (IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ → coherence Φ ≤ coherence Ψ) := by rfl

@[simp]
theorem isGrassmannianFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsGrassmannianFrame Φ ↔
      IsUnitNormVectors Φ ∧
        ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ → coherence Φ ≤ coherence Ψ := Iff.rfl

/-- Frame looseness `λ(Φ_{d,n}) = FP_1(Φ_{d,n}) - (n^2 / d - n)` (Eq. (19)). -/
noncomputable def looseness {d n : ℕ} (Φ : Fin n → ComplexSpace d) : ℝ :=
  framePotential 1 Φ - ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ))

theorem looseness_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    looseness Φ = framePotential 1 Φ - ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) := by rfl

/-! ### Canonical Upstream Bridges & Erratum for Eq. (1) -/

/-- Exact factor-of-`2` relation between `vecChordalDistance u v` (`D(|⟨u | v⟩|) = 2√(1-|⟨u|v⟩|^2)`)
and `Projectivization.fubiniStudyChordalDist` (`√(1 - |⟨u|v⟩|^2)`) for unit vectors `u, v ∈ ℂ^d`. -/
theorem vecChordalDistance_eq_two_mul_fubiniStudyChordalDist {d : ℕ} {u v : ComplexSpace d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
    let hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    vecChordalDistance u v =
      2 * Projectivization.fubiniStudyChordalDist
        (Projectivization.mk ℂ u hu0) (Projectivization.mk ℂ v hv0) := by
  intro hu0 hv0
  rw [vecChordalDistance_def, chordalDistance_def,
    Projectivization.fubiniStudyChordalDist_mk_of_norm_eq_one hu hv, overlap_def]

/-- Exact equivalence between `IsUnitNormVectors Φ` and `FiniteFrame.IsUnitNorm Φ`. -/
theorem isUnitNormVectors_iff_finiteFrame {d n : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsUnitNormVectors Φ ↔ FiniteFrame.IsUnitNorm Φ := by
  simp only [isUnitNormVectors_iff, FiniteFrame.isUnitNorm_iff]

/-- Exact equivalence between `IsFiniteFrame Φ A B` and `FiniteFrame.HasBounds ℂ A B Φ` when
`d ≤ n`. -/
theorem isFiniteFrame_iff_hasBounds {d n : ℕ} (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} {A B : ℝ} :
    IsFiniteFrame Φ A B ↔ FiniteFrame.HasBounds ℂ A B Φ := by
  rw [isFiniteFrame_iff_isHilbertFrame hdn, FiniteFrame.hasBounds_iff_isHilbertFrame]

/-- Exact equivalence between `IsUnitNormFrame Φ` and `FiniteFrame.IsUnitNormFrame ℂ Φ` when
`d ≤ n`. -/
theorem isUnitNormFrame_iff_finiteFrame {d n : ℕ} (hdn : d ≤ n) {Φ : Fin n → ComplexSpace d} :
    IsUnitNormFrame Φ ↔ FiniteFrame.IsUnitNormFrame ℂ Φ := by
  simp only [isUnitNormFrame_iff, FiniteFrame.isUnitNormFrame_iff, FiniteFrame.isFrame_iff,
    isFiniteFrame_iff_hasBounds hdn, isUnitNormVectors_iff_finiteFrame, and_comm]

/-- Exact equivalence between `IsTightFrame Φ A` and `FiniteFrame.IsTight ℂ A Φ` when `d ≤ n`. -/
theorem isTightFrame_iff_finiteFrame {d n : ℕ} (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} {A : ℝ} :
    IsTightFrame Φ A ↔ FiniteFrame.IsTight ℂ A Φ := by
  rw [isTightFrame_iff, isFiniteFrame_iff_hasBounds hdn, FiniteFrame.isTight_iff_hasBounds_self]

/-- Exact equivalence between `(∃ A, IsTightUnitNormFrame Φ A)` and
`FiniteFrame.IsUnitNormTight ℂ Φ` when `d ≤ n`. -/
theorem exists_isTightUnitNormFrame_iff_finiteFrame {d n : ℕ} (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} :
    (∃ A : ℝ, IsTightUnitNormFrame Φ A) ↔ FiniteFrame.IsUnitNormTight ℂ Φ := by
  simp only [isTightUnitNormFrame_iff, FiniteFrame.isUnitNormTight_iff,
    isTightFrame_iff_finiteFrame hdn, isUnitNormVectors_iff_finiteFrame]
  exact ⟨fun ⟨A, hu, ht⟩ => ⟨⟨A, ht⟩, hu⟩, fun ⟨⟨A, ht⟩, hu⟩ => ⟨A, hu, ht⟩⟩

/-- Exact identity between `coherence Φ` and `FiniteFrame.coherence ℂ Φ`. -/
theorem coherence_eq_finiteFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    coherence Φ = FiniteFrame.coherence ℂ Φ := by
  have hset : offDiagPairs n = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp [offDiagPairs, Finset.mem_offDiag]
  by_cases hne : (offDiagPairs n).Nonempty
  · have hne' : (Finset.univ : Finset (Fin n)).offDiag.Nonempty := hset ▸ hne
    rw [coherence_def, dite_eq_left hne, FiniteFrame.coherence_def, dite_eq_left hne']
    have hcongr : ∀ p ∈ offDiagPairs n,
        overlap (Φ p.1) (Φ p.2) = ‖⟪Φ p.1, Φ p.2⟫_ℂ‖ := fun p _ => rfl
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p hp
      rw [hcongr p hp]
      exact Finset.le_sup' (fun q : Fin n × Fin n => ‖⟪Φ q.1, Φ q.2⟫_ℂ‖) (hset ▸ hp)
    · rw [Finset.sup'_le_iff]
      intro p hp
      have hp' : p ∈ offDiagPairs n := hset.symm ▸ hp
      rw [← hcongr p hp']
      exact Finset.le_sup' (fun q : Fin n × Fin n => overlap (Φ q.1) (Φ q.2)) hp'
  · have hne' : ¬ (Finset.univ : Finset (Fin n)).offDiag.Nonempty := hset ▸ hne
    rw [coherence_def, dite_eq_right hne, FiniteFrame.coherence_def, dite_eq_right hne']

/-- Exact equivalence between `IsGrassmannianFrame Φ` and `FiniteFrame.IsGrassmannian ℂ Φ`
when `1 ≤ d ≤ n`. -/
theorem isGrassmannianFrame_iff_finiteFrame {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} :
    IsGrassmannianFrame Φ ↔ FiniteFrame.IsGrassmannian ℂ Φ := by
  rw [FiniteFrame.isGrassmannian_iff_isUnitNorm_min
    (by simpa [finrank_euclideanSpace_fin] using hd)
    (by simpa [finrank_euclideanSpace_fin] using hdn) Φ,
    isGrassmannianFrame_iff]
  simp only [isUnitNormVectors_iff_finiteFrame, coherence_eq_finiteFrame]

/-- **Case-1 Erratum (`eq:framecondition`, `main_v2.tex:116`, `arXiv:2504.21084v2`)**:
Eq. (1) in the source omits the square on `‖v‖`, writing `A ‖v‖ ≤ ∑ i, |⟨v | φ_i⟩|^2 ≤ B ‖v‖`.
Because the left- and right-hand sides scale linearly in `‖v‖` while the middle sum scales
quadratically, NO family `Φ : Fin n → ℂ^d` (`1 ≤ d`) can satisfy Eq. (1) verbatim when `0 < A`
(for arbitrary `n` and `B`, including `d ≤ n` and `A ≤ B`). `IsFiniteFrame` restores the
standard squared norm `‖v‖ ^ 2`. -/
theorem not_exists_unsquared_frameCondition {d n : ℕ} (hd : 1 ≤ d) {A B : ℝ} (hA : 0 < A) :
    ¬ ∃ Φ : Fin n → ComplexSpace d, ∀ v : ComplexSpace d,
      A * ‖v‖ ≤ ∑ i : Fin n, overlap v (Φ i) ^ 2 ∧
      ∑ i : Fin n, overlap v (Φ i) ^ 2 ≤ B * ‖v‖ := by
  rintro ⟨Φ, hΦ⟩
  let e₀ : ComplexSpace d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let S : ℝ := ∑ i : Fin n, overlap e₀ (Φ i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have h1 := (hΦ e₀).1
    rw [he₀, mul_one] at h1
    change A ≤ S at h1
    linarith
  · let t : ℝ := (max B 0 + 1) / S
    have hnum_pos : 0 < max B 0 + 1 := by positivity
    have ht_pos : 0 < t := div_pos hnum_pos hS_pos
    let v : ComplexSpace d := (t : ℂ) • e₀
    have hv_norm : ‖v‖ = t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
    have hv_sum : (∑ i : Fin n, overlap v (Φ i) ^ 2) = t ^ 2 * S := by
      have hterm : ∀ i : Fin n, overlap v (Φ i) ^ 2 = t ^ 2 * overlap e₀ (Φ i) ^ 2 := by
        intro i
        rw [overlap_def, overlap_def, inner_smul_left, norm_mul, RCLike.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rfl
    have h2 := (hΦ v).2
    rw [hv_sum, hv_norm] at h2
    have htS : t * S = max B 0 + 1 := div_mul_cancel₀ _ hS_pos.ne'
    have ht_le : t * (max B 0 + 1) ≤ t * B := by
      calc
        t * (max B 0 + 1) = t * (t * S) := by rw [htS]
        _ = t ^ 2 * S := by ring
        _ ≤ B * t := h2
        _ = t * B := by ring
    have hle : max B 0 + 1 ≤ B := le_of_mul_le_mul_left ht_le ht_pos
    linarith [le_max_left B 0]

end Papers.arxiv_2504_21084

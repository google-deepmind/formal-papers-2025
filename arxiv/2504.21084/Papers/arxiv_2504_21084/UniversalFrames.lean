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
public import Papers.arxiv_2504_21084.WelchAndDesigns
public import Papers.arxiv_2504_21084.CoherenceBounds
public import Papers.arxiv_2504_21084.CoherenceDegeneracy
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Welch
public import PaperLib.Geometry.SpherePacking.ConstructiveFrames

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Universal Maximally Orthogonal Frames: ETFs, SIC-POVMs, and Mutually Unbiased Bases

This module formalizes Section 2.2.7 (lines 288–301) and Section 4.3 (lines 484–487) from
Sebastián Roca-Jerat and Juan Román-Roche, *A genetic algorithm to generate maximally orthogonal
frames in complex space* (`arXiv:2504.21084v2` / `main_v2.tex`), all proved under standard Lean
axioms:

- **Equiangular tight frames and SIC-POVMs (Section 2.2.7)**: `IsEquiangularTightFrameWith` and
  `IsEquiangularTightFrame`, proving `n ≤ d^2`, forced overlap `√((n - d) / (d (n - 1)))` (via
  `FiniteFrame.coherence_eq_welchBound_iff_isETF` and `FiniteFrame.welchBound_eq_sqrt`),
  simultaneous `FP_1` and Grassmannian optimality (via `FiniteFrame.IsETF.isGrassmannian`), the
  complex projective `2`-design property of SIC-POVMs (`n = d^2`), exact bridges to
  `FiniteFrame.IsETF`, `Projectivization.zaunerConfigTwo` instantiations (`d = 2, n = 4`), and
  characterization of `Projectivization.ZaunerConjecture`.
- **Mutually unbiased bases and AUTO subframes (Sections 2.2.7 & 4.3)**: `IsMutuallyUnbiasedBases`,
  proving `M ≤ d + 1` for `2 ≤ d`, tightness, complex projective `2`-design saturation, and
  Grassmannian optimality (`μ = 1 / √d`) of maximal MUB unions (`M = d + 1`) and `AUTO` subframes
  (`d^2 < n`), bridged to `InnerProductGeometry.IsMutuallyUnbiased` and prime-power existence
  `exists_complete_mub_of_isPrimePow`, plus the concrete `3`-MUB qubit witness `qubitMaximalMUB`.
-/

public section

namespace Papers.arxiv_2504_21084

open PaperLib
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### 1. Equiangular Tight Frames, SIC-POVMs, and Zauner's Conjecture (Section 2.2.7) -/

section EquiangularTightFrames

/-- An equiangular tight frame with off-diagonal overlap `c` (Section 2.2.7): a tight unit-norm
frame `Φ : Fin n → ℂ^d` (with canonical tight bound `n / d`) spanning pairwise distinct projective
lines (`0 ≤ c < 1`) such that `overlap (Φ i) (Φ j) = c` for all `i ≠ j`. -/
def IsEquiangularTightFrameWith {d n : ℕ} (c : ℝ) (Φ : Fin n → ComplexSpace d) : Prop :=
  0 ≤ c ∧ c < 1 ∧ IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) ∧
    ∀ i j : Fin n, i ≠ j → overlap (Φ i) (Φ j) = c

/-- Unapplied definitional unfolding of `IsEquiangularTightFrameWith`. -/
theorem isEquiangularTightFrameWith_def {d n : ℕ} (c : ℝ) (Φ : Fin n → ComplexSpace d) :
    IsEquiangularTightFrameWith c Φ =
      (0 ≤ c ∧ c < 1 ∧ IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) ∧
        ∀ i j : Fin n, i ≠ j → overlap (Φ i) (Φ j) = c) := by rfl

@[simp]
theorem isEquiangularTightFrameWith_iff {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d} :
    IsEquiangularTightFrameWith c Φ ↔
      0 ≤ c ∧ c < 1 ∧ IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) ∧
        ∀ i j : Fin n, i ≠ j → overlap (Φ i) (Φ j) = c := by rfl

/-- An equiangular tight frame (Section 2.2.7): a tight unit-norm frame `Φ : Fin n → ℂ^d` of
pairwise non-collinear vectors in which all distinct frame vectors have a common overlap. -/
def IsEquiangularTightFrame {d n : ℕ} (Φ : Fin n → ComplexSpace d) : Prop :=
  ∃ c : ℝ, IsEquiangularTightFrameWith c Φ

/-- Unapplied definitional unfolding of `IsEquiangularTightFrame`. -/
theorem isEquiangularTightFrame_def {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsEquiangularTightFrame Φ = ∃ c : ℝ, IsEquiangularTightFrameWith c Φ := by rfl

@[simp]
theorem isEquiangularTightFrame_iff {d n : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsEquiangularTightFrame Φ ↔ ∃ c : ℝ, IsEquiangularTightFrameWith c Φ := by rfl

namespace IsEquiangularTightFrameWith

theorem isUnitNormVectors {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : IsUnitNormVectors Φ :=
  (isTightUnitNormFrame_iff.mp h.2.2.1).1

theorem isTightUnitNormFrame {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) := h.2.2.1

theorem dim_le_card {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : d ≤ n :=
  (isFiniteFrame_iff.mp (isTightFrame_iff.mp (isTightUnitNormFrame_iff.mp h.2.2.1).2)).1

theorem dim_pos {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : 1 ≤ d := by
  have hA :=
    (isFiniteFrame_iff.mp (isTightFrame_iff.mp (isTightUnitNormFrame_iff.mp h.2.2.1).2)).2.1
  rcases eq_or_ne d 0 with rfl | hd0 <;> [simp at hA; exact Nat.pos_of_ne_zero hd0]

theorem isComplexEquiangularConfiguration {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) :
    Projectivization.IsComplexEquiangularConfiguration d n (c ^ 2) Φ := by
  rw [Projectivization.isComplexEquiangularConfiguration_iff]
  exact ⟨fun i => h.isUnitNormVectors.norm_eq_one i,
    fun i j hij => by rw [← overlap_def, h.2.2.2 i j hij]⟩

/-- Coherence of an equiangular tight frame `IsEquiangularTightFrameWith c Φ` equals `c`. -/
theorem coherence_eq {d n : ℕ} (hn : 2 ≤ n) {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : coherence Φ = c := by
  refine le_antisymm ((coherence_le_iff hn Φ).mpr fun i j hij => (h.2.2.2 i j hij).le) ?_
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simpa [h.2.2.2 _ _ hne] using overlap_le_coherence Φ hne

/-- Bridge viewing `IsEquiangularTightFrameWith c Φ` as a `FiniteFrame.IsETF ℂ Φ`. -/
theorem toFiniteFrameIsETF {d n : ℕ} {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : FiniteFrame.IsETF ℂ Φ :=
  FiniteFrame.isETF_iff.mpr
    ⟨(exists_isTightUnitNormFrame_iff_finiteFrame h.dim_le_card).mp
        ⟨_, h.isTightUnitNormFrame⟩,
      FiniteFrame.isEquiangular_iff.mpr
        ⟨FiniteFrame.isUnitNorm_iff.mpr h.isUnitNormVectors.norm_eq_one, c, h.1,
          fun i j hij => by rw [← overlap_def]; exact h.2.2.2 i j hij⟩⟩

/-- **Forced Welch–Rankin overlap for ETFs**: for `d < n`, an equiangular tight frame
`IsEquiangularTightFrameWith c Φ` necessarily has `c = √((n - d) / (d (n - 1)))` (via
`FiniteFrame.coherence_eq_welchBound_iff_isETF` and `FiniteFrame.welchBound_eq_sqrt`). -/
theorem overlap_eq {d n : ℕ} (hdn : d < n) {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) :
    c = Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) := by
  have hd : 1 ≤ d := h.dim_pos
  have hETF : FiniteFrame.IsETF ℂ Φ := h.toFiniteFrameIsETF
  have hwb := (FiniteFrame.coherence_eq_welchBound_iff_isETF hETF.isUnitNormFrame).mpr hETF
  rw [← h.coherence_eq (by omega), coherence_eq_finiteFrame, hwb]
  simpa [Fintype.card_fin, finrank_euclideanSpace_fin] using
    FiniteFrame.welchBound_eq_sqrt (by simpa [finrank_euclideanSpace_fin] using (by omega : 0 < d))
      (by simpa [Fintype.card_fin] using (by omega : 2 ≤ n))

/-- Every ETF with `d < n` is an optimal Grassmannian frame (via
`FiniteFrame.IsETF.isGrassmannian`). -/
theorem isGrassmannianFrame {d n : ℕ} (hdn : d < n) {c : ℝ} {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrameWith c Φ) : IsGrassmannianFrame Φ :=
  (isGrassmannianFrame_iff_finiteFrame h.dim_pos hdn.le).mpr h.toFiniteFrameIsETF.isGrassmannian

end IsEquiangularTightFrameWith

private lemma sic_overlap_sq_eq_one_div_add_one {d : ℕ} (hd2 : 2 ≤ d) :
    (((d ^ 2 : ℕ) : ℝ) - (d : ℝ)) / ((d : ℝ) * (((d ^ 2 : ℕ) : ℝ) - 1)) = 1 / ((d : ℝ) + 1) := by
  have hgt1 : (1 : ℝ) < d := by exact_mod_cast hd2
  push_cast
  rw [show (d : ℝ) ^ 2 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) by ring,
    show (d : ℝ) * ((d : ℝ) ^ 2 - 1) = ((d : ℝ) * ((d : ℝ) - 1)) * ((d : ℝ) + 1) by ring]
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith,
    show (d : ℝ) + 1 ≠ 0 by linarith]

private lemma isComplexEquiangularConfiguration_sic_to_etf {d : ℕ} (hd : 1 ≤ d)
    {Φ : Fin (d ^ 2) → ComplexSpace d}
    (hconf : Projectivization.IsComplexEquiangularConfiguration d (d ^ 2)
      (1 / ((d : ℝ) + 1)) Φ) : IsEquiangularTightFrame Φ := by
  have hunit : IsUnitNormVectors Φ := isUnitNormVectors_iff.mpr hconf.norm_eq_one
  have htight := (isComplexProjectiveDesign_one_iff_isTightUnitNormFrame hd (by nlinarith) hunit).mp
    ((isComplexProjectiveDesign_one_iff Φ).mpr
      (hconf.isComplexProjectiveOneDesign_of_eq_one_div_add_one (by omega) rfl))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : 1 / Real.sqrt ((d : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr
    (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith))
  refine ⟨1 / Real.sqrt ((d : ℝ) + 1), by positivity, hlt, htight, fun i j hij => ?_⟩
  have hsq := hconf.norm_inner_sq_eq_of_ne hij
  have hrhs : (1 / Real.sqrt ((d : ℝ) + 1)) ^ 2 = 1 / ((d : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [overlap_def]
  nlinarith [norm_nonneg ⟪Φ i, Φ j⟫_ℂ, show (0 : ℝ) ≤ 1 / Real.sqrt ((d : ℝ) + 1) by positivity]

namespace IsEquiangularTightFrame

/-- **Gerzon's bound for ETFs (Section 2.2.7, line 291)**: any equiangular tight frame in `ℂ^d`
has at most `d^2` vectors. -/
theorem card_le_sq {d n : ℕ} {Φ : Fin n → ComplexSpace d} (h : IsEquiangularTightFrame Φ) :
    n ≤ d ^ 2 :=
  let ⟨_, hc⟩ := h
  hc.isComplexEquiangularConfiguration.card_le_sq_of_lt_one (by nlinarith [hc.1, hc.2.1])

/-- Explicit formula for the off-diagonal overlap of an ETF when `d < n`. -/
theorem overlap_eq {d n : ℕ} (hdn : d < n) {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrame Φ) {i j : Fin n} (hij : i ≠ j) :
    overlap (Φ i) (Φ j) = Real.sqrt (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1))) := by
  rcases h with ⟨c, hc⟩; rw [hc.2.2.2 i j hij, hc.overlap_eq hdn]

/-- Every ETF with `d < n` is simultaneously a tight frame (`FP_1` MOF) and a Grassmannian frame
(Section 2.2.7, line 290). -/
theorem isMOF_and_isGrassmannian {d n : ℕ} (hdn : d < n) {Φ : Fin n → ComplexSpace d}
    (h : IsEquiangularTightFrame Φ) :
    IsMaximallyOrthogonalFrame (fun x => x ^ 2) Φ ∧ IsGrassmannianFrame Φ :=
  let ⟨_, hc⟩ := h
  ⟨(isTightUnitNormFrame_iff_isMOF_framePotentialOne hc.dim_pos hdn.le
    hc.isUnitNormVectors).mp hc.isTightUnitNormFrame, hc.isGrassmannianFrame hdn⟩

/-- **SIC-POVMs are complex projective `2`-designs (Section 2.2.7, line 291)**: every equiangular
tight frame in `ℂ^d` of maximal size `n = d^2` forms a complex projective `2`-design. -/
theorem isComplexProjectiveTwoDesign_of_card_eq_sq {d : ℕ}
    {Φ : Fin (d ^ 2) → ComplexSpace d} (h : IsEquiangularTightFrame Φ) :
    IsComplexProjectiveDesign 2 Φ := by
  rcases h with ⟨c, hc⟩; have hd : 1 ≤ d := hc.dim_pos
  rw [isComplexProjectiveDesign_two_iff]
  rcases eq_or_ne d 1 with rfl | hd1
  · have h1 : IsEquiangularTightFrameWith (1 / Real.sqrt 2) Φ :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr ((Real.lt_sqrt (by norm_num)).mpr
        (by norm_num)), hc.isTightUnitNormFrame,
        fun i j hij => False.elim (hij (Fin.ext (by omega)))⟩
    exact h1.isComplexEquiangularConfiguration.isComplexProjectiveTwoDesign_of_eq_one_div_add_one
      zero_lt_one (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  · have hd2 : 2 ≤ d := by omega
    have hc_sq : c ^ 2 = 1 / ((d : ℝ) + 1) := by
      have hd1r : (1 : ℝ) < d := by exact_mod_cast hd2
      have hpos : (0 : ℝ) < (d : ℝ) * (((d ^ 2 : ℕ) : ℝ) - 1) := by push_cast; nlinarith
      have hnn : (0 : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) - (d : ℝ) := by push_cast; nlinarith
      rw [hc.overlap_eq (by nlinarith), Real.sq_sqrt (div_nonneg hnn hpos.le),
        sic_overlap_sq_eq_one_div_add_one hd2]
    exact hc.isComplexEquiangularConfiguration.isComplexProjectiveTwoDesign_of_eq_one_div_add_one
      (by omega) hc_sq

end IsEquiangularTightFrame

/-- Bridge to canonical `FiniteFrame.IsETF` when `1 ≤ d` (requiring `coherence Φ < 1` so `d = 1`
repeated vectors are excluded). -/
theorem isEquiangularTightFrame_iff_finiteFrame_isETF_and_coherence_lt_one {d n : ℕ} (hd : 1 ≤ d)
    (Φ : Fin n → ComplexSpace d) :
    IsEquiangularTightFrame Φ ↔ FiniteFrame.IsETF ℂ Φ ∧ coherence Φ < 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨hc.toFiniteFrameIsETF, ?_⟩
    by_cases hn2 : 2 ≤ n
    · rw [hc.coherence_eq hn2]; exact hc.2.1
    · rw [coherence_eq_finiteFrame,
        FiniteFrame.coherence_eq_zero_of_card_le_one (by simpa using (by omega : n ≤ 1)) Φ]
      exact zero_lt_one
  · rintro ⟨hETF, hcoh⟩
    obtain ⟨hUT, hEq⟩ := FiniteFrame.isETF_iff.mp hETF
    have hdn : d ≤ n := by simpa [finrank_euclideanSpace_fin] using hUT.finrank_le_card
    have htf : FiniteFrame.IsTight ℂ ((n : ℝ) / (d : ℝ)) Φ := by
      simpa [finrank_euclideanSpace_fin] using
        hUT.isTight_card_div_finrank (by rw [finrank_euclideanSpace_fin]; exact hd)
    refine ⟨coherence Φ, coherence_nonneg Φ, hcoh,
      isTightUnitNormFrame_iff.mpr ⟨isUnitNormVectors_iff_finiteFrame.mpr hUT.isUnitNorm,
        (isTightFrame_iff_finiteFrame hdn).mpr htf⟩,
      fun i j hij => ?_⟩
    rw [overlap_def, hEq.forall_norm_inner_eq_coherence hij, coherence_eq_finiteFrame]

/-- Exact equivalence between `IsEquiangularTightFrame Φ` and `FiniteFrame.IsETF ℂ Φ` in every
non-trivial dimension `2 ≤ d`. -/
theorem isEquiangularTightFrame_iff_finiteFrame_isETF {d n : ℕ} (hd : 2 ≤ d)
    (Φ : Fin n → ComplexSpace d) : IsEquiangularTightFrame Φ ↔ FiniteFrame.IsETF ℂ Φ := by
  rw [isEquiangularTightFrame_iff_finiteFrame_isETF_and_coherence_lt_one (by omega)]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hunit : IsUnitNormVectors Φ := isUnitNormVectors_iff_finiteFrame.mpr h.isUnitNorm
  by_contra hnot
  have hcoh1 : coherence Φ = 1 := le_antisymm (coherence_le_one hunit) (not_lt.mp hnot)
  have hdn : d ≤ n := by simpa [finrank_euclideanSpace_fin] using h.isUnitNormTight.finrank_le_card
  let i₀ : Fin n := ⟨0, by omega⟩
  have hi₀_ne : Φ i₀ ≠ 0 := fun h0 => by simpa [h0] using hunit.norm_eq_one i₀
  have hspan_le : Submodule.span ℂ (Set.range Φ) ≤ Submodule.span ℂ {Φ i₀} := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : j = i₀
    · subst hj; exact Submodule.subset_span (Set.mem_singleton _)
    · have hov : overlap (Φ i₀) (Φ j) = 1 := by
        rw [overlap_def, h.isEquiangular.forall_norm_inner_eq_coherence (Ne.symm hj),
          ← coherence_eq_finiteFrame, hcoh1]
      obtain ⟨c, _, hcj⟩ := (overlap_eq_one_iff (hunit.norm_eq_one i₀) (hunit.norm_eq_one j)).mp hov
      rw [hcj]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  have hrank : Module.finrank ℂ (ComplexSpace d) ≤ Module.finrank ℂ (Submodule.span ℂ {Φ i₀}) := by
    rw [← finrank_top (R := ℂ) (M := ComplexSpace d),
      ← FiniteFrame.isFrame_iff_span_range_eq_top.mp h.isFrame]
    exact Submodule.finrank_mono hspan_le
  rw [finrank_euclideanSpace_fin, finrank_span_singleton hi₀_ne] at hrank; omega

/-- Concrete `d = 2, n = 4` SIC-POVM instantiation: `Projectivization.zaunerConfigTwo` is an
equiangular tight frame in `ℂ^2`. -/
theorem isEquiangularTightFrame_zaunerConfigTwo :
    IsEquiangularTightFrame Projectivization.zaunerConfigTwo := by
  simpa using isComplexEquiangularConfiguration_sic_to_etf (by decide : 1 ≤ 2)
    Projectivization.isComplexEquiangularConfiguration_zaunerConfigTwo

/-- Concrete `d = 2, n = 4` SIC-POVM instantiation: `Projectivization.zaunerConfigTwo` is a
complex projective `2`-design in `ℂ^2`. -/
theorem isComplexProjectiveTwoDesign_zaunerConfigTwo :
    IsComplexProjectiveDesign 2 Projectivization.zaunerConfigTwo :=
  isEquiangularTightFrame_zaunerConfigTwo.isComplexProjectiveTwoDesign_of_card_eq_sq

/-- Equivalence between `Projectivization.ZaunerConjectureFor d` (`1 ≤ d`, Section 2.2.7 line 291)
and the existence of a `d^2`-element equiangular tight frame (SIC-POVM) in `ℂ^d`. -/
theorem zaunerConjectureFor_iff_exists_sic {d : ℕ} (hd : 1 ≤ d) :
    Projectivization.ZaunerConjectureFor d ↔
      ∃ Φ : Fin (d ^ 2) → ComplexSpace d, IsEquiangularTightFrame Φ := by
  rw [Projectivization.zaunerConjectureFor_iff_exists_unitVectors]
  refine ⟨fun ⟨Φ, hc⟩ => ⟨Φ, isComplexEquiangularConfiguration_sic_to_etf hd hc⟩, ?_⟩
  rintro ⟨Φ, c, hc⟩
  rcases eq_or_ne d 1 with rfl | hd1
  · exact ⟨Φ, hc.isUnitNormVectors.norm_eq_one,
      fun i j hij => False.elim (hij (Fin.ext (by omega)))⟩
  · have hd2 : 2 ≤ d := by omega
    refine ⟨Φ, hc.isUnitNormVectors.norm_eq_one, fun i j hij => ?_⟩
    have hd1r : (1 : ℝ) < d := by exact_mod_cast hd2
    have hnn : (0 : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) - (d : ℝ) := by push_cast; nlinarith
    have hpos : (0 : ℝ) < (d : ℝ) * (((d ^ 2 : ℕ) : ℝ) - 1) := by push_cast; nlinarith
    rw [← overlap_def, hc.2.2.2 i j hij, hc.overlap_eq (by nlinarith),
      Real.sq_sqrt (div_nonneg hnn hpos.le), sic_overlap_sq_eq_one_div_add_one hd2]

/-- **Zauner's conjecture (`Projectivization.ZaunerConjecture`)** is equivalent to the existence of
a `d^2`-element equiangular tight frame (SIC-POVM) in `ℂ^d` for every dimension `d ≥ 1`. -/
theorem zaunerConjecture_iff_forall_exists_sic :
    Projectivization.ZaunerConjecture ↔
      ∀ d : ℕ, 1 ≤ d → ∃ Φ : Fin (d ^ 2) → ComplexSpace d, IsEquiangularTightFrame Φ := by
  rw [Projectivization.zaunerConjecture_iff]
  exact forall₂_congr fun _ hd => zaunerConjectureFor_iff_exists_sic hd

end EquiangularTightFrames

/-! ### 2. Mutually Unbiased Bases and AUTO Subframes (Sections 2.2.7 & 4.3) -/

section MutuallyUnbiasedBases

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private noncomputable def rankOneProj {d : ℕ} (u : ComplexSpace d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => u a * star (u b)

private lemma trace_rankOneProj {d : ℕ} {u : ComplexSpace d} (hu : ‖u‖ = 1) :
    (rankOneProj u).trace = 1 := by
  have h1 : (∑ a : Fin d, ((‖u a‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    norm_cast; rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  rw [← h1]; simp only [Matrix.trace, Matrix.diag_apply, rankOneProj, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, star_mul_self_complex]

private noncomputable def tracelessProj {d : ℕ} (u : ComplexSpace d) : Matrix (Fin d) (Fin d) ℂ :=
  rankOneProj u - ((1 : ℂ) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)

private lemma conjTranspose_tracelessProj {d : ℕ} (u : ComplexSpace d) :
    (tracelessProj u).conjTranspose = tracelessProj u := by
  have h1 : (rankOneProj u).conjTranspose = rankOneProj u := by
    ext a b; simp [rankOneProj, mul_comm]
  simp [tracelessProj, h1, Matrix.conjTranspose_smul]

private lemma trace_tracelessProj {d : ℕ} (hd : 1 ≤ d) {u : ComplexSpace d} (hu : ‖u‖ = 1) :
    (tracelessProj u).trace = 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [tracelessProj, trace_rankOneProj hu, Matrix.trace_sub, Matrix.trace_smul, hd_ne]

private lemma trace_tracelessProj_mul {d : ℕ} (hd : 1 ≤ d) {u v : ComplexSpace d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (tracelessProj u * tracelessProj v).trace = ((overlap u v ^ 2 - 1 / (d : ℝ) : ℝ) : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hmul : (rankOneProj u * rankOneProj v).trace = ((overlap u v ^ 2 : ℝ) : ℂ) := by
    have hin : ⟪u, v⟫_ℂ = ∑ a : Fin d, star (u a) * v a := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
    rw [overlap_def, ← star_mul_self_complex, hin, star_sum, Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneProj, Matrix.of_apply,
      Finset.mul_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [tracelessProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, Matrix.trace_sub, Matrix.trace_smul, hmul, trace_rankOneProj hu,
    trace_rankOneProj hv, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; field_simp; ring

/-- A collection of `M` orthonormal bases `B : Fin M → Fin d → ℂ^d` is *mutually unbiased*
(Section 2.2.7, Eq. (16)) if `overlap (B r i) (B s j) ^ 2 = 1 / d` whenever `r ≠ s`. -/
def IsMutuallyUnbiasedBases {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) : Prop :=
  (∀ r : Fin M, Orthonormal ℂ (B r)) ∧
    ∀ r s : Fin M, r ≠ s → ∀ i j : Fin d, overlap (B r i) (B s j) ^ 2 = 1 / (d : ℝ)

/-- Unapplied definitional unfolding of `IsMutuallyUnbiasedBases`. -/
theorem isMutuallyUnbiasedBases_def {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) :
    IsMutuallyUnbiasedBases B =
      ((∀ r : Fin M, Orthonormal ℂ (B r)) ∧
        ∀ r s : Fin M, r ≠ s → ∀ i j : Fin d, overlap (B r i) (B s j) ^ 2 = 1 / (d : ℝ)) := by rfl

@[simp]
theorem isMutuallyUnbiasedBases_iff {d M : ℕ} {B : Fin M → Fin d → ComplexSpace d} :
    IsMutuallyUnbiasedBases B ↔
      (∀ r : Fin M, Orthonormal ℂ (B r)) ∧
        ∀ r s : Fin M, r ≠ s → ∀ i j : Fin d, overlap (B r i) (B s j) ^ 2 = 1 / (d : ℝ) := by rfl

/-- Flattened `M * d`-element frame obtained by taking the union of `M` bases in `ℂ^d`, indexed via
`finProdFinEquiv : Fin M × Fin d ≃ Fin (M * d)`. -/
noncomputable def mubUnionFrame {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) :
    Fin (M * d) → ComplexSpace d :=
  fun k => B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Unapplied definitional unfolding of `mubUnionFrame`. -/
theorem mubUnionFrame_def {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) :
    mubUnionFrame B =
      fun k => B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp]
theorem mubUnionFrame_apply {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) (k : Fin (M * d)) :
    mubUnionFrame B k = B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

theorem isUnitNormVectors_mubUnionFrame {d M : ℕ} {B : Fin M → Fin d → ComplexSpace d}
    (hB : IsMutuallyUnbiasedBases B) : IsUnitNormVectors (mubUnionFrame B) :=
  isUnitNormVectors_iff.mpr fun _ => (hB.1 _).1 _

private lemma mub_basis_sum_overlap_sq {d : ℕ} (hd : 1 ≤ d) {b : Fin d → ComplexSpace d}
    (hb : Orthonormal ℂ b) (v : ComplexSpace d) : ∑ i : Fin d, overlap v (b i) ^ 2 = ‖v‖ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hb (by simp)
  have hcoe : (bas : Fin d → ComplexSpace d) = b :=
    coe_basisOfOrthonormalOfCardEqFinrank hb (by simp)
  let ob : OrthonormalBasis (Fin d) ℂ (ComplexSpace d) := bas.toOrthonormalBasis (by rwa [hcoe])
  rw [← ob.sum_sq_norm_inner_left v]
  exact Finset.sum_congr rfl fun i _ => by
    rw [overlap_def, show ob i = b i by simp [ob, Module.Basis.coe_toOrthonormalBasis, hcoe]]

/-- Any non-empty union of `M ≥ 1` orthonormal bases in `ℂ^d` (`1 ≤ d`) forms a tight unit-norm
frame with tight bound `M`. -/
theorem isTightUnitNormFrame_mubUnionFrame {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {B : Fin M → Fin d → ComplexSpace d} (hB : ∀ r : Fin M, Orthonormal ℂ (B r)) :
    IsTightUnitNormFrame (mubUnionFrame B) (M : ℝ) := by
  rw [isTightUnitNormFrame_iff, isTightFrame_iff, isFiniteFrame_iff]
  refine ⟨isUnitNormVectors_iff.mpr fun _ => (hB _).1 _, by nlinarith,
    by exact_mod_cast (show 0 < M by omega), le_rfl, fun v => ?_⟩
  have hsum : (∑ k : Fin (M * d), overlap v (mubUnionFrame B k) ^ 2) = (M : ℝ) * ‖v‖ ^ 2 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [mubUnionFrame_apply, Equiv.symm_apply_apply,
      fun r => mub_basis_sum_overlap_sq hd (hB r) v]
    simp [nsmul_eq_mul]
  exact ⟨hsum.ge, hsum.le⟩

private lemma mub_gram_block_ge {d : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → ℂ) :
    (1 / (d : ℝ)) * (∑ i, ‖u i‖ ^ 2) ≤ (∑ i, ∑ j, star (u i) * (u j *
      if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ)))).re := by
  have h1 : ∀ i : Fin (d - 1), (∑ j, star (u i) * (u j *
      if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ)))) =
      ((‖u i‖ ^ 2 : ℝ) : ℂ) - (1 / (d : ℂ)) * (star (u i) * ∑ j, u j) := fun i => by
    have hsp : ∀ j, star (u i) * (u j * if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ))) =
        (if i = j then ((‖u i‖ ^ 2 : ℝ) : ℂ) else 0) - (1 / (d : ℂ)) * (star (u i) * u j) :=
      fun j => by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; rw [← star_mul_self_complex]; ring
        · simp [hij]; ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have hsum_c : (∑ i, ∑ j, star (u i) * (u j *
      if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ)))) =
      (∑ i, ((‖u i‖ ^ 2 : ℝ) : ℂ)) -
        ((1 / (d : ℝ) : ℝ) : ℂ) * ((‖∑ i, u i‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum,
      star_mul_self_complex]; push_cast; rfl
  rw [hsum_c]
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hcomb : ‖∑ i, u i‖ ^ 2 ≤ ((d - 1 : ℕ) : ℝ) * ∑ i, ‖u i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans <| by
      simpa [nsmul_eq_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖u i‖)
  rw [Nat.cast_sub hd, Nat.cast_one] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (d : ℝ))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hid : 1 - (1 / (d : ℝ)) * ((d : ℝ) - 1) = 1 / (d : ℝ) := by field_simp; ring
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖u i‖]

/-- **Upper bound on the number of MUBs (Section 2.2.7, line 299)**: in any non-trivial dimension
`2 ≤ d`, a family of mutually unbiased bases in `ℂ^d` has size `M ≤ d + 1`. -/
theorem mub_count_le_succ {d M : ℕ} (hd : 2 ≤ d) {B : Fin M → Fin d → ComplexSpace d}
    (hB : IsMutuallyUnbiasedBases B) : M ≤ d + 1 := by
  have hd1 : 1 ≤ d := by omega
  let Q : Fin M × Fin (d - 1) → Matrix (Fin d) (Fin d) ℂ :=
    fun p => tracelessProj (B p.1 ⟨p.2.1, by omega⟩)
  have hQ_herm : ∀ p, (Q p).conjTranspose = Q p := fun _ => conjTranspose_tracelessProj _
  have hQ_mul : ∀ p q : Fin M × Fin (d - 1), (Q p * Q q).trace =
      if p.1 = q.1 then (if p.2 = q.2 then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ))) else 0 := by
    rintro ⟨r, i⟩ ⟨s, j⟩; rw [trace_tracelessProj_mul hd1 ((hB.1 r).1 _) ((hB.1 s).1 _)]
    by_cases hr : r = s
    · subst hr; simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [overlap_self_of_norm_eq_one ((hB.1 r).1 _)]
      · simp [hij, overlap_def, (hB.1 r).2 (fun h => hij (Fin.ext (Fin.mk.inj h)))]
    · simp [hr, hB.2 r s hr _ _]
  have hlindep : LinearIndependent ℂ (Option.rec 1 Q) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_option] at hc
    have htr0 := congrArg Matrix.trace hc
    have htr_sum : (∑ p : Fin M × Fin (d - 1), c (some p) • Q p).trace = 0 := by
      rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun p _ => by
        rw [Matrix.trace_smul, trace_tracelessProj hd1 ((hB.1 p.1).1 _), smul_zero]
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htr_sum, add_zero,
      Matrix.trace_zero, smul_eq_mul] at htr0
    have hc_none : c none = 0 := (mul_eq_zero.mp htr0).resolve_right hd_ne
    rw [hc_none, zero_smul, zero_add] at hc
    have htr_sq :
        (((∑ p, c (some p) • Q p).conjTranspose * ∑ q, c (some q) • Q q).trace).re = 0 := by
      rw [hc, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul] at htr_sq
    simp_rw [Finset.mul_sum, Matrix.conjTranspose_smul, hQ_herm, Matrix.trace_sum,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hQ_mul,
      Fintype.sum_prod_type] at htr_sq
    rw [Complex.re_sum] at htr_sq
    let g : Fin M → ℝ := fun r => (1 / (d : ℝ)) * (∑ i : Fin (d - 1), ‖c (some (r, i))‖ ^ 2)
    have hsum_nn : 0 ≤ ∑ r : Fin M, g r := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_le : (∑ r : Fin M, g r) ≤ 0 := by
      rw [← htr_sq]; refine Finset.sum_le_sum fun r _ => ?_
      have hdrop : (∑ i : Fin (d - 1), ∑ s : Fin M, ∑ j : Fin (d - 1),
          star (c (some (r, i))) * (c (some (s, j)) *
            if r = s then if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ)) else 0)) =
          ∑ i, ∑ j, star (c (some (r, i))) * (c (some (r, j)) *
            if i = j then 1 - 1 / (d : ℂ) else -(1 / (d : ℂ))) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single r (fun s _ hrs => by simp [hrs.symm])
            (fun h => False.elim (h (Finset.mem_univ r)))]; simp
      simpa [g, ← Complex.re_sum, hdrop] using mub_gram_block_ge hd1 (fun i => c (some (r, i)))
    have hsum_zero := le_antisymm hsum_le hsum_nn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsum_zero
    rintro (_ | ⟨r, i⟩)
    · exact hc_none
    · have hri := (mul_eq_zero.mp (hsum_zero r (Finset.mem_univ r))).resolve_left (by positivity)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hri
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hri i (Finset.mem_univ i)))
  have hcard := hlindep.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hcard
  have hd_sq_sub : d ^ 2 - 1 = (d + 1) * (d - 1) := by zify [hd1, show 1 ≤ d ^ 2 by nlinarith]; ring
  exact Nat.le_of_mul_le_mul_right (by omega : M * (d - 1) ≤ (d + 1) * (d - 1)) (by omega)

private lemma mubUnionFrame_overlap_sq {d M : ℕ} {B : Fin M → Fin d → ComplexSpace d}
    (hB : IsMutuallyUnbiasedBases B) {k l : Fin (M * d)} (hkl : k ≠ l) :
    overlap (mubUnionFrame B k) (mubUnionFrame B l) ^ 2 =
      if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm l).1 then 0 else 1 / (d : ℝ) := by
  have hpair_ne := finProdFinEquiv.symm.injective.ne hkl
  rcases hk : finProdFinEquiv.symm k with ⟨r, i⟩; rcases hl : finProdFinEquiv.symm l with ⟨s, j⟩
  rw [mubUnionFrame_apply, mubUnionFrame_apply, hk, hl]; dsimp only
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    rw [overlap_def, (hB.1 r).2 (fun h => hpair_ne (by rw [hk, hl, h])), norm_zero,
      zero_pow two_ne_zero]
  · simp only [hrs, ↓reduceIte]; exact hB.2 r s hrs i j

/-- Coherence of any union of `M ≥ 2` mutually unbiased bases in `ℂ^d` (`1 ≤ d`) equals `1 / √d`. -/
theorem coherence_mubUnionFrame {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {B : Fin M → Fin d → ComplexSpace d} (hB : IsMutuallyUnbiasedBases B) :
    coherence (mubUnionFrame B) = 1 / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrhs_sq : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
  apply le_antisymm
  · rw [coherence_le_iff (by nlinarith : 2 ≤ M * d)]; intro k l hkl
    have hsq : overlap (mubUnionFrame B k) (mubUnionFrame B l) ^ 2 ≤
        (1 / Real.sqrt (d : ℝ)) ^ 2 := by
      rw [mubUnionFrame_overlap_sq hB hkl, hrhs_sq]; split_ifs <;> [positivity; exact le_rfl]
    nlinarith [overlap_nonneg (mubUnionFrame B k) (mubUnionFrame B l),
      show (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ) by positivity]
  · let k₀ : Fin (M * d) := finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)
    let k₁ : Fin (M * d) := finProdFinEquiv (⟨1, by omega⟩, ⟨0, by omega⟩)
    have hne : k₀ ≠ k₁ := fun h => by
      have hp := finProdFinEquiv.injective h; simp [Prod.ext_iff, Fin.ext_iff] at hp
    have hle := overlap_le_coherence (mubUnionFrame B) hne
    have hsq := mubUnionFrame_overlap_sq hB hne
    simp only [k₀, k₁, Equiv.symm_apply_apply, Fin.ext_iff, zero_ne_one, ↓reduceIte] at hsq
    nlinarith [overlap_nonneg (mubUnionFrame B k₀) (mubUnionFrame B k₁),
      show (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ) by positivity]

/-- **Maximal MUB universal MOF theorem (Section 2.2.7, lines 299–301)**: combining a maximal set
of `d + 1` mutually unbiased bases in `ℂ^d` (`1 ≤ d`) yields a `((d + 1) * d)`-vector frame that is
simultaneously a tight unit-norm frame, a complex projective `2`-design, and an optimal
Grassmannian frame with coherence `1 / √d`. -/
theorem mub_union_isTight_isTwoDesign {d : ℕ} (hd : 1 ≤ d)
    {B : Fin (d + 1) → Fin d → ComplexSpace d} (hB : IsMutuallyUnbiasedBases B) :
    IsTightUnitNormFrame (mubUnionFrame B) (((((d + 1) * d : ℕ) : ℝ) / (d : ℝ))) ∧
      IsComplexProjectiveDesign 2 (mubUnionFrame B) ∧
      coherence (mubUnionFrame B) = 1 / Real.sqrt (d : ℝ) ∧
      IsGrassmannianFrame (mubUnionFrame B) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have htight_val : ((((d + 1) * d : ℕ) : ℝ) / (d : ℝ)) = ((d + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  refine ⟨?_, ?_, coherence_mubUnionFrame hd (by omega) hB, ?_⟩
  · rw [htight_val]; exact isTightUnitNormFrame_mubUnionFrame hd (by omega) hB.1
  · rw [isComplexProjectiveDesign_two_iff, Projectivization.isComplexProjectiveTwoDesign_iff]
    refine ⟨by positivity, by omega, (isUnitNormVectors_mubUnionFrame hB).norm_eq_one, ?_⟩
    have hrow : ∀ r : Fin (d + 1), ∀ i : Fin d, (∑ l : Fin ((d + 1) * d),
        ‖⟪mubUnionFrame B (finProdFinEquiv (r, i)), mubUnionFrame B l⟫_ℂ‖ ^ 4) = 2 := by
      intro r i; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [mubUnionFrame_apply, Equiv.symm_apply_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hdiag : (∑ j : Fin d, ‖⟪B r i, B r j⟫_ℂ‖ ^ 4) = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hji => by
            rw [(hB.1 r).2 hji.symm, norm_zero, zero_pow (by decide)])
            (fun hi => False.elim (hi (Finset.mem_univ i))),
          inner_self_eq_norm_sq_to_K, (hB.1 r).1 i]; norm_num
      have hoff : ∀ s ∈ Finset.univ.erase r,
          (∑ j : Fin d, ‖⟪B r i, B s j⟫_ℂ‖ ^ 4) = 1 / (d : ℝ) := fun s hs => by
        have ht : ∀ j : Fin d, ‖⟪B r i, B s j⟫_ℂ‖ ^ 4 = 1 / (d : ℝ) ^ 2 := fun j => by
          rw [← overlap_def, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
            hB.2 r s (Finset.ne_of_mem_erase hs).symm i j]; ring
        simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne']; norm_num
    have hsum : (∑ k : Fin ((d + 1) * d), ∑ l : Fin ((d + 1) * d),
          ‖⟪mubUnionFrame B k, mubUnionFrame B l⟫_ℂ‖ ^ 4) = (2 : ℝ) * ((d : ℝ) + 1) * (d : ℝ) := by
      rw [← finProdFinEquiv.sum_comp (fun k => ∑ l, ‖⟪mubUnionFrame B k, mubUnionFrame B l⟫_ℂ‖ ^ 4),
        Fintype.sum_prod_type]
      simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]; push_cast; field_simp
  · refine isGrassmannianFrame_iff.mpr ⟨isUnitNormVectors_mubUnionFrame hB, fun Ψ hΨ => ?_⟩
    rw [coherence_mubUnionFrame hd (by omega) hB]; exact orthoplex_bound (by nlinarith) hΨ

/-- **AUTO subframe optimality from maximal MUBs (Section 4.3, lines 484–487)**: removing arbitrary
vectors from a maximal set of `d + 1` MUBs via an injective selection
`ι : Fin n ↪ Fin ((d + 1) * d)` with `d^2 < n` produces an `n`-vector unit-norm subframe that
retains coherence `1 / √d` (saturating the orthoplex bound) and is an optimal Grassmannian frame. -/
theorem mub_auto_subframe_coherence {d n : ℕ} (hd : 1 ≤ d) (hdn : d ^ 2 < n)
    {B : Fin (d + 1) → Fin d → ComplexSpace d} (hB : IsMutuallyUnbiasedBases B)
    (ι : Fin n ↪ Fin ((d + 1) * d)) :
    coherence (fun i => mubUnionFrame B (ι i)) = 1 / Real.sqrt (d : ℝ) ∧
      IsGrassmannianFrame (fun i => mubUnionFrame B (ι i)) := by
  let Sub : Fin n → ComplexSpace d := fun i => mubUnionFrame B (ι i)
  have hunit : IsUnitNormVectors Sub :=
    isUnitNormVectors_iff.mpr fun i => (isUnitNormVectors_mubUnionFrame hB).norm_eq_one (ι i)
  have hcoh_le : coherence Sub ≤ 1 / Real.sqrt (d : ℝ) := by
    rw [← coherence_mubUnionFrame hd (by omega) hB, coherence_le_iff (by nlinarith : 2 ≤ n)]
    exact fun _ _ hij => overlap_le_coherence (mubUnionFrame B) (ι.injective.ne hij)
  have hcoh_eq : coherence Sub = 1 / Real.sqrt (d : ℝ) :=
    le_antisymm hcoh_le (orthoplex_bound hdn hunit)
  refine ⟨hcoh_eq, isGrassmannianFrame_iff.mpr ⟨hunit, fun Ψ hΨ => ?_⟩⟩
  rw [hcoh_eq]; exact orthoplex_bound hdn hΨ

/-- Exact equivalence between `IsMutuallyUnbiasedBases B` and the canonical
`InnerProductGeometry.IsMutuallyUnbiased B`. -/
theorem isMutuallyUnbiasedBases_iff_constructFrames {d M : ℕ}
    {B : Fin M → Fin d → ComplexSpace d} :
    IsMutuallyUnbiasedBases B ↔ InnerProductGeometry.IsMutuallyUnbiased B := by
  rw [isMutuallyUnbiasedBases_iff, InnerProductGeometry.isMutuallyUnbiased_iff]
  refine and_congr_right fun _ => ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [overlap_def]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hsq : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
    have h_iff : ∀ u v : ComplexSpace d,
        overlap u v ^ 2 = 1 / (d : ℝ) ↔ ‖⟪u, v⟫_ℂ‖ = 1 / Real.sqrt (d : ℝ) := fun u v => by
      rw [overlap_def]; constructor
      · intro h
        nlinarith [norm_nonneg ⟪u, v⟫_ℂ, show (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ) by positivity]
      · intro h; rw [h, hsq]
    exact ⟨fun h r s i j hrs => (h_iff _ _).mp (h r s hrs i j),
      fun h r s hrs i j => (h_iff _ _).mpr (h r s i j hrs)⟩

/-- Exact definitional identity between `mubUnionFrame B` and
`InnerProductGeometry.mubFlatten B`. -/
theorem mubUnionFrame_eq_mubFlatten {d M : ℕ} (B : Fin M → Fin d → ComplexSpace d) :
    mubUnionFrame B = InnerProductGeometry.mubFlatten B := by rfl

/-- Prime-power existence of a maximal set of `d + 1` mutually unbiased bases in `ℂ^d`, lifted from
`InnerProductGeometry.exists_complete_mub_of_isPrimePow`. -/
theorem exists_complete_mub_of_isPrimePow {d : ℕ} (hd : IsPrimePow d) :
    ∃ B : Fin (d + 1) → Fin d → ComplexSpace d, IsMutuallyUnbiasedBases B :=
  let ⟨B, hB⟩ := InnerProductGeometry.exists_complete_mub_of_isPrimePow hd
  ⟨B, isMutuallyUnbiasedBases_iff_constructFrames.mpr hB⟩

/-- Every prime-power dimension `d` admits a `((d + 1) * d)`-vector universal frame (simultaneously
tight unit-norm with bound `d + 1`, complex projective `2`-design, coherence `1 / √d`, and
Grassmannian) formed by the union of `d + 1` mutually unbiased bases. -/
theorem exists_mubUnionFrame_universal_of_isPrimePow {d : ℕ} (hd : IsPrimePow d) :
    ∃ Φ : Fin ((d + 1) * d) → ComplexSpace d,
      IsTightUnitNormFrame Φ ((d + 1 : ℕ) : ℝ) ∧ IsComplexProjectiveDesign 2 Φ ∧
      coherence Φ = 1 / Real.sqrt (d : ℝ) ∧ IsGrassmannianFrame Φ := by
  obtain ⟨B, hB⟩ := exists_complete_mub_of_isPrimePow hd
  have h := mub_union_isTight_isTwoDesign hd.one_lt.le hB
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have htight_val : ((((d + 1) * d : ℕ) : ℝ) / (d : ℝ)) = ((d + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  exact ⟨mubUnionFrame B, htight_val ▸ h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Explicit maximal family of `3` mutually unbiased bases in `ℂ^2` (`d = 2, M = 3`): the
computational basis `{|0⟩, |1⟩}`, `{|+⟩, |-⟩}`, and `{|+i⟩, |-i⟩}`, whose `6` Bloch vectors form a
regular octahedron on `S^2` (Section 2.2.6 & Fig. 1 column a). -/
noncomputable def qubitMaximalMUB : Fin 3 → Fin 2 → ComplexSpace 2
  | ⟨0, _⟩, ⟨0, _⟩ => ketZero
  | ⟨0, _⟩, ⟨1, _⟩ => ketOne
  | ⟨1, _⟩, ⟨0, _⟩ => equatorVec 0
  | ⟨1, _⟩, ⟨1, _⟩ => equatorVec Real.pi
  | ⟨2, _⟩, ⟨0, _⟩ => equatorVec (Real.pi / 2)
  | ⟨2, _⟩, ⟨1, _⟩ => equatorVec (3 * Real.pi / 2)

/-- Non-vacuity witness: `qubitMaximalMUB` is a genuine `3`-basis MUB family in `ℂ^2`. -/
theorem isMutuallyUnbiasedBases_qubitMaximalMUB : IsMutuallyUnbiasedBases qubitMaximalMUB := by
  have horth01 : ⟪ketZero, ketOne⟫_ℂ = 0 := by simpa [overlap_def] using overlap_ketZero_ketOne
  have horth_eq : ∀ φ : ℝ, ⟪equatorVec φ, equatorVec (φ + Real.pi)⟫_ℂ = 0 := fun φ => by
    have hsq : overlap (equatorVec φ) (equatorVec (φ + Real.pi)) ^ 2 = 0 := by
      rw [overlap_equatorVec_sq, show φ + Real.pi - φ = Real.pi by ring, Real.cos_pi]; norm_num
    have h0 := sq_eq_zero_iff.mp hsq; rwa [overlap_def, norm_eq_zero] at h0
  have mk_orth : ∀ {f : Fin 2 → ComplexSpace 2},
      ‖f 0‖ = 1 → ‖f 1‖ = 1 → ⟪f 0, f 1⟫_ℂ = 0 → Orthonormal ℂ f := fun {f} h0 h1 h01 => by
    refine ⟨fun ⟨i, hi⟩ => by interval_cases i <;> assumption, fun {i j} hij => ?_⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact (hij rfl).elim
    · exact h01
    · change ⟪f 1, f 0⟫_ℂ = 0; rw [← inner_conj_symm, h01, map_zero]
    · exact (hij rfl).elim
  rw [isMutuallyUnbiasedBases_iff]; refine ⟨?_, ?_⟩
  · intro r; fin_cases r
    · exact mk_orth norm_ketZero norm_ketOne horth01
    · exact mk_orth (norm_equatorVec 0) (norm_equatorVec Real.pi)
        (show ⟪equatorVec 0, equatorVec Real.pi⟫_ℂ = 0 by simpa using horth_eq 0)
    · refine mk_orth (norm_equatorVec _) (norm_equatorVec _) ?_
      change ⟪equatorVec (Real.pi / 2), equatorVec (3 * Real.pi / 2)⟫_ℂ = 0
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring]; exact horth_eq (Real.pi / 2)
  · intro r s hrs i j
    have hsp0 : ∀ φ, overlap ketZero (equatorVec φ) ^ 2 = 1 / 2 := fun φ => by
      rw [overlap_ketZero_equatorVec, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsp1 : ∀ φ, overlap ketOne (equatorVec φ) ^ 2 = 1 / 2 := fun φ => by
      rw [overlap_ketOne_equatorVec, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have heq_cos : ∀ α β, Real.cos (β - α) = 0 →
        overlap (equatorVec α) (equatorVec β) ^ 2 = 1 / 2 := fun α β hc => by
      rw [overlap_equatorVec_sq, hc]; norm_num
    have hlt : ∀ a b : Fin 3, a < b → ∀ x y : Fin 2,
        overlap (qubitMaximalMUB a x) (qubitMaximalMUB b y) ^ 2 = 1 / 2 := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab x y; change a < b at hab
      rcases (by omega : a = 0 ∧ (b = 1 ∨ b = 2) ∨ a = 1 ∧ b = 2) with
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · fin_cases x <;> fin_cases y <;> simp [qubitMaximalMUB, hsp0, hsp1]
      · fin_cases x <;> fin_cases y <;> simp [qubitMaximalMUB, hsp0, hsp1]
      · fin_cases x <;> fin_cases y
        · exact heq_cos 0 (Real.pi / 2) (by simp)
        · exact heq_cos 0 (3 * Real.pi / 2) (by
            rw [show 3 * Real.pi / 2 - 0 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp)
        · exact heq_cos Real.pi (Real.pi / 2) (by
            rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.cos_neg]; simp)
        · exact heq_cos Real.pi (3 * Real.pi / 2) (by
            rw [show 3 * Real.pi / 2 - Real.pi = Real.pi / 2 by ring]; simp)
    rcases lt_trichotomy r s with h | rfl | h
    · simpa using hlt r s h i j
    · exact (hrs rfl).elim
    · rw [overlap_comm]; simpa using hlt s r h j i

end MutuallyUnbiasedBases

end Papers.arxiv_2504_21084

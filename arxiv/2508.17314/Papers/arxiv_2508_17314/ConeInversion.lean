module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17314.Transformations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lightlike-Cone Inversion and Conformal Shift of $\alpha$-Stationary Curves

Lightlike-cone inversion $\Psi(p) = \langle p, p\rangle^{-1} p$ (`coneInversion`) and its action
on $\alpha$-stationary curves in the Lorentz--Minkowski plane $\mathbb{L}^2$ for
`arXiv:2508.17314v1` under standard Lean axioms:

- Involution, causal-cone behavior (`negLorentzCone`, `posLorentzCone`, `upperNegCone`,
  `lowerNegCone`, `rightPosCone`, `leftPosCone`), and anticommutation with `coneSymmetry`;
- First and second derivatives of $\Psi \circ \gamma$ along arbitrary $C^2$ curves avoiding
  $\mathcal{C}$, conformal metric identity $Q((\Psi \circ \gamma)') = Q(\gamma') / Q(\gamma)^2$,
  and preservation of spacelike and timelike causal character;
- Conformal shift of the stationarity exponent $\alpha$ under $\Psi$ for all general $C^2$
  non-degenerate curves avoiding $\mathcal{C}$ ($\alpha \mapsto 2 - \alpha$ for spacelike curves
  in $\mathcal{C}^-$ and timelike curves in $\mathcal{C}^+$; $\alpha \mapsto -2 - \alpha$ for
  spacelike curves in $\mathcal{C}^+$ and timelike curves in $\mathcal{C}^-$), together with
  genuine-carrier counterexamples to unflipped timelike shifts;
- Action of $\Psi$ on hyperbolic circles $\mathbb{H}^1(r)$, pseudocircles $\mathbb{S}^1_1(r)$,
  the spacelike horizontal line $y = 1$, and the timelike vertical line $x = 1$.

## Main declarations

- `Papers.arxiv_2508_17314.coneInversion`,
  `Papers.arxiv_2508_17314.lorentzPlaneQuad_coneInversion`,
  `Papers.arxiv_2508_17314.coneInversion_coneInversion`,
  `Papers.arxiv_2508_17314.coneInversion_coneSymmetry`
- `Papers.arxiv_2508_17314.hasDerivAt_coneInversion_comp`,
  `Papers.arxiv_2508_17314.lorentzPlaneQuad_deriv_coneInversion_comp`,
  `Papers.arxiv_2508_17314.isSpacelikeCurveOn_coneInversion_comp_iff`,
  `Papers.arxiv_2508_17314.isTimelikeCurveOn_coneInversion_comp_iff`
- `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_timelike_posLorentzCone_iff`,
  `Papers.arxiv_2508_17314.counterexample_coneInversion_timelike_posLorentzCone`,
  `Papers.arxiv_2508_17314.counterexample_coneInversion_timelike_negLorentzCone`
- `Papers.arxiv_2508_17314.coneInversion_hyperbolicCircle`,
  `Papers.arxiv_2508_17314.coneInversion_pseudocircle`,
  `Papers.arxiv_2508_17314.coneInversion_horizontalLine_mem_hyperbolicCircle`,
  `Papers.arxiv_2508_17314.coneInversion_verticalLine_mem_pseudocircle`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  - Section 3 (`\label{ti}`, lines 299--344): `coneInversion`,
    `isSpacelikeCurveOn_coneInversion_comp_iff`, `isTimelikeCurveOn_coneInversion_comp_iff`,
    `isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff`,
    `isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff`,
    `isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff`,
    `isAlphaStationaryOn_coneInversion_timelike_posLorentzCone_iff`.
  - Section 3 (Examples (1)--(4), lines 348--353): `coneInversion_hyperbolicCircle`,
    `coneInversion_pseudocircle`, `coneInversion_horizontalLine_mem_hyperbolicCircle`,
    `isAlphaStationaryOn_coneInversion_horizontalLine_negLorentzCone`,
    `isAlphaStationaryOn_coneInversion_horizontalLine_posLorentzCone_right`,
    `isAlphaStationaryOn_coneInversion_horizontalLine_posLorentzCone_left`,
    `coneInversion_verticalLine_mem_pseudocircle`,
    `isAlphaStationaryOn_coneInversion_verticalLine_posLorentzCone`,
    `isAlphaStationaryOn_coneInversion_verticalLine_negLorentzCone_upper`,
    `isAlphaStationaryOn_coneInversion_verticalLine_negLorentzCone_lower`.

## Formalization Notes

In Section 3 (`\label{ti}`, lines 331--337 of `arXiv:2508.17314v1`), the lightlike-cone inversion
exponent shift $\alpha \mapsto 2 - \alpha$ in $\mathcal{C}^-$ and $\alpha \mapsto -2 - \alpha$ in
$\mathcal{C}^+$ is stated uniformly for all non-degenerate curves; similarly, line 301 states that
$\Psi$ preserves the components of both $\mathcal{C}^+$ and $\mathcal{C}^-$, whereas lines 340 and
349 note that $\Psi$ interchanges the two components of $\mathbb{H}^1(r) \subset \mathcal{C}^-$.
Because $\Phi$ swaps $\mathcal{C}^-$ and $\mathcal{C}^+$ while $\Psi(\Phi(p)) = -\Phi(\Psi(p))$,
for timelike curves the shift is reversed: $\alpha \mapsto -2 - \alpha$ in $\mathcal{C}^-$ and
$\alpha \mapsto 2 - \alpha$ in $\mathcal{C}^+$. Likewise, in Example (4) (line 352 of
`arXiv:2508.17314v1`), the image under $\Psi$ of the $0$-stationary timelike vertical line $x = 1$
on $|s| < 1$ ($\mathcal{C}^+$) is a $2$-stationary pseudocircle branch (`2 - 0 = 2`), whereas on
$|s| > 1$ ($\mathcal{C}^-$) its image branches are $(-2)$-stationary (`-2 - 0 = -2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Algebraic and Cone-Component Properties of `coneInversion` -/

section ConeInversionAlgebra

/-- Inversion $\Psi(p) = \langle p, p\rangle^{-1} p$ with respect to the lightlike cone
$\mathcal{C}$ on $\mathbb{L}^2$. -/
def coneInversion (p : ℝ × ℝ) : ℝ × ℝ := (lorentzPlaneQuad p)⁻¹ • p

theorem coneInversion_def : coneInversion = fun p : ℝ × ℝ ↦ (lorentzPlaneQuad p)⁻¹ • p := by rfl

@[simp, grind =] theorem coneInversion_apply (p : ℝ × ℝ) :
    coneInversion p = (lorentzPlaneQuad p)⁻¹ • p := by rfl

theorem coneInversion_neg (p : ℝ × ℝ) : coneInversion (-p) = -coneInversion p := by
  rw [coneInversion_apply, coneInversion_apply, lorentzPlaneQuad_neg, smul_neg]

/-- Norm-squared identity $Q(\Psi(p)) = Q(p)^{-1}$ for all $p \in \mathbb{L}^2$. -/
theorem lorentzPlaneQuad_coneInversion (p : ℝ × ℝ) :
    lorentzPlaneQuad (coneInversion p) = (lorentzPlaneQuad p)⁻¹ := by
  rw [coneInversion_apply, lorentzPlaneQuad_smul]
  by_cases hq : lorentzPlaneQuad p = 0
  · rw [hq]; norm_num
  · field_simp [hq]

/-- `coneInversion` is an involution outside `lightlikeCone`. -/
theorem coneInversion_coneInversion {p : ℝ × ℝ} (hp : p ∉ lightlikeCone) :
    coneInversion (coneInversion p) = p := by
  have hq : lorentzPlaneQuad p ≠ 0 := mt mem_lightlikeCone_iff.mpr hp
  rw [coneInversion_apply, lorentzPlaneQuad_coneInversion, inv_inv, coneInversion_apply,
    smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- `coneInversion` anticommutes with `coneSymmetry`. -/
theorem coneInversion_coneSymmetry (p : ℝ × ℝ) :
    coneInversion (coneSymmetry p) = -coneSymmetry (coneInversion p) := by
  rw [coneInversion_apply, coneInversion_apply, lorentzPlaneQuad_coneSymmetry, inv_neg,
    map_smul, neg_smul]

theorem coneInversion_notMem_lightlikeCone_iff {p : ℝ × ℝ} :
    coneInversion p ∉ lightlikeCone ↔ p ∉ lightlikeCone := by
  rw [mem_lightlikeCone_iff, mem_lightlikeCone_iff, lorentzPlaneQuad_coneInversion, inv_eq_zero]

theorem coneInversion_mem_negLorentzCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ negLorentzCone ↔ p ∈ negLorentzCone := by
  rw [mem_negLorentzCone_iff, mem_negLorentzCone_iff, lorentzPlaneQuad_coneInversion, inv_lt_zero]

theorem coneInversion_mem_posLorentzCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ posLorentzCone ↔ p ∈ posLorentzCone := by
  rw [mem_posLorentzCone_iff, mem_posLorentzCone_iff, lorentzPlaneQuad_coneInversion, inv_pos]

/-- `coneInversion` maps `upperNegCone` into `lowerNegCone`. -/
theorem coneInversion_mem_lowerNegCone_of_mem_upperNegCone {p : ℝ × ℝ} (hp : p ∈ upperNegCone) :
    coneInversion p ∈ lowerNegCone := by
  have hneg : lorentzPlaneQuad p < 0 := mem_negLorentzCone_iff.mp
    (negLorentzCone_eq_union ▸ Or.inl hp)
  have hinv_neg : (lorentzPlaneQuad p)⁻¹ < 0 := inv_lt_zero.mpr hneg
  rw [mem_upperNegCone_iff] at hp
  rw [mem_lowerNegCone_iff, coneInversion_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_eq_mul, abs_mul, abs_of_neg hinv_neg]
  nlinarith [abs_nonneg p.1]

/-- `coneInversion` maps `lowerNegCone` into `upperNegCone`. -/
theorem coneInversion_mem_upperNegCone_of_mem_lowerNegCone {p : ℝ × ℝ} (hp : p ∈ lowerNegCone) :
    coneInversion p ∈ upperNegCone := by
  have hneg : lorentzPlaneQuad p < 0 := mem_negLorentzCone_iff.mp
    (negLorentzCone_eq_union ▸ Or.inr hp)
  have hinv_neg : (lorentzPlaneQuad p)⁻¹ < 0 := inv_lt_zero.mpr hneg
  rw [mem_lowerNegCone_iff] at hp
  rw [mem_upperNegCone_iff, coneInversion_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_eq_mul, abs_mul, abs_of_neg hinv_neg]
  nlinarith [abs_nonneg p.1]

theorem coneInversion_mem_lowerNegCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ lowerNegCone ↔ p ∈ upperNegCone := by
  refine ⟨fun h ↦ ?_, coneInversion_mem_lowerNegCone_of_mem_upperNegCone⟩
  have hneg : coneInversion p ∈ negLorentzCone := negLorentzCone_eq_union ▸ Or.inr h
  have hp_not := notMem_lightlikeCone_of_mem_negLorentzCone
    (coneInversion_mem_negLorentzCone_iff.mp hneg)
  have h' := coneInversion_mem_upperNegCone_of_mem_lowerNegCone h
  rwa [coneInversion_coneInversion hp_not] at h'

theorem coneInversion_mem_upperNegCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ upperNegCone ↔ p ∈ lowerNegCone := by
  refine ⟨fun h ↦ ?_, coneInversion_mem_upperNegCone_of_mem_lowerNegCone⟩
  have hneg : coneInversion p ∈ negLorentzCone := negLorentzCone_eq_union ▸ Or.inl h
  have hp_not := notMem_lightlikeCone_of_mem_negLorentzCone
    (coneInversion_mem_negLorentzCone_iff.mp hneg)
  have h' := coneInversion_mem_lowerNegCone_of_mem_upperNegCone h
  rwa [coneInversion_coneInversion hp_not] at h'

/-- `coneInversion` preserves `rightPosCone`. -/
theorem coneInversion_mem_rightPosCone_of_mem_rightPosCone {p : ℝ × ℝ} (hp : p ∈ rightPosCone) :
    coneInversion p ∈ rightPosCone := by
  have hpos : 0 < lorentzPlaneQuad p := mem_posLorentzCone_iff.mp
    (posLorentzCone_eq_union ▸ Or.inl hp)
  have hinv_pos : 0 < (lorentzPlaneQuad p)⁻¹ := inv_pos.mpr hpos
  rw [mem_rightPosCone_iff] at hp ⊢
  rw [coneInversion_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos hinv_pos]
  exact mul_lt_mul_of_pos_left hp hinv_pos

/-- `coneInversion` preserves `leftPosCone`. -/
theorem coneInversion_mem_leftPosCone_of_mem_leftPosCone {p : ℝ × ℝ} (hp : p ∈ leftPosCone) :
    coneInversion p ∈ leftPosCone := by
  have hpos : 0 < lorentzPlaneQuad p := mem_posLorentzCone_iff.mp
    (posLorentzCone_eq_union ▸ Or.inr hp)
  have hinv_pos : 0 < (lorentzPlaneQuad p)⁻¹ := inv_pos.mpr hpos
  rw [mem_leftPosCone_iff] at hp ⊢
  rw [coneInversion_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos hinv_pos]
  nlinarith [abs_nonneg p.2]

theorem coneInversion_mem_rightPosCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ rightPosCone ↔ p ∈ rightPosCone := by
  refine ⟨fun h ↦ ?_, coneInversion_mem_rightPosCone_of_mem_rightPosCone⟩
  have hpos : coneInversion p ∈ posLorentzCone := posLorentzCone_eq_union ▸ Or.inl h
  have hp_not := notMem_lightlikeCone_of_mem_posLorentzCone
    (coneInversion_mem_posLorentzCone_iff.mp hpos)
  have h' := coneInversion_mem_rightPosCone_of_mem_rightPosCone h
  rwa [coneInversion_coneInversion hp_not] at h'

theorem coneInversion_mem_leftPosCone_iff {p : ℝ × ℝ} :
    coneInversion p ∈ leftPosCone ↔ p ∈ leftPosCone := by
  refine ⟨fun h ↦ ?_, coneInversion_mem_leftPosCone_of_mem_leftPosCone⟩
  have hpos : coneInversion p ∈ posLorentzCone := posLorentzCone_eq_union ▸ Or.inr h
  have hp_not := notMem_lightlikeCone_of_mem_posLorentzCone
    (coneInversion_mem_posLorentzCone_iff.mp hpos)
  have h' := coneInversion_mem_leftPosCone_of_mem_leftPosCone h
  rwa [coneInversion_coneInversion hp_not] at h'

end ConeInversionAlgebra

/-! ### 2. Differential Calculus and Conformal Shift of `coneInversion` -/

section ConeInversionCalculus

/-- Smoothness of `coneInversion ∘ γ` along any $C^2$ curve avoiding `lightlikeCone`. -/
theorem contDiffOn_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffOn ℝ 2 γ I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone) :
    ContDiffOn ℝ 2 (coneInversion ∘ γ) I := by
  have hquad_smooth : ContDiff ℝ 2 lorentzPlaneQuad := by
    rw [lorentzPlaneQuad_def]; exact (contDiff_fst.pow 2).sub (contDiff_snd.pow 2)
  have hq : ContDiffOn ℝ 2 (fun t ↦ lorentzPlaneQuad (γ t)) I := hquad_smooth.comp_contDiffOn hγ
  have hq_ne : ∀ t ∈ I, lorentzPlaneQuad (γ t) ≠ 0 := fun t ht ↦
    mt mem_lightlikeCone_iff.mpr (hcone t ht)
  change ContDiffOn ℝ 2 (fun t ↦ (lorentzPlaneQuad (γ t))⁻¹ • γ t) I
  exact (hq.inv hq_ne).smul hγ

/-- `HasDerivAt` formula for `coneInversion ∘ γ` at $t \in I$ along a $C^2$ curve avoiding
`lightlikeCone`. -/
theorem hasDerivAt_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (coneInversion ∘ γ)
      ((lorentzPlaneQuad (γ t))⁻¹ • deriv γ t -
        (2 * lorentzPlaneBilin (γ t) (deriv γ t) / lorentzPlaneQuad (γ t) ^ 2) • γ t) t := by
  have hdγ := (differentiableAt_of_contDiffOn_two hI hγ ht).hasDerivAt
  have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
  change HasDerivAt (fun s ↦ (lorentzPlaneQuad (γ s))⁻¹ • γ s) _ t
  refine (((hasDerivAt_lorentzPlaneQuad hdγ).inv hq_ne).smul hdγ).congr_deriv ?_
  ext <;> simp <;> ring

/-- First derivative of `coneInversion ∘ γ` at $t \in I$. -/
theorem deriv_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone)
    {t : ℝ} (ht : t ∈ I) :
    deriv (coneInversion ∘ γ) t =
      (lorentzPlaneQuad (γ t))⁻¹ • deriv γ t -
        (2 * lorentzPlaneBilin (γ t) (deriv γ t) / lorentzPlaneQuad (γ t) ^ 2) • γ t :=
  (hasDerivAt_coneInversion_comp hI hγ hcone ht).deriv

/-- Conformal velocity identity $Q((\Psi \circ \gamma)'(t)) = Q(\gamma'(t)) / Q(\gamma(t))^2$. -/
theorem lorentzPlaneQuad_deriv_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone)
    {t : ℝ} (ht : t ∈ I) :
    lorentzPlaneQuad (deriv (coneInversion ∘ γ) t) =
      lorentzPlaneQuad (deriv γ t) / lorentzPlaneQuad (γ t) ^ 2 := by
  have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
  rw [deriv_coneInversion_comp hI hγ hcone ht, lorentzPlaneQuad_sub, lorentzPlaneQuad_smul,
    lorentzPlaneQuad_smul, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
    lorentzPlaneBilin_comm (deriv γ t) (γ t)]
  field_simp [hq_ne]; ring

private theorem contDiffOn_of_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hc2_inv : ContDiffOn ℝ 2 (coneInversion ∘ γ) I)
    (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone) : ContDiffOn ℝ 2 γ I :=
  (contDiffOn_coneInversion_comp hc2_inv fun t ht ↦
    coneInversion_notMem_lightlikeCone_iff.mpr (hcone t ht)).congr
    (fun t ht ↦ (coneInversion_coneInversion (hcone t ht)).symm)

/-- `coneInversion` preserves spacelike curves on any open set `I` avoiding `lightlikeCone`. -/
theorem isSpacelikeCurveOn_coneInversion_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone) :
    IsSpacelikeCurveOn I (coneInversion ∘ γ) ↔ IsSpacelikeCurveOn I γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isSpacelikeCurveOn_iff.mp h with ⟨hc2_inv, hpos_inv⟩
    have hc2 := contDiffOn_of_coneInversion_comp hc2_inv hcone
    refine isSpacelikeCurveOn_iff.mpr ⟨hc2, fun t ht ↦ ?_⟩
    have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
    have hpos := hpos_inv t ht
    rw [lorentzPlaneQuad_deriv_coneInversion_comp hI hc2 hcone ht] at hpos
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hq_ne)).mp hpos
  · rcases isSpacelikeCurveOn_iff.mp h with ⟨hc2, hpos⟩
    refine isSpacelikeCurveOn_iff.mpr ⟨contDiffOn_coneInversion_comp hc2 hcone, fun t ht ↦ ?_⟩
    have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
    rw [lorentzPlaneQuad_deriv_coneInversion_comp hI hc2 hcone ht]
    exact div_pos (hpos t ht) (sq_pos_of_ne_zero hq_ne)

/-- `coneInversion` preserves timelike curves on any open set `I` avoiding `lightlikeCone`. -/
theorem isTimelikeCurveOn_coneInversion_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone) :
    IsTimelikeCurveOn I (coneInversion ∘ γ) ↔ IsTimelikeCurveOn I γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isTimelikeCurveOn_iff.mp h with ⟨hc2_inv, hneg_inv⟩
    have hc2 := contDiffOn_of_coneInversion_comp hc2_inv hcone
    refine isTimelikeCurveOn_iff.mpr ⟨hc2, fun t ht ↦ ?_⟩
    have hneg := hneg_inv t ht
    rw [lorentzPlaneQuad_deriv_coneInversion_comp hI hc2 hcone ht, div_neg_iff] at hneg
    exact hneg.elim (fun ⟨_, hf⟩ ↦ absurd hf (not_lt_of_ge (sq_nonneg _))) And.left
  · rcases isTimelikeCurveOn_iff.mp h with ⟨hc2, hneg⟩
    refine isTimelikeCurveOn_iff.mpr ⟨contDiffOn_coneInversion_comp hc2 hcone, fun t ht ↦ ?_⟩
    have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
    rw [lorentzPlaneQuad_deriv_coneInversion_comp hI hc2 hcone ht]
    exact div_neg_of_neg_of_pos (hneg t ht) (sq_pos_of_ne_zero hq_ne)

/-- `coneInversion` preserves non-degeneracy of curves on any open set `I` avoiding
`lightlikeCone`. -/
theorem isNonDegenerateCurveOn_coneInversion_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone) :
    IsNonDegenerateCurveOn I (coneInversion ∘ γ) ↔ IsNonDegenerateCurveOn I γ := by
  rw [isNonDegenerateCurveOn_iff, isNonDegenerateCurveOn_iff,
    isSpacelikeCurveOn_coneInversion_comp_iff hI hcone,
    isTimelikeCurveOn_coneInversion_comp_iff hI hcone]

/-- Second derivative of `coneInversion ∘ γ` at $t \in I$ along a $C^2$ curve avoiding
`lightlikeCone`. -/
theorem deriv_deriv_coneInversion_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone)
    {t : ℝ} (ht : t ∈ I) :
    deriv (deriv (coneInversion ∘ γ)) t =
      (lorentzPlaneQuad (γ t))⁻¹ • deriv (deriv γ) t -
        (4 * lorentzPlaneBilin (γ t) (deriv γ t) / lorentzPlaneQuad (γ t) ^ 2) • deriv γ t -
        ((2 * (lorentzPlaneQuad (deriv γ t) + lorentzPlaneBilin (γ t) (deriv (deriv γ) t)) *
            lorentzPlaneQuad (γ t) -
          8 * lorentzPlaneBilin (γ t) (deriv γ t) ^ 2) /
          lorentzPlaneQuad (γ t) ^ 3) • γ t := by
  have hd_ev : deriv (coneInversion ∘ γ) =ᶠ[𝓝 t] fun s ↦
      (lorentzPlaneQuad (γ s))⁻¹ • deriv γ s -
        (2 * lorentzPlaneBilin (γ s) (deriv γ s) / lorentzPlaneQuad (γ s) ^ 2) • γ s := by
    filter_upwards [hI.mem_nhds ht] with s hs using deriv_coneInversion_comp hI hγ hcone hs
  have hdγ := (differentiableAt_of_contDiffOn_two hI hγ ht).hasDerivAt
  have hddγ := (differentiableAt_deriv_of_contDiffOn_two hI hγ ht).hasDerivAt
  have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
  have hdq := hasDerivAt_lorentzPlaneQuad hdγ
  have hdbilin := (hasDerivAt_lorentzPlaneBilin hdγ hddγ).const_mul 2
  have hdq2 := hdq.pow 2
  have h1 : HasDerivAt (fun s ↦ (lorentzPlaneQuad (γ s))⁻¹ • deriv γ s) _ t :=
    (hdq.inv hq_ne).smul hddγ
  have h2 : HasDerivAt
      (fun s ↦ (2 * lorentzPlaneBilin (γ s) (deriv γ s) / lorentzPlaneQuad (γ s) ^ 2) • γ s) _ t :=
    (hdbilin.div hdq2 (pow_ne_zero 2 hq_ne)).smul hdγ
  rw [(hd_ev.hasDerivAt_iff.mpr (h1.sub h2)).deriv, ← lorentzPlaneQuad_eq_bilin_self]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat]
    <;> field_simp [hq_ne] <;> ring

private def conformalReflectedNormal (p N : ℝ × ℝ) : ℝ × ℝ :=
  |lorentzPlaneQuad p| •
    ((lorentzPlaneQuad p)⁻¹ • N - (2 * lorentzPlaneBilin p N / lorentzPlaneQuad p ^ 2) • p)

private theorem lorentzPlaneBilin_conformalReflectedNormal (p N w : ℝ × ℝ) :
    lorentzPlaneBilin (conformalReflectedNormal p N) w =
      |lorentzPlaneQuad p| * ((lorentzPlaneQuad p)⁻¹ * lorentzPlaneBilin N w -
        (2 * lorentzPlaneBilin N p / lorentzPlaneQuad p ^ 2) * lorentzPlaneBilin p w) := by
  dsimp [conformalReflectedNormal]
  rw [LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, lorentzPlaneBilin_comm p N]

private theorem isAlphaStationaryOn_coneInversion_of_signs {α β : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (hnd : IsNonDegenerateCurveOn I γ)
    (hcone : ∀ t ∈ I, γ t ∉ lightlikeCone)
    (hβ : ∀ t ∈ I, β = -2 * (lorentzPlaneQuad (deriv γ t) / |lorentzPlaneQuad (deriv γ t)|) *
      (lorentzPlaneQuad (γ t) / |lorentzPlaneQuad (γ t)|) - α) :
    IsAlphaStationaryOn α I γ ↔ IsAlphaStationaryOn β I (coneInversion ∘ γ) := by
  have hc2 := hnd.contDiffOn
  have hnd_inv := (isNonDegenerateCurveOn_coneInversion_comp_iff hI hcone).mpr hnd
  have hcone_inv : ∀ t ∈ I, (coneInversion ∘ γ) t ∉ lightlikeCone := fun t ht ↦
    coneInversion_notMem_lightlikeCone_iff.mpr (hcone t ht)
  rw [isAlphaStationaryOn_iff, isAlphaStationaryOn_iff,
    and_iff_right hnd, and_iff_right hcone, and_iff_right hnd_inv, and_iff_right hcone_inv]
  refine forall₂_congr fun t ht ↦ ?_
  have hq_ne : lorentzPlaneQuad (γ t) ≠ 0 := mt mem_lightlikeCone_iff.mpr (hcone t ht)
  have hd_ne : lorentzPlaneQuad (deriv γ t) ≠ 0 := hnd.lorentzPlaneQuad_deriv_ne_zero ht
  have hd_inv_ne := hnd_inv.lorentzPlaneQuad_deriv_ne_zero ht
  set NΨ := conformalReflectedNormal (γ t) (lorentzUnitNormal γ t)
  have horth : lorentzPlaneBilin NΨ (deriv (coneInversion ∘ γ) t) = 0 := by
    rw [deriv_coneInversion_comp hI hc2 hcone ht, lorentzPlaneBilin_conformalReflectedNormal]
    simp only [map_sub, map_smul, smul_eq_mul, lorentzPlaneBilin_lorentzUnitNormal_deriv,
      ← lorentzPlaneQuad_eq_bilin_self]
    field_simp [hq_ne]; ring
  have hnorm : |lorentzPlaneQuad NΨ| = 1 := by
    have hquad : lorentzPlaneQuad NΨ = lorentzPlaneQuad (lorentzUnitNormal γ t) := by
      dsimp [NΨ, conformalReflectedNormal]
      rw [lorentzPlaneQuad_smul, sq_abs, lorentzPlaneQuad_sub, lorentzPlaneQuad_smul,
        lorentzPlaneQuad_smul, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
        lorentzPlaneBilin_comm (γ t) (lorentzUnitNormal γ t)]
      field_simp [hq_ne]; ring
    rw [hquad, abs_lorentzPlaneQuad_lorentzUnitNormal hd_ne]
  have hNΨ_dd : lorentzPlaneBilin NΨ (deriv (deriv (coneInversion ∘ γ)) t) =
      (|lorentzPlaneQuad (γ t)| / lorentzPlaneQuad (γ t) ^ 2) *
        lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) +
      (2 * |lorentzPlaneQuad (γ t)| * lorentzPlaneQuad (deriv γ t) /
        lorentzPlaneQuad (γ t) ^ 3) * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) := by
    rw [deriv_deriv_coneInversion_comp hI hc2 hcone ht, lorentzPlaneBilin_conformalReflectedNormal]
    simp only [map_sub, map_smul, smul_eq_mul, lorentzPlaneBilin_lorentzUnitNormal_deriv,
      ← lorentzPlaneQuad_eq_bilin_self]
    field_simp [hq_ne]; ring
  have hNΨ_γ : lorentzPlaneBilin NΨ (coneInversion (γ t)) =
      -(|lorentzPlaneQuad (γ t)| / lorentzPlaneQuad (γ t) ^ 2) *
        lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) := by
    rw [coneInversion_apply, lorentzPlaneBilin_conformalReflectedNormal, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← lorentzPlaneQuad_eq_bilin_self]
    field_simp [hq_ne]; ring
  rw [isAlphaStationaryEqAt_iff_unitNormal hd_inv_ne horth hnorm, hNΨ_dd, Function.comp_apply,
    hNΨ_γ, lorentzPlaneQuad_deriv_coneInversion_comp hI hc2 hcone ht,
    lorentzPlaneQuad_coneInversion, isAlphaStationaryEqAt_iff, lorentzCurvature_apply,
    abs_div, abs_inv, abs_sq, hβ t ht]
  have habs_q_ne : |lorentzPlaneQuad (γ t)| ≠ 0 := abs_ne_zero.mpr hq_ne
  have habs_d_ne : |lorentzPlaneQuad (deriv γ t)| ≠ 0 := abs_ne_zero.mpr hd_ne
  have hsq_q : |lorentzPlaneQuad (γ t)| ^ 2 = lorentzPlaneQuad (γ t) ^ 2 := sq_abs _
  set Ndd := lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t)
  set Nγ := lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t)
  constructor
  · intro h
    field_simp [hq_ne, hd_ne, habs_q_ne, habs_d_ne] at h ⊢
    linear_combination |lorentzPlaneQuad (γ t)| * h + Ndd * hsq_q
  · intro h
    field_simp [hq_ne, hd_ne, habs_q_ne, habs_d_ne] at h ⊢
    have hlin : |lorentzPlaneQuad (γ t)| *
        (Ndd * |lorentzPlaneQuad (γ t)| - α * Nγ * |lorentzPlaneQuad (deriv γ t)|) = 0 := by
      linear_combination -h + Ndd * hsq_q
    exact (mul_eq_zero.mp hlin).elim (fun h0 ↦ absurd h0 habs_q_ne) fun hgoal ↦ by linarith

/-- Conformal shift of $\alpha$-stationarity under `coneInversion` for spacelike curves in
$\mathcal{C}^-$: $\gamma$ is $\alpha$-stationary iff $\Psi \circ \gamma$ is
$(2 - \alpha)$-stationary. -/
theorem isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone) :
    IsAlphaStationaryOn α I γ ↔ IsAlphaStationaryOn (2 - α) I (coneInversion ∘ γ) := by
  refine isAlphaStationaryOn_coneInversion_of_signs hI
    (isNonDegenerateCurveOn_iff.mpr (Or.inl hsp))
    (fun t ht ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone ht)) fun t ht ↦ ?_
  have hd_pos : 0 < lorentzPlaneQuad (deriv γ t) := (isSpacelikeCurveOn_iff.mp hsp).2 t ht
  have hq_neg : lorentzPlaneQuad (γ t) < 0 := mem_negLorentzCone_iff.mp (hcone ht)
  rw [abs_of_pos hd_pos, div_self hd_pos.ne', abs_of_neg hq_neg, div_neg, div_self hq_neg.ne]; ring

/-- Conformal shift of $\alpha$-stationarity under `coneInversion` for spacelike curves in
$\mathcal{C}^+$: $\gamma$ is $\alpha$-stationary iff $\Psi \circ \gamma$ is
$(-2 - \alpha)$-stationary. -/
theorem isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (hsp : IsSpacelikeCurveOn I γ)
    (hcone : MapsTo γ I posLorentzCone) :
    IsAlphaStationaryOn α I γ ↔ IsAlphaStationaryOn (-2 - α) I (coneInversion ∘ γ) := by
  refine isAlphaStationaryOn_coneInversion_of_signs hI
    (isNonDegenerateCurveOn_iff.mpr (Or.inl hsp))
    (fun t ht ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone ht)) fun t ht ↦ ?_
  have hd_pos : 0 < lorentzPlaneQuad (deriv γ t) := (isSpacelikeCurveOn_iff.mp hsp).2 t ht
  have hq_pos : 0 < lorentzPlaneQuad (γ t) := mem_posLorentzCone_iff.mp (hcone ht)
  rw [abs_of_pos hd_pos, div_self hd_pos.ne', abs_of_pos hq_pos, div_self hq_pos.ne']; ring

/-- Sharp conformal shift of $\alpha$-stationarity under `coneInversion` for timelike curves in
$\mathcal{C}^-$: $\gamma$ is $\alpha$-stationary iff $\Psi \circ \gamma$ is
$(-2 - \alpha)$-stationary. -/
theorem isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (htl : IsTimelikeCurveOn I γ)
    (hcone : MapsTo γ I negLorentzCone) :
    IsAlphaStationaryOn α I γ ↔ IsAlphaStationaryOn (-2 - α) I (coneInversion ∘ γ) := by
  refine isAlphaStationaryOn_coneInversion_of_signs hI
    (isNonDegenerateCurveOn_iff.mpr (Or.inr htl))
    (fun t ht ↦ notMem_lightlikeCone_of_mem_negLorentzCone (hcone ht)) fun t ht ↦ ?_
  have hd_neg : lorentzPlaneQuad (deriv γ t) < 0 := (isTimelikeCurveOn_iff.mp htl).2 t ht
  have hq_neg : lorentzPlaneQuad (γ t) < 0 := mem_negLorentzCone_iff.mp (hcone ht)
  rw [abs_of_neg hd_neg, div_neg, div_self hd_neg.ne, abs_of_neg hq_neg, div_neg,
    div_self hq_neg.ne]; ring

/-- Sharp conformal shift of $\alpha$-stationarity under `coneInversion` for timelike curves in
$\mathcal{C}^+$: $\gamma$ is $\alpha$-stationary iff $\Psi \circ \gamma$ is
$(2 - \alpha)$-stationary. -/
theorem isAlphaStationaryOn_coneInversion_timelike_posLorentzCone_iff {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) (htl : IsTimelikeCurveOn I γ)
    (hcone : MapsTo γ I posLorentzCone) :
    IsAlphaStationaryOn α I γ ↔ IsAlphaStationaryOn (2 - α) I (coneInversion ∘ γ) := by
  refine isAlphaStationaryOn_coneInversion_of_signs hI
    (isNonDegenerateCurveOn_iff.mpr (Or.inr htl))
    (fun t ht ↦ notMem_lightlikeCone_of_mem_posLorentzCone (hcone ht)) fun t ht ↦ ?_
  have hd_neg : lorentzPlaneQuad (deriv γ t) < 0 := (isTimelikeCurveOn_iff.mp htl).2 t ht
  have hq_pos : 0 < lorentzPlaneQuad (γ t) := mem_posLorentzCone_iff.mp (hcone ht)
  rw [abs_of_neg hd_neg, div_neg, div_self hd_neg.ne, abs_of_pos hq_pos, div_self hq_pos.ne']; ring

end ConeInversionCalculus

/-! ### 3. Counterexamples for Timelike Shifts and Inversion of Circles and Lines -/

section CounterexamplesAndExamples

/-- Genuine-carrier counterexample in $\mathcal{C}^+$: the unit pseudocircle branch
$\gamma(s) = (\cosh s, \sinh s)$ on $\mathbb{R}$ is a $1$-stationary timelike curve in
$\mathcal{C}^+$ fixed by `coneInversion`, hence $1$-stationary ($2 - 1 = 1$) and not
$(-3)$-stationary ($-2 - 1 = -3$). -/
theorem counterexample_coneInversion_timelike_posLorentzCone :
    IsTimelikeCurveOn univ (polarPosCurve (fun _ ↦ 1)) ∧
      MapsTo (polarPosCurve (fun _ ↦ 1)) univ posLorentzCone ∧
      IsAlphaStationaryOn 1 univ (polarPosCurve (fun _ ↦ 1)) ∧
      coneInversion ∘ polarPosCurve (fun _ ↦ 1) = polarPosCurve (fun _ ↦ 1) ∧
      IsAlphaStationaryOn 1 univ (coneInversion ∘ polarPosCurve (fun _ ↦ 1)) ∧
      ¬ IsAlphaStationaryOn (-3) univ (coneInversion ∘ polarPosCurve (fun _ ↦ 1)) := by
  have hρ : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) univ := contDiffOn_const
  have hpos : ∀ s ∈ (univ : Set ℝ), 0 < (fun _ : ℝ ↦ (1 : ℝ)) s := fun _ _ ↦ zero_lt_one
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have htl_cond : ∀ s ∈ (univ : Set ℝ), deriv (fun _ : ℝ ↦ (1 : ℝ)) s ^ 2 < (1 : ℝ) ^ 2 := by
    intro s _; rw [hd1]; norm_num
  have htl := (isTimelikeCurveOn_polarPosCurve_iff isOpen_univ hρ).mpr htl_cond
  have hmaps : MapsTo (polarPosCurve (fun _ ↦ 1)) univ posLorentzCone := fun _ _ ↦
    polarPosCurve_mem_posLorentzCone one_ne_zero
  have hstat1 : IsAlphaStationaryOn 1 univ (polarPosCurve (fun _ ↦ 1)) := by
    rw [isAlphaStationaryOn_polarPosCurve_timelike_iff isOpen_univ hρ hpos htl_cond]
    intro s _; rw [hd1, deriv_const]; ring
  have hfix : coneInversion ∘ polarPosCurve (fun _ ↦ 1) = polarPosCurve (fun _ ↦ 1) :=
    funext fun s ↦ by
      rw [Function.comp_apply, coneInversion_apply, lorentzPlaneQuad_polarPosCurve]; simp
  refine ⟨htl, hmaps, hstat1, hfix, ?_, fun hstat3 ↦ ?_⟩
  · rwa [hfix]
  · rw [hfix, isAlphaStationaryOn_polarPosCurve_timelike_iff isOpen_univ hρ hpos htl_cond] at hstat3
    have h0 := hstat3 0 (mem_univ 0)
    rw [hd1, deriv_const] at h0; norm_num at h0

private theorem isTimelike_and_zeroStationary_verticalLine {I : Set ℝ}
    (hcone : ∀ s ∈ I, ((1 : ℝ), s) ∉ lightlikeCone) :
    IsTimelikeCurveOn I (fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      IsAlphaStationaryOn 0 I (fun s : ℝ ↦ ((1 : ℝ), s)) := by
  have hd : deriv (fun u : ℝ ↦ ((1 : ℝ), u)) = fun _ ↦ (0, 1) :=
    funext fun u ↦ ((hasDerivAt_const u (1 : ℝ)).prodMk (hasDerivAt_id u)).deriv
  have htl : IsTimelikeCurveOn I (fun s : ℝ ↦ ((1 : ℝ), s)) := by
    refine isTimelikeCurveOn_iff.mpr ⟨contDiffOn_const.prodMk contDiffOn_id, fun s _ ↦ ?_⟩
    rw [hd, lorentzPlaneQuad_apply]; norm_num
  refine ⟨htl, isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_iff.mpr (Or.inr htl), hcone,
    fun s _ ↦ ?_⟩⟩
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_apply, hd, deriv_const]; simp

/-- Genuine-carrier counterexample in $\mathcal{C}^-$: the vertical line $\gamma(s) = (1, s)$ on
$(1, \infty)$ is a $0$-stationary timelike curve in $\mathcal{C}^-$ whose image under
`coneInversion` is $(-2)$-stationary ($-2 - 0 = -2$) and not $2$-stationary ($2 - 0 = 2$). -/
theorem counterexample_coneInversion_timelike_negLorentzCone :
    IsTimelikeCurveOn (Ioi 1) (fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      MapsTo (fun s : ℝ ↦ ((1 : ℝ), s)) (Ioi 1) negLorentzCone ∧
      IsAlphaStationaryOn 0 (Ioi 1) (fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      IsAlphaStationaryOn (-2) (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      ¬ IsAlphaStationaryOn 2 (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) := by
  have hmaps : MapsTo (fun s : ℝ ↦ ((1 : ℝ), s)) (Ioi 1) negLorentzCone := fun s hs ↦ by
    rw [mem_Ioi] at hs; rw [mem_negLorentzCone_iff, lorentzPlaneQuad_apply]; nlinarith
  have hnot_cone : ∀ s ∈ Ioi (1 : ℝ), ((1 : ℝ), s) ∉ lightlikeCone := fun s hs ↦
    notMem_lightlikeCone_of_mem_negLorentzCone (hmaps hs)
  rcases isTimelike_and_zeroStationary_verticalLine hnot_cone with ⟨htl, hstat0⟩
  have hshift0 := (isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff (α := 0)
    isOpen_Ioi htl hmaps).mp hstat0
  rw [show (-2 : ℝ) - 0 = -2 by ring] at hshift0
  refine ⟨htl, hmaps, hstat0, hshift0, fun hstat2 ↦ ?_⟩
  have hback : IsAlphaStationaryOn (-4) (Ioi 1) (fun s : ℝ ↦ ((1 : ℝ), s)) := by
    refine (isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff (α := -4)
      isOpen_Ioi htl hmaps).mpr ?_
    rwa [show (-2 : ℝ) - -4 = 2 by ring]
  have h2 := isAlphaStationaryEqAt_iff.mp ((isAlphaStationaryOn_iff.mp hback).2.2 2 (by norm_num))
  have hd : deriv (fun u : ℝ ↦ ((1 : ℝ), u)) = fun _ ↦ (0, 1) :=
    funext fun u ↦ ((hasDerivAt_const u (1 : ℝ)).prodMk (hasDerivAt_id u)).deriv
  have hcurv : lorentzCurvature (fun u : ℝ ↦ ((1 : ℝ), u)) 2 = 0 := by
    rw [lorentzCurvature_apply, hd, deriv_const]; simp
  have hN : lorentzUnitNormal (fun u : ℝ ↦ ((1 : ℝ), u)) 2 = (1, 0) := by
    rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply, hd,
      lorentzPlaneQuad_apply]
    ext <;> norm_num
  rw [hcurv, hN, lorentzPlaneBilin_apply, lorentzPlaneQuad_apply] at h2
  norm_num at h2

/-- Hyperbolic circle inversion: `coneInversion` maps the radius-$r$ hyperbolic circle branch
$(r \sinh s, \sigma r \cosh s)$ to the opposite branch $(-r^{-1} \sinh s, -\sigma r^{-1} \cosh s)$
of radius $r^{-1}$, interchanging `upperNegCone` and `lowerNegCone`. -/
theorem coneInversion_hyperbolicCircle {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    coneInversion (r * Real.sinh s, σ * r * Real.cosh s) =
      (-r⁻¹ * Real.sinh s, -σ * r⁻¹ * Real.cosh s) := by
  have hq : lorentzPlaneQuad (r * Real.sinh s, σ * r * Real.cosh s) = -r ^ 2 := by
    rw [lorentzPlaneQuad_apply]
    linear_combination -r ^ 2 * Real.cosh_sq_sub_sinh_sq s - r ^ 2 * Real.cosh s ^ 2 * hσ
  rw [coneInversion_apply, hq]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hr.ne']

/-- Pseudocircle inversion: `coneInversion` maps the radius-$r$ pseudocircle branch
$(\sigma r \cosh s, r \sinh s)$ to $(\sigma r^{-1} \cosh s, r^{-1} \sinh s)$ of radius $r^{-1}$,
preserving `rightPosCone` and `leftPosCone`. -/
theorem coneInversion_pseudocircle {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (s : ℝ) :
    coneInversion (σ * r * Real.cosh s, r * Real.sinh s) =
      (σ * r⁻¹ * Real.cosh s, r⁻¹ * Real.sinh s) := by
  have hq : lorentzPlaneQuad (σ * r * Real.cosh s, r * Real.sinh s) = r ^ 2 := by
    rw [lorentzPlaneQuad_apply]
    linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq s + r ^ 2 * Real.cosh s ^ 2 * hσ
  rw [coneInversion_apply, hq]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hr.ne']

/-- Horizontal-line inversion locus: for every $s$ with $s^2 \ne 1$, `coneInversion (s, 1)` lies
on the hyperbolic circle centered at $(0, -1/2)$ of radius $1/2$. -/
theorem coneInversion_horizontalLine_mem_hyperbolicCircle {s : ℝ} (hs : s ^ 2 ≠ 1) :
    lorentzPlaneQuad (coneInversion (s, 1) - (0, -(1 / 2 : ℝ))) = -(1 / 2 : ℝ) ^ 2 := by
  have hq : s ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [coneInversion_apply, lorentzPlaneQuad_apply, lorentzPlaneQuad_apply]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_pow]
  field_simp [hq]; ring

private theorem isSpacelike_and_zeroStationary_horizontalLine {I : Set ℝ}
    (hcone : ∀ s ∈ I, (s, (1 : ℝ)) ∉ lightlikeCone) :
    IsSpacelikeCurveOn I (fun s : ℝ ↦ (s, (1 : ℝ))) ∧
      IsAlphaStationaryOn 0 I (fun s : ℝ ↦ (s, (1 : ℝ))) := by
  have hd : deriv (fun u : ℝ ↦ (u, (1 : ℝ))) = fun _ ↦ (1, 0) :=
    funext fun u ↦ ((hasDerivAt_id u).prodMk (hasDerivAt_const u (1 : ℝ))).deriv
  have hsp : IsSpacelikeCurveOn I (fun s : ℝ ↦ (s, (1 : ℝ))) := by
    refine isSpacelikeCurveOn_iff.mpr ⟨contDiffOn_id.prodMk contDiffOn_const, fun s _ ↦ ?_⟩
    rw [hd, lorentzPlaneQuad_apply]; norm_num
  refine ⟨hsp, isAlphaStationaryOn_iff.mpr ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl hsp), hcone,
    fun s _ ↦ ?_⟩⟩
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_apply, hd, deriv_const]; simp

private theorem horizontalLine_inversion_on {I : Set ℝ} {C C' : Set (ℝ × ℝ)} {β : ℝ}
    (hI : IsOpen I) (hmaps_C : MapsTo (fun s : ℝ ↦ (s, (1 : ℝ))) I C)
    (hinv : ∀ p ∈ C, coneInversion p ∈ C')
    (hcase : (C ⊆ negLorentzCone ∧ β = 2) ∨ (C ⊆ posLorentzCone ∧ β = -2)) :
    IsSpacelikeCurveOn I (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) I C' ∧
      IsAlphaStationaryOn β I (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) := by
  rcases hcase with ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩
  · have hmaps := hmaps_C.mono_right hsub
    have hnot : ∀ s ∈ I, (s, (1 : ℝ)) ∉ lightlikeCone := fun s hs ↦
      notMem_lightlikeCone_of_mem_negLorentzCone (hmaps hs)
    rcases isSpacelike_and_zeroStationary_horizontalLine hnot with ⟨hsp, hstat0⟩
    have hshift := (isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff (α := 0)
      hI hsp hmaps).mp hstat0
    rw [sub_zero] at hshift
    exact ⟨(isSpacelikeCurveOn_coneInversion_comp_iff hI hnot).mpr hsp,
      fun s hs ↦ hinv _ (hmaps_C hs), hshift⟩
  · have hmaps := hmaps_C.mono_right hsub
    have hnot : ∀ s ∈ I, (s, (1 : ℝ)) ∉ lightlikeCone := fun s hs ↦
      notMem_lightlikeCone_of_mem_posLorentzCone (hmaps hs)
    rcases isSpacelike_and_zeroStationary_horizontalLine hnot with ⟨hsp, hstat0⟩
    have hshift := (isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff (α := 0)
      hI hsp hmaps).mp hstat0
    rw [sub_zero] at hshift
    exact ⟨(isSpacelikeCurveOn_coneInversion_comp_iff hI hnot).mpr hsp,
      fun s hs ↦ hinv _ (hmaps_C hs), hshift⟩

private theorem verticalLine_inversion_on {I : Set ℝ} {C C' : Set (ℝ × ℝ)} {β : ℝ}
    (hI : IsOpen I) (hmaps_C : MapsTo (fun s : ℝ ↦ ((1 : ℝ), s)) I C)
    (hinv : ∀ p ∈ C, coneInversion p ∈ C')
    (hcase : (C ⊆ posLorentzCone ∧ β = 2) ∨ (C ⊆ negLorentzCone ∧ β = -2)) :
    IsTimelikeCurveOn I (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) I C' ∧
      IsAlphaStationaryOn β I (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) := by
  rcases hcase with ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩
  · have hmaps := hmaps_C.mono_right hsub
    have hnot : ∀ s ∈ I, ((1 : ℝ), s) ∉ lightlikeCone := fun s hs ↦
      notMem_lightlikeCone_of_mem_posLorentzCone (hmaps hs)
    rcases isTimelike_and_zeroStationary_verticalLine hnot with ⟨htl, hstat0⟩
    have hshift := (isAlphaStationaryOn_coneInversion_timelike_posLorentzCone_iff (α := 0)
      hI htl hmaps).mp hstat0
    rw [sub_zero] at hshift
    exact ⟨(isTimelikeCurveOn_coneInversion_comp_iff hI hnot).mpr htl,
      fun s hs ↦ hinv _ (hmaps_C hs), hshift⟩
  · have hmaps := hmaps_C.mono_right hsub
    have hnot : ∀ s ∈ I, ((1 : ℝ), s) ∉ lightlikeCone := fun s hs ↦
      notMem_lightlikeCone_of_mem_negLorentzCone (hmaps hs)
    rcases isTimelike_and_zeroStationary_verticalLine hnot with ⟨htl, hstat0⟩
    have hshift := (isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff (α := 0)
      hI htl hmaps).mp hstat0
    rw [sub_zero] at hshift
    exact ⟨(isTimelikeCurveOn_coneInversion_comp_iff hI hnot).mpr htl,
      fun s hs ↦ hinv _ (hmaps_C hs), hshift⟩

/-- On $(-1, 1)$ ($\mathcal{C}^-$), `coneInversion` maps $s \mapsto (s, 1)$ to a $2$-stationary
spacelike curve in `lowerNegCone`. -/
theorem isAlphaStationaryOn_coneInversion_horizontalLine_negLorentzCone :
    IsSpacelikeCurveOn (Ioo (-1) 1) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) (Ioo (-1) 1) lowerNegCone ∧
      IsAlphaStationaryOn 2 (Ioo (-1) 1) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) :=
  horizontalLine_inversion_on isOpen_Ioo
    (fun _ hs ↦ mem_upperNegCone_iff.mpr (abs_lt.mpr (mem_Ioo.mp hs)))
    (fun _ ↦ coneInversion_mem_lowerNegCone_of_mem_upperNegCone)
    (Or.inl ⟨fun _ hp ↦ negLorentzCone_eq_union ▸ Or.inl hp, rfl⟩)

/-- On $(1, \infty)$ ($\mathcal{C}^+$), `coneInversion` maps $s \mapsto (s, 1)$ to a
$(-2)$-stationary spacelike curve in `rightPosCone`. -/
theorem isAlphaStationaryOn_coneInversion_horizontalLine_posLorentzCone_right :
    IsSpacelikeCurveOn (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) (Ioi 1) rightPosCone ∧
      IsAlphaStationaryOn (-2) (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) :=
  horizontalLine_inversion_on isOpen_Ioi
    (fun _ hs ↦ by rw [mem_rightPosCone_iff]; simpa using mem_Ioi.mp hs)
    (fun _ ↦ coneInversion_mem_rightPosCone_of_mem_rightPosCone)
    (Or.inr ⟨fun _ hp ↦ posLorentzCone_eq_union ▸ Or.inl hp, rfl⟩)

/-- On $(-\infty, -1)$ ($\mathcal{C}^+$), `coneInversion` maps $s \mapsto (s, 1)$ to a
$(-2)$-stationary spacelike curve in `leftPosCone`. -/
theorem isAlphaStationaryOn_coneInversion_horizontalLine_posLorentzCone_left :
    IsSpacelikeCurveOn (Iio (-1)) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) (Iio (-1)) leftPosCone ∧
      IsAlphaStationaryOn (-2) (Iio (-1)) (coneInversion ∘ fun s : ℝ ↦ (s, (1 : ℝ))) :=
  horizontalLine_inversion_on isOpen_Iio
    (fun _ hs ↦ by rw [mem_leftPosCone_iff]; simpa using mem_Iio.mp hs)
    (fun _ ↦ coneInversion_mem_leftPosCone_of_mem_leftPosCone)
    (Or.inr ⟨fun _ hp ↦ posLorentzCone_eq_union ▸ Or.inr hp, rfl⟩)

/-- Vertical-line inversion locus: for every $s$ with $s^2 \ne 1$, `coneInversion (1, s)` lies on
the pseudocircle centered at $(1/2, 0)$ of radius $1/2$. -/
theorem coneInversion_verticalLine_mem_pseudocircle {s : ℝ} (hs : s ^ 2 ≠ 1) :
    lorentzPlaneQuad (coneInversion (1, s) - ((1 / 2 : ℝ), 0)) = (1 / 2 : ℝ) ^ 2 := by
  have hq : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [coneInversion_apply, lorentzPlaneQuad_apply, lorentzPlaneQuad_apply]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_pow]
  field_simp [hq]; ring

/-- On $(-1, 1)$ ($\mathcal{C}^+$), `coneInversion` maps $s \mapsto (1, s)$ to a $2$-stationary
timelike curve in `rightPosCone`. -/
theorem isAlphaStationaryOn_coneInversion_verticalLine_posLorentzCone :
    IsTimelikeCurveOn (Ioo (-1) 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) (Ioo (-1) 1) rightPosCone ∧
      IsAlphaStationaryOn 2 (Ioo (-1) 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) :=
  verticalLine_inversion_on isOpen_Ioo
    (fun _ hs ↦ mem_rightPosCone_iff.mpr (abs_lt.mpr (mem_Ioo.mp hs)))
    (fun _ ↦ coneInversion_mem_rightPosCone_of_mem_rightPosCone)
    (Or.inl ⟨fun _ hp ↦ posLorentzCone_eq_union ▸ Or.inl hp, rfl⟩)

/-- On $(1, \infty)$ ($\mathcal{C}^-$), `coneInversion` maps $s \mapsto (1, s)$ to a
$(-2)$-stationary timelike curve in `lowerNegCone`. -/
theorem isAlphaStationaryOn_coneInversion_verticalLine_negLorentzCone_upper :
    IsTimelikeCurveOn (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) (Ioi 1) lowerNegCone ∧
      IsAlphaStationaryOn (-2) (Ioi 1) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) :=
  verticalLine_inversion_on isOpen_Ioi
    (fun _ hs ↦ by rw [mem_upperNegCone_iff]; simpa using mem_Ioi.mp hs)
    (fun _ ↦ coneInversion_mem_lowerNegCone_of_mem_upperNegCone)
    (Or.inr ⟨fun _ hp ↦ negLorentzCone_eq_union ▸ Or.inl hp, rfl⟩)

/-- On $(-\infty, -1)$ ($\mathcal{C}^-$), `coneInversion` maps $s \mapsto (1, s)$ to a
$(-2)$-stationary timelike curve in `upperNegCone`. -/
theorem isAlphaStationaryOn_coneInversion_verticalLine_negLorentzCone_lower :
    IsTimelikeCurveOn (Iio (-1)) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) ∧
      MapsTo (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) (Iio (-1)) upperNegCone ∧
      IsAlphaStationaryOn (-2) (Iio (-1)) (coneInversion ∘ fun s : ℝ ↦ ((1 : ℝ), s)) :=
  verticalLine_inversion_on isOpen_Iio
    (fun _ hs ↦ by rw [mem_lowerNegCone_iff]; simpa using mem_Iio.mp hs)
    (fun _ ↦ coneInversion_mem_upperNegCone_of_mem_lowerNegCone)
    (Or.inr ⟨fun _ hp ↦ negLorentzCone_eq_union ▸ Or.inr hp, rfl⟩)

end CounterexamplesAndExamples

end Papers.arxiv_2508_17314
end

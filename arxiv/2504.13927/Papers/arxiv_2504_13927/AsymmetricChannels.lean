module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation-Invariant Fixed-Point Equations for Symmetric Emission Channels

This module formalizes the general translation-invariant tree recursion system and its analysis
under symmetric emission channels ($a = b$, $c = 1$) from Section 4 (Subsections 4.2 and 4.3) of
F. Herrera, U. A. Rozikov, and M. V. Velasco, *Ising Models with Hidden Markov Structure:
Applications to Probabilistic Inference in Machine Learning* (`arXiv:2504.13927v2`):

1. **Translation-invariant fixed-point system (`tiDenom`, `IsTIFixedPoint`, `thetaSymm`)**:
   the three-dimensional rational fixed-point equations characterizing translation-invariant
   boundary laws on the $k$-branching Cayley tree $\Gamma^k$.
2. **One-dimensional lattice ($k = 1$, $a = b$, $c = 1$) (`uniqueSolK1`,
   `isTIFixedPoint_k1_iff`)**: proof that the reduced fixed-point system admits a unique
   positive solution $(u_1, u_1, 1)$, with closed-form expression
   $u_1 = \frac{1}{2}\bigl((a - 1)\Theta + \sqrt{((a - 1)\Theta)^2 + 4a}\bigr)$, ruling out
   off-diagonal solutions via a $2 \times 2$ non-singular linear system.
3. **Higher-branching trees ($k \ge 2$, $a = b$, $c = 1$) (`IsRootTIFixedPoint`,
   `isRootTIFixedPoint_eq_iff_z_eq_one`, `existsUnique_symmDiag_sol`,
   `offDiag_k2_algebraic_relation`)**: equivalence $x = y \iff z = 1$ in the $k$-th root
   coordinates, existence and uniqueness of the positive solution on the symmetric diagonal
   $x = y, z = 1$, and the quartic off-diagonal identity for $k = 2$.

## Main declarations

* `Papers.arxiv_2504_13927.tiDenom`, `Papers.arxiv_2504_13927.IsTIFixedPoint`,
  `Papers.arxiv_2504_13927.thetaSymm`.
* `Papers.arxiv_2504_13927.uniqueSolK1`, `Papers.arxiv_2504_13927.uniqueSolK1_pos`,
  `Papers.arxiv_2504_13927.uniqueSolK1_quad`, `Papers.arxiv_2504_13927.isTIFixedPoint_k1_iff`.
* `Papers.arxiv_2504_13927.IsRootTIFixedPoint`,
  `Papers.arxiv_2504_13927.isRootTIFixedPoint_eq_iff_z_eq_one`,
  `Papers.arxiv_2504_13927.existsUnique_symmDiag_sol`,
  `Papers.arxiv_2504_13927.offDiag_k2_algebraic_relation`.

## Source correspondence

Compiled source `HRV-GibbsML-revised.tex` (`arXiv:2504.13927v2`):
* Eq. (19) (Section 4): `tiDenom`, `IsTIFixedPoint`.
* Eq. (29), Proposition 1, Eqs. (30)–(35) (Subsection 4.2): `thetaSymm`, `uniqueSolK1`,
  `isTIFixedPoint_k1_iff`.
* Eq. (36), Proposition 2, Eq. (37), Lemma 3, Eq. (38), and the $k = 2$ off-diagonal relation
  (Subsection 4.3): `IsRootTIFixedPoint`, `existsUnique_symmDiag_sol`,
  `isRootTIFixedPoint_eq_iff_z_eq_one`, `offDiag_k2_algebraic_relation`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13927

section TranslationInvariantSystem

/-- Common denominator $1 + \theta u + \theta^{-1} v + w$ of the translation-invariant tree
recursion system. -/
noncomputable def tiDenom (θ u v w : ℝ) : ℝ :=
  1 + θ * u + θ⁻¹ * v + w

/-- Definitional unfolding of `tiDenom`. -/
theorem tiDenom_def (θ u v w : ℝ) :
    tiDenom θ u v w = 1 + θ * u + θ⁻¹ * v + w :=
  rfl

/-- Positivity of `tiDenom θ u v w` when $\theta, u, v, w > 0$. -/
theorem tiDenom_pos {θ u v w : ℝ} (hθ : 0 < θ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < tiDenom θ u v w := by
  unfold tiDenom
  positivity

/-- Translation-invariant fixed-point system on the $k$-branching Cayley tree for parameters
$(\theta, a, b, c)$. -/
def IsTIFixedPoint (k : ℕ) (θ a b c u v w : ℝ) : Prop :=
  u = a * ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w) ^ k ∧
    v = b * ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w) ^ k ∧
    w = c * ((1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w) ^ k

/-- Definitional unfolding of `IsTIFixedPoint`. -/
theorem isTIFixedPoint_def (k : ℕ) (θ a b c u v w : ℝ) :
    IsTIFixedPoint k θ a b c u v w ↔
      u = a * ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w) ^ k ∧
        v = b * ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w) ^ k ∧
        w = c * ((1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w) ^ k :=
  Iff.rfl

/-- Symmetric coupling ratio $\Theta = \frac{2}{\theta + \theta^{-1}}$. -/
noncomputable def thetaSymm (θ : ℝ) : ℝ :=
  2 / (θ + θ⁻¹)

/-- Definitional unfolding of `thetaSymm`. -/
theorem thetaSymm_def (θ : ℝ) :
    thetaSymm θ = 2 / (θ + θ⁻¹) :=
  rfl

/-- Positivity of $\Theta$ for $\theta > 0$. -/
theorem thetaSymm_pos {θ : ℝ} (hθ : 0 < θ) : 0 < thetaSymm θ := by
  unfold thetaSymm
  positivity

/-- Upper bound $\Theta \le 1$ for all $\theta > 0$. -/
theorem thetaSymm_le_one {θ : ℝ} (hθ : 0 < θ) : thetaSymm θ ≤ 1 := by
  unfold thetaSymm
  have hden : 0 < θ + θ⁻¹ := by positivity
  rw [div_le_one hden]
  have hsq : 0 ≤ (θ - 1) ^ 2 := sq_nonneg (θ - 1)
  have hmul : 2 * θ ≤ θ ^ 2 + 1 := by linarith
  have heq : θ + θ⁻¹ = (θ ^ 2 + 1) / θ := by field_simp [hθ.ne']
  rw [heq, le_div_iff₀ hθ]
  linarith

/-- Strict upper bound $\Theta < 1$ for $\theta > 0$ with $\theta \ne 1$. -/
theorem thetaSymm_lt_one {θ : ℝ} (hθ : 0 < θ) (hne : θ ≠ 1) : thetaSymm θ < 1 := by
  unfold thetaSymm
  have hden : 0 < θ + θ⁻¹ := by positivity
  rw [div_lt_one hden]
  have hsub : θ - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (θ - 1) ^ 2 := sq_pos_of_ne_zero hsub
  have heq : θ + θ⁻¹ = (θ ^ 2 + 1) / θ := by field_simp [hθ.ne']
  rw [heq, lt_div_iff₀ hθ]
  linarith

end TranslationInvariantSystem

section CaseK1SymmetricChannel

/-- Unique positive root
$u_1 = \frac{1}{2}\bigl((a - 1)\Theta + \sqrt{((a - 1)\Theta)^2 + 4a}\bigr)$ of the reduced
quadratic equation for $k = 1$, $a = b$, $c = 1$. -/
noncomputable def uniqueSolK1 (θ a : ℝ) : ℝ :=
  ((a - 1) * thetaSymm θ + Real.sqrt (((a - 1) * thetaSymm θ) ^ 2 + 4 * a)) / 2

/-- Positivity of $u_1$ for $a > 0$. -/
theorem uniqueSolK1_pos {θ a : ℝ} (ha : 0 < a) : 0 < uniqueSolK1 θ a := by
  unfold uniqueSolK1
  set B : ℝ := (a - 1) * thetaSymm θ
  have hlt : |B| < Real.sqrt (B ^ 2 + 4 * a) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
  have hneg : -B ≤ |B| := neg_le_abs B
  linarith

/-- $u_1$ satisfies the quadratic equation $u_1^2 + (1 - a)\Theta u_1 - a = 0$. -/
theorem uniqueSolK1_quad {θ a : ℝ} (ha : 0 < a) :
    uniqueSolK1 θ a ^ 2 + (1 - a) * thetaSymm θ * uniqueSolK1 θ a - a = 0 := by
  unfold uniqueSolK1
  set B : ℝ := (a - 1) * thetaSymm θ
  have hnonneg : 0 ≤ B ^ 2 + 4 * a := by positivity
  have hsq : Real.sqrt (B ^ 2 + 4 * a) ^ 2 = B ^ 2 + 4 * a := Real.sq_sqrt hnonneg
  calc
    ((B + Real.sqrt (B ^ 2 + 4 * a)) / 2) ^ 2 +
        (1 - a) * thetaSymm θ * ((B + Real.sqrt (B ^ 2 + 4 * a)) / 2) - a
      = (Real.sqrt (B ^ 2 + 4 * a) ^ 2 - (B ^ 2 + 4 * a)) / 4 := by
        simp only [B]
        ring
    _ = 0 := by rw [hsq]; ring

private lemma k1_diag_sol_iff {θ a u : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hu : 0 < u) :
    (u = a * ((θ + u + u + θ⁻¹ * 1) / tiDenom θ u u 1) ^ 1 ∧
      u = a * ((θ⁻¹ + u + u + θ * 1) / tiDenom θ u u 1) ^ 1 ∧
      (1 : ℝ) = 1 * ((1 + θ⁻¹ * u + θ * u + 1) / tiDenom θ u u 1) ^ 1) ↔
      u = uniqueSolK1 θ a := by
  have hD : 0 < tiDenom θ u u 1 := tiDenom_pos hθ hu hu zero_lt_one
  have hD_eq : tiDenom θ u u 1 = 2 + (θ + θ⁻¹) * u := by
    unfold tiDenom
    ring
  have h3 : (1 : ℝ) = 1 * ((1 + θ⁻¹ * u + θ * u + 1) / tiDenom θ u u 1) ^ 1 := by
    rw [pow_one, one_mul, eq_comm, div_eq_one_iff_eq hD.ne', hD_eq]
    ring
  have h12 :
      (a * ((θ + u + u + θ⁻¹ * 1) / tiDenom θ u u 1) ^ 1 =
        a * ((θ⁻¹ + u + u + θ * 1) / tiDenom θ u u 1) ^ 1) := by
    simp only [pow_one]
    congr 2
    ring
  have hquad_iff :
      u = a * ((θ + u + u + θ⁻¹ * 1) / tiDenom θ u u 1) ^ 1 ↔
        u ^ 2 + (1 - a) * thetaSymm θ * u - a = 0 := by
    rw [pow_one, ← mul_div_assoc, eq_div_iff hD.ne', hD_eq]
    have hsum_pos : 0 < θ + θ⁻¹ := by positivity
    constructor
    · intro heq
      have h1 : (θ + θ⁻¹) * (u ^ 2 + (1 - a) * thetaSymm θ * u - a) = 0 := by
        unfold thetaSymm
        have hth : (θ + θ⁻¹) * (2 / (θ + θ⁻¹)) = 2 := mul_div_cancel₀ 2 hsum_pos.ne'
        calc
          (θ + θ⁻¹) * (u ^ 2 + (1 - a) * (2 / (θ + θ⁻¹)) * u - a)
            = (θ + θ⁻¹) * u ^ 2 + (1 - a) * ((θ + θ⁻¹) * (2 / (θ + θ⁻¹))) * u -
                a * (θ + θ⁻¹) := by ring
          _ = (θ + θ⁻¹) * u ^ 2 + (1 - a) * 2 * u - a * (θ + θ⁻¹) := by rw [hth]
          _ = u * (2 + (θ + θ⁻¹) * u) - a * (θ + u + u + θ⁻¹ * 1) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      exact (mul_eq_zero.mp h1).resolve_left hsum_pos.ne'
    · intro hq
      unfold thetaSymm at hq
      have hth : (θ + θ⁻¹) * (2 / (θ + θ⁻¹)) = 2 := mul_div_cancel₀ 2 hsum_pos.ne'
      have h1 : (θ + θ⁻¹) * (u ^ 2 + (1 - a) * (2 / (θ + θ⁻¹)) * u - a) = 0 := by
        rw [hq, mul_zero]
      calc
        u * (2 + (θ + θ⁻¹) * u)
          = (θ + θ⁻¹) * u ^ 2 + (1 - a) * 2 * u - a * (θ + θ⁻¹) +
              a * (θ + u + u + θ⁻¹ * 1) := by ring
        _ = (θ + θ⁻¹) * u ^ 2 + (1 - a) * ((θ + θ⁻¹) * (2 / (θ + θ⁻¹))) * u -
              a * (θ + θ⁻¹) + a * (θ + u + u + θ⁻¹ * 1) := by rw [hth]
        _ = (θ + θ⁻¹) * (u ^ 2 + (1 - a) * (2 / (θ + θ⁻¹)) * u - a) +
              a * (θ + u + u + θ⁻¹ * 1) := by ring
        _ = a * (θ + u + u + θ⁻¹ * 1) := by rw [h1, zero_add]
  constructor
  · rintro ⟨hu1, _, _⟩
    have hq := hquad_iff.mp hu1
    have hq1 := uniqueSolK1_quad (θ := θ) ha
    have hdiff : (u - uniqueSolK1 θ a) * (u + uniqueSolK1 θ a + (1 - a) * thetaSymm θ) = 0 := by
      linarith [show (u - uniqueSolK1 θ a) * (u + uniqueSolK1 θ a + (1 - a) * thetaSymm θ) =
        (u ^ 2 + (1 - a) * thetaSymm θ * u - a) -
          (uniqueSolK1 θ a ^ 2 + (1 - a) * thetaSymm θ * uniqueSolK1 θ a - a) by ring]
    rcases mul_eq_zero.mp hdiff with hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hroot2 : u + uniqueSolK1 θ a + (1 - a) * thetaSymm θ = 0 := hsum
      have hprod : u * uniqueSolK1 θ a = -a := by
        nlinarith [hq, hq1, hroot2]
      have hpos_prod : 0 < u * uniqueSolK1 θ a := mul_pos hu (uniqueSolK1_pos ha)
      linarith
  · rintro rfl
    refine ⟨hquad_iff.mpr (uniqueSolK1_quad ha), ?_, h3⟩
    rw [← h12]
    exact hquad_iff.mpr (uniqueSolK1_quad ha)

private lemma k1_no_offdiag_sol {θ a u v w : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : u = a * ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w))
    (h2 : v = a * ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w))
    (h3 : w = (1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w)
    (huv : u ≠ v) : False := by
  have hD : 0 < tiDenom θ u v w := tiDenom_pos hθ hu hv hw
  have h1' : u * tiDenom θ u v w = a * (θ + u + v + θ⁻¹ * w) := by
    calc
      u * tiDenom θ u v w
        = a * ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w) * tiDenom θ u v w :=
          congrArg (· * tiDenom θ u v w) h1
      _ = a * ((θ + u + v + θ⁻¹ * w) / tiDenom θ u v w * tiDenom θ u v w) := by ring
      _ = a * (θ + u + v + θ⁻¹ * w) := by rw [div_mul_cancel₀ _ hD.ne']
  have h2' : v * tiDenom θ u v w = a * (θ⁻¹ + u + v + θ * w) := by
    calc
      v * tiDenom θ u v w
        = a * ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w) * tiDenom θ u v w :=
          congrArg (· * tiDenom θ u v w) h2
      _ = a * ((θ⁻¹ + u + v + θ * w) / tiDenom θ u v w * tiDenom θ u v w) := by ring
      _ = a * (θ⁻¹ + u + v + θ * w) := by rw [div_mul_cancel₀ _ hD.ne']
  have h3' : w * tiDenom θ u v w = 1 + θ⁻¹ * u + θ * v + w := by
    calc
      w * tiDenom θ u v w
        = (1 + θ⁻¹ * u + θ * v + w) / tiDenom θ u v w * tiDenom θ u v w :=
          congrArg (· * tiDenom θ u v w) h3
      _ = 1 + θ⁻¹ * u + θ * v + w := div_mul_cancel₀ _ hD.ne'
  have hsub12 : (u - v) * tiDenom θ u v w = a * (θ⁻¹ - θ) * (w - 1) := by
    linarith [show a * (θ + u + v + θ⁻¹ * w) - a * (θ⁻¹ + u + v + θ * w) =
      a * (θ⁻¹ - θ) * (w - 1) by ring]
  have hsub3 : (w - 1) * tiDenom θ u v w = (θ⁻¹ - θ) * (u - v) := by
    have hD_def : 1 * tiDenom θ u v w = 1 + θ * u + θ⁻¹ * v + w := by
      unfold tiDenom
      ring
    linarith [show (1 + θ⁻¹ * u + θ * v + w) - (1 + θ * u + θ⁻¹ * v + w) =
      (θ⁻¹ - θ) * (u - v) by ring]
  have hsq_eq : (u - v) * tiDenom θ u v w ^ 2 = (u - v) * (a * (θ⁻¹ - θ) ^ 2) := by
    calc
      (u - v) * tiDenom θ u v w ^ 2
        = ((u - v) * tiDenom θ u v w) * tiDenom θ u v w := by ring
      _ = a * (θ⁻¹ - θ) * (w - 1) * tiDenom θ u v w := by rw [hsub12]
      _ = a * (θ⁻¹ - θ) * ((w - 1) * tiDenom θ u v w) := by ring
      _ = a * (θ⁻¹ - θ) * ((θ⁻¹ - θ) * (u - v)) := by rw [hsub3]
      _ = (u - v) * (a * (θ⁻¹ - θ) ^ 2) := by ring
  have hDsq : tiDenom θ u v w ^ 2 = a * (θ⁻¹ - θ) ^ 2 :=
    mul_left_cancel₀ (sub_ne_zero.mpr huv) hsq_eq
  set α : ℝ := Real.sqrt a
  set M : ℝ := |θ - θ⁻¹|
  have hα_pos : 0 < α := Real.sqrt_pos.mpr ha
  have hα_sq : α ^ 2 = a := Real.sq_sqrt ha.le
  have hM_sq : M ^ 2 = (θ⁻¹ - θ) ^ 2 := by
    simp only [M, sq_abs]
    ring
  have hD_eq_αM : tiDenom θ u v w = α * M := by
    have hsq_both : tiDenom θ u v w ^ 2 = (α * M) ^ 2 := by
      calc
        tiDenom θ u v w ^ 2 = a * (θ⁻¹ - θ) ^ 2 := hDsq
        _ = α ^ 2 * M ^ 2 := by rw [hα_sq, hM_sq]
        _ = (α * M) ^ 2 := by ring
    have hnonneg : 0 ≤ α * M := by positivity
    nlinarith [hD.le, hnonneg]
  have hM_pos : 0 < M := by
    have : 0 < α * M := hD_eq_αM ▸ hD
    exact pos_of_mul_pos_right this hα_pos.le
  set s : ℝ := u + v
  set τ : ℝ := w + 1
  have hs_pos : 0 < s := by positivity
  have heq_sys1 : (2 * α - M) * s + α * (θ + θ⁻¹) * τ = 0 := by
    have h1α : M * u = α * (θ + u + v + θ⁻¹ * w) := by
      have hmul : α * (M * u) = α * (α * (θ + u + v + θ⁻¹ * w)) := by
        calc
          α * (M * u) = u * (α * M) := by ring
          _ = u * tiDenom θ u v w := by rw [← hD_eq_αM]
          _ = a * (θ + u + v + θ⁻¹ * w) := h1'
          _ = α ^ 2 * (θ + u + v + θ⁻¹ * w) := by rw [hα_sq]
          _ = α * (α * (θ + u + v + θ⁻¹ * w)) := by ring
      exact mul_left_cancel₀ hα_pos.ne' hmul
    have h2α : M * v = α * (θ⁻¹ + u + v + θ * w) := by
      have hmul : α * (M * v) = α * (α * (θ⁻¹ + u + v + θ * w)) := by
        calc
          α * (M * v) = v * (α * M) := by ring
          _ = v * tiDenom θ u v w := by rw [← hD_eq_αM]
          _ = a * (θ⁻¹ + u + v + θ * w) := h2'
          _ = α ^ 2 * (θ⁻¹ + u + v + θ * w) := by rw [hα_sq]
          _ = α * (α * (θ⁻¹ + u + v + θ * w)) := by ring
      exact mul_left_cancel₀ hα_pos.ne' hmul
    simp only [s, τ]
    linarith [show α * (θ + u + v + θ⁻¹ * w) + α * (θ⁻¹ + u + v + θ * w) =
      2 * α * (u + v) + α * (θ + θ⁻¹) * (w + 1) by ring]
  have heq_sys2 : (θ + θ⁻¹) * s + (2 - α * M) * τ = 0 := by
    have hD_raw : α * M = 1 + θ * u + θ⁻¹ * v + w := by
      rw [← hD_eq_αM]
      rfl
    have h3α : α * M * w = 1 + θ⁻¹ * u + θ * v + w := by
      rw [← hD_eq_αM]
      linarith [h3']
    simp only [s, τ]
    linarith [show (1 + θ⁻¹ * u + θ * v + w) + (1 + θ * u + θ⁻¹ * v + w) =
      (θ + θ⁻¹) * (u + v) + 2 * (w + 1) by ring]
  have hdet : ((2 * α - M) * (2 - α * M) - α * (θ + θ⁻¹) ^ 2) * s = 0 := by
    calc
      ((2 * α - M) * (2 - α * M) - α * (θ + θ⁻¹) ^ 2) * s
        = (2 - α * M) * ((2 * α - M) * s + α * (θ + θ⁻¹) * τ) -
            α * (θ + θ⁻¹) * ((θ + θ⁻¹) * s + (2 - α * M) * τ) := by ring
      _ = 0 := by rw [heq_sys1, heq_sys2]; ring
  have hdet_neg : (2 * α - M) * (2 - α * M) - α * (θ + θ⁻¹) ^ 2 < 0 := by
    have hθ_id : (θ + θ⁻¹) ^ 2 = M ^ 2 + 4 := by
      rw [hM_sq]
      have h1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
      calc
        (θ + θ⁻¹) ^ 2 = θ ^ 2 + θ⁻¹ ^ 2 + 2 * (θ * θ⁻¹) := by ring
        _ = θ ^ 2 + θ⁻¹ ^ 2 + 2 * 1 := by rw [h1]
        _ = θ⁻¹ ^ 2 + θ ^ 2 - 2 * (θ * θ⁻¹) + 4 := by rw [h1]; ring
        _ = (θ⁻¹ - θ) ^ 2 + 4 := by ring
    rw [hθ_id]
    have hsimp :
        (2 * α - M) * (2 - α * M) - α * (M ^ 2 + 4) = -2 * M * (α ^ 2 + 1) := by ring
    rw [hsimp]
    have hpos : 0 < 2 * M * (α ^ 2 + 1) := by positivity
    linarith
  have hs_zero : s = 0 := (mul_eq_zero.mp hdet).resolve_left hdet_neg.ne
  linarith

/-- **Proposition 1 (Subsection 4.2)**: For $k = 1$, $a = b > 0$, $c = 1$, and $\theta > 0$, the
translation-invariant system has a unique positive solution $(u_1, u_1, 1)$. -/
theorem isTIFixedPoint_k1_iff {θ a u v w : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    IsTIFixedPoint 1 θ a a 1 u v w ↔
      u = uniqueSolK1 θ a ∧ v = uniqueSolK1 θ a ∧ w = 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [pow_one, one_mul] at h1 h2 h3
    by_cases huv : u = v
    · subst huv
      have hD_uvw : 0 < tiDenom θ u u w := tiDenom_pos hθ hu hu hw
      have hw1 : w = 1 := by
        have h3' : w * tiDenom θ u u w = 1 + θ⁻¹ * u + θ * u + w := by
          calc
            w * tiDenom θ u u w
              = (1 + θ⁻¹ * u + θ * u + w) / tiDenom θ u u w * tiDenom θ u u w :=
                congrArg (· * tiDenom θ u u w) h3
            _ = 1 + θ⁻¹ * u + θ * u + w := div_mul_cancel₀ _ hD_uvw.ne'
        have hD_def : tiDenom θ u u w = 1 + θ * u + θ⁻¹ * u + w := rfl
        rw [hD_def] at h3'
        have hfac : (w - 1) * (1 + (θ + θ⁻¹) * u + w) = 0 := by
          linarith [show (w - 1) * (1 + (θ + θ⁻¹) * u + w) =
            w * (1 + θ * u + θ⁻¹ * u + w) - (1 + θ⁻¹ * u + θ * u + w) by ring]
        have hpos : 0 < 1 + (θ + θ⁻¹) * u + w := by positivity
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
      subst hw1
      have hu_eq :=
        (k1_diag_sol_iff hθ ha hu).mp ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
      exact ⟨hu_eq, hu_eq, rfl⟩
    · exact (k1_no_offdiag_sol hθ ha hu hv hw h1 h2 h3 huv).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact (k1_diag_sol_iff hθ ha (uniqueSolK1_pos ha)).mpr rfl

end CaseK1SymmetricChannel

section CaseKGe2SymmetricChannel

/-- The $k$-th root translation-invariant fixed-point system (Eq. (37)) for symmetric emission
channel $a^{1/k}$ in coordinates $x = u^{1/k}, y = v^{1/k}, z = w^{1/k}$. -/
def IsRootTIFixedPoint (k : ℕ) (θ a x y z : ℝ) : Prop :=
  x = a * ((θ + x ^ k + y ^ k + θ⁻¹ * z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k)) ∧
    y = a * ((θ⁻¹ + x ^ k + y ^ k + θ * z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k)) ∧
    z = (1 + θ⁻¹ * x ^ k + θ * y ^ k + z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k)

/-- Raising $(x, y, z) \in \mathbb{R}_+^3$ to the $k$-th power maps solutions of
`IsRootTIFixedPoint` with channel parameter $a$ to solutions of `IsTIFixedPoint` with channel
parameters $(a^k, a^k, 1)$. -/
theorem IsRootTIFixedPoint.to_isTIFixedPoint {k : ℕ} {θ a x y z : ℝ}
    (h : IsRootTIFixedPoint k θ a x y z) :
    IsTIFixedPoint k θ (a ^ k) (a ^ k) 1 (x ^ k) (y ^ k) (z ^ k) := by
  rcases h with ⟨hx, hy, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hx]
    rw [mul_pow]
  · conv_lhs => rw [hy]
    rw [mul_pow]
  · conv_lhs => rw [hz]
    rw [one_mul]

/-- Difference equations (Eq. (38)) for `IsRootTIFixedPoint`. -/
theorem IsRootTIFixedPoint.diff_eqs {k : ℕ} {θ a x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : IsRootTIFixedPoint k θ a x y z) :
    x - y = a * (θ - θ⁻¹) / tiDenom θ (x ^ k) (y ^ k) (z ^ k) * (1 - z ^ k) ∧
      1 - z = (θ - θ⁻¹) / tiDenom θ (x ^ k) (y ^ k) (z ^ k) * (x ^ k - y ^ k) := by
  rcases h with ⟨hx_eq, hy_eq, hz_eq⟩
  have hD : 0 < tiDenom θ (x ^ k) (y ^ k) (z ^ k) :=
    tiDenom_pos hθ (pow_pos hx k) (pow_pos hy k) (pow_pos hz k)
  have hθ1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
  refine ⟨?_, ?_⟩
  · calc
      x - y = a * ((θ + x ^ k + y ^ k + θ⁻¹ * z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k)) -
          a * ((θ⁻¹ + x ^ k + y ^ k + θ * z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k)) :=
        congrArg₂ (· - ·) hx_eq hy_eq
      _ = a * (θ - θ⁻¹) / tiDenom θ (x ^ k) (y ^ k) (z ^ k) * (1 - z ^ k) := by
        field_simp [hD.ne']
        ring
  · have hD_def : tiDenom θ (x ^ k) (y ^ k) (z ^ k) =
        1 + θ * x ^ k + θ⁻¹ * y ^ k + z ^ k := rfl
    calc
      1 - z = 1 - (1 + θ⁻¹ * x ^ k + θ * y ^ k + z ^ k) / tiDenom θ (x ^ k) (y ^ k) (z ^ k) := by
        conv_lhs => rw [hz_eq]
      _ = (θ - θ⁻¹) / tiDenom θ (x ^ k) (y ^ k) (z ^ k) * (x ^ k - y ^ k) := by
        field_simp [hD.ne']
        rw [hD_def]
        calc
          θ * (1 + θ * x ^ k + θ⁻¹ * y ^ k + z ^ k) -
              (θ + x ^ k + θ ^ 2 * y ^ k + θ * z ^ k)
            = θ ^ 2 * x ^ k - θ ^ 2 * y ^ k - x ^ k + (θ * θ⁻¹) * y ^ k := by ring
          _ = θ ^ 2 * x ^ k - θ ^ 2 * y ^ k - x ^ k + 1 * y ^ k := by rw [hθ1]
          _ = (θ ^ 2 - 1) * (x ^ k - y ^ k) := by ring

/-- **Lemma 3 (Subsection 4.3)**: In the $k$-th root system (Eq. (37)), $x = y \iff z = 1$ for
all $k \ge 1$, $\theta > 0$, $\theta \ne 1$, $a > 0$, and $x, y, z > 0$ (and trivially when
$\theta = 1$). -/
theorem isRootTIFixedPoint_eq_iff_z_eq_one {k : ℕ} (_hk : 1 ≤ k) {θ a x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : IsRootTIFixedPoint k θ a x y z) :
    x = y ↔ z = 1 := by
  by_cases hθ1 : θ = 1
  · subst hθ1
    rcases h with ⟨hx_eq, hy_eq, hz_eq⟩
    simp only [inv_one, one_mul] at hx_eq hy_eq hz_eq
    have hD_eq : tiDenom 1 (x ^ k) (y ^ k) (z ^ k) = 1 + x ^ k + y ^ k + z ^ k := by
      unfold tiDenom
      ring
    have hpos_sum : 0 < 1 + x ^ k + y ^ k + z ^ k := by positivity
    have hz1 : z = 1 := by
      conv_lhs => rw [hz_eq, hD_eq]
      exact div_self hpos_sum.ne'
    have hxy : x = y := hx_eq.trans hy_eq.symm
    exact ⟨fun _ ↦ hz1, fun _ ↦ hxy⟩
  · obtain ⟨hxy_eq, hz_eq⟩ := h.diff_eqs hθ hx hy hz
    have hD : 0 < tiDenom θ (x ^ k) (y ^ k) (z ^ k) :=
      tiDenom_pos hθ (pow_pos hx k) (pow_pos hy k) (pow_pos hz k)
    have hθ_diff : θ - θ⁻¹ ≠ 0 := by
      intro heq
      have hsq : θ ^ 2 = 1 := by
        have : θ = θ⁻¹ := sub_eq_zero.mp heq
        calc
          θ ^ 2 = θ * θ := sq θ
          _ = θ * θ⁻¹ := by conv_rhs => rw [← this]
          _ = 1 := mul_inv_cancel₀ hθ.ne'
      have hfac : (θ - 1) * (θ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact hθ1 (sub_eq_zero.mp hm)
      · linarith
    constructor
    · rintro rfl
      rw [sub_self, mul_zero] at hz_eq
      linarith
    · rintro rfl
      rw [one_pow, sub_self, mul_zero] at hxy_eq
      linarith

/-- Symmetric-diagonal function
$g(x) = \frac{x}{a} - \left(\frac{1 + \Theta x}{\Theta + x}\right)^k$ for Subsection 4.3
(Eq. (36)). -/
noncomputable def symmDiagDiff (k : ℕ) (θ a x : ℝ) : ℝ :=
  x / a - ((1 + thetaSymm θ * x) / (thetaSymm θ + x)) ^ k

/-- Strict monotonicity of $x \mapsto \mathrm{symmDiagDiff}(k, \theta, a, x)$ on $(0, \infty)$ for
$k \in \mathbb{N}$, $\theta > 0$, and $a > 0$. -/
theorem strictMonoOn_symmDiagDiff (k : ℕ) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    StrictMonoOn (symmDiagDiff k θ a) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₂_pos : 0 < x₂ := hx₂
  have hΘ_pos : 0 < thetaSymm θ := thetaSymm_pos hθ
  have hΘ_le : thetaSymm θ ≤ 1 := thetaSymm_le_one hθ
  have hden₁ : 0 < thetaSymm θ + x₁ := by positivity
  have hden₂ : 0 < thetaSymm θ + x₂ := by positivity
  have hrat_nonneg : 0 ≤ (1 + thetaSymm θ * x₂) / (thetaSymm θ + x₂) := by positivity
  have hrat_le :
      (1 + thetaSymm θ * x₂) / (thetaSymm θ + x₂) ≤
        (1 + thetaSymm θ * x₁) / (thetaSymm θ + x₁) := by
    rw [div_le_div_iff₀ hden₂ hden₁]
    have hdiff :
        (1 + thetaSymm θ * x₁) * (thetaSymm θ + x₂) -
          (1 + thetaSymm θ * x₂) * (thetaSymm θ + x₁) =
          (1 - thetaSymm θ ^ 2) * (x₂ - x₁) := by ring
    have h1m : 0 ≤ 1 - thetaSymm θ ^ 2 := by nlinarith
    have hprod : 0 ≤ (1 - thetaSymm θ ^ 2) * (x₂ - x₁) := mul_nonneg h1m (sub_nonneg.mpr hlt.le)
    linarith
  have hpow_le :
      ((1 + thetaSymm θ * x₂) / (thetaSymm θ + x₂)) ^ k ≤
        ((1 + thetaSymm θ * x₁) / (thetaSymm θ + x₁)) ^ k :=
    pow_le_pow_left₀ hrat_nonneg hrat_le k
  have hlin_lt : x₁ / a < x₂ / a := div_lt_div_of_pos_right hlt ha
  unfold symmDiagDiff
  linarith

/-- **Proposition 2 (Subsection 4.3)**: For any $k \ge 1$ (in particular $k \ge 2$), $a > 0$, and
$\theta > 0$, the symmetric-diagonal equation
$\frac{1}{a} x = \left(\frac{1 + \Theta x}{\Theta + x}\right)^k$ has a unique positive solution
$x > 0$. -/
theorem existsUnique_symmDiag_sol {k : ℕ} (_hk : 1 ≤ k) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃! x : ℝ, 0 < x ∧ x / a = ((1 + thetaSymm θ * x) / (thetaSymm θ + x)) ^ k := by
  have hΘ_pos : 0 < thetaSymm θ := thetaSymm_pos hθ
  have hΘ_le : thetaSymm θ ≤ 1 := thetaSymm_le_one hθ
  let M : ℝ := a * ((thetaSymm θ)⁻¹ ^ k + 1)
  have hM_pos : 0 < M := by positivity
  have hcont : ContinuousOn (symmDiagDiff k θ a) (Set.Icc 0 M) := by
    unfold symmDiagDiff
    refine (continuous_id.div_const a).continuousOn.sub ?_
    refine ContinuousOn.pow ?_ k
    refine ContinuousOn.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (continuous_const.add continuous_id).continuousOn ?_
    intro x hx
    linarith [hx.1]
  have h0 : symmDiagDiff k θ a 0 < 0 := by
    unfold symmDiagDiff
    simp only [zero_div, mul_zero, add_zero, zero_sub]
    have h1 : 0 < (1 / thetaSymm θ) ^ k := by positivity
    linarith
  have hM : 0 < symmDiagDiff k θ a M := by
    unfold symmDiagDiff
    have hden : 0 < thetaSymm θ + M := by positivity
    have hrat_le : (1 + thetaSymm θ * M) / (thetaSymm θ + M) ≤ (thetaSymm θ)⁻¹ := by
      rw [div_le_iff₀ hden]
      have hid : (thetaSymm θ)⁻¹ * (thetaSymm θ + M) = 1 + (thetaSymm θ)⁻¹ * M := by
        field_simp [hΘ_pos.ne']
      rw [hid]
      have hΘ_sq : thetaSymm θ ≤ (thetaSymm θ)⁻¹ :=
        hΘ_le.trans ((one_le_inv₀ hΘ_pos).mpr hΘ_le)
      nlinarith
    have hpow_le : ((1 + thetaSymm θ * M) / (thetaSymm θ + M)) ^ k ≤ (thetaSymm θ)⁻¹ ^ k :=
      pow_le_pow_left₀ (by positivity) hrat_le k
    have hMa : M / a = (thetaSymm θ)⁻¹ ^ k + 1 := mul_div_cancel_left₀ _ ha.ne'
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (symmDiagDiff k θ a 0) (symmDiagDiff k θ a M) :=
    ⟨h0.le, hM.le⟩
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hM_pos.le hcont hzero_mem
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  refine ⟨x, ⟨hx_pos, sub_eq_zero.mp hx_eq⟩, ?_⟩
  intro y ⟨hy_pos, hy_eq⟩
  have hy_diff : symmDiagDiff k θ a y = 0 := sub_eq_zero.mpr hy_eq
  exact (strictMonoOn_symmDiagDiff k hθ ha).injOn hy_pos hx_pos (hy_diff.trans hx_eq.symm)

/-- Algebraic quartic identity satisfied by any off-diagonal solution ($x \ne y, z \ne 1$) of
`IsRootTIFixedPoint` for $k = 2$. -/
theorem offDiag_k2_algebraic_relation {θ a x y z : ℝ}
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : IsRootTIFixedPoint 2 θ a x y z) (hxy : x ≠ y) (hz1 : z ≠ 1) :
    (1 + θ * x ^ 2 + θ⁻¹ * y ^ 2 + z ^ 2) ^ 2 = a * (θ - θ⁻¹) ^ 2 * (x + y) * (1 + z) := by
  obtain ⟨hdiff1, hdiff2⟩ := h.diff_eqs hθ hx hy hz
  have hD : 0 < tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) :=
    tiDenom_pos hθ (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)
  have hD_def : tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) = 1 + θ * x ^ 2 + θ⁻¹ * y ^ 2 + z ^ 2 := rfl
  have hprod :
      (x - y) * (1 - z) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) ^ 2 =
        (x - y) * (1 - z) * (a * (θ - θ⁻¹) ^ 2 * (x + y) * (1 + z)) := by
    calc
      (x - y) * (1 - z) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2) ^ 2
        = ((x - y) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) *
            ((1 - z) * tiDenom θ (x ^ 2) (y ^ 2) (z ^ 2)) := by ring
      _ = (a * (θ - θ⁻¹) * (1 - z ^ 2)) * ((θ - θ⁻¹) * (x ^ 2 - y ^ 2)) := by
          rw [hdiff1, hdiff2]
          field_simp [hD.ne']
      _ = (x - y) * (1 - z) * (a * (θ - θ⁻¹) ^ 2 * (x + y) * (1 + z)) := by ring
  have hne : (x - y) * (1 - z) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hz1.symm)
  rw [← hD_def]
  exact mul_left_cancel₀ hne hprod

end CaseKGe2SymmetricChannel

end Papers.arxiv_2504_13927

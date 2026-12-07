module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María Fernanda Natale,
   José Abel Semitiel, Domingo Alberto Tarzia, "Relationship among solutions for three-phase
   change problems with Robin, Dirichlet, and Neumann boundary conditions", arXiv:2502.05545,
   https://arxiv.org/abs/2502.05545. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05545.EquivalenceP1P2
public import Papers.arxiv_2502_05545.EquivalenceP2P3

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equivalence Between Convective (P1) and Neumann (P3) Problems

This module formalizes Section 3.3 of `BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`),
establishing the exact parameter correspondence and solution coincidence between the three-phase
Stefan problem with a convective boundary condition (P1) and with a Neumann heat-flux boundary
condition (P3), formalizing both errata in Remark 3.14 together with their sharp repaired
sufficient conditions, and exhibiting a concrete non-vacuity witness for all three boundary
value problems.

## Main declarations

- `Papers.arxiv_2502_05545.convectiveToNeumannQ0`: heat flux coefficient $q_0(h_0, A_\infty)$
  induced by (P1) (Eq. (3.23)).
- `Papers.arxiv_2502_05545.neumannToConvectiveH0`: heat transfer coefficient $h_0(q_0, A_\infty)$
  induced by (P3) (Eq. (3.25)).
- `Papers.arxiv_2502_05545.convective_eq_neumann`: Theorem 3.13(a),
  equivalence from (P1) to (P3) under Eq. (3.22).
- `Papers.arxiv_2502_05545.neumann_eq_convective`: Theorem 3.13(b),
  equivalence from (P3) to (P1) under Eq. (3.24).
- `Papers.arxiv_2502_05545.remark314_F_ne_zero`: Erratum 5a counterexample showing $F(z) > 0$ for
  all $z > 0$ (correcting $F(h_2^*) = 0$ on line 915 to $F(h_2^*) = 1$).
- `Papers.arxiv_2502_05545.sufficient_cond_convective_to_neumann`: repaired Remark 3.14 part 1.
- `Papers.arxiv_2502_05545.remark314_part2_counterexample`: Erratum 5b counterexample showing
  Eq. (3.24) fails for $B < A_\infty \le A(q_0)$ even when $q_0 > h_2(p, A_\infty)$.
- `Papers.arxiv_2502_05545.neumann_to_convective_cond_iff`: sharp necessary and sufficient
  condition $A(q_0) < A_\infty$ for Eq. (3.24) when $q_0 > q_2$ and $A_\infty > B$.
- `Papers.arxiv_2502_05545.sufficient_cond_neumann_to_convective`: repaired Remark 3.14 part 2
  adding the sharp lower bound $A(q_0) < A_\infty$.
- `Papers.arxiv_2502_05545.sufficient_cond_neumann_to_convective_unit`: unit-width special case
  $A(q_0) < A_\infty \le A(q_0) + 1$ with $q_0 > h_2(p, A_\infty)$.
- `Papers.arxiv_2502_05545.nonvacuous_threePhase_models`: concrete non-degenerate physical
  parameter witness satisfying `IsThreePhaseParams` with $\alpha_3 < \alpha_2$ and admitting
  simultaneous (P1), (P2), and (P3) solutions.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

/-! ### Transitivity of solution coincidence and parameter mappings between (P1) and (P3) -/

/-- Transitivity of `SolutionsCoincideOn` across boundary-value problems. -/
theorem solutionsCoincideOn_trans
    {Φ₃ Φ₂ Φ₁ Φ₃' Φ₂' Φ₁' Φ₃'' Φ₂'' Φ₁'' : ℝ → ℝ → ℝ}
    {y₂ y₁ y₂' y₁' y₂'' y₁'' : ℝ → ℝ}
    (h12 : SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ Φ₃' Φ₂' Φ₁' y₂' y₁')
    (h23 : SolutionsCoincideOn Φ₃' Φ₂' Φ₁' y₂' y₁' Φ₃'' Φ₂'' Φ₁'' y₂'' y₁'') :
    SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ Φ₃'' Φ₂'' Φ₁'' y₂'' y₁'' := by
  refine ⟨fun t ht ↦ ⟨(h12.1 t ht).1.trans (h23.1 t ht).1,
    (h12.1 t ht).2.trans (h23.1 t ht).2⟩, ?_, ?_, ?_⟩
  · intro t ht x hx
    have hx' : x ∈ Icc 0 (y₂' t) := by
      rw [← (h12.1 t ht.le).1]; exact hx
    exact (h12.2.1 t ht x hx).trans (h23.2.1 t ht x hx')
  · intro t ht x hx
    have hx' : x ∈ Icc (y₂' t) (y₁' t) := by
      rw [← (h12.1 t ht.le).1, ← (h12.1 t ht.le).2]; exact hx
    exact (h12.2.2.1 t ht x hx).trans (h23.2.2.1 t ht x hx')
  · intro t ht x hx
    have hx' : x ∈ Ici (y₁' t) := by
      rw [← (h12.1 t ht.le).2]; exact hx
    exact (h12.2.2.2 t ht x hx).trans (h23.2.2.2 t ht x hx')

/-- Heat flux coefficient $q_0(h_0, A_\infty)$ induced by the convective problem (P1)
(`BoNaSeTa`, Eq. (3.23)). -/
def convectiveToNeumannQ0 (p : StefanParams) (h₀ Ainf : ℝ) : ℝ :=
  (Ainf - p.B) * h₀ /
    (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
      erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)))

theorem convectiveToNeumannQ0_def (p : StefanParams) (h₀ Ainf : ℝ) :
    convectiveToNeumannQ0 p h₀ Ainf =
      (Ainf - p.B) * h₀ /
        (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

/-- Convective heat transfer coefficient $h_0(q_0, A_\infty)$ induced by the Neumann problem (P3)
for ambient temperature $A_\infty > B$ (`BoNaSeTa`, Eq. (3.25)). -/
def neumannToConvectiveH0 (p : StefanParams) (q₀ Ainf : ℝ) : ℝ :=
  q₀ /
    ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
      erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)))

theorem neumannToConvectiveH0_def (p : StefanParams) (q₀ Ainf : ℝ) :
    neumannToConvectiveH0 p q₀ Ainf =
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

/-- Equivalence between Eq. (3.22) and $q_2(p) < q_0(h_0, A_\infty)$. -/
theorem q2_lt_convectiveToNeumannQ0_iff (p : StefanParams) {h₀ Ainf : ℝ} :
    q2 p < convectiveToNeumannQ0 p h₀ Ainf ↔
      p.k2 * (p.B - p.C) /
        (Real.sqrt (p.alpha2 * Real.pi) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (Ainf - p.B) * h₀ /
        (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
  rw [q2_def p, convectiveToNeumannQ0_def p h₀ Ainf]

/-- Equivalence between Eq. (3.24) and
$h_2(p, A_\infty) < h_0(q_0, A_\infty)$. -/
theorem h2_lt_neumannToConvectiveH0_iff (p : StefanParams) {q₀ Ainf : ℝ} :
    h2 p Ainf < neumannToConvectiveH0 p q₀ Ainf ↔
      (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) := by
  rw [h2_def, neumannToConvectiveH0_def, one_div, div_eq_mul_inv]

/-! ### Theorem 3.13: Equivalence between (P1) and (P3) -/

/-- Theorem 3.13(a) (`BoNaSeTa`): for $A_\infty > B$ and $h_0 > h_2$ satisfying
Eq. (3.22), the heat flux $q_0 = q_0(h_0, A_\infty)$ given by Eq. (3.23) satisfies $q_0 > q_2$,
and the unique similarity solution to (P3) with flux $q_0$
coincides with the solution to (P1) with data $(h_0, A_\infty)$. -/
theorem convective_eq_neumann {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀)
    (hcond : p.k2 * (p.B - p.C) /
        (Real.sqrt (p.alpha2 * Real.pi) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (Ainf - p.B) * h₀ /
        (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)))) :
    let q₀ := convectiveToNeumannQ0 p h₀ Ainf
    q2 p < q₀ ∧
      SolutionsCoincideOn (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀)
        (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf) (convectiveV1 p h₀ Ainf)
        (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) := by
  intro q₀
  have hq0 : q2 p < q₀ := (q2_lt_convectiveToNeumannQ0_iff p).mpr hcond
  refine ⟨hq0, ?_⟩
  set A := convectiveBoundaryTemp p h₀ Ainf
  obtain ⟨hA_gt, hco_21⟩ := convective_eq_dirichlet hp hA hh
  have hμ2_eq : mu2Dir p A = xi2Conv p h₀ Ainf := by
    have hw2 := (hco_21.1 1 zero_le_one).1
    rw [dirichletR2_def, convectiveW2_def, freeBoundary_def, freeBoundary_def, mul_one] at hw2
    exact mul_left_cancel₀ two_ne_zero
      (mul_right_cancel₀ (Real.sqrt_pos.mpr hp.alpha1_pos).ne' hw2)
  have hq_eq : dirichletToNeumannQ0 p A = q₀ := by
    have hh_pos : 0 < h₀ := (h2_pos hp hA).trans hh
    have hξ₂ : 0 < xi2Conv p h₀ Ainf := xi2Conv_pos hp hA hh
    have herf : erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
      (erf_pos (mul_pos hξ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
    have hsp : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have hd1 : p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 := by
      have := hp.k3_pos
      have := erf_pos (mul_pos hξ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
      positivity
    have hd2 : 1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 := by
      have := hp.k3_pos
      have := erf_pos (mul_pos hξ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
      positivity
    dsimp [q₀]
    rw [dirichletToNeumannQ0_def, convectiveToNeumannQ0_def, hμ2_eq,
      convectiveBoundaryTemp_sub_B hp hA hh]
    field_simp [hh_pos.ne', hsp, hp.k3_pos.ne', herf, hd1, hd2]
  have hcond_23 : p.k2 * (p.B - p.C) /
      (Real.sqrt p.alpha2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      p.k3 * (A - p.B) /
        (Real.sqrt p.alpha3 * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by
    rw [← q2_lt_dirichletToNeumannQ0_iff hp A, hq_eq]
    exact hq0
  obtain ⟨_, hco_32⟩ := dirichlet_eq_neumann hp hA_gt hcond_23
  rw [hq_eq] at hco_32
  exact solutionsCoincideOn_trans hco_32 hco_21

/-- Theorem 3.13(b) (`BoNaSeTa`): for $q_0 > q_2$ and $A_\infty > B$ satisfying
Eq. (3.24), the heat transfer coefficient $h_0 = h_0(q_0, A_\infty)$ given
by Eq. (3.25) satisfies $h_0 > h_2$, and the unique similarity solution to (P1) with data
$(h_0, A_\infty)$ coincides with the solution to (P3) with flux $q_0$. -/
theorem neumann_eq_convective {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ Ainf : ℝ} (hq : q2 p < q₀) (hAinf : p.B < Ainf)
    (hcond : (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)))) :
    let h₀ := neumannToConvectiveH0 p q₀ Ainf
    h2 p Ainf < h₀ ∧
      SolutionsCoincideOn (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf) (convectiveV1 p h₀ Ainf)
        (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf)
        (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀) := by
  intro h₀
  have hh0 : h2 p Ainf < h₀ := (h2_lt_neumannToConvectiveH0_iff p).mpr hcond
  refine ⟨hh0, ?_⟩
  set A := neumannBoundaryTemp p q₀
  obtain ⟨hA_gt, hco_23⟩ := neumann_eq_dirichlet hp hq
  have hμ2_eq : mu2Dir p A = lam2Neu p q₀ := by
    have hr2 := (hco_23.1 1 zero_le_one).1
    rw [dirichletR2_def, neumannS2_def, freeBoundary_def, freeBoundary_def, mul_one] at hr2
    exact mul_left_cancel₀ two_ne_zero
      (mul_right_cancel₀ (Real.sqrt_pos.mpr hp.alpha1_pos).ne' hr2)
  have hq0_pos : 0 < q₀ := (q2_pos hp).trans hq
  have hh0_pos : 0 < h₀ := (h2_pos hp hAinf).trans hh0
  have hden_pos : 0 < Ainf - A := by
    have hden_eq : (Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
        erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) = Ainf - A := by
      dsimp [A]
      rw [neumannBoundaryTemp_def]
      ring
    have hpos : 0 < q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) := hh0_pos
    rw [hden_eq] at hpos
    by_contra hle
    push Not at hle
    have hdiv_nonpos : q₀ / (Ainf - A) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hq0_pos.le hle
    linarith
  have hA_lt_Ainf : A < Ainf := sub_pos.mp hden_pos
  have hh_eq : dirichletToConvectiveH0 p A Ainf = h₀ := by
    have hlam2 : 0 < lam2Neu p q₀ := lam2Neu_pos hp hq
    have herf : erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
      (erf_pos (mul_pos hlam2 (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
    have hsp : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have hcomm : Real.sqrt (p.alpha3 * Real.pi) = Real.sqrt (Real.pi * p.alpha3) := by
      rw [mul_comm]
    have hden_eq : (Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
        erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) = Ainf - A := by
      dsimp [A]
      rw [neumannBoundaryTemp_def]
      ring
    have hnum_eq : A - p.B = q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) := by
      dsimp [A]
      rw [neumannBoundaryTemp_def]
      ring
    dsimp [h₀]
    rw [dirichletToConvectiveH0_def, neumannToConvectiveH0_def, hμ2_eq, hcomm, hden_eq, hnum_eq]
    field_simp [hsp, hp.k3_pos.ne', herf, hden_pos.ne']
  have hcond_12 : (p.B - p.C) / (Ainf - p.B) * Real.sqrt (p.k2 * p.c2 / (p.k3 * p.c3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (A - p.B) / ((Ainf - A) * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by
    rw [← h2_lt_dirichletToConvectiveH0_iff hp, hh_eq]
    exact hh0
  obtain ⟨_, hco_12⟩ := dirichlet_eq_convective hp hA_gt hA_lt_Ainf hcond_12
  rw [hh_eq] at hco_12
  exact solutionsCoincideOn_trans hco_12 hco_23

/-! ### Remark 3.14: Errata Counterexamples and Repaired Sufficient Conditions -/

/-- Auxiliary function $F(z)$ introduced in Remark 3.14 (line 917 of `BoNaSeTa`). -/
def remark314F (p : StefanParams) (Ainf z : ℝ) : ℝ :=
  p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
    erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) * z /
  (p.k2 * (p.B - p.C) * (p.k3 + z * Real.sqrt (Real.pi * p.alpha3)))

theorem remark314F_def (p : StefanParams) (Ainf z : ℝ) :
    remark314F p Ainf z =
      p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) * z /
      (p.k2 * (p.B - p.C) * (p.k3 + z * Real.sqrt (Real.pi * p.alpha3))) := by rfl

/-- Erratum 5a counterexample (`BoNaSeTa`, Remark 3.14, line 915): for every three-phase parameter
set, every $A_\infty > B$, and every $z > 0$, $F(z) > 0$, so $F(z) \ne 0$. Hence there exists no
$h_2^* > 0$ solving the printed equation $F(h_2^*) = 0$ (the intended root condition is
$F(h_2^*) = 1$). -/
theorem remark314_F_ne_zero {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf z : ℝ} (hA : p.B < Ainf) (hz : 0 < z) :
    remark314F p Ainf z ≠ 0 := by
  rw [remark314F_def]
  have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
  have hBC : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
  have herf : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  have hnum : 0 < p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) * z := by
    have := hp.k3_pos
    have := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha2_pos)
    positivity
  have hden : 0 < p.k2 * (p.B - p.C) * (p.k3 + z * Real.sqrt (Real.pi * p.alpha3)) := by
    have := hp.k2_pos; have := hp.k3_pos
    have := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
    positivity
  exact (div_pos hnum hden).ne'

/-- Explicit unique root $h_2^* > 0$ solving $F(h_2^*) = 1$ in Remark 3.14. -/
def remark314H2Star (p : StefanParams) (Ainf : ℝ) : ℝ :=
  p.k2 * p.k3 * (p.B - p.C) /
    (p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) -
      p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3))

private theorem remark314_denom_pos {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf : ℝ}
    (hA : p.B + Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < Ainf) :
    0 < p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) -
      p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3) := by
  have herf : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  have ha2 : 0 < Real.sqrt (Real.pi * p.alpha2) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha2_pos)
  have ha3 : 0 < Real.sqrt (Real.pi * p.alpha3) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  have hBC : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
  have hsub : Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < Ainf - p.B := by linarith
  have hmul := mul_lt_mul_of_pos_left hsub
    (mul_pos (mul_pos hp.k3_pos ha2) herf)
  have hrad : p.k3 * Real.sqrt (Real.pi * p.alpha2) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) *
      (Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
        ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))) =
      p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3) := by
    have hsq2 : Real.sqrt (Real.pi * p.alpha2) * Real.sqrt (p.alpha3 / p.alpha2) =
        Real.sqrt (Real.pi * p.alpha3) := by
      rw [← Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha2_pos).le]
      congr 1
      field_simp [hp.alpha2_pos.ne']
    calc p.k3 * Real.sqrt (Real.pi * p.alpha2) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) *
          (Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
            ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))))
        = (Real.sqrt (Real.pi * p.alpha2) * Real.sqrt (p.alpha3 / p.alpha2)) *
            (p.k3 * (p.k2 / p.k3)) *
            (erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) *
              ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))) := by ring
      _ = Real.sqrt (Real.pi * p.alpha3) * p.k2 * (p.B - p.C) := by
          rw [hsq2, mul_div_cancel₀ _ hp.k3_pos.ne', mul_div_cancel₀ _ herf.ne']
      _ = p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3) := by ring
  linarith

theorem remark314H2Star_pos {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf : ℝ}
    (hA : p.B + Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < Ainf) :
    0 < remark314H2Star p Ainf := by
  have hd := remark314_denom_pos hp hA
  have hBC := sub_pos.mpr hp.C_lt_B
  have hk2 := hp.k2_pos; have hk3 := hp.k3_pos
  unfold remark314H2Star
  positivity

theorem existsUnique_remark314H2Star {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf : ℝ}
    (hA : p.B + Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < Ainf) :
    ∃! h2s : ℝ, 0 < h2s ∧ remark314F p Ainf h2s = 1 := by
  have hd := remark314_denom_pos hp hA
  have hBC := sub_pos.mpr hp.C_lt_B
  have hk2 := hp.k2_pos; have hk3 := hp.k3_pos
  have ha3 := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  refine ⟨remark314H2Star p Ainf, ⟨remark314H2Star_pos hp hA, ?_⟩, ?_⟩
  · unfold remark314H2Star
    rw [remark314F_def]
    have hden1 : p.k3 + p.k2 * p.k3 * (p.B - p.C) /
        (p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) -
          p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3)) *
        Real.sqrt (Real.pi * p.alpha3) ≠ 0 := by positivity
    field_simp [hk2.ne', hBC.ne', hd.ne', hden1]
    ring
  · intro z ⟨hz_pos, hFz⟩
    rw [remark314F_def] at hFz
    have hden : 0 < p.k2 * (p.B - p.C) * (p.k3 + z * Real.sqrt (Real.pi * p.alpha3)) := by
      positivity
    rw [div_eq_one_iff_eq hden.ne'] at hFz
    unfold remark314H2Star
    rw [eq_div_iff hd.ne']
    linarith [show z * (p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) -
        p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3)) =
        p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) * z -
        p.k2 * (p.B - p.C) * (p.k3 + z * Real.sqrt (Real.pi * p.alpha3)) +
        p.k2 * p.k3 * (p.B - p.C) by ring]

/-- Repaired Remark 3.14 part 1: if $A_\infty > B + \sqrt{\alpha_3/\alpha_2}(k_2/k_3)
(B - C)/\mathrm{erf}(z_0\sqrt{\alpha_1/\alpha_2})$ and $h_0 > \max\{h_2, h_2^*\}$ where
$F(h_2^*) = 1$, then $A_\infty > B$, $h_0 > h_2$, and Eq. (3.22) holds. -/
theorem sufficient_cond_convective_to_neumann {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ}
    (hA : p.B + Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < Ainf)
    (hh : max (h2 p Ainf) (remark314H2Star p Ainf) < h₀) :
    p.B < Ainf ∧ h2 p Ainf < h₀ ∧
      p.k2 * (p.B - p.C) /
        (Real.sqrt (p.alpha2 * Real.pi) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (Ainf - p.B) * h₀ /
        (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
  have herf_z0 : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  have hshift : 0 < Real.sqrt (p.alpha3 / p.alpha2) * (p.k2 / p.k3) *
      ((p.B - p.C) / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
    have := sub_pos.mpr hp.C_lt_B; have := hp.k2_pos; have := hp.k3_pos
    have := Real.sqrt_pos.mpr (div_pos hp.alpha3_pos hp.alpha2_pos)
    positivity
  have hAinf : p.B < Ainf := by linarith
  have hAB : 0 < Ainf - p.B := sub_pos.mpr hAinf
  have hh2 : h2 p Ainf < h₀ := (le_max_left _ _).trans_lt hh
  have hh2s : remark314H2Star p Ainf < h₀ := (le_max_right _ _).trans_lt hh
  refine ⟨hAinf, hh2, ?_⟩
  have hh0_pos : 0 < h₀ := (h2_pos hp hAinf).trans hh2
  have hd := remark314_denom_pos hp hA
  have hBC := sub_pos.mpr hp.C_lt_B
  have hk2 := hp.k2_pos; have hk3 := hp.k3_pos
  have ha2 : 0 < Real.sqrt (Real.pi * p.alpha2) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha2_pos)
  have ha3 : 0 < Real.sqrt (Real.pi * p.alpha3) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  have hF_gt1 : 1 < remark314F p Ainf h₀ := by
    rw [remark314F_def, one_lt_div (by positivity)]
    have hmul : p.k2 * p.k3 * (p.B - p.C) <
        h₀ * (p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) -
          p.k2 * (p.B - p.C) * Real.sqrt (Real.pi * p.alpha3)) := by
      unfold remark314H2Star at hh2s
      linarith [(div_lt_iff₀ hd).mp hh2s]
    linarith
  have herf_ξ2_lt1 : erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) < 1 :=
    erf_lt_one _
  have hden_lt : 1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
      erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) <
      1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 := by
    have hcoeff : 0 < h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 := by positivity
    linarith [mul_lt_mul_of_pos_left herf_ξ2_lt1 hcoeff]
  have hden_pos : 0 < 1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
      erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) := by
    have := erf_pos (mul_pos (xi2Conv_pos hp hAinf hh2)
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
    positivity
  have hstep1 : (Ainf - p.B) * h₀ / (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3) <
      (Ainf - p.B) * h₀ /
        (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) :=
    div_lt_div_of_pos_left (mul_pos hAB hh0_pos) hden_pos hden_lt
  have hstep2 : p.k2 * (p.B - p.C) /
      (Real.sqrt (p.alpha2 * Real.pi) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (Ainf - p.B) * h₀ / (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3) := by
    rw [remark314F_def, one_lt_div (by positivity)] at hF_gt1
    have hcomm : Real.sqrt (p.alpha2 * Real.pi) = Real.sqrt (Real.pi * p.alpha2) := by
      rw [mul_comm]
    rw [hcomm, div_lt_div_iff₀ (mul_pos ha2 herf_z0) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hF_gt1 (inv_pos.mpr hk3)
    have h1 : p.k2 * (p.B - p.C) * (p.k3 + h₀ * Real.sqrt (Real.pi * p.alpha3)) *
        p.k3⁻¹ =
        p.k2 * (p.B - p.C) * (1 + h₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3) := by
      field_simp [hk3.ne']
    have h2 : p.k3 * (Ainf - p.B) * Real.sqrt (Real.pi * p.alpha2) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) * h₀ * p.k3⁻¹ =
        (Ainf - p.B) * h₀ * (Real.sqrt (Real.pi * p.alpha2) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
      field_simp [hk3.ne']
    linarith
  exact hstep2.trans hstep1

/-- Erratum 5b counterexample (`BoNaSeTa`, Remark 3.14, line 921): for every three-phase
parameter set `p` and every $A_\infty > B$, there exists $q_0 > q_2$ satisfying
$q_0 > \frac{B - C}{A_\infty - B}\sqrt{\frac{k_2 k_3 c_2}{\pi \alpha_3 c_3}}
\frac{1}{\mathrm{erf}(z_0\sqrt{\alpha_1/\alpha_2})}$ (i.e., $q_0 > h_2(p, A_\infty)$) for which
$A(q_0) > A_\infty$ and hence Eq. (3.24) is false. -/
theorem remark314_part2_counterexample {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf : ℝ} (hA : p.B < Ainf) :
    ∃ q₀ : ℝ, q2 p < q₀ ∧
      (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < q₀ ∧
      ¬ ((p.B - p.C) / (Ainf - p.B) *
          Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
          (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
        q₀ /
          ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
            erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)))) := by
  set qref := q2 p + 1
  have hqref : q2 p < qref := by dsimp [qref]; linarith
  have hlam_ref : 0 < lam2Neu p qref := lam2Neu_pos hp hqref
  set cref := erf (lam2Neu p qref * Real.sqrt (p.alpha1 / p.alpha3))
  have hcref : 0 < cref :=
    erf_pos (mul_pos hlam_ref (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hsp : 0 < Real.sqrt (Real.pi * p.alpha3) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  have hk3 := hp.k3_pos
  have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
  set qthresh := p.k3 * (Ainf - p.B) / (Real.sqrt (Real.pi * p.alpha3) * cref)
  have hqthresh_pos : 0 < qthresh := by dsimp [qthresh]; positivity
  set q₀ := max qref (max (h2 p Ainf) qthresh) + 1
  have hqref_lt : qref < q₀ := by
    have := le_max_left qref (max (h2 p Ainf) qthresh)
    dsimp [q₀]; linarith
  have hq0 : q2 p < q₀ := hqref.trans hqref_lt
  have hh2_lt : h2 p Ainf < q₀ := by
    have := (le_max_left (h2 p Ainf) qthresh).trans
      (le_max_right qref (max (h2 p Ainf) qthresh))
    dsimp [q₀]; linarith
  have hqthresh_lt : qthresh < q₀ := by
    have := (le_max_right (h2 p Ainf) qthresh).trans
      (le_max_right qref (max (h2 p Ainf) qthresh))
    dsimp [q₀]; linarith
  refine ⟨q₀, hq0, ?_, ?_⟩
  · simpa only [h2_def, one_div, ← div_eq_mul_inv] using hh2_lt
  · have hlam1_lt : lam1Neu p qref < lam1Neu p q₀ := by
      by_contra hle
      push Not at hle
      have hlam2_le : lam2Neu p q₀ ≤ lam2Neu p qref := by
        rw [lam2Neu_def, lam2Neu_def]
        exact (strictMonoOn_xi2Of hp).monotoneOn (z0_lt_lam1Neu hp hq0).le
          (z0_lt_lam1Neu hp hqref).le hle
      have hP_lt : Pcomp p qref (lam1Neu p qref) < Pcomp p q₀ (lam1Neu p q₀) := by
        rw [Pcomp_def, Pcomp_def]
        have h1 : Pfun p qref (lam2Neu p qref) ≤ Pfun p qref (lam2Neu p q₀) :=
          (strictAntiOn_Pfun hp ((q2_pos hp).trans hqref)).antitoneOn
            (lam2Neu_pos hp hq0).le (lam2Neu_pos hp hqref).le hlam2_le
        have h2 : Pfun p qref (lam2Neu p q₀) < Pfun p q₀ (lam2Neu p q₀) := by
          rw [Pfun_def, Pfun_def]
          have hc : 0 < Real.sqrt (p.c1 / (p.rho * p.k1)) / p.l2 *
              Real.exp (-(lam2Neu p q₀) ^ 2 * (p.alpha1 / p.alpha3)) := by
            have := hp.l2_pos; have := hp.c1_pos; have := hp.rho_pos; have := hp.k1_pos
            positivity
          have hmul := mul_lt_mul_of_pos_right hqref_lt hc
          have hexp_pos : 0 < Real.exp ((lam2Neu p q₀) ^ 2 * (p.alpha1 / p.alpha2)) :=
            Real.exp_pos _
          have hinner :
              -lam2Neu p q₀ + qref / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
                Real.exp (-(lam2Neu p q₀) ^ 2 * (p.alpha1 / p.alpha3)) <
              -lam2Neu p q₀ + q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
                Real.exp (-(lam2Neu p q₀) ^ 2 * (p.alpha1 / p.alpha3)) := by
            ring_nf at hmul ⊢
            linarith
          exact mul_lt_mul_of_pos_left hinner hexp_pos
        have h12 := h1.trans_lt h2
        simp only [lam2Neu_def] at h12
        exact h12
      have hQ_le : Qfun p (lam1Neu p q₀) ≤ Qfun p (lam1Neu p qref) :=
        (strictMonoOn_Qfun hp).monotoneOn ((z0_pos hp).trans (z0_lt_lam1Neu hp hq0)).le
          ((z0_pos hp).trans (z0_lt_lam1Neu hp hqref)).le hle
      rw [← Qfun_lam1Neu_eq_Pcomp hp hqref, ← Qfun_lam1Neu_eq_Pcomp hp hq0] at hP_lt
      linarith
    have hlam2_lt : lam2Neu p qref < lam2Neu p q₀ := by
      rw [lam2Neu_def, lam2Neu_def]
      exact strictMonoOn_xi2Of hp (z0_lt_lam1Neu hp hqref).le (z0_lt_lam1Neu hp hq0).le hlam1_lt
    have herf_gt : cref < erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) :=
      strictMono_erf (mul_lt_mul_of_pos_right hlam2_lt
        (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
    have hq0_pos : 0 < q₀ := (q2_pos hp).trans hq0
    have hprod_gt : qthresh * cref <
        q₀ * erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) :=
      mul_lt_mul'' hqthresh_lt herf_gt hqthresh_pos.le hcref.le
    have hqthresh_mul : qthresh * cref = p.k3 * (Ainf - p.B) / Real.sqrt (Real.pi * p.alpha3) := by
      dsimp [qthresh]
      field_simp [hsp.ne', hcref.ne']
    have hden_neg : (Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
        erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) < 0 := by
      have hmul := mul_lt_mul_of_pos_left (hqthresh_mul ▸ hprod_gt)
        (div_pos hsp hk3)
      have h1 : Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          (p.k3 * (Ainf - p.B) / Real.sqrt (Real.pi * p.alpha3)) = Ainf - p.B := by
        field_simp [hsp.ne', hk3.ne']
      linarith [show Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          (q₀ * erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) =
          q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
            erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) by ring]
    have hlhs_nonpos : q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hq0_pos.le hden_neg.le
    have hrhs_pos : 0 < (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
      simpa only [h2_def, one_div, ← div_eq_mul_inv] using h2_pos hp hA
    linarith

/-- Sharp necessary and sufficient condition for Eq. (3.24) (`BoNaSeTa`, Remark 3.14 part 2):
when $q_0 > q_2$ and $A_\infty > B$, Eq. (3.24) holds if and only if $A(q_0) < A_\infty$. -/
theorem neumann_to_convective_cond_iff {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ Ainf : ℝ} (hq : q2 p < q₀) (hA : p.B < Ainf) :
    ((p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)))) ↔
      neumannBoundaryTemp p q₀ < Ainf := by
  have hden_eq : (Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
      erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) =
      Ainf - neumannBoundaryTemp p q₀ := by
    rw [neumannBoundaryTemp_def]; ring
  have hh2_eq : (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) = h2 p Ainf := by
    rw [h2_def, one_div, ← div_eq_mul_inv]
  rw [hden_eq, hh2_eq]
  have hh2_pos : 0 < h2 p Ainf := h2_pos hp hA
  have hq0_pos : 0 < q₀ := (q2_pos hp).trans hq
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hrhs_nonpos : q₀ / (Ainf - neumannBoundaryTemp p q₀) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hq0_pos.le (sub_nonpos.mpr hle)
    linarith
  · intro hA_lt
    have hden_pos : 0 < Ainf - neumannBoundaryTemp p q₀ := sub_pos.mpr hA_lt
    rw [lt_div_iff₀ hden_pos]
    have hB_lt_A : p.B < neumannBoundaryTemp p q₀ := B_lt_neumannBoundaryTemp hp hq
    have hmul_lt : h2 p Ainf * (Ainf - neumannBoundaryTemp p q₀) < h2 p Ainf * (Ainf - p.B) :=
      mul_lt_mul_of_pos_left (by linarith) hh2_pos
    have hq2_eq : h2 p Ainf * (Ainf - p.B) = q2 p := by
      rw [mul_comm, ← q2_eq_mul_h2 hp Ainf hA.ne']
    linarith

/-- Repaired Remark 3.14 part 2 (sharp sufficient condition): when $q_0 > q_2$ and
$A(q_0) < A_\infty$, both $A_\infty > B$ and Eq. (3.24) hold automatically (since
$B < A(q_0) < A_\infty$ implies $(A_\infty - A(q_0)) h_2(p, A_\infty) < q_2 < q_0$). -/
theorem sufficient_cond_neumann_to_convective {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ Ainf : ℝ} (hq : q2 p < q₀) (hA_lt : neumannBoundaryTemp p q₀ < Ainf) :
    p.B < Ainf ∧
      (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) := by
  have hAinf : p.B < Ainf := (B_lt_neumannBoundaryTemp hp hq).trans hA_lt
  exact ⟨hAinf, (neumann_to_convective_cond_iff hp hq hAinf).mpr hA_lt⟩

/-- Special case of repaired Remark 3.14 part 2: when $q_0 > q_2$ and
$A(q_0) < A_\infty \le A(q_0) + 1$, the paper's threshold $q_0 > h_2(p, A_\infty)$ suffices for
Eq. (3.24). -/
theorem sufficient_cond_neumann_to_convective_unit {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ Ainf : ℝ} (hq : q2 p < q₀)
    (hA_lo : neumannBoundaryTemp p q₀ < Ainf)
    (hA_hi : Ainf ≤ neumannBoundaryTemp p q₀ + 1)
    (hq_gt : (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) < q₀) :
    p.B < Ainf ∧
      (p.B - p.C) / (Ainf - p.B) *
        Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      q₀ /
        ((Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
          erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))) := by
  have hAinf : p.B < Ainf := (B_lt_neumannBoundaryTemp hp hq).trans hA_lo
  refine ⟨hAinf, ?_⟩
  have hden_eq : (Ainf - p.B) - q₀ * (Real.sqrt (Real.pi * p.alpha3) / p.k3) *
      erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) =
      Ainf - neumannBoundaryTemp p q₀ := by
    rw [neumannBoundaryTemp_def]; ring
  rw [hden_eq, lt_div_iff₀ (sub_pos.mpr hA_lo)]
  have hrhs_pos : 0 < (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) := by
    simpa only [h2_def, one_div, ← div_eq_mul_inv] using h2_pos hp hAinf
  have h1 : (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) *
      (Ainf - neumannBoundaryTemp p q₀) ≤
      (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hrhs_pos.le
  linarith

/-! ### Non-vacuity witness for the three-phase parameter regime -/

/-- Concrete physical parameter witness with strict phase-change temperatures $D < C < B$
($0 < 1 < 2$) and strict thermal diffusivity ordering $\alpha_3 < \alpha_2 < \alpha_1$
($1/2 < 1 < 2$). -/
def witnessParams : StefanParams where
  k1 := 2
  k2 := 1
  k3 := 1
  c1 := 1
  c2 := 1
  c3 := 2
  rho := 1
  B := 2
  C := 1
  D := 0
  l1 := 1
  l2 := 1

theorem witnessParams_isThreePhase : IsThreePhaseParams witnessParams := by
  rw [isThreePhaseParams_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · norm_num [witnessParams]
  · rw [StefanParams.alpha3_def, StefanParams.alpha2_def]
    dsimp [witnessParams]
    norm_num

/-- Joint non-vacuity theorem: there exist non-degenerate three-phase physical parameters with
strict diffusivity inequality $\alpha_3 < \alpha_2$ together with boundary data $(h_0, A_\infty)$,
$A$, and $q_0$ simultaneously satisfying the existence and uniqueness hypotheses of (P1), (P2),
and (P3). -/
theorem nonvacuous_threePhase_models :
    ∃ (p : StefanParams) (_ : IsThreePhaseParams p) (Ainf h₀ A q₀ : ℝ),
      p.alpha3 < p.alpha2 ∧
      p.B < Ainf ∧
      h2 p Ainf < h₀ ∧
      p.B < A ∧
      q2 p < q₀ := by
  let p := witnessParams
  let hp := witnessParams_isThreePhase
  let Ainf := p.B + 1
  let h₀ := h2 p Ainf + 1
  let A := p.B + 1
  let q₀ := q2 p + 1
  refine ⟨p, hp, Ainf, h₀, A, q₀, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [p]
    rw [StefanParams.alpha3_def, StefanParams.alpha2_def]
    dsimp [witnessParams]
    norm_num
  · dsimp [Ainf]; linarith
  · dsimp [h₀]; linarith
  · dsimp [A]; linarith
  · dsimp [q₀]; linarith

end Papers.arxiv_2502_05545

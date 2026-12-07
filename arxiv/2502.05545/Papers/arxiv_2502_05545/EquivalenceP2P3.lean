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

public import Papers.arxiv_2502_05545.Existence

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equivalence Between Dirichlet (P2) and Neumann (P3) Problems

This module formalizes Section 3.2 of `BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`),
establishing the exact parameter correspondence and solution coincidence between the three-phase
Stefan problem with a Dirichlet temperature boundary condition (P2) and with a Neumann heat-flux
boundary condition (P3), together with the resulting interface bounds and monotonicity properties.

## Main declarations

- `Papers.arxiv_2502_05545.neumannBoundaryTemp`: fixed-face temperature $A(q_0)$ induced by (P3)
  (Eq. (3.14)).
- `Papers.arxiv_2502_05545.dirichletToNeumannQ0`: heat flux coefficient $q_0(A)$ induced by (P2)
  (Eq. (3.16)).
- `Papers.arxiv_2502_05545.neumann_eq_dirichlet`: Theorem 3.8(a), showing
  that $A(q_0) > B$ holds automatically for $q_0 > q_2$ and that the (P2) solution with temperature
  $A(q_0)$ coincides with the (P3) solution with flux $q_0$.
- `Papers.arxiv_2502_05545.dirichlet_eq_neumann`: Theorem 3.8(b), showing
  that when $A > B$ satisfies Eq. (3.15) (i.e., $q_0(A) > q_2$), the (P3)
  solution with flux $q_0(A)$ coincides with the (P2) solution with temperature $A$.
- `Papers.arxiv_2502_05545.sufficient_cond_dirichlet_to_neumann`: Remark 3.9, sufficient condition
  $A > \frac{q_2 \sqrt{\pi \alpha_3}}{k_3} + B$ for Eq. (3.15).
- `Papers.arxiv_2502_05545.erf_mu2_lt_neumannBound`: Corollary 3.10.
- `Papers.arxiv_2502_05545.strictMonoOn_neumannBoundaryTemp`: Corollary 3.11.
- `Papers.arxiv_2502_05545.strictMonoOn_dirichletToNeumannQ0`: Remark 3.12.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

private theorem solutionsCoincideOn_symm_p23 {Φ₃ Φ₂ Φ₁ Φ₃' Φ₂' Φ₁' : ℝ → ℝ → ℝ}
    {y₂ y₁ y₂' y₁' : ℝ → ℝ}
    (hco : SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ Φ₃' Φ₂' Φ₁' y₂' y₁') :
    SolutionsCoincideOn Φ₃' Φ₂' Φ₁' y₂' y₁' Φ₃ Φ₂ Φ₁ y₂ y₁ := by
  refine ⟨fun t ht ↦ ⟨(hco.1 t ht).1.symm, (hco.1 t ht).2.symm⟩, ?_, ?_, ?_⟩
  · intro t ht x hx
    rw [← (hco.1 t ht.le).1] at hx
    exact (hco.2.1 t ht x hx).symm
  · intro t ht x hx
    rw [← (hco.1 t ht.le).1, ← (hco.1 t ht.le).2] at hx
    exact (hco.2.2.1 t ht x hx).symm
  · intro t ht x hx
    rw [← (hco.1 t ht.le).2] at hx
    exact (hco.2.2.2 t ht x hx).symm

/-! ### Parameter mappings between (P2) and (P3) -/

/-- Fixed-face temperature $A(q_0) = \theta_3(0, t)$ induced by the Neumann problem (P3)
(`BoNaSeTa`, Eq. (3.14)). -/
def neumannBoundaryTemp (p : StefanParams) (q₀ : ℝ) : ℝ :=
  p.B + q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
    erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3))

theorem neumannBoundaryTemp_def (p : StefanParams) (q₀ : ℝ) :
    neumannBoundaryTemp p q₀ =
      p.B + q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) := by rfl

/-- Heat flux coefficient $q_0(A)$ induced by the Dirichlet problem (P2)
(`BoNaSeTa`, Eq. (3.16)). -/
def dirichletToNeumannQ0 (p : StefanParams) (A : ℝ) : ℝ :=
  p.k3 / Real.sqrt (Real.pi * p.alpha3) *
    ((A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))

theorem dirichletToNeumannQ0_def (p : StefanParams) (A : ℝ) :
    dirichletToNeumannQ0 p A =
      p.k3 / Real.sqrt (Real.pi * p.alpha3) *
        ((A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

theorem neumannTheta3_zero_eq (p : StefanParams) (q₀ t : ℝ) :
    neumannTheta3 p q₀ 0 t = neumannBoundaryTemp p q₀ := by
  rw [neumannTheta3_def, neumannBoundaryTemp_def, zero_div, erf_zero, sub_zero]

/-- For $q_0 > q_2$, the induced Dirichlet temperature satisfies $A(q_0) > B$. -/
theorem B_lt_neumannBoundaryTemp {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    p.B < neumannBoundaryTemp p q₀ := by
  rw [neumannBoundaryTemp_def]
  have hq_pos : 0 < q₀ := (q2_pos hp).trans hq
  have hlam2 : 0 < lam2Neu p q₀ := lam2Neu_pos hp hq
  have herf : 0 < erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hlam2 (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hsp : 0 < Real.sqrt (Real.pi * p.alpha3) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  have hk3 := hp.k3_pos
  have hterm : 0 < q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
      erf (lam2Neu p q₀ * Real.sqrt (p.alpha1 / p.alpha3)) := by positivity
  linarith

/-- Equivalence between Eq. (3.15) and $q_2(p) < q_0(A)$. -/
theorem q2_lt_dirichletToNeumannQ0_iff {p : StefanParams} (hp : IsThreePhaseParams p) (A : ℝ) :
    q2 p < dirichletToNeumannQ0 p A ↔
      p.k2 * (p.B - p.C) / (Real.sqrt p.alpha2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      p.k3 * (A - p.B) /
        (Real.sqrt p.alpha3 * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by
  rw [q2_def, dirichletToNeumannQ0_def]
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr hsp
  have ha2 : Real.sqrt (p.alpha2 * Real.pi) = Real.sqrt p.alpha2 * Real.sqrt Real.pi :=
    Real.sqrt_mul hp.alpha2_pos.le Real.pi
  have ha3 : Real.sqrt (Real.pi * p.alpha3) = Real.sqrt Real.pi * Real.sqrt p.alpha3 :=
    Real.sqrt_mul Real.pi_pos.le p.alpha3
  rw [ha2, ha3]
  have hlhs : p.k2 * (p.B - p.C) /
      (Real.sqrt p.alpha2 * Real.sqrt Real.pi * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) =
      (Real.sqrt Real.pi)⁻¹ * (p.k2 * (p.B - p.C) /
        (Real.sqrt p.alpha2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hrhs : p.k3 / (Real.sqrt Real.pi * Real.sqrt p.alpha3) *
      ((A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) =
      (Real.sqrt Real.pi)⁻¹ * (p.k3 * (A - p.B) /
        (Real.sqrt p.alpha3 * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hlhs, hrhs, mul_lt_mul_iff_right₀ hinv]

/-! ### Theorem 3.8: Equivalence between (P2) and (P3) -/

/-- Theorem 3.8(a) (`BoNaSeTa`): for $q_0 > q_2$, the boundary temperature
$A = A(q_0)$ given by Eq. (3.14) satisfies $A > B$, and the unique
similarity solution to (P2) with data $A$ coincides with the solution to (P3) with data $q_0$. -/
theorem neumann_eq_dirichlet {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    let A := neumannBoundaryTemp p q₀
    p.B < A ∧
      SolutionsCoincideOn (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A)
        (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀) := by
  intro A
  have hA_gt : p.B < A := B_lt_neumannBoundaryTemp hp hq
  refine ⟨hA_gt, ?_⟩
  obtain ⟨⟨hbase, _, hsim⟩, _⟩ := neumann_exists_and_unique hp hq
  obtain ⟨_, huniq⟩ := dirichlet_exists_and_unique hp hA_gt
  have hdir : HasDirichletBC A (neumannTheta3 p q₀) := fun t _ ↦ neumannTheta3_zero_eq p q₀ t
  exact solutionsCoincideOn_symm_p23
    (huniq (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
      (neumannS2 p q₀) (neumannS1 p q₀) ⟨hbase, hdir, hsim⟩)

/-- Theorem 3.8(b) (`BoNaSeTa`): for $A > B$ satisfying Eq. (3.15) (equivalent to
$q_2 < q_0(A)$), the unique similarity solution to (P3) with $q_0 = q_0(A)$ given by
Eq. (3.16) coincides with the solution to (P2) with data $A$. -/
theorem dirichlet_eq_neumann {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A)
    (hcond : p.k2 * (p.B - p.C) /
        (Real.sqrt p.alpha2 * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      p.k3 * (A - p.B) /
        (Real.sqrt p.alpha3 * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))) :
    let q₀ := dirichletToNeumannQ0 p A
    q2 p < q₀ ∧
      SolutionsCoincideOn (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀)
        (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A) := by
  intro q₀
  have hq0 : q2 p < q₀ := (q2_lt_dirichletToNeumannQ0_iff hp A).mpr hcond
  refine ⟨hq0, ?_⟩
  obtain ⟨⟨hbase, _, hsim⟩, _⟩ := dirichlet_exists_and_unique hp hA
  obtain ⟨_, huniq⟩ := neumann_exists_and_unique hp hq0
  have hμ₂ : 0 < mu2Dir p A := mu2Dir_pos hp hA
  have herf : erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
  set B₃ := -(A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))
  have hu3_eq : dirichletU3 p A = phase3SimTemp p A B₃ := by
    ext x t
    rw [dirichletU3_def, phase3SimTemp_def]
    dsimp [B₃]
    field_simp [herf]
    ring
  have hneu : HasNeumannBC p q₀ (dirichletU3 p A) := by
    intro t ht
    rw [hu3_eq, show (fun z ↦ phase3SimTemp p A B₃ z t) =
      fun z ↦ A + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) from
      funext fun z ↦ phase3SimTemp_def p A B₃ z t]
    refine ⟨B₃ / Real.sqrt (Real.pi * p.alpha3 * t) *
        Real.exp (-((0 : ℝ) ^ 2 / (4 * p.alpha3 * t))),
      (hasDerivAt_erf_similarity hp.alpha3_pos ht 0).hasDerivWithinAt, ?_⟩
    rw [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hr : Real.sqrt (Real.pi * p.alpha3 * t) = Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha3_pos).le t
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [hr]
    dsimp [q₀, B₃]
    rw [dirichletToNeumannQ0_def]
    field_simp [ha3, ht0, herf]
  exact solutionsCoincideOn_symm_p23
    (huniq (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
      (dirichletR2 p A) (dirichletR1 p A) ⟨hbase, hneu, hsim⟩)

/-! ### Remark 3.9, Corollary 3.10, Corollary 3.11, and Remark 3.12 -/

/-- Remark 3.9: $A > \frac{q_2 \sqrt{\pi \alpha_3}}{k_3} + B$ is a sufficient condition for
$A > B$ and Eq. (3.15) (i.e., $q_2 < q_0(A)$). -/
theorem sufficient_cond_dirichlet_to_neumann {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA_suff : q2 p * Real.sqrt (Real.pi * p.alpha3) / p.k3 + p.B < A) :
    p.B < A ∧ q2 p < dirichletToNeumannQ0 p A := by
  have hsp : 0 < Real.sqrt (Real.pi * p.alpha3) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)
  have hq2 := q2_pos hp
  have hk3 := hp.k3_pos
  have hpos_shift : 0 < q2 p * Real.sqrt (Real.pi * p.alpha3) / p.k3 := by positivity
  have hA : p.B < A := by linarith
  refine ⟨hA, ?_⟩
  rw [dirichletToNeumannQ0_def]
  have hμ₂ : 0 < mu2Dir p A := mu2Dir_pos hp hA
  have herf_pos : 0 < erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have herf_lt1 : erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) < 1 :=
    erf_lt_one _
  have h1 : q2 p < p.k3 / Real.sqrt (Real.pi * p.alpha3) * (A - p.B) := by
    have hmul : q2 p * Real.sqrt (Real.pi * p.alpha3) < p.k3 * (A - p.B) := by
      have hsub : q2 p * Real.sqrt (Real.pi * p.alpha3) / p.k3 < A - p.B := by linarith
      linarith [(div_lt_iff₀ hk3).mp hsub]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hsp]
    linarith
  have h2 : p.k3 / Real.sqrt (Real.pi * p.alpha3) * (A - p.B) <
      p.k3 / Real.sqrt (Real.pi * p.alpha3) *
        ((A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by
    refine mul_lt_mul_of_pos_left ?_ (div_pos hk3 hsp)
    rw [lt_div_iff₀ herf_pos]
    nlinarith [sub_pos.mpr hA]
  exact h1.trans h2

/-- Corollary 3.10 (`BoNaSeTa`, Eq. (3.21)): for $A > B$,
$\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3}) <
\frac{k_3}{k_2} \sqrt{\frac{\alpha_2}{\alpha_3}} \frac{A - B}{B - C}\,
\mathrm{erf}(z_0\sqrt{\alpha_1/\alpha_2})$. -/
theorem erf_mu2_lt_neumannBound {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) <
      (p.k3 / p.k2) * Real.sqrt (p.alpha2 / p.alpha3) * ((A - p.B) / (p.B - p.C)) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
  have hz0 : z0 p < mu1Dir p A := z0_lt_mu1Dir hp hA
  have hμ₂ : 0 < mu2Dir p A := mu2Dir_pos hp hA
  have hQ_lt : Qfun p (z0 p) < Vcomp p A (mu1Dir p A) := by
    rw [← Qfun_mu1Dir_eq_Vcomp hp hA]
    exact strictMonoOn_Qfun hp (z0_pos hp).le ((z0_pos hp).trans hz0).le hz0
  rw [Vcomp_def, ← mu2Dir_def p A] at hQ_lt
  have herf_μ2 : 0 < erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hV_lt : Vfun p A (mu2Dir p A) <
      (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
        erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) := by
    rw [Vfun_def]
    have hcoeff : 0 < (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
      have hAB := sub_pos.mpr hA; have hl2 := hp.l2_pos
      have hrad := Real.sqrt_pos.mpr (div_pos
        (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
      positivity
    have hexp_le :
        Real.exp (-(mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq : 0 ≤ (mu2Dir p A) ^ 2 := sq_nonneg _
      have hdiff : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 :=
        sub_nonneg.mpr
          (div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos hp.alpha3_le_alpha2)
      nlinarith
    have hsub : 0 < mu2Dir p A * Real.exp ((mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha2)) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le herf_μ2.le) hcoeff.le
    rw [mul_one_div] at hmul
    linarith
  have hQ0_lt : Qfun p (z0 p) <
      (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
        erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) := hQ_lt.trans hV_lt
  rw [Qfun_z0_eq hp] at hQ0_lt
  have herf_z0 : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  rw [div_lt_div_iff₀ herf_z0 herf_μ2] at hQ0_lt
  have hpos_factor : 0 < (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) *
      Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) := by
    have hBC := sub_pos.mpr hp.C_lt_B; have hl2 := hp.l2_pos
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    have hrad2 := Real.sqrt_pos.mpr (div_pos
      (mul_pos (mul_pos hp.k2_pos hp.c2_pos) hp.c1_pos) hp.k1_pos)
    positivity
  rw [← lt_div_iff₀' hpos_factor] at hQ0_lt
  have hrad : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) * Real.sqrt Real.pi /
      Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) =
      (p.k3 / p.k2) * Real.sqrt (p.alpha2 / p.alpha3) := by
    have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
    have hk2 : p.k2 = Real.sqrt (p.k2 ^ 2) := (Real.sqrt_sq hp.k2_pos.le).symm
    have h1 : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) * Real.sqrt Real.pi /
        Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) =
        Real.sqrt (p.c3 * p.k3 / (p.k2 * p.c2)) := by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (mul_nonneg hp.c1_pos.le hp.c3_pos.le)
        hp.k3_pos.le) (mul_pos Real.pi_pos hp.k1_pos).le),
        ← Real.sqrt_div (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hp.c1_pos.le hp.c3_pos.le)
        hp.k3_pos.le) (mul_pos Real.pi_pos hp.k1_pos).le) Real.pi_pos.le)]
      congr 1
      field_simp [hp.k1_pos.ne', hp.k2_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c2_pos.ne',
        hp.c3_pos.ne', Real.pi_pos.ne']
    have h2 : (p.k3 / p.k2) * Real.sqrt (p.alpha2 / p.alpha3) =
        Real.sqrt (p.c3 * p.k3 / (p.k2 * p.c2)) := by
      conv_lhs =>
        rw [hk3, hk2, ← Real.sqrt_div (sq_nonneg p.k3),
          ← Real.sqrt_mul (div_nonneg (sq_nonneg p.k3) (sq_nonneg p.k2))]
      congr 1
      rw [StefanParams.alpha2_def, StefanParams.alpha3_def]
      field_simp [hp.k2_pos.ne', hp.k3_pos.ne', hp.c2_pos.ne', hp.c3_pos.ne', hp.rho_pos.ne']
    rw [h1, h2]
  have hsimp : (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) /
      ((p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) =
      (p.k3 / p.k2) * Real.sqrt (p.alpha2 / p.alpha3) * ((A - p.B) / (p.B - p.C)) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
    have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hBC : p.B - p.C ≠ 0 := (sub_pos.mpr hp.C_lt_B).ne'
    have hr2 : Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos
        (mul_pos (mul_pos hp.k2_pos hp.c2_pos) hp.c1_pos) hp.k1_pos)).ne'
    calc (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) /
          ((p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1))
        = (Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) * Real.sqrt Real.pi /
            Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) *
            ((A - p.B) / (p.B - p.C)) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
          field_simp [hl2, hpi, hBC, hr2]
      _ = (p.k3 / p.k2) * Real.sqrt (p.alpha2 / p.alpha3) * ((A - p.B) / (p.B - p.C)) *
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by rw [hrad]
  rwa [hsimp] at hQ0_lt

/-- Corollary 3.11: $q_0 \mapsto A(q_0)$ given by Eq. (3.14) is strictly increasing on
$(q_2, +\infty)$. -/
theorem strictMonoOn_neumannBoundaryTemp {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMonoOn (neumannBoundaryTemp p) (Ioi (q2 p)) := by
  intro qa ha qb hb hab
  have hqa_pos : 0 < qa := (q2_pos hp).trans ha
  have hqb_pos : 0 < qb := (q2_pos hp).trans hb
  have hz0_a : z0 p < lam1Neu p qa := z0_lt_lam1Neu hp ha
  have hz0_b : z0 p < lam1Neu p qb := z0_lt_lam1Neu hp hb
  have hlam1_lt : lam1Neu p qa < lam1Neu p qb := by
    by_contra hle
    push Not at hle
    have hlam2_le : lam2Neu p qb ≤ lam2Neu p qa := by
      rw [lam2Neu_def, lam2Neu_def]
      exact (strictMonoOn_xi2Of hp).monotoneOn hz0_b.le hz0_a.le hle
    have hP_lt : Pcomp p qa (lam1Neu p qa) < Pcomp p qb (lam1Neu p qb) := by
      rw [Pcomp_def, Pcomp_def]
      have h1 : Pfun p qa (lam2Neu p qa) ≤ Pfun p qa (lam2Neu p qb) :=
        (strictAntiOn_Pfun hp hqa_pos).antitoneOn (lam2Neu_pos hp hb).le
          (lam2Neu_pos hp ha).le hlam2_le
      have h2 : Pfun p qa (lam2Neu p qb) < Pfun p qb (lam2Neu p qb) := by
        rw [Pfun_def, Pfun_def]
        have hc : 0 < Real.sqrt (p.c1 / (p.rho * p.k1)) / p.l2 *
            Real.exp (-(lam2Neu p qb) ^ 2 * (p.alpha1 / p.alpha3)) := by
          have := hp.l2_pos; have := hp.c1_pos; have := hp.rho_pos; have := hp.k1_pos
          positivity
        have hmul := mul_lt_mul_of_pos_right hab hc
        have hexp_pos : 0 < Real.exp ((lam2Neu p qb) ^ 2 * (p.alpha1 / p.alpha2)) := Real.exp_pos _
        have hinner :
            -lam2Neu p qb + qa / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
              Real.exp (-(lam2Neu p qb) ^ 2 * (p.alpha1 / p.alpha3)) <
            -lam2Neu p qb + qb / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) *
              Real.exp (-(lam2Neu p qb) ^ 2 * (p.alpha1 / p.alpha3)) := by
          ring_nf at hmul ⊢
          linarith
        exact mul_lt_mul_of_pos_left hinner hexp_pos
      have h12 := h1.trans_lt h2
      simp only [lam2Neu_def] at h12
      exact h12
    have hQ_le : Qfun p (lam1Neu p qb) ≤ Qfun p (lam1Neu p qa) :=
      (strictMonoOn_Qfun hp).monotoneOn ((z0_pos hp).trans hz0_b).le
        ((z0_pos hp).trans hz0_a).le hle
    rw [← Qfun_lam1Neu_eq_Pcomp hp ha, ← Qfun_lam1Neu_eq_Pcomp hp hb] at hP_lt
    linarith
  have hlam2_lt : lam2Neu p qa < lam2Neu p qb := by
    rw [lam2Neu_def, lam2Neu_def]
    exact strictMonoOn_xi2Of hp hz0_a.le hz0_b.le hlam1_lt
  have herf_a : 0 < erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos (lam2Neu_pos hp ha) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have herf_lt : erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3)) <
      erf (lam2Neu p qb * Real.sqrt (p.alpha1 / p.alpha3)) :=
    strictMono_erf (mul_lt_mul_of_pos_right hlam2_lt
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hprod_lt : qa * erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3)) <
      qb * erf (lam2Neu p qb * Real.sqrt (p.alpha1 / p.alpha3)) :=
    mul_lt_mul'' hab herf_lt hqa_pos.le herf_a.le
  rw [neumannBoundaryTemp_def, neumannBoundaryTemp_def]
  have hc : 0 < Real.sqrt (Real.pi * p.alpha3) / p.k3 :=
    div_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)) hp.k3_pos
  have hmul := mul_lt_mul_of_pos_left hprod_lt hc
  have hmul' : qa * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
      erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3)) <
      qb * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        erf (lam2Neu p qb * Real.sqrt (p.alpha1 / p.alpha3)) := by
    linarith [show Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        (qa * erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3))) =
        qa * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (lam2Neu p qa * Real.sqrt (p.alpha1 / p.alpha3)) by ring,
      show Real.sqrt (Real.pi * p.alpha3) / p.k3 *
        (qb * erf (lam2Neu p qb * Real.sqrt (p.alpha1 / p.alpha3))) =
        qb * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
          erf (lam2Neu p qb * Real.sqrt (p.alpha1 / p.alpha3)) by ring]
  linarith

/-- Remark 3.12: $A \mapsto q_0(A)$ given by Eq. (3.16) is strictly
increasing on $(B, +\infty)$. -/
theorem strictMonoOn_dirichletToNeumannQ0 {p : StefanParams} (hp : IsThreePhaseParams p) :
    StrictMonoOn (dirichletToNeumannQ0 p) (Ioi p.B) := by
  intro Aa ha Ab hb hab
  have hAa : p.B < Aa := ha
  have hAb : p.B < Ab := hb
  have hμ1_lt : mu1Dir p Aa < mu1Dir p Ab := by
    by_contra hle
    push Not at hle
    have hμ2_le : mu2Dir p Ab ≤ mu2Dir p Aa := by
      rw [mu2Dir_def, mu2Dir_def]
      exact (strictMonoOn_xi2Of hp).monotoneOn
        (z0_lt_mu1Dir hp hAb).le (z0_lt_mu1Dir hp hAa).le hle
    have hV_lt : Vcomp p Aa (mu1Dir p Aa) < Vcomp p Ab (mu1Dir p Ab) := by
      rw [Vcomp_def, Vcomp_def, Vfun_def, Vfun_def]
      have hμ2_a_pos : 0 < mu2Dir p Aa := mu2Dir_pos hp hAa
      have hμ2_b_pos : 0 < mu2Dir p Ab := mu2Dir_pos hp hAb
      have herf_a_pos : 0 < erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3)) :=
        erf_pos (mul_pos hμ2_a_pos (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
      have herf_b_pos : 0 < erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3)) :=
        erf_pos (mul_pos hμ2_b_pos (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
      have herf_le : erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3)) ≤
          erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3)) :=
        strictMono_erf.monotone (mul_le_mul_of_nonneg_right hμ2_le (Real.sqrt_nonneg _))
      have hexp_le :
          Real.exp (-(mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤
          Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
        rw [Real.exp_le_exp]
        have hsq : (mu2Dir p Ab) ^ 2 ≤ (mu2Dir p Aa) ^ 2 := by nlinarith
        have hdiff : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos
            hp.alpha3_le_alpha2)
        nlinarith
      have hnum_lt :
          (Aa - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            Real.exp (-(mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) <
          (Ab - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
        have hc_pos : 0 < Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) / p.l2 := by
          have hl2 := hp.l2_pos
          have hr := Real.sqrt_pos.mpr (div_pos
            (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
          positivity
        have h1 : (Aa - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) <
            (Ab - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
          have hmul := mul_lt_mul_of_pos_right (sub_lt_sub_right hab p.B) hc_pos
          ring_nf at hmul ⊢
          exact hmul
        have h1_pos : 0 < (Aa - p.B) / p.l2 *
            Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
          have := sub_pos.mpr hAa; have := hp.l2_pos
          have := Real.sqrt_pos.mpr (div_pos
            (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
          positivity
        calc (Aa - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
              Real.exp (-(mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2))
            ≤ (Aa - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
                Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) :=
              mul_le_mul_of_nonneg_left hexp_le h1_pos.le
          _ < (Ab - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
                Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) :=
              mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      have hdiv_lt :
          (Aa - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            (Real.exp (-(mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
              erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3))) <
          (Ab - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            (Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
              erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3))) := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ herf_a_pos herf_b_pos]
        have hnum_b_pos : 0 < (Ab - p.B) / p.l2 *
            Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            Real.exp (-(mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
          have := sub_pos.mpr hAb; have := hp.l2_pos
          have := Real.sqrt_pos.mpr (div_pos
            (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
          positivity
        nlinarith
      have hsub_le :
          mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) ≤
          mu2Dir p Aa * Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)) := by
        have hexp2 : Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) ≤
            Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_right (by nlinarith)
            (div_pos hp.alpha1_pos hp.alpha2_pos).le
        exact mul_le_mul hμ2_le hexp2 (Real.exp_pos _).le (hμ2_b_pos.trans_le hμ2_le).le
      simp only [mu2Dir_def] at hdiv_lt hsub_le
      linarith
    have hQ_le : Qfun p (mu1Dir p Ab) ≤ Qfun p (mu1Dir p Aa) :=
      (strictMonoOn_Qfun hp).monotoneOn ((z0_pos hp).trans (z0_lt_mu1Dir hp hAb)).le
        ((z0_pos hp).trans (z0_lt_mu1Dir hp hAa)).le hle
    rw [← Qfun_mu1Dir_eq_Vcomp hp hAa, ← Qfun_mu1Dir_eq_Vcomp hp hAb] at hV_lt
    linarith
  have hμ2_lt : mu2Dir p Aa < mu2Dir p Ab := by
    rw [mu2Dir_def, mu2Dir_def]
    exact strictMonoOn_xi2Of hp (z0_lt_mu1Dir hp hAa).le (z0_lt_mu1Dir hp hAb).le hμ1_lt
  have hratio_expr : ∀ A : ℝ, p.B < A →
      (A - p.B) / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) =
      (p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1))) *
        Real.exp ((mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
        (Qfun p (mu1Dir p A) +
          mu2Dir p A * Real.exp ((mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha2))) := by
    intro A hA
    have hQ := Qfun_mu1Dir_eq_Vcomp hp hA
    rw [Vcomp_def, Vfun_def] at hQ
    have hμ₂ := mu2Dir_pos hp hA
    have herf : erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
      (erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
    have hr : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos
        (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))).ne'
    have hexp_inv :
        Real.exp ((mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
        Real.exp (-(mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) = 1 := by
      rw [← Real.exp_add,
        show (mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2) +
          -(mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2) = 0 by ring,
        Real.exp_zero]
    simp only [mu2Dir_def] at hQ hexp_inv ⊢
    calc (A - p.B) / erf (xi2Of p (mu1Dir p A) * Real.sqrt (p.alpha1 / p.alpha3))
        = (p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1))) *
            Real.exp ((xi2Of p (mu1Dir p A)) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
            ((A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
              (Real.exp (-(xi2Of p (mu1Dir p A)) ^ 2 *
                (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
                erf (xi2Of p (mu1Dir p A) * Real.sqrt (p.alpha1 / p.alpha3)))) := by
          have hmul : Real.exp ((xi2Of p (mu1Dir p A)) ^ 2 *
                (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
              Real.exp (-(xi2Of p (mu1Dir p A)) ^ 2 *
                (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) = 1 := hexp_inv
          calc (A - p.B) / erf (xi2Of p (mu1Dir p A) * Real.sqrt (p.alpha1 / p.alpha3))
              = (A - p.B) / erf (xi2Of p (mu1Dir p A) * Real.sqrt (p.alpha1 / p.alpha3)) * 1 :=
                (mul_one _).symm
            _ = (A - p.B) / erf (xi2Of p (mu1Dir p A) * Real.sqrt (p.alpha1 / p.alpha3)) *
                  (Real.exp ((xi2Of p (mu1Dir p A)) ^ 2 *
                    (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
                  Real.exp (-(xi2Of p (mu1Dir p A)) ^ 2 *
                    (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2))) := by rw [hmul]
            _ = _ := by field_simp [hp.l2_pos.ne', hr, herf]
      _ = _ := by rw [hQ]; ring
  have hq_lt : (Aa - p.B) / erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3)) <
      (Ab - p.B) / erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3)) := by
    rw [hratio_expr Aa hAa, hratio_expr Ab hAb]
    have hμ2_a := mu2Dir_pos hp hAa
    have hμ2_b := mu2Dir_pos hp hAb
    have hQ_lt : Qfun p (mu1Dir p Aa) < Qfun p (mu1Dir p Ab) :=
      strictMonoOn_Qfun hp ((z0_pos hp).trans (z0_lt_mu1Dir hp hAa)).le
        ((z0_pos hp).trans (z0_lt_mu1Dir hp hAb)).le hμ1_lt
    have hexp2_lt : mu2Dir p Aa * Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)) <
        mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) := by
      have hexp : Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)) <
          Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) := by
        rw [Real.exp_lt_exp]
        exact mul_lt_mul_of_pos_right (by nlinarith) (div_pos hp.alpha1_pos hp.alpha2_pos)
      exact mul_lt_mul'' hμ2_lt hexp hμ2_a.le (Real.exp_pos _).le
    have hsum_lt :
        Qfun p (mu1Dir p Aa) + mu2Dir p Aa * Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)) <
        Qfun p (mu1Dir p Ab) + mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) :=
      add_lt_add hQ_lt hexp2_lt
    have hexp1_le :
        Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) ≤
        Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
      rw [Real.exp_le_exp]
      have hsq : (mu2Dir p Aa) ^ 2 ≤ (mu2Dir p Ab) ^ 2 := by nlinarith
      have hdiff : 0 ≤ p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2 :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left hp.alpha1_pos.le hp.alpha3_pos
          hp.alpha3_le_alpha2)
      nlinarith
    have hc_pos : 0 < p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
      have hl2 := hp.l2_pos
      have hr := Real.sqrt_pos.mpr (div_pos
        (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
      positivity
    have hfac_a_pos : 0 < p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
        Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) :=
      mul_pos hc_pos (Real.exp_pos _)
    have hsum_b_pos : 0 < Qfun p (mu1Dir p Ab) +
        mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)) := by
      have := mul_pos hμ2_b (Real.exp_pos ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2)))
      linarith [Qfun_pos_of_nonneg hp ((z0_pos hp).trans (z0_lt_mu1Dir hp hAb)).le]
    calc p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
          Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
          (Qfun p (mu1Dir p Aa) +
            mu2Dir p Aa * Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha2)))
        < p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            Real.exp ((mu2Dir p Aa) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
            (Qfun p (mu1Dir p Ab) +
              mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2))) :=
          mul_lt_mul_of_pos_left hsum_lt hfac_a_pos
      _ ≤ p.l2 / Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) *
            (Qfun p (mu1Dir p Ab) +
              mu2Dir p Ab * Real.exp ((mu2Dir p Ab) ^ 2 * (p.alpha1 / p.alpha2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1_le hc_pos.le) hsum_b_pos.le
  rw [dirichletToNeumannQ0_def, dirichletToNeumannQ0_def]
  have hc : 0 < p.k3 / Real.sqrt (Real.pi * p.alpha3) :=
    div_pos hp.k3_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos))
  exact mul_lt_mul_of_pos_left hq_lt hc

end Papers.arxiv_2502_05545

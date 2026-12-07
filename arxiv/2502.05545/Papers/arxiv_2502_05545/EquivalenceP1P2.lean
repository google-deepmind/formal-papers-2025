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
# Equivalence Between Convective (P1) and Dirichlet (P2) Problems

This module formalizes Section 3.1 of `BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`),
establishing the exact parameter correspondence and solution coincidence between the three-phase
Stefan problem with a convective boundary condition (P1) and with a Dirichlet temperature boundary
condition (P2), together with the resulting interface bounds and monotonicity properties.

## Main declarations

- `Papers.arxiv_2502_05545.convectiveBoundaryTemp`: fixed-face temperature $A(h_0, A_\infty)$
  induced by (P1) (Eq. (3.2) / (3.5)).
- `Papers.arxiv_2502_05545.dirichletToConvectiveH0`: heat transfer coefficient $h_0(A, A_\infty)$
  induced by (P2) (Eq. (3.4)).
- `Papers.arxiv_2502_05545.convective_eq_dirichlet`: Theorem 3.1(a), showing
  that $A(h_0, A_\infty) > B$ holds automatically for $A_\infty > B$ and $h_0 > h_2$ and that the
  (P2) solution with temperature $A(h_0, A_\infty)$ coincides with the (P1) solution.
- `Papers.arxiv_2502_05545.dirichlet_eq_convective`: Theorem 3.1(b), showing that when
  $A_\infty > A > B$ and Eq. (3.3) ($h_0(A, A_\infty) > h_2$) holds, the (P1) solution with
  $h_0(A, A_\infty)$ coincides with the (P2) solution.
- `Papers.arxiv_2502_05545.erf_mu2_lt_of_Ainf`: Corollary 3.2, upper bound on
  $\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3})$ parameterized by $A_\infty > A$.
- `Papers.arxiv_2502_05545.strictAntiOn_dirichletMu2Bound`,
  `Papers.arxiv_2502_05545.tendsto_dirichletMu2Bound_atTop`,
  `Papers.arxiv_2502_05545.erf_mu2_lt_limit`,
  `Papers.arxiv_2502_05545.erf_mu2_physical_bound`: Remarks 3.3 and 3.4.
- `Papers.arxiv_2502_05545.strictMonoOn_dirichletToConvectiveH0`,
  `Papers.arxiv_2502_05545.convectiveBoundaryTemp_mem_Ioo`,
  `Papers.arxiv_2502_05545.strictMonoOn_convectiveBoundaryTemp`: Remark 3.5, Corollary 3.6, and
  Corollary 3.7.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

private theorem solutionsCoincideOn_symm_p12 {Φ₃ Φ₂ Φ₁ Φ₃' Φ₂' Φ₁' : ℝ → ℝ → ℝ}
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

/-! ### Parameter mappings between (P1) and (P2) -/

/-- Fixed-face temperature $A(h_0, A_\infty) = v_3(0, t)$ induced by the convective problem (P1)
(`BoNaSeTa`, Eqs. (3.2) and (3.5)). -/
def convectiveBoundaryTemp (p : StefanParams) (h₀ Ainf : ℝ) : ℝ :=
  (p.B * p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
    Ainf * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) /
  (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
    erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)))

theorem convectiveBoundaryTemp_def (p : StefanParams) (h₀ Ainf : ℝ) :
    convectiveBoundaryTemp p h₀ Ainf =
      (p.B * p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        Ainf * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) /
      (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

/-- Convective heat transfer coefficient $h_0(A, A_\infty)$ induced by the Dirichlet problem (P2)
for ambient temperature $A_\infty > A$ (`BoNaSeTa`, Eq. (3.4)). -/
def dirichletToConvectiveH0 (p : StefanParams) (A Ainf : ℝ) : ℝ :=
  p.k3 / Real.sqrt (p.alpha3 * Real.pi) * ((A - p.B) / (Ainf - A)) *
    (1 / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))

theorem dirichletToConvectiveH0_def (p : StefanParams) (A Ainf : ℝ) :
    dirichletToConvectiveH0 p A Ainf =
      p.k3 / Real.sqrt (p.alpha3 * Real.pi) * ((A - p.B) / (Ainf - A)) *
        (1 / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by rfl

theorem convectiveV3_zero_eq (p : StefanParams) (h₀ Ainf t : ℝ) :
    convectiveV3 p h₀ Ainf 0 t = convectiveBoundaryTemp p h₀ Ainf := by
  rw [convectiveV3_def, convectiveBoundaryTemp_def, zero_div, erf_zero, mul_zero, sub_zero]

/-- Identity Eq. (3.6): $A(h_0, A_\infty) - B$ in terms of $\xi_2$. -/
theorem convectiveBoundaryTemp_sub_B {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    convectiveBoundaryTemp p h₀ Ainf - p.B =
      (Ainf - p.B) * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) /
        (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
  have hh_pos : 0 < h₀ := (h2_pos hp hA).trans hh
  have hξ₂ : 0 < xi2Conv p h₀ Ainf := xi2Conv_pos hp hA hh
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  set d := c0 + erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))
  have hd : 0 < d := add_pos_of_pos_of_nonneg hc0 (erf_nonneg (by positivity))
  rw [convectiveBoundaryTemp_def, div_sub' hd.ne']
  congr 1
  dsimp [d, c0]
  ring

theorem Ainf_sub_convectiveBoundaryTemp {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    Ainf - convectiveBoundaryTemp p h₀ Ainf =
      (Ainf - p.B) * (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))) /
        (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
  have hh_pos : 0 < h₀ := (h2_pos hp hA).trans hh
  have hξ₂ : 0 < xi2Conv p h₀ Ainf := xi2Conv_pos hp hA hh
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  set d := c0 + erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))
  have hd : 0 < d := add_pos_of_pos_of_nonneg hc0 (erf_nonneg (by positivity))
  rw [convectiveBoundaryTemp_def, sub_div' hd.ne']
  congr 1
  dsimp [d, c0]
  ring

/-- Corollary 3.6: when $A_\infty > B$ and $h_0 > h_2$, the induced Dirichlet
boundary temperature satisfies $B < A(h_0, A_\infty) < A_\infty$. -/
theorem convectiveBoundaryTemp_mem_Ioo {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    convectiveBoundaryTemp p h₀ Ainf ∈ Ioo p.B Ainf := by
  have hh_pos : 0 < h₀ := (h2_pos hp hA).trans hh
  have hξ₂ : 0 < xi2Conv p h₀ Ainf := xi2Conv_pos hp hA hh
  have hc0 : 0 < p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) :=
    div_pos hp.k3_pos (mul_pos hh_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  have herf : 0 < erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hξ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hd : 0 < p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
      erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) := add_pos hc0 herf
  have hAB : 0 < Ainf - p.B := sub_pos.mpr hA
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
  · rw [convectiveBoundaryTemp_sub_B hp hA hh]
    positivity
  · rw [Ainf_sub_convectiveBoundaryTemp hp hA hh]
    positivity

/-- Equivalence between Eq. (3.3) and $h_2(p, A_\infty) < h_0(A, A_\infty)$. -/
theorem h2_lt_dirichletToConvectiveH0_iff {p : StefanParams} (hp : IsThreePhaseParams p)
    {A Ainf : ℝ} :
    h2 p Ainf < dirichletToConvectiveH0 p A Ainf ↔
      (p.B - p.C) / (Ainf - p.B) * Real.sqrt (p.k2 * p.c2 / (p.k3 * p.c3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (A - p.B) / ((Ainf - A) * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by
  rw [h2_def, dirichletToConvectiveH0_def]
  have hc : 0 < p.k3 / Real.sqrt (p.alpha3 * Real.pi) :=
    div_pos hp.k3_pos (Real.sqrt_pos.mpr (mul_pos hp.alpha3_pos Real.pi_pos))
  have hrad : p.k3 / Real.sqrt (p.alpha3 * Real.pi) *
      Real.sqrt (p.k2 * p.c2 / (p.k3 * p.c3)) =
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) := by
    conv_lhs => rw [← Real.sqrt_sq hp.k3_pos.le]
    rw [← Real.sqrt_div (sq_nonneg p.k3),
      ← Real.sqrt_mul (div_nonneg (sq_nonneg p.k3) (mul_pos hp.alpha3_pos Real.pi_pos).le)]
    congr 1
    rw [Real.sqrt_sq hp.k3_pos.le]
    field_simp [hp.k3_pos.ne', hp.c3_pos.ne', hp.alpha3_pos.ne', Real.pi_pos.ne']
  have hlhs : (p.B - p.C) / (Ainf - p.B) *
      Real.sqrt (p.k2 * p.k3 * p.c2 / (Real.pi * p.c3 * p.alpha3)) /
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) =
      (p.k3 / Real.sqrt (p.alpha3 * Real.pi)) *
      ((p.B - p.C) / (Ainf - p.B) * Real.sqrt (p.k2 * p.c2 / (p.k3 * p.c3)) *
        (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))) := by
    rw [← hrad]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hrhs : p.k3 / Real.sqrt (p.alpha3 * Real.pi) * ((A - p.B) / (Ainf - A)) *
      (1 / erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) =
      (p.k3 / Real.sqrt (p.alpha3 * Real.pi)) *
      ((A - p.B) / ((Ainf - A) * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlhs, hrhs, mul_lt_mul_iff_right₀ hc]

/-! ### Theorem 3.1: Equivalence between (P1) and (P2) -/

/-- Theorem 3.1(a) (`BoNaSeTa`): for $A_\infty > B$ and $h_0 > h_2$, the
boundary temperature $A = A(h_0, A_\infty)$ given by Eq. (3.2) automatically satisfies Eq. (3.1)
($A > B$), and the unique similarity solution to (P2) with data $A$ coincides with the solution
to (P1) with data $(h_0, A_\infty)$. -/
theorem convective_eq_dirichlet {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    let A := convectiveBoundaryTemp p h₀ Ainf
    p.B < A ∧
      SolutionsCoincideOn (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A)
        (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf) (convectiveV1 p h₀ Ainf)
        (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) := by
  intro A
  have hA_gt : p.B < A := (convectiveBoundaryTemp_mem_Ioo hp hA hh).1
  refine ⟨hA_gt, ?_⟩
  obtain ⟨⟨hbase, _, hsim⟩, _⟩ := convective_exists_and_unique hp hA hh
  obtain ⟨_, huniq⟩ := dirichlet_exists_and_unique hp hA_gt
  have hdir : HasDirichletBC A (convectiveV3 p h₀ Ainf) :=
    fun t _ ↦ convectiveV3_zero_eq p h₀ Ainf t
  exact solutionsCoincideOn_symm_p12
    (huniq (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf) (convectiveV1 p h₀ Ainf)
      (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) ⟨hbase, hdir, hsim⟩)

/-- Theorem 3.1(b) (`BoNaSeTa`): for $A_\infty > A > B$ satisfying Eq. (3.3), the unique
similarity solution to (P1) with $h_0 = h_0(A, A_\infty)$ given by
Eq. (3.4) coincides with the solution to (P2) with data $A$. -/
theorem dirichlet_eq_convective {p : StefanParams} (hp : IsThreePhaseParams p)
    {A Ainf : ℝ} (hA : p.B < A) (hAinf : A < Ainf)
    (hcond : (p.B - p.C) / (Ainf - p.B) * Real.sqrt (p.k2 * p.c2 / (p.k3 * p.c3)) *
      (1 / erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) <
      (A - p.B) / ((Ainf - A) * erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)))) :
    let h₀ := dirichletToConvectiveH0 p A Ainf
    h2 p Ainf < h₀ ∧
      SolutionsCoincideOn (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf) (convectiveV1 p h₀ Ainf)
        (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf)
        (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A) := by
  intro h₀
  have hh0 : h2 p Ainf < h₀ := (h2_lt_dirichletToConvectiveH0_iff hp).mpr hcond
  refine ⟨hh0, ?_⟩
  obtain ⟨⟨hbase, _, hsim⟩, _⟩ := dirichlet_exists_and_unique hp hA
  obtain ⟨_, huniq⟩ := convective_exists_and_unique hp (hA.trans hAinf) hh0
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
  have hconv : HasConvectiveBC p h₀ Ainf (dirichletU3 p A) := by
    intro t ht
    rw [hu3_eq, show (fun z ↦ phase3SimTemp p A B₃ z t) =
      fun z ↦ A + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) from
      funext fun z ↦ phase3SimTemp_def p A B₃ z t]
    refine ⟨B₃ / Real.sqrt (Real.pi * p.alpha3 * t) *
        Real.exp (-((0 : ℝ) ^ 2 / (4 * p.alpha3 * t))),
      (hasDerivAt_erf_similarity hp.alpha3_pos ht 0).hasDerivWithinAt, ?_⟩
    rw [phase3SimTemp_def, zero_div, erf_zero, mul_zero, add_zero, zero_pow two_ne_zero, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    have hr : Real.sqrt (Real.pi * p.alpha3 * t) = Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha3_pos).le t
    have hcomm : Real.sqrt (p.alpha3 * Real.pi) = Real.sqrt (Real.pi * p.alpha3) := by
      rw [mul_comm]
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hAsub : A - Ainf = -(Ainf - A) := by ring
    rw [hr, hAsub]
    dsimp [h₀, B₃]
    rw [dirichletToConvectiveH0_def, hcomm]
    field_simp [ha3, ht0, herf, (sub_pos.mpr hAinf).ne']
  exact solutionsCoincideOn_symm_p12
    (huniq (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
      (dirichletR2 p A) (dirichletR1 p A) ⟨hbase, hconv, hsim⟩)

/-! ### Corollaries 3.2, 3.6, 3.7 and Remarks 3.3, 3.4, 3.5 -/

/-- Upper bound function on $\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3})$ parameterized by
$A_\infty > A$ (`BoNaSeTa`, Eq. (3.10)). -/
def dirichletMu2Bound (p : StefanParams) (A Ainf : ℝ) : ℝ :=
  Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
    ((Ainf - p.B) / (Ainf - A)) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))

theorem dirichletMu2Bound_def (p : StefanParams) (A Ainf : ℝ) :
    dirichletMu2Bound p A Ainf =
      Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
        ((Ainf - p.B) / (Ainf - A)) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by rfl

/-- Remark 3.3: the limiting bound
$\sqrt{\frac{k_3 c_3}{k_2 c_2}} \frac{A - B}{B - C}\,\mathrm{erf}(z_0\sqrt{\alpha_1/\alpha_2})$
holds for $\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3})$ for every $A > B$. -/
theorem erf_mu2_lt_limit {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) <
      Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
  have hz0 : z0 p < mu1Dir p A := z0_lt_mu1Dir hp hA
  have hμ₂ : 0 < mu2Dir p A := mu2Dir_pos hp hA
  have hQ_lt : Qfun p (z0 p) < Vcomp p A (mu1Dir p A) := by
    rw [← Qfun_mu1Dir_eq_Vcomp hp hA]
    exact strictMonoOn_Qfun hp (z0_pos hp).le ((z0_pos hp).trans hz0).le hz0
  rw [Vcomp_def, ← mu2Dir_def p A] at hQ_lt
  have hV_lt : Vfun p A (mu2Dir p A) <
      (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
        erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) := by
    rw [Vfun_def]
    have hcoeff : 0 < (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) := by
      have hAB := sub_pos.mpr hA; have hl2 := hp.l2_pos
      have hrad := Real.sqrt_pos.mpr (div_pos
        (mul_pos (mul_pos hp.c1_pos hp.c3_pos) hp.k3_pos) (mul_pos Real.pi_pos hp.k1_pos))
      positivity
    have herf : 0 < erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) :=
      erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
    have hterm : 0 < (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
        (Real.exp (-(mu2Dir p A) ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
          erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))) := by positivity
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
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le herf.le) hcoeff.le
    rw [mul_one_div] at hmul
    linarith
  have hQ0_lt : Qfun p (z0 p) <
      (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
        erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) := hQ_lt.trans hV_lt
  rw [Qfun_z0_eq hp] at hQ0_lt
  have herf_z0 : 0 < erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) :=
    erf_pos (mul_pos (z0_pos hp) (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
  have herf_μ2 : 0 < erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  rw [div_lt_div_iff₀ herf_z0 herf_μ2] at hQ0_lt
  have hrad : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) * Real.sqrt Real.pi =
      Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (mul_nonneg hp.c1_pos.le hp.c3_pos.le)
      hp.k3_pos.le) (mul_pos Real.pi_pos hp.k1_pos).le),
      ← Real.sqrt_mul (div_nonneg (mul_nonneg hp.k3_pos.le hp.c3_pos.le)
      (mul_pos hp.k2_pos hp.c2_pos).le)]
    congr 1
    field_simp [hp.k1_pos.ne', hp.k2_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c2_pos.ne',
      hp.c3_pos.ne', Real.pi_pos.ne']
  have hpos_factor : 0 < (p.B - p.C) / (p.l2 * Real.sqrt Real.pi) *
      Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1) := by
    have hBC := sub_pos.mpr hp.C_lt_B; have hl2 := hp.l2_pos
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    have hrad2 := Real.sqrt_pos.mpr (div_pos
      (mul_pos (mul_pos hp.k2_pos hp.c2_pos) hp.c1_pos) hp.k1_pos)
    positivity
  rw [← lt_div_iff₀' hpos_factor] at hQ0_lt
  have hsimp : (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) /
      ((p.B - p.C) / (p.l2 * Real.sqrt Real.pi) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) =
      Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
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
        = (A - p.B) * (Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) * Real.sqrt Real.pi) *
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) /
            ((p.B - p.C) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) := by
          field_simp [hl2, hpi, hBC, hr2]
      _ = (A - p.B) *
            (Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) *
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) /
            ((p.B - p.C) * Real.sqrt (p.k2 * p.c2 * p.c1 / p.k1)) := by
          rw [hrad]
      _ = Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
            erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
          field_simp [hBC, hr2]
  rwa [hsimp] at hQ0_lt

/-- Corollary 3.2 (`BoNaSeTa`, Eq. (3.10)): upper bound on
$\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3})$ for all $A_\infty > A > B$. -/
theorem erf_mu2_lt_of_Ainf {p : StefanParams} (hp : IsThreePhaseParams p)
    {A Ainf : ℝ} (hA : p.B < A) (hAinf : A < Ainf) :
    erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) < dirichletMu2Bound p A Ainf := by
  have hlim := erf_mu2_lt_limit hp hA
  have hratio : 1 < (Ainf - p.B) / (Ainf - A) := by
    rw [one_lt_div (sub_pos.mpr hAinf)]; linarith
  have hpos : 0 < Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
    have hr := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k3_pos hp.c3_pos)
      (mul_pos hp.k2_pos hp.c2_pos))
    have hAB := sub_pos.mpr hA; have hBC := sub_pos.mpr hp.C_lt_B
    have herf := erf_pos (mul_pos (z0_pos hp)
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
    positivity
  rw [dirichletMu2Bound_def]
  calc erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3))
      < Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := hlim
    _ < (Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
          erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))) * ((Ainf - p.B) / (Ainf - A)) :=
        lt_mul_of_one_lt_right hpos hratio
    _ = Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
          ((Ainf - p.B) / (Ainf - A)) * erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by ring

/-- Remark 3.3: $A_\infty \mapsto \mathrm{dirichletMu2Bound}\ p\ A\ A_\infty$ is strictly decreasing
on $(A, \infty)$. -/
theorem strictAntiOn_dirichletMu2Bound {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    StrictAntiOn (dirichletMu2Bound p A) (Ioi A) := by
  intro x hx y hy hxy
  have hpos : 0 < Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
      erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)) := by
    have hr := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k3_pos hp.c3_pos)
      (mul_pos hp.k2_pos hp.c2_pos))
    have hAB := sub_pos.mpr hA; have hBC := sub_pos.mpr hp.C_lt_B
    have herf := erf_pos (mul_pos (z0_pos hp)
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)))
    positivity
  have hratio : (y - p.B) / (y - A) < (x - p.B) / (x - A) := by
    have hxA : x - A ≠ 0 := (sub_pos.mpr hx).ne'
    have hyA : y - A ≠ 0 := (sub_pos.mpr hy).ne'
    have hid1 : (x - p.B) / (x - A) = 1 + (A - p.B) / (x - A) := by field_simp [hxA]; ring
    have hid2 : (y - p.B) / (y - A) = 1 + (A - p.B) / (y - A) := by field_simp [hyA]; ring
    rw [hid1, hid2]
    linarith [div_lt_div_of_pos_left (sub_pos.mpr hA) (sub_pos.mpr hx) (sub_lt_sub_right hxy A)]
  rw [dirichletMu2Bound_def, dirichletMu2Bound_def]
  have hmul := mul_lt_mul_of_pos_left hratio hpos
  linarith

/-- Remark 3.3: asymptotic limit of Eq. (3.10) as $A_\infty \to +\infty$. -/
theorem tendsto_dirichletMu2Bound_atTop (p : StefanParams) (A : ℝ) :
    Tendsto (dirichletMu2Bound p A) atTop
      (𝓝 (Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
        erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2)))) := by
  set C0 := Real.sqrt (p.k3 * p.c3 / (p.k2 * p.c2)) * ((A - p.B) / (p.B - p.C)) *
    erf (z0 p * Real.sqrt (p.alpha1 / p.alpha2))
  have hsub : Tendsto (fun Ainf ↦ Ainf - A) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-A) tendsto_id
  have hinv : Tendsto (fun Ainf ↦ (A - p.B) / (Ainf - A)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  have hratio : Tendsto (fun Ainf ↦ (Ainf - p.B) / (Ainf - A)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun Ainf ↦ 1 + (A - p.B) / (Ainf - A)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop A] with Ainf hAinf
    have hne : Ainf - A ≠ 0 := (sub_pos.mpr hAinf).ne'
    field_simp [hne]
    ring
  have hprod := (tendsto_const_nhds (x := C0)).mul hratio
  rw [mul_one] at hprod
  refine hprod.congr fun Ainf ↦ ?_
  rw [dirichletMu2Bound_def]
  dsimp [C0]
  ring

/-- Remark 3.4: under Eq. (3.12), the bound of Corollary 3.2 is strictly
below $1$ and bounds $\mathrm{erf}(\mu_2\sqrt{\alpha_1/\alpha_3}) < \mathrm{bound} < 1$. -/
theorem erf_mu2_physical_bound {p : StefanParams} (hp : IsThreePhaseParams p)
    {A Ainf : ℝ} (hA : p.B < A) (hAinf : A < Ainf) (hphys : dirichletMu2Bound p A Ainf < 1) :
    erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) < dirichletMu2Bound p A Ainf ∧
      dirichletMu2Bound p A Ainf < 1 :=
  ⟨erf_mu2_lt_of_Ainf hp hA hAinf, hphys⟩

/-- Corollary 3.7: for fixed $A_\infty > B$, the induced Dirichlet temperature
$h_0 \mapsto A(h_0, A_\infty)$ is strictly increasing on $(h_2, \infty)$. -/
theorem strictMonoOn_convectiveBoundaryTemp {p : StefanParams} (hp : IsThreePhaseParams p)
    {Ainf : ℝ} (hA : p.B < Ainf) :
    StrictMonoOn (fun h₀ ↦ convectiveBoundaryTemp p h₀ Ainf) (Ioi (h2 p Ainf)) := by
  intro ha ha_mem hb hb_mem hab
  have ha_pos : 0 < ha := (h2_pos hp hA).trans ha_mem
  have hb_pos : 0 < hb := (h2_pos hp hA).trans hb_mem
  have hz0_a : z0 p < xi1Conv p ha Ainf := z0_lt_xi1Conv hp hA ha_mem
  have hz0_b : z0 p < xi1Conv p hb Ainf := z0_lt_xi1Conv hp hA hb_mem
  have hξ1_lt : xi1Conv p ha Ainf < xi1Conv p hb Ainf := by
    by_contra hle
    push Not at hle
    have hξ2_le : xi2Conv p hb Ainf ≤ xi2Conv p ha Ainf := by
      rw [xi2Conv_def, xi2Conv_def]
      exact (strictMonoOn_xi2Of hp).monotoneOn hz0_b.le hz0_a.le hle
    have hξ2_b_pos : 0 < xi2Conv p hb Ainf := xi2Conv_pos hp hA hb_mem
    have hξ2_a_pos : 0 < xi2Conv p ha Ainf := xi2Conv_pos hp hA ha_mem
    have hquot_lt : Real.exp (-(xi2Conv p ha Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
          (p.k3 / (ha * Real.sqrt (Real.pi * p.alpha3)) +
            erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3))) <
        Real.exp (-(xi2Conv p hb Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
          (p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) +
            erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
      have hden_lt : p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) <
          p.k3 / (ha * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) := by
        have h1 : p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) <
            p.k3 / (ha * Real.sqrt (Real.pi * p.alpha3)) :=
          div_lt_div_of_pos_left hp.k3_pos
            (mul_pos ha_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
            (mul_lt_mul_of_pos_right hab (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
        have h2 : erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≤
            erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
          strictMono_erf.monotone
            (mul_le_mul_of_nonneg_right hξ2_le (Real.sqrt_nonneg _))
        linarith
      have hden_pos : 0 < p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) := by
        have := erf_pos
          (mul_pos hξ2_b_pos (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
        have := hp.k3_pos; have := Real.pi_pos; have := hp.alpha3_pos
        positivity
      have hexp_le :
          Real.exp (-(xi2Conv p ha Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) ≤
          Real.exp (-(xi2Conv p hb Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) := by
        rw [Real.exp_le_exp]
        have hsq : (xi2Conv p hb Ainf) ^ 2 ≤ (xi2Conv p ha Ainf) ^ 2 := by nlinarith
        have hdiff : 0 ≤ 1 / p.alpha3 - 1 / p.alpha2 :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hp.alpha3_pos hp.alpha3_le_alpha2)
        have hprod_le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq hp.alpha1_pos.le) hdiff
        linarith
      calc Real.exp (-(xi2Conv p ha Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
            (p.k3 / (ha * Real.sqrt (Real.pi * p.alpha3)) +
              erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)))
          < Real.exp (-(xi2Conv p ha Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
              (p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) +
                erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3))) :=
            div_lt_div_of_pos_left (Real.exp_pos _) hden_pos hden_lt
        _ ≤ Real.exp (-(xi2Conv p hb Ainf) ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) /
              (p.k3 / (hb * Real.sqrt (Real.pi * p.alpha3)) +
                erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3))) :=
            div_le_div_of_nonneg_right hexp_le hden_pos.le
    have hU_lt : Ufun p ha Ainf (xi1Conv p ha Ainf) < Ufun p hb Ainf (xi1Conv p hb Ainf) := by
      rw [Ufun_def, Ufun_def, Tfun_def, Tfun_def]
      have hc : 0 < p.ste2 / (Real.sqrt Real.pi * p.c2) * ((Ainf - p.B) / (p.B - p.C)) *
          Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) := by
        have h1 := hp.ste2_pos; have h2 := Real.sqrt_pos.mpr Real.pi_pos; have h3 := hp.c2_pos
        have h4 := sub_pos.mpr hA; have h5 := sub_pos.mpr hp.C_lt_B
        have h6 := Real.sqrt_pos.mpr (div_pos
          (mul_pos (mul_pos hp.k3_pos hp.c1_pos) hp.c3_pos) hp.k1_pos)
        positivity
      have hexp : xi2Conv p hb Ainf * Real.exp ((xi2Conv p hb Ainf) ^ 2 * (p.alpha1 / p.alpha2)) ≤
          xi2Conv p ha Ainf * Real.exp ((xi2Conv p ha Ainf) ^ 2 * (p.alpha1 / p.alpha2)) := by
        have h2 : Real.exp ((xi2Conv p hb Ainf) ^ 2 * (p.alpha1 / p.alpha2)) ≤
            Real.exp ((xi2Conv p ha Ainf) ^ 2 * (p.alpha1 / p.alpha2)) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_right (by nlinarith)
            (div_pos hp.alpha1_pos hp.alpha2_pos).le
        exact mul_le_mul hξ2_le h2 (Real.exp_pos _).le hξ2_a_pos.le
      have hmul := mul_lt_mul_of_pos_left hquot_lt hc
      simp only [xi2Conv_def] at hmul hexp ⊢
      linarith
    have hQ_le : Qfun p (xi1Conv p hb Ainf) ≤ Qfun p (xi1Conv p ha Ainf) :=
      (strictMonoOn_Qfun hp).monotoneOn ((z0_pos hp).trans hz0_b).le
        ((z0_pos hp).trans hz0_a).le hle
    rw [← Qfun_xi1Conv_eq_Ufun hp hA ha_mem, ← Qfun_xi1Conv_eq_Ufun hp hA hb_mem] at hU_lt
    linarith
  have hξ2_lt : xi2Conv p ha Ainf < xi2Conv p hb Ainf := by
    rw [xi2Conv_def, xi2Conv_def]
    exact strictMonoOn_xi2Of hp hz0_a.le hz0_b.le hξ1_lt
  have herf_a : 0 < erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    erf_pos (mul_pos (xi2Conv_pos hp hA ha_mem)
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have herf_lt : erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) <
      erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    strictMono_erf (mul_lt_mul_of_pos_right hξ2_lt
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
  have hprod_lt : ha * erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) <
      hb * erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    mul_lt_mul'' hab herf_lt ha_pos.le herf_a.le
  have hprod_a_pos : 0 < ha * erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    mul_pos ha_pos herf_a
  have hprod_b_pos : 0 < hb * erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3)) :=
    hprod_a_pos.trans hprod_lt
  have hrewrite : ∀ h₀ : ℝ, 0 < h₀ →
      0 < erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) →
      convectiveBoundaryTemp p h₀ Ainf = p.B + (Ainf - p.B) /
        (1 + p.k3 / Real.sqrt (Real.pi * p.alpha3) /
          (h₀ * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)))) := by
    intro h₀ hh0 herf0
    rw [convectiveBoundaryTemp_def]
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have hden1 : p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
        erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 := by
      have := hp.k3_pos; positivity
    have hden2 : 1 + p.k3 / Real.sqrt (Real.pi * p.alpha3) /
        (h₀ * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) ≠ 0 := by
      have := hp.k3_pos; positivity
    rw [← sub_eq_iff_eq_add']
    have hsub : (p.B * p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
          Ainf * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) /
        (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) - p.B =
        (Ainf - p.B) * erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) /
        (p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3)) +
          erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
      rw [div_sub' hden1]
      congr 1
      ring
    rw [hsub]
    field_simp [hh0.ne', ha3, herf0.ne', hden1, hden2]
    ring
  dsimp only
  rw [hrewrite ha ha_pos herf_a, hrewrite hb hb_pos (herf_a.trans herf_lt)]
  have hc : 0 < p.k3 / Real.sqrt (Real.pi * p.alpha3) :=
    div_pos hp.k3_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos))
  have hden_lt : 1 + p.k3 / Real.sqrt (Real.pi * p.alpha3) /
      (hb * erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3))) <
      1 + p.k3 / Real.sqrt (Real.pi * p.alpha3) /
      (ha * erf (xi2Conv p ha Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
    linarith [div_lt_div_of_pos_left hc hprod_a_pos hprod_lt]
  have hden_b_pos : 0 < 1 + p.k3 / Real.sqrt (Real.pi * p.alpha3) /
      (hb * erf (xi2Conv p hb Ainf * Real.sqrt (p.alpha1 / p.alpha3))) := by
    have := hp.k3_pos; positivity
  linarith [div_lt_div_of_pos_left (sub_pos.mpr hA) hden_b_pos hden_lt]

/-- Remark 3.5: for any $A_\infty$, the induced convective coefficient
$A \mapsto h_0(A, A_\infty)$ is strictly increasing on $(B, A_\infty)$. -/
theorem strictMonoOn_dirichletToConvectiveH0 {p : StefanParams} (hp : IsThreePhaseParams p)
    (Ainf : ℝ) :
    StrictMonoOn (fun A ↦ dirichletToConvectiveH0 p A Ainf) (Ioo p.B Ainf) := by
  intro Aa ha Ab hb hab
  have hAa : p.B < Aa := ha.1
  have hAb : p.B < Ab := hb.1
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
    have hQ_a_pos : 0 < Qfun p (mu1Dir p Aa) :=
      Qfun_pos_of_nonneg hp ((z0_pos hp).trans (z0_lt_mu1Dir hp hAa)).le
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
  dsimp only
  rw [dirichletToConvectiveH0_def, dirichletToConvectiveH0_def]
  have hc : 0 < p.k3 / Real.sqrt (p.alpha3 * Real.pi) :=
    div_pos hp.k3_pos (Real.sqrt_pos.mpr (mul_pos hp.alpha3_pos Real.pi_pos))
  have hqa_pos : 0 < (Aa - p.B) / erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3)) := by
    have hAB := sub_pos.mpr hAa
    have herf := erf_pos (mul_pos (mu2Dir_pos hp hAa)
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))
    positivity
  have hinv_lt : (Ainf - Aa)⁻¹ < (Ainf - Ab)⁻¹ :=
    inv_strictAnti₀ (sub_pos.mpr hb.2) (sub_lt_sub_left hab Ainf)
  have h1 : p.k3 / Real.sqrt (p.alpha3 * Real.pi) * ((Aa - p.B) / (Ainf - Aa)) *
      (1 / erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3))) =
      (p.k3 / Real.sqrt (p.alpha3 * Real.pi)) *
      ((Aa - p.B) / erf (mu2Dir p Aa * Real.sqrt (p.alpha1 / p.alpha3))) * (Ainf - Aa)⁻¹ := by ring
  have h2 : p.k3 / Real.sqrt (p.alpha3 * Real.pi) * ((Ab - p.B) / (Ainf - Ab)) *
      (1 / erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3))) =
      (p.k3 / Real.sqrt (p.alpha3 * Real.pi)) *
      ((Ab - p.B) / erf (mu2Dir p Ab * Real.sqrt (p.alpha1 / p.alpha3))) * (Ainf - Ab)⁻¹ := by ring
  rw [h1, h2]
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left hq_lt hc) hinv_lt
    (mul_nonneg hc.le hqa_pos.le) (inv_nonneg.mpr (sub_pos.mpr ha.2).le)

end Papers.arxiv_2502_05545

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

public import Papers.arxiv_2502_05545.SimilarityReduction

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence and Uniqueness of Similarity Solutions for (P1), (P2), and (P3)

This module proves that the explicit similarity profiles constructed in
`Papers.arxiv_2502_05545.Roots` solve the classical three-phase melting Stefan PDE system with
convective (Robin), Dirichlet, or Neumann boundary conditions at $x = 0$, and are unique among all
similarity-type solutions satisfying the problem.

## Main declarations

- `Papers.arxiv_2502_05545.convective_exists_and_unique`: existence and similarity uniqueness for
  the convective problem (P1) when $h_0 > h_2$.
- `Papers.arxiv_2502_05545.dirichlet_exists_and_unique`: existence and similarity uniqueness for
  the Dirichlet problem (P2) when $A > B$.
- `Papers.arxiv_2502_05545.neumann_exists_and_unique`: existence and similarity uniqueness for the
  Neumann problem (P3) when $q_0 > q_2$.

## Source correspondence

`BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`), Section 2:
- Theorem 2.1: `convective_exists_and_unique`.
- Theorem 2.4: `dirichlet_exists_and_unique`.
- Theorem 2.6: `neumann_exists_and_unique`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

private lemma phase2SimTemp_eq_linear (p : StefanParams) {ξ₂ ξ₁ : ℝ} (hord : ξ₂ < ξ₁)
    (hp : IsThreePhaseParams p) (x t : ℝ) :
    let D₂ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    let B₂ := -(p.B - p.C) / D₂
    let A₂ := p.B - B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    phase2SimTemp p ξ₂ ξ₁ x t = A₂ + B₂ * erf (x / (2 * Real.sqrt (p.alpha2 * t))) := by
  intro D₂ B₂ A₂
  have hD₂ : D₂ ≠ 0 :=
    (sub_pos.mpr (strictMono_erf (mul_lt_mul_of_pos_right hord
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos))))).ne'
  rw [phase2SimTemp_def]
  set E₁ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2))
  set E₂ := erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
  set Ex := erf (x / (2 * Real.sqrt (p.alpha2 * t)))
  have hmul : (E₁ - E₂) * (p.C + (p.B - p.C) * (E₁ - Ex) / (E₁ - E₂)) =
      (E₁ - E₂) * ((p.B - (-(p.B - p.C) / (E₁ - E₂)) * E₂) +
        (-(p.B - p.C) / (E₁ - E₂)) * Ex) := by
    field_simp [show E₁ - E₂ ≠ 0 from hD₂]; ring
  exact mul_left_cancel₀ hD₂ hmul

/-! ### Theorem 2.1: Existence and uniqueness for convective boundary condition (P1) -/

/-- Existence and similarity uniqueness for the three-phase Stefan problem with a convective
boundary condition at $x = 0$ when $h_0 > h_2$ (`BoNaSeTa`, Theorem 2.1). -/
theorem convective_exists_and_unique {p : StefanParams} (hp : IsThreePhaseParams p)
    {h₀ Ainf : ℝ} (hA : p.B < Ainf) (hh : h2 p Ainf < h₀) :
    (IsThreePhaseStefanBase p (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf)
        (convectiveV1 p h₀ Ainf) (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) ∧
      HasConvectiveBC p h₀ Ainf (convectiveV3 p h₀ Ainf) ∧
      IsSimilarityAnsatz p (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf)
        (convectiveV1 p h₀ Ainf) (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf)) ∧
    (∀ Φ₃ Φ₂ Φ₁ y₂ y₁,
      IsThreePhaseStefanBase p Φ₃ Φ₂ Φ₁ y₂ y₁ ∧
      HasConvectiveBC p h₀ Ainf Φ₃ ∧
      IsSimilarityAnsatz p Φ₃ Φ₂ Φ₁ y₂ y₁ →
      SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf)
        (convectiveV1 p h₀ Ainf) (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf)) := by
  have hh_pos : 0 < h₀ := (h2_pos hp hA).trans hh
  set ξ₁ := xi1Conv p h₀ Ainf
  set ξ₂ := xi2Conv p h₀ Ainf
  have hz0 : z0 p < ξ₁ := z0_lt_xi1Conv hp hA hh
  have hξ₂ : 0 < ξ₂ := xi2Conv_pos hp hA hh
  have hord : ξ₂ < ξ₁ := xi2Conv_lt_xi1Conv hp hA hh
  set c0 := p.k3 / (h₀ * Real.sqrt (Real.pi * p.alpha3))
  have hc0 : 0 < c0 :=
    div_pos hp.k3_pos (mul_pos hh_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)))
  set d := c0 + erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))
  have hd : 0 < d := add_pos_of_pos_of_nonneg hc0 (erf_nonneg (by positivity))
  set A₃ := (p.B * c0 + Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))) / d
  set B₃ := -(Ainf - p.B) / d
  have hv3_eq : convectiveV3 p h₀ Ainf = phase3SimTemp p A₃ B₃ := by
    ext x t
    rw [convectiveV3_def, phase3SimTemp_def]
    dsimp [A₃, B₃, d, c0, ξ₂]
    ring
  have hB3 : A₃ + B₃ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B := by
    dsimp [A₃, B₃]
    have hnum : p.B * c0 + Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) +
        -(Ainf - p.B) * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B * d := by
      dsimp [d]; ring
    calc (p.B * c0 + Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))) / d +
          -(Ainf - p.B) / d * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))
        = (p.B * c0 + Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) +
            -(Ainf - p.B) * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3))) / d := by ring
      _ = (p.B * d) / d := by rw [hnum]
      _ = p.B := mul_div_cancel_right₀ p.B hd.ne'
  have hSt2 :
      p.k2 * ((-(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (ξ₂ * Real.sqrt p.alpha1) := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃) hz0
    dsimp only at hiff
    have hiff' :
        p.k2 * ((-(p.B - p.C) /
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
          Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) =
        p.delta2 * (ξ₂ * Real.sqrt p.alpha1) ↔
        Qfun p ξ₁ = Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
          (-ξ₂ + ((-B₃) * p.k3 /
            (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1))) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
      rw [← xi2Conv_def p h₀ Ainf] at hiff
      exact hiff
    rw [hiff']
    have hQ := Qfun_xi1Conv_eq_Ufun hp hA hh
    rw [Ufun_def, Tfun_def, ← xi2Conv_def p h₀ Ainf] at hQ
    have hcoef : (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
          Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) / d := by
      dsimp [B₃]
      rw [StefanParams.ste2_def]
      have hrt : Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) *
          Real.sqrt (p.rho * p.k1 / p.c1) = p.k3 * Real.sqrt Real.pi := by
        have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
        rw [← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos
          have hc3 := hp.c3_pos; have hk1 := hp.k1_pos
          positivity), ← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos
          have hc3 := hp.c3_pos; have hk1 := hp.k1_pos
          have hpi := Real.pi_pos; have ha3 := hp.alpha3_pos
          positivity), hk3, ← Real.sqrt_mul (sq_nonneg p.k3)]
        congr 1
        rw [StefanParams.alpha3_def]
        field_simp [hp.k1_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c3_pos.ne', hp.rho_pos.ne']
        exact hk3.symm
      have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
      have hc2 : p.c2 ≠ 0 := hp.c2_pos.ne'
      have hBC : p.B - p.C ≠ 0 := (sub_pos.mpr hp.C_lt_B).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrk : Real.sqrt (p.rho * p.k1 / p.c1) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos)).ne'
      have hd_ne : d ≠ 0 := hd.ne'
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hl2 ha3) hrk) hd_ne]
      calc -(-(Ainf - p.B) / d) * p.k3 * d
          = (Ainf - p.B) * (p.k3 * Real.sqrt Real.pi) / Real.sqrt Real.pi := by
            field_simp [hd_ne, hpi]
        _ = (Ainf - p.B) *
              (Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) *
                Real.sqrt (p.rho * p.k1 / p.c1)) / Real.sqrt Real.pi := by rw [hrt]
        _ = p.c2 * (p.B - p.C) / p.l2 / (Real.sqrt Real.pi * p.c2) * ((Ainf - p.B) / (p.B - p.C)) *
              Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
              (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by
            field_simp [hl2, hc2, hBC, hpi]
    rw [hcoef]
    have hprod : Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
        Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-ξ₂ ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Qfun p ξ₁
        = (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
            Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
            (Real.exp (-ξ₂ ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) / d) -
            ξ₂ * Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) := hQ
      _ = Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (-ξ₂ + (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
              Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) / d *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
          rw [← hprod]; ring
  have hbase : IsThreePhaseStefanBase p (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf)
      (convectiveV1 p h₀ Ainf) (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) := by
    have hv2_eq : convectiveV2 p h₀ Ainf = phase2SimTemp p (xi2Of p ξ₁) ξ₁ := by
      ext x t; rw [convectiveV2_def, xi2Conv_def]
    have hv1_eq : convectiveV1 p h₀ Ainf = phase1SimTemp p ξ₁ := by
      ext x t; rw [convectiveV1_def]
    have hw2_eq : convectiveW2 p h₀ Ainf = freeBoundary p (xi2Of p ξ₁) := by
      ext t; rw [convectiveW2_def, xi2Conv_def]
    have hw1_eq : convectiveW1 p h₀ Ainf = freeBoundary p ξ₁ := by
      ext t; rw [convectiveW1_def]
    rw [hv3_eq, hv2_eq, hv1_eq, hw2_eq, hw1_eq]
    exact verify_base_similarity hp hz0
      (by rwa [← xi2Conv_def p h₀ Ainf]) (by rwa [← xi2Conv_def p h₀ Ainf])
  have hbc : HasConvectiveBC p h₀ Ainf (convectiveV3 p h₀ Ainf) := by
    intro t ht
    rw [hv3_eq, show (fun z ↦ phase3SimTemp p A₃ B₃ z t) =
      fun z ↦ A₃ + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) from
      funext fun z ↦ phase3SimTemp_def p A₃ B₃ z t]
    refine ⟨B₃ / Real.sqrt (Real.pi * p.alpha3 * t) * Real.exp (-(0 ^ 2 / (4 * p.alpha3 * t))),
      (hasDerivAt_erf_similarity hp.alpha3_pos ht 0).hasDerivWithinAt, ?_⟩
    rw [phase3SimTemp_def, zero_div, erf_zero, mul_zero, add_zero, zero_pow two_ne_zero, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    have hdiff : A₃ - Ainf = -(Ainf - p.B) * c0 / d := by
      dsimp [A₃]
      have hnum : p.B * c0 + Ainf * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) - d * Ainf =
          -(Ainf - p.B) * c0 := by dsimp [d]; ring
      rw [div_sub' hd.ne', hnum]
    rw [hdiff]
    dsimp [B₃, c0]
    have hr : Real.sqrt (Real.pi * p.alpha3 * t) = Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha3_pos).le t
    rw [hr]
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hd.ne', ha3, ht0, hh_pos.ne']
  have hsim : IsSimilarityAnsatz p (convectiveV3 p h₀ Ainf) (convectiveV2 p h₀ Ainf)
      (convectiveV1 p h₀ Ainf) (convectiveW2 p h₀ Ainf) (convectiveW1 p h₀ Ainf) := by
    set D₂ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₂ := -(p.B - p.C) / D₂
    set A₂ := p.B - B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₁ := -(p.C - p.D) / erfc ξ₁
    set A₁ := p.D - B₁
    refine ⟨A₃, B₃, A₂, B₂, A₁, B₁, ξ₂, ξ₁, hξ₂, hord,
      by simp [convectiveW2_def, freeBoundary_def],
      by simp [convectiveW1_def, freeBoundary_def],
      fun t _ ↦ by rw [convectiveW2_def, freeBoundary_def],
      fun t _ ↦ by rw [convectiveW1_def, freeBoundary_def],
      fun t _ x _ ↦ by rw [hv3_eq, phase3SimTemp_def],
      fun t _ x _ ↦ by rw [convectiveV2_def]; exact phase2SimTemp_eq_linear p hord hp x t,
      fun t _ x _ ↦ ?_⟩
    rw [convectiveV1_def, phase1SimTemp_def, erfc_def (x / (2 * Real.sqrt (p.alpha1 * t)))]
    dsimp [A₁, B₁, ξ₁]; field_simp [(erfc_pos (xi1Conv p h₀ Ainf)).ne']; ring
  refine ⟨⟨hbase, hbc, hsim⟩, ?_⟩
  rintro Φ₃ Φ₂ Φ₁ y₂ y₁ ⟨hbase', hbc', hsim'⟩
  obtain ⟨A₃', B₃', ξ₁', hz0', hy_eq, hΦ3_eq, hΦ2_eq, hΦ1_eq, hB3', hSt2'⟩ :=
    similarity_params_from_base hp hbase' hsim'
  set ξ₂' := xi2Of p ξ₁'
  have hξ₂' : 0 < ξ₂' := xi2Of_pos hp hz0'
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hy2_pos : 0 < y₂ 1 := by
    rw [(hy_eq 1 h1pos.le).1, freeBoundary_def]
    exact mul_pos (mul_pos two_pos hξ₂') (Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos h1pos))
  have hconv_eq : p.k3 * (B₃' / Real.sqrt (Real.pi * p.alpha3)) = h₀ * (A₃' - Ainf) := by
    obtain ⟨d₀, hd0, hrel⟩ := hbc' 1 h1pos
    have hd0' : HasDerivWithinAt (fun z ↦ Φ₃ z 1)
        (B₃' / Real.sqrt (Real.pi * p.alpha3 * 1) *
          Real.exp (-((0 : ℝ) ^ 2 / (4 * p.alpha3 * 1)))) (Ici 0) 0 := by
      refine ((hasDerivAt_erf_similarity hp.alpha3_pos h1pos
        0).hasDerivWithinAt).congr_of_eventuallyEq
        ?_ ((hΦ3_eq 1 h1pos 0 ⟨le_rfl, hy2_pos.le⟩).trans
          (phase3SimTemp_def p A₃' B₃' 0 1))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hy2_pos), self_mem_nhdsWithin]
        with z hz1 hz2
      exact (hΦ3_eq 1 h1pos z ⟨hz2, hz1.le⟩).trans (phase3SimTemp_def p A₃' B₃' z 1)
    have hd0_val := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd0 hd0'
    rw [hd0_val, hΦ3_eq 1 h1pos 0 ⟨le_rfl, hy2_pos.le⟩, phase3SimTemp_def, zero_div, erf_zero,
      mul_zero, add_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one,
      mul_one, Real.sqrt_one, div_one] at hrel
    exact hrel
  set d' := c0 + erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3))
  have hd' : 0 < d' := add_pos_of_pos_of_nonneg hc0 (erf_nonneg (by positivity))
  have hB3'_val : B₃' = -(Ainf - p.B) / d' := by
    have hA3_sub : A₃' - Ainf =
        (p.B - Ainf) - B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
      linarith
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have hlin : B₃' * d' = -(Ainf - p.B) := by
      calc B₃' * d'
          = B₃' * c0 + B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by dsimp [d']; ring
        _ = (p.k3 * (B₃' / Real.sqrt (Real.pi * p.alpha3))) / h₀ +
              B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
            dsimp [c0]; field_simp [ha3, hh_pos.ne']
        _ = (h₀ * (A₃' - Ainf)) / h₀ + B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
            rw [hconv_eq]
        _ = (A₃' - Ainf) + B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
            rw [mul_div_cancel_left₀ _ hh_pos.ne']
        _ = -(Ainf - p.B) := by linarith
    exact (eq_div_iff hd'.ne').mpr hlin
  have hQ' : Qfun p ξ₁' = Ufun p h₀ Ainf ξ₁' := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃') hz0'
    dsimp only at hiff
    rw [hiff] at hSt2'
    rw [Ufun_def, Tfun_def]
    have hcoef : (-B₃') * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        (p.ste2 / (Real.sqrt Real.pi * p.c2)) * ((Ainf - p.B) / (p.B - p.C)) *
          Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) / d' := by
      rw [hB3'_val, StefanParams.ste2_def]
      have hrt : Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) *
          Real.sqrt (p.rho * p.k1 / p.c1) = p.k3 * Real.sqrt Real.pi := by
        have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
        rw [← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos
          have hc3 := hp.c3_pos; have hk1 := hp.k1_pos
          positivity), ← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos
          have hc3 := hp.c3_pos; have hk1 := hp.k1_pos
          have hpi := Real.pi_pos; have ha3 := hp.alpha3_pos
          positivity), hk3, ← Real.sqrt_mul (sq_nonneg p.k3)]
        congr 1
        rw [StefanParams.alpha3_def]
        field_simp [hp.k1_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c3_pos.ne', hp.rho_pos.ne']
        exact hk3.symm
      have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
      have hc2 : p.c2 ≠ 0 := hp.c2_pos.ne'
      have hBC : p.B - p.C ≠ 0 := (sub_pos.mpr hp.C_lt_B).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrk : Real.sqrt (p.rho * p.k1 / p.c1) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos)).ne'
      have hd'_ne : d' ≠ 0 := hd'.ne'
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hl2 ha3) hrk) hd'_ne]
      calc -(-(Ainf - p.B) / d') * p.k3 * d'
          = (Ainf - p.B) * (p.k3 * Real.sqrt Real.pi) / Real.sqrt Real.pi := by
            field_simp [hd'_ne, hpi]
        _ = (Ainf - p.B) *
              (Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) * Real.sqrt (Real.pi * p.alpha3) *
                Real.sqrt (p.rho * p.k1 / p.c1)) / Real.sqrt Real.pi := by rw [hrt]
        _ = p.c2 * (p.B - p.C) / p.l2 / (Real.sqrt Real.pi * p.c2) * ((Ainf - p.B) / (p.B - p.C)) *
              Real.sqrt (p.k3 * p.c1 * p.c3 / p.k1) *
              (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by
            field_simp [hl2, hc2, hBC, hpi]
    have hprod : Real.exp (ξ₂' ^ 2 * (p.alpha1 / p.alpha2)) *
        Real.exp (-ξ₂' ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-ξ₂' ^ 2 * p.alpha1 * (1 / p.alpha3 - 1 / p.alpha2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hSt2', hcoef]
    dsimp [d', ξ₂']
    rw [← hprod]; ring
  have hξ1_eq : ξ₁' = ξ₁ := xi1Conv_unique hp hA hh hz0' hQ'
  have hξ2_eq : ξ₂' = ξ₂ := (congrArg (xi2Of p) hξ1_eq).trans (xi2Conv_def p h₀ Ainf).symm
  have hA3'_val : A₃' = A₃ := by
    have hB3_sub : A₃' = p.B - B₃' * erf (ξ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by linarith
    have hd0 : c0 + erf (xi2Conv p h₀ Ainf * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 := hd.ne'
    rw [hB3_sub, hB3'_val]
    dsimp [A₃, d, d']
    rw [hξ2_eq]
    dsimp [ξ₂]
    field_simp [hd0]
    ring
  have hB3'_eq_B3 : B₃' = B₃ := by
    rw [hB3'_val]
    dsimp [B₃, d, d']
    rw [hξ2_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(hy_eq t ht).1, (hy_eq t ht).2, convectiveW2_def, convectiveW1_def, hξ2_eq, hξ1_eq]
    exact ⟨rfl, rfl⟩
  · intro t ht x hx
    rw [hΦ3_eq t ht x hx, hv3_eq, hA3'_val, hB3'_eq_B3]
  · intro t ht x hx
    rw [hΦ2_eq t ht x hx, convectiveV2_def, hξ2_eq, hξ1_eq]
  · intro t ht x hx
    rw [hΦ1_eq t ht x hx, convectiveV1_def, hξ1_eq]

/-! ### Theorem 2.4: Existence and uniqueness for Dirichlet boundary condition (P2) -/

/-- Existence and similarity uniqueness for the three-phase Stefan problem with a Dirichlet
boundary condition at $x = 0$ when $A > B$ (`BoNaSeTa`, Theorem 2.4). -/
theorem dirichlet_exists_and_unique {p : StefanParams} (hp : IsThreePhaseParams p)
    {A : ℝ} (hA : p.B < A) :
    (IsThreePhaseStefanBase p (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A) ∧
      HasDirichletBC A (dirichletU3 p A) ∧
      IsSimilarityAnsatz p (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
        (dirichletR2 p A) (dirichletR1 p A)) ∧
    (∀ Φ₃ Φ₂ Φ₁ y₂ y₁,
      IsThreePhaseStefanBase p Φ₃ Φ₂ Φ₁ y₂ y₁ ∧
      HasDirichletBC A Φ₃ ∧
      IsSimilarityAnsatz p Φ₃ Φ₂ Φ₁ y₂ y₁ →
      SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ (dirichletU3 p A) (dirichletU2 p A)
        (dirichletU1 p A) (dirichletR2 p A) (dirichletR1 p A)) := by
  set μ₁ := mu1Dir p A
  set μ₂ := mu2Dir p A
  have hz0 : z0 p < μ₁ := z0_lt_mu1Dir hp hA
  have hμ₂ : 0 < μ₂ := mu2Dir_pos hp hA
  have hord : μ₂ < μ₁ := mu2Dir_lt_mu1Dir hp hA
  have herf : erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (erf_pos (mul_pos hμ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
  set B₃ := -(A - p.B) / erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3))
  have hu3_eq : dirichletU3 p A = phase3SimTemp p A B₃ := by
    ext x t
    rw [dirichletU3_def, phase3SimTemp_def]
    have herf0 : erf (mu2Dir p A * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 := herf
    dsimp [B₃, μ₂]
    field_simp [herf0]
    ring
  have hB3 : A + B₃ * erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B := by
    dsimp [B₃]; rw [div_mul_cancel₀ _ herf]; ring
  have hSt2 :
      p.k2 * ((-(p.B - p.C) /
        (erf (μ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (μ₂ * Real.sqrt p.alpha1) := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃) hz0
    dsimp only at hiff
    have hiff' :
        p.k2 * ((-(p.B - p.C) /
          (erf (μ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
          Real.sqrt (Real.pi * p.alpha2) * Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3))) =
        p.delta2 * (μ₂ * Real.sqrt p.alpha1) ↔
        Qfun p μ₁ = Real.exp (μ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
          (-μ₂ + ((-B₃) * p.k3 /
            (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1))) *
            Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
      rw [← mu2Dir_def p A] at hiff
      exact hiff
    rw [hiff']
    have hQ := Qfun_mu1Dir_eq_Vcomp hp hA
    rw [Vcomp_def, Vfun_def, ← mu2Dir_def p A] at hQ
    have hcoef : (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
          erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3)) := by
      dsimp [B₃]
      have hrt : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
          Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1) = p.k3 := by
        have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
        rw [← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos; have hc3 := hp.c3_pos
          have hk1 := hp.k1_pos; have hpi := Real.pi_pos
          positivity), ← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos; have hc3 := hp.c3_pos
          have hk1 := hp.k1_pos; have hpi := Real.pi_pos; have ha3 := hp.alpha3_pos
          positivity), hk3]
        congr 1
        rw [StefanParams.alpha3_def]
        field_simp [hp.k1_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c3_pos.ne',
          hp.rho_pos.ne', Real.pi_pos.ne']
        exact hk3.symm
      have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrk : Real.sqrt (p.rho * p.k1 / p.c1) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos)).ne'
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hl2 ha3) hrk) herf]
      calc -(-(A - p.B) / erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3))) * p.k3 *
            erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3))
          = (A - p.B) * p.k3 := by field_simp [herf]
        _ = (A - p.B) *
              (Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
                Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by rw [hrt]
        _ = (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
              (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by
            field_simp [hl2]
    rw [hcoef]
    have hprod : Real.exp (μ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
        Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Qfun p μ₁
        = (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
            (Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) /
              erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3))) -
            μ₂ * Real.exp (μ₂ ^ 2 * (p.alpha1 / p.alpha2)) := hQ
      _ = Real.exp (μ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (-μ₂ + (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
              erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha3)) *
              Real.exp (-μ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
          rw [← hprod]; ring
  have hbase : IsThreePhaseStefanBase p (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
      (dirichletR2 p A) (dirichletR1 p A) := by
    have hu2_eq : dirichletU2 p A = phase2SimTemp p (xi2Of p μ₁) μ₁ := by
      ext x t; rw [dirichletU2_def, mu2Dir_def]
    have hu1_eq : dirichletU1 p A = phase1SimTemp p μ₁ := by
      ext x t; rw [dirichletU1_def]
    have hr2_eq : dirichletR2 p A = freeBoundary p (xi2Of p μ₁) := by
      ext t; rw [dirichletR2_def, mu2Dir_def]
    have hr1_eq : dirichletR1 p A = freeBoundary p μ₁ := by
      ext t; rw [dirichletR1_def]
    rw [hu3_eq, hu2_eq, hu1_eq, hr2_eq, hr1_eq]
    exact verify_base_similarity hp hz0
      (by rwa [← mu2Dir_def p A]) (by rwa [← mu2Dir_def p A])
  have hbc : HasDirichletBC A (dirichletU3 p A) := by
    intro t _
    rw [hu3_eq, phase3SimTemp_def, zero_div, erf_zero, mul_zero, add_zero]
  have hsim : IsSimilarityAnsatz p (dirichletU3 p A) (dirichletU2 p A) (dirichletU1 p A)
      (dirichletR2 p A) (dirichletR1 p A) := by
    set D₂ := erf (μ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₂ := -(p.B - p.C) / D₂
    set A₂ := p.B - B₂ * erf (μ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₁ := -(p.C - p.D) / erfc μ₁
    set A₁ := p.D - B₁
    refine ⟨A, B₃, A₂, B₂, A₁, B₁, μ₂, μ₁, hμ₂, hord,
      by simp [dirichletR2_def, freeBoundary_def],
      by simp [dirichletR1_def, freeBoundary_def],
      fun t _ ↦ by rw [dirichletR2_def, freeBoundary_def],
      fun t _ ↦ by rw [dirichletR1_def, freeBoundary_def],
      fun t _ x _ ↦ by rw [hu3_eq, phase3SimTemp_def],
      fun t _ x _ ↦ by rw [dirichletU2_def]; exact phase2SimTemp_eq_linear p hord hp x t,
      fun t _ x _ ↦ ?_⟩
    rw [dirichletU1_def, phase1SimTemp_def, erfc_def (x / (2 * Real.sqrt (p.alpha1 * t)))]
    have her1 : erfc (mu1Dir p A) ≠ 0 := (erfc_pos _).ne'
    dsimp [A₁, B₁, μ₁]; field_simp [her1]; ring
  refine ⟨⟨hbase, hbc, hsim⟩, ?_⟩
  rintro Φ₃ Φ₂ Φ₁ y₂ y₁ ⟨hbase', hbc', hsim'⟩
  obtain ⟨A₃', B₃', μ₁', hz0', hy_eq, hΦ3_eq, hΦ2_eq, hΦ1_eq, hB3', hSt2'⟩ :=
    similarity_params_from_base hp hbase' hsim'
  set μ₂' := xi2Of p μ₁'
  have hμ₂' : 0 < μ₂' := xi2Of_pos hp hz0'
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hy2_pos : 0 < y₂ 1 := by
    rw [(hy_eq 1 h1pos.le).1, freeBoundary_def]
    exact mul_pos (mul_pos two_pos hμ₂') (Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos h1pos))
  have hA3'_eq : A₃' = A := by
    have h := hbc' 1 h1pos
    rw [hΦ3_eq 1 h1pos 0 ⟨le_rfl, hy2_pos.le⟩, phase3SimTemp_def, zero_div, erf_zero,
      mul_zero, add_zero] at h
    exact h
  have herf' : erf (μ₂' * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (erf_pos (mul_pos hμ₂' (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
  have hB3'_val : B₃' = -(A - p.B) / erf (μ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
    rw [hA3'_eq] at hB3'
    exact (eq_div_iff herf').mpr (by linarith)
  have hQ' : Qfun p μ₁' = Vcomp p A μ₁' := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃') hz0'
    dsimp only at hiff
    rw [hiff] at hSt2'
    rw [Vcomp_def, Vfun_def]
    have hcoef : (-B₃') * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) /
          erf (μ₂' * Real.sqrt (p.alpha1 / p.alpha3)) := by
      rw [hB3'_val]
      have hrt : Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
          Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1) = p.k3 := by
        have hk3 : p.k3 = Real.sqrt (p.k3 ^ 2) := (Real.sqrt_sq hp.k3_pos.le).symm
        rw [← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos; have hc3 := hp.c3_pos
          have hk1 := hp.k1_pos; have hpi := Real.pi_pos
          positivity), ← Real.sqrt_mul (by
          have hk3' := hp.k3_pos; have hc1 := hp.c1_pos; have hc3 := hp.c3_pos
          have hk1 := hp.k1_pos; have hpi := Real.pi_pos; have ha3 := hp.alpha3_pos
          positivity), hk3]
        congr 1
        rw [StefanParams.alpha3_def]
        field_simp [hp.k1_pos.ne', hp.k3_pos.ne', hp.c1_pos.ne', hp.c3_pos.ne',
          hp.rho_pos.ne', Real.pi_pos.ne']
        exact hk3.symm
      have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrk : Real.sqrt (p.rho * p.k1 / p.c1) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (mul_pos hp.rho_pos hp.k1_pos) hp.c1_pos)).ne'
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hl2 ha3) hrk) herf']
      calc -(-(A - p.B) / erf (μ₂' * Real.sqrt (p.alpha1 / p.alpha3))) * p.k3 *
            erf (μ₂' * Real.sqrt (p.alpha1 / p.alpha3))
          = (A - p.B) * p.k3 := by field_simp [herf']
        _ = (A - p.B) *
              (Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
                Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by rw [hrt]
        _ = (A - p.B) / p.l2 * Real.sqrt (p.c1 * p.c3 * p.k3 / (Real.pi * p.k1)) *
              (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) := by
            field_simp [hl2]
    have hprod : Real.exp (μ₂' ^ 2 * (p.alpha1 / p.alpha2)) *
        Real.exp (-μ₂' ^ 2 * (p.alpha1 / p.alpha3)) =
        Real.exp (-μ₂' ^ 2 * (p.alpha1 / p.alpha3 - p.alpha1 / p.alpha2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hSt2', hcoef]
    dsimp [μ₂']
    rw [← hprod]; ring
  have hμ1_eq : μ₁' = μ₁ := mu1Dir_unique hp hA hz0' hQ'
  have hμ2_eq : μ₂' = μ₂ := (congrArg (xi2Of p) hμ1_eq).trans (mu2Dir_def p A).symm
  have hB3'_eq_B3 : B₃' = B₃ := by
    rw [hB3'_val, hμ2_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(hy_eq t ht).1, (hy_eq t ht).2, dirichletR2_def, dirichletR1_def, hμ2_eq, hμ1_eq]
    exact ⟨rfl, rfl⟩
  · intro t ht x hx
    rw [hΦ3_eq t ht x hx, hu3_eq, hA3'_eq, hB3'_eq_B3]
  · intro t ht x hx
    rw [hΦ2_eq t ht x hx, dirichletU2_def, hμ2_eq, hμ1_eq]
  · intro t ht x hx
    rw [hΦ1_eq t ht x hx, dirichletU1_def, hμ1_eq]

/-! ### Theorem 2.6: Existence and uniqueness for Neumann boundary condition (P3) -/

/-- Existence and similarity uniqueness for the three-phase Stefan problem with a Neumann
heat-flux boundary condition at $x = 0$ when $q_0 > q_2$ (`BoNaSeTa`, Theorem 2.6). -/
theorem neumann_exists_and_unique {p : StefanParams} (hp : IsThreePhaseParams p)
    {q₀ : ℝ} (hq : q2 p < q₀) :
    (IsThreePhaseStefanBase p (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀) ∧
      HasNeumannBC p q₀ (neumannTheta3 p q₀) ∧
      IsSimilarityAnsatz p (neumannTheta3 p q₀) (neumannTheta2 p q₀) (neumannTheta1 p q₀)
        (neumannS2 p q₀) (neumannS1 p q₀)) ∧
    (∀ Φ₃ Φ₂ Φ₁ y₂ y₁,
      IsThreePhaseStefanBase p Φ₃ Φ₂ Φ₁ y₂ y₁ ∧
      HasNeumannBC p q₀ Φ₃ ∧
      IsSimilarityAnsatz p Φ₃ Φ₂ Φ₁ y₂ y₁ →
      SolutionsCoincideOn Φ₃ Φ₂ Φ₁ y₂ y₁ (neumannTheta3 p q₀) (neumannTheta2 p q₀)
        (neumannTheta1 p q₀) (neumannS2 p q₀) (neumannS1 p q₀)) := by
  set lam₁ := lam1Neu p q₀
  set lam₂ := lam2Neu p q₀
  have hz0 : z0 p < lam₁ := z0_lt_lam1Neu hp hq
  have hlam₂ : 0 < lam₂ := lam2Neu_pos hp hq
  have hord : lam₂ < lam₁ := lam2Neu_lt_lam1Neu hp hq
  set A₃ := p.B + q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3 *
    erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha3))
  set B₃ := -(q₀ * Real.sqrt (Real.pi * p.alpha3) / p.k3)
  have hth3_eq : neumannTheta3 p q₀ = phase3SimTemp p A₃ B₃ := by
    ext x t
    rw [neumannTheta3_def, phase3SimTemp_def]
    dsimp [A₃, B₃, lam₂]
    ring
  have hB3 : A₃ + B₃ * erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B := by
    dsimp [A₃, B₃]; ring
  have hSt2 :
      p.k2 * ((-(p.B - p.C) /
        (erf (lam₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-lam₂ ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-lam₂ ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (lam₂ * Real.sqrt p.alpha1) := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃) hz0
    dsimp only at hiff
    have hiff' :
        p.k2 * ((-(p.B - p.C) /
          (erf (lam₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
          Real.sqrt (Real.pi * p.alpha2) * Real.exp (-lam₂ ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-lam₂ ^ 2 * (p.alpha1 / p.alpha3))) =
        p.delta2 * (lam₂ * Real.sqrt p.alpha1) ↔
        Qfun p lam₁ = Real.exp (lam₂ ^ 2 * (p.alpha1 / p.alpha2)) *
          (-lam₂ + ((-B₃) * p.k3 /
            (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1))) *
            Real.exp (-lam₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
      rw [← lam2Neu_def p q₀] at hiff
      exact hiff
    rw [hiff']
    have hQ := Qfun_lam1Neu_eq_Pcomp hp hq
    rw [Pcomp_def, Pfun_def] at hQ
    have hcoef : (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) := by
      dsimp [B₃]
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrt : Real.sqrt (p.c1 / (p.rho * p.k1)) = 1 / Real.sqrt (p.rho * p.k1 / p.c1) := by
        rw [one_div, ← Real.sqrt_inv, inv_div]
      rw [hrt]
      field_simp [hp.k3_pos.ne', hp.l2_pos.ne', ha3]
    rw [hQ, hcoef, ← lam2Neu_def p q₀]
  have hbase : IsThreePhaseStefanBase p (neumannTheta3 p q₀) (neumannTheta2 p q₀)
      (neumannTheta1 p q₀) (neumannS2 p q₀) (neumannS1 p q₀) := by
    have hth2_eq : neumannTheta2 p q₀ = phase2SimTemp p (xi2Of p lam₁) lam₁ := by
      ext x t; rw [neumannTheta2_def, lam2Neu_def]
    have hth1_eq : neumannTheta1 p q₀ = phase1SimTemp p lam₁ := by
      ext x t; rw [neumannTheta1_def]
    have hs2_eq : neumannS2 p q₀ = freeBoundary p (xi2Of p lam₁) := by
      ext t; rw [neumannS2_def, lam2Neu_def]
    have hs1_eq : neumannS1 p q₀ = freeBoundary p lam₁ := by
      ext t; rw [neumannS1_def]
    rw [hth3_eq, hth2_eq, hth1_eq, hs2_eq, hs1_eq]
    exact verify_base_similarity hp hz0
      (by rwa [← lam2Neu_def p q₀]) (by rwa [← lam2Neu_def p q₀])
  have hbc : HasNeumannBC p q₀ (neumannTheta3 p q₀) := by
    intro t ht
    rw [hth3_eq, show (fun z ↦ phase3SimTemp p A₃ B₃ z t) =
      fun z ↦ A₃ + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) from
      funext fun z ↦ phase3SimTemp_def p A₃ B₃ z t]
    refine ⟨B₃ / Real.sqrt (Real.pi * p.alpha3 * t) *
        Real.exp (-((0 : ℝ) ^ 2 / (4 * p.alpha3 * t))),
      (hasDerivAt_erf_similarity hp.alpha3_pos ht 0).hasDerivWithinAt, ?_⟩
    rw [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    dsimp [B₃]
    have hr : Real.sqrt (Real.pi * p.alpha3 * t) = Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha3_pos).le t
    rw [hr]
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hp.k3_pos.ne', ha3, ht0]
  have hsim : IsSimilarityAnsatz p (neumannTheta3 p q₀) (neumannTheta2 p q₀)
      (neumannTheta1 p q₀) (neumannS2 p q₀) (neumannS1 p q₀) := by
    set D₂ := erf (lam₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₂ := -(p.B - p.C) / D₂
    set A₂ := p.B - B₂ * erf (lam₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set B₁ := -(p.C - p.D) / erfc lam₁
    set A₁ := p.D - B₁
    refine ⟨A₃, B₃, A₂, B₂, A₁, B₁, lam₂, lam₁, hlam₂, hord,
      by simp [neumannS2_def, freeBoundary_def],
      by simp [neumannS1_def, freeBoundary_def],
      fun t _ ↦ by rw [neumannS2_def, freeBoundary_def],
      fun t _ ↦ by rw [neumannS1_def, freeBoundary_def],
      fun t _ x _ ↦ by rw [hth3_eq, phase3SimTemp_def],
      fun t _ x _ ↦ by rw [neumannTheta2_def]; exact phase2SimTemp_eq_linear p hord hp x t,
      fun t _ x _ ↦ ?_⟩
    rw [neumannTheta1_def, phase1SimTemp_def, erfc_def (x / (2 * Real.sqrt (p.alpha1 * t)))]
    have her1 : erfc (lam1Neu p q₀) ≠ 0 := (erfc_pos _).ne'
    dsimp [A₁, B₁, lam₁]; field_simp [her1]; ring
  refine ⟨⟨hbase, hbc, hsim⟩, ?_⟩
  rintro Φ₃ Φ₂ Φ₁ y₂ y₁ ⟨hbase', hbc', hsim'⟩
  obtain ⟨A₃', B₃', lam₁', hz0', hy_eq, hΦ3_eq, hΦ2_eq, hΦ1_eq, hB3', hSt2'⟩ :=
    similarity_params_from_base hp hbase' hsim'
  set lam₂' := xi2Of p lam₁'
  have hlam₂' : 0 < lam₂' := xi2Of_pos hp hz0'
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hy2_pos : 0 < y₂ 1 := by
    rw [(hy_eq 1 h1pos.le).1, freeBoundary_def]
    exact mul_pos (mul_pos two_pos hlam₂') (Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos h1pos))
  have hB3'_val : B₃' = B₃ := by
    obtain ⟨d₀, hd0, hrel⟩ := hbc' 1 h1pos
    have hd0' : HasDerivWithinAt (fun z ↦ Φ₃ z 1)
        (B₃' / Real.sqrt (Real.pi * p.alpha3 * 1) *
          Real.exp (-((0 : ℝ) ^ 2 / (4 * p.alpha3 * 1)))) (Ici 0) 0 := by
      refine ((hasDerivAt_erf_similarity hp.alpha3_pos h1pos
        0).hasDerivWithinAt).congr_of_eventuallyEq
        ?_ ((hΦ3_eq 1 h1pos 0 ⟨le_rfl, hy2_pos.le⟩).trans
          (phase3SimTemp_def p A₃' B₃' 0 1))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hy2_pos), self_mem_nhdsWithin]
        with z hz1 hz2
      exact (hΦ3_eq 1 h1pos z ⟨hz2, hz1.le⟩).trans (phase3SimTemp_def p A₃' B₃' z 1)
    have hd0_val := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd0 hd0'
    rw [hd0_val, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one, mul_one,
      Real.sqrt_one, div_one] at hrel
    dsimp [B₃]
    have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    field_simp [hp.k3_pos.ne', ha3] at hrel ⊢
    linarith
  have hQ' : Qfun p lam₁' = Pcomp p q₀ lam₁' := by
    have hiff := stefan2_iff_Qfun hp (B₃ := B₃') hz0'
    dsimp only at hiff
    rw [hiff] at hSt2'
    rw [Pcomp_def, Pfun_def]
    have hcoef : (-B₃') * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
        Real.sqrt (p.rho * p.k1 / p.c1)) =
        q₀ / p.l2 * Real.sqrt (p.c1 / (p.rho * p.k1)) := by
      rw [hB3'_val]
      dsimp [B₃]
      have ha3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
      have hrt : Real.sqrt (p.c1 / (p.rho * p.k1)) = 1 / Real.sqrt (p.rho * p.k1 / p.c1) := by
        rw [one_div, ← Real.sqrt_inv, inv_div]
      rw [hrt]
      field_simp [hp.k3_pos.ne', hp.l2_pos.ne', ha3]
    rw [hSt2', hcoef]
  have hlam1_eq : lam₁' = lam₁ := lam1Neu_unique hp hq hz0' hQ'
  have hlam2_eq : lam₂' = lam₂ := (congrArg (xi2Of p) hlam1_eq).trans (lam2Neu_def p q₀).symm
  have hA3'_val : A₃' = A₃ := by
    rw [hB3'_val, hlam2_eq] at hB3'
    dsimp [A₃, B₃] at hB3' ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(hy_eq t ht).1, (hy_eq t ht).2, neumannS2_def, neumannS1_def, hlam2_eq, hlam1_eq]
    exact ⟨rfl, rfl⟩
  · intro t ht x hx
    rw [hΦ3_eq t ht x hx, hth3_eq, hA3'_val, hB3'_val]
  · intro t ht x hx
    rw [hΦ2_eq t ht x hx, neumannTheta2_def, hlam2_eq, hlam1_eq]
  · intro t ht x hx
    rw [hΦ1_eq t ht x hx, neumannTheta1_def, hlam1_eq]

end Papers.arxiv_2502_05545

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

public import Papers.arxiv_2502_05545.Roots

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Similarity PDE Reduction and Interface Balance Identities

This module reduces the classical three-phase melting Stefan PDE system on similarity-type
profiles to the transcendental root system $(z_0 < \xi_1, \xi_2 = \xi_2(\xi_1))$ and verifies
all interior PDE, interface, initial, far-field, and Stefan conditions.

## Main declarations

- `Papers.arxiv_2502_05545.stefan1_iff_xi2Of`: equivalence of the outer Stefan condition at
  $y_1(t)$ with $z_0 < \xi_1$ and $\xi_2 = \xi_2(\xi_1)$.
- `Papers.arxiv_2502_05545.stefan2_iff_Qfun`: equivalence of the inner Stefan condition at
  $y_2(t)$ with $Q(\xi_1) = \exp(\xi_2^2 \alpha_1/\alpha_2) (-\xi_2 + \dots)$.
- `Papers.arxiv_2502_05545.verify_base_similarity`: verification that similarity profiles
  satisfying the interface and Stefan conditions solve `IsThreePhaseStefanBase`.
- `Papers.arxiv_2502_05545.similarity_params_from_base`: extraction of similarity parameters
  and Stefan balance equations from any solution of `IsThreePhaseStefanBase`.

## Source correspondence

`BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`), Section 2:
- Eqs. (2.16)–(2.33): `stefan1_iff_xi2Of`, `stefan2_iff_Qfun`, `verify_base_similarity`,
  `similarity_params_from_base`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

/-! ### Reduction from the similarity PDE system to $(z_0 < \xi_1, \xi_2 = \xi_2(\xi_1))$ -/

/-- Solve for $B_3$ from the phase-2/3 interface condition $\Phi_3(y_2(t), t) = B$. -/
theorem phase3SimTemp_eq_of_BC {p : StefanParams} (hp : IsThreePhaseParams p)
    {A₃ B₃ ξ₂ : ℝ} (hξ₂ : 0 < ξ₂)
    (hB : A₃ + B₃ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B) :
    B₃ = (p.B - A₃) / erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) := by
  have herf : erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) ≠ 0 :=
    (erf_pos (mul_pos hξ₂ (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha3_pos)))).ne'
  rw [eq_div_iff herf]
  linarith

/-- Determine $(A_2, B_2)$ from the interface conditions at $y_2(t)$ and $y_1(t)$. -/
theorem phase2_coeffs_of_BC {p : StefanParams} (hp : IsThreePhaseParams p)
    {A₂ B₂ ξ₂ ξ₁ : ℝ} (hord : ξ₂ < ξ₁)
    (hB : A₂ + B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) = p.B)
    (hC : A₂ + B₂ * erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) = p.C) :
    B₂ = -(p.B - p.C) /
      (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) ∧
    ∀ x t : ℝ, A₂ + B₂ * erf (x / (2 * Real.sqrt (p.alpha2 * t))) =
      phase2SimTemp p ξ₂ ξ₁ x t := by
  have hr : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  have hden : erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) ≠ 0 :=
    (sub_pos.mpr (strictMono_erf (mul_lt_mul_of_pos_right hord hr))).ne'
  have hB2 : B₂ = -(p.B - p.C) /
      (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) := by
    rw [eq_div_iff hden]
    linarith
  refine ⟨hB2, fun x t ↦ ?_⟩
  rw [phase2SimTemp_def,
    show A₂ = p.B - B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) by linarith, hB2]
  have hmul :
      -(p.B - p.C) / (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) *
        (erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (x / (2 * Real.sqrt (p.alpha2 * t)))) =
      (p.B - p.C) *
        (erf (x / (2 * Real.sqrt (p.alpha2 * t))) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) := by ring
  calc p.B - -(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) *
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) +
      -(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) *
        erf (x / (2 * Real.sqrt (p.alpha2 * t)))
      = p.B + (p.B - p.C) *
          (erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (x / (2 * Real.sqrt (p.alpha2 * t)))) /
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) := by ring
    _ = p.C + (p.B - p.C) *
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (x / (2 * Real.sqrt (p.alpha2 * t)))) /
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) := by
        set E₁ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2))
        set E₂ := erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
        set Ex := erf (x / (2 * Real.sqrt (p.alpha2 * t)))
        have hadd : (E₁ - E₂) * (p.B + (p.B - p.C) * (E₂ - Ex) / (E₁ - E₂)) =
            (E₁ - E₂) * (p.C + (p.B - p.C) * (E₁ - Ex) / (E₁ - E₂)) := by
          rw [mul_add, mul_add, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
          ring
        exact mul_left_cancel₀ hden hadd

/-- Determine $(A_1, B_1)$ from the interface condition at $y_1(t)$ and far-field limit $D$. -/
theorem phase1_coeffs_of_BC {p : StefanParams} (hp : IsThreePhaseParams p)
    {A₁ B₁ ξ₁ : ℝ}
    (hC : A₁ + B₁ * erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha1)) = p.C)
    (hD : A₁ + B₁ = p.D) :
    B₁ = -(p.C - p.D) / erfc ξ₁ ∧
    ∀ x t : ℝ, A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * t))) = phase1SimTemp p ξ₁ x t := by
  have hsq : Real.sqrt (p.alpha1 / p.alpha1) = 1 := by
    rw [div_self hp.alpha1_pos.ne', Real.sqrt_one]
  rw [hsq, mul_one] at hC
  have her : erfc ξ₁ ≠ 0 := (erfc_pos ξ₁).ne'
  have hB1 : B₁ = -(p.C - p.D) / erfc ξ₁ := by
    rw [eq_div_iff her, erfc_def]
    linarith
  refine ⟨hB1, fun x t ↦ ?_⟩
  rw [phase1SimTemp_def, show A₁ = p.D - B₁ by linarith, hB1,
    erfc_def (x / (2 * Real.sqrt (p.alpha1 * t)))]
  field_simp [her]
  ring

/-- Equivalence of the outer Stefan condition (Eq. (2.9)) with $z_0 < \xi_1$ and
$\xi_2 = \xi_2(\xi_1)$. -/
theorem stefan1_iff_xi2Of {p : StefanParams} (hp : IsThreePhaseParams p)
    {ξ₂ ξ₁ : ℝ} (hξ₂ : 0 < ξ₂) (hord : ξ₂ < ξ₁) :
    p.k1 * ((-(p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) * Real.exp (-ξ₁ ^ 2)) -
      p.k2 * ((-(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))) =
      p.delta1 * (ξ₁ * Real.sqrt p.alpha1) ↔
    z0 p < ξ₁ ∧ ξ₂ = xi2Of p ξ₁ := by
  have hξ₁ : 0 < ξ₁ := hξ₂.trans hord
  have hr : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  set D := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
    erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
  have hD : 0 < D := sub_pos.mpr (strictMono_erf (mul_lt_mul_of_pos_right hord hr))
  have hphi : 0 < phi p ξ₁ := phi_pos_of_nonneg hp hξ₁.le
  have hd1 : p.delta1 ≠ 0 := hp.delta1_pos.ne'
  have ha1s : Real.sqrt p.alpha1 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha1_pos).ne'
  have hden_ne : p.delta1 * Real.sqrt p.alpha1 ≠ 0 := mul_ne_zero hd1 ha1s
  have hterm1 : p.k1 * ((p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) *
      Real.exp (-ξ₁ ^ 2) / (p.delta1 * Real.sqrt p.alpha1) =
      p.ste1 / Real.sqrt Real.pi * (Real.exp (-ξ₁ ^ 2) / erfc ξ₁) := by
    rw [StefanParams.ste1_def, StefanParams.delta1_def,
      show Real.sqrt (Real.pi * p.alpha1) = Real.sqrt Real.pi * Real.sqrt p.alpha1 from
        Real.sqrt_mul Real.pi_pos.le p.alpha1]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have her : erfc ξ₁ ≠ 0 := (erfc_pos ξ₁).ne'
    calc p.k1 * ((p.C - p.D) / erfc ξ₁) / (Real.sqrt Real.pi * Real.sqrt p.alpha1) *
          Real.exp (-ξ₁ ^ 2) / (p.rho * p.l1 * Real.sqrt p.alpha1)
        = p.k1 * (p.C - p.D) / (p.rho * p.l1 * p.alpha1) / Real.sqrt Real.pi *
            (Real.exp (-ξ₁ ^ 2) / erfc ξ₁) := by
          field_simp [hsp, her, hp.rho_pos.ne', hp.l1_pos.ne', ha1s]
          rw [Real.sq_sqrt hp.alpha1_pos.le]
          field_simp [hp.alpha1_pos.ne']
      _ = p.c1 * (p.C - p.D) / p.l1 / Real.sqrt Real.pi * (Real.exp (-ξ₁ ^ 2) / erfc ξ₁) := by
          congr 2
          rw [StefanParams.alpha1_def]
          field_simp [hp.rho_pos.ne', hp.l1_pos.ne', hp.c1_pos.ne', hp.k1_pos.ne']
  have hterm2 : p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) *
      Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / (p.delta1 * Real.sqrt p.alpha1) =
      (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
        Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
        Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) := by
    have hrt : p.k2 / (p.rho * p.c2 * Real.sqrt (Real.pi * p.alpha2) * Real.sqrt p.alpha1) =
        Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) / Real.sqrt Real.pi := by
      have hsp : Real.sqrt (Real.pi * p.alpha2) = Real.sqrt Real.pi * Real.sqrt p.alpha2 :=
        Real.sqrt_mul Real.pi_pos.le p.alpha2
      rw [hsp]
      have hratio : p.k2 / (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1) =
          Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
        have hk2 : p.k2 = Real.sqrt (p.k2 ^ 2) := (Real.sqrt_sq hp.k2_pos.le).symm
        have hrc2 : p.rho * p.c2 = Real.sqrt ((p.rho * p.c2) ^ 2) :=
          (Real.sqrt_sq (mul_pos hp.rho_pos hp.c2_pos).le).symm
        calc p.k2 / (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1)
            = Real.sqrt (p.k2 ^ 2) /
                (Real.sqrt ((p.rho * p.c2) ^ 2) * Real.sqrt (p.alpha2 * p.alpha1)) := by
              rw [← hk2, ← hrc2, Real.sqrt_mul hp.alpha2_pos.le]
              ring
          _ = Real.sqrt (p.k2 ^ 2) /
                Real.sqrt (((p.rho * p.c2) ^ 2) * (p.alpha2 * p.alpha1)) := by
              rw [Real.sqrt_mul (sq_nonneg _)]
          _ = Real.sqrt (p.k2 ^ 2 / (((p.rho * p.c2) ^ 2) * (p.alpha2 * p.alpha1))) :=
              (Real.sqrt_div (sq_nonneg _) _).symm
          _ = Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) := by
              congr 1
              rw [StefanParams.alpha1_def, StefanParams.alpha2_def]
              field_simp [hp.rho_pos.ne', hp.c1_pos.ne', hp.c2_pos.ne', hp.k1_pos.ne',
                hp.k2_pos.ne']
      calc p.k2 / (p.rho * p.c2 * (Real.sqrt Real.pi * Real.sqrt p.alpha2) * Real.sqrt p.alpha1)
          = (p.k2 / (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1)) /
              Real.sqrt Real.pi := by ring
        _ = Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) / Real.sqrt Real.pi := by rw [hratio]
    rw [StefanParams.ste2_def, StefanParams.delta1_def]
    calc p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) *
          Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / (p.rho * p.l1 * Real.sqrt p.alpha1)
        = (p.c2 * (p.B - p.C) / p.l2) * (p.l2 / p.l1) *
            (p.k2 / (p.rho * p.c2 * Real.sqrt (Real.pi * p.alpha2) * Real.sqrt p.alpha1)) *
            Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) := by
          field_simp [hp.l1_pos.ne', hp.l2_pos.ne', hp.c2_pos.ne', hp.rho_pos.ne',
            (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha2_pos)).ne', ha1s]
      _ = (p.c2 * (p.B - p.C) / p.l2) * (p.l2 / p.l1) *
            (Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) / Real.sqrt Real.pi) *
            Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) := by rw [hrt]
      _ = (p.c2 * (p.B - p.C) / p.l2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
            Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
            Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) := by ring
  have hbal :
      p.k1 * ((-(p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) * Real.exp (-ξ₁ ^ 2)) -
        p.k2 * ((-(p.B - p.C) / D) / Real.sqrt (Real.pi * p.alpha2) *
          Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))) =
        p.delta1 * (ξ₁ * Real.sqrt p.alpha1) ↔
      erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) = Hfun p ξ₁ := by
    have heq_div : (p.k1 * ((-(p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) *
        Real.exp (-ξ₁ ^ 2)) -
        p.k2 * ((-(p.B - p.C) / D) / Real.sqrt (Real.pi * p.alpha2) *
          Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))) =
        p.delta1 * (ξ₁ * Real.sqrt p.alpha1)) ↔
        (p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) *
          Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / (p.delta1 * Real.sqrt p.alpha1)) / D =
        phi p ξ₁ := by
      set a := p.k1 * ((p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) *
        Real.exp (-ξ₁ ^ 2)
      set b := p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) *
        Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))
      have h1 : p.k1 * ((-(p.C - p.D) / erfc ξ₁) / Real.sqrt (Real.pi * p.alpha1) *
          Real.exp (-ξ₁ ^ 2)) = -a := by ring
      have h2 : p.k2 * ((-(p.B - p.C) / D) / Real.sqrt (Real.pi * p.alpha2) *
          Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))) = -(b / D) := by ring
      have h3 : p.delta1 * (ξ₁ * Real.sqrt p.alpha1) = ξ₁ * (p.delta1 * Real.sqrt p.alpha1) := by
        ring
      have h4 : (b / (p.delta1 * Real.sqrt p.alpha1)) / D =
          (b / D) / (p.delta1 * Real.sqrt p.alpha1) := by ring
      rw [h1, h2, h3, phi_def, ← hterm1, h4]
      constructor
      · intro h
        have h' : b / D = ξ₁ * (p.delta1 * Real.sqrt p.alpha1) + a := by linarith
        rw [h']
        field_simp [hd1, ha1s]
      · intro h
        have h' : b / D = (ξ₁ + a / (p.delta1 * Real.sqrt p.alpha1)) *
            (p.delta1 * Real.sqrt p.alpha1) := (div_eq_iff hden_ne).mp h
        have h'' : b / D = ξ₁ * (p.delta1 * Real.sqrt p.alpha1) + a := by
          calc b / D = (ξ₁ + a / (p.delta1 * Real.sqrt p.alpha1)) *
                (p.delta1 * Real.sqrt p.alpha1) := h'
            _ = ξ₁ * (p.delta1 * Real.sqrt p.alpha1) + a := by field_simp [hd1, ha1s]
        linarith
    rw [heq_div, hterm2, Hfun_def]
    set M := (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
      Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) * Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))
    have hD_eq : D = erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) := by rfl
    rw [hD_eq]
    constructor
    · intro h
      have h1 : M = (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))) * phi p ξ₁ := by
        linarith [(div_eq_iff hD.ne').mp h]
      have h2 : M / phi p ξ₁ = erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) := (div_eq_iff hphi.ne').mpr h1
      have h3 : erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) =
          erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) - M / phi p ξ₁ := by linarith
      rw [h3]
      dsimp [M]
      ring
    · intro h
      have h1 : erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) = M / phi p ξ₁ := by
        have h' : M / phi p ξ₁ =
            (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
              Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
              (Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / phi p ξ₁) := by dsimp [M]; ring
        linarith
      have hm_ne : M ≠ 0 := by
        have hs2 := hp.ste2_pos; have hsp := Real.sqrt_pos.mpr Real.pi_pos
        have hl1 := hp.l1_pos; have hl2 := hp.l2_pos
        have hrt := Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
          (mul_pos hp.k1_pos hp.c2_pos))
        have hex := Real.exp_pos (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))
        dsimp [M]; positivity
      rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hm_ne]
  rw [hbal]
  constructor
  · intro herf
    have hpos : 0 < erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) := erf_pos (mul_pos hξ₂ hr)
    have hz0 : z0 p < ξ₁ := (Hfun_pos_iff hp hξ₁.le).mp (herf ▸ hpos)
    refine ⟨hz0, ?_⟩
    rw [xi2Of_def, ← herf, Real.erfInv_erf]
    have hrt : Real.sqrt (p.alpha2 / p.alpha1) * Real.sqrt (p.alpha1 / p.alpha2) = 1 := by
      rw [← Real.sqrt_mul (div_pos hp.alpha2_pos hp.alpha1_pos).le,
        div_mul_div_cancel₀ hp.alpha1_pos.ne', div_self hp.alpha2_pos.ne', Real.sqrt_one]
    calc ξ₂ = 1 * ξ₂ := (one_mul _).symm
      _ = (Real.sqrt (p.alpha2 / p.alpha1) * Real.sqrt (p.alpha1 / p.alpha2)) * ξ₂ := by rw [hrt]
      _ = Real.sqrt (p.alpha2 / p.alpha1) * (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) := by ring
  · rintro ⟨hz0, rfl⟩
    exact erf_xi2Of hp hz0.le

/-- Reciprocal of $\mathrm{erf}(\xi_1\sqrt{\alpha_1/\alpha_2}) -
\mathrm{erf}(\xi_2\sqrt{\alpha_1/\alpha_2})$ in terms of $Q(\xi_1)$. -/
theorem inv_erf_diff_eq_Qfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {ξ₁ : ℝ} (hz : z0 p < ξ₁) :
    (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)))⁻¹ =
      Qfun p ξ₁ /
        ((p.ste2 / Real.sqrt Real.pi) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))) := by
  have hξ₁ : 0 ≤ ξ₁ := (z0_pos hp).le.trans hz.le
  rw [erf_xi2Of hp hz.le, Hfun_def]
  have hdiff : erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
      (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        (p.ste2 / Real.sqrt Real.pi) * (p.l2 / p.l1) *
          Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
          (Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / phi p ξ₁)) =
      ((p.ste2 / Real.sqrt Real.pi) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))) *
        ((p.l2 / p.l1) * (Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) / phi p ξ₁)) := by ring
  rw [hdiff, mul_inv]
  have hQ : Qfun p ξ₁ =
      (p.l1 / p.l2) * (phi p ξ₁ / Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))) := by
    rw [Qfun_def, show -ξ₁ ^ 2 * (p.alpha1 / p.alpha2) = -(ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) by ring,
      Real.exp_neg, div_inv_eq_mul]
    ring
  rw [hQ]
  have hl1 : p.l1 ≠ 0 := hp.l1_pos.ne'
  have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
  have hphi : phi p ξ₁ ≠ 0 := (phi_pos_of_nonneg hp hξ₁).ne'
  have hex : Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) ≠ 0 := (Real.exp_pos _).ne'
  have hs2 : p.ste2 ≠ 0 := hp.ste2_pos.ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrt : Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos) (mul_pos hp.k1_pos hp.c2_pos))).ne'
  field_simp [hl1, hl2, hphi, hex, hs2, hpi, hrt]

/-- Equivalence of the inner Stefan condition (Eq. (2.8)) with the $Q(\xi_1)$ balance equation. -/
theorem stefan2_iff_Qfun {p : StefanParams} (hp : IsThreePhaseParams p)
    {B₃ ξ₁ : ℝ} (hz : z0 p < ξ₁) :
    let ξ₂ := xi2Of p ξ₁
    p.k2 * ((-(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (ξ₂ * Real.sqrt p.alpha1) ↔
    Qfun p ξ₁ =
      Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
        (-ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
          Real.sqrt (p.rho * p.k1 / p.c1)) *
          Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by
  intro ξ₂
  have hd2 : p.delta2 ≠ 0 := hp.delta2_pos.ne'
  have ha1s : Real.sqrt p.alpha1 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha1_pos).ne'
  have hden_ne : p.delta2 * Real.sqrt p.alpha1 ≠ 0 := mul_ne_zero hd2 ha1s
  have hcoef : p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) /
      (p.delta2 * Real.sqrt p.alpha1) /
      ((p.ste2 / Real.sqrt Real.pi) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))) = 1 := by
    rw [StefanParams.ste2_def, StefanParams.delta2_def,
      show Real.sqrt (Real.pi * p.alpha2) = Real.sqrt Real.pi * Real.sqrt p.alpha2 from
        Real.sqrt_mul Real.pi_pos.le p.alpha2]
    have hrt : Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
        (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1) = p.k2 := by
      have hrc2 : 0 < p.rho * p.c2 := mul_pos hp.rho_pos hp.c2_pos
      calc Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
            (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1)
          = Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
              (Real.sqrt ((p.rho * p.c2) ^ 2) * Real.sqrt (p.alpha2 * p.alpha1)) := by
            rw [Real.sqrt_sq hrc2.le, Real.sqrt_mul hp.alpha2_pos.le]; ring
        _ = Real.sqrt (((p.k2 * p.c1) / (p.k1 * p.c2)) *
              ((p.rho * p.c2) ^ 2 * (p.alpha2 * p.alpha1))) := by
            rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by
              have hk2 := hp.k2_pos; have hc1 := hp.c1_pos
              have hk1 := hp.k1_pos; have hc2 := hp.c2_pos
              positivity)]
        _ = Real.sqrt (p.k2 ^ 2) := by
            congr 1
            rw [StefanParams.alpha1_def, StefanParams.alpha2_def]
            field_simp [hp.k1_pos.ne', hp.k2_pos.ne', hp.c1_pos.ne', hp.c2_pos.ne',
              hp.rho_pos.ne']
        _ = p.k2 := Real.sqrt_sq hp.k2_pos.le
    have hBC : p.B - p.C ≠ 0 := (sub_pos.mpr hp.C_lt_B).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
    have hc2 : p.c2 ≠ 0 := hp.c2_pos.ne'
    have hrho : p.rho ≠ 0 := hp.rho_pos.ne'
    have ha2 : Real.sqrt p.alpha2 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha2_pos).ne'
    have hrt_ne : Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
        (mul_pos hp.k1_pos hp.c2_pos))).ne'
    rw [div_eq_one_iff_eq (by positivity)]
    calc p.k2 * (p.B - p.C) / (Real.sqrt Real.pi * Real.sqrt p.alpha2) /
          (p.rho * p.l2 * Real.sqrt p.alpha1)
        = (Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) *
            (p.rho * p.c2 * Real.sqrt p.alpha2 * Real.sqrt p.alpha1)) * (p.B - p.C) /
            (Real.sqrt Real.pi * Real.sqrt p.alpha2 * (p.rho * p.l2 * Real.sqrt p.alpha1)) := by
          rw [hrt]; ring
      _ = p.c2 * (p.B - p.C) / p.l2 / Real.sqrt Real.pi *
            Real.sqrt (p.k2 * p.c1 / (p.k1 * p.c2)) := by
          field_simp [hpi, ha2, hrho, hl2, ha1s]
  have h1 : p.k2 * ((-(p.B - p.C) /
      (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) - erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
      Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) =
      -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
        (p.delta2 * Real.sqrt p.alpha1)) := by
    have hinv := inv_erf_diff_eq_Qfun hp hz
    have hpa2 : Real.sqrt (Real.pi * p.alpha2) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha2_pos)).ne'
    have hs2 : p.ste2 ≠ 0 := hp.ste2_pos.ne'
    have hrt_ne : Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (mul_pos hp.k2_pos hp.c1_pos)
        (mul_pos hp.k1_pos hp.c2_pos))).ne'
    calc p.k2 * ((-(p.B - p.C) /
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) /
          Real.sqrt (Real.pi * p.alpha2) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)))
        = -((p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2)) *
            (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
              erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))⁻¹ *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) := by ring
      _ = -((p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2)) *
            (Qfun p ξ₁ /
              ((p.ste2 / Real.sqrt Real.pi) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2)))) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) := by rw [hinv]
      _ = -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (p.delta2 * Real.sqrt p.alpha1) *
            (p.k2 * (p.B - p.C) / Real.sqrt (Real.pi * p.alpha2) /
              (p.delta2 * Real.sqrt p.alpha1) /
              ((p.ste2 / Real.sqrt Real.pi) * Real.sqrt ((p.k2 * p.c1) / (p.k1 * p.c2))))) := by
            field_simp [hd2, ha1s, hpa2, hs2, hrt_ne]
      _ = -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (p.delta2 * Real.sqrt p.alpha1)) := by
            rw [hcoef, mul_one]
  have hrt1 : p.rho * Real.sqrt p.alpha1 = Real.sqrt (p.rho * p.k1 / p.c1) := by
    calc p.rho * Real.sqrt p.alpha1
        = Real.sqrt (p.rho ^ 2) * Real.sqrt p.alpha1 := by rw [Real.sqrt_sq hp.rho_pos.le]
      _ = Real.sqrt (p.rho ^ 2 * p.alpha1) := (Real.sqrt_mul (sq_nonneg p.rho) _).symm
      _ = Real.sqrt (p.rho * p.k1 / p.c1) := by
          congr 1
          rw [StefanParams.alpha1_def]
          field_simp [hp.rho_pos.ne', hp.c1_pos.ne']
  have hB3 : p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
      Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) / (p.delta2 * Real.sqrt p.alpha1) =
      B₃ * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) * Real.sqrt (p.rho * p.k1 / p.c1)) *
        Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by
    rw [StefanParams.delta2_def, ← hrt1]
    have hl2 : p.l2 ≠ 0 := hp.l2_pos.ne'
    have hrho : p.rho ≠ 0 := hp.rho_pos.ne'
    have hpa3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
    field_simp [hl2, hrho, ha1s, hpa3]
  have hex_prod : Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
      Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) = 1 := by
    rw [← Real.exp_add,
      show -ξ₂ ^ 2 * (p.alpha1 / p.alpha2) + ξ₂ ^ 2 * (p.alpha1 / p.alpha2) = 0 by ring,
      Real.exp_zero]
  have hpa3 : Real.sqrt (Real.pi * p.alpha3) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp.alpha3_pos)).ne'
  rw [h1]
  constructor
  · intro h
    have hdiv : -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) / (p.delta2 * Real.sqrt p.alpha1) = ξ₂ := by
      have h' := congrArg (· / (p.delta2 * Real.sqrt p.alpha1)) h
      have hl : (-(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (p.delta2 * Real.sqrt p.alpha1)) -
          p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)))) / (p.delta2 * Real.sqrt p.alpha1) =
          -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
          p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) / (p.delta2 * Real.sqrt p.alpha1) := by
        field_simp [hd2, ha1s, hpa3]
      have hr : p.delta2 * (ξ₂ * Real.sqrt p.alpha1) / (p.delta2 * Real.sqrt p.alpha1) = ξ₂ := by
        field_simp [hd2, ha1s]
      linarith
    rw [hB3] at hdiv
    have h2 : Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) =
        -ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
          Real.sqrt (p.rho * p.k1 / p.c1)) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by
      calc Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))
          = -ξ₂ - B₃ * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by linarith
        _ = -ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by ring
    have hmul := congrArg (· * Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) h2
    have hmul' : (Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) *
        Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) = Qfun p ξ₁ := by
      rw [mul_assoc, hex_prod, mul_one]
    rw [hmul'] at hmul
    rw [hmul, mul_comm]
  · intro h
    have hdiv : Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) =
        -ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
          Real.sqrt (p.rho * p.k1 / p.c1)) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by
      rw [h]
      calc Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (-ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))
          = (Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
              Real.exp (ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) *
            (-ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) := by ring
        _ = -ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by rw [hex_prod, one_mul]
    have h2 : -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) / (p.delta2 * Real.sqrt p.alpha1) = ξ₂ := by
      rw [hB3]
      calc -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
            B₃ * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))
          = -(-ξ₂ + (-B₃) * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) -
            B₃ * p.k3 / (p.l2 * Real.sqrt (Real.pi * p.alpha3) *
              Real.sqrt (p.rho * p.k1 / p.c1)) * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)) := by
            rw [hdiv]
        _ = ξ₂ := by ring
    have hmul := congrArg (· * (p.delta2 * Real.sqrt p.alpha1)) h2
    calc -(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2)) *
            (p.delta2 * Real.sqrt p.alpha1)) -
          p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)))
        = (-(Qfun p ξ₁ * Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
            p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3))) /
              (p.delta2 * Real.sqrt p.alpha1)) * (p.delta2 * Real.sqrt p.alpha1) := by
            field_simp [hd2, ha1s, hpa3]
      _ = ξ₂ * (p.delta2 * Real.sqrt p.alpha1) := hmul
      _ = p.delta2 * (ξ₂ * Real.sqrt p.alpha1) := by ring

/-- Time derivative $\dot{y}(t) = \xi \sqrt{\alpha_1 / t}$ of $y(t) = 2\xi\sqrt{\alpha_1 t}$
for $t > 0$. -/
theorem hasDerivAt_freeBoundary {p : StefanParams} (hp : IsThreePhaseParams p)
    (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (freeBoundary p ξ) (ξ * Real.sqrt p.alpha1 / Real.sqrt t) t := by
  have hrt : ∀ s : ℝ, 0 < s → Real.sqrt (p.alpha1 * s) = Real.sqrt p.alpha1 * Real.sqrt s :=
    fun _ _ ↦ Real.sqrt_mul hp.alpha1_pos.le _
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa using HasDerivAt.sqrt (hasDerivAt_id t) ht.ne'
  have hmul : HasDerivAt (fun s ↦ 2 * ξ * Real.sqrt p.alpha1 * Real.sqrt s)
      ((2 * ξ * Real.sqrt p.alpha1) * (1 / (2 * Real.sqrt t))) t := hs.const_mul _
  refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs_pos
    rw [freeBoundary_def, hrt s hs_pos]; ring
  · ring

/-- Any similarity profile satisfying the phase-2/3 interface condition and inner Stefan condition
solves `IsThreePhaseStefanBase`. -/
theorem verify_base_similarity {p : StefanParams} (hp : IsThreePhaseParams p)
    {A₃ B₃ ξ₁ : ℝ} (hz : z0 p < ξ₁)
    (hB3 : A₃ + B₃ * erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B)
    (hSt2 :
      p.k2 * ((-(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (xi2Of p ξ₁ * Real.sqrt p.alpha1)) :
    IsThreePhaseStefanBase p (phase3SimTemp p A₃ B₃) (phase2SimTemp p (xi2Of p ξ₁) ξ₁)
      (phase1SimTemp p ξ₁) (freeBoundary p (xi2Of p ξ₁)) (freeBoundary p ξ₁) := by
  set ξ₂ := xi2Of p ξ₁
  have hξ₂ : 0 < ξ₂ := xi2Of_pos hp hz
  have hord : ξ₂ < ξ₁ := xi2Of_lt_self hp hz
  have hSt1 := (stefan1_iff_xi2Of hp hξ₂ hord).mpr ⟨hz, rfl⟩
  set D₂ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
    erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
  have hD₂_ne : D₂ ≠ 0 :=
    (sub_pos.mpr (strictMono_erf (mul_lt_mul_of_pos_right hord
      (Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos))))).ne'
  set B₂ := -(p.B - p.C) / D₂
  set A₂ := p.B - B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
  have h2form : ∀ x t : ℝ, phase2SimTemp p ξ₂ ξ₁ x t =
      A₂ + B₂ * erf (x / (2 * Real.sqrt (p.alpha2 * t))) := by
    intro x t
    set E₁ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2))
    set E₂ := erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
    set Ex := erf (x / (2 * Real.sqrt (p.alpha2 * t)))
    have hmul : (E₁ - E₂) * phase2SimTemp p ξ₂ ξ₁ x t =
        (E₁ - E₂) * (A₂ + B₂ * Ex) := by
      rw [phase2SimTemp_def]
      change (E₁ - E₂) * (p.C + (p.B - p.C) * (E₁ - Ex) / (E₁ - E₂)) =
        (E₁ - E₂) * ((p.B - -(p.B - p.C) / (E₁ - E₂) * E₂) + -(p.B - p.C) / (E₁ - E₂) * Ex)
      rw [mul_add, mul_add, mul_div_cancel₀ _ hD₂_ne]
      have hdiv2 : (E₁ - E₂) * (p.B - -(p.B - p.C) / (E₁ - E₂) * E₂) =
          (E₁ - E₂) * p.B + (p.B - p.C) * E₂ := by
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hD₂_ne]
        ring
      have hdiv3 : (E₁ - E₂) * (-(p.B - p.C) / (E₁ - E₂) * Ex) = -(p.B - p.C) * Ex := by
        rw [← mul_assoc, mul_div_cancel₀ _ hD₂_ne]
      rw [hdiv2, hdiv3]
      ring
    exact mul_left_cancel₀ hD₂_ne hmul
  set B₁ := -(p.C - p.D) / erfc ξ₁
  set A₁ := p.D - B₁
  have h1form : ∀ x t : ℝ, phase1SimTemp p ξ₁ x t =
      A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * t))) := by
    intro x t; rw [phase1SimTemp_def, erfc_def (x / (2 * Real.sqrt (p.alpha1 * t)))]
    dsimp [A₁, B₁]; field_simp [(erfc_pos ξ₁).ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hrt : 0 < Real.sqrt (p.alpha1 * t) := Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos ht)
    rw [freeBoundary_def, freeBoundary_def]
    exact ⟨mul_pos (mul_pos two_pos hξ₂) hrt, by nlinarith⟩
  · simp [freeBoundary_def]
  · refine ⟨?_, ?_⟩
    · exact (tendsto_freeBoundary_zero ξ₂ p.alpha1).congr fun s ↦
        (freeBoundary_def p ξ₂ s).symm
    · exact (tendsto_freeBoundary_zero ξ₁ p.alpha1).congr fun s ↦
        (freeBoundary_def p ξ₁ s).symm
  · intro t ht x _
    have hfun : (fun z ↦ phase3SimTemp p A₃ B₃ z t) =
        fun z ↦ A₃ + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) :=
      funext fun z ↦ phase3SimTemp_def p A₃ B₃ z t
    have hfun' : (fun s ↦ phase3SimTemp p A₃ B₃ x s) =
        fun s ↦ A₃ + B₃ * erf (x / (2 * Real.sqrt (p.alpha3 * s))) :=
      funext fun s ↦ phase3SimTemp_def p A₃ B₃ x s
    rw [hfun, hfun']
    exact ⟨contDiff_erf_similarity p.alpha3 t A₃ B₃ |>.contDiffAt,
      heatEq_erf_similarity hp.alpha3_pos ht x⟩
  · intro t ht x _
    have hfun : (fun z ↦ phase2SimTemp p ξ₂ ξ₁ z t) =
        fun z ↦ A₂ + B₂ * erf (z / (2 * Real.sqrt (p.alpha2 * t))) := funext fun z ↦ h2form z t
    have hfun' : (fun s ↦ phase2SimTemp p ξ₂ ξ₁ x s) =
        fun s ↦ A₂ + B₂ * erf (x / (2 * Real.sqrt (p.alpha2 * s))) := funext fun s ↦ h2form x s
    rw [hfun, hfun']
    exact ⟨contDiff_erf_similarity p.alpha2 t A₂ B₂ |>.contDiffAt,
      heatEq_erf_similarity hp.alpha2_pos ht x⟩
  · intro t ht x _
    have hfun : (fun z ↦ phase1SimTemp p ξ₁ z t) =
        fun z ↦ A₁ + B₁ * erf (z / (2 * Real.sqrt (p.alpha1 * t))) := funext fun z ↦ h1form z t
    have hfun' : (fun s ↦ phase1SimTemp p ξ₁ x s) =
        fun s ↦ A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * s))) := funext fun s ↦ h1form x s
    rw [hfun, hfun']
    exact ⟨contDiff_erf_similarity p.alpha1 t A₁ B₁ |>.contDiffAt,
      heatEq_erf_similarity hp.alpha1_pos ht x⟩
  · intro t ht
    have harg3 : freeBoundary p ξ₂ t / (2 * Real.sqrt (p.alpha3 * t)) =
        ξ₂ * Real.sqrt (p.alpha1 / p.alpha3) := by
      rw [freeBoundary_def, Real.sqrt_mul hp.alpha1_pos.le, Real.sqrt_mul hp.alpha3_pos.le,
        Real.sqrt_div hp.alpha1_pos.le]
      have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have ha3 : Real.sqrt p.alpha3 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha3_pos).ne'
      field_simp [ht0, ha3]
    have harg2 : freeBoundary p ξ₂ t / (2 * Real.sqrt (p.alpha2 * t)) =
        ξ₂ * Real.sqrt (p.alpha1 / p.alpha2) := by
      rw [freeBoundary_def, Real.sqrt_mul hp.alpha1_pos.le, Real.sqrt_mul hp.alpha2_pos.le,
        Real.sqrt_div hp.alpha1_pos.le]
      have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have ha2 : Real.sqrt p.alpha2 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha2_pos).ne'
      field_simp [ht0, ha2]
    refine ⟨?_, ?_⟩
    · rw [phase3SimTemp_def, harg3]; exact hB3
    · rw [h2form, harg2]
      dsimp [A₂]
      ring
  · intro t ht
    have harg2 : freeBoundary p ξ₁ t / (2 * Real.sqrt (p.alpha2 * t)) =
        ξ₁ * Real.sqrt (p.alpha1 / p.alpha2) := by
      rw [freeBoundary_def, Real.sqrt_mul hp.alpha1_pos.le, Real.sqrt_mul hp.alpha2_pos.le,
        Real.sqrt_div hp.alpha1_pos.le]
      have ht0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have ha2 : Real.sqrt p.alpha2 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha2_pos).ne'
      field_simp [ht0, ha2]
    have harg1 : freeBoundary p ξ₁ t / (2 * Real.sqrt (p.alpha1 * t)) = ξ₁ := by
      rw [freeBoundary_def]
      have hrt : Real.sqrt (p.alpha1 * t) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos ht)).ne'
      field_simp [hrt]
    refine ⟨?_, ?_⟩
    · rw [h2form, harg2]
      set E₁ := erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2))
      set E₂ := erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2))
      change (p.B - -(p.B - p.C) / (E₁ - E₂) * E₂) + -(p.B - p.C) / (E₁ - E₂) * E₁ = p.C
      have hsub : -(p.B - p.C) / (E₁ - E₂) * E₁ - -(p.B - p.C) / (E₁ - E₂) * E₂ =
          -(p.B - p.C) := by
        rw [← mul_sub, div_mul_cancel₀ _ hD₂_ne]
      linarith
    · rw [phase1SimTemp_def, harg1, div_self (erfc_pos ξ₁).ne', mul_one]
      ring
  · intro x hx
    have hfun : (fun t ↦ phase1SimTemp p ξ₁ x t) =
        fun t ↦ A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * t))) := funext fun t ↦ h1form x t
    rw [hfun, show p.D = A₁ + B₁ by dsimp [A₁]; ring]
    exact tendsto_erf_similarity_t_zero hp.alpha1_pos hx
  · intro t ht
    have hfun : (fun x ↦ phase1SimTemp p ξ₁ x t) =
        fun x ↦ A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * t))) := funext fun x ↦ h1form x t
    rw [hfun, show p.D = A₁ + B₁ by dsimp [A₁]; ring]
    exact tendsto_erf_similarity_x_atTop hp.alpha1_pos ht
  · intro t ht
    have hfun2 : (fun z ↦ phase2SimTemp p ξ₂ ξ₁ z t) =
        fun z ↦ A₂ + B₂ * erf (z / (2 * Real.sqrt (p.alpha2 * t))) := funext fun z ↦ h2form z t
    have hd2 : HasDerivAt (fun z ↦ phase2SimTemp p ξ₂ ξ₁ z t)
        (B₂ / Real.sqrt (Real.pi * p.alpha2 * t) *
          Real.exp (-((freeBoundary p ξ₂ t) ^ 2 / (4 * p.alpha2 * t))))
        (freeBoundary p ξ₂ t) := by
      rw [hfun2]; exact hasDerivAt_erf_similarity hp.alpha2_pos ht (freeBoundary p ξ₂ t)
    have hfun3 : (fun z ↦ phase3SimTemp p A₃ B₃ z t) =
        fun z ↦ A₃ + B₃ * erf (z / (2 * Real.sqrt (p.alpha3 * t))) :=
      funext fun z ↦ phase3SimTemp_def p A₃ B₃ z t
    have hd3 : HasDerivAt (fun z ↦ phase3SimTemp p A₃ B₃ z t)
        (B₃ / Real.sqrt (Real.pi * p.alpha3 * t) *
          Real.exp (-((freeBoundary p ξ₂ t) ^ 2 / (4 * p.alpha3 * t))))
        (freeBoundary p ξ₂ t) := by
      rw [hfun3]; exact hasDerivAt_erf_similarity hp.alpha3_pos ht (freeBoundary p ξ₂ t)
    have hdy := hasDerivAt_freeBoundary hp ξ₂ ht
    refine ⟨_, _, _, hd2.hasDerivWithinAt, hd3.hasDerivWithinAt, hdy, ?_⟩
    have hsq2 : -((freeBoundary p ξ₂ t) ^ 2 / (4 * p.alpha2 * t)) =
        -ξ₂ ^ 2 * (p.alpha1 / p.alpha2) := by
      rw [freeBoundary_def, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp.alpha1_pos ht).le]
      field_simp [hp.alpha2_pos.ne', ht.ne']; ring
    have hsq3 : -((freeBoundary p ξ₂ t) ^ 2 / (4 * p.alpha3 * t)) =
        -ξ₂ ^ 2 * (p.alpha1 / p.alpha3) := by
      rw [freeBoundary_def, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp.alpha1_pos ht).le]
      field_simp [hp.alpha3_pos.ne', ht.ne']; ring
    have hr2 : Real.sqrt (Real.pi * p.alpha2 * t) = Real.sqrt (Real.pi * p.alpha2) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha2_pos).le t
    have hr3 : Real.sqrt (Real.pi * p.alpha3 * t) = Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha3_pos).le t
    rw [hsq2, hsq3, hr2, hr3]
    have hdiv := congrArg (· / Real.sqrt t) hSt2
    calc p.k2 * (B₂ / (Real.sqrt (Real.pi * p.alpha2) * Real.sqrt t) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
          p.k3 * (B₃ / (Real.sqrt (Real.pi * p.alpha3) * Real.sqrt t) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)))
        = (p.k2 * (B₂ / Real.sqrt (Real.pi * p.alpha2) *
            Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha2))) -
            p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
              Real.exp (-ξ₂ ^ 2 * (p.alpha1 / p.alpha3)))) / Real.sqrt t := by ring
      _ = p.delta2 * (ξ₂ * Real.sqrt p.alpha1) / Real.sqrt t := hdiv
      _ = p.delta2 * (ξ₂ * Real.sqrt p.alpha1 / Real.sqrt t) := by ring
  · intro t ht
    have hfun1 : (fun z ↦ phase1SimTemp p ξ₁ z t) =
        fun z ↦ A₁ + B₁ * erf (z / (2 * Real.sqrt (p.alpha1 * t))) := funext fun z ↦ h1form z t
    have hfun2 : (fun z ↦ phase2SimTemp p ξ₂ ξ₁ z t) =
        fun z ↦ A₂ + B₂ * erf (z / (2 * Real.sqrt (p.alpha2 * t))) := funext fun z ↦ h2form z t
    have hd1 : HasDerivAt (fun z ↦ phase1SimTemp p ξ₁ z t)
        (B₁ / Real.sqrt (Real.pi * p.alpha1 * t) *
          Real.exp (-((freeBoundary p ξ₁ t) ^ 2 / (4 * p.alpha1 * t))))
        (freeBoundary p ξ₁ t) := by
      rw [hfun1]; exact hasDerivAt_erf_similarity hp.alpha1_pos ht (freeBoundary p ξ₁ t)
    have hd2 : HasDerivAt (fun z ↦ phase2SimTemp p ξ₂ ξ₁ z t)
        (B₂ / Real.sqrt (Real.pi * p.alpha2 * t) *
          Real.exp (-((freeBoundary p ξ₁ t) ^ 2 / (4 * p.alpha2 * t))))
        (freeBoundary p ξ₁ t) := by
      rw [hfun2]; exact hasDerivAt_erf_similarity hp.alpha2_pos ht (freeBoundary p ξ₁ t)
    have hdy := hasDerivAt_freeBoundary hp ξ₁ ht
    refine ⟨_, _, _, hd1.hasDerivWithinAt, hd2.hasDerivWithinAt, hdy, ?_⟩
    have hsq1 : -((freeBoundary p ξ₁ t) ^ 2 / (4 * p.alpha1 * t)) = -ξ₁ ^ 2 := by
      rw [freeBoundary_def, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp.alpha1_pos ht).le]
      field_simp [hp.alpha1_pos.ne', ht.ne']; ring
    have hsq2 : -((freeBoundary p ξ₁ t) ^ 2 / (4 * p.alpha2 * t)) =
        -ξ₁ ^ 2 * (p.alpha1 / p.alpha2) := by
      rw [freeBoundary_def, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp.alpha1_pos ht).le]
      field_simp [hp.alpha2_pos.ne', ht.ne']; ring
    have hr1 : Real.sqrt (Real.pi * p.alpha1 * t) = Real.sqrt (Real.pi * p.alpha1) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha1_pos).le t
    have hr2 : Real.sqrt (Real.pi * p.alpha2 * t) = Real.sqrt (Real.pi * p.alpha2) * Real.sqrt t :=
      Real.sqrt_mul (mul_pos Real.pi_pos hp.alpha2_pos).le t
    rw [hsq1, hsq2, hr1, hr2]
    have hdiv := congrArg (· / Real.sqrt t) hSt1
    calc p.k1 * (B₁ / (Real.sqrt (Real.pi * p.alpha1) * Real.sqrt t) * Real.exp (-ξ₁ ^ 2)) -
          p.k2 * (B₂ / (Real.sqrt (Real.pi * p.alpha2) * Real.sqrt t) *
            Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)))
        = (p.k1 * (B₁ / Real.sqrt (Real.pi * p.alpha1) * Real.exp (-ξ₁ ^ 2)) -
            p.k2 * (B₂ / Real.sqrt (Real.pi * p.alpha2) *
              Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)))) / Real.sqrt t := by ring
      _ = p.delta1 * (ξ₁ * Real.sqrt p.alpha1) / Real.sqrt t := hdiv
      _ = p.delta1 * (ξ₁ * Real.sqrt p.alpha1 / Real.sqrt t) := by ring

/-- Extract similarity coefficients and Stefan balance identities from any
`IsThreePhaseStefanBase` similarity solution. -/
theorem similarity_params_from_base {p : StefanParams} (hp : IsThreePhaseParams p)
    {Φ₃ Φ₂ Φ₁ : ℝ → ℝ → ℝ} {y₂ y₁ : ℝ → ℝ}
    (hbase : IsThreePhaseStefanBase p Φ₃ Φ₂ Φ₁ y₂ y₁)
    (hsim : IsSimilarityAnsatz p Φ₃ Φ₂ Φ₁ y₂ y₁) :
    ∃ A₃ B₃ ξ₁ : ℝ,
      z0 p < ξ₁ ∧
      (∀ t ≥ 0, y₂ t = freeBoundary p (xi2Of p ξ₁) t ∧ y₁ t = freeBoundary p ξ₁ t) ∧
      (∀ t > 0, ∀ x ∈ Icc 0 (y₂ t), Φ₃ x t = phase3SimTemp p A₃ B₃ x t) ∧
      (∀ t > 0, ∀ x ∈ Icc (y₂ t) (y₁ t), Φ₂ x t = phase2SimTemp p (xi2Of p ξ₁) ξ₁ x t) ∧
      (∀ t > 0, ∀ x ∈ Ici (y₁ t), Φ₁ x t = phase1SimTemp p ξ₁ x t) ∧
      A₃ + B₃ * erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B ∧
      (p.k2 * ((-(p.B - p.C) /
          (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
            erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)))) /
          Real.sqrt (Real.pi * p.alpha2) * Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha2))) -
        p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
          Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha3))) =
        p.delta2 * (xi2Of p ξ₁ * Real.sqrt p.alpha1)) := by
  rcases hsim with ⟨A₃, B₃, A₂, B₂, A₁, B₁, ξ₂, ξ₁, hξ₂, hord, hy20, hy10, hy2, hy1, hΦ3, hΦ2, hΦ1⟩
  rcases hbase with ⟨_, _, _, _, _, _, hB_eq, hC_eq, _, hfar, hSt2, hSt1⟩
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hy2_1 : y₂ 1 = 2 * ξ₂ * Real.sqrt (p.alpha1 * 1) := hy2 1 h1pos
  have hy1_1 : y₁ 1 = 2 * ξ₁ * Real.sqrt (p.alpha1 * 1) := hy1 1 h1pos
  have hlt12 : y₂ 1 < y₁ 1 := by
    rw [hy2_1, hy1_1]; nlinarith [Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos h1pos)]
  have hB3_eq : A₃ + B₃ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha3)) = p.B := by
    have h := (hB_eq 1 h1pos).1
    rw [hΦ3 1 h1pos (y₂ 1) ⟨by rw [hy2_1]; positivity, le_rfl⟩, hy2_1] at h
    have harg : 2 * ξ₂ * Real.sqrt (p.alpha1 * 1) / (2 * Real.sqrt (p.alpha3 * 1)) =
        ξ₂ * Real.sqrt (p.alpha1 / p.alpha3) := by
      rw [mul_one, mul_one, Real.sqrt_div hp.alpha1_pos.le]
      field_simp [(Real.sqrt_pos.mpr hp.alpha3_pos).ne']
    rwa [harg] at h
  have hB2_eq : A₂ + B₂ * erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) = p.B := by
    have h := (hB_eq 1 h1pos).2
    rw [hΦ2 1 h1pos (y₂ 1) ⟨le_rfl, hlt12.le⟩, hy2_1] at h
    have harg : 2 * ξ₂ * Real.sqrt (p.alpha1 * 1) / (2 * Real.sqrt (p.alpha2 * 1)) =
        ξ₂ * Real.sqrt (p.alpha1 / p.alpha2) := by
      rw [mul_one, mul_one, Real.sqrt_div hp.alpha1_pos.le]
      field_simp [(Real.sqrt_pos.mpr hp.alpha2_pos).ne']
    rwa [harg] at h
  have hC2_eq : A₂ + B₂ * erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) = p.C := by
    have h := (hC_eq 1 h1pos).1
    rw [hΦ2 1 h1pos (y₁ 1) ⟨hlt12.le, le_rfl⟩, hy1_1] at h
    have harg : 2 * ξ₁ * Real.sqrt (p.alpha1 * 1) / (2 * Real.sqrt (p.alpha2 * 1)) =
        ξ₁ * Real.sqrt (p.alpha1 / p.alpha2) := by
      rw [mul_one, mul_one, Real.sqrt_div hp.alpha1_pos.le]
      field_simp [(Real.sqrt_pos.mpr hp.alpha2_pos).ne']
    rwa [harg] at h
  have hC1_eq : A₁ + B₁ * erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha1)) = p.C := by
    have h := (hC_eq 1 h1pos).2
    rw [hΦ1 1 h1pos (y₁ 1) le_rfl, hy1_1] at h
    have harg : 2 * ξ₁ * Real.sqrt (p.alpha1 * 1) / (2 * Real.sqrt (p.alpha1 * 1)) =
        ξ₁ * Real.sqrt (p.alpha1 / p.alpha1) := by
      rw [div_self hp.alpha1_pos.ne', Real.sqrt_one, mul_one, mul_one]
      have ha1 : Real.sqrt p.alpha1 ≠ 0 := (Real.sqrt_pos.mpr hp.alpha1_pos).ne'
      calc 2 * ξ₁ * Real.sqrt p.alpha1 / (2 * Real.sqrt p.alpha1)
          = ξ₁ * Real.sqrt p.alpha1 / Real.sqrt p.alpha1 := by ring
        _ = ξ₁ := mul_div_cancel_right₀ ξ₁ ha1
    rwa [harg] at h
  have hD1_eq : A₁ + B₁ = p.D := by
    have ht1 : Tendsto (fun x ↦ A₁ + B₁ * erf (x / (2 * Real.sqrt (p.alpha1 * 1))))
        atTop (𝓝 p.D) := by
      refine (hfar 1 h1pos).congr' ?_
      filter_upwards [eventually_ge_atTop (y₁ 1)] with x hx
      exact hΦ1 1 h1pos x hx
    exact tendsto_nhds_unique
      (tendsto_erf_similarity_x_atTop (A₀ := A₁) (B₀ := B₁) hp.alpha1_pos h1pos) ht1
  obtain ⟨hB2_val, h2_val⟩ := phase2_coeffs_of_BC hp hord hB2_eq hC2_eq
  obtain ⟨hB1_val, h1_val⟩ := phase1_coeffs_of_BC hp hC1_eq hD1_eq
  have hst1_val : z0 p < ξ₁ ∧ ξ₂ = xi2Of p ξ₁ := by
    obtain ⟨d₁, d₂, dy₁, hd1, hd2, hdy1, hbal⟩ := hSt1 1 h1pos
    have hdy1_eq : dy₁ = ξ₁ * Real.sqrt p.alpha1 / Real.sqrt 1 := by
      have hdy1' : HasDerivAt y₁ (ξ₁ * Real.sqrt p.alpha1 / Real.sqrt 1) 1 := by
        refine (hasDerivAt_freeBoundary hp ξ₁ h1pos).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1pos] with s hs
        rw [hy1 s hs, freeBoundary_def]
      exact hdy1.unique hdy1'
    have hd1_eq : d₁ = B₁ / Real.sqrt (Real.pi * p.alpha1 * 1) *
        Real.exp (-((y₁ 1) ^ 2 / (4 * p.alpha1 * 1))) := by
      have hd1' : HasDerivWithinAt (fun z ↦ Φ₁ z 1)
          (B₁ / Real.sqrt (Real.pi * p.alpha1 * 1) *
            Real.exp (-((y₁ 1) ^ 2 / (4 * p.alpha1 * 1)))) (Ici (y₁ 1)) (y₁ 1) := by
        refine ((hasDerivAt_erf_similarity hp.alpha1_pos h1pos (y₁ 1)).hasDerivWithinAt).congr
          (fun z hz ↦ hΦ1 1 h1pos z hz) (hΦ1 1 h1pos (y₁ 1) le_rfl)
      exact (uniqueDiffWithinAt_Ici (y₁ 1)).eq_deriv _ hd1 hd1'
    have hd2_eq : d₂ = B₂ / Real.sqrt (Real.pi * p.alpha2 * 1) *
        Real.exp (-((y₁ 1) ^ 2 / (4 * p.alpha2 * 1))) := by
      have hd2' : HasDerivWithinAt (fun z ↦ Φ₂ z 1)
          (B₂ / Real.sqrt (Real.pi * p.alpha2 * 1) *
            Real.exp (-((y₁ 1) ^ 2 / (4 * p.alpha2 * 1)))) (Iic (y₁ 1)) (y₁ 1) := by
        refine ((hasDerivAt_erf_similarity hp.alpha2_pos h1pos
          (y₁ 1)).hasDerivWithinAt).congr_of_eventuallyEq
          ?_ (hΦ2 1 h1pos (y₁ 1) ⟨hlt12.le, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt12), self_mem_nhdsWithin] with z hz1 hz2
        exact hΦ2 1 h1pos z ⟨hz1.le, hz2⟩
      exact (uniqueDiffWithinAt_Iic (y₁ 1)).eq_deriv _ hd2 hd2'
    have hsq1 : -((y₁ 1) ^ 2 / (4 * p.alpha1 * 1)) = -ξ₁ ^ 2 := by
      rw [hy1_1, mul_one, mul_pow, mul_pow, Real.sq_sqrt hp.alpha1_pos.le]
      field_simp [hp.alpha1_pos.ne']; ring
    have hsq2 : -((y₁ 1) ^ 2 / (4 * p.alpha2 * 1)) = -ξ₁ ^ 2 * (p.alpha1 / p.alpha2) := by
      rw [hy1_1, mul_one, mul_pow, mul_pow, Real.sq_sqrt hp.alpha1_pos.le]
      field_simp [hp.alpha2_pos.ne']; ring
    rw [hd1_eq, hd2_eq, hdy1_eq, hB1_val, hB2_val, hsq1, hsq2, mul_one, mul_one, Real.sqrt_one,
      div_one] at hbal
    exact (stefan1_iff_xi2Of hp hξ₂ hord).mp hbal
  rcases hst1_val with ⟨hz0, rfl⟩
  have hst2_val :
      p.k2 * ((-(p.B - p.C) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (xi2Of p ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)))) /
        Real.sqrt (Real.pi * p.alpha2) * Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha2))) -
      p.k3 * (B₃ / Real.sqrt (Real.pi * p.alpha3) *
        Real.exp (-(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha3))) =
      p.delta2 * (xi2Of p ξ₁ * Real.sqrt p.alpha1) := by
    obtain ⟨d₂, d₃, dy₂, hd2, hd3, hdy2, hbal⟩ := hSt2 1 h1pos
    have hy2_pos : 0 < y₂ 1 := by
      rw [hy2_1]
      exact mul_pos (mul_pos two_pos hξ₂) (Real.sqrt_pos.mpr (mul_pos hp.alpha1_pos h1pos))
    have hdy2_eq : dy₂ = xi2Of p ξ₁ * Real.sqrt p.alpha1 / Real.sqrt 1 := by
      have hdy2' : HasDerivAt y₂ (xi2Of p ξ₁ * Real.sqrt p.alpha1 / Real.sqrt 1) 1 := by
        refine (hasDerivAt_freeBoundary hp (xi2Of p ξ₁) h1pos).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1pos] with s hs
        rw [hy2 s hs, freeBoundary_def]
      exact hdy2.unique hdy2'
    have hd2_eq : d₂ = B₂ / Real.sqrt (Real.pi * p.alpha2 * 1) *
        Real.exp (-((y₂ 1) ^ 2 / (4 * p.alpha2 * 1))) := by
      have hd2' : HasDerivWithinAt (fun z ↦ Φ₂ z 1)
          (B₂ / Real.sqrt (Real.pi * p.alpha2 * 1) *
            Real.exp (-((y₂ 1) ^ 2 / (4 * p.alpha2 * 1)))) (Ici (y₂ 1)) (y₂ 1) := by
        refine ((hasDerivAt_erf_similarity hp.alpha2_pos h1pos
          (y₂ 1)).hasDerivWithinAt).congr_of_eventuallyEq
          ?_ (hΦ2 1 h1pos (y₂ 1) ⟨le_rfl, hlt12.le⟩)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt12), self_mem_nhdsWithin]
          with z hz1 hz2
        exact hΦ2 1 h1pos z ⟨hz2, hz1.le⟩
      exact (uniqueDiffWithinAt_Ici (y₂ 1)).eq_deriv _ hd2 hd2'
    have hd3_eq : d₃ = B₃ / Real.sqrt (Real.pi * p.alpha3 * 1) *
        Real.exp (-((y₂ 1) ^ 2 / (4 * p.alpha3 * 1))) := by
      have hd3' : HasDerivWithinAt (fun z ↦ Φ₃ z 1)
          (B₃ / Real.sqrt (Real.pi * p.alpha3 * 1) *
            Real.exp (-((y₂ 1) ^ 2 / (4 * p.alpha3 * 1)))) (Iic (y₂ 1)) (y₂ 1) := by
        refine ((hasDerivAt_erf_similarity hp.alpha3_pos h1pos
          (y₂ 1)).hasDerivWithinAt).congr_of_eventuallyEq
          ?_ (hΦ3 1 h1pos (y₂ 1) ⟨hy2_pos.le, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy2_pos), self_mem_nhdsWithin]
          with z hz1 hz2
        exact hΦ3 1 h1pos z ⟨hz1.le, hz2⟩
      exact (uniqueDiffWithinAt_Iic (y₂ 1)).eq_deriv _ hd3 hd3'
    have hsq2 : -((y₂ 1) ^ 2 / (4 * p.alpha2 * 1)) =
        -(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha2) := by
      rw [hy2_1, mul_one, mul_pow, mul_pow, Real.sq_sqrt hp.alpha1_pos.le]
      field_simp [hp.alpha2_pos.ne']; ring
    have hsq3 : -((y₂ 1) ^ 2 / (4 * p.alpha3 * 1)) =
        -(xi2Of p ξ₁) ^ 2 * (p.alpha1 / p.alpha3) := by
      rw [hy2_1, mul_one, mul_pow, mul_pow, Real.sq_sqrt hp.alpha1_pos.le]
      field_simp [hp.alpha3_pos.ne']; ring
    rw [hd2_eq, hd3_eq, hdy2_eq, hB2_val, hsq2, hsq3, mul_one, mul_one, Real.sqrt_one,
      div_one] at hbal
    exact hbal
  refine ⟨A₃, B₃, ξ₁, hz0, ?_, ?_, ?_, ?_, hB3_eq, hst2_val⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [hy20, hy10, freeBoundary_def]
    · exact ⟨by rw [hy2 t hpos, freeBoundary_def], by rw [hy1 t hpos, freeBoundary_def]⟩
  · intro t ht x hx
    rw [hΦ3 t ht x hx, phase3SimTemp_def]
  · intro t ht x hx
    rw [hΦ2 t ht x hx, h2_val x t]
  · intro t ht x hx
    rw [hΦ1 t ht x hx, h1_val x t]


end Papers.arxiv_2502_05545

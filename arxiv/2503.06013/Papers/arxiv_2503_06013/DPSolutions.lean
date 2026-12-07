module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.Equations
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discrete Painlevé Transcendent Solutions to the Autonomous Discrete KdV Equation

This module formalizes Theorem 2.2 of Nobutaka Nakazono's paper
(`arXiv:2503.06013v4`), constructing discrete Painlevé transcendent (dP) solutions to the
autonomous discrete KdV equation `isAutonomousDKdV (ε_half ^ 2)` from $A_6^{(1)}$- and
$A_5^{(1)}$-surface type $q$-Painlevé systems and exhibiting explicit complex witnesses confirming
joint non-vacuity. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `dPSolutionA6`: the $A_6^{(1)}$-surface type dP solution ansatz
  $u_{l,m} = 1 / (\varepsilon^{1/2} \alpha_l F_{l,m})$.
- `dPSolutionA5`: the $A_5^{(1)}$-surface type dP solution ansatz
  $u_{l,m} = \varepsilon^{1/2} \gamma G_{l,m} / \alpha_l$.
- `theorem_dPsolutions_i`: solutions of `IsA6TranscendentSystem` yield solutions of
  `isAutonomousDKdV (ε_half ^ 2)` via `dPSolutionA6`.
- `theorem_dPsolutions_ii`: solutions of `IsA5TranscendentSystem` yield solutions of
  `isAutonomousDKdV (ε_half ^ 2)` via `dPSolutionA5`.
- `theorem_dPsolutions_i_nonvacuous`, `theorem_dPsolutions_ii_nonvacuous`: concrete complex
  witnesses confirming joint satisfiability of the hypotheses of Theorem 2.2 (i) and (ii).

## Source correspondence

- `\label{theorem:dPsolutions}` (i), `\label{eqn:A6_dPsol}`: `dPSolutionA6`,
  `theorem_dPsolutions_i`, `theorem_dPsolutions_i_nonvacuous`
- `\label{theorem:dPsolutions}` (ii), `\label{eqn:A5_dPsol}`: `dPSolutionA5`,
  `theorem_dPsolutions_ii`, `theorem_dPsolutions_ii_nonvacuous`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section Definitions

variable {K : Type*} [Field K]

/-- The $A_6^{(1)}$-surface type discrete Painlevé transcendent solution ansatz
$u_{l,m} = 1 / (\varepsilon^{1/2} \alpha_l F_{l,m})$, where
$\varepsilon = \varepsilon_{1/2}^2$ and $\alpha_l = \varepsilon^l \alpha_0$. -/
@[expose] def dPSolutionA6 (ε_half α₀ : K) (F : ℤ → ℤ → K) (l m : ℤ) : K :=
  1 / (ε_half * ((ε_half ^ 2) ^ l * α₀) * F l m)

/-- Unfolding lemma for `dPSolutionA6`. -/
theorem dPSolutionA6_def (ε_half α₀ : K) (F : ℤ → ℤ → K) :
    dPSolutionA6 ε_half α₀ F =
      fun l m ↦ 1 / (ε_half * ((ε_half ^ 2) ^ l * α₀) * F l m) := by
  rfl

/-- Application lemma for `dPSolutionA6`. -/
@[simp] theorem dPSolutionA6_apply (ε_half α₀ : K) (F : ℤ → ℤ → K) (l m : ℤ) :
    dPSolutionA6 ε_half α₀ F l m = 1 / (ε_half * ((ε_half ^ 2) ^ l * α₀) * F l m) :=
  rfl

/-- The $A_5^{(1)}$-surface type discrete Painlevé transcendent solution ansatz
$u_{l,m} = \varepsilon^{1/2} \gamma G_{l,m} / \alpha_l$, where
$\varepsilon = \varepsilon_{1/2}^2$ and $\alpha_l = \varepsilon^l \alpha_0$. -/
@[expose] def dPSolutionA5 (ε_half α₀ γ : K) (G : ℤ → ℤ → K) (l m : ℤ) : K :=
  (ε_half * γ * G l m) / ((ε_half ^ 2) ^ l * α₀)

/-- Unfolding lemma for `dPSolutionA5`. -/
theorem dPSolutionA5_def (ε_half α₀ γ : K) (G : ℤ → ℤ → K) :
    dPSolutionA5 ε_half α₀ γ G =
      fun l m ↦ (ε_half * γ * G l m) / ((ε_half ^ 2) ^ l * α₀) := by
  rfl

/-- Application lemma for `dPSolutionA5`. -/
@[simp] theorem dPSolutionA5_apply (ε_half α₀ γ : K) (G : ℤ → ℤ → K) (l m : ℤ) :
    dPSolutionA5 ε_half α₀ γ G l m = (ε_half * γ * G l m) / ((ε_half ^ 2) ^ l * α₀) :=
  rfl

end Definitions

section MainTheorems

variable {K : Type*} [Field K]

/-- **Theorem 2.2 (i)**: If $(F, G, H)$ solves the $A_6^{(1)}$-surface type discrete Painlevé
transcendent system `IsA6TranscendentSystem (ε_half ^ 2) α₀ β₀ F G H`, then
`dPSolutionA6 ε_half α₀ F` solves the autonomous discrete KdV equation
`isAutonomousDKdV (ε_half ^ 2)`. -/
theorem theorem_dPsolutions_i {ε_half α₀ β₀ : K}
    (hε_half : ε_half ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0)
    {F G H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hF1 : ∀ l m : ℤ, F l m + 1 ≠ 0) (hG1 : ∀ l m : ℤ, G l m + 1 ≠ 0)
    (hsys : IsA6TranscendentSystem (ε_half ^ 2) α₀ β₀ F G H) :
    isAutonomousDKdV (ε_half ^ 2) (dPSolutionA6 ε_half α₀ F) := by
  rw [isAutonomousDKdV_iff]
  intro l m
  set ε : K := ε_half ^ 2
  have hε : ε ≠ 0 := pow_ne_zero 2 hε_half
  set al : K := ε ^ l * α₀
  set al1 : K := ε ^ (l + 1) * α₀
  set bm : K := ε ^ m * β₀
  set bm1 : K := ε ^ (m + 1) * β₀
  have hal : al ≠ 0 := mul_ne_zero (zpow_ne_zero l hε) hα₀
  have hal1 : al1 ≠ 0 := mul_ne_zero (zpow_ne_zero (l + 1) hε) hα₀
  have hbm : bm ≠ 0 := mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have hbm1 : bm1 ≠ 0 := mul_ne_zero (zpow_ne_zero (m + 1) hε) hβ₀
  have hal_step : al1 = ε * al := by
    dsimp [al1, al]
    rw [zpow_add_one₀ hε l]
    ring
  have hbm_step : bm1 = ε * bm := by
    dsimp [bm1, bm]
    rw [zpow_add_one₀ hε m]
    ring
  have hFlm := (isA6SystemL_iff ε α₀ β₀ F G).mp hsys.sysL l m
  have hFlm1 := (isA6SystemL_iff ε α₀ β₀ F G).mp hsys.sysL l (m + 1)
  have hGm := (isA6SystemM_iff ε α₀ β₀ G H).mp hsys.sysM l m
  dsimp only at hFlm hFlm1 hGm
  change F (l + 1) m * F l m = (G (l + 1) m + 1) / (al1 ^ 2 * G (l + 1) m) ∧
    G (l + 1) m * G l m = (bm ^ 2 * (F l m + 1)) / (al1 ^ 2 * F l m) at hFlm
  change F (l + 1) (m + 1) * F l (m + 1) =
      (G (l + 1) (m + 1) + 1) / (al1 ^ 2 * G (l + 1) (m + 1)) ∧
    G (l + 1) (m + 1) * G l (m + 1) =
      (bm1 ^ 2 * (F l (m + 1) + 1)) / (al1 ^ 2 * F l (m + 1)) at hFlm1
  change G l (m + 1) * G l m =
      (bm ^ 2 * (H l (m + 1) + al ^ 2)) /
        (H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2)) ∧
    H l (m + 1) * H l m = al ^ 2 / (G l m * (G l m + 1)) at hGm
  -- Step 1: reduce autonomous dKdV to a relation among F_{l,m}, F_{l+1,m}, F_{l,m+1}, F_{l+1,m+1}.
  suffices hstep1 :
      1 / F (l + 1) (m + 1) - 1 / F l m = al1 ^ 2 * (F l (m + 1) - F (l + 1) m) by
    simp only [dPSolutionA6_apply]
    change ε * (1 / (ε_half * al1 * F (l + 1) (m + 1))) - 1 / (ε_half * al * F l m) =
      ε / (1 / (ε_half * al * F l (m + 1))) - 1 / (1 / (ε_half * al1 * F (l + 1) m))
    have hε_eq : ε = ε_half ^ 2 := rfl
    rw [hal_step] at hstep1 ⊢
    calc
      ε * (1 / (ε_half * (ε * al) * F (l + 1) (m + 1))) - 1 / (ε_half * al * F l m)
          = (1 / (ε_half * al)) * (1 / F (l + 1) (m + 1) - 1 / F l m) := by
            field_simp [hε_half, hε, hal, hF l m, hF (l + 1) (m + 1)]
      _ = (1 / (ε_half * al)) * ((ε * al) ^ 2 * (F l (m + 1) - F (l + 1) m)) := by rw [hstep1]
      _ = ε / (1 / (ε_half * al * F l (m + 1))) -
            1 / (1 / (ε_half * (ε * al) * F (l + 1) m)) := by
            rw [hε_eq]
            field_simp [hε_half, hal]
  -- Step 2: eliminate F_{l+1,m}, F_{l+1,m+1}, G_{l+1,m}, G_{l+1,m+1} via sysL.
  have hden1 : bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1) ≠ 0 := by
    have hmul :
        G (l + 1) (m + 1) * G l (m + 1) * (al1 ^ 2 * F l (m + 1)) =
          bm1 ^ 2 * (F l (m + 1) + 1) := by
      rw [hFlm1.2]
      field_simp [hal1, hF l (m + 1)]
    have hfac :
        bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1) =
          al1 ^ 2 * F l (m + 1) * G l (m + 1) * (G (l + 1) (m + 1) + 1) := by
      linear_combination -hmul
    rw [hfac]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hal1) (hF l (m + 1))) (hG l (m + 1)))
      (hG1 (l + 1) (m + 1))
  have hF10_val :
      F (l + 1) m =
        (bm ^ 2 * (F l m + 1) + al1 ^ 2 * F l m * G l m) /
          (al1 ^ 2 * bm ^ 2 * (F l m + 1) * F l m) := by
    have hF10 : F (l + 1) m = (G (l + 1) m + 1) / (al1 ^ 2 * G (l + 1) m * F l m) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hal1) (hG (l + 1) m)) (hF l m))]
      have h1 := hFlm.1
      have h1' : F (l + 1) m * F l m * (al1 ^ 2 * G (l + 1) m) = G (l + 1) m + 1 := by
        rw [h1]; field_simp [hal1, hG (l + 1) m]
      linear_combination h1'
    have hG10 : G (l + 1) m = (bm ^ 2 * (F l m + 1)) / (al1 ^ 2 * F l m * G l m) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hal1) (hF l m)) (hG l m))]
      have h2 := hFlm.2
      have h2' : G (l + 1) m * G l m * (al1 ^ 2 * F l m) = bm ^ 2 * (F l m + 1) := by
        rw [h2]; field_simp [hal1, hF l m]
      linear_combination h2'
    rw [hF10, hG10]
    field_simp [hal1, hbm, hF l m, hG l m, hF1 l m]
  have hF11_inv :
      1 / F (l + 1) (m + 1) =
        (al1 ^ 2 * bm1 ^ 2 * (F l (m + 1) + 1) * F l (m + 1)) /
          (bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1)) := by
    have hinv :
        1 / F (l + 1) (m + 1) =
          (al1 ^ 2 * G (l + 1) (m + 1) * F l (m + 1)) / (G (l + 1) (m + 1) + 1) := by
      rw [div_eq_div_iff (hF (l + 1) (m + 1)) (hG1 (l + 1) (m + 1))]
      have hmul :
          F (l + 1) (m + 1) * F l (m + 1) * (al1 ^ 2 * G (l + 1) (m + 1)) =
            G (l + 1) (m + 1) + 1 := by
        rw [hFlm1.1]
        field_simp [hal1, hG (l + 1) (m + 1)]
      linear_combination -hmul
    have hG11 :
        G (l + 1) (m + 1) =
          (bm1 ^ 2 * (F l (m + 1) + 1)) / (al1 ^ 2 * F l (m + 1) * G l (m + 1)) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hal1) (hF l (m + 1))) (hG l (m + 1)))]
      have h2 := hFlm1.2
      have h2' :
          G (l + 1) (m + 1) * G l (m + 1) * (al1 ^ 2 * F l (m + 1)) =
            bm1 ^ 2 * (F l (m + 1) + 1) := by
        rw [h2]; field_simp [hal1, hF l (m + 1)]
      linear_combination h2'
    rw [hinv, hG11]
    field_simp [hal1, hbm1, hF l (m + 1), hG l (m + 1), hF1 l (m + 1)]
  suffices hstep2 :
      (al1 ^ 2 * G l m) / (bm ^ 2 * (F l m + 1)) -
          (al1 ^ 4 * F l (m + 1) ^ 2 * G l (m + 1)) /
            (bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1)) = 0 by
    have ha :
        1 / F (l + 1) (m + 1) - al1 ^ 2 * F l (m + 1) =
          -(al1 ^ 4 * F l (m + 1) ^ 2 * G l (m + 1)) /
            (bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1)) := by
      rw [hF11_inv]
      field_simp [hden1]; ring
    have hb :
        al1 ^ 2 * F (l + 1) m - 1 / F l m =
          (al1 ^ 2 * G l m) / (bm ^ 2 * (F l m + 1)) := by
      rw [hF10_val]
      field_simp [hal1, hbm, hF l m, hF1 l m]; ring
    rw [← sub_eq_zero]
    calc
      1 / F (l + 1) (m + 1) - 1 / F l m - al1 ^ 2 * (F l (m + 1) - F (l + 1) m)
          = (1 / F (l + 1) (m + 1) - al1 ^ 2 * F l (m + 1)) +
              (al1 ^ 2 * F (l + 1) m - 1 / F l m) := by ring
      _ = (al1 ^ 2 * G l m) / (bm ^ 2 * (F l m + 1)) -
            (al1 ^ 4 * F l (m + 1) ^ 2 * G l (m + 1)) /
              (bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1)) := by
            rw [ha, hb]; ring
      _ = 0 := hstep2
  -- Step 3: eliminate F_{l,m} and F_{l,m+1} in favor of G and H via relH.
  have hF00_val : F l m = 1 / (G l m * H l m) := by
    rw [hsys.relH l m]
    field_simp [hF l m, hG l m, hH l m]
  have hF01_val : F l (m + 1) = 1 / (G l (m + 1) * H l (m + 1)) := by
    rw [hsys.relH l (m + 1)]
    field_simp [hF l (m + 1), hG l (m + 1), hH l (m + 1)]
  have h1GH0 : 1 + G l m * H l m ≠ 0 := by
    have hF1_00 := hF1 l m
    rw [hF00_val] at hF1_00
    have hne : 1 + G l m * H l m = (1 / (G l m * H l m) + 1) * (G l m * H l m) := by
      field_simp [hG l m, hH l m]
    rw [hne]
    exact mul_ne_zero hF1_00 (mul_ne_zero (hG l m) (hH l m))
  have hden3 :
      bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
        al ^ 2 * G l (m + 1) * H l (m + 1) ≠ 0 := by
    have hrel_den :
        ε ^ 2 * (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
            al ^ 2 * G l (m + 1) * H l (m + 1)) =
          G l (m + 1) * H l (m + 1) ^ 2 *
            (bm1 ^ 2 * (F l (m + 1) + 1) + al1 ^ 2 * F l (m + 1) * G l (m + 1)) := by
      rw [hF01_val, hal_step, hbm_step]
      field_simp [hG l (m + 1), hH l (m + 1)]
    intro hzero
    have hprod_zero := hrel_den.symm
    rw [hzero, mul_zero] at hprod_zero
    exact mul_ne_zero (mul_ne_zero (hG l (m + 1)) (pow_ne_zero 2 (hH l (m + 1))))
      hden1 hprod_zero
  -- Step 4: substitute G_{l,m+1} and H_{l,m} from sysM and conclude.
  have hGm_den : bm ^ 2 * H l (m + 1) + al ^ 2 ≠ 0 := by
    intro hzero
    have h1 := hGm.1
    rw [hzero, mul_zero, div_zero] at h1
    exact mul_ne_zero (hG l (m + 1)) (hG l m) h1
  have hH00_val : H l m = al ^ 2 / (G l m * (G l m + 1) * H l (m + 1)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hG l m) (hG1 l m)) (hH l (m + 1)))]
    have h2 := hGm.2
    have h2' : H l (m + 1) * H l m * (G l m * (G l m + 1)) = al ^ 2 := by
      rw [h2]; field_simp [hG l m, hG1 l m]
    linear_combination h2'
  have hG01_val :
      G l (m + 1) =
        (bm ^ 2 * (H l (m + 1) + al ^ 2)) /
          (G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hG l m) (hH l (m + 1))) hGm_den)]
    have h1 := hGm.1
    have h1' :
        G l (m + 1) * G l m * (H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2)) =
          bm ^ 2 * (H l (m + 1) + al ^ 2) := by
      rw [h1]; field_simp [hH l (m + 1), hGm_den]
    linear_combination h1'
  rw [hF00_val, hF01_val, hal_step, hbm_step]
  have hden_eq :
      (ε * bm) ^ 2 * (1 / (G l (m + 1) * H l (m + 1)) + 1) +
          (ε * al) ^ 2 * (1 / (G l (m + 1) * H l (m + 1))) * G l (m + 1) =
        (ε ^ 2 * (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
            al ^ 2 * G l (m + 1) * H l (m + 1))) /
          (G l (m + 1) * H l (m + 1) ^ 2) := by
    field_simp [hG l (m + 1), hH l (m + 1)]
  rw [hden_eq]
  have hstep3 :
      ((ε * al) ^ 2 * G l m) / (bm ^ 2 * (1 / (G l m * H l m) + 1)) -
          ((ε * al) ^ 4 * (1 / (G l (m + 1) * H l (m + 1))) ^ 2 * G l (m + 1)) /
            ((ε ^ 2 * (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
                al ^ 2 * G l (m + 1) * H l (m + 1))) /
              (G l (m + 1) * H l (m + 1) ^ 2)) =
        ε ^ 2 * ((al ^ 2 * G l m ^ 2 * H l m) / (bm ^ 2 * (1 + G l m * H l m)) -
          al ^ 4 / (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
            al ^ 2 * G l (m + 1) * H l (m + 1))) := by
    field_simp [hG l m, hH l m, hG l (m + 1), hH l (m + 1), hbm, h1GH0, hden3]
  rw [hstep3]
  have hden_sub1 :
      1 + G l m * (al ^ 2 / (G l m * (G l m + 1) * H l (m + 1))) ≠ 0 := by
    rw [← hH00_val]
    exact h1GH0
  have htermA :
      (al ^ 2 * G l m ^ 2 * H l m) / (bm ^ 2 * (1 + G l m * H l m)) =
        (al ^ 4 * G l m) / (bm ^ 2 * ((G l m + 1) * H l (m + 1) + al ^ 2)) := by
    rw [hH00_val]
    field_simp [hG l m, hG1 l m, hH l (m + 1), hbm, hden_sub1]
  have htermB :
      al ^ 4 / (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
          al ^ 2 * G l (m + 1) * H l (m + 1)) =
        (al ^ 4 * G l m) / (bm ^ 2 * ((G l m + 1) * H l (m + 1) + al ^ 2)) := by
    have hden_b : bm ^ 2 * ((G l m + 1) * H l (m + 1) + al ^ 2) ≠ 0 := by
      have hid :
          G l m * (bm ^ 2 * H l (m + 1) + al ^ 2) *
              (bm ^ 2 * H l (m + 1) * (1 + G l (m + 1) * H l (m + 1)) +
                al ^ 2 * G l (m + 1) * H l (m + 1)) =
            (bm ^ 2 * H l (m + 1) + al ^ 2) *
              (bm ^ 2 * ((G l m + 1) * H l (m + 1) + al ^ 2)) := by
        rw [hG01_val]
        have hnz : G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hG l m) (hH l (m + 1))) hGm_den
        apply mul_right_cancel₀ hnz
        calc
          _ = G l m * (bm ^ 2 * H l (m + 1) + al ^ 2) *
                (bm ^ 2 * H l (m + 1) * (G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2) +
                  bm ^ 2 * (H l (m + 1) + al ^ 2) * H l (m + 1)) +
                  al ^ 2 * (bm ^ 2 * (H l (m + 1) + al ^ 2)) * H l (m + 1)) := by
                field_simp [hG l m, hH l (m + 1), hGm_den]
          _ = _ := by ring
      intro hz
      have hprod := hid
      rw [hz, mul_zero] at hprod
      exact mul_ne_zero (mul_ne_zero (hG l m) hGm_den) hden3 hprod
    rw [div_eq_div_iff hden3 hden_b, hG01_val]
    have hnz : G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hG l m) (hH l (m + 1))) hGm_den
    apply mul_right_cancel₀ hnz
    calc
      _ = al ^ 4 * (bm ^ 2 * ((G l m + 1) * H l (m + 1) + al ^ 2)) *
            (G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2)) := by ring
      _ = al ^ 4 * G l m *
            (bm ^ 2 * H l (m + 1) * (G l m * H l (m + 1) * (bm ^ 2 * H l (m + 1) + al ^ 2) +
              bm ^ 2 * (H l (m + 1) + al ^ 2) * H l (m + 1)) +
              al ^ 2 * (bm ^ 2 * (H l (m + 1) + al ^ 2)) * H l (m + 1)) := by ring
      _ = _ := by field_simp [hG l m, hH l (m + 1), hGm_den]
  rw [htermA, htermB, sub_self, mul_zero]

/-- **Theorem 2.2 (ii)**: If $(F, G, H)$ solves the $A_5^{(1)}$-surface type discrete Painlevé
transcendent system `IsA5TranscendentSystem (ε_half ^ 2) α₀ β₀ γ F G H`, then
`dPSolutionA5 ε_half α₀ γ G` solves the autonomous discrete KdV equation
`isAutonomousDKdV (ε_half ^ 2)`. -/
theorem theorem_dPsolutions_ii {ε_half α₀ β₀ γ : K}
    (hε_half : ε_half ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F G H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hcycF : ∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0)
    (hcycG : ∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0)
    (hsys : IsA5TranscendentSystem (ε_half ^ 2) α₀ β₀ γ F G H) :
    isAutonomousDKdV (ε_half ^ 2) (dPSolutionA5 ε_half α₀ γ G) := by
  rw [isAutonomousDKdV_iff]
  intro l m
  set ε : K := ε_half ^ 2
  have hε : ε ≠ 0 := pow_ne_zero 2 hε_half
  set al : K := ε ^ l * α₀
  set al1 : K := ε ^ (l + 1) * α₀
  set bm : K := ε ^ m * β₀
  have hal : al ≠ 0 := mul_ne_zero (zpow_ne_zero l hε) hα₀
  have hbm : bm ≠ 0 := mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have hal_step : al1 = ε * al := by
    dsimp [al1, al]
    rw [zpow_add_one₀ hε l]
    ring
  have hFlm := (isA5SystemL_iff ε β₀ γ F G H).mp hsys.sysL l m
  have hFlm1 := (isA5SystemL_iff ε β₀ γ F G H).mp hsys.sysL l (m + 1)
  have hFm := (isA5SystemM_iff ε α₀ β₀ γ F H).mp hsys.sysM l m
  dsimp only at hFlm hFlm1 hFm
  change F (l + 1) m / G l m =
      (bm ^ 2 * (1 + H l m + H l m * F l m)) / (1 + F l m + F l m * G l m) ∧
    G (l + 1) m / H l m =
      (1 + F l m + F l m * G l m) / (γ ^ 2 * (1 + G l m + G l m * H l m)) ∧
    H (l + 1) m / F l m =
      (ε ^ 2 * γ ^ 2 * (1 + G l m + G l m * H l m)) /
        (bm ^ 2 * (1 + H l m + H l m * F l m)) at hFlm
  change F (l + 1) (m + 1) / G l (m + 1) =
      ((ε ^ (m + 1) * β₀) ^ 2 * (1 + H l (m + 1) + H l (m + 1) * F l (m + 1))) /
        (1 + F l (m + 1) + F l (m + 1) * G l (m + 1)) ∧
    G (l + 1) (m + 1) / H l (m + 1) =
      (1 + F l (m + 1) + F l (m + 1) * G l (m + 1)) /
        (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) ∧
    H (l + 1) (m + 1) / F l (m + 1) =
      (ε ^ 2 * γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) /
        ((ε ^ (m + 1) * β₀) ^ 2 * (1 + H l (m + 1) + H l (m + 1) * F l (m + 1))) at hFlm1
  change F l (m + 1) * F l m =
      (al ^ 2 * bm ^ 2 * γ ^ 2 * (1 + H l (m + 1))) /
        (H l (m + 1) * (γ ^ 2 + bm ^ 2 * H l (m + 1))) ∧
    H l (m + 1) * H l m =
      (al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * (1 + F l m)) at hFm
  -- Step 1: reduce autonomous dKdV to a relation among G_{l,m}, G_{l+1,m}, G_{l,m+1}, G_{l+1,m+1}.
  suffices hstep1 :
      G (l + 1) (m + 1) - G l m = (al ^ 2 / γ ^ 2) * (1 / G l (m + 1) - 1 / G (l + 1) m) by
    simp only [dPSolutionA5_apply]
    change ε * ((ε_half * γ * G (l + 1) (m + 1)) / al1) - (ε_half * γ * G l m) / al =
      ε / ((ε_half * γ * G l (m + 1)) / al) - 1 / ((ε_half * γ * G (l + 1) m) / al1)
    have hε_eq : ε = ε_half ^ 2 := rfl
    rw [hal_step]
    calc
      ε * ((ε_half * γ * G (l + 1) (m + 1)) / (ε * al)) - (ε_half * γ * G l m) / al
          = (ε_half * γ / al) * (G (l + 1) (m + 1) - G l m) := by
            field_simp [hε, hal]
      _ = (ε_half * γ / al) * ((al ^ 2 / γ ^ 2) * (1 / G l (m + 1) - 1 / G (l + 1) m)) := by
            rw [hstep1]
      _ = ε / ((ε_half * γ * G l (m + 1)) / al) -
            1 / ((ε_half * γ * G (l + 1) m) / (ε * al)) := by
            rw [hε_eq]
            field_simp [hε_half, hal, hγ]
  -- Step 2: eliminate G_{l+1,m+1} and G_{l+1,m} via sysL.
  have hG11_val :
      G (l + 1) (m + 1) =
        (H l (m + 1) * (1 + F l (m + 1) + F l (m + 1) * G l (m + 1))) /
          (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hγ) (hcycG l (m + 1)))]
    have h2 := hFlm1.2.1
    have h2' :
        (G (l + 1) (m + 1) / H l (m + 1)) *
            (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) =
          1 + F l (m + 1) + F l (m + 1) * G l (m + 1) := by
      rw [h2]; field_simp [hγ, hcycG l (m + 1)]
    have h2'' :
        G (l + 1) (m + 1) * (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) =
          H l (m + 1) * (1 + F l (m + 1) + F l (m + 1) * G l (m + 1)) := by
      calc
        G (l + 1) (m + 1) * (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1)))
            = (G (l + 1) (m + 1) / H l (m + 1)) *
                (γ ^ 2 * (1 + G l (m + 1) + G l (m + 1) * H l (m + 1))) * H l (m + 1) := by
              field_simp [hH l (m + 1)]
        _ = H l (m + 1) * (1 + F l (m + 1) + F l (m + 1) * G l (m + 1)) := by
              rw [h2']; ring
    linear_combination h2''
  have hG10_inv :
      1 / G (l + 1) m =
        (γ ^ 2 * (1 + G l m + G l m * H l m)) / (H l m * (1 + F l m + F l m * G l m)) := by
    rw [div_eq_div_iff (hG (l + 1) m) (mul_ne_zero (hH l m) (hcycF l m))]
    have hmul :
        G (l + 1) m * (γ ^ 2 * (1 + G l m + G l m * H l m)) =
          H l m * (1 + F l m + F l m * G l m) := by
      calc
        G (l + 1) m * (γ ^ 2 * (1 + G l m + G l m * H l m))
            = (G (l + 1) m / H l m) * (γ ^ 2 * (1 + G l m + G l m * H l m)) * H l m := by
              field_simp [hH l m]
        _ = H l m * (1 + F l m + F l m * G l m) := by
              rw [hFlm.2.1]
              field_simp [hγ, hcycG l m]
    linear_combination -hmul
  rw [hG11_val, hG10_inv]
  -- Step 3: eliminate G_{l,m} and G_{l,m+1} via relH.
  have hG00_val : G l m = al ^ 2 / (F l m * H l m) := by
    rw [hsys.relH l m]
    field_simp [hF l m, hG l m, hH l m]; ring
  have hG01_val : G l (m + 1) = al ^ 2 / (F l (m + 1) * H l (m + 1)) := by
    rw [hsys.relH l (m + 1)]
    field_simp [hF l (m + 1), hG l (m + 1), hH l (m + 1)]; ring
  have h1 :
      1 + G l (m + 1) + G l (m + 1) * H l (m + 1) =
        (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) /
          (F l (m + 1) * H l (m + 1)) := by
    rw [hG01_val]
    field_simp [hF l (m + 1), hH l (m + 1)]; ring
  have h2 :
      1 + G l m + G l m * H l m =
        (F l m * H l m + al ^ 2 * (1 + H l m)) / (F l m * H l m) := by
    rw [hG00_val]
    field_simp [hF l m, hH l m]; ring
  have h3 : 1 + F l m + F l m * G l m = (H l m + F l m * H l m + al ^ 2) / H l m := by
    rw [hG00_val]
    field_simp [hF l m, hH l m]
  have h4 :
      1 + F l (m + 1) + F l (m + 1) * G l (m + 1) =
        (H l (m + 1) + F l (m + 1) * H l (m + 1) + al ^ 2) / H l (m + 1) := by
    rw [hG01_val]
    field_simp [hF l (m + 1), hH l (m + 1)]
  have hne1 : F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1)) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at h1
    exact hcycG l (m + 1) h1
  have hne3 : H l m + F l m * H l m + al ^ 2 ≠ 0 := by
    intro hz
    rw [hz, zero_div] at h3
    exact hcycF l m h3
  -- Step 4: substitute F_{l,m+1} and H_{l,m} from sysM and conclude.
  have hden_F1 : γ ^ 2 + bm ^ 2 * H l (m + 1) ≠ 0 := by
    intro hzero
    have hsys1 := hFm.1
    rw [hzero, mul_zero, div_zero] at hsys1
    exact mul_ne_zero (hF l (m + 1)) (hF l m) hsys1
  have hden_H0 : 1 + F l m ≠ 0 := by
    intro hzero
    have hsys2 := hFm.2
    rw [hzero, mul_zero, div_zero] at hsys2
    exact mul_ne_zero (hH l (m + 1)) (hH l m) hsys2
  have hFm1 :
      F l (m + 1) * F l m =
        (al ^ 2 * bm ^ 2 * γ ^ 2 * (1 + H l (m + 1))) /
          (H l (m + 1) * (γ ^ 2 + bm ^ 2 * H l (m + 1))) := hFm.1
  have hFm2 :
      H l (m + 1) * H l m =
        (al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * (1 + F l m)) := hFm.2
  have hF01_val :
      F l (m + 1) =
        (al ^ 2 * bm ^ 2 * γ ^ 2 * (1 + H l (m + 1))) /
          (F l m * H l (m + 1) * (γ ^ 2 + bm ^ 2 * H l (m + 1))) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hF l m) (hH l (m + 1))) hden_F1)]
    have hmul :
        (F l (m + 1) * F l m) * (H l (m + 1) * (γ ^ 2 + bm ^ 2 * H l (m + 1))) =
          al ^ 2 * bm ^ 2 * γ ^ 2 * (1 + H l (m + 1)) := by
      rw [hFm1]
      field_simp [hH l (m + 1), hden_F1]
    linear_combination hmul
  have hH00_val :
      H l m =
        (al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * (1 + F l m) * H l (m + 1)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hbm) (hF l m)) hden_H0)
      (hH l (m + 1)))]
    have hmul :
        (H l (m + 1) * H l m) * (bm ^ 2 * F l m * (1 + F l m)) =
          al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m) := by
      rw [hFm2]
      field_simp [hbm, hF l m, hden_H0]
    linear_combination hmul
  rw [← sub_eq_zero, h1, h2, h3, h4, hG00_val, hG01_val]
  have hs3_1 :
      (H l (m + 1) * ((H l (m + 1) + F l (m + 1) * H l (m + 1) + al ^ 2) / H l (m + 1))) /
            (γ ^ 2 * ((F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) /
              (F l (m + 1) * H l (m + 1)))) -
          (al ^ 2 / γ ^ 2) * (1 / (al ^ 2 / (F l (m + 1) * H l (m + 1)))) =
        ((1 - al ^ 2) * F l (m + 1) * H l (m + 1) ^ 2) /
          (γ ^ 2 * (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1)))) := by
    simp only [mul_div_cancel₀ _ (hH l (m + 1)), one_div_div]
    have hF1_ne := hF l (m + 1); have hH1_ne := hH l (m + 1)
    set f1 := F l (m + 1); set hv1 := H l (m + 1)
    set D1 := f1 * hv1 + al ^ 2 * (1 + hv1)
    have hD1 : D1 ≠ 0 := hne1
    have hnum1 : hv1 + f1 * hv1 + al ^ 2 = D1 + hv1 - hv1 * al ^ 2 := by dsimp only [D1]; ring
    rw [hnum1]
    field_simp [hal, hγ, hF1_ne, hH1_ne, hD1]; ring
  have hs3_2 :
      -al ^ 2 / (F l m * H l m) -
          (al ^ 2 / γ ^ 2) *
            (-(γ ^ 2 * ((F l m * H l m + al ^ 2 * (1 + H l m)) / (F l m * H l m))) /
              (H l m * ((H l m + F l m * H l m + al ^ 2) / H l m))) =
        -((1 - al ^ 2) * al ^ 2) / (F l m * ((1 + F l m) * H l m + al ^ 2)) := by
    have hden_rw : (1 + F l m) * H l m + al ^ 2 = H l m + F l m * H l m + al ^ 2 := by ring
    rw [hden_rw]
    simp only [mul_div_cancel₀ _ (hH l m)]
    have hF0_ne := hF l m; have hH0_ne := hH l m
    set f0 := F l m; set h0 := H l m
    set D3 := h0 + f0 * h0 + al ^ 2
    have hD3 : D3 ≠ 0 := hne3
    have hnum3 : f0 * h0 + al ^ 2 * (1 + h0) = D3 - h0 + h0 * al ^ 2 := by dsimp only [D3]; ring
    rw [hnum3]
    field_simp [hγ, hF0_ne, hH0_ne, hD3]; ring
  have hstep3 :
      (H l (m + 1) * ((H l (m + 1) + F l (m + 1) * H l (m + 1) + al ^ 2) / H l (m + 1))) /
            (γ ^ 2 * ((F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) /
              (F l (m + 1) * H l (m + 1)))) -
          al ^ 2 / (F l m * H l m) -
        (al ^ 2 / γ ^ 2) *
          (1 / (al ^ 2 / (F l (m + 1) * H l (m + 1))) -
            (γ ^ 2 * ((F l m * H l m + al ^ 2 * (1 + H l m)) / (F l m * H l m))) /
              (H l m * ((H l m + F l m * H l m + al ^ 2) / H l m))) =
      ((1 - al ^ 2) * F l (m + 1) * H l (m + 1) ^ 2) /
          (γ ^ 2 * (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1)))) -
        ((1 - al ^ 2) * al ^ 2) / (F l m * ((1 + F l m) * H l m + al ^ 2)) := by
    calc
      (H l (m + 1) * ((H l (m + 1) + F l (m + 1) * H l (m + 1) + al ^ 2) / H l (m + 1))) /
              (γ ^ 2 * ((F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) /
                (F l (m + 1) * H l (m + 1)))) -
            al ^ 2 / (F l m * H l m) -
          (al ^ 2 / γ ^ 2) *
            (1 / (al ^ 2 / (F l (m + 1) * H l (m + 1))) -
              (γ ^ 2 * ((F l m * H l m + al ^ 2 * (1 + H l m)) / (F l m * H l m))) /
                (H l m * ((H l m + F l m * H l m + al ^ 2) / H l m)))
          = ((H l (m + 1) * ((H l (m + 1) + F l (m + 1) * H l (m + 1) + al ^ 2) / H l (m + 1))) /
                (γ ^ 2 * ((F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) /
                  (F l (m + 1) * H l (m + 1)))) -
              (al ^ 2 / γ ^ 2) * (1 / (al ^ 2 / (F l (m + 1) * H l (m + 1))))) +
            (-al ^ 2 / (F l m * H l m) -
              (al ^ 2 / γ ^ 2) *
                (-(γ ^ 2 * ((F l m * H l m + al ^ 2 * (1 + H l m)) / (F l m * H l m))) /
                  (H l m * ((H l m + F l m * H l m + al ^ 2) / H l m)))) := by ring
      _ = ((1 - al ^ 2) * F l (m + 1) * H l (m + 1) ^ 2) /
            (γ ^ 2 * (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1)))) -
          ((1 - al ^ 2) * al ^ 2) / (F l m * ((1 + F l m) * H l m + al ^ 2)) := by
            rw [hs3_1, hs3_2]; ring
  rw [hstep3]
  have h1FH0 :
      (1 + F l m) * H l m =
        (al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * H l (m + 1)) := by
    rw [hH00_val]
    field_simp [hbm, hF l m, hden_H0, hH l (m + 1)]
  have hden_rw : (1 + F l m) * H l m + al ^ 2 = H l m + F l m * H l m + al ^ 2 := by ring
  have hden_rhs : bm ^ 2 * γ ^ 2 + F l m * γ ^ 2 + bm ^ 2 * F l m * H l (m + 1) ≠ 0 := by
    have hid :
        al ^ 2 * (bm ^ 2 * γ ^ 2 + F l m * γ ^ 2 + bm ^ 2 * F l m * H l (m + 1)) =
          bm ^ 2 * F l m * H l (m + 1) *
            ((al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * H l (m + 1)) + al ^ 2) := by
      field_simp [hbm, hF l m, hH l (m + 1)]
    intro hz
    have hprod := hid.symm
    rw [hz, mul_zero] at hprod
    have hden_b' :
        (al ^ 2 * γ ^ 2 * (bm ^ 2 + F l m)) / (bm ^ 2 * F l m * H l (m + 1)) + al ^ 2 ≠ 0 := by
      rw [← h1FH0, hden_rw]
      exact hne3
    exact hden_b' ((mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hbm) (hF l m)) (hH l (m + 1))))
  have hden_lhs_a : γ ^ 2 * (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hγ) hne1
  have htermA :
      ((1 - al ^ 2) * F l (m + 1) * H l (m + 1) ^ 2) /
          (γ ^ 2 * (F l (m + 1) * H l (m + 1) + al ^ 2 * (1 + H l (m + 1)))) =
        ((1 - al ^ 2) * bm ^ 2 * H l (m + 1)) /
          (bm ^ 2 * γ ^ 2 + F l m * γ ^ 2 + bm ^ 2 * F l m * H l (m + 1)) := by
    rw [div_eq_div_iff hden_lhs_a hden_rhs, hF01_val]
    field_simp [hF l m, hH l (m + 1), hden_F1]; ring
  have htermB :
      ((1 - al ^ 2) * al ^ 2) / (F l m * ((1 + F l m) * H l m + al ^ 2)) =
        ((1 - al ^ 2) * bm ^ 2 * H l (m + 1)) /
          (bm ^ 2 * γ ^ 2 + F l m * γ ^ 2 + bm ^ 2 * F l m * H l (m + 1)) := by
    have hden_lhs : F l m * ((1 + F l m) * H l m + al ^ 2) ≠ 0 := by
      rw [hden_rw]
      exact mul_ne_zero (hF l m) hne3
    rw [div_eq_div_iff hden_lhs hden_rhs, h1FH0]
    field_simp [hbm, hF l m, hH l (m + 1)]
  rw [htermA, htermB, sub_self]

end MainTheorems

section NonVacuity

private theorem neg_one_zpow_sq (n : ℤ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  have hsq : (-1 : ℂ) ^ ((2 : ℕ) : ℤ) = 1 := by norm_num
  rw [← zpow_natCast ((-1 : ℂ) ^ n) 2, ← zpow_mul, mul_comm n ((2 : ℕ) : ℤ), zpow_mul, hsq,
    one_zpow]

/-- Concrete non-vacuity witness over $\mathbb{C}$ for `theorem_dPsolutions_i` with
$\varepsilon_{1/2} = \mathrm{i}$, $\alpha_0 = \sqrt{2}$, $\beta_0 = 1$, and
$F_{l,m} = G_{l,m} = H_{l,m} = 1$. -/
theorem theorem_dPsolutions_i_nonvacuous :
    IsA6TranscendentSystem (Complex.I ^ 2) (Real.sqrt 2 : ℂ) 1
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      isAutonomousDKdV (-1) (dPSolutionA6 Complex.I (Real.sqrt 2 : ℂ) (fun _ _ ↦ 1)) := by
  have hI2 : (Complex.I ^ 2 : ℂ) = -1 := Complex.I_sq
  have hsqrt2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hα_sq : ∀ l : ℤ, (((Complex.I ^ 2) ^ l) * (Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    intro l
    rw [hI2, mul_pow, neg_one_zpow_sq, one_mul, hsqrt2]
  have hβ_sq : ∀ m : ℤ, (((Complex.I ^ 2) ^ m) * (1 : ℂ)) ^ 2 = 1 := by
    intro m
    rw [hI2, mul_one, neg_one_zpow_sq]
  have hsys :
      IsA6TranscendentSystem (Complex.I ^ 2) (Real.sqrt 2 : ℂ) 1
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isA6SystemL_iff]
      intro l m
      dsimp only
      rw [hα_sq (l + 1), hβ_sq m]
      norm_num
    · rw [isA6SystemM_iff]
      intro l m
      dsimp only
      rw [hα_sq l, hβ_sq m]
      norm_num
    · intro l m
      norm_num
  have hα₀ : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro hz
    rw [hz] at hsqrt2
    norm_num at hsqrt2
  have hsol := theorem_dPsolutions_i Complex.I_ne_zero hα₀ one_ne_zero
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hsys
  rw [hI2] at hsol
  exact ⟨hsys, hsol⟩

/-- Concrete non-vacuity witness over $\mathbb{C}$ for `theorem_dPsolutions_ii` with
$\varepsilon_{1/2} = \mathrm{i}$, $\alpha_0 = \beta_0 = \gamma = 1$, and
$F_{l,m} = G_{l,m} = H_{l,m} = 1$. -/
theorem theorem_dPsolutions_ii_nonvacuous :
    IsA5TranscendentSystem (Complex.I ^ 2) 1 1 1
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      isAutonomousDKdV (-1) (dPSolutionA5 Complex.I 1 1 (fun _ _ ↦ 1)) := by
  have hI2 : (Complex.I ^ 2 : ℂ) = -1 := Complex.I_sq
  have hα_sq : ∀ l : ℤ, (((Complex.I ^ 2) ^ l) * (1 : ℂ)) ^ 2 = 1 := by
    intro l
    rw [hI2, mul_one, neg_one_zpow_sq]
  have hβ_sq : ∀ m : ℤ, (((Complex.I ^ 2) ^ m) * (1 : ℂ)) ^ 2 = 1 := by
    intro m
    rw [hI2, mul_one, neg_one_zpow_sq]
  have hsys :
      IsA5TranscendentSystem (Complex.I ^ 2) 1 1 1
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isA5SystemL_iff]
      intro l m
      dsimp only
      rw [hβ_sq m, hI2]
      norm_num
    · rw [isA5SystemM_iff]
      intro l m
      dsimp only
      rw [hα_sq l, hβ_sq m]
      norm_num
    · intro l m
      rw [hα_sq l]
      norm_num
  have hsol := theorem_dPsolutions_ii Complex.I_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hsys
  rw [hI2] at hsol
  exact ⟨hsys, hsol⟩

end NonVacuity

end Papers.arxiv_2503_06013

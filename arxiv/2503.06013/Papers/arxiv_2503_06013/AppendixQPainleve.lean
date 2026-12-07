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
public import Papers.arxiv_2503_06013.PeriodicSolutions
public import Papers.arxiv_2503_06013.QPainleveEquations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $q$-Painlevé Correspondences (Appendix A) and Higher-Order Okubo Equations (Remarks 2.4–2.5)

This module formalizes the explicit variable and parameter correspondences (A.10)–(A.13) in
Appendix A relating the $A_6^{(1)}$- and $A_5^{(1)}$-surface type
discrete Painlevé systems of Lemma 2.1 to $q$-P$_{\mathrm{II}}$,
$q$-P$_{\mathrm{III}}^{D_7^{(1)}}$, $q$-P$_{\mathrm{IV}}$, and $q$-P$_{\mathrm{III}}$, as well
as Okubo's higher-order equations in Remarks 2.4 and 2.5, including both their $h = 1$
specializations and general-$h$ algebraic
correspondences from `IsHigherOrderA7ODE` and `IsHigherOrderA6System`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `isA6SystemL_iff_isQPII`: correspondence (A.10) between `IsA6SystemL` and `isQPII`.
- `isA6SystemM_iff_isQPIII_D7`: correspondence (A.11) between `IsA6SystemM` and `isQPIII_D7`.
- `isA5SystemL_and_relH_iff_isQPIV`, `isQPIV_of_isA5TranscendentSystem`: correspondence (A.12)
  between `IsA5SystemL` (with $H_{l,m} = \alpha_l^2 / (F_{l,m} G_{l,m})$) and `IsQPIV`.
- `isA5SystemM_iff_isQPIII`: correspondence (A.13) between `IsA5SystemM` and `isQPIII`.
- `isOkubo1`, `isOkubo1_iff`, `isOkubo1_one_iff_isQPI_A7`, `okubo1Param_step`,
  `okubo1Param_ne_zero`, `isOkubo1_of_isHigherOrderA7ODE`: Remark 2.4 equation (2.25), $h = 1$
  equivalence with $q$-P$_{\mathrm{I}}(A_7^{(1)})$, parameter evolution
  $t_{n+1} = \varepsilon^2 t_n$, and general-$h$ reduction from `IsHigherOrderA7ODE`.
- `isOkubo2`, `isOkubo2_iff`, `isOkubo2_one_iff_isQPII`, `isOkubo2_one_unit_iff_isQPI_A6`,
  `okubo2Param_step`, `okubo2Param_ne_zero`, `isOkubo2_of_isHigherOrderA6System`: Remark 2.5
  equation (2.26), $h = 1$ equivalence (2.27a)–(2.27b) with $q$-P$_{\mathrm{II}}$ and
  $q$-P$_{\mathrm{I}}(A_6^{(1)})$, parameter evolution $t_{n+1} = \varepsilon t_n$, and
  general-$h$ ($c = 1$) reduction from `IsHigherOrderA6System`.

## Source correspondence

- `\label{appendix:qP_list}`: `isA6SystemL_iff_isQPII`, `isA6SystemM_iff_isQPIII_D7`,
  `isA5SystemL_and_relH_iff_isQPIV`, `isQPIV_of_isA5TranscendentSystem`,
  `isA5SystemM_iff_isQPIII`
- `\label{eqn:Okubo_1}` (Remark 2.4): `isOkubo1`, `isOkubo1_iff`,
  `isOkubo1_one_iff_isQPI_A7`, `okubo1Param_step`, `okubo1Param_ne_zero`,
  `isOkubo1_of_isHigherOrderA7ODE`
- `\label{eqn:Okubo_2}` (Remark 2.5): `isOkubo2`, `isOkubo2_iff`,
  `isOkubo2_one_iff_isQPII`, `isOkubo2_one_unit_iff_isQPI_A6`, `okubo2Param_step`,
  `okubo2Param_ne_zero`, `isOkubo2_of_isHigherOrderA6System`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section Correspondences

variable {K : Type*} [Field K]

/-- **Correspondence (A.10)**: the $l$-direction system `IsA6SystemL` of Lemma 2.1 (i) is
equivalent for each fixed $m \in \mathbb{Z}$ to $q$-P$_{\mathrm{II}}$ under
$f_l = F_{l,m}$, $g_l = G_{l,m}$, $t_l = \alpha_{l+1}^2$, $c_1 = \beta_m^2$. -/
theorem isA6SystemL_iff_isQPII (ε α₀ β₀ : K) (F G : ℤ → ℤ → K) :
    IsA6SystemL ε α₀ β₀ F G ↔
      ∀ m : ℤ,
        isQPII ((ε ^ m * β₀) ^ 2) (fun l ↦ (ε ^ (l + 1) * α₀) ^ 2)
          (fun l ↦ F l m) (fun l ↦ G l m) := by
  rw [isA6SystemL_iff]
  simp only [isQPII_iff]
  exact ⟨fun h m l ↦ h l m, fun h l m ↦ h m l⟩

/-- **Correspondence (A.11)**: for nonvanishing $G, H$ with $G_{l,m} + 1 \neq 0$,
$H_{l,m+1} + \alpha_l^2 \neq 0$, and $\beta_m^2 H_{l,m+1} + \alpha_l^2 \neq 0$, the
$m$-direction system `IsA6SystemM` of Lemma 2.1 (i) is equivalent for each fixed $l \in \mathbb{Z}$
to $q$-P$_{\mathrm{III}}^{D_7^{(1)}}$ under $f_n = 1 / H_{l, -n + 1}$,
$g_n = 1 / G_{l, -n + 1}$, $t_n = \beta_{-n}^2 / \alpha_l^2$, $c_1 = 1 / \alpha_l^2$. -/
theorem isA6SystemM_iff_isQPIII_D7 {ε α₀ β₀ : K} (hε : ε ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0)
    {G H : ℤ → ℤ → K}
    (hG : ∀ l m : ℤ, G l m ≠ 0) (hG1 : ∀ l m : ℤ, G l m + 1 ≠ 0)
    (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hHa : ∀ l m : ℤ, H l (m + 1) + (ε ^ l * α₀) ^ 2 ≠ 0)
    (hden : ∀ l m : ℤ,
      ((ε ^ m * β₀) ^ 2 * H l (m + 1) + (ε ^ l * α₀) ^ 2) ≠ 0) :
    IsA6SystemM ε α₀ β₀ G H ↔
      ∀ l : ℤ,
        isQPIII_D7 (1 / (ε ^ l * α₀) ^ 2)
          (fun n ↦ (ε ^ (-n) * β₀) ^ 2 / (ε ^ l * α₀) ^ 2)
          (fun n ↦ 1 / H l (-n + 1)) (fun n ↦ 1 / G l (-n + 1)) := by
  rw [isA6SystemM_iff]
  simp only [isQPIII_D7_iff]
  have hα : ∀ l : ℤ, ε ^ l * α₀ ≠ 0 := fun l ↦ mul_ne_zero (zpow_ne_zero l hε) hα₀
  have hβ : ∀ m : ℤ, ε ^ m * β₀ ≠ 0 := fun m ↦ mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have h1_ne : ∀ l k : ℤ, 1 + (1 / (ε ^ l * α₀) ^ 2)⁻¹ * (1 / H l (k + 1)) ≠ 0 := by
    intro l k
    have hαl := hα l
    have hH1 := hH l (k + 1)
    field_simp [hαl, hH1]
    intro hz
    apply hHa l k
    have hz' : H l (k + 1) + (ε ^ l) ^ 2 * α₀ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right hH1
    linear_combination hz'
  constructor
  · intro hsys l n
    have hidx : -(n + 1) + 1 = -n := by ring
    simp only [hidx]
    obtain ⟨hM1, hM2⟩ := hsys l (-n)
    constructor
    · rw [one_div_mul_one_div (H l (-n)) (H l (-n + 1)), mul_comm (H l (-n)), hM2]
      field_simp [hα l, hG l (-n), hG1 l (-n), hH l (-n), hH l (-n + 1)]
    · rw [one_div_mul_one_div (G l (-n)) (G l (-n + 1)), mul_comm (G l (-n)), hM1]
      field_simp [hα l, hβ (-n), hG l (-n), hG l (-n + 1), hH l (-n), hH l (-n + 1),
        hHa l (-n), hden l (-n), h1_ne l (-n)]
  · intro hqp l m
    have hq := hqp l (-m)
    have hidx1 : -(-m) = m := neg_neg m
    have hidx2 : -(-m + 1) + 1 = m := by ring
    simp only [hidx1, hidx2] at hq
    obtain ⟨hE1, hE2⟩ := hq
    constructor
    · have hE2' := (eq_div_iff (mul_ne_zero (one_div_ne_zero (hH l (m + 1))) (h1_ne l m))).mp hE2
      rw [eq_div_iff (mul_ne_zero (hH l (m + 1)) (hden l m))]
      field_simp [hα l, hβ m, hG l m, hG l (m + 1), hH l (m + 1), h1_ne l m] at hE2' ⊢
      linear_combination -hE2'
    · have hE1' := (eq_div_iff (pow_ne_zero 2 (one_div_ne_zero (hG l m)))).mp hE1
      rw [eq_div_iff (mul_ne_zero (hG l m) (hG1 l m))]
      field_simp [hα l, hG l m, hG1 l m, hH l m, hH l (m + 1)] at hE1' ⊢
      linear_combination -hE1'

/-- **Correspondence (A.12)** (equivalence): under nonvanishing parameters, fields $F, G, H$, and
cyclic denominators $1 + F + F G$, $1 + G + G H$, $1 + H + H F$, the $l$-direction system
`IsA5SystemL` together with $H_{l,m} = \alpha_l^2 / (F_{l,m} G_{l,m})$ is equivalent to
$q$-P$_{\mathrm{IV}}$ for every fixed $m \in \mathbb{Z}$ under $f_l = F_{l,m} / \beta_m$,
$g_l = \gamma G_{l,m}$, $h_l = (\beta_m / (\varepsilon \gamma)) H_{l,m}$,
$t_l = \alpha_l / \varepsilon^{1/2}$, $c_1 = \beta_m$, $c_2 = 1 / \gamma$,
$c_3 = \varepsilon \gamma / \beta_m$, $q = \varepsilon = \varepsilon_{1/2}^2$. -/
theorem isA5SystemL_and_relH_iff_isQPIV {ε_half α₀ β₀ γ : K}
    (hε_half : ε_half ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F G H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hcycF : ∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0)
    (hcycG : ∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0)
    (hcycH : ∀ l m : ℤ, 1 + H l m + H l m * F l m ≠ 0) :
    (IsA5SystemL (ε_half ^ 2) β₀ γ F G H ∧
        ∀ l m : ℤ, H l m = ((ε_half ^ 2) ^ l * α₀) ^ 2 / (F l m * G l m)) ↔
      ∀ m : ℤ,
        IsQPIV (ε_half ^ 2) ((ε_half ^ 2) ^ m * β₀) (1 / γ)
          ((ε_half ^ 2) * γ / ((ε_half ^ 2) ^ m * β₀))
          (fun l ↦ ((ε_half ^ 2) ^ l * α₀) / ε_half)
          (fun l ↦ F l m / ((ε_half ^ 2) ^ m * β₀))
          (fun l ↦ γ * G l m)
          (fun l ↦ (((ε_half ^ 2) ^ m * β₀) / ((ε_half ^ 2) * γ)) * H l m) := by
  have hε : ε_half ^ 2 ≠ 0 := pow_ne_zero 2 hε_half
  have hβ : ∀ m : ℤ, (ε_half ^ 2) ^ m * β₀ ≠ 0 := fun m ↦ mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have hdenF : ∀ l m : ℤ,
      1 + ((ε_half ^ 2) ^ m * β₀) * (F l m / ((ε_half ^ 2) ^ m * β₀)) *
        ((1 / γ) * (γ * G l m) + 1) = 1 + F l m + F l m * G l m := fun l m ↦ by
    field_simp [hγ, hβ m]; ring
  have hdenG : ∀ l m : ℤ,
      1 + (1 / γ) * (γ * G l m) *
        (((ε_half ^ 2) * γ / ((ε_half ^ 2) ^ m * β₀)) *
          ((((ε_half ^ 2) ^ m * β₀) / ((ε_half ^ 2) * γ)) * H l m) + 1) =
        1 + G l m + G l m * H l m := fun l m ↦ by
    field_simp [hε, hγ, hβ m]; ring
  have hdenH : ∀ l m : ℤ,
      1 + ((ε_half ^ 2) * γ / ((ε_half ^ 2) ^ m * β₀)) *
        ((((ε_half ^ 2) ^ m * β₀) / ((ε_half ^ 2) * γ)) * H l m) *
        (((ε_half ^ 2) ^ m * β₀) * (F l m / ((ε_half ^ 2) ^ m * β₀)) + 1) =
        1 + H l m + H l m * F l m := fun l m ↦ by
    field_simp [hε, hγ, hβ m]; ring
  constructor
  · rintro ⟨hsysL, hrelH⟩ m
    refine
      { paramRel := by field_simp [hε, hγ, hβ m]
        varRel := fun l ↦ by
          rw [hrelH l m]; field_simp [hε_half, hε, hγ, hβ m, hF l m, hG l m]
        eqF := fun l ↦ by
          obtain ⟨hL1, _, _⟩ := (isA5SystemL_iff _ _ _ _ _ _).mp hsysL l m
          have hL1' := (div_eq_iff (hG l m)).mp hL1
          rw [hdenF l m, eq_div_iff (hcycF l m)]
          field_simp [hε, hγ, hβ m, hG l m, hcycF l m] at hL1' ⊢; linear_combination hL1'
        eqG := fun l ↦ by
          obtain ⟨_, hL2, _⟩ := (isA5SystemL_iff _ _ _ _ _ _).mp hsysL l m
          have hL2' := (div_eq_iff (hH l m)).mp hL2
          rw [hdenG l m, eq_div_iff (hcycG l m)]
          field_simp [hε, hγ, hβ m, hH l m, hcycG l m] at hL2' ⊢; linear_combination hL2'
        eqH := fun l ↦ by
          obtain ⟨_, _, hL3⟩ := (isA5SystemL_iff _ _ _ _ _ _).mp hsysL l m
          have hL3' := (div_eq_iff (hF l m)).mp hL3
          rw [hdenH l m, eq_div_iff (hcycH l m)]
          field_simp [hε, hγ, hβ m, hF l m, hcycH l m] at hL3' ⊢; linear_combination hL3' }
  · intro hqp
    refine ⟨?_, ?_⟩
    · rw [isA5SystemL_iff]
      intro l m
      refine ⟨?_, ?_, ?_⟩
      · have hE := (hqp m).eqF l; rw [hdenF l m] at hE
        have hE' := (eq_div_iff (hcycF l m)).mp hE
        rw [eq_div_iff (hcycF l m)]
        field_simp [hε, hγ, hβ m, hG l m] at hE' ⊢; linear_combination hE'
      · have hE := (hqp m).eqG l; rw [hdenG l m] at hE
        have hE' := (eq_div_iff (hcycG l m)).mp hE
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hγ) (hcycG l m))]
        field_simp [hε, hγ, hβ m, hH l m] at hE' ⊢; linear_combination hE'
      · have hE := (hqp m).eqH l; rw [hdenH l m] at hE
        have hE' := (eq_div_iff (hcycH l m)).mp hE
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 (hβ m)) (hcycH l m))]
        field_simp [hε, hγ, hβ m, hF l m] at hE' ⊢; linear_combination hE'
    · intro l m
      have hvar := (hqp m).varRel l
      rw [eq_div_iff (mul_ne_zero (hF l m) (hG l m))]
      field_simp [hε_half, hε, hγ, hβ m] at hvar; linear_combination hvar

/-- **Correspondence (A.12)**: an $A_5^{(1)}$-surface type discrete Painlevé transcendent
$(F_{l,m}, G_{l,m}, H_{l,m})$ yields for each fixed $m \in \mathbb{Z}$ a solution of
$q$-P$_{\mathrm{IV}}$ under $f_l = F_{l,m} / \beta_m$, $g_l = \gamma G_{l,m}$,
$h_l = (\beta_m / (\varepsilon \gamma)) H_{l,m}$, $t_l = \alpha_l / \varepsilon^{1/2}$,
$c_1 = \beta_m$, $c_2 = 1 / \gamma$, $c_3 = \varepsilon \gamma / \beta_m$,
$q = \varepsilon = \varepsilon_{1/2}^2$. -/
theorem isQPIV_of_isA5TranscendentSystem {ε_half α₀ β₀ γ : K}
    (hε_half : ε_half ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F G H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hcycF : ∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0)
    (hcycG : ∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0)
    (hcycH : ∀ l m : ℤ, 1 + H l m + H l m * F l m ≠ 0)
    (hsys : IsA5TranscendentSystem (ε_half ^ 2) α₀ β₀ γ F G H) (m : ℤ) :
    IsQPIV (ε_half ^ 2) ((ε_half ^ 2) ^ m * β₀) (1 / γ)
      ((ε_half ^ 2) * γ / ((ε_half ^ 2) ^ m * β₀))
      (fun l ↦ ((ε_half ^ 2) ^ l * α₀) / ε_half)
      (fun l ↦ F l m / ((ε_half ^ 2) ^ m * β₀))
      (fun l ↦ γ * G l m)
      (fun l ↦ (((ε_half ^ 2) ^ m * β₀) / ((ε_half ^ 2) * γ)) * H l m) :=
  ((isA5SystemL_and_relH_iff_isQPIV hε_half hα₀ hβ₀ hγ hF hG hH hcycF hcycG hcycH).mp
    ⟨hsys.sysL, hsys.relH⟩) m

/-- **Correspondence (A.13)**: for nonvanishing $F, H$ with $1 + F_{l,m} \neq 0$,
$1 + H_{l,m+1} \neq 0$, $\beta_m^2 + F_{l,m} \neq 0$, and
$\gamma^2 + \beta_m^2 H_{l,m+1} \neq 0$, the $m$-direction system `IsA5SystemM` of
Lemma 2.1 (ii) is equivalent for each fixed $l \in \mathbb{Z}$ to $q$-P$_{\mathrm{III}}$ under
$f_n = \gamma / (\beta_{-n} H_{l, -n + 1})$, $g_n = \beta_{-n + 1} / F_{l, -n + 1}$,
$t_n = \gamma / \beta_{-n}$, $c_1 = \varepsilon / \alpha_l^2$, $c_2 = 1 / \gamma$. -/
theorem isA5SystemM_iff_isQPIII {ε α₀ β₀ γ : K}
    (hε : ε ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hF1 : ∀ l m : ℤ, 1 + F l m ≠ 0)
    (hH : ∀ l m : ℤ, H l m ≠ 0) (hH1 : ∀ l m : ℤ, 1 + H l m ≠ 0)
    (hBF : ∀ l m : ℤ, (ε ^ m * β₀) ^ 2 + F l m ≠ 0)
    (hden : ∀ l m : ℤ, γ ^ 2 + (ε ^ m * β₀) ^ 2 * H l (m + 1) ≠ 0) :
    IsA5SystemM ε α₀ β₀ γ F H ↔
      ∀ l : ℤ,
        isQPIII (ε / (ε ^ l * α₀) ^ 2) (1 / γ)
          (fun n ↦ γ / (ε ^ (-n) * β₀))
          (fun n ↦ γ / ((ε ^ (-n) * β₀) * H l (-n + 1)))
          (fun n ↦ (ε ^ (-n + 1) * β₀) / F l (-n + 1)) := by
  rw [isA5SystemM_iff]
  simp only [isQPIII_iff]
  have hα : ∀ l : ℤ, ε ^ l * α₀ ≠ 0 := fun l ↦ mul_ne_zero (zpow_ne_zero l hε) hα₀
  have hβ : ∀ m : ℤ, ε ^ m * β₀ ≠ 0 := fun m ↦ mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have hpow : ∀ k : ℤ, ε ^ (k + 1) = ε ^ k * ε := fun k ↦ zpow_add_one₀ hε k
  have hpow_sub : ∀ k : ℤ, ε ^ k = ε ^ (k - 1) * ε := fun k ↦ by
    simpa [sub_add_cancel] using zpow_add_one₀ hε (k - 1)
  have hden_f : ∀ l k : ℤ,
      (1 / γ) * (γ / (ε ^ k * β₀)) + (ε ^ k * β₀) / F l k ≠ 0 := by
    intro l k
    have h : (1 / γ) * (γ / (ε ^ k * β₀)) + (ε ^ k * β₀) / F l k =
        ((ε ^ k * β₀) ^ 2 + F l k) / ((ε ^ k * β₀) * F l k) := by
      field_simp [hγ, hβ k, hF l k]; ring
    rw [h]; exact div_ne_zero (hBF l k) (mul_ne_zero (hβ k) (hF l k))
  have hden_g : ∀ l k : ℤ,
      γ / (ε ^ k * β₀) + γ / ((ε ^ k * β₀) * H l (k + 1)) ≠ 0 := by
    intro l k
    have h : γ / (ε ^ k * β₀) + γ / ((ε ^ k * β₀) * H l (k + 1)) =
        γ * (1 + H l (k + 1)) / ((ε ^ k * β₀) * H l (k + 1)) := by
      field_simp [hβ k, hH l (k + 1)]; ring
    rw [h]; exact div_ne_zero (mul_ne_zero hγ (hH1 l (k + 1))) (mul_ne_zero (hβ k) (hH l (k + 1)))
  constructor
  · intro hsys l n
    simp only [show -(n + 1) + 1 = -n by ring]
    obtain ⟨hM1, hM2⟩ := hsys l (-n)
    have hH1_1'' : H l (-n + 1) + 1 ≠ 0 := fun hz ↦ hH1 l (-n + 1) (by linear_combination hz)
    constructor
    · have hprod1 :
          γ / (ε ^ (-(n + 1)) * β₀ * H l (-n)) * (γ / (ε ^ (-n) * β₀ * H l (-n + 1))) =
            γ ^ 2 / (ε ^ (-n - 1) * β₀ * (ε ^ (-n) * β₀) * (H l (-n + 1) * H l (-n))) := by
        rw [show -(n + 1) = -n - 1 by ring]; ring
      rw [hprod1, hM2, hpow_sub (-n)]
      field_simp [hε, hγ, hα l, hβ (-n - 1), hF l (-n), hF1 l (-n), hH l (-n),
        hH l (-n + 1), hBF l (-n), hden_f l (-n)]
      ring
    · have hprod2 :
          ε ^ (-n) * β₀ / F l (-n) * (ε ^ (-n + 1) * β₀ / F l (-n + 1)) =
            (ε ^ (-n) * β₀) * (ε ^ (-n + 1) * β₀) / (F l (-n + 1) * F l (-n)) := by ring
      rw [hprod2, hM1, hpow (-n)]
      field_simp [hε, hγ, hα l, hβ (-n), hF l (-n), hF l (-n + 1), hH l (-n),
        hH l (-n + 1), hH1 l (-n + 1), hH1_1'', hden l (-n), hden_g l (-n)]
      ring
  · intro hqp l m
    have hq := hqp l (-m)
    simp only [neg_neg, show -(-m + 1) + 1 = m by ring] at hq
    simp only [show -(-m + 1) = m - 1 by ring] at hq
    obtain ⟨hE1, hE2⟩ := hq
    have hHm1' : H l (m + 1) + 1 ≠ 0 := fun hz ↦ hH1 l (m + 1) (by linear_combination hz)
    have hBFm' : F l m + (ε ^ (m - 1)) ^ 2 * β₀ ^ 2 * ε ^ 2 ≠ 0 := fun hz ↦
      hBF l m (by rw [hpow_sub m]; linear_combination hz)
    constructor
    · rw [eq_div_iff (mul_ne_zero (hH l (m + 1)) (hden l m))]
      rw [hpow m] at hE2
      field_simp [hε, hγ, hα l, hβ m, hF l m, hF l (m + 1), hH l (m + 1),
        hH1 l (m + 1), hHm1', hden_g l m] at hE2
      linear_combination -hE2
    · rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hβ m)) (hF l m)) (hF1 l m))]
      rw [hpow_sub m] at hE1 ⊢
      field_simp [hε, hγ, hα l, hβ (m - 1), hF l m, hF1 l m, hH l m,
        hH l (m + 1), hden_f l m, hBFm'] at hE1 ⊢
      linear_combination -hE1

end Correspondences

section OkuboHelpers

private theorem finset_prod_ne_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem prod_range_comm (A B : ℕ) (f : ℕ → ℕ → ℂ) :
    (∏ k ∈ Finset.range A, ∏ r ∈ Finset.range B, f k r) =
      ∏ r ∈ Finset.range B, ∏ k ∈ Finset.range A, f k r := by
  induction A with
  | zero => simp
  | succ A ih => simp only [Finset.prod_range_succ, ih, Finset.prod_mul_distrib]

private theorem prod_Q_mul_R {h : ℕ} (hh : 1 ≤ h) (X : ℤ → ℂ) (m : ℤ) :
    (∏ k ∈ Finset.range (h - 1), X (m + 2 * (k : ℤ) + 2)) *
        (∏ k ∈ Finset.range h, X (m + 2 * (k : ℤ) + 1)) =
      ∏ r ∈ Finset.range (2 * h - 1), X (m + (r : ℤ) + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, h = d + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
    have h2 : 2 * (d + 1 + 1) - 1 = ((2 * (d + 1) - 1) + 1) + 1 := by omega
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    conv_rhs => rw [h2, Finset.prod_range_succ, Finset.prod_range_succ]
    have hidx1 : m + ((2 * (d + 1) - 1 : ℕ) : ℤ) + 1 = m + 2 * (d : ℤ) + 2 := by omega
    have hidx2 :
        m + (((2 * (d + 1) - 1) + 1 : ℕ) : ℤ) + 1 = m + 2 * ((d + 1 : ℕ) : ℤ) + 1 := by omega
    rw [hidx1, hidx2]
    calc
      ((∏ k ∈ Finset.range d, X (m + 2 * (k : ℤ) + 2)) * X (m + 2 * (d : ℤ) + 2)) *
          ((∏ k ∈ Finset.range (d + 1), X (m + 2 * (k : ℤ) + 1)) *
            X (m + 2 * ((d + 1 : ℕ) : ℤ) + 1)) =
        ((∏ k ∈ Finset.range d, X (m + 2 * (k : ℤ) + 2)) *
          (∏ k ∈ Finset.range (d + 1), X (m + 2 * (k : ℤ) + 1))) *
          X (m + 2 * (d : ℤ) + 2) * X (m + 2 * ((d + 1 : ℕ) : ℤ) + 1) := by ring
      _ = (∏ r ∈ Finset.range (2 * (d + 1) - 1), X (m + (r : ℤ) + 1)) *
            X (m + 2 * (d : ℤ) + 2) * X (m + 2 * ((d + 1 : ℕ) : ℤ) + 1) := by rw [ih (by omega)]

private theorem prod_Q_mul_R_shift {h : ℕ} (hh : 1 ≤ h) (X : ℤ → ℂ) (n : ℤ) :
    (∏ k ∈ Finset.range h,
        ((∏ i ∈ Finset.range (h - 1), X (n + 2 * (k : ℤ) + 1 + 2 * (i : ℤ) + 2)) *
          (∏ i ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1 + 2 * (i : ℤ) + 1)))) =
      ∏ r ∈ Finset.range (2 * h - 1),
        (∏ k ∈ Finset.range h, X (n + (r : ℤ) + 1 + 2 * (k : ℤ) + 1)) := by
  calc
    (∏ k ∈ Finset.range h,
        ((∏ i ∈ Finset.range (h - 1), X (n + 2 * (k : ℤ) + 1 + 2 * (i : ℤ) + 2)) *
          (∏ i ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1 + 2 * (i : ℤ) + 1)))) =
      ∏ k ∈ Finset.range h,
        ∏ r ∈ Finset.range (2 * h - 1), X (n + 2 * (k : ℤ) + 1 + (r : ℤ) + 1) :=
      Finset.prod_congr rfl fun k _ ↦ prod_Q_mul_R hh X (n + 2 * (k : ℤ) + 1)
    _ = ∏ r ∈ Finset.range (2 * h - 1),
          ∏ k ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1 + (r : ℤ) + 1) :=
      prod_range_comm _ _ _
    _ = ∏ r ∈ Finset.range (2 * h - 1),
          ∏ k ∈ Finset.range h, X (n + (r : ℤ) + 1 + 2 * (k : ℤ) + 1) := by
      refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1; ring

private theorem prod_range_shift_zero (f : ℤ → ℂ) (n : ℤ) (M : ℕ) :
    (∏ k ∈ Finset.range (M + 1), f (n + (k : ℤ))) =
      (∏ k ∈ Finset.range M, f (n + (k : ℤ) + 1)) * f n := by
  rw [Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1; push_cast; ring
  · congr 1; ring

private theorem prod_range_shift_succ (f : ℤ → ℂ) (n : ℤ) (M : ℕ) :
    (∏ k ∈ Finset.range (M + 1), f (n + 1 + (k : ℤ))) =
      (∏ k ∈ Finset.range M, f (n + (k : ℤ) + 1)) * f (n + 1 + (M : ℤ)) := by
  rw [Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1; ring

end OkuboHelpers

section HigherOrderRemarks

variable {K : Type*} [Field K]

/-- **Remark 2.4** (Equation (2.25)): Okubo's higher-order generalization of
$q$-P$_{\mathrm{I}}(A_7^{(1)})$,
$x_{l+2h} x_l = t_l \prod_{k=1}^{2h-1} (x_{l+k} + 1) / x_{l+k}^2$. -/
def isOkubo1 (h : ℕ) (t x : ℤ → K) : Prop :=
  ∀ l : ℤ,
    x (l + 2 * (h : ℤ)) * x l =
      t l * ∏ k ∈ Finset.range (2 * h - 1),
        (x (l + (k : ℤ) + 1) + 1) / x (l + (k : ℤ) + 1) ^ 2

/-- Unfolding lemma for `isOkubo1`. -/
theorem isOkubo1_iff (h : ℕ) (t x : ℤ → K) :
    isOkubo1 h t x ↔
      ∀ l : ℤ,
        x (l + 2 * (h : ℤ)) * x l =
          t l * ∏ k ∈ Finset.range (2 * h - 1),
            (x (l + (k : ℤ) + 1) + 1) / x (l + (k : ℤ) + 1) ^ 2 :=
  Iff.rfl

/-- For $h = 1$, `isOkubo1 1 t x` is equivalent to $q$-P$_{\mathrm{I}}(A_7^{(1)})$ with parameter
$l \mapsto 1 / t_{l - 1}$. -/
theorem isOkubo1_one_iff_isQPI_A7 {t x : ℤ → K} (ht : ∀ l : ℤ, t l ≠ 0) (hx : ∀ l : ℤ, x l ≠ 0) :
    isOkubo1 1 t x ↔ isQPI_A7 (fun l ↦ 1 / t (l - 1)) x := by
  rw [isOkubo1_iff, isQPI_A7_iff]
  simp only [Nat.add_one_sub_one, Finset.range_one, Finset.prod_singleton,
    Nat.cast_one, mul_one, Nat.cast_zero, add_zero]
  exact ⟨fun hok l ↦ by
      have h := hok (l - 1)
      rw [show l - 1 + 2 = l + 1 by ring, show l - 1 + 1 = l by ring] at h
      rw [h]; field_simp [ht (l - 1), hx l],
    fun hqp l ↦ by
      have h := hqp (l + 1)
      rw [show l + 1 + 1 = l + 2 by ring, show l + 1 - 1 = l by ring] at h
      rw [h]; field_simp [ht l, hx (l + 1)]⟩

/-- **Remark 2.4** (parameter evolution): for $h \ge 1$ and $\gamma_{n+2h} = \varepsilon \gamma_n$,
the parameter $t_n = -\varepsilon \prod_{k=0}^{2h-1} \gamma_{n+k}^2$ satisfies
$t_{n+1} = \varepsilon^2 t_n$. -/
theorem okubo1Param_step {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ : ℤ → ℂ}
    (hγ : ∀ n : ℤ, γ (n + 2 * (h : ℤ)) = ε * γ n) (n : ℤ) :
    (-ε * ∏ k ∈ Finset.range (2 * h), γ (n + 1 + (k : ℤ)) ^ 2) =
      ε ^ 2 * (-ε * ∏ k ∈ Finset.range (2 * h), γ (n + (k : ℤ)) ^ 2) := by
  have h2h : 2 * h = (2 * h - 1) + 1 := by omega
  have htop : n + 1 + ((2 * h - 1 : ℕ) : ℤ) = n + 2 * (h : ℤ) := by omega
  rw [h2h, prod_range_shift_succ (fun m ↦ γ m ^ 2) n (2 * h - 1),
    prod_range_shift_zero (fun m ↦ γ m ^ 2) n (2 * h - 1), htop, hγ n]
  ring

/-- Nonvanishing of $t_n = -\varepsilon \prod_{k=0}^{2h-1} \gamma_{n+k}^2$ when $\varepsilon \neq 0$
and $\gamma_n \neq 0$ for all $n$. -/
theorem okubo1Param_ne_zero (h : ℕ) {ε : ℂ} (hε : ε ≠ 0) {γ : ℤ → ℂ}
    (hγ : ∀ n : ℤ, γ n ≠ 0) (n : ℤ) :
    (-ε * ∏ k ∈ Finset.range (2 * h), γ (n + (k : ℤ)) ^ 2) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hε)
    (finset_prod_ne_zero _ fun _ _ ↦ pow_ne_zero 2 (hγ _))

/-- **Remark 2.4** (general $h \ge 1$): if $X_n$ solves the higher-order $A_7^{(1)}$-surface
type ODE `IsHigherOrderA7ODE h ε γ X` with nowhere-vanishing $\gamma_n, X_n$, then
$x_n = \gamma_n \prod_{k=0}^{2h-2} X_{n+k+1}$ solves `isOkubo1 h` with parameter
$t_n = -\varepsilon \prod_{k=0}^{2h-1} \gamma_{n+k}^2$. -/
theorem isOkubo1_of_isHigherOrderA7ODE {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ X : ℤ → ℂ}
    (hγ : ∀ n : ℤ, γ n ≠ 0) (hX : ∀ n : ℤ, X n ≠ 0)
    (hode : IsHigherOrderA7ODE h ε γ X) :
    isOkubo1 h
      (fun n ↦ -ε * ∏ k ∈ Finset.range (2 * h), γ (n + (k : ℤ)) ^ 2)
      (fun n ↦ γ n * ∏ k ∈ Finset.range (2 * h - 1), X (n + (k : ℤ) + 1)) := by
  rw [isOkubo1_iff]
  intro n
  obtain ⟨hγ_step, hX_eq⟩ := (isHigherOrderA7ODE_iff h ε γ X).mp hode
  set P : ℤ → ℂ := fun m ↦ ∏ k ∈ Finset.range (2 * h - 1), X (m + (k : ℤ) + 1)
  have hP_ne : ∀ m : ℤ, P m ≠ 0 := fun m ↦ finset_prod_ne_zero _ fun _ _ ↦ hX _
  have hterm : ∀ j ∈ Finset.range (2 * h - 1),
      (γ (n + (j : ℤ) + 1) * P (n + (j : ℤ) + 1) + 1) /
          (γ (n + (j : ℤ) + 1) * P (n + (j : ℤ) + 1)) ^ 2 =
        (-X (n + 2 * (h : ℤ) + (j : ℤ) + 1) * X (n + (j : ℤ) + 1)) /
          γ (n + (j : ℤ) + 1) ^ 2 := by
    intro j _
    set m : ℤ := n + (j : ℤ) + 1
    have hm := hX_eq m
    change X (m + 2 * (h : ℤ)) * X m = -(1 / P m) * (1 / P m + γ m) at hm
    have hshift : m + 2 * (h : ℤ) = n + 2 * (h : ℤ) + (j : ℤ) + 1 := by dsimp [m]; ring
    rw [hshift] at hm
    have hnum : γ m * P m + 1 = -P m ^ 2 * (X (n + 2 * (h : ℤ) + (j : ℤ) + 1) * X m) := by
      rw [hm]; field_simp [hP_ne m]; ring
    rw [hnum]; field_simp [hγ m, hP_ne m]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hneg : (∏ _j ∈ Finset.range (2 * h - 1), (-1 : ℂ)) = -1 := by
    rw [Finset.prod_const, Finset.card_range]
    have hodd : Odd (2 * h - 1) := ⟨h - 1, by omega⟩
    exact hodd.neg_one_pow
  have hneg_prod :
      (∏ j ∈ Finset.range (2 * h - 1), -X (n + 2 * (h : ℤ) + (j : ℤ) + 1)) =
        -P (n + 2 * (h : ℤ)) := by
    have hsplit : ∀ j ∈ Finset.range (2 * h - 1),
        -X (n + 2 * (h : ℤ) + (j : ℤ) + 1) = (-1 : ℂ) * X (n + 2 * (h : ℤ) + (j : ℤ) + 1) :=
      fun _ _ ↦ (neg_one_mul _).symm
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, hneg]; ring
  have h2h : 2 * h = (2 * h - 1) + 1 := by omega
  have hγ_den_ne : (∏ j ∈ Finset.range (2 * h - 1), γ (n + (j : ℤ) + 1) ^ 2) ≠ 0 :=
    finset_prod_ne_zero _ fun _ _ ↦ pow_ne_zero 2 (hγ _)
  change (γ (n + 2 * (h : ℤ)) * P (n + 2 * (h : ℤ))) * (γ n * P n) =
    (-ε * ∏ k ∈ Finset.range (2 * h), γ (n + (k : ℤ)) ^ 2) *
      (((∏ j ∈ Finset.range (2 * h - 1), -X (n + 2 * (h : ℤ) + (j : ℤ) + 1)) * P n) /
        ∏ j ∈ Finset.range (2 * h - 1), γ (n + (j : ℤ) + 1) ^ 2)
  rw [hγ_step n, hneg_prod]
  conv_rhs => rw [h2h, prod_range_shift_zero (fun m ↦ γ m ^ 2) n (2 * h - 1)]
  field_simp [hγ_den_ne]
  simp only [Nat.add_sub_cancel]

/-- **Remark 2.5** (Equation (2.26)): Okubo's higher-order generalization of
$q$-P$_{\mathrm{I}}(A_6^{(1)})$,
$x_{l+2h} x_l = c^{(-1)^l} t_l (\prod_{k=0}^{h-1} (x_{l+2k+1} + 1)) /
(\prod_{k=1}^{2h-1} x_{l+k})$. -/
def isOkubo2 (h : ℕ) (c : K) (t x : ℤ → K) : Prop :=
  ∀ l : ℤ,
    x (l + 2 * (h : ℤ)) * x l =
      (if Even l then c else c⁻¹) * t l *
        (∏ k ∈ Finset.range h, (x (l + 2 * (k : ℤ) + 1) + 1)) /
        (∏ k ∈ Finset.range (2 * h - 1), x (l + (k : ℤ) + 1))

/-- Unfolding lemma for `isOkubo2`. -/
theorem isOkubo2_iff (h : ℕ) (c : K) (t x : ℤ → K) :
    isOkubo2 h c t x ↔
      ∀ l : ℤ,
        x (l + 2 * (h : ℤ)) * x l =
          (if Even l then c else c⁻¹) * t l *
            (∏ k ∈ Finset.range h, (x (l + 2 * (k : ℤ) + 1) + 1)) /
            (∏ k ∈ Finset.range (2 * h - 1), x (l + (k : ℤ) + 1)) :=
  Iff.rfl

/-- **Remark 2.5** ($h = 1$, Equations (2.27a)–(2.27b)): for $t_l = p^l t_0$ with $c, t_0, p \neq 0$
and $x_l \neq 0$, `isOkubo2 1 c t x` is equivalent to $q$-P$_{\mathrm{II}}$ with
$g_l = x_{2l}$, $f_l = x_{2l+1}$, $\tilde{t}_l = c / t_{2l+1}$, $c_1 = c^2 / p$,
$\tilde{q} = 1 / p^2$. -/
theorem isOkubo2_one_iff_isQPII {c t₀ p : K}
    (hc : c ≠ 0) (ht₀ : t₀ ≠ 0) (hp : p ≠ 0) {x : ℤ → K} (hx : ∀ l : ℤ, x l ≠ 0) :
    isOkubo2 1 c (fun l ↦ p ^ l * t₀) x ↔
      isQPII (c ^ 2 / p) (fun l ↦ c / (p ^ (2 * l + 1) * t₀))
        (fun l ↦ x (2 * l + 1)) (fun l ↦ x (2 * l)) := by
  rw [isOkubo2_iff, isQPII_iff]
  simp only [Nat.add_one_sub_one, Finset.range_one, Finset.prod_singleton,
    Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
  have hev : ∀ l : ℤ, Even (2 * l) := fun l ↦ ⟨l, two_mul l⟩
  have hodd : ∀ l : ℤ, ¬Even (2 * l + 1) := fun l ⟨k, hk⟩ ↦ by omega
  constructor
  · intro hok l
    have h0 := hok (2 * l); have h1 := hok (2 * l + 1)
    simp only [hev l, hodd l, ↓reduceIte, show 2 * l + 2 = 2 * (l + 1) by ring,
      show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring,
      show 2 * l + 1 + 1 = 2 * (l + 1) by ring] at h0 h1
    have hpow : p ^ (2 * l + 1) = p ^ (2 * l) * p := zpow_add_one₀ hp (2 * l)
    exact ⟨by rw [h1]; field_simp [hc, ht₀, zpow_ne_zero (2 * l + 1) hp, hx (2 * (l + 1))],
      by rw [h0, hpow]; field_simp [hc, ht₀, hp, zpow_ne_zero (2 * l) hp, hx (2 * l + 1)]⟩
  · intro hqp l
    rcases Int.even_or_odd' l with ⟨k, rfl | rfl⟩
    · obtain ⟨_, hE2⟩ := hqp k
      rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hE2
      simp only [hev k, ↓reduceIte]
      have hpow : p ^ (2 * k + 1) = p ^ (2 * k) * p := zpow_add_one₀ hp (2 * k)
      rw [hE2, hpow]
      field_simp [hc, ht₀, hp, zpow_ne_zero (2 * k) hp, zpow_ne_zero (2 * k + 1) hp, hx (2 * k + 1)]
    · obtain ⟨hE1, _⟩ := hqp k
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at hE1
      simp only [hodd k, ↓reduceIte]
      rw [hE1]; field_simp [hc, ht₀, zpow_ne_zero (2 * k + 1) hp, hx (2 * k + 1 + 1)]

/-- **Remark 2.5** ($h = 1, c = 1$): `isOkubo2 1 1 t x` is equivalent to
$q$-P$_{\mathrm{I}}(A_6^{(1)})$ with parameter $l \mapsto 1 / t_{l - 1}$. -/
theorem isOkubo2_one_unit_iff_isQPI_A6 {t x : ℤ → K}
    (ht : ∀ l : ℤ, t l ≠ 0) (hx : ∀ l : ℤ, x l ≠ 0) :
    isOkubo2 1 1 t x ↔ isQPI_A6 (fun l ↦ 1 / t (l - 1)) x := by
  rw [isOkubo2_iff, isQPI_A6_iff]
  simp only [Nat.add_one_sub_one, Finset.range_one, Finset.prod_singleton,
    inv_one, ite_self, one_mul, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
  exact ⟨fun hok l ↦ by
      have h := hok (l - 1)
      rw [show l - 1 + 2 = l + 1 by ring, show l - 1 + 1 = l by ring] at h
      rw [h]; field_simp [ht (l - 1), hx l],
    fun hqp l ↦ by
      have h := hqp (l + 1)
      rw [show l + 1 + 1 = l + 2 by ring, show l + 1 - 1 = l by ring] at h
      rw [h]; field_simp [ht l, hx (l + 1)]⟩

/-- **Remark 2.5** (parameter evolution): for $\gamma_{n+2h+1} = \varepsilon \gamma_n$,
the parameter $t_n = (-1)^h \prod_{k=0}^{2h} \gamma_{n+k}$ satisfies
$t_{n+1} = \varepsilon t_n$. -/
theorem okubo2Param_step (h : ℕ) {ε : ℂ} {γ : ℤ → ℂ}
    (hγ : ∀ n : ℤ, γ (n + 2 * (h : ℤ) + 1) = ε * γ n) (n : ℤ) :
    ((-1 : ℂ) ^ h * ∏ k ∈ Finset.range (2 * h + 1), γ (n + 1 + (k : ℤ))) =
      ε * ((-1 : ℂ) ^ h * ∏ k ∈ Finset.range (2 * h + 1), γ (n + (k : ℤ))) := by
  have htop : n + 1 + ((2 * h : ℕ) : ℤ) = n + 2 * (h : ℤ) + 1 := by push_cast; ring
  rw [prod_range_shift_succ γ n (2 * h), prod_range_shift_zero γ n (2 * h), htop, hγ n]
  ring

/-- Nonvanishing of $t_n = (-1)^h \prod_{k=0}^{2h} \gamma_{n+k}$ when $\gamma_n \neq 0$ for all
$n$. -/
theorem okubo2Param_ne_zero (h : ℕ) {γ : ℤ → ℂ} (hγ : ∀ n : ℤ, γ n ≠ 0) (n : ℤ) :
    ((-1 : ℂ) ^ h * ∏ k ∈ Finset.range (2 * h + 1), γ (n + (k : ℤ))) ≠ 0 :=
  mul_ne_zero (pow_ne_zero h (neg_ne_zero.mpr one_ne_zero))
    (finset_prod_ne_zero _ fun _ _ ↦ hγ _)

/-- **Remark 2.5** (general $h \ge 1$, $c = 1$): if $(X_n, Y_n)$ solves the higher-order
$A_6^{(1)}$-surface type system `IsHigherOrderA6System h ε γ X Y` with nowhere-vanishing
$\gamma_n, X_n$, then $x_n = \gamma_n \prod_{k=0}^{h-1} X_{n+2k+1}$ solves `isOkubo2 h 1`
with parameter $t_n = (-1)^h \prod_{k=0}^{2h} \gamma_{n+k}$. -/
theorem isOkubo2_of_isHigherOrderA6System {h : ℕ} (hh : 1 ≤ h) {ε : ℂ} {γ X Y : ℤ → ℂ}
    (hγ : ∀ n : ℤ, γ n ≠ 0) (hX : ∀ n : ℤ, X n ≠ 0)
    (hsys : IsHigherOrderA6System h ε γ X Y) :
    isOkubo2 h 1
      (fun n ↦ (-1 : ℂ) ^ h * ∏ k ∈ Finset.range (2 * h + 1), γ (n + (k : ℤ)))
      (fun n ↦ γ n * ∏ k ∈ Finset.range h, X (n + 2 * (k : ℤ) + 1)) := by
  rw [isOkubo2_iff]
  intro n
  obtain ⟨_, hX_eq, _⟩ := (isHigherOrderA6System_iff h ε γ X Y).mp hsys
  set R : ℤ → ℂ := fun m ↦ ∏ k ∈ Finset.range h, X (m + 2 * (k : ℤ) + 1)
  set Q : ℤ → ℂ := fun m ↦ ∏ k ∈ Finset.range (h - 1), X (m + 2 * (k : ℤ) + 2)
  have hR_ne : ∀ m : ℤ, R m ≠ 0 := fun m ↦ finset_prod_ne_zero _ fun _ _ ↦ hX _
  have hQ_ne : ∀ m : ℤ, Q m ≠ 0 := fun m ↦ finset_prod_ne_zero _ fun _ _ ↦ hX _
  have hterm : ∀ k ∈ Finset.range h,
      γ (n + 2 * (k : ℤ) + 1) * R (n + 2 * (k : ℤ) + 1) + 1 =
        (-1 : ℂ) * (Q (n + 2 * (k : ℤ) + 1) * R (n + 2 * (k : ℤ) + 1)) *
          X (n + 2 * (h : ℤ) + 2 * (k : ℤ) + 1) * X (n + 2 * (k : ℤ) + 1) := by
    intro k _
    set m : ℤ := n + 2 * (k : ℤ) + 1
    have hm := hX_eq m
    change X (m + 2 * (h : ℤ)) * X m = -(1 / Q m) * (1 / R m + γ m) at hm
    have hshift : m + 2 * (h : ℤ) = n + 2 * (h : ℤ) + 2 * (k : ℤ) + 1 := by dsimp [m]; ring
    rw [hshift] at hm
    have hnum :
        γ m * R m + 1 = -(Q m * R m) * (X (n + 2 * (h : ℤ) + 2 * (k : ℤ) + 1) * X m) := by
      rw [hm]; field_simp [hQ_ne m, hR_ne m]; ring
    rw [hnum]; ring
  have hnum_prod :
      (∏ k ∈ Finset.range h, (γ (n + 2 * (k : ℤ) + 1) * R (n + 2 * (k : ℤ) + 1) + 1)) =
        (-1 : ℂ) ^ h * (∏ r ∈ Finset.range (2 * h - 1), R (n + (r : ℤ) + 1)) *
          R (n + 2 * (h : ℤ)) * R n := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_Q_mul_R_shift hh X n]
  have hγ_prod :
      (∏ k ∈ Finset.range (2 * h + 1), γ (n + (k : ℤ))) =
        γ n * (∏ j ∈ Finset.range (2 * h - 1), γ (n + (j : ℤ) + 1)) *
          γ (n + 2 * (h : ℤ)) := by
    have h2h1 : 2 * h + 1 = ((2 * h - 1) + 1) + 1 := by omega
    have htop : n + (((2 * h - 1) + 1 : ℕ) : ℤ) = n + 2 * (h : ℤ) := by omega
    rw [h2h1, Finset.prod_range_succ, prod_range_shift_zero γ n (2 * h - 1), htop]; ring
  have hγ_den_ne : (∏ j ∈ Finset.range (2 * h - 1), γ (n + (j : ℤ) + 1)) ≠ 0 :=
    finset_prod_ne_zero _ fun _ _ ↦ hγ _
  have hR_den_ne : (∏ j ∈ Finset.range (2 * h - 1), R (n + (j : ℤ) + 1)) ≠ 0 :=
    finset_prod_ne_zero _ fun _ _ ↦ hR_ne _
  simp only [inv_one, ite_self, one_mul]
  change (γ (n + 2 * (h : ℤ)) * R (n + 2 * (h : ℤ))) * (γ n * R n) =
    ((-1 : ℂ) ^ h * ∏ k ∈ Finset.range (2 * h + 1), γ (n + (k : ℤ))) *
      (∏ k ∈ Finset.range h, (γ (n + 2 * (k : ℤ) + 1) * R (n + 2 * (k : ℤ) + 1) + 1)) /
      (∏ j ∈ Finset.range (2 * h - 1), (γ (n + (j : ℤ) + 1) * R (n + (j : ℤ) + 1)))
  rw [hnum_prod, Finset.prod_mul_distrib, hγ_prod]
  have hsign : ((-1 : ℂ) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℂ) ^ 2 = 1 by ring, one_pow]
  field_simp [hγ_den_ne, hR_den_ne]
  rw [hsign, mul_one]

end HigherOrderRemarks

end Papers.arxiv_2503_06013

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2509_23516.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subthreshold Equilibria, Implicit Gain, and Operational Margin for NOS Networks

This module formalizes the subthreshold steady-state reduction, nullcline geometry, existence and
uniqueness criteria, implicit-function DC gain, steady-input operator norm bounds, saturated-cap
and quadratic small-signal existence regimes, and operational headroom margin of the
Network-Optimised Spiking (NOS) model under standard Lean axioms.

## Main declarations

- `nosVDrift_eq_zero_iff_nullcline`, `nosUDrift_eq_zero_iff_nullcline`,
  `nosSteadyState_iff_nosEqMap`: nullclines and scalar steady-state reduction $F(v^*) = 0$.
- `strictAntiOn_nosEqMap_of_deriv_neg`, `existsUnique_root_nosEqMap_of_deriv_neg`,
  `existsUnique_Icc_zero_one_nosEqMap`, `existsUnique_nosEqMap_of_lt_neg_fSatDerivMax`:
  monotonicity and existence/uniqueness on convex sets and under $L < -f'_{\mathrm{sat,max}}$.
- `exists_three_equilibria_in_Ioo_table3_counterexample`, `nosLinSlope_lt_neg_fSatDerivMax_iff`,
  `existsUnique_steadyState_Icc_of_repaired_cor`: three-root counterexample in $(0, 1)$ under the
  reversed algebraic inequalities, repaired service-dominance criterion, and safety-margin rule.
- `hasDerivAt_equilibrium_dc_gain`, `exists_local_equilibrium_branch_hasStrictDerivAt`:
  implicit-function equilibrium branch and small-signal DC gain
  $-1 / (f'_{\mathrm{sat}}(v^*) + L)$.
- `linftyVecNorm_mulVec_le`, `euclidean_norm_mulVec_le`,
  `exists_nonneg_root_nosEqMap_of_neg_slope`, `exists_root_nosEqMap_of_quad_bound`,
  `hasDerivAt_opMargin_IMax`, `opMargin_strictMono_chi`: network input bounds, saturated-cap
  counterexamples/repairs, quadratic surrogate, and operational margin.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`):
  Equations (28), (29), (48)–(58), (81), (88)–(95), (101), Lemma 2 (L2001–2019), Corollary 2.1
  (L2025–2039), and Equation (106).

## Formalization notes

See `## Formalization Notes` in `README.md` for statement repairs and counterexamples.
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Section 1: Nullclines and scalar subthreshold equilibrium reduction -/

/-- At $I = 0$, the $v$-drift vanishes iff $u$ lies on the no-input $v$-nullcline. -/
theorem nosVDrift_eq_zero_iff_nullcline (α κ β γ lam χ vRest v u : ℝ) :
    nosVDrift α κ β γ lam χ vRest 0 v u = 0 ↔ u = nosVNullcline α κ β γ lam χ vRest v := by
  rw [nosVDrift_eq, nosVNullcline_eq]; constructor <;> intro h <;> linarith

/-- When $a + \mu \ne 0$, the $u$-drift vanishes iff $u$ lies on the linear $u$-nullcline. -/
theorem nosUDrift_eq_zero_iff_nullcline {a μ : ℝ} (b v u : ℝ) (haμ : a + μ ≠ 0) :
    nosUDrift a b μ v u = 0 ↔ u = nosUNullcline a b μ v := by
  rw [nosUDrift_linear_eq, nosUNullcline_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have hu : (a + μ) * u = a * b * v := by linarith
  calc u = (a + μ) * u / (a + μ) := by field_simp
    _ = a * b / (a + μ) * v := by rw [hu]; ring

theorem nosVDrift_on_uNullcline_eq_nosEqMap (α κ β γ lam χ vRest IStar a b μ v : ℝ) :
    nosVDrift α κ β γ lam χ vRest IStar v (nosUNullcline a b μ v) =
      nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ vRest IStar) v := by
  rw [nosVDrift_eq, nosUNullcline_eq, nosEqMap_eq, nosLinSlope_eq, nosConstDrive_eq]; ring

/-- Two-state equilibria $(\dot v = 0, \dot u = 0)$ correspond to $u = \frac{ab}{a + \mu} v$ and
$F(v) = 0$. -/
theorem nosSteadyState_iff_nosEqMap (α κ β γ lam χ vRest IStar a b μ v u : ℝ) (haμ : a + μ ≠ 0) :
    nosVDrift α κ β γ lam χ vRest IStar v u = 0 ∧ nosUDrift a b μ v u = 0 ↔
      u = a * b / (a + μ) * v ∧
        nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ vRest IStar) v = 0 := by
  rw [nosUDrift_eq_zero_iff_nullcline b v u haμ, and_comm]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · rw [hu, nosVDrift_on_uNullcline_eq_nosEqMap] at hv
    rw [nosUNullcline_eq] at hu; exact ⟨hu, hv⟩
  · have hu' : u = nosUNullcline a b μ v := by rw [nosUNullcline_eq]; exact hu
    rw [hu', nosVDrift_on_uNullcline_eq_nosEqMap]; exact ⟨rfl, hv⟩

/-- Derivative of `nosEqMap` whenever $1 + \kappa v^2 \ne 0$. -/
theorem hasDerivAt_nosEqMap {α κ v : ℝ} (L C : ℝ) (hden : 1 + κ * v ^ 2 ≠ 0) :
    HasDerivAt (nosEqMap α κ L C) (fSatDeriv α κ v + L) v := by
  rw [nosEqMap_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ L * x) L v := by simpa using (hasDerivAt_id v).const_mul L
  exact ((hasDerivAt_fSat hden).add hlin).add_const C

theorem deriv_nosEqMap {α κ : ℝ} (L C v : ℝ) (hκ : 0 ≤ κ) :
    deriv (nosEqMap α κ L C) v = fSatDeriv α κ v + L :=
  (hasDerivAt_nosEqMap L C (by positivity)).deriv

theorem continuous_nosEqMap {α κ : ℝ} (L C : ℝ) (hκ : 0 ≤ κ) : Continuous (nosEqMap α κ L C) := by
  rw [nosEqMap_def]
  exact ((contDiff_fSat hκ).continuous.add (continuous_const.mul continuous_id)).add
    continuous_const

theorem continuous_fSatDeriv {α κ : ℝ} (hκ : 0 ≤ κ) : Continuous (fSatDeriv α κ) := by
  rw [fSatDeriv_def]; exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity

/-! ### Section 2: Monotonicity, existence, and uniqueness of subthreshold equilibria -/

/-- Negative net slope on a convex set $s$ implies strict antitonicity of `nosEqMap`. -/
theorem strictAntiOn_nosEqMap_of_deriv_neg {α κ L : ℝ} (C : ℝ) {s : Set ℝ}
    (hκ : 0 ≤ κ) (hs : Convex ℝ s) (hneg : ∀ v ∈ s, fSatDeriv α κ v + L < 0) :
    StrictAntiOn (nosEqMap α κ L C) s := by
  refine strictAntiOn_of_deriv_neg hs (continuous_nosEqMap L C hκ).continuousOn fun v hv ↦ ?_
  rw [deriv_nosEqMap L C v hκ]; exact hneg v (interior_subset hv)

/-- Supremum form of strict antitonicity on a convex set $s$. -/
theorem strictAntiOn_nosEqMap_of_sSup_lt_zero {α κ L : ℝ} (C : ℝ) {s : Set ℝ}
    (hκ : 0 ≤ κ) (hs : Convex ℝ s) (hbdd : BddAbove ((fun v ↦ fSatDeriv α κ v + L) '' s))
    (hsup : sSup ((fun v ↦ fSatDeriv α κ v + L) '' s) < 0) :
    StrictAntiOn (nosEqMap α κ L C) s :=
  strictAntiOn_nosEqMap_of_deriv_neg C hκ hs fun _ hv ↦
    (le_csSup hbdd (Set.mem_image_of_mem _ hv)).trans_lt hsup

theorem bddAbove_image_fSatDeriv_add_Icc {α κ L a b : ℝ} (hκ : 0 ≤ κ) :
    BddAbove ((fun v ↦ fSatDeriv α κ v + L) '' Set.Icc a b) :=
  (isCompact_Icc.image ((continuous_fSatDeriv hκ).add continuous_const)).bddAbove

/-- At most one equilibrium exists in a convex set $s$ under negative net slope. -/
theorem nosEqMap_subsingleton_roots_of_deriv_neg {α κ L C : ℝ} {s : Set ℝ}
    (hκ : 0 ≤ κ) (hs : Convex ℝ s) (hneg : ∀ v ∈ s, fSatDeriv α κ v + L < 0) :
    {v ∈ s | nosEqMap α κ L C v = 0}.Subsingleton := fun _ ⟨hv₁, h₁⟩ _ ⟨hv₂, h₂⟩ ↦
  (strictAntiOn_nosEqMap_of_deriv_neg C hκ hs hneg).injOn hv₁ hv₂ (h₁.trans h₂.symm)

/-- Existence and uniqueness of an equilibrium in a convex set $s$ under negative net slope and
$F(v_-) F(v_+) \le 0$. -/
theorem existsUnique_root_nosEqMap_of_deriv_neg {α κ L C : ℝ} {s : Set ℝ}
    (hκ : 0 ≤ κ) (hs : Convex ℝ s) (hneg : ∀ v ∈ s, fSatDeriv α κ v + L < 0)
    (hsign : ∃ vMinus ∈ s, ∃ vPlus ∈ s,
      nosEqMap α κ L C vMinus * nosEqMap α κ L C vPlus ≤ 0) :
    ∃! vStar, vStar ∈ s ∧ nosEqMap α κ L C vStar = 0 := by
  have hanti := strictAntiOn_nosEqMap_of_deriv_neg C hκ hs hneg
  rcases hsign with ⟨v₁, hv₁, v₂, hv₂, hprod⟩
  set a := min v₁ v₂; set b := max v₁ v₂
  have ha : a ∈ s := by rcases min_choice v₁ v₂ with h | h <;> simpa [a, h]
  have hb : b ∈ s := by rcases max_choice v₁ v₂ with h | h <;> simpa [b, h]
  have hab : a ≤ b := min_le_max
  have hsub : Set.Icc a b ⊆ s := hs.ordConnected.out ha hb
  have hab_prod : nosEqMap α κ L C a * nosEqMap α κ L C b ≤ 0 := by
    rcases le_total v₁ v₂ with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle, hprod]
    · simpa [a, b, min_eq_right hle, max_eq_left hle, mul_comm] using hprod
  have hba_val : nosEqMap α κ L C b ≤ nosEqMap α κ L C a := hanti.antitoneOn ha hb hab
  have hFb : nosEqMap α κ L C b ≤ 0 := by
    by_contra hp; push Not at hp; linarith [mul_pos (hp.trans_le hba_val) hp]
  have hFa : 0 ≤ nosEqMap α κ L C a := by
    by_contra hn; push Not at hn; linarith [mul_pos_of_neg_of_neg hn (hba_val.trans_lt hn)]
  obtain ⟨vStar, hvIcc, hvZero⟩ :=
    intermediate_value_Icc' hab (continuous_nosEqMap L C hκ).continuousOn ⟨hFb, hFa⟩
  exact ⟨vStar, ⟨hsub hvIcc, hvZero⟩,
    fun _ ⟨hv's, hv'0⟩ ↦ hanti.injOn hv's (hsub hvIcc) (hv'0.trans hvZero.symm)⟩

/-- Equilibrium existence and uniqueness on the unit queue interval $[0, 1]$. -/
theorem existsUnique_Icc_zero_one_nosEqMap {α κ L C : ℝ}
    (hκ : 0 ≤ κ) (hneg : ∀ v ∈ Set.Icc (0 : ℝ) 1, fSatDeriv α κ v + L < 0)
    (hsign : nosEqMap α κ L C 0 * nosEqMap α κ L C 1 ≤ 0) :
    ∃! vStar, vStar ∈ Set.Icc (0 : ℝ) 1 ∧ nosEqMap α κ L C vStar = 0 :=
  existsUnique_root_nosEqMap_of_deriv_neg hκ (convex_Icc 0 1) hneg
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, 1, Set.right_mem_Icc.mpr zero_le_one, hsign⟩

/-- Supremum form of Lemma 2 on a convex set $s$: $\sup_{v \in s}(f'_{\mathrm{sat}}(v) + L) < 0$
with bounded derivative image and sign change gives a unique equilibrium in $s$. -/
theorem existsUnique_root_nosEqMap_of_sSup_lt_zero {α κ L C : ℝ} {s : Set ℝ}
    (hκ : 0 ≤ κ) (hs : Convex ℝ s)
    (hbdd : BddAbove ((fun v ↦ fSatDeriv α κ v + L) '' s))
    (hsup : sSup ((fun v ↦ fSatDeriv α κ v + L) '' s) < 0)
    (hsign : ∃ vMinus ∈ s, ∃ vPlus ∈ s,
      nosEqMap α κ L C vMinus * nosEqMap α κ L C vPlus ≤ 0) :
    ∃! vStar, vStar ∈ s ∧ nosEqMap α κ L C vStar = 0 :=
  existsUnique_root_nosEqMap_of_deriv_neg hκ hs
    (fun _ hv ↦ (le_csSup hbdd (Set.mem_image_of_mem _ hv)).trans_lt hsup) hsign

/-- Supremum form of Lemma 2 specialized to the unit queue interval $[0, 1]$. -/
theorem existsUnique_Icc_zero_one_nosEqMap_of_sSup_lt_zero {α κ L C : ℝ}
    (hκ : 0 ≤ κ)
    (hsup : sSup ((fun v ↦ fSatDeriv α κ v + L) '' Set.Icc (0 : ℝ) 1) < 0)
    (hsign : nosEqMap α κ L C 0 * nosEqMap α κ L C 1 ≤ 0) :
    ∃! vStar, vStar ∈ Set.Icc (0 : ℝ) 1 ∧ nosEqMap α κ L C vStar = 0 :=
  existsUnique_root_nosEqMap_of_sSup_lt_zero hκ (convex_Icc 0 1)
    (bddAbove_image_fSatDeriv_add_Icc hκ) hsup
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, 1, Set.right_mem_Icc.mpr zero_le_one, hsign⟩

/-- Global supremum $\sup_{v \in \mathbb{R}}(f'_{\mathrm{sat}}(v) + L) =
f'_{\mathrm{sat,max}} + L$ for $\alpha, \kappa > 0$. -/
theorem sSup_range_fSatDeriv_add_eq {α κ : ℝ} (L : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    sSup (Set.range fun v ↦ fSatDeriv α κ v + L) = fSatDerivMax α κ + L := by
  have hgreat : IsGreatest (Set.range fun v ↦ fSatDeriv α κ v + L) (fSatDerivMax α κ + L) := by
    rcases isGreatest_range_fSatDeriv hα hκ with ⟨⟨v₀, hv₀⟩, hle⟩
    refine ⟨⟨v₀, by simp [hv₀]⟩, ?_⟩; rintro _ ⟨v, rfl⟩; linarith [hle ⟨v, rfl⟩]
  exact hgreat.isLUB.csSup_eq ⟨fSatDeriv α κ 0 + L, ⟨0, rfl⟩⟩

/-- Global strict antitonicity of `nosEqMap` on $\mathbb{R}$ when $L < -f'_{\mathrm{sat,max}}$. -/
theorem strictAnti_nosEqMap_of_lt_neg_fSatDerivMax {α κ L : ℝ} (C : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hL : L < -fSatDerivMax α κ) : StrictAnti (nosEqMap α κ L C) :=
  strictAnti_of_hasDerivAt_neg (fun v ↦ hasDerivAt_nosEqMap L C (by positivity)) fun v ↦ by
    linarith [fSatDeriv_le_fSatDerivMax hα hκ v]

/-- Global existence and uniqueness of a real root of `nosEqMap` under
$L < -f'_{\mathrm{sat,max}}$. -/
theorem existsUnique_nosEqMap_of_lt_neg_fSatDerivMax {α κ L : ℝ} (C : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hL : L < -fSatDerivMax α κ) :
    ∃! vStar : ℝ, nosEqMap α κ L C vStar = 0 := by
  have hanti := strictAnti_nosEqMap_of_lt_neg_fSatDerivMax C hα hκ hL
  have hmax_pos : 0 < fSatDerivMax α κ := by rw [fSatDerivMax_eq]; positivity
  have hL_neg : L < 0 := by linarith
  have hL_ne : L ≠ 0 := hL_neg.ne
  have hnegL_pos : 0 < -L := neg_pos.mpr hL_neg
  set vLo := -(|C| / (-L)); set vHi := (|C| + α / κ) / (-L)
  have hvLoHi : vLo ≤ vHi := (neg_nonpos.mpr (div_nonneg (abs_nonneg C) hnegL_pos.le)).trans
    (div_nonneg (by positivity) hnegL_pos.le)
  have hFLo : 0 ≤ nosEqMap α κ L C vLo := by
    have hmul : L * vLo = |C| := by dsimp [vLo]; field_simp [hL_ne]
    rw [nosEqMap_eq, hmul]; linarith [fSat_nonneg hα.le hκ.le vLo, neg_abs_le C]
  have hFHi : nosEqMap α κ L C vHi ≤ 0 := by
    have hmul : L * vHi = -(|C| + α / κ) := by dsimp [vHi]; field_simp [hL_ne]
    rw [nosEqMap_eq, hmul]; linarith [fSat_lt_div hα hκ vHi, le_abs_self C]
  obtain ⟨vStar, _, hvZero⟩ :=
    intermediate_value_Icc' hvLoHi (continuous_nosEqMap L C hκ.le).continuousOn ⟨hFHi, hFLo⟩
  exact ⟨vStar, hvZero, fun _ hv' ↦ hanti.injective (hv'.trans hvZero.symm)⟩

/-! ### Section 3: Algebraic service-dominance criterion and three-root counterexample -/

theorem reversed_slope_gt_iff (α κ β lam χ a b μ : ℝ) :
    β - lam - χ - a * b / (a + μ) > -fSatDerivMax α κ ↔
      lam + χ + a * b / (a + μ) < fSatDerivMax α κ + β := by
  constructor <;> intro h <;> linarith

/-- Counterexample strictly inside the admissible parameter box showing that both reversed
inequalities and $F(0) > 0 > F(1)$ hold simultaneously while `nosEqMap` admits three distinct
subthreshold equilibria $0 < v_1 < v_2 < v_3 < 1$. -/
theorem exists_three_equilibria_in_Ioo_table3_counterexample :
    let α : ℝ := 1; let κ : ℝ := 2; let β : ℝ := 4 / 5; let γ : ℝ := 1 / 40
    let lam : ℝ := 3 / 10; let χ : ℝ := 2 / 25; let a : ℝ := 1; let b : ℝ := 24 / 25
    let μ : ℝ := 1 / 5; let vRest : ℝ := 0; let IStar : ℝ := 0
    let L := nosLinSlope β lam χ a b μ; let C := nosConstDrive γ χ vRest IStar
    α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ κ ∈ ({1 / 2, 2} : Set ℝ) ∧
      β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧
      lam ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧ χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧
      a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧ b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧
      μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧
      (β - lam - χ - a * b / (a + μ) > -fSatDerivMax α κ) ∧
      (lam + χ + a * b / (a + μ) > fSatDerivMax α κ - β) ∧
      0 < nosEqMap α κ L C 0 ∧ nosEqMap α κ L C 1 < 0 ∧
      ∃ v₁ v₂ v₃ : ℝ,
        v₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ v₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ v₃ ∈ Set.Ioo (0 : ℝ) 1 ∧
        v₁ < v₂ ∧ v₂ < v₃ ∧
        nosEqMap α κ L C v₁ = 0 ∧ nosEqMap α κ L C v₂ = 0 ∧ nosEqMap α κ L C v₃ = 0 ∧
        (nosVDrift α κ β γ lam χ vRest IStar v₁ (nosUNullcline a b μ v₁) = 0 ∧
          nosUDrift a b μ v₁ (nosUNullcline a b μ v₁) = 0) ∧
        (nosVDrift α κ β γ lam χ vRest IStar v₂ (nosUNullcline a b μ v₂) = 0 ∧
          nosUDrift a b μ v₂ (nosUNullcline a b μ v₂) = 0) ∧
        (nosVDrift α κ β γ lam χ vRest IStar v₃ (nosUNullcline a b μ v₃) = 0 ∧
          nosUDrift a b μ v₃ (nosUNullcline a b μ v₃) = 0) := by
  dsimp only
  set L := nosLinSlope (4 / 5) (3 / 10) (2 / 25) 1 (24 / 25) (1 / 5) with hL_def
  set C := nosConstDrive (1 / 40) (2 / 25) 0 0 with hC_def
  have hL : L = -19 / 50 := by rw [hL_def, nosLinSlope_eq]; norm_num
  have hC : C = 1 / 40 := by rw [hC_def, nosConstDrive_eq]; norm_num
  have hm_pos : 0 < fSatDerivMax 1 2 := by rw [fSatDerivMax_eq]; positivity
  have hm_sq : fSatDerivMax 1 2 ^ 2 = 27 / 128 := by
    rw [fSatDerivMax_eq]; field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hm_gt : (19 / 50 : ℝ) < fSatDerivMax 1 2 := by by_contra hle; nlinarith [hm_sq, hm_pos]
  have hm_lt : fSatDerivMax 1 2 < 1 := by by_contra hge; nlinarith [hm_sq, hm_pos]
  have hF0 : nosEqMap 1 2 L C 0 = 1 / 40 := by rw [nosEqMap_zero, hC]
  have hF01 : nosEqMap 1 2 L C (1 / 10) = -326 / 102000 := by
    rw [nosEqMap_eq, fSat_eq, hL, hC]; norm_num
  have hF05 : nosEqMap 1 2 L C (1 / 2) = 1 / 600 := by rw [nosEqMap_eq, fSat_eq, hL, hC]; norm_num
  have hF1 : nosEqMap 1 2 L C 1 = -13 / 600 := by rw [nosEqMap_eq, fSat_eq, hL, hC]; norm_num
  have hcont : Continuous (nosEqMap 1 2 L C) := continuous_nosEqMap L C (by norm_num)
  obtain ⟨v₁, hv₁, hv₁_zero⟩ := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 1 / 10) (by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ by rw [hF01, hF0]; constructor <;> norm_num)
  obtain ⟨v₂, hv₂, hv₂_zero⟩ := intermediate_value_Ioo (a := (1 / 10 : ℝ)) (b := 1 / 2)
    (by norm_num) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by rw [hF01, hF05]; constructor <;> norm_num)
  obtain ⟨v₃, hv₃, hv₃_zero⟩ := intermediate_value_Ioo' (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ by rw [hF1, hF05]; constructor <;> norm_num)
  have hu_zero (v : ℝ) : nosUDrift 1 (24 / 25) (1 / 5) v (nosUNullcline 1 (24 / 25) (1 / 5) v) =
      0 := (nosUDrift_eq_zero_iff_nullcline (24 / 25) v _ (by norm_num)).mpr rfl
  exact ⟨by norm_num, by simp, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by linarith, by linarith,
    by linarith [hF0], by linarith [hF1],
    v₁, v₂, v₃, ⟨hv₁.1, by linarith [hv₁.2]⟩, ⟨by linarith [hv₂.1], by linarith [hv₂.2]⟩,
    ⟨by linarith [hv₃.1], hv₃.2⟩, by linarith [hv₁.2, hv₂.1], by linarith [hv₂.2, hv₃.1],
    hv₁_zero, hv₂_zero, hv₃_zero,
    ⟨by rwa [nosVDrift_on_uNullcline_eq_nosEqMap], hu_zero v₁⟩,
    ⟨by rwa [nosVDrift_on_uNullcline_eq_nosEqMap], hu_zero v₂⟩,
    ⟨by rwa [nosVDrift_on_uNullcline_eq_nosEqMap], hu_zero v₃⟩⟩

/-- Repaired algebraic equivalence $L < -f'_{\mathrm{sat,max}} \iff
\lambda + \chi + \frac{ab}{a + \mu} > f'_{\mathrm{sat,max}} + \beta$. -/
theorem nosLinSlope_lt_neg_fSatDerivMax_iff (α κ β lam χ a b μ : ℝ) :
    nosLinSlope β lam χ a b μ < -fSatDerivMax α κ ↔
      fSatDerivMax α κ + β < lam + χ + a * b / (a + μ) := by
  rw [nosLinSlope_eq]; constructor <;> intro h <;> linarith

theorem nosLinSlope_lt_neg_fSatDerivMax_iff_netDrain (α κ β lam χ a b μ : ℝ) :
    nosLinSlope β lam χ a b μ < -fSatDerivMax α κ ↔
      fSatDerivMax α κ < netDrain β lam χ a b μ := by
  rw [nosLinSlope_eq_neg_netDrain]; constructor <;> intro h <;> linarith

/-- Repaired safety-margin rule with slack $\varepsilon > 0$ enforcing
$f'_{\mathrm{sat}}(v) + L \le -\varepsilon$. -/
theorem fSatDeriv_add_nosLinSlope_le_neg_margin {α κ β lam χ a b μ ε : ℝ}
    (hα : 0 < α) (hκ : 0 < κ)
    (hrule : fSatDerivMax α κ + β + ε ≤ lam + χ + a * b / (a + μ)) (v : ℝ) :
    fSatDeriv α κ v + nosLinSlope β lam χ a b μ ≤ -ε := by
  rw [nosLinSlope_eq]; linarith [fSatDeriv_le_fSatDerivMax hα hκ v]

/-- Repaired algebraic corollary guaranteeing a unique two-state equilibrium $(v^*, u^*)$ with
$v^* \in [0, 1]$ under service dominance and endpoint sign conditions $C \ge 0 \ge F(1)$. -/
theorem existsUnique_steadyState_Icc_of_repaired_cor
    {α κ β γ lam χ vRest IStar a b μ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (haμ : a + μ ≠ 0)
    (hdom : fSatDerivMax α κ + β < lam + χ + a * b / (a + μ))
    (hC : 0 ≤ nosConstDrive γ χ vRest IStar)
    (hF1 : nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ vRest IStar) 1 ≤ 0) :
    ∃! p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      nosVDrift α κ β γ lam χ vRest IStar p.1 p.2 = 0 ∧
      nosUDrift a b μ p.1 p.2 = 0 := by
  have hL := (nosLinSlope_lt_neg_fSatDerivMax_iff α κ β lam χ a b μ).mpr hdom
  have hneg : ∀ v ∈ Set.Icc (0 : ℝ) 1, fSatDeriv α κ v + nosLinSlope β lam χ a b μ < 0 :=
    fun v _ ↦ by linarith [fSatDeriv_le_fSatDerivMax hα hκ v]
  have hsign : nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ vRest IStar) 0 *
      nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ vRest IStar) 1 ≤ 0 := by
    rw [nosEqMap_zero]; exact mul_nonpos_of_nonneg_of_nonpos hC hF1
  obtain ⟨vStar, ⟨hvMem, hvZero⟩, hvUniq⟩ := existsUnique_Icc_zero_one_nosEqMap hκ.le hneg hsign
  refine ⟨(vStar, a * b / (a + μ) * vStar), ⟨hvMem, ?_⟩, ?_⟩
  · exact (nosSteadyState_iff_nosEqMap α κ β γ lam χ vRest IStar a b μ vStar _ haμ).mpr
      ⟨rfl, hvZero⟩
  · rintro ⟨v', u'⟩ ⟨hv'Mem, hv'Drift, hu'Drift⟩
    obtain ⟨hu'Eq, hv'Zero⟩ := (nosSteadyState_iff_nosEqMap α κ β γ lam χ vRest IStar a b μ
      v' u' haμ).mp ⟨hv'Drift, hu'Drift⟩
    have hvEq : v' = vStar := hvUniq v' ⟨hv'Mem, hv'Zero⟩
    exact Prod.ext hvEq (hvEq ▸ hu'Eq)

/-! ### Section 4: Implicit-function local branch and small-signal DC gain -/

private noncomputable def invInputMap (α κ L γ χ vRest v : ℝ) : ℝ :=
  -fSat α κ v - L * v - γ - χ * vRest

private theorem nosEqMap_constDrive_eq_zero_iff (α κ L γ χ vRest I v : ℝ) :
    nosEqMap α κ L (nosConstDrive γ χ vRest I) v = 0 ↔
      invInputMap α κ L γ χ vRest v = I := by
  rw [nosEqMap_eq, nosConstDrive_eq, invInputMap]; constructor <;> intro h <;> linarith

/-- Along any differentiable equilibrium curve $I \mapsto v^*(I)$ with nonvanishing local slope,
the DC gain is $-1 / (f'_{\mathrm{sat}}(v^*(I_0)) + L)$. -/
theorem hasDerivAt_equilibrium_dc_gain {α κ L γ χ vRest I₀ : ℝ} {vStar : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hdiff : DifferentiableAt ℝ vStar I₀)
    (heq : ∀ᶠ I in 𝓝 I₀, nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I) = 0)
    (hslope : fSatDeriv α κ (vStar I₀) + L ≠ 0) :
    HasDerivAt vStar (-1 / (fSatDeriv α κ (vStar I₀) + L)) I₀ := by
  have hv := hdiff.hasDerivAt
  have hf := (hasDerivAt_fSat (α := α) (κ := κ) (v := vStar I₀) (by positivity)).comp I₀ hv
  have hconst : HasDerivAt (nosConstDrive γ χ vRest) 1 I₀ := by
    rw [show nosConstDrive γ χ vRest = fun I ↦ (γ + χ * vRest) + I from by
      ext I; rw [nosConstDrive_eq]]
    simpa using (hasDerivAt_id I₀).const_add (γ + χ * vRest)
  have htotal : HasDerivAt (fun I ↦ nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I))
      ((fSatDeriv α κ (vStar I₀) + L) * deriv vStar I₀ + 1) I₀ := by
    rw [show (fun I ↦ nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I)) =
        fun I ↦ fSat α κ (vStar I) + L * vStar I + nosConstDrive γ χ vRest I from by
      ext I; rw [nosEqMap_eq]]
    exact ((hf.add (hv.const_mul L)).add hconst).congr_deriv (by ring)
  have hzero := (hasDerivAt_const I₀ (0 : ℝ)).congr_of_eventuallyEq heq
  have hd : deriv vStar I₀ = -1 / (fSatDeriv α κ (vStar I₀) + L) :=
    (eq_div_iff hslope).mpr (by linarith [htotal.unique hzero])
  rwa [← hd]

/-- Implicit-function existence of a strictly differentiable local equilibrium branch $v^*(I)$
around $(I_0, v_0)$ with derivative $-1 / (f'_{\mathrm{sat}}(v_0) + L)$. -/
theorem exists_local_equilibrium_branch_hasStrictDerivAt {α κ L γ χ vRest I₀ v₀ : ℝ}
    (hκ : 0 ≤ κ) (heq : nosEqMap α κ L (nosConstDrive γ χ vRest I₀) v₀ = 0)
    (hslope : fSatDeriv α κ v₀ + L ≠ 0) :
    ∃ vStar : ℝ → ℝ, vStar I₀ = v₀ ∧
      (∀ᶠ I in 𝓝 I₀, nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I) = 0) ∧
      HasStrictDerivAt vStar (-1 / (fSatDeriv α κ v₀ + L)) I₀ := by
  have hI₀ := (nosEqMap_constDrive_eq_zero_iff α κ L γ χ vRest I₀ v₀).mp heq
  have hder : ∀ v : ℝ, HasDerivAt (invInputMap α κ L γ χ vRest)
      (-(fSatDeriv α κ v + L)) v := fun v ↦ by
    have hf := (hasDerivAt_fSat (α := α) (κ := κ) (v := v) (by positivity)).neg
    have hL : HasDerivAt (fun x : ℝ ↦ L * x) L v := by simpa using (hasDerivAt_id v).const_mul L
    exact (((hf.sub hL).sub_const γ).sub_const (χ * vRest)).congr_deriv (by ring)
  have hf : HasStrictDerivAt (invInputMap α κ L γ χ vRest) (-(fSatDeriv α κ v₀ + L)) v₀ :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.Eventually.of_forall hder)
      (((continuous_fSatDeriv hκ).add continuous_const).neg).continuousAt
  have hf' : -(fSatDeriv α κ v₀ + L) ≠ 0 := neg_ne_zero.mpr hslope
  set vStar := hf.localInverse (invInputMap α κ L γ χ vRest) (-(fSatDeriv α κ v₀ + L)) v₀ hf'
  have hev := hf.eventually_right_inverse hf'; rw [hI₀] at hev
  have hinv := hf.to_localInverse hf'
  have hinv_eq : (-(fSatDeriv α κ v₀ + L))⁻¹ = -1 / (fSatDeriv α κ v₀ + L) := by
    field_simp [hslope]
  rw [hI₀, hinv_eq] at hinv
  refine ⟨vStar, by rw [← hI₀]; exact (hf.eventually_left_inverse hf').self_of_nhds, ?_, hinv⟩
  filter_upwards [hev] with I hI
  exact (nosEqMap_constDrive_eq_zero_iff α κ L γ χ vRest I (vStar I)).mpr hI

/-- Positivity and drain-induced attenuation of the DC gain under negative net slope. -/
theorem equilibrium_dc_gain_pos_and_attenuated {α κ v₀ L₁ L₂ : ℝ}
    (hneg₁ : fSatDeriv α κ v₀ + L₁ < 0) (hL : L₂ < L₁) :
    0 < -1 / (fSatDeriv α κ v₀ + L₂) ∧
      -1 / (fSatDeriv α κ v₀ + L₂) < -1 / (fSatDeriv α κ v₀ + L₁) := by
  have hneg₂ : fSatDeriv α κ v₀ + L₂ < 0 := by linarith
  have hrew {L : ℝ} (h : fSatDeriv α κ v₀ + L < 0) :
      -1 / (fSatDeriv α κ v₀ + L) = 1 / -(fSatDeriv α κ v₀ + L) := by
    have hne : fSatDeriv α κ v₀ + L ≠ 0 := h.ne; field_simp [hne]
  rw [hrew hneg₂, hrew hneg₁]
  have hpos₁ : 0 < -(fSatDeriv α κ v₀ + L₁) := neg_pos.mpr hneg₁
  have hpos₂ : 0 < -(fSatDeriv α κ v₀ + L₂) := neg_pos.mpr hneg₂
  exact ⟨by positivity, one_div_lt_one_div_of_lt hpos₁ (by linarith)⟩

/-! ### Section 5: Network drive bounds, saturated cap, quadratic surrogate, and margin -/

private theorem abs_apply_le_linftyVecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ Matrix.linftyVecNorm v := by
  have : Nonempty ι := ⟨i⟩; rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty]
  exact Finset.le_sup' (fun j : ι ↦ |v j|) (Finset.mem_univ i)

/-- Submultiplicativity $\|W S^*\|_\infty \le \|W\|_\infty \|S^*\|_\infty$ for steady drive. -/
theorem linftyVecNorm_mulVec_le {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (sStar : ι → ℝ) :
    Matrix.linftyVecNorm (W *ᵥ sStar) ≤ Matrix.linftyOpNorm W * Matrix.linftyVecNorm sStar := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.linftyVecNorm_def, Matrix.linftyOpNorm_def]
  · rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    calc |(W *ᵥ sStar) i| ≤ ∑ j : ι, |W i j * sStar j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |W i j| * |sStar j| := Finset.sum_congr rfl fun j _ ↦ abs_mul (W i j) (sStar j)
      _ ≤ ∑ j : ι, |W i j| * Matrix.linftyVecNorm sStar := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_linftyVecNorm sStar j) (abs_nonneg _)
      _ = (∑ j : ι, |W i j|) * Matrix.linftyVecNorm sStar := (Finset.sum_mul _ _ _).symm
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ ∑ j : ι, |W k j|) *
            Matrix.linftyVecNorm sStar := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k : ι ↦ ∑ j : ι, |W k j|) (Finset.mem_univ i))
          (Matrix.linftyVecNorm_nonneg sStar)

/-- Nodewise bound $(W S^*)_i \le \|W\|_\infty \|S^*\|_\infty$ and $\rho(W) \le \|W\|_\infty$. -/
theorem mulVec_apply_le_linftyOpNorm {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (sStar : ι → ℝ) (i : ι) :
    (W *ᵥ sStar) i ≤ Matrix.linftyOpNorm W * Matrix.linftyVecNorm sStar ∧
      Matrix.perronRoot W ≤ Matrix.linftyOpNorm W :=
  ⟨(le_abs_self _).trans
      ((abs_apply_le_linftyVecNorm (W *ᵥ sStar) i).trans (linftyVecNorm_mulVec_le W sStar)),
    Matrix.perronRoot_le_linftyOpNorm W⟩

/-- Euclidean $\ell_2$ bound $\|W S^*\|_2 \le \|W\|_2 \|S^*\|_2$ and nodewise bound. -/
theorem euclidean_norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (sStar : EuclideanSpace ℝ ι) :
    ‖W.toEuclideanLin sStar‖ ≤ ‖W‖ * ‖sStar‖ ∧
      ∀ i : ι, (W *ᵥ sStar.ofLp) i ≤ ‖W‖ * ‖sStar‖ := by
  have hnorm : ‖W.toEuclideanLin sStar‖ ≤ ‖W‖ * ‖sStar‖ := by
    simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W).le_opNorm sStar
  refine ⟨hnorm, fun i ↦ ?_⟩
  have hi : ‖(W.toEuclideanLin sStar).ofLp i‖ ≤ ‖W.toEuclideanLin sStar‖ :=
    PiLp.norm_apply_le (W.toEuclideanLin sStar) i
  have hcoord : (W.toEuclideanLin sStar).ofLp i = (W *ᵥ sStar.ofLp) i := rfl
  rw [hcoord, Real.norm_eq_abs] at hi; exact (le_abs_self _).trans (hi.trans hnorm)

/-- Spectral identity $\|W\|_2 = \sqrt{\max \sigma(W^\top W)}$ on nonempty finite graphs. -/
theorem l2_opNorm_eq_sqrt_sSup_spectrum_transpose_mul_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (W : Matrix ι ι ℝ) :
    IsGreatest (spectrum ℝ (Wᵀ * W)) (‖W‖ ^ 2) ∧
      ‖W‖ = Real.sqrt (sSup (spectrum ℝ (Wᵀ * W))) := by
  have hgreat : IsGreatest (spectrum ℝ (Wᵀ * W)) (‖W‖ ^ 2) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isGreatest_spectrum_conjTranspose_mul_self W
  have hsup : sSup (spectrum ℝ (Wᵀ * W)) = ‖W‖ ^ 2 := hgreat.isLUB.csSup_eq ⟨‖W‖ ^ 2, hgreat.1⟩
  exact ⟨hgreat, by rw [hsup, Real.sqrt_sq (norm_nonneg W)]⟩

/-- Saturated-cap counterexample at $L = 0$ with $0 < C \le \alpha / \kappa$. -/
theorem sat_cap_counterexample_zero_slope :
    (∀ {α κ C : ℝ}, 0 ≤ α → 0 ≤ κ → 0 < C → ∀ v : ℝ, nosEqMap α κ 0 C v ≠ 0) ∧
      (nosLinSlope (17 / 25) (9 / 50) 0 1 (3 / 5) (1 / 5) = 0 ∧
        (1 / 5 : ℝ) ≤ (7 / 10 : ℝ) / 1 ∧ ∀ v : ℝ, nosEqMap (7 / 10) 1 0 (1 / 5) v ≠ 0) := by
  have hgen : ∀ {α κ C : ℝ}, 0 ≤ α → 0 ≤ κ → 0 < C → ∀ v : ℝ, nosEqMap α κ 0 C v ≠ 0 :=
    fun {α κ C} hα hκ hC v ↦ by rw [nosEqMap_eq]; linarith [fSat_nonneg hα hκ v]
  exact ⟨hgen, by rw [nosLinSlope_eq]; norm_num, by norm_num,
    hgen (by norm_num) (by norm_num) (by norm_num)⟩

/-- Saturated-cap counterexample for $C \le -\alpha / \kappa$ under $L \le 0$. -/
theorem sat_cap_counterexample_neg_const :
    (∀ {α κ L C : ℝ}, 0 < α → 0 < κ → L ≤ 0 → C ≤ -(α / κ) →
      ∀ v ≥ 0, nosEqMap α κ L C v ≠ 0) ∧
      ((-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) / 2 ∧ ∀ v ≥ 0, nosEqMap (1 / 2) 2 (-1) (-1 / 2) v ≠ 0) := by
  have hgen : ∀ {α κ L C : ℝ}, 0 < α → 0 < κ → L ≤ 0 → C ≤ -(α / κ) →
      ∀ v ≥ 0, nosEqMap α κ L C v ≠ 0 := fun {α κ L C} hα hκ hL hC v hv ↦ by
    rw [nosEqMap_eq]; linarith [fSat_lt_div hα hκ v, mul_nonpos_of_nonpos_of_nonneg hL hv]
  exact ⟨hgen, by norm_num, hgen (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Repaired saturated-cap existence for $L < 0, C \ge 0$ in $[0, (C + \alpha / \kappa)/(-L)]$. -/
theorem exists_nonneg_root_nosEqMap_of_neg_slope {α κ L C : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hL : L < 0) (hC : 0 ≤ C) :
    ∃ vStar ∈ Set.Icc 0 ((C + α / κ) / (-L)), nosEqMap α κ L C vStar = 0 := by
  have hL_ne : L ≠ 0 := hL.ne
  have hnegL : 0 < -L := neg_pos.mpr hL
  set vHi := (C + α / κ) / (-L)
  have hvHi : 0 ≤ vHi := div_nonneg (by positivity) hnegL.le
  have hFHi : nosEqMap α κ L C vHi ≤ 0 := by
    have hmul : L * vHi = -(C + α / κ) := by dsimp [vHi]; field_simp [hL_ne]
    rw [nosEqMap_eq, hmul]; linarith [fSat_lt_div hα hκ vHi]
  exact intermediate_value_Icc' hvHi (continuous_nosEqMap L C hκ.le).continuousOn
    ⟨hFHi, by rw [nosEqMap_zero]; exact hC⟩

/-- Exact characterization of nonnegative equilibria at $L = 0$: $-\alpha / \kappa < C \le 0$. -/
theorem exists_nonneg_root_nosEqMap_zero_slope_iff {α κ C : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    (∃ vStar ≥ 0, nosEqMap α κ 0 C vStar = 0) ↔ -(α / κ) < C ∧ C ≤ 0 := by
  refine ⟨fun ⟨vStar, _, hvZero⟩ ↦ ?_, fun ⟨hgt, hle⟩ ↦ ?_⟩
  · rw [nosEqMap_eq, zero_mul, add_zero] at hvZero
    exact ⟨by linarith [fSat_lt_div hα hκ vStar], by linarith [fSat_nonneg hα.le hκ.le vStar]⟩
  · set d := α + κ * C with hd_def
    have hd_pos : 0 < d := by
      have hmul : -(α / κ) * κ < C * κ := mul_lt_mul_of_pos_right hgt hκ
      have hdiv : -(α / κ) * κ = -α := by field_simp
      linarith [hd_def]
    set vStar := Real.sqrt (-C / d)
    have hv_sq : vStar ^ 2 = -C / d := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hle) hd_pos.le)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have h1k : 1 + κ * (-C / d) = α / d := by field_simp [hd_ne]; linarith [hd_def]
    refine ⟨vStar, Real.sqrt_nonneg _, ?_⟩
    rw [nosEqMap_eq, zero_mul, add_zero, fSat_eq, hv_sq, h1k]
    field_simp [hd_ne, hα_ne]; ring

/-- Quadratic small-signal equilibrium surrogate $Q(v) = \alpha v^2 + L v + C$. -/
def nosQuadMap (α L C v : ℝ) : ℝ := α * v ^ 2 + L * v + C

theorem nosQuadMap_eq (α L C v : ℝ) : nosQuadMap α L C v = α * v ^ 2 + L * v + C := by rfl
theorem nosQuadMap_def (α L C : ℝ) : nosQuadMap α L C = fun v ↦ α * v ^ 2 + L * v + C := by rfl
@[simp] theorem nosQuadMap_zero (α L C : ℝ) : nosQuadMap α L C 0 = C := by simp [nosQuadMap]

/-- Quadratic small-signal discriminant $D = L^2 - 4 \alpha C$. -/
def nosQuadDisc (α L C : ℝ) : ℝ := L ^ 2 - 4 * α * C

theorem nosQuadDisc_eq (α L C : ℝ) : nosQuadDisc α L C = L ^ 2 - 4 * α * C := by rfl

theorem four_mul_nosQuadMap_eq (α L C v : ℝ) :
    4 * α * nosQuadMap α L C v = (2 * α * v + L) ^ 2 - nosQuadDisc α L C := by
  rw [nosQuadMap_eq, nosQuadDisc_eq]; ring

/-- Discriminant characterization of real roots of `nosQuadMap` for $\alpha > 0$. -/
theorem exists_root_nosQuadMap_iff {α : ℝ} (L C : ℝ) (hα : 0 < α) :
    ((∃ v : ℝ, nosQuadMap α L C v = 0) ↔ 0 ≤ nosQuadDisc α L C) ∧
      (0 ≤ nosQuadDisc α L C ↔ C ≤ L ^ 2 / (4 * α)) := by
  have h4α : 4 * α ≠ 0 := by positivity
  have h2α : 2 * α ≠ 0 := by positivity
  refine ⟨⟨fun ⟨v, hv⟩ ↦ ?_, fun hD ↦ ?_⟩, ?_⟩
  · have hsq := four_mul_nosQuadMap_eq α L C v
    rw [hv, mul_zero] at hsq; linarith [sq_nonneg (2 * α * v + L)]
  · refine ⟨(-L - Real.sqrt (nosQuadDisc α L C)) / (2 * α), ?_⟩
    have hsq : Real.sqrt (nosQuadDisc α L C) ^ 2 = nosQuadDisc α L C := Real.sq_sqrt hD
    have hid := four_mul_nosQuadMap_eq α L C ((-L - Real.sqrt (nosQuadDisc α L C)) / (2 * α))
    have hlin : 2 * α * ((-L - Real.sqrt (nosQuadDisc α L C)) / (2 * α)) + L =
        -Real.sqrt (nosQuadDisc α L C) := by field_simp [h2α]; ring
    rw [hlin] at hid; exact (mul_eq_zero.mp (by linarith [hid, hsq])).resolve_left h4α
  · rw [nosQuadDisc_eq, le_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

/-- Tangent quadratic regime ($D = 0$) and two-root regime ($D > 0$ with $L < 0, C \ge 0$). -/
theorem nosQuadMap_tangent_and_two_roots {α L C : ℝ} (hα : 0 < α) :
    (nosQuadDisc α L C = 0 → ∃! v : ℝ, nosQuadMap α L C v = 0) ∧
      (0 < nosQuadDisc α L C → L < 0 → 0 ≤ C →
        let vMinus := (-L - Real.sqrt (nosQuadDisc α L C)) / (2 * α)
        let vPlus := (-L + Real.sqrt (nosQuadDisc α L C)) / (2 * α)
        0 ≤ vMinus ∧ vMinus < -L / (2 * α) ∧ -L / (2 * α) < vPlus ∧
          nosQuadMap α L C vMinus = 0 ∧ nosQuadMap α L C vPlus = 0) := by
  have h4α : 4 * α ≠ 0 := by positivity
  have h2α : 2 * α ≠ 0 := by positivity
  have hroot (t : ℝ) (ht : t ^ 2 = nosQuadDisc α L C) :
      nosQuadMap α L C ((-L + t) / (2 * α)) = 0 := by
    have hid := four_mul_nosQuadMap_eq α L C ((-L + t) / (2 * α))
    have hlin : 2 * α * ((-L + t) / (2 * α)) + L = t := by field_simp [h2α]; ring
    rw [hlin, ht, sub_self] at hid; exact (mul_eq_zero.mp hid).resolve_left h4α
  refine ⟨fun hD0 ↦ ⟨-L / (2 * α), ?_, fun v hv ↦ ?_⟩, fun hDpos hL hC ↦ ?_⟩
  · dsimp only; simpa using hroot 0 (by simp [hD0])
  · have hid := four_mul_nosQuadMap_eq α L C v
    rw [hv, mul_zero, hD0, sub_zero] at hid
    exact (eq_div_iff h2α).mpr (by linarith [sq_eq_zero_iff.mp hid.symm])
  · dsimp only; set s := Real.sqrt (nosQuadDisc α L C)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hDpos
    have hs_sq : s ^ 2 = nosQuadDisc α L C := Real.sq_sqrt hDpos.le
    have hs_le : s ≤ -L := by
      have hsq_le : s ^ 2 ≤ (-L) ^ 2 := by rw [hs_sq, nosQuadDisc_eq]; nlinarith
      by_contra hgt; nlinarith
    have hminus : (-L - s) / (2 * α) = (-L + -s) / (2 * α) := by ring
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith),
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith),
      by rw [hminus]; exact hroot (-s) (by rw [neg_sq, hs_sq]), hroot s hs_sq⟩

/-- Pointwise domination $F(v) \le Q(v)$ ensuring that the quadratic small-signal bound
$0 \le C \le L^2 / (4\alpha)$ with $L < 0$ guarantees an **exact** saturating equilibrium in
$[0, -L / (2\alpha)]$. -/
theorem exists_root_nosEqMap_of_quad_bound {α κ L C : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hL : L < 0) (hC0 : 0 ≤ C) (hC : C ≤ L ^ 2 / (4 * α)) :
    (∀ v : ℝ, nosEqMap α κ L C v ≤ nosQuadMap α L C v) ∧
      ∃ vStar ∈ Set.Icc 0 (-L / (2 * α)), nosEqMap α κ L C vStar = 0 := by
  have hle : ∀ v : ℝ, nosEqMap α κ L C v ≤ nosQuadMap α L C v := fun v ↦ by
    have hsub := fSat_sub_quad_eq (κ := κ) (v := v) α (by positivity)
    have hnp : -(α * κ * v ^ 4) / (1 + κ * v ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [nosEqMap_eq, nosQuadMap_eq]; linarith
  set vMid := -L / (2 * α)
  have hQMid : nosQuadMap α L C vMid = C - L ^ 2 / (4 * α) := by
    have hα_ne : α ≠ 0 := hα.ne'; dsimp [vMid]; rw [nosQuadMap_eq]; field_simp [hα_ne]; ring
  exact ⟨hle, intermediate_value_Icc' (div_nonneg (neg_nonneg.mpr hL.le) (by positivity))
    (continuous_nosEqMap L C hκ).continuousOn
    ⟨by linarith [hle vMid, hQMid], by rw [nosEqMap_zero]; exact hC0⟩⟩

/-- Graph-coupling $\ell_\infty$ and $\ell_2$ bounds implying $C_i \le L^2 / (4\alpha)$. -/
theorem nosConstDrive_le_quad_cap_of_graph_norm_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α L γ χ vRest : ℝ} (W : Matrix ι ι ℝ) (sInf : ι → ℝ) (sL2 : EuclideanSpace ℝ ι) :
    (γ + χ * vRest + Matrix.linftyOpNorm W * Matrix.linftyVecNorm sInf ≤ L ^ 2 / (4 * α) →
      ∀ i : ι, nosConstDrive γ χ vRest ((W *ᵥ sInf) i) ≤ L ^ 2 / (4 * α)) ∧
    (γ + χ * vRest + ‖W‖ * ‖sL2‖ ≤ L ^ 2 / (4 * α) →
      ∀ i : ι, nosConstDrive γ χ vRest ((W *ᵥ sL2.ofLp) i) ≤ L ^ 2 / (4 * α)) :=
  ⟨fun _ i ↦ by rw [nosConstDrive_eq]; linarith [(mulVec_apply_le_linftyOpNorm W sInf i).1],
    fun _ i ↦ by rw [nosConstDrive_eq]; linarith [(euclidean_norm_mulVec_le W sL2).2 i]⟩

/-- Operational margin $\Delta_{\mathrm{op}}$ has slope $-1$ in $I_{\max}$, is strictly
decreasing, and is positive iff $\gamma + I_{\max} < L^2 / (4\alpha)$. -/
theorem hasDerivAt_opMargin_IMax (α L γ IMax : ℝ) :
    HasDerivAt (fun x ↦ opMargin α L γ x) (-1) IMax ∧ StrictAnti (fun x ↦ opMargin α L γ x) ∧
      (0 < opMargin α L γ IMax ↔ γ + IMax < L ^ 2 / (4 * α)) := by
  have hder : ∀ x : ℝ, HasDerivAt (fun y ↦ opMargin α L γ y) (-1) x := fun x ↦ by
    rw [show (fun y ↦ opMargin α L γ y) = fun y ↦ (L ^ 2 / (4 * α) - γ) - y from by
      ext y; rw [opMargin_eq]; ring]
    exact ((hasDerivAt_id x).const_sub (L ^ 2 / (4 * α) - γ)).congr_deriv (by ring)
  refine ⟨hder IMax, strictAnti_of_hasDerivAt_neg hder fun _ ↦ by norm_num, ?_⟩
  rw [opMargin_eq]; constructor <;> intro h <;> linarith

theorem opMarginRest_pos_iff (α L γ χ vRest IMax : ℝ) :
    0 < opMarginRest α L γ χ vRest IMax ↔ γ + χ * vRest + IMax < L ^ 2 / (4 * α) := by
  rw [opMarginRest_eq]; constructor <;> intro h <;> linarith

/-- Increasing subthreshold damping $\chi$ in $L < 0$ strictly enlarges $\Delta_{\mathrm{op}}$. -/
theorem opMargin_strictMono_chi {α β lam χ₁ χ₂ a b μ γ IMax : ℝ}
    (hα : 0 < α) (hL₁ : nosLinSlope β lam χ₁ a b μ < 0) (hχ : χ₁ < χ₂) :
    opMargin α (nosLinSlope β lam χ₁ a b μ) γ IMax <
      opMargin α (nosLinSlope β lam χ₂ a b μ) γ IMax := by
  have hdiff : nosLinSlope β lam χ₂ a b μ - nosLinSlope β lam χ₁ a b μ = -(χ₂ - χ₁) := by
    rw [nosLinSlope_eq, nosLinSlope_eq]; ring
  have hdiv : nosLinSlope β lam χ₁ a b μ ^ 2 / (4 * α) <
      nosLinSlope β lam χ₂ a b μ ^ 2 / (4 * α) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith)
  rw [opMargin_eq, opMargin_eq]; linarith

/-- Unconditional Table 4 witness yielding a unique equilibrium $v^* \in [0, 1]$ lying strictly
inside $(0, 1)$. -/
theorem exists_unique_equilibrium_Icc_zero_one_witness :
    let α : ℝ := 7 / 10; let κ : ℝ := 2; let β : ℝ := 1 / 10; let γ : ℝ := 1 / 10
    let lam : ℝ := 1 / 5; let χ : ℝ := 1 / 20; let vRest : ℝ := 0
    let a : ℝ := 1; let b : ℝ := 6 / 5; let μ : ℝ := 1 / 5; let IStar : ℝ := 1 / 10
    let L := nosLinSlope β lam χ a b μ; let C := nosConstDrive γ χ vRest IStar
    α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ κ ∈ ({1 / 2, 2} : Set ℝ) ∧
      β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧ γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧
      lam ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧ χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧
      a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧ b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧
      μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧
      (∃! vStar, vStar ∈ Set.Icc (0 : ℝ) 1 ∧ nosEqMap α κ L C vStar = 0) ∧
      (∃ vStar ∈ Set.Ioo (0 : ℝ) 1, nosEqMap α κ L C vStar = 0) := by
  dsimp only
  set L := nosLinSlope (1 / 10) (1 / 5) (1 / 20) 1 (6 / 5) (1 / 5) with hL_def
  set C := nosConstDrive (1 / 10) (1 / 20) 0 (1 / 10) with hC_def
  have hL : L = -23 / 20 := by rw [hL_def, nosLinSlope_eq]; norm_num
  have hC : C = 1 / 5 := by rw [hC_def, nosConstDrive_eq]; norm_num
  have hm_sq : fSatDerivMax (7 / 10) 2 ^ 2 = 1323 / 12800 := by
    rw [fSatDerivMax_eq]; field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hm_pos : 0 < fSatDerivMax (7 / 10) 2 := by rw [fSatDerivMax_eq]; positivity
  have hm_lt : fSatDerivMax (7 / 10) 2 < 7 / 20 := by by_contra hge; nlinarith [hm_sq, hm_pos]
  have hneg : ∀ v ∈ Set.Icc (0 : ℝ) 1, fSatDeriv (7 / 10) 2 v + L < 0 := fun v _ ↦ by
    linarith [fSatDeriv_le_fSatDerivMax (show (0 : ℝ) < 7 / 10 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) v, hL]
  have hF0 : nosEqMap (7 / 10) 2 L C 0 = 1 / 5 := by rw [nosEqMap_zero, hC]
  have hF1 : nosEqMap (7 / 10) 2 L C 1 = -43 / 60 := by
    rw [nosEqMap_eq, fSat_eq, hL, hC]; norm_num
  obtain ⟨vStar, ⟨hvMem, hvZero⟩, hvUniq⟩ :=
    existsUnique_Icc_zero_one_nosEqMap (by norm_num) hneg (by rw [hF0, hF1]; norm_num)
  have hv0 : vStar ≠ 0 := by intro h; rw [h, hF0] at hvZero; norm_num at hvZero
  have hv1 : vStar ≠ 1 := by intro h; rw [h, hF1] at hvZero; norm_num at hvZero
  exact ⟨by norm_num, by simp, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨vStar, ⟨hvMem, hvZero⟩, hvUniq⟩,
    vStar, ⟨lt_of_le_of_ne hvMem.1 hv0.symm, lt_of_le_of_ne hvMem.2 hv1⟩, hvZero⟩

/-- Graph-coupling $\ell_\infty$ and $\ell_2$ norm bounds guarantee nodewise exact saturating
equilibria in $[0, -L / (2\alpha)]$. -/
theorem exists_network_equilibria_of_graph_norm_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α κ L γ χ vRest : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hL : L < 0)
    (W : Matrix ι ι ℝ) (sInf : ι → ℝ) (sL2 : EuclideanSpace ℝ ι) :
    ((∀ i : ι, 0 ≤ nosConstDrive γ χ vRest ((W *ᵥ sInf) i)) →
      γ + χ * vRest + Matrix.linftyOpNorm W * Matrix.linftyVecNorm sInf ≤ L ^ 2 / (4 * α) →
      ∀ i : ι, ∃ vStar ∈ Set.Icc 0 (-L / (2 * α)),
        nosEqMap α κ L (nosConstDrive γ χ vRest ((W *ᵥ sInf) i)) vStar = 0) ∧
    ((∀ i : ι, 0 ≤ nosConstDrive γ χ vRest ((W *ᵥ sL2.ofLp) i)) →
      γ + χ * vRest + ‖W‖ * ‖sL2‖ ≤ L ^ 2 / (4 * α) →
      ∀ i : ι, ∃ vStar ∈ Set.Icc 0 (-L / (2 * α)),
        nosEqMap α κ L (nosConstDrive γ χ vRest ((W *ᵥ sL2.ofLp) i)) vStar = 0) := by
  have hcap := nosConstDrive_le_quad_cap_of_graph_norm_bounds (α := α) (L := L) (γ := γ)
    (χ := χ) (vRest := vRest) W sInf sL2
  exact ⟨fun h0 hbound i ↦ (exists_root_nosEqMap_of_quad_bound hα hκ hL (h0 i) (hcap.1 hbound i)).2,
    fun h0 hbound i ↦ (exists_root_nosEqMap_of_quad_bound hα hκ hL (h0 i) (hcap.2 hbound i)).2⟩

end Papers.arxiv_2509_23516

end

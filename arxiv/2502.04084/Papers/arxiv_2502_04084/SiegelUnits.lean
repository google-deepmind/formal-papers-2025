module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04084.Defs

import PaperLib.NumberTheory.ModularForms.KubertLangConverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_04084.Cusps
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Siegel Functions, $X_1(p)$ Congruence Criterion, and Cusp Vanishing Orders

Formalization of Sections 3 and 4 of Lupoian (`arXiv:2502.04084v1`): elementary Siegel-function
transformations and $q$-expansion asymptotics (`trans2`, `ordga`), Kubert--Lang modular units
on $X(N)$ and $X(p)$ and descent from $X_1(p)$ (`KLthm`), the coset decomposition of
$\Gamma_1(p)/\Gamma(p)$ (`cosetG1pGp`), explicit transformation of $E_i$ and $F_i$ (`transFE`),
both directions of the congruence criterion for $\prod E_i^{e_i} F_i^{f_i}$ (`X1pcongs`, under
standard Lean axioms), and cusp divisor formulas (`coeff_div_siegelProd_X1`, `ordsvansX1`).

## Main declarations

* `Papers.arxiv_2502_04084.siegelFunction_neg`,
  `Papers.arxiv_2502_04084.siegelFunction_add_int`,
  `Papers.arxiv_2502_04084.siegelFunction_smul_SL2Z`,
  `Papers.arxiv_2502_04084.ordga`: Siegel-function transformations and $q$-order at $\infty$.
* `Papers.arxiv_2502_04084.KLthm_forward`, `Papers.arxiv_2502_04084.KLthm_iff`,
  `Papers.arxiv_2502_04084.KLthm_forward_Xp`, `Papers.arxiv_2502_04084.KLthm_iff_Xp`,
  `Papers.arxiv_2502_04084.exists_siegelProd_eq_of_isModularUnit_X1`: Kubert--Lang
  characterization on $X(N)$ ($\gcd(N, 6) = 1$, $N = 1$ or prime power) and $X(p)$ and descent
  from $X_1(p)$.
* `Papers.arxiv_2502_04084.PrimeData.cosetRep`,
  `Papers.arxiv_2502_04084.PrimeData.cosetG1pGp_exhaust`,
  `Papers.arxiv_2502_04084.PrimeData.transFE`: $\Gamma_1(p)/\Gamma(p)$ coset representatives
  and transformation formulas for $E_i$ and $F_i$.
* `Papers.arxiv_2502_04084.PrimeData.X1Congruences`,
  `Papers.arxiv_2502_04084.PrimeData.X1pcongs`: necessary and sufficient congruences for
  $\prod_i E_i^{e_i} F_i^{f_i}$ to be a modular unit on $\Gamma_1(p)$ (under standard Lean axioms).
* `Papers.arxiv_2502_04084.PrimeData.coeff_div_siegelProd_X1`,
  `Papers.arxiv_2502_04084.PrimeData.div_eq_sum_P_add_sum_Q`,
  `Papers.arxiv_2502_04084.PrimeData.ordsvansX1`: cusp order formulas for Siegel products and
  $E_i, F_i$ products on $X_1(p)$.
-/

public section

open Asymptotics Filter Matrix
open Complex hiding exp_nat_mul
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups Real Topology

namespace Papers.arxiv_2502_04084

/-! ### 1. Siegel Functions: Transformations and Asymptotics (`main.tex` §3.1) -/

/-- Proposition `trans2` (i): `g_{-a}(τ) = -g_a(τ)`. -/
theorem siegelFunction_neg (a : Fin 2 → ℝ) (τ : ℂ) :
    siegelFunction (-a) τ = -siegelFunction a τ :=
  ModularForm.siegelFunction_neg_vec a τ

/-- Proposition `trans2` (ii): integral shift transformation `g_{a + b}(τ) = ε(a, b) g_a(τ)`. -/
theorem siegelFunction_add_int (a : Fin 2 → ℝ) (b : Fin 2 → ℤ) (τ : ℍ) :
    siegelFunction (a + fun j ↦ (b j : ℝ)) τ =
      (-1 : ℂ) ^ (b 0 * b 1 + b 0 + b 1) *
        cexp (-(π * Complex.I * (b 0 * a 1 - b 1 * a 0))) * siegelFunction a τ :=
  siegelFunction_add_intCast a b τ.im_pos

/-- Proposition `trans2` (iii): `SL₂(ℤ)` transformation `g_a(γ • τ) = ζ(γ) g_{a γ}(τ)` with
`ζ(γ) ^ 12 = 1` independent of `a` and `τ`. -/
theorem siegelFunction_smul_SL2Z (γ : SL(2, ℤ)) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧ ∀ (a : Fin 2 → ℝ) (τ : ℍ),
      siegelFunction a ↑(γ • τ) =
        ζ * siegelFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ :=
  exists_siegelFunction_smul_eq_mul γ

/-- Uniqueness of the `SL₂(ℤ)` multiplier `ζ(γ)` in `siegelFunction_smul_SL2Z`. -/
theorem siegelFunction_multiplier_unique {γ : SL(2, ℤ)} {ζ₁ ζ₂ : ℂ}
    (h₁ : ∀ (a : Fin 2 → ℝ) (τ : ℍ), siegelFunction a ↑(γ • τ) =
      ζ₁ * siegelFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ)
    (h₂ : ∀ (a : Fin 2 → ℝ) (τ : ℍ), siegelFunction a ↑(γ • τ) =
      ζ₂ * siegelFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ) :
    ζ₁ = ζ₂ := by
  let a₀ : Fin 2 → ℝ := ![0, 1 / 2] ᵥ* (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have h := (h₁ a₀ UpperHalfPlane.I).symm.trans (h₂ a₀ UpperHalfPlane.I)
  rw [Matrix.SpecialLinearGroup.vecMul_map_inv_vecMul_map] at h
  refine mul_right_cancel₀ (siegelFunction_ne_zero (fun s hs ↦ ?_) UpperHalfPlane.I.im_pos) h
  have hs1 : (1 / 2 : ℝ) = (s 1 : ℝ) := by simpa using congrFun hs 1
  have hs2 : (1 : ℤ) = 2 * s 1 := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 1 : ℝ))
  omega

/-- Exact transformation of `g_a` under `T^m` (`m : ℤ`):
`g_a(T^m • τ) = exp(π i / 6)^m * g_{(a₀, m a₀ + a₁)}(τ)`. -/
theorem siegelFunction_T_zpow_smul (m : ℤ) (a : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction a ↑((ModularGroup.T ^ m) • τ) =
      cexp (π * Complex.I / 6) ^ m * siegelFunction ![a 0, (m : ℝ) * a 0 + a 1] τ := by
  have hT_nat (k : ℕ) : ∀ (r : Fin 2 → ℝ) (z : ℍ),
      siegelFunction r ↑((ModularGroup.T ^ k) • z) =
        cexp (π * Complex.I / 6) ^ k * siegelFunction ![r 0, (k : ℝ) * r 0 + r 1] z := by
    induction k with
    | zero =>
      intro r z; simp only [pow_zero, one_smul, one_mul, Nat.cast_zero, zero_mul, zero_add]
      congr 1; ext j; fin_cases j <;> rfl
    | succ k ih =>
      intro r z
      rw [pow_succ', mul_smul, UpperHalfPlane.modular_T_smul,
        show (((1 : ℝ) +ᵥ ((ModularGroup.T ^ k) • z) : ℍ) : ℂ) =
          (((ModularGroup.T ^ k) • z : ℍ) : ℂ) + 1 from by simp [add_comm],
        siegelFunction_apply_add_one, ih, ← mul_assoc, ← pow_succ']
      congr 2; ext j; fin_cases j <;> simp; ring
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa [zpow_natCast] using hT_nat k a τ
  · have hpos := hT_nat k ![a 0, -((k : ℝ) * a 0) + a 1] ((ModularGroup.T ^ (-(k : ℤ))) • τ)
    have hinv : (ModularGroup.T ^ k) • ((ModularGroup.T ^ (-(k : ℤ))) • τ) = τ := by
      rw [← mul_smul, ← zpow_natCast, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_smul]
    have hvec : ![a 0, (k : ℝ) * a 0 + (-((k : ℝ) * a 0) + a 1)] = a := by
      ext j; fin_cases j <;> simp
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hpos
    rw [hinv, hvec] at hpos
    rw [_root_.zpow_neg (cexp _), zpow_natCast (cexp _)]
    refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k (Complex.exp_ne_zero _))).mpr ?_
    simpa [add_comm, Int.cast_neg, neg_mul] using hpos.symm

/-- For non-integral `a / N`, `g_{a / N}^{12 N}` is a modular unit on `X(N)` (`main.tex:568`). -/
theorem isModularUnit_siegelFunction_pow_twelve_mul {N : ℕ} [NeZero N] (a : Fin 2 → ℤ)
    (ha : ¬ ((N : ℤ) ∣ a 0 ∧ (N : ℤ) ∣ a 1)) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma N)
      (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N : ℤ)) := by
  rw [show (fun τ : ℍ ↦ siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N : ℤ)) =
      fun τ : ℍ ↦ ∏ _x : Unit, siegelFunction (fun j ↦ (a j : ℝ) / N) τ ^ (12 * N : ℤ) from
    funext fun τ ↦ by simp]
  refine ModularForm.exists_meromorphicFunction_siegelProd (H := CongruenceSubgroup.Gamma N)
    Finset.univ (fun _ j ↦ (a j : ℝ) / N) (fun _ ↦ (12 * N : ℤ)) ?_ ?_
  · intro _ _ t ht
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact ha ⟨⟨t 0, by exact_mod_cast (by rw [← congrFun ht 0, mul_div_cancel₀ _ hN0] :
      (a 0 : ℝ) = N * t 0)⟩, ⟨t 1, by exact_mod_cast (by
        rw [← congrFun ht 1, mul_div_cancel₀ _ hN0] : (a 1 : ℝ) = N * t 1)⟩⟩
  · intro γ hγ τ
    have hinv := siegelFunction_div_pow_twelve_mul_smul_of_mem_Gamma a N (dvd_mul_left N 6) hγ τ
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one,
      show ((12 * N : ℤ) : ℤ) = ((12 * N : ℕ) : ℤ) from by push_cast; rfl, zpow_natCast]
      using hinv

private lemma fract_vec_nonint {a : Fin 2 → ℝ} (ha : ∀ t : Fin 2 → ℤ, a ≠ fun j ↦ (t j : ℝ)) :
    ∀ t : Fin 2 → ℤ, ![Int.fract (a 0), a 1] ≠ fun j ↦ (t j : ℝ) := fun t ht ↦
  ha ![t 0 + ⌊a 0⌋, t 1] (funext fun j ↦ by
    fin_cases j
    · have h0 : Int.fract (a 0) = (t 0 : ℝ) := congrFun ht 0
      calc a 0 = Int.fract (a 0) + (⌊a 0⌋ : ℝ) := (Int.fract_add_floor (a 0)).symm
        _ = ((t 0 + ⌊a 0⌋ : ℤ) : ℝ) := by rw [h0]; push_cast; ring
    · simpa using congrFun ht 1)

private lemma norm_siegelFunction_fract (a : Fin 2 → ℝ) (τ : ℍ) :
    ‖siegelFunction a τ‖ = ‖siegelFunction ![Int.fract (a 0), a 1] τ‖ := by
  have heq : a = ![Int.fract (a 0), a 1] + fun j ↦ ((![⌊a 0⌋, 0] : Fin 2 → ℤ) j : ℝ) := by
    ext j; fin_cases j <;> simp [Int.fract_add_floor]
  rw [heq, siegelFunction_add_int _ _ τ, norm_mul, norm_mul, norm_zpow, norm_neg,
    norm_one, _root_.one_zpow, one_mul, Complex.norm_exp]
  simp [Complex.I_re, Complex.I_im]

/-- Exact norm-asymptotic of a single Siegel function `g_a(τ)` as `Im τ → ∞`, for any
`a : Fin 2 → ℝ` outside `ℤ²`. -/
theorem tendsto_norm_siegelFunction_div_rpow_fract {a : Fin 2 → ℝ}
    (ha : ∀ t : Fin 2 → ℤ, a ≠ fun j ↦ (t j : ℝ)) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun τ : ℍ ↦
        ‖siegelFunction a τ‖ /
          ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ ^
            ((1 / 2 : ℝ) * bernoulliFun 2 (Int.fract (a 0))))
      atImInfty (𝓝 L) := by
  refine ⟨if Int.fract (a 0) = 0 then ‖1 - cexp (2 * π * Complex.I * a 1)‖ else 1, ?_, ?_⟩
  · split_ifs with hz
    · exact norm_ne_zero_iff.mpr <| by
        simpa only [ofReal_zero, zero_mul, zero_add] using
          TauCeti.UpperHalfPlane.one_sub_exp_two_pi_I_ne_zero (x := 0) (y := a 1)
            (τ := Complex.I) (by simp) fun k _ hk ↦
              fract_vec_nonint ha ![0, k] (by ext j; fin_cases j <;> simp_all)
    · exact one_ne_zero
  · have ht := TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow
      (r := ![Int.fract (a 0), a 1]) (Int.fract_nonneg (a 0)) (Int.fract_lt_one (a 0))
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show bernoulliFun 2 (Int.fract (a 0)) / 2 =
        (1 / 2 : ℝ) * bernoulliFun 2 (Int.fract (a 0)) from by ring] at ht
    exact ht.congr fun τ ↦ by rw [norm_siegelFunction_fract a τ]

/-- Proposition `ordga` (`main.tex:569-575`): for `a ∉ ℤ²`, the logarithmic `q`-order of `g_a(τ)`
at `∞` is `(1 / 2) * B₂({a₀})`. -/
theorem ordga {a : Fin 2 → ℝ} (ha : ∀ t : Fin 2 → ℤ, a ≠ fun j ↦ (t j : ℝ)) :
    Tendsto (fun τ : ℍ ↦
        Real.log ‖siegelFunction a τ‖ / Real.log ‖cexp (2 * π * Complex.I * (τ : ℂ))‖)
      atImInfty (𝓝 ((1 / 2 : ℝ) * bernoulliFun 2 (Int.fract (a 0)))) := by
  have ht := TauCeti.ModularForm.tendsto_log_norm_siegelFunction_div_log_norm_q
    (r := ![Int.fract (a 0), a 1]) (Int.fract_nonneg (a 0)) (Int.fract_lt_one (a 0))
    (fract_vec_nonint ha)
  rw [Matrix.cons_val_zero, show bernoulliFun 2 (Int.fract (a 0)) / 2 =
    (1 / 2 : ℝ) * bernoulliFun 2 (Int.fract (a 0)) from by ring] at ht
  exact ht.congr fun τ ↦ by rw [norm_siegelFunction_fract a τ]

/-- Cusp-order specialization of `ordga` for a single Siegel function power `g_a^m` on `X_H`. -/
theorem order_ofCusp_siegelFunction_pow {H : Subgroup SL(2, ℤ)} (a : Fin 2 → ℝ) (m : ℤ)
    (ha : ∀ t : Fin 2 → ℤ, a ≠ fun j ↦ (t j : ℝ))
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ, (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      ((siegelFunction a τ ^ m : ℂ) : OnePoint ℂ))
    (γ : SL(2, ℤ)) (D : (H.map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    ∃ k : ℤ,
      MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit)
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) = (k : WithTop ℤ) ∧
      (k : ℝ) = (D.width / 2) * (m : ℝ) * bernoulliFun 2 (Int.fract
        ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
  obtain ⟨k, hord, hreal⟩ := ModularForm.order_ofCusp_siegelProd (Finset.univ : Finset Unit)
    (fun _ ↦ a) (fun _ ↦ m) (fun _ _ ↦ ha) (fun τ ↦ by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one] using hu τ)
    γ D hσ
  exact ⟨k, hord, by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, mul_assoc]
      using hreal⟩

/-! ### 2. Modular Units on `X(p)` (`main.tex` §3.2, `Thm \ref{KLthm}`) -/

private lemma nonIntegral_zmod_filter {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N)
    (ha : a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0)) :
    ¬ ((N : ℤ) ∣ ((a 0).val : ℤ) ∧ (N : ℤ) ∣ ((a 1).val : ℤ)) := fun ⟨hd0, hd1⟩ ↦
  (Finset.mem_filter.mp ha).2 <| funext fun j ↦ (ZMod.val_eq_zero _).mp <|
    Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp (by fin_cases j <;> assumption)) (ZMod.val_lt _)

/-- Theorem `KLthm` (forward direction, standard Lean axioms): if `Nat.Coprime N 6` and the
exponents `m` satisfy the four Kubert--Lang congruences modulo `N` and `12`, then
`∏_{a ≠ 0} g_{a/N}^{m_a}` is a modular unit on `X(N)`. -/
theorem KLthm_forward {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6) (m : (Fin 2 → ZMod N) → ℤ)
    (h₀ : (N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 0).val : ℤ) ^ 2)
    (h₁ : (N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * ((a 1).val : ℤ) ^ 2)
    (h₀₁ : (N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
      m a * (((a 0).val : ℤ) * ((a 1).val : ℤ)))
    (h₁₂ : (12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma N) fun τ : ℍ ↦
      ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
        siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a :=
  ModularForm.isModularUnit_siegelProd_of_kubertLang hN _ (fun a j ↦ ((a j).val : ℤ)) m
    nonIntegral_zmod_filter h₀ h₁ h₀₁ h₁₂

/-- Theorem `KLthm` (forward direction specialized to prime level `p ≥ 5`, standard Lean axioms).
-/
theorem KLthm_forward_Xp (d : PrimeData) (m : (Fin 2 → ZMod d.p) → ℤ)
    (h₀ : (d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
      m a * ((a 0).val : ℤ) ^ 2)
    (h₁ : (d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
      m a * ((a 1).val : ℤ) ^ 2)
    (h₀₁ : (d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
      m a * (((a 0).val : ℤ) * ((a 1).val : ℤ)))
    (h₁₂ : (12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0), m a) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma d.p) fun τ : ℍ ↦
      ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
        siegelFunction (fun j ↦ ((a j).val : ℝ) / d.p) τ ^ m a :=
  KLthm_forward d.coprime_p_six m h₀ h₁ h₀₁ h₁₂

/-- Theorem `KLthm` (`main.tex:579-593`, full Kubert--Lang characterization on `X(N)` for any
level `N` coprime to `6` with `N = 1` or `N` a prime power, matching Kubert--Lang, Ch. 4,
Thm. 1.3, p. 83, and using `PaperLib.ModularForm.kubertLang_modularUnit_representation`;
`main.tex:579-593` omits this prime-power condition before specializing to prime level `p ≥ 5`
on `main.tex:595`). -/
theorem KLthm_iff {N : ℕ} [NeZero N] (hN : Nat.Coprime N 6) (hNpp : N = 1 ∨ IsPrimePow N)
    (f : ℍ → ℂ) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma N) f ↔
      ∃ (c : ℂˣ) (m : (Fin 2 → ZMod N) → ℤ),
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * ((a 0).val : ℤ) ^ 2) ∧
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * ((a 1).val : ℤ) ^ 2) ∧
        ((N : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
          m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
        ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0), m a) ∧
        ∀ τ : ℍ,
          f τ = (c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod N)).filter (· ≠ 0),
            siegelFunction (fun j ↦ ((a j).val : ℝ) / N) τ ^ m a :=
  PaperLib.ModularForm.kubertLang_modularUnit_iff hN hNpp f

/-- Theorem `KLthm` (full characterization on `X(p)` for prime `p ≥ 5`, using
`PaperLib.ModularForm.kubertLang_modularUnit_representation`). -/
theorem KLthm_iff_Xp (d : PrimeData) (f : ℍ → ℂ) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma d.p) f ↔
      ∃ (c : ℂˣ) (m : (Fin 2 → ZMod d.p) → ℤ),
        ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
          m a * ((a 0).val : ℤ) ^ 2) ∧
        ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
          m a * ((a 1).val : ℤ) ^ 2) ∧
        ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
          m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
        ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0), m a) ∧
        ∀ τ : ℍ,
          f τ = (c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
            siegelFunction (fun j ↦ ((a j).val : ℝ) / d.p) τ ^ m a :=
  PaperLib.ModularForm.kubertLang_modularUnit_iff d.coprime_p_six (Or.inr d.hp.isPrimePow) f

/-- Descent from `X₁(p)` to `X(p)`: every modular unit on `X₁(p)` has a Kubert--Lang
Siegel-product representation at level `p` (using
`PaperLib.ModularForm.kubertLang_modularUnit_representation`). -/
theorem exists_siegelProd_eq_of_isModularUnit_X1 (d : PrimeData) {f : ℍ → ℂ}
    (hf : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) f) :
    ∃ (c : ℂˣ) (m : (Fin 2 → ZMod d.p) → ℤ),
      ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
        m a * ((a 0).val : ℤ) ^ 2) ∧
      ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
        m a * ((a 1).val : ℤ) ^ 2) ∧
      ((d.p : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
        m a * (((a 0).val : ℤ) * ((a 1).val : ℤ))) ∧
      ((12 : ℤ) ∣ ∑ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0), m a) ∧
      ∀ τ : ℍ,
        f τ = (c : ℂ) * ∏ a ∈ (Finset.univ : Finset (Fin 2 → ZMod d.p)).filter (· ≠ 0),
          siegelFunction (fun j ↦ ((a j).val : ℝ) / d.p) τ ^ m a :=
  PaperLib.ModularForm.exists_siegelProd_eq_of_isModularUnit_of_Gamma_le d.coprime_p_six
    (Or.inr d.hp.isPrimePow) (CongruenceSubgroup.Gamma_le_Gamma1 d.p) hf

/-! ### 3. Coset Representatives of `Γ₁(p) / Γ(p)` and Transformation of `E_i, F_i` -/

namespace PrimeData

/-- Coset representative `γ_k = !![1, α^k; 0, 1] = T^(α^k) ∈ Γ₁(p)` for `k : Fin (d.p - 1)`. -/
def cosetRep (d : PrimeData) (k : Fin (d.p - 1)) : SL(2, ℤ) :=
  ModularGroup.T ^ (d.α ^ (k : ℕ))

theorem cosetRep_def (d : PrimeData) (k : Fin (d.p - 1)) :
    d.cosetRep k = ModularGroup.T ^ (d.α ^ (k : ℕ)) := by rfl

@[simp]
theorem cosetRep_coe (d : PrimeData) (k : Fin (d.p - 1)) :
    (d.cosetRep k : Matrix (Fin 2) (Fin 2) ℤ) = !![1, d.α ^ (k : ℕ); 0, 1] := by
  rw [cosetRep_def, ModularGroup.coe_T_zpow]

theorem cosetRep_mem_Gamma1 (d : PrimeData) (k : Fin (d.p - 1)) :
    d.cosetRep k ∈ CongruenceSubgroup.Gamma1 d.p :=
  CongruenceSubgroup.T_zpow_mem_Gamma1 d.p (d.α ^ (k : ℕ))

private theorem exists_fin_alpha_pow_eq_zmod (d : PrimeData) {b : ZMod d.p} (hb : b ≠ 0) :
    ∃ k : Fin (d.p - 1), (d.α : ZMod d.p) ^ (k : ℕ) = b := by
  obtain ⟨z, hz⟩ :=
    Subgroup.mem_zpowers_iff.mp (d.zpowers_uα_eq_top ▸ Subgroup.mem_top (Units.mk0 b hb))
  let p1 : ℤ := ((d.p - 1 : ℕ) : ℤ)
  have hp1 : (0 : ℤ) < p1 := by dsimp [p1]; have := d.hp5; omega
  have h1 : d.uα ^ p1 = 1 := by dsimp [p1]; rw [zpow_natCast]; ext; simp [d.hα.pow_eq_one]
  rw [← Int.mul_ediv_add_emod z p1, _root_.zpow_add, _root_.zpow_mul, h1, _root_.one_zpow,
    one_mul] at hz
  refine ⟨⟨(z % p1).toNat, by have := Int.emod_lt_of_pos z hp1; omega⟩, ?_⟩
  have hval := congrArg Units.val hz
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg z hp1.ne'), zpow_natCast] at hval
  simpa using hval

/-- Lemma `cosetG1pGp` (`main.tex:633-637`): `{γ_0, ..., γ_{p-2}, I}` exhausts all right cosets
of `Γ(p)` in `Γ₁(p)`. -/
theorem cosetG1pGp_exhaust (d : PrimeData) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 d.p) :
    (∃ k : Fin (d.p - 1), γ * (d.cosetRep k)⁻¹ ∈ CongruenceSubgroup.Gamma d.p) ∨
      γ ∈ CongruenceSubgroup.Gamma d.p := by
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  by_cases hb : (γ 0 1 : ZMod d.p) = 0
  · exact Or.inr ((CongruenceSubgroup.Gamma_mem).mpr ⟨hγ.1, hb, hγ.2.2, hγ.2.1⟩)
  · obtain ⟨k, hk⟩ := d.exists_fin_alpha_pow_eq_zmod hb
    refine Or.inl ⟨k, (CongruenceSubgroup.Gamma_mem).mpr ?_⟩
    have hent (i j : Fin 2) : (γ * (d.cosetRep k)⁻¹) i j =
        γ i 0 * !![1, -(d.α ^ (k : ℕ)); 0, 1] 0 j +
          γ i 1 * !![1, -(d.α ^ (k : ℕ)); 0, 1] 1 j := by
      have hmul : ((γ * (d.cosetRep k)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -(d.α ^ (k : ℕ)); 0, 1] := by
        rw [Matrix.SpecialLinearGroup.coe_mul, cosetRep_def, ← _root_.zpow_neg,
          ModularGroup.coe_T_zpow]
      rw [congrFun (congrFun hmul i) j, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by simp [hent, hγ.1], by simp [hent, hγ.1, hk],
      by simp [hent, hγ.2.2], by simp [hent, hγ.2.2, hγ.2.1]⟩

/-- Distinct representatives in `{γ_0, ..., γ_{p-2}, I}` represent distinct cosets of
`Γ(p)` in `Γ₁(p)`. -/
theorem cosetG1pGp_disjoint (d : PrimeData) :
    (∀ k : Fin (d.p - 1), d.cosetRep k ∉ CongruenceSubgroup.Gamma d.p) ∧
      ∀ k₁ k₂ : Fin (d.p - 1), k₁ ≠ k₂ →
        d.cosetRep k₁ * (d.cosetRep k₂)⁻¹ ∉ CongruenceSubgroup.Gamma d.p := by
  refine ⟨fun k hk ↦ ?_, fun k₁ k₂ hne hk ↦ ?_⟩
  · exact pow_ne_zero (k : ℕ) d.alpha_zmod_ne_zero <| by
      simpa [cosetRep_def, ModularGroup.coe_T_zpow] using
        (CongruenceSubgroup.Gamma_mem).mp hk |>.2.1
  · have hmul : d.cosetRep k₁ * (d.cosetRep k₂)⁻¹ =
        ModularGroup.T ^ (d.α ^ (k₁ : ℕ) - d.α ^ (k₂ : ℕ)) := by
      rw [cosetRep_def, cosetRep_def, ← _root_.zpow_sub, sub_eq_add_neg]
    have h01 := (CongruenceSubgroup.Gamma_mem).mp (hmul ▸ hk) |>.2.1
    simp only [ModularGroup.coe_T_zpow, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Int.cast_sub, Int.cast_pow] at h01
    exact hne (Fin.ext (d.hα.injOn_pow (Finset.mem_range.mpr k₁.isLt)
      (Finset.mem_range.mpr k₂.isLt) (sub_eq_zero.mp h01)))

/-! #### Flattened Index Representation for `E_i, F_i` and Transformation Under `T^m` -/

private def augAlpha (d : PrimeData) : Option (Fin (d.p - 1)) → ℤ
  | none => 0
  | some j => d.α ^ (j : ℕ)

private lemma card_option_fin_p_sub_one (d : PrimeData) :
    Fintype.card (Option (Fin (d.p - 1))) = d.p := by
  rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (by have := d.hp5; omega)]

private noncomputable def augAlphaEquivZMod (d : PrimeData) :
    Option (Fin (d.p - 1)) ≃ ZMod d.p :=
  Equiv.ofBijective (fun x ↦ (d.augAlpha x : ZMod d.p))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (none | j₁) (none | j₂) h
      · rfl
      · exact absurd (by simpa [augAlpha] using h.symm) (pow_ne_zero _ d.alpha_zmod_ne_zero)
      · exact absurd (by simpa [augAlpha] using h) (pow_ne_zero _ d.alpha_zmod_ne_zero)
      · exact congrArg some (Fin.ext (d.hα.injOn_pow (Finset.mem_range.mpr j₁.isLt)
          (Finset.mem_range.mpr j₂.isLt) (by simpa [augAlpha] using h))),
      by rw [d.card_option_fin_p_sub_one, ZMod.card]⟩)

private lemma siegelE_eq_prod_option (d : PrimeData) (i : Fin d.n) (τ : ℍ) :
    d.siegelE i τ = ∏ x : Option (Fin (d.p - 1)),
      siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.augAlpha x : ℝ) / d.p] τ := by
  rw [siegelE_def, Fintype.prod_option, augAlpha, Int.cast_zero, zero_div,
    ← Fin.prod_univ_eq_prod_range
      (fun j ↦ siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.α : ℝ) ^ j / d.p] τ)]
  simp only [augAlpha, Int.cast_pow]

private lemma prod_zpow_complex {ι : Type*} (s : Finset ι) (g : ι → ℂ) (m : ℤ) :
    (∏ x ∈ s, g x) ^ m = ∏ x ∈ s, g x ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

/-- For every `i : Fin d.n` and `τ : ℍ`, `d.siegelE i τ ≠ 0`. -/
theorem siegelE_ne_zero (d : PrimeData) (i : Fin d.n) (τ : ℍ) : d.siegelE i τ ≠ 0 := by
  rw [d.siegelE_eq_prod_option]
  refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ siegelFunction_ne_zero (fun t ht ↦ ?_) τ.im_pos
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have h0 := congrFun ht 0; simp only [Matrix.cons_val_zero] at h0; field_simp [hp0] at h0
  exact d.not_p_dvd_alpha_pow i.1 ⟨t 0, by exact_mod_cast (by linarith :
    (d.α : ℝ) ^ (i : ℕ) = (d.p : ℝ) * (t 0 : ℝ))⟩

/-- For every `i : Fin d.n` and `τ : ℍ`, `d.siegelF i τ ≠ 0`. -/
theorem siegelF_ne_zero (d : PrimeData) (i : Fin d.n) (τ : ℍ) : d.siegelF i τ ≠ 0 := by
  rw [siegelF_def]
  refine siegelFunction_ne_zero (fun t ht ↦ ?_) τ.im_pos
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have h1 := congrFun ht 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; field_simp [hp0] at h1
  exact d.not_p_dvd_alpha_pow i.1 ⟨t 1, by exact_mod_cast (by linarith :
    (d.α : ℝ) ^ (i : ℕ) = (d.p : ℝ) * (t 1 : ℝ))⟩

/-- Transformation of `F_i` under `T^m` (`m : ℤ`): `F_i(T^m • τ) = exp(π i / 6)^m * F_i(τ)`. -/
theorem siegelF_T_zpow_smul (d : PrimeData) (i : Fin d.n) (m : ℤ) (τ : ℍ) :
    d.siegelF i ↑((ModularGroup.T ^ m) • τ) = cexp (π * Complex.I / 6) ^ m * d.siegelF i τ := by
  rw [siegelF_def, siegelFunction_T_zpow_smul]; simp [siegelF_def]

/-- Transformation of `E_i` under `T^m` (`m : ℤ`):
`E_i(T^m • τ) = exp(π i / 6)^(m * p) * (-1)^(m * α^i) * exp(π i * m * α^(2i) / p) * E_i(τ)`.
-/
theorem siegelE_T_zpow_smul (d : PrimeData) (i : Fin d.n) (m : ℤ) (τ : ℍ) :
    d.siegelE i ↑((ModularGroup.T ^ m) • τ) =
      cexp (π * Complex.I / 6) ^ (m * d.p) * (-1 : ℂ) ^ (m * d.α ^ (i : ℕ)) *
        cexp (π * Complex.I * ((m * d.α ^ (2 * (i : ℕ)) : ℤ) : ℂ) / d.p) * d.siegelE i τ := by
  rw [d.siegelE_eq_prod_option, d.siegelE_eq_prod_option]
  let e := (d.augAlphaEquivZMod.trans
    (Equiv.addRight ((m * d.α ^ (i : ℕ) : ℤ) : ZMod d.p))).trans d.augAlphaEquivZMod.symm
  let n : Option (Fin (d.p - 1)) → ℤ := fun x ↦
    (d.augAlpha x + m * d.α ^ (i : ℕ) - d.augAlpha (e x)) / d.p
  have hn_eq (x : Option (Fin (d.p - 1))) :
      d.augAlpha x + m * d.α ^ (i : ℕ) = d.augAlpha (e x) + n x * d.p := by
    have he : (d.augAlpha (e x) : ZMod d.p) =
        (d.augAlpha x : ZMod d.p) + ((m * d.α ^ (i : ℕ) : ℤ) : ZMod d.p) :=
      d.augAlphaEquivZMod.apply_symm_apply _
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by push_cast; rw [he]; push_cast; ring :
        ((d.augAlpha x + m * d.α ^ (i : ℕ) - d.augAlpha (e x) : ℤ) : ZMod d.p) = 0)
    have hnk : n x = k := by
      dsimp only [n]; rw [hk, mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast d.hp.ne_zero)]
    rw [hnk]
    linear_combination hk
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hterm (x : Option (Fin (d.p - 1))) :
      siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.augAlpha x : ℝ) / d.p]
          ↑((ModularGroup.T ^ m) • τ) =
        cexp (π * Complex.I / 6) ^ m * (-1 : ℂ) ^ n x *
          cexp (π * Complex.I * ((n x * d.α ^ (i : ℕ) : ℤ) : ℂ) / d.p) *
          siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.augAlpha (e x) : ℝ) / d.p] τ := by
    rw [siegelFunction_T_zpow_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hvec : ![(d.α : ℝ) ^ (i : ℕ) / d.p,
          (m : ℝ) * ((d.α : ℝ) ^ (i : ℕ) / d.p) + (d.augAlpha x : ℝ) / d.p] =
        ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.augAlpha (e x) : ℝ) / d.p] +
          fun j ↦ ((![0, n x] : Fin 2 → ℤ) j : ℝ) := by
      ext j; fin_cases j
      · simp
      · have hq : (d.augAlpha x : ℝ) + (m : ℝ) * (d.α : ℝ) ^ (i : ℕ) =
            (d.augAlpha (e x) : ℝ) + (n x : ℝ) * d.p := by exact_mod_cast hn_eq x
        change (m : ℝ) * ((d.α : ℝ) ^ (i : ℕ) / d.p) + (d.augAlpha x : ℝ) / d.p =
          (d.augAlpha (e x) : ℝ) / d.p + (n x : ℝ); field_simp [hp0]; linarith
    rw [hvec, siegelFunction_add_int _ _ τ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
      zero_mul, zero_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_natCast]
    rw [show -(π * Complex.I * (0 - (n x : ℂ) * ((d.α : ℂ) ^ (i : ℕ) / d.p))) =
        π * Complex.I * ((n x * d.α ^ (i : ℕ) : ℤ) : ℂ) / d.p from by push_cast; ring]; ring
  have hsum_n : ∑ x : Option (Fin (d.p - 1)), n x = m * d.α ^ (i : ℕ) := by
    apply mul_right_cancel₀ (by exact_mod_cast d.hp.ne_zero : (d.p : ℤ) ≠ 0)
    have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ ↦ hn_eq x
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      d.card_option_fin_p_sub_one, nsmul_eq_mul, e.sum_comp d.augAlpha, ← Finset.sum_mul]
      at hsum_eq
    linarith
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, d.card_option_fin_p_sub_one, ← zpow_natCast,
    ← _root_.zpow_mul, Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by norm_num : IsUnit (-1 : ℂ)),
    hsum_n, ← Complex.exp_sum, e.prod_comp (fun x ↦
      siegelFunction ![(d.α : ℝ) ^ (i : ℕ) / d.p, (d.augAlpha x : ℝ) / d.p] τ)]
  congr 2; simp only [← Finset.sum_div, ← Finset.mul_sum, ← Int.cast_sum]
  rw [← Finset.sum_mul, hsum_n]
  apply congrArg cexp
  push_cast
  rw [mul_assoc (m : ℂ), ← pow_add, ← two_mul]

/-- Proposition `transFE` (`main.tex:645-652`): transformation of `E_i` and `F_i` under the coset
representatives `d.cosetRep k` (`0 ≤ k ≤ p - 2`). -/
theorem transFE (d : PrimeData) (k : Fin (d.p - 1)) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧
      (∀ (a : Fin 2 → ℝ) (τ : ℍ), siegelFunction a ↑(d.cosetRep k • τ) =
        ζ * siegelFunction
          (a ᵥ* (d.cosetRep k : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ) ∧
      ∀ (i : Fin d.n) (τ : ℍ),
        d.siegelE i ↑(d.cosetRep k • τ) =
          ζ ^ d.p * (-1 : ℂ) ^ (d.α ^ ((i : ℕ) + (k : ℕ))) *
            cexp (π * Complex.I * ((d.α : ℂ) ^ (2 * (i : ℕ) + (k : ℕ))) / d.p) *
              d.siegelE i τ ∧
        d.siegelF i ↑(d.cosetRep k • τ) = ζ * d.siegelF i τ := by
  let ζ : ℂ := cexp (π * Complex.I / 6) ^ (d.α ^ (k : ℕ))
  refine ⟨ζ, by
      dsimp only [ζ]
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (d.α ^ (k : ℕ)), _root_.zpow_mul,
        zpow_natCast, exp_pi_mul_I_div_six_pow_twelve, _root_.one_zpow],
    fun a τ ↦ ?_, fun i τ ↦ ⟨?_, by rw [cosetRep_def, d.siegelF_T_zpow_smul]⟩⟩
  · rw [cosetRep_def, siegelFunction_T_zpow_smul]
    congr 2; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, ModularGroup.coe_T_zpow]
    ring
  · rw [cosetRep_def, d.siegelE_T_zpow_smul]
    rw [show cexp (π * Complex.I / 6) ^ (d.α ^ (k : ℕ) * d.p) = ζ ^ d.p from by
        dsimp only [ζ]; rw [← zpow_natCast, ← _root_.zpow_mul],
      show d.α ^ (k : ℕ) * d.α ^ (i : ℕ) = d.α ^ ((i : ℕ) + (k : ℕ)) from by
        rw [← pow_add, add_comm],
      show ((d.α ^ (k : ℕ) * d.α ^ (2 * (i : ℕ)) : ℤ) : ℂ) =
        (d.α : ℂ) ^ (2 * (i : ℕ) + (k : ℕ)) from by push_cast; rw [← pow_add, add_comm]]

/-! ### 4. Congruence Criterion on `X₁(p)` (`main.tex` §4, `Prop \ref{X1pcongs}`) -/

/-- The three congruence conditions characterizing when `∏ E_i^{e_i} F_i^{f_i}` is a modular
unit on `Γ₁(p)` (`main.tex` Proposition `X1pcongs`). -/
def X1Congruences (d : PrimeData) (e f : Fin d.n → ℤ) : Prop :=
  (d.p : ℤ) ∣ ∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ)) ∧
  (d.p : ℤ) ∣ ∑ i : Fin d.n, f i * d.α ^ (2 * (i : ℕ)) ∧
  (12 : ℤ) ∣ ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i)

theorem X1Congruences_def (d : PrimeData) (e f : Fin d.n → ℤ) :
    d.X1Congruences e f ↔
      (d.p : ℤ) ∣ ∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ)) ∧
      (d.p : ℤ) ∣ ∑ i : Fin d.n, f i * d.α ^ (2 * (i : ℕ)) ∧
      (12 : ℤ) ∣ ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i) := Iff.rfl

private abbrev EFIdx (d : PrimeData) : Type := (Fin d.n × Option (Fin (d.p - 1))) ⊕ Fin d.n

private def efVec (d : PrimeData) : EFIdx d → Fin 2 → ℤ
  | Sum.inl (i, x) => ![d.α ^ (i : ℕ), d.augAlpha x]
  | Sum.inr i => ![0, d.α ^ (i : ℕ)]

private def efExp (d : PrimeData) (e f : Fin d.n → ℤ) : EFIdx d → ℤ
  | Sum.inl (i, _) => e i
  | Sum.inr i => f i

private lemma efVec_nonIntegral_real (d : PrimeData) (k : EFIdx d) (t : Fin 2 → ℤ)
    (ht : (fun j ↦ (d.efVec k j : ℝ) / d.p) = fun j ↦ (t j : ℝ)) : False := by
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hd (j : Fin 2) : (d.p : ℤ) ∣ d.efVec k j := ⟨t j, by
    exact_mod_cast (by have := congrFun ht j; field_simp [hp0] at this; linarith :
      (d.efVec k j : ℝ) = (d.p : ℝ) * (t j : ℝ))⟩
  rcases k with ⟨i, _⟩ | i
  · exact d.not_p_dvd_alpha_pow i.1 (hd 0)
  · exact d.not_p_dvd_alpha_pow i.1 (hd 1)

private lemma efProd_eq_prod_efIdx (d : PrimeData) (e f : Fin d.n → ℤ) (τ : ℍ) :
    (∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i) =
      ∏ k : EFIdx d, siegelFunction (fun j ↦ (d.efVec k j : ℝ) / d.p) τ ^ d.efExp e f k := by
  conv_rhs => rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rw [Finset.prod_mul_distrib]; congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [d.siegelE_eq_prod_option, prod_zpow_complex]
    exact Finset.prod_congr rfl fun x _ ↦ by congr 2; ext j; fin_cases j <;> simp [efVec]
  · rw [siegelF_def]; congr 2; ext j; fin_cases j <;> simp [efVec]

private lemma sum_augAlpha_pow_zmod_zero (d : PrimeData) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∑ x : Option (Fin (d.p - 1)), (d.augAlpha x : ZMod d.p) ^ k = 0 := by
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
  simp only [Fintype.sum_option, augAlpha, Int.cast_zero, Int.cast_pow, zero_pow hk0, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((d.α : ZMod d.p) ^ j) ^ k)]
  have hne1 : (d.α : ZMod d.p) ^ k ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (d.hα.dvd_of_pow_eq_one k h1)
    have := d.hp5; rcases hk with rfl | rfl <;> omega
  have hmul := geom_sum_mul ((d.α : ZMod d.p) ^ k) (d.p - 1)
  rw [← pow_mul, mul_comm k, pow_mul, d.hα.pow_eq_one, one_pow, sub_self, mul_eq_zero] at hmul
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  exact hmul.resolve_right (sub_ne_zero.mpr hne1)

private lemma dvd_sum_augAlpha (d : PrimeData) :
    (d.p : ℤ) ∣ ∑ x : Option (Fin (d.p - 1)), d.augAlpha x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  simpa using d.sum_augAlpha_pow_zmod_zero (Or.inl rfl)

private lemma dvd_sum_augAlpha_sq (d : PrimeData) :
    (d.p : ℤ) ∣ ∑ x : Option (Fin (d.p - 1)), d.augAlpha x ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  exact d.sum_augAlpha_pow_zmod_zero (Or.inr rfl)

private lemma zpow_eq_one_of_dvd_twelve {ζ : ℂ} (h12 : ζ ^ 12 = 1) {z : ℤ}
    (hd : (12 : ℤ) ∣ z) : ζ ^ z = 1 := by
  rcases hd with ⟨q, rfl⟩
  rw [_root_.zpow_mul, show ζ ^ (12 : ℤ) = 1 from by exact_mod_cast h12, _root_.one_zpow]

private lemma neg_one_zpow_even_eq_one {a b : ℤ} (h : Even (a + b)) :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by
  rw [← _root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; exact Even.neg_one_zpow h

private lemma cexp_pi_I_mul_div_eq_one_iff {M : ℕ} (hM : M ≠ 0) {z : ℤ} :
    cexp (π * Complex.I * (z : ℂ) / M) = 1 ↔ (2 * (M : ℤ)) ∣ z := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hdiv : (z : ℂ) / (2 * M) = (k : ℂ) := mul_right_cancel₀ h2 (by
      rw [show ((z : ℂ) / (2 * M)) * (2 * π * Complex.I) = π * Complex.I * z / M by
        field_simp [hM0], hk])
    exact ⟨k, by exact_mod_cast (show (z : ℂ) = (2 * M * k : ℤ) by
      push_cast; field_simp [hM0] at hdiv; linear_combination hdiv)⟩
  · rintro ⟨k, rfl⟩
    rw [show π * Complex.I * ((2 * (M : ℤ) * k : ℤ) : ℂ) / M =
        (k : ℂ) * (2 * π * Complex.I) by push_cast; field_simp [hM0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

private lemma cexp_pi_I_div_p_sq_eq_one_dvd (d : PrimeData) {z : ℤ}
    (h : cexp (π * Complex.I * (z : ℂ) / d.p) ^ 2 = 1) : (d.p : ℤ) ∣ z := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π * Complex.I * z / d.p) =
      π * Complex.I * ((2 * z : ℤ) : ℂ) / d.p by push_cast; ring,
    cexp_pi_I_mul_div_eq_one_iff d.hp.ne_zero] at h
  exact Int.dvd_of_mul_dvd_mul_left (by decide) h

private lemma coprime_p_twelve (d : PrimeData) : IsCoprime (d.p : ℤ) 12 := by
  simpa [show ((2 * 6 : ℕ) : ℤ) = 12 by norm_num] using Nat.isCoprime_iff_coprime.mpr
    ((d.coprime_p_six.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right d.coprime_p_six)

private lemma neg_one_zpow_sq (z : ℤ) : ((-1 : ℂ) ^ z) ^ 2 = 1 := by
  rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm z, _root_.zpow_mul, zpow_natCast]; norm_num

private lemma even_sum_mul_alpha_sq_add (d : PrimeData) (c : Fin d.n → ℤ) :
    Even (∑ i : Fin d.n, c i * d.α ^ (2 * (i : ℕ)) + ∑ i : Fin d.n, c i * d.α ^ (i : ℕ)) := by
  have hd : Even (∑ i : Fin d.n, c i * (d.α ^ (2 * (i : ℕ)) - d.α ^ (i : ℕ))) :=
    Finset.even_sum _ fun i _ ↦ (show d.α ^ (2 * (i : ℕ)) - d.α ^ (i : ℕ) =
      d.α ^ (i : ℕ) * (d.α ^ (i : ℕ) - 1) by rw [two_mul, pow_add]; ring) ▸
      (Int.even_mul_pred_self _).mul_left _
  convert hd.add ⟨∑ i : Fin d.n, c i * d.α ^ (i : ℕ), two_mul _⟩ using 1
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

private lemma even_sum_mul_alpha_add_quot (d : PrimeData) (c : Fin d.n → ℤ) {q : ℤ}
    (hq : ∑ i : Fin d.n, c i * d.α ^ (2 * (i : ℕ)) = d.p * q) (m : ℤ) :
    Even (m * ∑ i : Fin d.n, c i * d.α ^ (i : ℕ) + m * q) := by
  rcases d.p_odd with ⟨r, hr⟩
  have hp1 : Even (((d.p : ℤ) - 1) * q) :=
    ⟨r * q, by rw [show (d.p : ℤ) = 2 * r + 1 by exact_mod_cast hr]; ring⟩
  have heq : ∑ i : Fin d.n, c i * d.α ^ (i : ℕ) + q =
      (∑ i : Fin d.n, c i * d.α ^ (2 * (i : ℕ)) + ∑ i : Fin d.n, c i * d.α ^ (i : ℕ)) -
        ((d.p : ℤ) - 1) * q := by rw [hq]; ring
  simpa only [← mul_add] using (heq ▸ (d.even_sum_mul_alpha_sq_add c).sub hp1).mul_left m

private lemma efProd_T_zpow_smul (d : PrimeData) (e f : Fin d.n → ℤ) (m : ℤ) (τ : ℍ) :
    (∏ i : Fin d.n,
        d.siegelE i ↑((ModularGroup.T ^ m) • τ) ^ e i *
          d.siegelF i ↑((ModularGroup.T ^ m) • τ) ^ f i) =
      cexp (π * Complex.I / 6) ^ (m * ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i)) *
        (-1 : ℂ) ^ (m * ∑ i : Fin d.n, e i * d.α ^ (i : ℕ)) *
        cexp (π * Complex.I *
          ((m * ∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ)) : ℤ) : ℂ) / d.p) *
        ∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i := by
  have hterm (i : Fin d.n) :
      d.siegelE i ↑((ModularGroup.T ^ m) • τ) ^ e i *
          d.siegelF i ↑((ModularGroup.T ^ m) • τ) ^ f i =
        (cexp (π * Complex.I / 6) ^ (m * ((d.p : ℤ) * e i + f i)) *
          (-1 : ℂ) ^ (m * (e i * d.α ^ (i : ℕ))) *
          cexp (π * Complex.I * ((m * (e i * d.α ^ (2 * (i : ℕ))) : ℤ) : ℂ) / d.p)) *
          (d.siegelE i τ ^ e i * d.siegelF i τ ^ f i) := by
    rw [d.siegelE_T_zpow_smul, d.siegelF_T_zpow_smul, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
      show cexp (π * Complex.I / 6) ^ (m * ((d.p : ℤ) * e i + f i)) =
          (cexp (π * Complex.I / 6) ^ (m * d.p)) ^ e i *
            (cexp (π * Complex.I / 6) ^ m) ^ f i from by
        rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add₀ (Complex.exp_ne_zero _)]
        congr 1; ring,
      show (-1 : ℂ) ^ (m * (e i * d.α ^ (i : ℕ))) = ((-1 : ℂ) ^ (m * d.α ^ (i : ℕ))) ^ e i
        from by rw [← _root_.zpow_mul]; congr 1; ring,
      show cexp (π * Complex.I * ((m * (e i * d.α ^ (2 * (i : ℕ))) : ℤ) : ℂ) / d.p) =
          cexp (π * Complex.I * ((m * d.α ^ (2 * (i : ℕ)) : ℤ) : ℂ) / d.p) ^ e i from by
        rw [← Complex.exp_int_mul]; congr 1; push_cast; ring]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Complex.exp_ne_zero _).isUnit,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by norm_num : IsUnit (-1 : ℂ)),
    ← Complex.exp_sum]
  congr 2
  · congr 1 <;> rw [← Finset.mul_sum]
  · simp only [← Finset.sum_div, ← Finset.mul_sum]; congr 2; norm_cast; rw [Finset.mul_sum]

private lemma sum_efExp_eq (d : PrimeData) (e f : Fin d.n → ℤ) :
    ∑ k : EFIdx d, d.efExp e f k = ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [efExp, d.card_option_fin_p_sub_one, Finset.sum_add_distrib]

private lemma sum_efExp_mul_vec1_sq_eq (d : PrimeData) (e f : Fin d.n → ℤ) :
    ∑ k : EFIdx d, d.efExp e f k * d.efVec k 1 ^ 2 =
      (∑ i : Fin d.n, e i) * (∑ x : Option (Fin (d.p - 1)), d.augAlpha x ^ 2) +
        ∑ i : Fin d.n, f i * d.α ^ (2 * (i : ℕ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [efExp, efVec, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_mul, mul_comm _ 2]

/-- Proposition `X1pcongs` (`main.tex:606-711`), both directions under standard Lean axioms:
`∏ i, E_i(τ)^{e_i} F_i(τ)^{f_i}` is a modular unit for `Γ₁(p)` iff `(e, f)` satisfies
`d.X1Congruences e f`. -/
theorem X1pcongs (d : PrimeData) (e f : Fin d.n → ℤ) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p)
        (fun τ : ℍ ↦ ∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i) ↔
      d.X1Congruences e f := by
  let fn : ℍ → ℂ := fun τ ↦ ∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i
  change ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) fn ↔ d.X1Congruences e f
  let A : ℤ := ∑ i : Fin d.n, ((d.p : ℤ) * e i + f i)
  let S1 : ℤ := ∑ i : Fin d.n, e i * d.α ^ (i : ℕ)
  let S2 : ℤ := ∑ i : Fin d.n, e i * d.α ^ (2 * (i : ℕ))
  let Sf : ℤ := ∑ i : Fin d.n, f i * d.α ^ (2 * (i : ℕ))
  have hp0 : (d.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  constructor
  · intro hf
    obtain ⟨_, hne0, hinv, _⟩ :=
      (ModularForm.isModularUnit_iff_mdifferentiable (CongruenceSubgroup.Gamma1 d.p)).mp hf
    let τ₀ : ℍ := UpperHalfPlane.I; have hf0 : fn τ₀ ≠ 0 := hne0 τ₀
    -- Step 1: invariance at `T^p ∈ Γ₁(p)` gives `12 ∣ ∑ (p * e i + f i)`.
    have hTp_eq := hinv (ModularGroup.T ^ (d.p : ℤ))
      (CongruenceSubgroup.T_zpow_mem_Gamma1 d.p d.p) τ₀
    have hTp_ev := d.efProd_T_zpow_smul e f d.p τ₀
    change fn ((ModularGroup.T ^ (d.p : ℤ)) • τ₀) =
      cexp (π * Complex.I / 6) ^ ((d.p : ℤ) * A) * (-1 : ℂ) ^ ((d.p : ℤ) * S1) *
        cexp (π * Complex.I * (((d.p : ℤ) * S2 : ℤ) : ℂ) / d.p) * fn τ₀ at hTp_ev
    have hpar_Tp : Even ((d.p : ℤ) * S1 + S2) := by
      rcases d.p_odd with ⟨r, hr⟩
      have hev1 : Even (((d.p : ℤ) - 1) * S1) :=
        ⟨r * S1, by rw [show (d.p : ℤ) = 2 * r + 1 by exact_mod_cast hr]; ring⟩
      exact (show (d.p : ℤ) * S1 + S2 = ((d.p : ℤ) - 1) * S1 + (S2 + S1) by ring) ▸
        Even.add hev1 (d.even_sum_mul_alpha_sq_add e)
    rw [show cexp (π * Complex.I * (((d.p : ℤ) * S2 : ℤ) : ℂ) / d.p) = (-1 : ℂ) ^ S2 from by
        rw [show π * Complex.I * (((d.p : ℤ) * S2 : ℤ) : ℂ) / d.p = (S2 : ℂ) * (π * Complex.I) by
          push_cast; field_simp [hp0], Complex.exp_int_mul, Complex.exp_pi_mul_I],
      mul_assoc (cexp _ ^ _), neg_one_zpow_even_eq_one hpar_Tp, mul_one] at hTp_ev
    have h12 : (12 : ℤ) ∣ A := by
      have hz : cexp (π * Complex.I / 6) ^ ((d.p : ℤ) * A) = 1 :=
        mul_right_cancel₀ hf0 (hTp_ev.symm.trans (hTp_eq.trans (one_mul _).symm))
      rw [← Complex.exp_int_mul, show (((d.p : ℤ) * A : ℤ) : ℂ) * (π * Complex.I / 6) =
          π * Complex.I * (((d.p : ℤ) * A : ℤ) : ℂ) / (6 : ℕ) by push_cast; ring,
        cexp_pi_I_mul_div_eq_one_iff (M := 6) (by decide)] at hz
      exact d.coprime_p_twelve.symm.dvd_of_dvd_mul_left (by simpa using hz)
    -- Step 2: invariance at `T ∈ Γ₁(p)` and squaring gives `p ∣ ∑ e i * α^(2i)`.
    have hT_ev := d.efProd_T_zpow_smul e f 1 τ₀
    change fn ((ModularGroup.T ^ (1 : ℤ)) • τ₀) = cexp (π * Complex.I / 6) ^ (1 * A) *
      (-1 : ℂ) ^ (1 * S1) * cexp (π * Complex.I * ((1 * S2 : ℤ) : ℂ) / d.p) * fn τ₀ at hT_ev
    simp only [one_mul, zpow_eq_one_of_dvd_twelve exp_pi_mul_I_div_six_pow_twelve h12] at hT_ev
    have hdvd_e : (d.p : ℤ) ∣ S2 := cexp_pi_I_div_p_sq_eq_one_dvd d <| by
      have h1 : (-1 : ℂ) ^ S1 * cexp (π * Complex.I * (S2 : ℂ) / d.p) = 1 :=
        mul_right_cancel₀ hf0 (hT_ev.symm.trans ((hinv (ModularGroup.T ^ (1 : ℤ))
          (CongruenceSubgroup.T_zpow_mem_Gamma1 d.p 1) τ₀).trans (one_mul _).symm))
      have hsq := congrArg (fun z : ℂ ↦ z ^ 2) h1
      rwa [mul_pow, neg_one_zpow_sq, one_mul, one_pow] at hsq
    -- Step 3: invariance at `!![1, 0; p, 1] ∈ Γ(p) ≤ Γ₁(p)` gives `p ∣ ∑ f i * α^(2i)`.
    let γ₀ : SL(2, ℤ) := ⟨!![1, 0; (d.p : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
    have hγ₀_mem : γ₀ ∈ CongruenceSubgroup.Gamma1 d.p := CongruenceSubgroup.Gamma_le_Gamma1 d.p
      ((CongruenceSubgroup.Gamma_mem).mpr ⟨by simp [γ₀], by simp [γ₀], by simp [γ₀], by simp [γ₀]⟩)
    obtain ⟨ε, hε12, hε⟩ := siegelFunction_smul_SL2Z γ₀
    have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hε12; norm_num at hε12
    have hshift (k : EFIdx d) :
        siegelFunction (fun j ↦ (d.efVec k j : ℝ) / d.p) ↑(γ₀ • τ₀) =
          ε * (-1 : ℂ) ^ d.efVec k 1 *
            cexp (-(π * Complex.I * ((d.efVec k 1 ^ 2 : ℤ) : ℂ) / d.p)) *
            siegelFunction (fun j ↦ (d.efVec k j : ℝ) / d.p) τ₀ := by
      rw [hε, show (fun j ↦ (d.efVec k j : ℝ) / d.p) ᵥ*
            (γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
          (fun j ↦ (d.efVec k j : ℝ) / d.p) + fun j ↦ ((![d.efVec k 1, 0] : Fin 2 → ℤ) j : ℝ)
          from funext fun j ↦ by fin_cases j <;> simp [Matrix.vecMul, dotProduct, γ₀],
        siegelFunction_add_int _ _ τ₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_natCast, ← mul_assoc]
      congr 2; apply congrArg cexp; push_cast; ring
    obtain ⟨M, hM⟩ := d.dvd_sum_augAlpha_sq; let K : ℤ := (∑ i : Fin d.n, e i) * M
    have hγ₀_fn : fn (γ₀ • τ₀) =
        ε ^ A * (-1 : ℂ) ^ (∑ k : EFIdx d, d.efExp e f k * d.efVec k 1) *
          cexp (-(π * Complex.I * (((d.p : ℤ) * K + Sf : ℤ) : ℂ) / d.p)) * fn τ₀ := by
      have hterm (k : EFIdx d) :
          siegelFunction (fun j ↦ (d.efVec k j : ℝ) / d.p) ↑(γ₀ • τ₀) ^ d.efExp e f k =
            ε ^ d.efExp e f k * (-1 : ℂ) ^ (d.efExp e f k * d.efVec k 1) *
              cexp (-(π * Complex.I / d.p) * ((d.efExp e f k * d.efVec k 1 ^ 2 : ℤ) : ℂ)) *
              siegelFunction (fun j ↦ (d.efVec k j : ℝ) / d.p) τ₀ ^ d.efExp e f k := by
        rw [hshift k, mul_zpow, mul_zpow, mul_zpow, ← _root_.zpow_mul, ← Complex.exp_int_mul,
          mul_comm (d.efVec k 1) (d.efExp e f k)]
        congr 2; apply congrArg cexp; push_cast; ring
      simp only [fn, d.efProd_eq_prod_efIdx, hterm, Finset.prod_mul_distrib,
        Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hε0.isUnit,
        Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by norm_num : IsUnit (-1 : ℂ)),
        ← Complex.exp_sum, ← Finset.mul_sum, ← Int.cast_sum, d.sum_efExp_eq,
        d.sum_efExp_mul_vec1_sq_eq, hM]
      congr 2; push_cast [A, K, Sf]; ring_nf
      congr 3; apply Finset.sum_congr rfl; intro i _; ring
    have hγ₀_eq := hinv γ₀ hγ₀_mem τ₀
    rw [hγ₀_fn, zpow_eq_one_of_dvd_twelve hε12 h12, one_mul] at hγ₀_eq
    have hγ₀_sq : cexp (π * Complex.I * ((-Sf : ℤ) : ℂ) / d.p) ^ 2 = 1 := by
      have h1 : (-1 : ℂ) ^ (∑ k : EFIdx d, d.efExp e f k * d.efVec k 1) *
          cexp (-(π * Complex.I * (((d.p : ℤ) * K + Sf : ℤ) : ℂ) / d.p)) = 1 :=
        mul_right_cancel₀ hf0 (hγ₀_eq.trans (one_mul _).symm)
      have hsq := congrArg (fun z : ℂ ↦ z ^ 2) h1
      rw [mul_pow, neg_one_zpow_sq, one_mul, one_pow, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * -(π * Complex.I * (((d.p : ℤ) * K + Sf : ℤ) : ℂ) / d.p) =
          ((-K : ℤ) : ℂ) * (2 * π * Complex.I) +
            ((2 : ℕ) : ℂ) * (π * Complex.I * ((-Sf : ℤ) : ℂ) / d.p) by
          push_cast; field_simp [hp0]; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
        one_mul, Complex.exp_nat_mul] at hsq
      exact hsq
    exact ⟨hdvd_e, dvd_neg.mp (cexp_pi_I_div_p_sq_eq_one_dvd d hγ₀_sq), h12⟩
  · rintro ⟨he, hf, h12⟩
    have hg2 : Nat.gcd 2 d.p = 1 :=
      (d.coprime_p_six.coprime_dvd_right (by decide : 2 ∣ 6)).symm.gcd_eq_one
    have hg12 : Nat.gcd 12 d.p = 1 :=
      (Nat.isCoprime_iff_coprime.mp d.coprime_p_twelve.symm).gcd_eq_one
    have hkl₀ : ((Nat.gcd 2 d.p * d.p : ℕ) : ℤ) ∣
        ∑ k : EFIdx d, d.efExp e f k * d.efVec k 0 ^ 2 := by
      rw [hg2, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [efExp, efVec, d.card_option_fin_p_sub_one, ← Finset.mul_sum]
    have hkl₁ : ((Nat.gcd 2 d.p * d.p : ℕ) : ℤ) ∣
        ∑ k : EFIdx d, d.efExp e f k * d.efVec k 1 ^ 2 := by
      rw [hg2, one_mul, d.sum_efExp_mul_vec1_sq_eq]
      exact dvd_add (d.dvd_sum_augAlpha_sq.mul_left _) hf
    have hkl₀₁ : (d.p : ℤ) ∣ ∑ k : EFIdx d, d.efExp e f k * (d.efVec k 0 * d.efVec k 1) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [efExp, efVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ← mul_assoc, ← Finset.mul_sum]
      exact Finset.dvd_sum fun i _ ↦ d.dvd_sum_augAlpha.mul_left _
    have hkl₁₂ : (12 : ℤ) ∣ (Nat.gcd 12 d.p : ℤ) * ∑ k : EFIdx d, d.efExp e f k := by
      rw [hg12, Nat.cast_one, one_mul, d.sum_efExp_eq]; exact h12
    have hgamma_inv (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma d.p) (τ : ℍ) :
        fn (γ • τ) = fn τ := by
      simp only [fn, d.efProd_eq_prod_efIdx]
      exact prod_siegelFunction_div_zpow_smul_of_mem_Gamma Finset.univ d.efVec (d.efExp e f)
        hkl₀ hkl₁ hkl₀₁ hkl₁₂ hγ τ
    have hrep_inv (k : Fin (d.p - 1)) (τ : ℍ) : fn (d.cosetRep k • τ) = fn τ := by
      rw [cosetRep_def]; change (∏ i : Fin d.n, _) = fn τ
      rw [d.efProd_T_zpow_smul e f (d.α ^ (k : ℕ)) τ]; obtain ⟨q, hq⟩ := he
      have hcexp : cexp (π * Complex.I * ((d.α ^ (k : ℕ) * S2 : ℤ) : ℂ) / d.p) =
          (-1 : ℂ) ^ (d.α ^ (k : ℕ) * q) := by
        rw [show π * Complex.I * ((d.α ^ (k : ℕ) * S2 : ℤ) : ℂ) / d.p =
            ((d.α ^ (k : ℕ) * q : ℤ) : ℂ) * (π * Complex.I) by
          dsimp [S2]; rw [hq]; push_cast; field_simp [hp0],
          Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [zpow_eq_one_of_dvd_twelve exp_pi_mul_I_div_six_pow_twelve (h12.mul_left _), one_mul,
        hcexp, neg_one_zpow_even_eq_one (d.even_sum_mul_alpha_add_quot e hq _), one_mul]
    have hG1_inv : ∀ γ ∈ CongruenceSubgroup.Gamma1 d.p, ∀ τ : ℍ, fn (γ • τ) = fn τ := by
      intro γ hγ τ; rcases d.cosetG1pGp_exhaust hγ with ⟨k, hk⟩ | hγp
      · rw [show γ = (γ * (d.cosetRep k)⁻¹) * d.cosetRep k by group, mul_smul,
          hgamma_inv _ hk, hrep_inv k]
      · exact hgamma_inv γ hγp τ
    simp only [fn, d.efProd_eq_prod_efIdx] at hG1_inv ⊢
    exact ModularForm.exists_meromorphicFunction_siegelProd
      (H := CongruenceSubgroup.Gamma1 d.p) (r := fun k j ↦ (d.efVec k j : ℝ) / d.p)
      Finset.univ (d.efExp e f) (fun k _ ↦ d.efVec_nonIntegral_real k) hG1_inv

/-- Canonical construction of a modular unit `u : F_p d` from exponents `(e, f)` satisfying
`d.X1Congruences e f`. -/
noncomputable def modularUnitOfX1Congruences (d : PrimeData) {e f : Fin d.n → ℤ}
    (h : d.X1Congruences e f) : F_p d :=
  let hex := (ModularForm.isModularUnit_def (CongruenceSubgroup.Gamma1 d.p) _).mp
    ((d.X1pcongs e f).mpr h)
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

theorem modularUnitOfX1Congruences_apply (d : PrimeData) {e f : Fin d.n → ℤ}
    (h : d.X1Congruences e f) (τ : ℍ) :
    (((d.modularUnitOfX1Congruences h : (MeromorphicFunction (X1 d.p))ˣ) :
        MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      ((∏ i : Fin d.n, d.siegelE i τ ^ e i * d.siegelF i τ ^ f i : ℂ) : OnePoint ℂ) :=
  (Classical.choose_spec ((ModularForm.isModularUnit_def (CongruenceSubgroup.Gamma1 d.p) _).mp
    ((d.X1pcongs e f).mpr h))).2 τ

/-! ### 5. Cusp Divisor Sum and Exact Orders (`main.tex` §4, `Prop \ref{ordsvansX1}`) -/

private lemma bernoulliFun_two_fract_neg (x : ℝ) :
    bernoulliFun 2 (Int.fract (-x)) = bernoulliFun 2 (Int.fract x) := by
  by_cases h0 : Int.fract x = 0
  · rw [h0, show x = (⌊x⌋ : ℤ) by linarith [Int.fract_add_floor x], ← Int.cast_neg,
      Int.fract_intCast]
  · rw [Int.fract_neg h0, bernoulliFun_two, bernoulliFun_two]; ring

/-- The Bernoulli constant `d.bernA (i + j)` matches `(p / 2) * B₂({α^(i + j) / p})` even when
`n ≤ i + j`. -/
theorem bernA_cast_real_add (d : PrimeData) (i j : Fin d.n) :
    (d.bernA (i + j) : ℝ) =
      (d.p : ℝ) / 2 * bernoulliFun 2 (Int.fract ((d.α : ℝ) ^ ((i : ℕ) + (j : ℕ)) / d.p)) := by
  rw [d.bernA_cast_real]; congr 1
  by_cases hij : (i : ℕ) + (j : ℕ) < d.n
  · rw [Fin.val_add, Nat.mod_eq_of_lt hij]
  · have hsum : (i : ℕ) + (j : ℕ) = d.n + ((i + j : Fin d.n) : ℕ) := by
      have := i.isLt; have := j.isLt
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      push_cast; rw [hsum, pow_add, d.alpha_pow_n_eq_neg_one]; ring :
      ((d.α ^ ((i : ℕ) + (j : ℕ)) + d.α ^ ((i + j : Fin d.n) : ℕ) : ℤ) : ZMod d.p) = 0)
    have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
    have hq' : (d.α : ℝ) ^ ((i : ℕ) + (j : ℕ)) + (d.α : ℝ) ^ ((i + j : Fin d.n) : ℕ) =
        (d.p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [show (d.α : ℝ) ^ ((i : ℕ) + (j : ℕ)) / d.p =
          -((d.α : ℝ) ^ ((i + j : Fin d.n) : ℕ) / d.p) + (q : ℤ) by field_simp [hp0]; linarith,
      Int.fract_add_intCast, ← bernoulliFun_two_fract_neg]

private lemma sum_range_bernoulliFun_two_div (p : ℕ) (hp : p ≠ 0) :
    ∑ k ∈ Finset.range p, bernoulliFun 2 ((k : ℝ) / p) = 1 / (6 * (p : ℝ)) := by
  have hm := bernoulliFun_mul 2 hp 0; rw [mul_zero, bernoulliFun_two] at hm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add] at hm
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp; field_simp [hp0] at hm ⊢; linarith

private lemma fract_intCast_div_natCast (m : ℤ) (p : ℕ) (hp : 0 < p) :
    Int.fract ((m : ℝ) / p) = (((m : ZMod p).val : ℕ) : ℝ) / p := by
  have : NeZero p := ⟨hp.ne'⟩; have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h' : (m : ℝ) = (p : ℝ) * ((m / (p : ℤ) : ℤ) : ℝ) + (((m : ZMod p).val : ℕ) : ℝ) := by
    exact_mod_cast (by rw [ZMod.val_intCast m]; exact (Int.mul_ediv_add_emod m (p : ℤ)).symm :
      m = (p : ℤ) * (m / (p : ℤ)) + ((m : ZMod p).val : ℤ))
  rw [show (m : ℝ) / p = (((m : ZMod p).val : ℕ) : ℝ) / p + ((m / (p : ℤ) : ℤ) : ℝ) by
      field_simp [hp0]; linarith, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_lt_one (by exact_mod_cast hp)).mpr (by exact_mod_cast ZMod.val_lt (m : ZMod p))⟩]

/-- General cusp-divisor coefficients (`main.tex:725-734`): for any modular unit `u : F_p d`
represented on `ℍ` by `∏ k ∈ s, g_{r k}(τ)^{m k}` with non-integral `r k`, the divisor
coefficients at `P_i` and `Q_j` are `(1/2) ∑ m_k B₂({(r_k γ_{P_i})₀})` and
`(p/2) ∑ m_k B₂({(r_k γ_{Q_j})₀})`. -/
theorem coeff_div_siegelProd_X1 {ι : Type*} (d : PrimeData) (s : Finset ι)
    (r : ι → Fin 2 → ℝ) (m : ι → ℤ)
    (hr : ∀ k ∈ s, ∀ t : Fin 2 → ℤ, r k ≠ fun j ↦ (t j : ℝ)) (u : F_p d)
    (hu : ∀ τ : ℍ, ((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      ((∏ k ∈ s, siegelFunction (r k) τ ^ m k : ℂ) : OnePoint ℂ)) :
    (∀ i : Fin d.n,
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom
          (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) : Div_c d) :
          WeilDivisor (X1 d.p)) (d.pointP i) : ℝ) =
        (1 / 2 : ℝ) * ∑ k ∈ s, (m k : ℝ) * bernoulliFun 2 (Int.fract
          ((r k ᵥ* (d.gammaP i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) ∧
    (∀ j : Fin d.n,
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom
          (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) : Div_c d) :
          WeilDivisor (X1 d.p)) (d.pointQ j) : ℝ) =
        ((d.p : ℝ) / 2) * ∑ k ∈ s, (m k : ℝ) * bernoulliFun 2 (Int.fract
          ((r k ᵥ* (d.gammaQ j : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) := by
  let H := CongruenceSubgroup.Gamma1 d.p
  have hord (γ : SL(2, ℤ)) (w : ℝ)
      (hD : ∀ D : (H.map sl2zToPSL2R).CuspDatum, D.scaling = (sl2zToPSL2R γ)⁻¹ →
        D.cuspOrbit = H.cuspOrbitOfSL2Z γ ∧ D.width = w) :
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom H (Additive.ofMul u) : Div_c d) :
          WeilDivisor (X1 d.p)) (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z γ)) :
          ℝ) =
        (w / 2) * ∑ k ∈ s, (m k : ℝ) * bernoulliFun 2 (Int.fract
          ((r k ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) := by
    obtain ⟨D, -, hDσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul (sl2zToPSL2R γ) (OnePoint.infty : OnePoint ℝ))
    obtain ⟨z, hz_ord, hz_real⟩ := ModularForm.order_ofCusp_siegelProd
      (u := (u : (MeromorphicFunction (X1 d.p))ˣ)) s r m hr hu γ D hDσ
    have hcz := WithTop.coe_injective (by
      rw [ModularForm.coeff_modularUnitDivisorHom, toMul_ofMul, hz_ord] :
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom H (Additive.ofMul u) : Div_c d) :
        WeilDivisor (X1 d.p)) (Subgroup.CompactifiedQuotient.ofCusp D.cuspOrbit) : WithTop ℤ) = z)
    rw [← (hD D hDσ).1, hcz, ← (hD D hDσ).2]; exact hz_real
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [d.pointP_def, d.cuspOrbitP_def]
    exact hord (d.gammaP i) 1 fun D hσ ↦
      ⟨(d.cuspDatum_P i D hσ).1.trans (d.cuspOrbitP_def i), (d.cuspDatum_P i D hσ).2⟩
  · rw [d.pointQ_def, d.cuspOrbitQ_def]
    exact hord (d.gammaQ j) d.p fun D hσ ↦
      ⟨(d.cuspDatum_Q j D hσ).1.trans (d.cuspOrbitQ_def j), (d.cuspDatum_Q j D hσ).2⟩

private lemma sum_coeff_ofPoint_eq {α : Type*} {m : ℕ} {f : Fin m → α}
    (hf : Function.Injective f) (c : Fin m → ℤ) (i : Fin m) :
    ∑ k : Fin m, c k * WeilDivisor.coeff (WeilDivisor.ofPoint (f k)) (f i) = c i := by
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by rw [WeilDivisor.coeff_ofPoint_of_ne
    (fun he ↦ h (hf he).symm), mul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h),
    WeilDivisor.coeff_ofPoint_self, mul_one]

/-- Full cuspidal divisor expansion of a modular unit `u : F_p d` over `P_i` and `Q_j`. -/
theorem div_eq_sum_P_add_sum_Q (d : PrimeData) (u : F_p d) :
    ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) :
        Div_c d) : WeilDivisor (X1 d.p)) =
      (∑ i : Fin d.n,
        WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u) : Div_c d) : WeilDivisor (X1 d.p)) (d.pointP i) •
          WeilDivisor.ofPoint (d.pointP i)) +
      (∑ j : Fin d.n,
        WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
          (Additive.ofMul u) : Div_c d) : WeilDivisor (X1 d.p)) (d.pointQ j) •
          WeilDivisor.ofPoint (d.pointQ j)) := by
  classical
  let D := (ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
    (Additive.ofMul u) : Div_c d)
  apply WeilDivisor.ext; intro x
  simp only [WeilDivisor.coeff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul]
  change (D : WeilDivisor (X1 d.p)) x = (∑ i : Fin d.n, (D : WeilDivisor (X1 d.p)) (d.pointP i) *
      WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointP i)) x) +
    (∑ j : Fin d.n, (D : WeilDivisor (X1 d.p)) (d.pointQ j) *
      WeilDivisor.coeff (WeilDivisor.ofPoint (d.pointQ j)) x)
  cases x with
  | ofQuotient p =>
    have hx0 : (D : WeilDivisor (X1 d.p)) (Subgroup.CompactifiedQuotient.ofQuotient p) = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ by
        obtain ⟨C, hC⟩ := ((mem_Div_c d).mp D.2).2 h; cases hC
    simp [hx0, d.pointP_def, d.pointQ_def]
  | ofCusp C =>
    rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [← d.pointP_def, sum_coeff_ofPoint_eq d.pointP_injective]
      simp [WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ i _)]
    · rw [← d.pointQ_def, sum_coeff_ofPoint_eq d.pointQ_injective]
      simp [WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ _ j).symm]

private def zmodFinEquiv (p : ℕ) [NeZero p] : ZMod p ≃ Fin p :=
  ⟨fun z ↦ ⟨z.val, ZMod.val_lt z⟩, fun k ↦ (k : ZMod p), fun z ↦ ZMod.natCast_zmod_val z,
    fun k ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩

private lemma vecMul_div_gammaP_zero (d : PrimeData) (a : Fin 2 → ℤ) (i : Fin d.n) :
    ((fun r ↦ (a r : ℝ) / d.p) ᵥ*
      (d.gammaP i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
    ((a 0 * d.α ^ (i : ℕ) : ℤ) : ℝ) / d.p + (a 1 : ℝ) := by
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Int.coe_castRingHom, gammaP_apply_zero_zero, gammaP_apply_one_zero]
  push_cast; field_simp [hp0]

private lemma vecMul_div_gammaQ_zero (d : PrimeData) (a : Fin 2 → ℤ) (i : Fin d.n) :
    ((fun r ↦ (a r : ℝ) / d.p) ᵥ*
      (d.gammaQ i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
    (a 0 : ℝ) + ((a 1 * d.α ^ (i : ℕ) : ℤ) : ℝ) / d.p := by
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Int.coe_castRingHom, gammaQ_apply_zero_zero, gammaQ_apply_one_zero]
  push_cast; field_simp [hp0]

/-- Proposition `ordsvansX1` (`main.tex:736-742`): exact orders of vanishing of any modular unit
`u : F_p d` representing `∏ j, E_j^{e_j} F_j^{f_j}` at the cusps `P_i` and `Q_i`, expressed
rationally via `d.bernA`. -/
theorem ordsvansX1 (d : PrimeData) (e f : Fin d.n → ℤ) (u : F_p d)
    (hu : ∀ τ : ℍ, ((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      ((∏ j : Fin d.n, d.siegelE j τ ^ e j * d.siegelF j τ ^ f j : ℂ) : OnePoint ℂ)) :
    (∀ i : Fin d.n,
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom
          (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) : Div_c d) :
          WeilDivisor (X1 d.p)) (d.pointP i) : ℚ) =
        ∑ j : Fin d.n, (e j : ℚ) * d.bernA (i + j) + ∑ j : Fin d.n, (f j : ℚ) / 12) ∧
    (∀ i : Fin d.n,
      (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom
          (CongruenceSubgroup.Gamma1 d.p) (Additive.ofMul u) : Div_c d) :
          WeilDivisor (X1 d.p)) (d.pointQ i) : ℚ) =
        ∑ j : Fin d.n, (f j : ℚ) * d.bernA (i + j) + ∑ j : Fin d.n, (e j : ℚ) / 12) := by
  obtain ⟨hP, hQ⟩ := d.coeff_div_siegelProd_X1 Finset.univ (fun k r ↦ (d.efVec k r : ℝ) / d.p)
    (d.efExp e f) (fun k _ ↦ d.efVec_nonIntegral_real k) u
    fun τ ↦ by rw [hu τ, d.efProd_eq_prod_efIdx]
  have hp0 : (d.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  refine ⟨fun i ↦ Rat.cast_injective (α := ℝ) ?_, fun i ↦ Rat.cast_injective (α := ℝ) ?_⟩
  · have hi := hP i; rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hi
    have hE (j : Fin d.n) (x : Option (Fin (d.p - 1))) :
        Int.fract (((fun r ↦ (d.efVec (Sum.inl (j, x)) r : ℝ) / d.p) ᵥ*
          (d.gammaP i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
        Int.fract ((d.α : ℝ) ^ ((i : ℕ) + (j : ℕ)) / d.p) := by
      rw [d.vecMul_div_gammaP_zero]
      simp only [efVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.fract_add_intCast]
      push_cast; rw [← pow_add, add_comm (j : ℕ)]
    have hF (j : Fin d.n) : bernoulliFun 2 (Int.fract (((fun r ↦
        (d.efVec (Sum.inr j) r : ℝ) / d.p) ᵥ*
          (d.gammaP i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) = 1 / 6 := by
      rw [d.vecMul_div_gammaP_zero]; simp only [efVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, Int.cast_zero, zero_div, zero_add, Int.fract_intCast,
        bernoulliFun_two]; norm_num
    simp_rw [hE, hF, efExp, Finset.sum_const, Finset.card_univ, d.card_option_fin_p_sub_one,
      nsmul_eq_mul] at hi
    push_cast; rw [hi, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [d.bernA_cast_real_add i j]; ring
    · ring
  · have hi := hQ i; rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hi
    let φ : Option (Fin (d.p - 1)) ≃ Fin d.p :=
      (d.augAlphaEquivZMod.trans (MulAction.toPerm (d.uα ^ (i : ℕ)))).trans (zmodFinEquiv d.p)
    have hE (j : Fin d.n) (x : Option (Fin (d.p - 1))) :
        Int.fract (((fun r ↦ (d.efVec (Sum.inl (j, x)) r : ℝ) / d.p) ᵥ*
          (d.gammaQ i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
        ((φ x : ℕ) : ℝ) / d.p := by
      rw [d.vecMul_div_gammaQ_zero]; simp only [efVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_comm ((d.α ^ (j : ℕ) : ℤ) : ℝ), Int.fract_add_intCast,
        fract_intCast_div_natCast _ d.p d.hp.pos]
      exact congrArg (fun k : ℕ ↦ (k : ℝ) / d.p) (congrArg ZMod.val (by
        simp [augAlphaEquivZMod, Units.smul_def, mul_comm] :
        ((d.uα ^ (i : ℕ)) • d.augAlphaEquivZMod x) =
          ((d.augAlpha x * d.α ^ (i : ℕ) : ℤ) : ZMod d.p))).symm
    have hF (j : Fin d.n) :
        Int.fract (((fun r ↦ (d.efVec (Sum.inr j) r : ℝ) / d.p) ᵥ*
          (d.gammaQ i : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) =
        Int.fract ((d.α : ℝ) ^ ((i : ℕ) + (j : ℕ)) / d.p) := by
      rw [d.vecMul_div_gammaQ_zero]
      simp only [efVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.cast_zero, zero_add]
      push_cast; rw [← pow_add, add_comm (j : ℕ)]
    simp_rw [hE, hF, efExp, ← Finset.mul_sum,
      φ.sum_comp (fun k : Fin d.p ↦ bernoulliFun 2 ((k : ℝ) / d.p)),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bernoulliFun 2 ((k : ℝ) / d.p)) d.p,
      sum_range_bernoulliFun_two_div d.p d.hp.ne_zero] at hi
    push_cast; rw [hi, mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [d.bernA_cast_real_add i j]; ring
    · field_simp [hp0]; ring

/-! ### 6. Shared `E_i, F_i` Exponent Helpers for Sections 5–8 -/

/-- Canonical lift of a function `g : ℍ → ℂ` satisfying `IsModularUnit (Gamma1 d.p) g` into
`F_p d`. -/
noncomputable def modularUnitOfEq (d : PrimeData) {g : ℍ → ℂ}
    (hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g) : F_p d :=
  let hex := (ModularForm.isModularUnit_def (CongruenceSubgroup.Gamma1 d.p) g).mp hg
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- Pointwise evaluation of `d.modularUnitOfEq hg` on the upper half-plane. -/
theorem modularUnitOfEq_apply (d : PrimeData) {g : ℍ → ℂ}
    (hg : ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g) (τ : ℍ) :
    (((d.modularUnitOfEq hg : (MeromorphicFunction (X1 d.p))ˣ) :
        MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (g τ : OnePoint ℂ) :=
  (Classical.choose_spec
    ((ModularForm.isModularUnit_def (CongruenceSubgroup.Gamma1 d.p) g).mp hg)).2 τ

/-- Modular-unit membership criterion for any function `g` pointwise equal to
`∏ j, E_j^{e_j} F_j^{f_j}` with `d.X1Congruences e f`. -/
theorem isModularUnit_of_eq_ef (d : PrimeData) {g : ℍ → ℂ} {e f : Fin d.n → ℤ}
    (hcong : d.X1Congruences e f)
    (hg : ∀ τ : ℍ, g τ = ∏ j : Fin d.n, d.siegelE j τ ^ e j * d.siegelF j τ ^ f j) :
    ModularForm.IsModularUnit (CongruenceSubgroup.Gamma1 d.p) g :=
  (show g = fun τ ↦ ∏ j : Fin d.n, d.siegelE j τ ^ e j * d.siegelF j τ ^ f j from
    funext hg) ▸ (d.X1pcongs e f).mpr hcong

/-- Single-coordinate integer exponent vector supported at `i : Fin d.n` with value `c`. -/
def singleZ (d : PrimeData) (i : Fin d.n) (c : ℤ) : Fin d.n → ℤ :=
  fun j ↦ if j = i then c else 0

theorem sum_singleZ (d : PrimeData) (i : Fin d.n) (c : ℤ) :
    ∑ j : Fin d.n, d.singleZ i c j = c := by simp [singleZ]

theorem sum_singleZ_rat (d : PrimeData) (i : Fin d.n) (c : ℤ) :
    ∑ j : Fin d.n, (d.singleZ i c j : ℚ) = (c : ℚ) := by
  rw [← Int.cast_sum, sum_singleZ]

theorem sum_singleZ_mul_int (d : PrimeData) (i : Fin d.n) (c : ℤ) (w : Fin d.n → ℤ) :
    ∑ j : Fin d.n, d.singleZ i c j * w j = c * w i := by simp [singleZ, ite_mul]

theorem sum_singleZ_mul_rat (d : PrimeData) (i : Fin d.n) (c : ℤ) (w : Fin d.n → ℚ) :
    ∑ j : Fin d.n, (d.singleZ i c j : ℚ) * w j = (c : ℚ) * w i := by
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [singleZ, hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]; simp [singleZ]

theorem prod_siegelE_singleZ (d : PrimeData) (i : Fin d.n) (c : ℤ) (τ : ℍ) :
    ∏ j : Fin d.n, d.siegelE j τ ^ d.singleZ i c j = d.siegelE i τ ^ c := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [singleZ, hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]; simp [singleZ]

theorem prod_siegelF_singleZ (d : PrimeData) (i : Fin d.n) (c : ℤ) (τ : ℍ) :
    ∏ j : Fin d.n, d.siegelF j τ ^ d.singleZ i c j = d.siegelF i τ ^ c := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [singleZ, hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]; simp [singleZ]

theorem prod_siegelE_add (d : PrimeData) (e₁ e₂ : Fin d.n → ℤ) (τ : ℍ) :
    (∏ j : Fin d.n, d.siegelE j τ ^ (e₁ j + e₂ j)) =
      (∏ j : Fin d.n, d.siegelE j τ ^ e₁ j) * ∏ j : Fin d.n, d.siegelE j τ ^ e₂ j := by
  simp_rw [zpow_add₀ (d.siegelE_ne_zero _ τ), Finset.prod_mul_distrib]

theorem prod_siegelF_add (d : PrimeData) (f₁ f₂ : Fin d.n → ℤ) (τ : ℍ) :
    (∏ j : Fin d.n, d.siegelF j τ ^ (f₁ j + f₂ j)) =
      (∏ j : Fin d.n, d.siegelF j τ ^ f₁ j) * ∏ j : Fin d.n, d.siegelF j τ ^ f₂ j := by
  simp_rw [zpow_add₀ (d.siegelF_ne_zero _ τ), Finset.prod_mul_distrib]

theorem alpha_pow_two_mul_add_two_mul_n_sub_one (d : PrimeData) (k : ℕ) :
    (d.α : ZMod d.p) ^ (2 * k + 2) * (d.α : ZMod d.p) ^ (2 * (d.n - 1)) =
      (d.α : ZMod d.p) ^ (2 * k) := by
  rw [← pow_add, show 2 * k + 2 + 2 * (d.n - 1) = (d.p - 1) + 2 * k by
    have := d.two_mul_n; have := d.n_pos; omega, pow_add, d.hα.pow_eq_one, one_mul]


/-! ### 1. Pointwise Evaluation and Constant Units in `F_p d` -/

/-- Evaluation of the identity modular unit `1 : F_p d` on `ℍ`. -/
theorem F_p_one_apply (d : PrimeData) (τ : ℍ) :
    ((((1 : F_p d) : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = ((1 : ℂ) : OnePoint ℂ) := by
  simp

/-- Pointwise evaluation of a product in `F_p d` on `ℍ`. -/
theorem F_p_mul_apply (d : PrimeData) {u v : F_p d} {a b : ℂ} {τ : ℍ}
    (hu : (((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (a : OnePoint ℂ))
    (hv : (((v : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (b : OnePoint ℂ)) :
    ((((u * v : F_p d) : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      ((a * b : ℂ) : OnePoint ℂ) := by
  change ((u.1 : MeromorphicFunction (X1 d.p)) * (v.1 : MeromorphicFunction (X1 d.p)))
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) = ((a * b : ℂ) : OnePoint ℂ)
  rw [MeromorphicFunction.mul_apply (by rw [hu]; exact OnePoint.coe_ne_infty a)
      (by rw [hv]; exact OnePoint.coe_ne_infty b),
    MeromorphicFunction.finitePart_of_eq_coe hu,
    MeromorphicFunction.finitePart_of_eq_coe hv]

/-- Pointwise evaluation of an inverse in `F_p d` on `ℍ`. -/
theorem F_p_inv_apply (d : PrimeData) {u : F_p d} {a : ℂ} {τ : ℍ}
    (hu : (((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (a : OnePoint ℂ)) :
    ((((u⁻¹ : F_p d) : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      ((a⁻¹ : ℂ) : OnePoint ℂ) := by
  have huτ := (ModularForm.mem_modularUnitSubgroup.mp u.2) τ
  rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, MeromorphicFunction.inv_apply huτ.2 huτ.1,
    MeromorphicFunction.finitePart_of_eq_coe hu]

/-- Pointwise evaluation of an integer power `u ^ k` in `F_p d` on `ℍ`. -/
theorem F_p_zpow_apply (d : PrimeData) {u : F_p d} {a : ℂ} (k : ℤ) {τ : ℍ}
    (hu : (((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (a : OnePoint ℂ)) :
    ((((u ^ k : F_p d) : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      ((a ^ k : ℂ) : OnePoint ℂ) := by
  have ha0 : a ≠ 0 := fun h0 ↦
    ((ModularForm.mem_modularUnitSubgroup.mp u.2) τ).1 (by rw [hu, h0])
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [_root_.zpow_add, zpow_one, zpow_add₀ ha0, zpow_one]
    exact d.F_p_mul_apply ih hu
  | pred m ih =>
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, zpow_add₀ ha0, _root_.zpow_neg_one]
    exact d.F_p_mul_apply ih (d.F_p_inv_apply hu)

/-- Pointwise evaluation of a finite product in `F_p d` on `ℍ`. -/
theorem F_p_prod_apply {ι : Type*} (d : PrimeData) (s : Finset ι) (u : ι → F_p d)
    (g : ι → ℂ) {τ : ℍ}
    (hu : ∀ i ∈ s, (((u i : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = (g i : OnePoint ℂ)) :
    ((((∏ i ∈ s, u i : F_p d) : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      ((∏ i ∈ s, g i : ℂ) : OnePoint ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact d.F_p_mul_apply (hu i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- Two modular units in `F_p d` agreeing at every point of `ℍ` are equal. -/
theorem F_p_ext_of_forall_tau (d : PrimeData) {u v : F_p d}
    (h : ∀ τ : ℍ, (((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) =
      (((v : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)))) : u = v := by
  apply Subtype.ext; apply Units.ext; apply MeromorphicFunction.ext
  have hd : DenseRange (Subgroup.CompactifiedQuotient.ofQuotient
      (Γ := (CongruenceSubgroup.Gamma1 d.p).map sl2zToPSL2R)) :=
    Subgroup.CompactifiedQuotient.dense_range_ofQuotient
  exact congrFun (hd.equalizer (u.1 : MeromorphicFunction (X1 d.p)).mdifferentiable.continuous
    (v.1 : MeromorphicFunction (X1 d.p)).mdifferentiable.continuous
    (funext fun q ↦ Quotient.inductionOn q h))

/-- Canonical embedding of a nonzero complex constant `c : ℂˣ` into `F_p d`. -/
noncomputable def constantUnit (d : PrimeData) (c : ℂˣ) : F_p d :=
  ⟨Units.map (algebraMap ℂ (MeromorphicFunction (X1 d.p))).toMonoidHom c,
    ModularForm.mem_modularUnitSubgroup.mpr fun _ ↦ by simp [c.ne_zero]⟩

@[simp]
theorem constantUnit_apply (d : PrimeData) (c : ℂˣ) (τ : ℍ) :
    (((d.constantUnit c : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
        (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) = ((c : ℂ) : OnePoint ℂ) := by
  simp [constantUnit]

@[simp]
theorem constantUnit_one (d : PrimeData) : d.constantUnit 1 = 1 :=
  d.F_p_ext_of_forall_tau fun τ ↦ by simp

@[simp]
theorem constantUnit_mul (d : PrimeData) (a b : ℂˣ) :
    d.constantUnit (a * b) = d.constantUnit a * d.constantUnit b :=
  d.F_p_ext_of_forall_tau fun τ ↦ by
    rw [d.constantUnit_apply, Units.val_mul,
      d.F_p_mul_apply (d.constantUnit_apply a τ) (d.constantUnit_apply b τ)]

theorem constantUnit_injective (d : PrimeData) : Function.Injective d.constantUnit := by
  intro a b hab
  apply Units.ext
  have hτ := congrArg (fun u : F_p d ↦
    (((u : (MeromorphicFunction (X1 d.p))ˣ) : MeromorphicFunction (X1 d.p))
      (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ UpperHalfPlane.I)))) hab
  exact OnePoint.coe_injective (by simpa using hτ)

theorem constantUnit_mem_constantUnits (d : PrimeData) (c : ℂˣ) :
    d.constantUnit c ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) :=
  ModularForm.mem_constantUnits.mpr ⟨c, rfl⟩

theorem mem_constantUnits_iff (d : PrimeData) {u : F_p d} :
    u ∈ ModularForm.constantUnits (CongruenceSubgroup.Gamma1 d.p) ↔
      ∃ c : ℂˣ, u = d.constantUnit c := by
  constructor
  · intro hu
    obtain ⟨c, hc⟩ := ModularForm.mem_constantUnits.mp hu
    exact ⟨c, Subtype.ext (Units.ext hc.symm)⟩
  · rintro ⟨c, rfl⟩
    exact d.constantUnit_mem_constantUnits c

end PrimeData

end Papers.arxiv_2502_04084

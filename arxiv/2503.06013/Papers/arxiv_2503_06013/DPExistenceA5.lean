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

public import Papers.arxiv_2503_06013.BirationalMap
public import Papers.arxiv_2503_06013.Equations
public import Papers.arxiv_2503_06013.DPUniqueness
public import Papers.arxiv_2503_06013.WeylGroupA5
public import Papers.arxiv_2503_06013.WeylRelationsA5
public import Papers.arxiv_2503_06013.TranslationsA5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence and Rationality of $A_5^{(1)}$-Type Discrete Painlevé Transcendents

This module formalizes the complete Lemma 2.1 (ii) —
existence, initial conditions, generic pole-avoidance, path-order independence, and
uniqueness — directly over the base rational function field
$K(F_{0,0}, G_{0,0}) \cong \mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon, F_{0,0}, G_{0,0})$
(`BaseRatFuncA5`), using the canonical identification with
$\mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon)(F_{0,0}, G_{0,0})$, as well as uniqueness of
the rational representation across arbitrary field extensions (`BaseRatFuncA5 →+* L`, including
the square-root extension `baseToExtA5 : BaseRatFuncA5 →+* ExtRatFuncA5`). All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `BaseRatFuncA5`, `α₀BaseA5`, `β₀BaseA5`, `γBaseA5`, `εBaseA5`, `F₀₀BaseA5`, `G₀₀BaseA5`,
  `H₀₀BaseA5`, `α₀BaseA5_def`, `β₀BaseA5_def`, `γBaseA5_def`, `εBaseA5_def`, `F₀₀BaseA5_def`,
  `G₀₀BaseA5_def`, `H₀₀BaseA5_def`, `α₀BaseA5_ne_zero`, `β₀BaseA5_ne_zero`, `γBaseA5_ne_zero`,
  `εBaseA5_ne_zero`, `F₀₀BaseA5_ne_zero`, `G₀₀BaseA5_ne_zero`, `H₀₀BaseA5_ne_zero`: the base
  rational function field $\mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon, F_{0,0}, G_{0,0})$.
- `baseToA5`, `fixesC_baseToA5`, `fixesC_baseToA5_symm`, `baseToA5_const`, `baseToA5_symm_const`,
  `baseToA5_α₀`, `baseToA5_β₀`, `baseToA5_γ`, `baseToA5_ε`, `baseToA5_F₀₀`, `baseToA5_G₀₀`,
  `baseToA5_H₀₀`, `baseToA5_symm_a₀`, `baseToA5_symm_a₁`, `baseToA5_symm_c`, `baseToA5_symm_q`,
  `baseToA5_symm_f₀`, `baseToA5_symm_f₁`: birational isomorphism `BaseRatFuncA5 ≃+* RatFuncA5`.
- `baseToExtA5`, `baseToExtA5_def`, `baseToExtA5_injective`, `baseToExtA5_const`,
  `baseToExtA5_α₀`, `baseToExtA5_β₀`, `baseToExtA5_γ`, `baseToExtA5_ε`, `baseToExtA5_F₀₀`,
  `baseToExtA5_G₀₀`, `baseToExtA5_H₀₀`: injective embedding into `ExtRatFuncA5`.
- `T₁BaseA5`, `T₁BaseA5_def`, `T₂BaseA5`, `T₂BaseA5_def`, `fixesC_T₁BaseA5`, `fixesC_T₂BaseA5`,
  `T₁BaseA5_const`, `T₂BaseA5_const`, `T₁BaseA5_α₀`, `T₁BaseA5_β₀`, `T₁BaseA5_γ`, `T₁BaseA5_ε`,
  `T₂BaseA5_α₀`, `T₂BaseA5_β₀`, `T₂BaseA5_γ`, `T₂BaseA5_ε`, `T₁BaseA5_semiconj`,
  `T₂BaseA5_semiconj`, `T₁BaseA5_comm_T₂BaseA5`: commuting translations on `BaseRatFuncA5`.
- `FA5Base_grid`, `FA5Base_grid_def`, `GA5Base_grid`, `GA5Base_grid_def`, `HA5Base_grid`,
  `HA5Base_grid_def`, `FA5Base_grid_zero`, `GA5Base_grid_zero`, `HA5Base_grid_zero`,
  `lemma_dPtranscendents_ii_commutativity_base`, `baseToExtA5_FA5Base_grid`,
  `baseToExtA5_GA5Base_grid`, `baseToExtA5_HA5Base_grid`, `isA5TranscendentSystem_baseA5`:
  rational grid solution over `BaseRatFuncA5`.
- `FA5Base_grid_ne_zero`, `GA5Base_grid_ne_zero`, `HA5Base_grid_ne_zero`,
  `one_add_FA5Base_grid_ne_zero`, `one_add_HA5Base_grid_ne_zero`,
  `β_sq_add_FA5Base_grid_ne_zero`, `γ_sq_add_β_sq_mul_HA5Base_grid_ne_zero`,
  `cycF_A5Base_grid_ne_zero`, `cycG_A5Base_grid_ne_zero`, `cycH_A5Base_grid_ne_zero`:
  generic pole-avoidance across all sites $(l, m) \in \mathbb{Z}^2$.
- `lemma_dPtranscendents_ii`, `lemma_dPtranscendents_ii_extension`: full existence, generic
  well-definedness, and uniqueness of the $A_5^{(1)}$-surface type discrete Painlevé
  transcendents over `BaseRatFuncA5` and across arbitrary field extensions.

## Source correspondence

- `\label{lemma:dPtranscendents}` (ii) & `\label{subsection:proof_A5}`: `BaseRatFuncA5`,
  `baseToA5`, `baseToExtA5`, `T₁BaseA5`, `T₂BaseA5`, `FA5Base_grid`, `GA5Base_grid`,
  `HA5Base_grid`, `lemma_dPtranscendents_ii_commutativity_base`,
  `isA5TranscendentSystem_baseA5`, `lemma_dPtranscendents_ii`,
  `lemma_dPtranscendents_ii_extension`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section BaseFieldA5

/-- The base rational function field
$\mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon, F_{0,0}, G_{0,0}) \cong
\mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon)(F_{0,0}, G_{0,0})$. -/
abbrev BaseRatFuncA5 := RatFunc 6

/-- Initial parameter $\alpha_0$ in `BaseRatFuncA5`. -/
def α₀BaseA5 : BaseRatFuncA5 := gen 0
/-- Unfolding lemma for `α₀BaseA5`. -/
theorem α₀BaseA5_def : α₀BaseA5 = gen 0 := by rfl
/-- Initial parameter $\beta_0$ in `BaseRatFuncA5`. -/
def β₀BaseA5 : BaseRatFuncA5 := gen 1
/-- Unfolding lemma for `β₀BaseA5`. -/
theorem β₀BaseA5_def : β₀BaseA5 = gen 1 := by rfl
/-- Parameter $\gamma$ in `BaseRatFuncA5`. -/
def γBaseA5 : BaseRatFuncA5 := gen 2
/-- Unfolding lemma for `γBaseA5`. -/
theorem γBaseA5_def : γBaseA5 = gen 2 := by rfl
/-- Parameter $\varepsilon$ in `BaseRatFuncA5`. -/
def εBaseA5 : BaseRatFuncA5 := gen 3
/-- Unfolding lemma for `εBaseA5`. -/
theorem εBaseA5_def : εBaseA5 = gen 3 := by rfl
/-- Initial transcendent $F_{0,0}$ in `BaseRatFuncA5`. -/
def F₀₀BaseA5 : BaseRatFuncA5 := gen 4
/-- Unfolding lemma for `F₀₀BaseA5`. -/
theorem F₀₀BaseA5_def : F₀₀BaseA5 = gen 4 := by rfl
/-- Initial transcendent $G_{0,0}$ in `BaseRatFuncA5`. -/
def G₀₀BaseA5 : BaseRatFuncA5 := gen 5
/-- Unfolding lemma for `G₀₀BaseA5`. -/
theorem G₀₀BaseA5_def : G₀₀BaseA5 = gen 5 := by rfl
/-- Initial transcendent $H_{0,0} = \alpha_0^2 / (F_{0,0} G_{0,0})$ in `BaseRatFuncA5`. -/
def H₀₀BaseA5 : BaseRatFuncA5 := α₀BaseA5 ^ 2 / (F₀₀BaseA5 * G₀₀BaseA5)
/-- Unfolding lemma for `H₀₀BaseA5`. -/
theorem H₀₀BaseA5_def : H₀₀BaseA5 = α₀BaseA5 ^ 2 / (F₀₀BaseA5 * G₀₀BaseA5) := by rfl

theorem α₀BaseA5_ne_zero : α₀BaseA5 ≠ 0 := by rw [α₀BaseA5_def]; exact gen_ne_zero 0
theorem β₀BaseA5_ne_zero : β₀BaseA5 ≠ 0 := by rw [β₀BaseA5_def]; exact gen_ne_zero 1
theorem γBaseA5_ne_zero : γBaseA5 ≠ 0 := by rw [γBaseA5_def]; exact gen_ne_zero 2
theorem εBaseA5_ne_zero : εBaseA5 ≠ 0 := by rw [εBaseA5_def]; exact gen_ne_zero 3
theorem F₀₀BaseA5_ne_zero : F₀₀BaseA5 ≠ 0 := by rw [F₀₀BaseA5_def]; exact gen_ne_zero 4
theorem G₀₀BaseA5_ne_zero : G₀₀BaseA5 ≠ 0 := by rw [G₀₀BaseA5_def]; exact gen_ne_zero 5
theorem H₀₀BaseA5_ne_zero : H₀₀BaseA5 ≠ 0 := by
  rw [H₀₀BaseA5_def]
  exact div_ne_zero (pow_ne_zero 2 α₀BaseA5_ne_zero)
    (mul_ne_zero F₀₀BaseA5_ne_zero G₀₀BaseA5_ne_zero)

private def mk6 {α : Type*} (a b c d e f : α) : Fin 6 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f

@[simp] private lemma mk6_0 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 0 = a := rfl
@[simp] private lemma mk6_1 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 1 = b := rfl
@[simp] private lemma mk6_2 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 2 = c := rfl
@[simp] private lemma mk6_3 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 3 = d := rfl
@[simp] private lemma mk6_4 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 4 = e := rfl
@[simp] private lemma mk6_5 {α : Type*} (a b c d e f : α) : mk6 a b c d e f 5 = f := rfl

private def vNumBase : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 3 * MvPolynomial.X 2) (MvPolynomial.X 0) 1 (MvPolynomial.X 3)
    (MvPolynomial.X 0 * MvPolynomial.X 4) (MvPolynomial.X 1 * MvPolynomial.X 5)

private def vDenBase : Fin 6 → PolyRing 6 := mk6 1 1 (MvPolynomial.X 1) 1 1 1

private def wNumBase : Fin 6 → PolyRing 6 :=
  mk6 (MvPolynomial.X 1) 1 (MvPolynomial.X 0) (MvPolynomial.X 3) (MvPolynomial.X 4)
    (MvPolynomial.X 2 * MvPolynomial.X 5)

private def wDenBase : Fin 6 → PolyRing 6 :=
  mk6 1 (MvPolynomial.X 2) (MvPolynomial.X 3) 1 (MvPolynomial.X 1) 1

private def vTargetA5 : Fin 6 → RatFuncA5 :=
  mk6 (qA5 * cA5) a₀A5 a₁A5⁻¹ qA5 (a₀A5 * f₀A5) (a₁A5 * f₁A5)

private def wTargetBase : Fin 6 → BaseRatFuncA5 :=
  mk6 β₀BaseA5 γBaseA5⁻¹ (α₀BaseA5 / εBaseA5) εBaseA5 (F₀₀BaseA5 / β₀BaseA5)
    (γBaseA5 * G₀₀BaseA5)

private lemma vDenBase_ne_zero : ∀ i : Fin 6, vDenBase i ≠ 0 := by
  intro i; fin_cases i <;> simp [vDenBase, MvPolynomial.X_ne_zero]

private lemma wDenBase_ne_zero : ∀ i : Fin 6, wDenBase i ≠ 0 := by
  intro i; fin_cases i <;> simp [wDenBase, MvPolynomial.X_ne_zero]

private lemma v_frac_eq (i : Fin 6) :
    algebraMap (PolyRing 6) RatFuncA5 (vNumBase i) /
      algebraMap (PolyRing 6) RatFuncA5 (vDenBase i) = vTargetA5 i := by
  fin_cases i <;>
    simp [vNumBase, vDenBase, vTargetA5, ← gen_def, ← a₀A5_def, ← a₁A5_def, ← cA5_def,
      ← qA5_def, ← f₀A5_def, ← f₁A5_def]

private lemma w_frac_eq (i : Fin 6) :
    algebraMap (PolyRing 6) BaseRatFuncA5 (wNumBase i) /
      algebraMap (PolyRing 6) BaseRatFuncA5 (wDenBase i) = wTargetBase i := by
  fin_cases i <;>
    simp [wNumBase, wDenBase, wTargetBase, ← gen_def, ← α₀BaseA5_def, ← β₀BaseA5_def,
      ← γBaseA5_def, ← εBaseA5_def, ← F₀₀BaseA5_def, ← G₀₀BaseA5_def]

private lemma eval_wDenBase_ne_zero :
    ∀ i : Fin 6, MvPolynomial.eval₂ (algebraMap ℂ RatFuncA5)
      (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (vNumBase j) /
        algebraMap (PolyRing 6) RatFuncA5 (vDenBase j)) (wDenBase i) ≠ 0 := by
  rw [funext v_frac_eq]
  intro i
  fin_cases i <;> simp [wDenBase, vTargetA5, a₀A5_ne_zero, a₁A5_ne_zero, qA5_ne_zero]

private lemma eval_vDenBase_ne_zero :
    ∀ i : Fin 6, MvPolynomial.eval₂ (algebraMap ℂ BaseRatFuncA5)
      (fun j ↦ algebraMap (PolyRing 6) BaseRatFuncA5 (wNumBase j) /
        algebraMap (PolyRing 6) BaseRatFuncA5 (wDenBase j)) (vDenBase i) ≠ 0 := by
  rw [funext w_frac_eq]
  intro i
  fin_cases i <;> simp [vDenBase, wTargetBase, γBaseA5_ne_zero]

private lemma eval_wvBase :
    ∀ i : Fin 6, MvPolynomial.eval₂ (algebraMap ℂ RatFuncA5)
      (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (vNumBase j) /
        algebraMap (PolyRing 6) RatFuncA5 (vDenBase j)) (wNumBase i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ RatFuncA5)
        (fun j ↦ algebraMap (PolyRing 6) RatFuncA5 (vNumBase j) /
          algebraMap (PolyRing 6) RatFuncA5 (vDenBase j)) (wDenBase i) := by
  rw [funext v_frac_eq]
  intro i
  fin_cases i <;>
    simp only [wNumBase, wDenBase, vTargetA5, mk6_0, mk6_1, mk6_2, mk6_3, mk6_4, mk6_5,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, MvPolynomial.eval₂_mul, mul_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [← a₀A5_def]
  · rw [← a₁A5_def]; field_simp [a₁A5_ne_zero]
  · rw [← cA5_def]; ring
  · rw [← qA5_def]
  · rw [← f₀A5_def]; ring
  · rw [← f₁A5_def]; field_simp [a₁A5_ne_zero]

private lemma eval_vwBase :
    ∀ i : Fin 6, MvPolynomial.eval₂ (algebraMap ℂ BaseRatFuncA5)
      (fun j ↦ algebraMap (PolyRing 6) BaseRatFuncA5 (wNumBase j) /
        algebraMap (PolyRing 6) BaseRatFuncA5 (wDenBase j)) (vNumBase i) =
      gen i * MvPolynomial.eval₂ (algebraMap ℂ BaseRatFuncA5)
        (fun j ↦ algebraMap (PolyRing 6) BaseRatFuncA5 (wNumBase j) /
          algebraMap (PolyRing 6) BaseRatFuncA5 (wDenBase j)) (vDenBase i) := by
  rw [funext w_frac_eq]
  intro i
  fin_cases i <;>
    simp only [vNumBase, vDenBase, wTargetBase, mk6_0, mk6_1, mk6_2, mk6_3, mk6_4, mk6_5,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, MvPolynomial.eval₂_mul, mul_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [← α₀BaseA5_def]; field_simp [εBaseA5_ne_zero]
  · rw [← β₀BaseA5_def]
  · rw [← γBaseA5_def]; field_simp [γBaseA5_ne_zero]
  · rw [← εBaseA5_def]
  · rw [← F₀₀BaseA5_def]; field_simp [β₀BaseA5_ne_zero]
  · rw [← G₀₀BaseA5_def]; field_simp [γBaseA5_ne_zero]

/-- Birational isomorphism `BaseRatFuncA5 ≃+* RatFuncA5` identifying
$(\alpha_0, \beta_0, \gamma, \varepsilon, F_{0,0}, G_{0,0})$ with
$(q c, a_0, a_1^{-1}, q, a_0 f_0, a_1 f_1)$ (Equations (3.30a)–(3.30b)). -/
def baseToA5 : BaseRatFuncA5 ≃+* RatFuncA5 :=
  mkBiratEquiv vNumBase vDenBase wNumBase wDenBase vDenBase_ne_zero wDenBase_ne_zero
    eval_wDenBase_ne_zero eval_vDenBase_ne_zero eval_wvBase eval_vwBase

theorem fixesC_baseToA5 : FixesC baseToA5 := mkBiratEquiv_fixesC
theorem fixesC_baseToA5_symm : FixesC baseToA5.symm := fixesC_symm fixesC_baseToA5

@[simp] theorem baseToA5_const (z : ℂ) : baseToA5 (const 6 z) = const 6 z :=
  fixesC_baseToA5.apply z
@[simp] theorem baseToA5_symm_const (z : ℂ) : baseToA5.symm (const 6 z) = const 6 z :=
  fixesC_baseToA5_symm.apply z

private lemma baseToA5_gen (i : Fin 6) : baseToA5 (gen i) = vTargetA5 i := by
  dsimp only [baseToA5]
  rw [mkBiratEquiv_apply_gen, v_frac_eq]

theorem baseToA5_α₀ : baseToA5 α₀BaseA5 = qA5 * cA5 := by
  rw [α₀BaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_β₀ : baseToA5 β₀BaseA5 = a₀A5 := by
  rw [β₀BaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_γ : baseToA5 γBaseA5 = a₁A5⁻¹ := by
  rw [γBaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_ε : baseToA5 εBaseA5 = qA5 := by
  rw [εBaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_F₀₀ : baseToA5 F₀₀BaseA5 = a₀A5 * f₀A5 := by
  rw [F₀₀BaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_G₀₀ : baseToA5 G₀₀BaseA5 = a₁A5 * f₁A5 := by
  rw [G₀₀BaseA5_def, baseToA5_gen]; rfl
theorem baseToA5_H₀₀ : baseToA5 H₀₀BaseA5 = a₂A5 * f₂A5 := by
  rw [H₀₀BaseA5_def, map_div₀, map_pow, map_mul, baseToA5_α₀, baseToA5_F₀₀, baseToA5_G₀₀,
    a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]

theorem baseToA5_symm_a₀ : baseToA5.symm a₀A5 = β₀BaseA5 := by
  apply baseToA5.injective; rw [baseToA5.apply_symm_apply, baseToA5_β₀]
theorem baseToA5_symm_a₁ : baseToA5.symm a₁A5 = γBaseA5⁻¹ := by
  apply baseToA5.injective; rw [baseToA5.apply_symm_apply, map_inv₀, baseToA5_γ, inv_inv]
theorem baseToA5_symm_c : baseToA5.symm cA5 = α₀BaseA5 / εBaseA5 := by
  apply baseToA5.injective
  rw [baseToA5.apply_symm_apply, map_div₀, baseToA5_α₀, baseToA5_ε]
  field_simp [qA5_ne_zero]
theorem baseToA5_symm_q : baseToA5.symm qA5 = εBaseA5 := by
  apply baseToA5.injective; rw [baseToA5.apply_symm_apply, baseToA5_ε]
theorem baseToA5_symm_f₀ : baseToA5.symm f₀A5 = F₀₀BaseA5 / β₀BaseA5 := by
  apply baseToA5.injective
  rw [baseToA5.apply_symm_apply, map_div₀, baseToA5_F₀₀, baseToA5_β₀]
  field_simp [a₀A5_ne_zero]
theorem baseToA5_symm_f₁ : baseToA5.symm f₁A5 = γBaseA5 * G₀₀BaseA5 := by
  apply baseToA5.injective
  rw [baseToA5.apply_symm_apply, map_mul, baseToA5_γ, baseToA5_G₀₀]
  field_simp [a₁A5_ne_zero]

/-- Injective field embedding `BaseRatFuncA5 →+* ExtRatFuncA5` into the square-root extension. -/
def baseToExtA5 : BaseRatFuncA5 →+* ExtRatFuncA5 := sqQHomA5.comp baseToA5.toRingHom

/-- Unfolding lemma for `baseToExtA5`. -/
theorem baseToExtA5_def : baseToExtA5 = sqQHomA5.comp baseToA5.toRingHom := by rfl

theorem baseToExtA5_injective : Function.Injective baseToExtA5 :=
  baseToExtA5.injective

@[simp] theorem baseToExtA5_const (z : ℂ) : baseToExtA5 (const 6 z) = const 6 z := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_const, sqQHomA5_c]

theorem baseToExtA5_α₀ : baseToExtA5 α₀BaseA5 = αA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_α₀, map_mul, sqQHomA5_q, sqQHomA5_c', αA5_def]
theorem baseToExtA5_β₀ : baseToExtA5 β₀BaseA5 = βA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_β₀, sqQHomA5_a₀, βA5_def]
theorem baseToExtA5_γ : baseToExtA5 γBaseA5 = γA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_γ, map_inv₀, sqQHomA5_a₁, γA5_def]
theorem baseToExtA5_ε : baseToExtA5 εBaseA5 = εA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_ε, sqQHomA5_q, εA5_def]
theorem baseToExtA5_F₀₀ : baseToExtA5 F₀₀BaseA5 = FA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_F₀₀, map_mul, sqQHomA5_a₀, sqQHomA5_f₀, FA5_def]
theorem baseToExtA5_G₀₀ : baseToExtA5 G₀₀BaseA5 = GA5 := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseToA5_G₀₀, map_mul, sqQHomA5_a₁, sqQHomA5_f₁, GA5_def]
theorem baseToExtA5_H₀₀ : baseToExtA5 H₀₀BaseA5 = HA5 := by
  rw [H₀₀BaseA5_def, map_div₀, map_pow, map_mul, baseToExtA5_α₀, baseToExtA5_F₀₀,
    baseToExtA5_G₀₀, ← base_A5_FGH]

end BaseFieldA5

section BaseTranslationsA5

/-- Conjugated translation $T_1$ acting on the base field `BaseRatFuncA5`. -/
def T₁BaseA5 : BaseRatFuncA5 ≃+* BaseRatFuncA5 :=
  compAut baseToA5.symm (compAut T₁A5 baseToA5)

/-- Unfolding lemma for `T₁BaseA5`. -/
theorem T₁BaseA5_def :
    T₁BaseA5 = compAut baseToA5.symm (compAut T₁A5 baseToA5) := by rfl

/-- Conjugated translation $T_2$ acting on the base field `BaseRatFuncA5`. -/
def T₂BaseA5 : BaseRatFuncA5 ≃+* BaseRatFuncA5 :=
  compAut baseToA5.symm (compAut T₂A5 baseToA5)

/-- Unfolding lemma for `T₂BaseA5`. -/
theorem T₂BaseA5_def :
    T₂BaseA5 = compAut baseToA5.symm (compAut T₂A5 baseToA5) := by rfl

private lemma T₁BaseA5_apply (x : BaseRatFuncA5) :
    T₁BaseA5 x = baseToA5.symm (T₁A5 (baseToA5 x)) := by
  rw [T₁BaseA5_def, compAut_apply, compAut_apply]

private lemma T₂BaseA5_apply (x : BaseRatFuncA5) :
    T₂BaseA5 x = baseToA5.symm (T₂A5 (baseToA5 x)) := by
  rw [T₂BaseA5_def, compAut_apply, compAut_apply]

theorem fixesC_T₁BaseA5 : FixesC T₁BaseA5 :=
  fixesC_comp fixesC_baseToA5_symm (fixesC_comp fixesC_T₁A5 fixesC_baseToA5)
theorem fixesC_T₂BaseA5 : FixesC T₂BaseA5 :=
  fixesC_comp fixesC_baseToA5_symm (fixesC_comp fixesC_T₂A5 fixesC_baseToA5)

@[simp] theorem T₁BaseA5_const (z : ℂ) : T₁BaseA5 (const 6 z) = const 6 z :=
  fixesC_T₁BaseA5.apply z
@[simp] theorem T₂BaseA5_const (z : ℂ) : T₂BaseA5 (const 6 z) = const 6 z :=
  fixesC_T₂BaseA5.apply z

@[simp] theorem T₁BaseA5_α₀ : T₁BaseA5 α₀BaseA5 = εBaseA5 * α₀BaseA5 := by
  apply baseToA5.injective
  rw [T₁BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_α₀, map_mul, T₁A5_q, T₁A5_c,
    map_mul, baseToA5_ε, baseToA5_α₀]
@[simp] theorem T₁BaseA5_β₀ : T₁BaseA5 β₀BaseA5 = β₀BaseA5 := by
  apply baseToA5.injective
  rw [T₁BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_β₀, T₁A5_a₀]
@[simp] theorem T₁BaseA5_γ : T₁BaseA5 γBaseA5 = γBaseA5 := by
  apply baseToA5.injective
  rw [T₁BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_γ, map_inv₀, T₁A5_a₁]
@[simp] theorem T₁BaseA5_ε : T₁BaseA5 εBaseA5 = εBaseA5 := by
  apply baseToA5.injective
  rw [T₁BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_ε, T₁A5_q]

@[simp] theorem T₂BaseA5_α₀ : T₂BaseA5 α₀BaseA5 = α₀BaseA5 := by
  apply baseToA5.injective
  rw [T₂BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_α₀, map_mul, T₂A5_q, T₂A5_c]
@[simp] theorem T₂BaseA5_β₀ : T₂BaseA5 β₀BaseA5 = εBaseA5 * β₀BaseA5 := by
  apply baseToA5.injective
  rw [T₂BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_β₀, T₂A5_a₀, map_mul, baseToA5_ε,
    baseToA5_β₀]
@[simp] theorem T₂BaseA5_γ : T₂BaseA5 γBaseA5 = γBaseA5 := by
  apply baseToA5.injective
  rw [T₂BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_γ, map_inv₀, T₂A5_a₁]
@[simp] theorem T₂BaseA5_ε : T₂BaseA5 εBaseA5 = εBaseA5 := by
  apply baseToA5.injective
  rw [T₂BaseA5_apply, baseToA5.apply_symm_apply, baseToA5_ε, T₂A5_q]

/-- Semiconjugacy between `T₁BaseA5` and `T₁ExtA5` along `baseToExtA5`. -/
theorem T₁BaseA5_semiconj (x : BaseRatFuncA5) :
    baseToExtA5 (T₁BaseA5 x) = T₁ExtA5 (baseToExtA5 x) := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, T₁BaseA5_apply, baseToA5.apply_symm_apply, T₁ExtA5_semiconj]

/-- Semiconjugacy between `T₂BaseA5` and `T₂ExtA5` along `baseToExtA5`. -/
theorem T₂BaseA5_semiconj (x : BaseRatFuncA5) :
    baseToExtA5 (T₂BaseA5 x) = T₂ExtA5 (baseToExtA5 x) := by
  rw [baseToExtA5_def, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, T₂BaseA5_apply, baseToA5.apply_symm_apply, T₂ExtA5_semiconj]

/-- Commutativity $T_1 T_2 = T_2 T_1$ on `BaseRatFuncA5`. -/
theorem T₁BaseA5_comm_T₂BaseA5 : compAut T₁BaseA5 T₂BaseA5 = compAut T₂BaseA5 T₁BaseA5 := by
  refine RingEquiv.ext fun x ↦ ?_
  have hcomm := DFunLike.congr_fun T₁A5_comm_T₂A5 (baseToA5 x)
  simp only [compAut_apply] at hcomm
  simp only [compAut_apply, T₁BaseA5_apply, T₂BaseA5_apply, baseToA5.apply_symm_apply, hcomm]

end BaseTranslationsA5

section GridAndLemma21A5

/-- Lattice Painlevé transcendent $F_{l,m} = T_1^l T_2^m(F_{0,0})$ over `BaseRatFuncA5`. -/
def FA5Base_grid (l m : ℤ) : BaseRatFuncA5 := zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m F₀₀BaseA5)
/-- Unfolding lemma for `FA5Base_grid`. -/
theorem FA5Base_grid_def (l m : ℤ) :
    FA5Base_grid l m = zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m F₀₀BaseA5) := by rfl

/-- Lattice Painlevé transcendent $G_{l,m} = T_1^l T_2^m(G_{0,0})$ over `BaseRatFuncA5`. -/
def GA5Base_grid (l m : ℤ) : BaseRatFuncA5 := zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m G₀₀BaseA5)
/-- Unfolding lemma for `GA5Base_grid`. -/
theorem GA5Base_grid_def (l m : ℤ) :
    GA5Base_grid l m = zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m G₀₀BaseA5) := by rfl

/-- Lattice Painlevé transcendent $H_{l,m} = T_1^l T_2^m(H_{0,0})$ over `BaseRatFuncA5`. -/
def HA5Base_grid (l m : ℤ) : BaseRatFuncA5 := zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m H₀₀BaseA5)
/-- Unfolding lemma for `HA5Base_grid`. -/
theorem HA5Base_grid_def (l m : ℤ) :
    HA5Base_grid l m = zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m H₀₀BaseA5) := by rfl

@[simp] theorem FA5Base_grid_zero : FA5Base_grid 0 0 = F₀₀BaseA5 := by
  rw [FA5Base_grid_def, zpowAut_zero, RingEquiv.refl_apply, zpowAut_zero, RingEquiv.refl_apply]
@[simp] theorem GA5Base_grid_zero : GA5Base_grid 0 0 = G₀₀BaseA5 := by
  rw [GA5Base_grid_def, zpowAut_zero, RingEquiv.refl_apply, zpowAut_zero, RingEquiv.refl_apply]
@[simp] theorem HA5Base_grid_zero : HA5Base_grid 0 0 = H₀₀BaseA5 := by
  rw [HA5Base_grid_def, zpowAut_zero, RingEquiv.refl_apply, zpowAut_zero, RingEquiv.refl_apply]

/-- Path-order independence $T_1^l T_2^m = T_2^m T_1^l$ on `BaseRatFuncA5` for
Lemma 2.1 (ii). -/
theorem lemma_dPtranscendents_ii_commutativity_base (l m : ℤ) :
    zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m F₀₀BaseA5) =
        zpowAut T₂BaseA5 m (zpowAut T₁BaseA5 l F₀₀BaseA5) ∧
      zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m G₀₀BaseA5) =
        zpowAut T₂BaseA5 m (zpowAut T₁BaseA5 l G₀₀BaseA5) ∧
      zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m H₀₀BaseA5) =
        zpowAut T₂BaseA5 m (zpowAut T₁BaseA5 l H₀₀BaseA5) :=
  ⟨by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA5_comm_T₂BaseA5 l m) F₀₀BaseA5,
   by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA5_comm_T₂BaseA5 l m) G₀₀BaseA5,
   by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA5_comm_T₂BaseA5 l m) H₀₀BaseA5⟩

private lemma baseToExtA5_zpowAut {e₁ : BaseRatFuncA5 ≃+* BaseRatFuncA5}
    {e₂ : ExtRatFuncA5 ≃+* ExtRatFuncA5}
    (hsem : ∀ y : BaseRatFuncA5, baseToExtA5 (e₁ y) = e₂ (baseToExtA5 y))
    (k : ℤ) (x : BaseRatFuncA5) :
    baseToExtA5 (zpowAut e₁ k x) = zpowAut e₂ k (baseToExtA5 x) := by
  have hsym : ∀ y : BaseRatFuncA5, baseToExtA5 (e₁.symm y) = e₂.symm (baseToExtA5 y) := by
    intro y; apply e₂.injective; rw [e₂.apply_symm_apply, ← hsem, e₁.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => simp only [zpowAut_zero, RingEquiv.refl_apply]
  | succ j ih =>
    rw [zpowAut_add_one, compAut_apply, hsem, ih, ← compAut_apply, ← zpowAut_add_one]
  | pred j ih =>
    rw [zpowAut_sub_one, compAut_apply, hsym, ih, ← compAut_apply, ← zpowAut_sub_one]

theorem baseToExtA5_FA5Base_grid (l m : ℤ) :
    baseToExtA5 (FA5Base_grid l m) = FA5_grid l m := by
  rw [FA5Base_grid_def, baseToExtA5_zpowAut T₁BaseA5_semiconj,
    baseToExtA5_zpowAut T₂BaseA5_semiconj, baseToExtA5_F₀₀, ← FA5_grid_def]

theorem baseToExtA5_GA5Base_grid (l m : ℤ) :
    baseToExtA5 (GA5Base_grid l m) = GA5_grid l m := by
  rw [GA5Base_grid_def, baseToExtA5_zpowAut T₁BaseA5_semiconj,
    baseToExtA5_zpowAut T₂BaseA5_semiconj, baseToExtA5_G₀₀, ← GA5_grid_def]

theorem baseToExtA5_HA5Base_grid (l m : ℤ) :
    baseToExtA5 (HA5Base_grid l m) = HA5_grid l m := by
  rw [HA5Base_grid_def, baseToExtA5_zpowAut T₁BaseA5_semiconj,
    baseToExtA5_zpowAut T₂BaseA5_semiconj, baseToExtA5_H₀₀, ← HA5_grid_def]

/-- The triple `(FA5Base_grid, GA5Base_grid, HA5Base_grid)` satisfies the $A_5^{(1)}$-surface
type discrete Painlevé transcendent system directly over `BaseRatFuncA5`. -/
theorem isA5TranscendentSystem_baseA5 :
    IsA5TranscendentSystem εBaseA5 α₀BaseA5 β₀BaseA5 γBaseA5
      FA5Base_grid GA5Base_grid HA5Base_grid where
  sysL := (isA5SystemL_iff _ _ _ _ _ _).mpr fun l m ↦ by
    have hs := (isA5SystemL_iff _ _ _ _ _ _).mp isA5TranscendentSystem_grid.sysL l m
    dsimp only at hs ⊢
    refine ⟨?_, ?_, ?_⟩
    · apply baseToExtA5_injective
      simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one, baseToExtA5_ε,
        baseToExtA5_β₀, baseToExtA5_FA5Base_grid, baseToExtA5_GA5Base_grid,
        baseToExtA5_HA5Base_grid] using hs.1
    · apply baseToExtA5_injective
      simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one, baseToExtA5_γ,
        baseToExtA5_FA5Base_grid, baseToExtA5_GA5Base_grid, baseToExtA5_HA5Base_grid] using
        hs.2.1
    · apply baseToExtA5_injective
      simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one, baseToExtA5_ε,
        baseToExtA5_β₀, baseToExtA5_γ, baseToExtA5_FA5Base_grid, baseToExtA5_GA5Base_grid,
        baseToExtA5_HA5Base_grid] using hs.2.2
  sysM := (isA5SystemM_iff _ _ _ _ _ _).mpr fun l m ↦ by
    have hs := (isA5SystemM_iff _ _ _ _ _ _).mp isA5TranscendentSystem_grid.sysM l m
    dsimp only at hs ⊢
    refine ⟨?_, ?_⟩
    · apply baseToExtA5_injective
      simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one, baseToExtA5_ε,
        baseToExtA5_α₀, baseToExtA5_β₀, baseToExtA5_γ, baseToExtA5_FA5Base_grid,
        baseToExtA5_HA5Base_grid] using hs.1
    · apply baseToExtA5_injective
      simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one, baseToExtA5_ε,
        baseToExtA5_α₀, baseToExtA5_β₀, baseToExtA5_γ, baseToExtA5_FA5Base_grid,
        baseToExtA5_HA5Base_grid] using hs.2
  relH l m := by
    apply baseToExtA5_injective
    simpa only [map_div₀, map_mul, map_pow, map_zpow₀, baseToExtA5_ε, baseToExtA5_α₀,
      baseToExtA5_FA5Base_grid, baseToExtA5_GA5Base_grid, baseToExtA5_HA5Base_grid] using
      isA5TranscendentSystem_grid.relH l m

private def ptBase1 : Fin 6 → ℂ := mk6 1 1 1 1 1 1
private def polyBase6 (P : PolyRing 6) : BaseRatFuncA5 := algebraMap (PolyRing 6) BaseRatFuncA5 P

private lemma ratBase_ne_zero {P : PolyRing 6} (h : MvPolynomial.eval ptBase1 P ≠ 0) :
    polyBase6 P ≠ 0 :=
  rat_ne_zero_of_eval ptBase1 h

private def shiftBaseA5 (l m : ℤ) : BaseRatFuncA5 ≃+* BaseRatFuncA5 :=
  compAut (zpowAut T₁BaseA5 l) (zpowAut T₂BaseA5 m)

private lemma shiftBaseA5_apply (l m : ℤ) (x : BaseRatFuncA5) :
    shiftBaseA5 l m x = zpowAut T₁BaseA5 l (zpowAut T₂BaseA5 m x) := by
  rw [shiftBaseA5, compAut_apply]

private lemma shiftBaseA5_β₀ (l m : ℤ) :
    shiftBaseA5 l m β₀BaseA5 = εBaseA5 ^ m * β₀BaseA5 := by
  rw [shiftBaseA5_apply, zpowAut_linear_step εBaseA5_ne_zero T₂BaseA5_ε T₂BaseA5_β₀ m,
    map_mul, map_zpow₀, zpowAut_fixed T₁BaseA5_ε, zpowAut_fixed T₁BaseA5_β₀]

private lemma shiftBaseA5_γ (l m : ℤ) : shiftBaseA5 l m γBaseA5 = γBaseA5 := by
  rw [shiftBaseA5_apply, zpowAut_fixed T₂BaseA5_γ, zpowAut_fixed T₁BaseA5_γ]

private lemma shiftBaseA5_F (l m : ℤ) : shiftBaseA5 l m F₀₀BaseA5 = FA5Base_grid l m := by
  rw [shiftBaseA5_apply, FA5Base_grid_def]

private lemma shiftBaseA5_G (l m : ℤ) : shiftBaseA5 l m G₀₀BaseA5 = GA5Base_grid l m := by
  rw [shiftBaseA5_apply, GA5Base_grid_def]

private lemma shiftBaseA5_H (l m : ℤ) : shiftBaseA5 l m H₀₀BaseA5 = HA5Base_grid l m := by
  rw [shiftBaseA5_apply, HA5Base_grid_def]

private lemma poly_1_add_F₀₀_ne_zero : (1 : BaseRatFuncA5) + F₀₀BaseA5 ≠ 0 := by
  have h := ratBase_ne_zero (P := 1 + MvPolynomial.X 4) (by simp [ptBase1])
  simpa [polyBase6, ← gen_def, ← F₀₀BaseA5_def] using h

private lemma poly_1_add_H₀₀_ne_zero : (1 : BaseRatFuncA5) + H₀₀BaseA5 ≠ 0 := by
  have hnum := ratBase_ne_zero (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 ^ 2)
    (by simp [ptBase1])
  have hnum' : F₀₀BaseA5 * G₀₀BaseA5 + α₀BaseA5 ^ 2 ≠ 0 := by
    simpa [polyBase6, ← gen_def, ← α₀BaseA5_def, ← F₀₀BaseA5_def, ← G₀₀BaseA5_def] using hnum
  have heq : (1 : BaseRatFuncA5) + H₀₀BaseA5 =
      (F₀₀BaseA5 * G₀₀BaseA5 + α₀BaseA5 ^ 2) / (F₀₀BaseA5 * G₀₀BaseA5) := by
    rw [H₀₀BaseA5_def]; field_simp [F₀₀BaseA5_ne_zero, G₀₀BaseA5_ne_zero]
  rw [heq]; exact div_ne_zero hnum' (mul_ne_zero F₀₀BaseA5_ne_zero G₀₀BaseA5_ne_zero)

private lemma poly_β_sq_add_F₀₀_ne_zero : β₀BaseA5 ^ 2 + F₀₀BaseA5 ≠ 0 := by
  have h := ratBase_ne_zero (P := MvPolynomial.X 1 ^ 2 + MvPolynomial.X 4)
    (by simp [ptBase1])
  simpa [polyBase6, ← gen_def, ← β₀BaseA5_def, ← F₀₀BaseA5_def] using h

private lemma poly_γ_sq_add_β_sq_H₀₀_ne_zero :
    γBaseA5 ^ 2 + β₀BaseA5 ^ 2 * H₀₀BaseA5 ≠ 0 := by
  have hnum := ratBase_ne_zero
    (P := MvPolynomial.X 2 ^ 2 * MvPolynomial.X 4 * MvPolynomial.X 5 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2)
    (by simp [ptBase1])
  have hnum' : γBaseA5 ^ 2 * F₀₀BaseA5 * G₀₀BaseA5 + β₀BaseA5 ^ 2 * α₀BaseA5 ^ 2 ≠ 0 := by
    simpa [polyBase6, ← gen_def, ← α₀BaseA5_def, ← β₀BaseA5_def, ← γBaseA5_def,
      ← F₀₀BaseA5_def, ← G₀₀BaseA5_def] using hnum
  have heq : γBaseA5 ^ 2 + β₀BaseA5 ^ 2 * H₀₀BaseA5 =
      (γBaseA5 ^ 2 * F₀₀BaseA5 * G₀₀BaseA5 + β₀BaseA5 ^ 2 * α₀BaseA5 ^ 2) /
        (F₀₀BaseA5 * G₀₀BaseA5) := by
    rw [H₀₀BaseA5_def]; field_simp [F₀₀BaseA5_ne_zero, G₀₀BaseA5_ne_zero]
  rw [heq]; exact div_ne_zero hnum' (mul_ne_zero F₀₀BaseA5_ne_zero G₀₀BaseA5_ne_zero)

private lemma poly_cycF₀₀_ne_zero :
    (1 : BaseRatFuncA5) + F₀₀BaseA5 + F₀₀BaseA5 * G₀₀BaseA5 ≠ 0 := by
  have h := ratBase_ne_zero
    (P := 1 + MvPolynomial.X 4 + MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptBase1]; norm_num)
  simpa [polyBase6, ← gen_def, ← F₀₀BaseA5_def, ← G₀₀BaseA5_def] using h

private lemma poly_cycG₀₀_ne_zero :
    (1 : BaseRatFuncA5) + G₀₀BaseA5 + G₀₀BaseA5 * H₀₀BaseA5 ≠ 0 := by
  have hnum := ratBase_ne_zero
    (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2 +
      MvPolynomial.X 5 * MvPolynomial.X 0 ^ 2)
    (by simp [ptBase1]; norm_num)
  have hnum' :
      F₀₀BaseA5 * G₀₀BaseA5 + F₀₀BaseA5 * G₀₀BaseA5 ^ 2 + G₀₀BaseA5 * α₀BaseA5 ^ 2 ≠ 0 := by
    simpa [polyBase6, ← gen_def, ← α₀BaseA5_def, ← F₀₀BaseA5_def, ← G₀₀BaseA5_def] using hnum
  have heq : (1 : BaseRatFuncA5) + G₀₀BaseA5 + G₀₀BaseA5 * H₀₀BaseA5 =
      (F₀₀BaseA5 * G₀₀BaseA5 + F₀₀BaseA5 * G₀₀BaseA5 ^ 2 + G₀₀BaseA5 * α₀BaseA5 ^ 2) /
        (F₀₀BaseA5 * G₀₀BaseA5) := by
    rw [H₀₀BaseA5_def]; field_simp [F₀₀BaseA5_ne_zero, G₀₀BaseA5_ne_zero]
  rw [heq]; exact div_ne_zero hnum' (mul_ne_zero F₀₀BaseA5_ne_zero G₀₀BaseA5_ne_zero)

private lemma poly_cycH₀₀_ne_zero :
    (1 : BaseRatFuncA5) + H₀₀BaseA5 + H₀₀BaseA5 * F₀₀BaseA5 ≠ 0 := by
  have hnum := ratBase_ne_zero
    (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 4)
    (by simp [ptBase1]; norm_num)
  have hnum' : F₀₀BaseA5 * G₀₀BaseA5 + α₀BaseA5 ^ 2 + α₀BaseA5 ^ 2 * F₀₀BaseA5 ≠ 0 := by
    simpa [polyBase6, ← gen_def, ← α₀BaseA5_def, ← F₀₀BaseA5_def, ← G₀₀BaseA5_def] using hnum
  have heq : (1 : BaseRatFuncA5) + H₀₀BaseA5 + H₀₀BaseA5 * F₀₀BaseA5 =
      (F₀₀BaseA5 * G₀₀BaseA5 + α₀BaseA5 ^ 2 + α₀BaseA5 ^ 2 * F₀₀BaseA5) /
        (F₀₀BaseA5 * G₀₀BaseA5) := by
    rw [H₀₀BaseA5_def]; field_simp [F₀₀BaseA5_ne_zero, G₀₀BaseA5_ne_zero]
  rw [heq]; exact div_ne_zero hnum' (mul_ne_zero F₀₀BaseA5_ne_zero G₀₀BaseA5_ne_zero)

/-- Generic pole-avoidance: $F_{l,m} \neq 0$ at every lattice site. -/
theorem FA5Base_grid_ne_zero (l m : ℤ) : FA5Base_grid l m ≠ 0 := by
  rw [← shiftBaseA5_F l m]
  exact (map_ne_zero (shiftBaseA5 l m)).mpr F₀₀BaseA5_ne_zero

/-- Generic pole-avoidance: $G_{l,m} \neq 0$ at every lattice site. -/
theorem GA5Base_grid_ne_zero (l m : ℤ) : GA5Base_grid l m ≠ 0 := by
  rw [← shiftBaseA5_G l m]
  exact (map_ne_zero (shiftBaseA5 l m)).mpr G₀₀BaseA5_ne_zero

/-- Generic pole-avoidance: $H_{l,m} \neq 0$ at every lattice site. -/
theorem HA5Base_grid_ne_zero (l m : ℤ) : HA5Base_grid l m ≠ 0 := by
  rw [← shiftBaseA5_H l m]
  exact (map_ne_zero (shiftBaseA5 l m)).mpr H₀₀BaseA5_ne_zero

/-- Generic pole-avoidance: $1 + F_{l,m} \neq 0$ at every lattice site. -/
theorem one_add_FA5Base_grid_ne_zero (l m : ℤ) : 1 + FA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_one, shiftBaseA5_F] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_1_add_F₀₀_ne_zero

/-- Generic pole-avoidance: $1 + H_{l,m} \neq 0$ at every lattice site. -/
theorem one_add_HA5Base_grid_ne_zero (l m : ℤ) : 1 + HA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_one, shiftBaseA5_H] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_1_add_H₀₀_ne_zero

/-- Generic pole-avoidance: $\beta_m^2 + F_{l,m} \neq 0$ at every lattice site. -/
theorem β_sq_add_FA5Base_grid_ne_zero (l m : ℤ) :
    (εBaseA5 ^ m * β₀BaseA5) ^ 2 + FA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_pow, shiftBaseA5_β₀, shiftBaseA5_F] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_β_sq_add_F₀₀_ne_zero

/-- Generic pole-avoidance: $\gamma^2 + \beta_m^2 H_{l,m} \neq 0$ at every lattice site. -/
theorem γ_sq_add_β_sq_mul_HA5Base_grid_ne_zero (l m : ℤ) :
    γBaseA5 ^ 2 + (εBaseA5 ^ m * β₀BaseA5) ^ 2 * HA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_mul, map_pow, shiftBaseA5_γ, shiftBaseA5_β₀, shiftBaseA5_H] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_γ_sq_add_β_sq_H₀₀_ne_zero

/-- Generic pole-avoidance: $1 + F_{l,m} + F_{l,m} G_{l,m} \neq 0$ at every lattice site. -/
theorem cycF_A5Base_grid_ne_zero (l m : ℤ) :
    1 + FA5Base_grid l m + FA5Base_grid l m * GA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_mul, map_one, shiftBaseA5_F, shiftBaseA5_G] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_cycF₀₀_ne_zero

/-- Generic pole-avoidance: $1 + G_{l,m} + G_{l,m} H_{l,m} \neq 0$ at every lattice site. -/
theorem cycG_A5Base_grid_ne_zero (l m : ℤ) :
    1 + GA5Base_grid l m + GA5Base_grid l m * HA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_mul, map_one, shiftBaseA5_G, shiftBaseA5_H] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_cycG₀₀_ne_zero

/-- Generic pole-avoidance: $1 + H_{l,m} + H_{l,m} F_{l,m} \neq 0$ at every lattice site. -/
theorem cycH_A5Base_grid_ne_zero (l m : ℤ) :
    1 + HA5Base_grid l m + HA5Base_grid l m * FA5Base_grid l m ≠ 0 := by
  simpa only [map_add, map_mul, map_one, shiftBaseA5_H, shiftBaseA5_F] using
    (map_ne_zero (shiftBaseA5 l m)).mpr poly_cycH₀₀_ne_zero

/-- **Lemma 2.1 (ii) (Existence, Pole-Avoidance, and Uniqueness over $K(F_{0,0}, G_{0,0})$)**:
There exists a unique triple `(F, G, H)` of rational functions in
$K(F_{0,0}, G_{0,0}) \cong \mathbb{C}(\alpha_0, \beta_0, \gamma, \varepsilon, F_{0,0}, G_{0,0})$
satisfying the $A_5^{(1)}$-surface type discrete Painlevé system with initial conditions
`(F 0 0, G 0 0) = (F₀₀BaseA5, G₀₀BaseA5)` and avoiding all singularities on $\mathbb{Z}^2$. -/
theorem lemma_dPtranscendents_ii :
    ∃ F G H : ℤ → ℤ → BaseRatFuncA5,
      F 0 0 = F₀₀BaseA5 ∧ G 0 0 = G₀₀BaseA5 ∧
        IsA5TranscendentSystem εBaseA5 α₀BaseA5 β₀BaseA5 γBaseA5 F G H ∧
        (∀ l m : ℤ, F l m ≠ 0) ∧ (∀ l m : ℤ, G l m ≠ 0) ∧ (∀ l m : ℤ, H l m ≠ 0) ∧
        (∀ l m : ℤ, 1 + F l m ≠ 0) ∧ (∀ l m : ℤ, 1 + H l m ≠ 0) ∧
        (∀ l m : ℤ, (εBaseA5 ^ m * β₀BaseA5) ^ 2 + F l m ≠ 0) ∧
        (∀ l m : ℤ, γBaseA5 ^ 2 + (εBaseA5 ^ m * β₀BaseA5) ^ 2 * H l m ≠ 0) ∧
        (∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0) ∧
        (∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0) ∧
        (∀ l m : ℤ, 1 + H l m + H l m * F l m ≠ 0) ∧
        (∀ F' G' H' : ℤ → ℤ → BaseRatFuncA5,
          (∀ l m : ℤ, F' l m ≠ 0) → (∀ l m : ℤ, G' l m ≠ 0) → (∀ l m : ℤ, H' l m ≠ 0) →
          (∀ l m : ℤ, 1 + F' l m + F' l m * G' l m ≠ 0) →
          (∀ l m : ℤ, 1 + G' l m + G' l m * H' l m ≠ 0) →
          (∀ l m : ℤ, 1 + H' l m + H' l m * F' l m ≠ 0) →
          IsA5TranscendentSystem εBaseA5 α₀BaseA5 β₀BaseA5 γBaseA5 F' G' H' →
          F' 0 0 = F₀₀BaseA5 → G' 0 0 = G₀₀BaseA5 →
          ∀ l m : ℤ, F' l m = F l m ∧ G' l m = G l m ∧ H' l m = H l m) := by
  refine ⟨FA5Base_grid, GA5Base_grid, HA5Base_grid, FA5Base_grid_zero, GA5Base_grid_zero,
    isA5TranscendentSystem_baseA5, FA5Base_grid_ne_zero, GA5Base_grid_ne_zero,
    HA5Base_grid_ne_zero, one_add_FA5Base_grid_ne_zero, one_add_HA5Base_grid_ne_zero,
    β_sq_add_FA5Base_grid_ne_zero, γ_sq_add_β_sq_mul_HA5Base_grid_ne_zero,
    cycF_A5Base_grid_ne_zero, cycG_A5Base_grid_ne_zero, cycH_A5Base_grid_ne_zero, ?_⟩
  intro F' G' H' hF' hG' hH' hcycF' hcycG' hcycH' hsys' hF'0 hG'0
  exact lemma_dPtranscendents_ii_unique εBaseA5_ne_zero β₀BaseA5_ne_zero γBaseA5_ne_zero
    hF' hG' hH' hcycF' hcycG' hcycH'
    FA5Base_grid_ne_zero GA5Base_grid_ne_zero HA5Base_grid_ne_zero
    cycF_A5Base_grid_ne_zero cycG_A5Base_grid_ne_zero cycH_A5Base_grid_ne_zero
    hsys' isA5TranscendentSystem_baseA5
    (hF'0.trans FA5Base_grid_zero.symm) (hG'0.trans GA5Base_grid_zero.symm)

/-- **Lemma 2.1 (ii) (Rationality across arbitrary field extensions)**: For any field `L` and
embedding `ι : BaseRatFuncA5 →+* L`, every generic solution `(F, G, H)` over `L` with
initial data `(ι F₀₀BaseA5, ι G₀₀BaseA5)` coincides everywhere on $\mathbb{Z}^2$ with the
image under `ι` of the canonical rational solution `(FA5Base_grid, GA5Base_grid, HA5Base_grid)`.
-/
theorem lemma_dPtranscendents_ii_extension {L : Type*} [Field L] (ι : BaseRatFuncA5 →+* L)
    {F G H : ℤ → ℤ → L}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hcycF : ∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0)
    (hcycG : ∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0)
    (hcycH : ∀ l m : ℤ, 1 + H l m + H l m * F l m ≠ 0)
    (hsys : IsA5TranscendentSystem (ι εBaseA5) (ι α₀BaseA5) (ι β₀BaseA5) (ι γBaseA5) F G H)
    (hF0 : F 0 0 = ι F₀₀BaseA5) (hG0 : G 0 0 = ι G₀₀BaseA5) :
    ∀ l m : ℤ,
      F l m = ι (FA5Base_grid l m) ∧
      G l m = ι (GA5Base_grid l m) ∧
      H l m = ι (HA5Base_grid l m) := by
  let F₂ : ℤ → ℤ → L := fun l m ↦ ι (FA5Base_grid l m)
  let G₂ : ℤ → ℤ → L := fun l m ↦ ι (GA5Base_grid l m)
  let H₂ : ℤ → ℤ → L := fun l m ↦ ι (HA5Base_grid l m)
  have hsys₂ : IsA5TranscendentSystem (ι εBaseA5) (ι α₀BaseA5) (ι β₀BaseA5) (ι γBaseA5)
      F₂ G₂ H₂ := by
    refine { sysL := ?_, sysM := ?_, relH := ?_ }
    · refine (isA5SystemL_iff _ _ _ _ _ _).mpr fun l m ↦ ?_
      have hs := (isA5SystemL_iff _ _ _ _ _ _).mp isA5TranscendentSystem_baseA5.sysL l m
      dsimp only at hs ⊢
      refine ⟨?_, ?_, ?_⟩
      · simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one] using congrArg ι hs.1
      · simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one] using
          congrArg ι hs.2.1
      · simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one] using
          congrArg ι hs.2.2
    · refine (isA5SystemM_iff _ _ _ _ _ _).mpr fun l m ↦ ?_
      have hs := (isA5SystemM_iff _ _ _ _ _ _).mp isA5TranscendentSystem_baseA5.sysM l m
      dsimp only at hs ⊢
      refine ⟨?_, ?_⟩
      · simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one] using congrArg ι hs.1
      · simpa only [map_div₀, map_add, map_mul, map_pow, map_zpow₀, map_one] using congrArg ι hs.2
    · intro l m
      simpa only [map_div₀, map_mul, map_pow, map_zpow₀] using
        congrArg ι (isA5TranscendentSystem_baseA5.relH l m)
  have hF₂ : ∀ l m : ℤ, F₂ l m ≠ 0 := fun l m ↦ (map_ne_zero ι).mpr (FA5Base_grid_ne_zero l m)
  have hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0 := fun l m ↦ (map_ne_zero ι).mpr (GA5Base_grid_ne_zero l m)
  have hH₂ : ∀ l m : ℤ, H₂ l m ≠ 0 := fun l m ↦ (map_ne_zero ι).mpr (HA5Base_grid_ne_zero l m)
  have hcycF₂ : ∀ l m : ℤ, 1 + F₂ l m + F₂ l m * G₂ l m ≠ 0 := fun l m ↦ by
    simpa only [map_add, map_mul, map_one] using (map_ne_zero ι).mpr (cycF_A5Base_grid_ne_zero l m)
  have hcycG₂ : ∀ l m : ℤ, 1 + G₂ l m + G₂ l m * H₂ l m ≠ 0 := fun l m ↦ by
    simpa only [map_add, map_mul, map_one] using (map_ne_zero ι).mpr (cycG_A5Base_grid_ne_zero l m)
  have hcycH₂ : ∀ l m : ℤ, 1 + H₂ l m + H₂ l m * F₂ l m ≠ 0 := fun l m ↦ by
    simpa only [map_add, map_mul, map_one] using (map_ne_zero ι).mpr (cycH_A5Base_grid_ne_zero l m)
  exact lemma_dPtranscendents_ii_unique ((map_ne_zero ι).mpr εBaseA5_ne_zero)
    ((map_ne_zero ι).mpr β₀BaseA5_ne_zero) ((map_ne_zero ι).mpr γBaseA5_ne_zero)
    hF hG hH hcycF hcycG hcycH
    hF₂ hG₂ hH₂ hcycF₂ hcycG₂ hcycH₂ hsys hsys₂
    (by rw [hF0, FA5Base_grid_zero])
    (by rw [hG0, GA5Base_grid_zero])

end GridAndLemma21A5

end Papers.arxiv_2503_06013

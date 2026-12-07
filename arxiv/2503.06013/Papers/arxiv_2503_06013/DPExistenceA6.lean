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
public import Papers.arxiv_2503_06013.TranslationsA6
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence and Pole-Avoidance of $A_6^{(1)}$-Type Discrete Painlevé Transcendents

This module formalizes Lemma 2.1 (i) of Nobutaka Nakazono's
paper (`arXiv:2503.06013v4`) directly over the base rational function field
$K(F_{0,0}, G_{0,0}) \cong \mathbb{C}(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$
(`BaseRatFuncA6 := RatFunc 5`) and across arbitrary field extensions (`BaseRatFuncA6 →+* L`),
instantiated to the canonical embedding `baseToExtA6 : BaseRatFuncA6 →+* ExtRatFuncA6` into
$\mathbb{C}(a_0^{1/2}, q^{1/4}, b^{1/2}, f_0, f_1)$. All results are proved unconditionally
under standard Lean axioms.

## Main declarations

- `BaseRatFuncA6`, `α₀BaseA6`, `β₀BaseA6`, `εBaseA6`, `F₀₀BaseA6`, `G₀₀BaseA6`, `H₀₀BaseA6`,
  `α₀BaseA6_def`, `β₀BaseA6_def`, `εBaseA6_def`, `F₀₀BaseA6_def`, `G₀₀BaseA6_def`,
  `H₀₀BaseA6_def`, `α₀BaseA6_ne_zero`, `β₀BaseA6_ne_zero`, `εBaseA6_ne_zero`,
  `F₀₀BaseA6_ne_zero`, `G₀₀BaseA6_ne_zero`, `H₀₀BaseA6_ne_zero`: the base rational function field
  $\mathbb{C}(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$.
- `sqEpsA6`, `baseHalfToExtA6`, `baseToExtA6`: injective field embedding from `BaseRatFuncA6`
  into `ExtRatFuncA6` identifying $(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$ with
  $(\alpha, \beta, \varepsilon, F, G)$ from `TranslationsA6`.
- `T₁BaseA6`, `T₂BaseA6`, `T₁BaseA6_comm_T₂BaseA6`: commuting birational translations directly on
  `BaseRatFuncA6`, lifted by `T₁ExtA6` and `T₂ExtA6` along `baseToExtA6`.
- `FA6Base_grid`, `GA6Base_grid`, `HA6Base_grid`, `isA6TranscendentSystem_baseA6`: rational
  function grid solution on `BaseRatFuncA6` satisfying `IsA6TranscendentSystem` and path-order
  independence (`lemma_dPtranscendents_i_commutativity_base`).
- `shiftBaseA6` and the seven generic pole-avoidance theorems (`FA6Base_grid_ne_zero`,
  `GA6Base_grid_ne_zero`, `HA6Base_grid_ne_zero`, `FA6Base_grid_add_one_ne_zero`,
  `GA6Base_grid_add_one_ne_zero`, `HA6Base_grid_add_α_sq_ne_zero`,
  `HA6Base_grid_β_mul_add_α_sq_ne_zero`).
- `lemma_dPtranscendents_i`, `lemma_dPtranscendents_i_extension`,
  `lemma_dPtranscendents_i_extA6`: complete existence, initial conditions, generic nonvanishing,
  path-order independence, and uniqueness statements over `BaseRatFuncA6`, arbitrary field
  extensions, and `ExtRatFuncA6`.

## Source correspondence

- `\label{lemma:dPtranscendents}` (i) and `\label{subsection:proof_A6}`:
  `BaseRatFuncA6`, `baseToExtA6`, `T₁BaseA6`, `T₂BaseA6`, `T₁BaseA6_comm_T₂BaseA6`,
  `FA6Base_grid`, `GA6Base_grid`, `HA6Base_grid`, `isA6TranscendentSystem_baseA6`,
  `lemma_dPtranscendents_i`, `lemma_dPtranscendents_i_extension`,
  `lemma_dPtranscendents_i_extA6`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section BaseFieldAndEmbedding

/-- The base rational function field
$K(F_{0,0}, G_{0,0}) \cong \mathbb{C}(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$
supporting the $A_6^{(1)}$-surface type discrete Painlevé transcendents. -/
abbrev BaseRatFuncA6 := RatFunc 5

/-- Parameter $\alpha_0$ in `BaseRatFuncA6`. -/
def α₀BaseA6 : BaseRatFuncA6 := gen 0
/-- Unfolding lemma for `α₀BaseA6`. -/
theorem α₀BaseA6_def : α₀BaseA6 = gen 0 := by rfl

/-- Parameter $\beta_0$ in `BaseRatFuncA6`. -/
def β₀BaseA6 : BaseRatFuncA6 := gen 1
/-- Unfolding lemma for `β₀BaseA6`. -/
theorem β₀BaseA6_def : β₀BaseA6 = gen 1 := by rfl

/-- Parameter $\varepsilon$ in `BaseRatFuncA6`. -/
def εBaseA6 : BaseRatFuncA6 := gen 2
/-- Unfolding lemma for `εBaseA6`. -/
theorem εBaseA6_def : εBaseA6 = gen 2 := by rfl

/-- Initial value $F_{0,0}$ in `BaseRatFuncA6`. -/
def F₀₀BaseA6 : BaseRatFuncA6 := gen 3
/-- Unfolding lemma for `F₀₀BaseA6`. -/
theorem F₀₀BaseA6_def : F₀₀BaseA6 = gen 3 := by rfl

/-- Initial value $G_{0,0}$ in `BaseRatFuncA6`. -/
def G₀₀BaseA6 : BaseRatFuncA6 := gen 4
/-- Unfolding lemma for `G₀₀BaseA6`. -/
theorem G₀₀BaseA6_def : G₀₀BaseA6 = gen 4 := by rfl

/-- Initial value $H_{0,0} = (F_{0,0} G_{0,0})^{-1}$ in `BaseRatFuncA6`. -/
def H₀₀BaseA6 : BaseRatFuncA6 := 1 / (F₀₀BaseA6 * G₀₀BaseA6)
/-- Unfolding lemma for `H₀₀BaseA6`. -/
theorem H₀₀BaseA6_def : H₀₀BaseA6 = 1 / (F₀₀BaseA6 * G₀₀BaseA6) := by rfl

theorem α₀BaseA6_ne_zero : α₀BaseA6 ≠ 0 := by rw [α₀BaseA6_def]; exact gen_ne_zero 0
theorem β₀BaseA6_ne_zero : β₀BaseA6 ≠ 0 := by rw [β₀BaseA6_def]; exact gen_ne_zero 1
theorem εBaseA6_ne_zero : εBaseA6 ≠ 0 := by rw [εBaseA6_def]; exact gen_ne_zero 2
theorem F₀₀BaseA6_ne_zero : F₀₀BaseA6 ≠ 0 := by rw [F₀₀BaseA6_def]; exact gen_ne_zero 3
theorem G₀₀BaseA6_ne_zero : G₀₀BaseA6 ≠ 0 := by rw [G₀₀BaseA6_def]; exact gen_ne_zero 4
theorem H₀₀BaseA6_ne_zero : H₀₀BaseA6 ≠ 0 := by
  rw [H₀₀BaseA6_def]
  exact div_ne_zero one_ne_zero (mul_ne_zero F₀₀BaseA6_ne_zero G₀₀BaseA6_ne_zero)

private def mk5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e

@[simp] private lemma mk5_0 {α : Type*} (a b c d e : α) : mk5 a b c d e 0 = a := rfl
@[simp] private lemma mk5_1 {α : Type*} (a b c d e : α) : mk5 a b c d e 1 = b := rfl
@[simp] private lemma mk5_2 {α : Type*} (a b c d e : α) : mk5 a b c d e 2 = c := rfl
@[simp] private lemma mk5_3 {α : Type*} (a b c d e : α) : mk5 a b c d e 3 = d := rfl
@[simp] private lemma mk5_4 {α : Type*} (a b c d e : α) : mk5 a b c d e 4 = e := rfl

private def poly5B (P : PolyRing 5) : BaseRatFuncA6 := algebraMap (PolyRing 5) BaseRatFuncA6 P

@[simp] private lemma poly5B_X (i : Fin 5) : poly5B (MvPolynomial.X i) = gen i := by
  rw [poly5B, gen_def]
@[simp] private lemma poly5B_one : poly5B 1 = 1 := map_one _
@[simp] private lemma poly5B_add (P Q : PolyRing 5) :
    poly5B (P + Q) = poly5B P + poly5B Q := map_add _ P Q
@[simp] private lemma poly5B_mul (P Q : PolyRing 5) :
    poly5B (P * Q) = poly5B P * poly5B Q := map_mul _ P Q
@[simp] private lemma poly5B_pow (P : PolyRing 5) (n : ℕ) :
    poly5B (P ^ n) = poly5B P ^ n := map_pow _ P n

private lemma gen0_baseA6 : (gen 0 : BaseRatFuncA6) = α₀BaseA6 := α₀BaseA6_def.symm
private lemma gen1_baseA6 : (gen 1 : BaseRatFuncA6) = β₀BaseA6 := β₀BaseA6_def.symm
private lemma gen2_baseA6 : (gen 2 : BaseRatFuncA6) = εBaseA6 := εBaseA6_def.symm
private lemma gen3_baseA6 : (gen 3 : BaseRatFuncA6) = F₀₀BaseA6 := F₀₀BaseA6_def.symm
private lemma gen4_baseA6 : (gen 4 : BaseRatFuncA6) = G₀₀BaseA6 := G₀₀BaseA6_def.symm

private lemma rat5B_ne_zero {P : PolyRing 5} (v : Fin 5 → ℂ)
    (hv : MvPolynomial.eval v P ≠ 0) : poly5B P ≠ 0 :=
  rat_ne_zero_of_eval v hv

private def evalRat5B (v : Fin 5 → BaseRatFuncA6) (P : PolyRing 5) : BaseRatFuncA6 :=
  MvPolynomial.eval₂ (algebraMap ℂ BaseRatFuncA6) v P

@[simp] private lemma evalRat5B_X (v : Fin 5 → BaseRatFuncA6) (i : Fin 5) :
    evalRat5B v (MvPolynomial.X i) = v i := MvPolynomial.eval₂_X _ _ _
@[simp] private lemma evalRat5B_one (v : Fin 5 → BaseRatFuncA6) :
    evalRat5B v 1 = 1 := MvPolynomial.eval₂_one _ _
@[simp] private lemma evalRat5B_add (v : Fin 5 → BaseRatFuncA6) (p q : PolyRing 5) :
    evalRat5B v (p + q) = evalRat5B v p + evalRat5B v q := MvPolynomial.eval₂_add _ _
@[simp] private lemma evalRat5B_mul (v : Fin 5 → BaseRatFuncA6) (p q : PolyRing 5) :
    evalRat5B v (p * q) = evalRat5B v p * evalRat5B v q := MvPolynomial.eval₂_mul _ _
@[simp] private lemma evalRat5B_pow (v : Fin 5 → BaseRatFuncA6) (p : PolyRing 5) (n : ℕ) :
    evalRat5B v (p ^ n) = evalRat5B v p ^ n := MvPolynomial.eval₂_pow _ _

private def mkEquivBaseA6 (vNum vDen wNum wDen : Fin 5 → PolyRing 5)
    (v w : Fin 5 → BaseRatFuncA6)
    (hv : ∀ i : Fin 5, poly5B (vNum i) / poly5B (vDen i) = v i)
    (hw : ∀ i : Fin 5, poly5B (wNum i) / poly5B (wDen i) = w i)
    (hvDen : ∀ i : Fin 5, vDen i ≠ 0) (hwDen : ∀ i : Fin 5, wDen i ≠ 0)
    (heval_wDen : ∀ i : Fin 5, evalRat5B v (wDen i) ≠ 0)
    (heval_vDen : ∀ i : Fin 5, evalRat5B w (vDen i) ≠ 0)
    (h_wv : ∀ i : Fin 5, evalRat5B v (wNum i) = gen i * evalRat5B v (wDen i))
    (h_vw : ∀ i : Fin 5, evalRat5B w (vNum i) = gen i * evalRat5B w (vDen i)) :
    BaseRatFuncA6 ≃+* BaseRatFuncA6 := by
  have hfv :
      (fun j ↦ algebraMap (PolyRing 5) BaseRatFuncA6 (vNum j) /
        algebraMap (PolyRing 5) BaseRatFuncA6 (vDen j)) = v := funext hv
  have hfw :
      (fun j ↦ algebraMap (PolyRing 5) BaseRatFuncA6 (wNum j) /
        algebraMap (PolyRing 5) BaseRatFuncA6 (wDen j)) = w := funext hw
  exact mkBiratEquiv vNum vDen wNum wDen hvDen hwDen
    (fun i ↦ by change evalRat5B _ (wDen i) ≠ 0; rw [hfv]; exact heval_wDen i)
    (fun i ↦ by change evalRat5B _ (vDen i) ≠ 0; rw [hfw]; exact heval_vDen i)
    (fun i ↦ by
      change evalRat5B _ (wNum i) = gen i * evalRat5B _ (wDen i); rw [hfv]; exact h_wv i)
    (fun i ↦ by
      change evalRat5B _ (vNum i) = gen i * evalRat5B _ (vDen i); rw [hfw]; exact h_vw i)

private lemma mkEquivBaseA6_apply_gen {vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw}
    (i : Fin 5) :
    mkEquivBaseA6 vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw (gen i) = v i := by
  dsimp only [mkEquivBaseA6]; rw [mkBiratEquiv_apply_gen]; exact hv i

private lemma mkEquivBaseA6_fixesC {vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw} :
    FixesC (mkEquivBaseA6 vNum vDen wNum wDen v w hv hw hvDen hwDen hwD hvD hwv hvw) :=
  mkBiratEquiv_fixesC

/-- Monomial substitution sending $\varepsilon \mapsto (\varepsilon^{1/2})^2$ on `RatFunc 5`. -/
def sqEpsA6 : RatFunc 5 →+* RatFunc 5 :=
  substPowRat (k := fun i : Fin 5 ↦ if i = 2 then 2 else 1) (fun i ↦ by fin_cases i <;> decide)

/-- Unfolding lemma for `sqEpsA6`. -/
theorem sqEpsA6_def :
    sqEpsA6 =
      substPowRat (k := fun i : Fin 5 ↦ if i = 2 then 2 else 1)
        (fun i ↦ by fin_cases i <;> decide) := by rfl

@[simp] theorem sqEpsA6_const (z : ℂ) : sqEpsA6 (const 5 z) = const 5 z :=
  substPowRat_const (fun i ↦ by fin_cases i <;> decide) z

@[simp] theorem sqEpsA6_gen (i : Fin 5) :
    sqEpsA6 (gen i) = gen i ^ (if i = 2 then 2 else 1) :=
  substPowRat_gen (fun i ↦ by fin_cases i <;> decide) i

private def halfExtVNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 3) (MvPolynomial.X 4)

private def halfExtVDen : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 1 ^ 2) 1 1 1 1

private def halfExtVVec : Fin 5 → RatFunc 5 :=
  mk5 (gen 2 / gen 1 ^ 2) (gen 0) (gen 1) (gen 3) (gen 4)

private def halfExtWNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0)
    (MvPolynomial.X 3) (MvPolynomial.X 4)

private def halfExtWDen : Fin 5 → PolyRing 5 :=
  mk5 1 1 1 1 1

private def halfExtWVec : Fin 5 → RatFunc 5 :=
  mk5 (gen 1) (gen 2) (gen 2 ^ 2 * gen 0) (gen 3) (gen 4)

/-- Birational equivalence identifying $\mathbb{C}(\alpha_0, \beta_0, \varepsilon^{1/2},
F_{0,0}, G_{0,0})$ with `ExtRatFuncA6`. -/
def baseHalfToExtA6 : RatFunc 5 ≃+* ExtRatFuncA6 :=
  have hβ : (gen 1 : RatFunc 5) ≠ 0 := gen_ne_zero 1
  have hε : (gen 2 : RatFunc 5) ≠ 0 := gen_ne_zero 2
  mkEquivBaseA6 halfExtVNum halfExtVDen halfExtWNum halfExtWDen halfExtVVec halfExtWVec
    (fun i ↦ by fin_cases i <;> simp [halfExtVNum, halfExtVDen, halfExtVVec])
    (fun i ↦ by fin_cases i <;> simp [halfExtWNum, halfExtWDen, halfExtWVec])
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1) (by fin_cases i <;> simp [halfExtVDen, mk5]))
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1) (by fin_cases i <;> simp [halfExtWDen, mk5]))
    (fun i ↦ by fin_cases i <;> simp [halfExtWDen, halfExtVVec])
    (fun i ↦ by
      fin_cases i
      · simp [halfExtVDen, halfExtWVec, hε]
      · simp [halfExtVDen, halfExtWVec]
      · simp [halfExtVDen, halfExtWVec]
      · simp [halfExtVDen, halfExtWVec]
      · simp [halfExtVDen, halfExtWVec])
    (fun i ↦ by
      fin_cases i
      · simp [halfExtWNum, halfExtWDen, halfExtVVec]
      · simp [halfExtWNum, halfExtWDen, halfExtVVec]
      · simp [halfExtWNum, halfExtWDen, halfExtVVec]; field_simp [hβ]
      · simp [halfExtWNum, halfExtWDen, halfExtVVec]
      · simp [halfExtWNum, halfExtWDen, halfExtVVec])
    (fun i ↦ by
      fin_cases i
      · simp [halfExtVNum, halfExtVDen, halfExtWVec]; ring
      · simp [halfExtVNum, halfExtVDen, halfExtWVec]
      · simp [halfExtVNum, halfExtVDen, halfExtWVec]
      · simp [halfExtVNum, halfExtVDen, halfExtWVec]
      · simp [halfExtVNum, halfExtVDen, halfExtWVec])

theorem fixesC_baseHalfToExtA6 : FixesC baseHalfToExtA6 := by
  unfold baseHalfToExtA6; exact mkEquivBaseA6_fixesC

@[simp] theorem baseHalfToExtA6_const (z : ℂ) : baseHalfToExtA6 (const 5 z) = const 5 z :=
  fixesC_baseHalfToExtA6.apply z

@[simp] theorem baseHalfToExtA6_gen0 :
    baseHalfToExtA6 (gen 0) = bHalfA6 / qQuarterA6 ^ 2 := by
  unfold baseHalfToExtA6; rw [mkEquivBaseA6_apply_gen 0]
  simp only [halfExtVVec, mk5_0, bHalfA6_def, qQuarterA6_def]

@[simp] theorem baseHalfToExtA6_gen1 : baseHalfToExtA6 (gen 1) = a₀HalfA6 := by
  unfold baseHalfToExtA6; rw [mkEquivBaseA6_apply_gen 1]
  simp only [halfExtVVec, mk5_1, a₀HalfA6_def]

@[simp] theorem baseHalfToExtA6_gen2 : baseHalfToExtA6 (gen 2) = qQuarterA6 := by
  unfold baseHalfToExtA6; rw [mkEquivBaseA6_apply_gen 2]
  simp only [halfExtVVec, mk5_2, qQuarterA6_def]

@[simp] theorem baseHalfToExtA6_gen3 : baseHalfToExtA6 (gen 3) = f₀ExtA6 := by
  unfold baseHalfToExtA6; rw [mkEquivBaseA6_apply_gen 3]
  simp only [halfExtVVec, mk5_3, f₀ExtA6_def]

@[simp] theorem baseHalfToExtA6_gen4 : baseHalfToExtA6 (gen 4) = f₁ExtA6 := by
  unfold baseHalfToExtA6; rw [mkEquivBaseA6_apply_gen 4]
  simp only [halfExtVVec, mk5_4, f₁ExtA6_def]

/-- Canonical field embedding `BaseRatFuncA6 →+* ExtRatFuncA6` identifying
$(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$ with $(\alpha, \beta, \varepsilon, F, G)$
inside $\mathbb{C}(a_0^{1/2}, q^{1/4}, b^{1/2}, f_0, f_1)$. -/
def baseToExtA6 : BaseRatFuncA6 →+* ExtRatFuncA6 :=
  baseHalfToExtA6.toRingHom.comp sqEpsA6

/-- Unfolding lemma for `baseToExtA6`. -/
theorem baseToExtA6_def : baseToExtA6 = baseHalfToExtA6.toRingHom.comp sqEpsA6 := by rfl

theorem baseToExtA6_injective : Function.Injective baseToExtA6 :=
  RingHom.injective baseToExtA6

@[simp] theorem baseToExtA6_const (z : ℂ) : baseToExtA6 (const 5 z) = const 5 z := by
  rw [baseToExtA6_def, RingHom.comp_apply, sqEpsA6_const]
  exact baseHalfToExtA6_const z

@[simp] theorem baseToExtA6_α₀ : baseToExtA6 α₀BaseA6 = αA6 := by
  rw [baseToExtA6_def, α₀BaseA6_def, RingHom.comp_apply, sqEpsA6_gen]
  simp only [Fin.reduceEq, ↓reduceIte, pow_one, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseHalfToExtA6_gen0, αA6_def]
  field_simp [qQuarterA6_ne_zero]

@[simp] theorem baseToExtA6_β₀ : baseToExtA6 β₀BaseA6 = βA6 := by
  rw [baseToExtA6_def, β₀BaseA6_def, RingHom.comp_apply, sqEpsA6_gen]
  simp only [Fin.reduceEq, ↓reduceIte, pow_one, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseHalfToExtA6_gen1, βA6_def]

@[simp] theorem baseToExtA6_ε : baseToExtA6 εBaseA6 = εA6 := by
  rw [baseToExtA6_def, εBaseA6_def, RingHom.comp_apply, sqEpsA6_gen]
  simp only [↓reduceIte, map_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseHalfToExtA6_gen2, εA6_def]

@[simp] theorem baseToExtA6_F₀₀ : baseToExtA6 F₀₀BaseA6 = FA6 := by
  rw [baseToExtA6_def, F₀₀BaseA6_def, RingHom.comp_apply, sqEpsA6_gen]
  simp only [Fin.reduceEq, ↓reduceIte, pow_one, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseHalfToExtA6_gen3, FA6_def]

@[simp] theorem baseToExtA6_G₀₀ : baseToExtA6 G₀₀BaseA6 = GA6 := by
  rw [baseToExtA6_def, G₀₀BaseA6_def, RingHom.comp_apply, sqEpsA6_gen]
  simp only [Fin.reduceEq, ↓reduceIte, pow_one, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    baseHalfToExtA6_gen4, GA6_def]

@[simp] theorem baseToExtA6_H₀₀ : baseToExtA6 H₀₀BaseA6 = HA6 := by
  rw [H₀₀BaseA6_def, HA6_def, map_div₀, map_mul, map_one, baseToExtA6_F₀₀, baseToExtA6_G₀₀,
    FA6_def, GA6_def]

end BaseFieldAndEmbedding

section BaseTranslations

private lemma base_F_add_one_ne_zero : F₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero (P := MvPolynomial.X 3 + 1) (mk5 0 0 0 0 0) (by simp)
  simpa [gen3_baseA6] using h

private lemma base_G_add_one_ne_zero : G₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero (P := MvPolynomial.X 4 + 1) (mk5 0 0 0 0 0) (by simp)
  simpa [gen4_baseA6] using h

private lemma base_F_add_G_add_one_ne_zero : F₀₀BaseA6 + G₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero (P := MvPolynomial.X 3 + MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen3_baseA6, gen4_baseA6] using h

private lemma base_β_F_add_G_add_one_ne_zero :
    β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen1_baseA6, gen3_baseA6, gen4_baseA6] using h

private lemma base_εαFG_add_βF_add_β_ne_zero :
    εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
      β₀BaseA6 ^ 2 * F₀₀BaseA6 + β₀BaseA6 ^ 2 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 1 ^ 2)
    (mk5 0 1 0 0 0) (by simp)
  simpa [gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6] using h

private lemma base_αFG_add_G_add_one_ne_zero :
    α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen0_baseA6, gen3_baseA6, gen4_baseA6] using h

private lemma base_εαFG_add_β_ne_zero :
    εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 1 ^ 2)
    (mk5 0 1 0 0 0) (by simp)
  simpa [gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6] using h

private lemma base_αFG_add_one_ne_zero :
    α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + 1 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + 1)
    (mk5 0 0 0 0 0) (by simp)
  simpa [gen0_baseA6, gen3_baseA6, gen4_baseA6] using h

private lemma base_βH_add_α_num_ne_zero :
    β₀BaseA6 ^ 2 + α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ≠ 0 := by
  have h := rat5B_ne_zero
    (P := MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4)
    (mk5 0 1 0 0 0) (by simp)
  simpa [gen0_baseA6, gen1_baseA6, gen3_baseA6, gen4_baseA6] using h

private def T₁BaseNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 2 * MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 1 ^ 2)
    (MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 3 + 1))

private def T₁BaseDen : Fin 5 → PolyRing 5 :=
  mk5 1 1 1
    (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 *
      MvPolynomial.X 3 * (MvPolynomial.X 3 + 1))
    (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4)

private def T₁BaseVec : Fin 5 → BaseRatFuncA6 :=
  mk5 (εBaseA6 * α₀BaseA6) β₀BaseA6 εBaseA6
    ((εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
        β₀BaseA6 ^ 2 * F₀₀BaseA6 + β₀BaseA6 ^ 2) /
      (β₀BaseA6 ^ 2 * εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * (F₀₀BaseA6 + 1)))
    (β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1) /
      (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6))

private def T₁BaseInvNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 4 + 1)
    (MvPolynomial.X 1 ^ 2 *
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + MvPolynomial.X 4 + 1))

private def T₁BaseInvDen : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 2) 1 1
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4)
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 4 * (MvPolynomial.X 4 + 1))

private def T₁BaseInvVec : Fin 5 → BaseRatFuncA6 :=
  mk5 (α₀BaseA6 / εBaseA6) β₀BaseA6 εBaseA6
    ((G₀₀BaseA6 + 1) / (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6))
    (β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
      (α₀BaseA6 ^ 2 * G₀₀BaseA6 * (G₀₀BaseA6 + 1)))

/-- Birational translation $T_1$ acting directly on `BaseRatFuncA6`. -/
def T₁BaseA6 : BaseRatFuncA6 ≃+* BaseRatFuncA6 :=
  have hα := α₀BaseA6_ne_zero; have hβ := β₀BaseA6_ne_zero; have hε := εBaseA6_ne_zero
  have hF := F₀₀BaseA6_ne_zero; have hG := G₀₀BaseA6_ne_zero
  have hF1 := base_F_add_one_ne_zero; have hG1 := base_G_add_one_ne_zero
  have hdn1 := base_εαFG_add_βF_add_β_ne_zero; have hdn2 := base_αFG_add_G_add_one_ne_zero
  have hv4_add : T₁BaseVec 4 + 1 =
      (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
        β₀BaseA6 ^ 2 * F₀₀BaseA6 + β₀BaseA6 ^ 2) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6) := by
    dsimp only [T₁BaseVec, mk5_4]; field_simp [hα, hε, hF, hG]; ring
  have hv_prod : (εBaseA6 * α₀BaseA6) ^ 2 * T₁BaseVec 3 * T₁BaseVec 4 =
      (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
        β₀BaseA6 ^ 2 * F₀₀BaseA6 + β₀BaseA6 ^ 2) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 ^ 2 * G₀₀BaseA6) := by
    dsimp only [T₁BaseVec, mk5_3, mk5_4]; field_simp [hα, hβ, hε, hF, hG, hF1]
  have hw3_add : T₁BaseInvVec 3 + 1 =
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
        (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6) := by
    dsimp only [T₁BaseInvVec, mk5_3]; field_simp [hα, hF, hG]; ring
  have hw_prod : (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4 =
      β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2) := by
    dsimp only [T₁BaseInvVec, mk5_3, mk5_4]; field_simp [hα, hε, hF, hG, hG1]
  mkEquivBaseA6 T₁BaseNum T₁BaseDen T₁BaseInvNum T₁BaseInvDen T₁BaseVec T₁BaseInvVec
    (fun i ↦ by
      fin_cases i <;>
        simp [T₁BaseNum, T₁BaseDen, T₁BaseVec,
          gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6])
    (fun i ↦ by
      fin_cases i <;>
        simp [T₁BaseInvNum, T₁BaseInvDen, T₁BaseInvVec,
          gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6])
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1) (by fin_cases i <;> simp [T₁BaseDen, mk5]))
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1) (by fin_cases i <;> simp [T₁BaseInvDen, mk5]))
    (fun i ↦ by
      fin_cases i
      · simp [T₁BaseInvDen, T₁BaseVec, hε]
      · simp [T₁BaseInvDen, T₁BaseVec]
      · simp [T₁BaseInvDen, T₁BaseVec]
      · dsimp only [T₁BaseInvDen, mk5]; simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_pow]
        have hv3 : T₁BaseVec 3 ≠ 0 := div_ne_zero hdn1
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero 2 hβ) (pow_ne_zero 2 hε)) (pow_ne_zero 2 hα)) hF) hF1)
        have hv4 : T₁BaseVec 4 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hF1)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hα)) hF) hG)
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hε hα)) hv3) hv4
      · dsimp only [T₁BaseInvDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        have hv4 : T₁BaseVec 4 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hF1)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hα)) hF) hG)
        rw [hv4_add]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hε hα)) hv4)
          (div_ne_zero hdn1
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hα)) hF) hG)))
    (fun i ↦ by
      fin_cases i
      · simp [T₁BaseDen, T₁BaseInvVec]
      · simp [T₁BaseDen, T₁BaseInvVec]
      · simp [T₁BaseDen, T₁BaseInvVec]
      · dsimp only [T₁BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        have hw3 : T₁BaseInvVec 3 ≠ 0 := div_ne_zero hG1
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hF) hG)
        rw [hw3_add]
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 2 hε))
            (pow_ne_zero 2 (div_ne_zero hα hε))) hw3)
          (div_ne_zero hdn2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hF) hG))
      · dsimp only [T₁BaseDen, mk5]; simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_pow]
        have hw3 : T₁BaseInvVec 3 ≠ 0 := div_ne_zero hG1
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hF) hG)
        have hw4 : T₁BaseInvVec 4 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hdn2)
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hG) hG1)
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε)
            (pow_ne_zero 2 (div_ne_zero hα hε))) hw3) hw4)
    (fun i ↦ by
      fin_cases i
      · simp [T₁BaseInvNum, T₁BaseInvDen, T₁BaseVec, gen0_baseA6]; field_simp [hε]
      · simp [T₁BaseInvNum, T₁BaseInvDen, T₁BaseVec, gen1_baseA6]
      · simp [T₁BaseInvNum, T₁BaseInvDen, T₁BaseVec, gen2_baseA6]
      · dsimp only [T₁BaseInvNum, T₁BaseInvDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change T₁BaseVec 4 + 1 =
          F₀₀BaseA6 * ((εBaseA6 * α₀BaseA6) ^ 2 * T₁BaseVec 3 * T₁BaseVec 4)
        rw [hv4_add, hv_prod]; field_simp [hα, hε, hF, hG]
      · dsimp only [T₁BaseInvNum, T₁BaseInvDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change β₀BaseA6 ^ 2 *
            ((εBaseA6 * α₀BaseA6) ^ 2 * T₁BaseVec 3 * T₁BaseVec 4 + T₁BaseVec 4 + 1) =
          G₀₀BaseA6 * ((εBaseA6 * α₀BaseA6) ^ 2 * T₁BaseVec 4 * (T₁BaseVec 4 + 1))
        rw [hv4_add, hv_prod]; dsimp only [T₁BaseVec, mk5_4]
        field_simp [hα, hβ, hε, hF, hG, hF1]; ring)
    (fun i ↦ by
      fin_cases i
      · simp [T₁BaseNum, T₁BaseDen, T₁BaseInvVec, gen0_baseA6]; field_simp [hε]
      · simp [T₁BaseNum, T₁BaseDen, T₁BaseInvVec, gen1_baseA6]
      · simp [T₁BaseNum, T₁BaseDen, T₁BaseInvVec, gen2_baseA6]
      · dsimp only [T₁BaseNum, T₁BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4 +
            β₀BaseA6 ^ 2 * T₁BaseInvVec 3 + β₀BaseA6 ^ 2 =
          F₀₀BaseA6 * (β₀BaseA6 ^ 2 * εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 *
            T₁BaseInvVec 3 * (T₁BaseInvVec 3 + 1))
        have hmul : εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4 =
            β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
              (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2) := by
          rw [mul_assoc, mul_assoc]
          have hs := congrArg (fun x ↦ εBaseA6 ^ 2 * x) hw_prod
          calc εBaseA6 ^ 2 * ((α₀BaseA6 / εBaseA6) ^ 2 * (T₁BaseInvVec 3 * T₁BaseInvVec 4))
              = εBaseA6 ^ 2 * ((α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4) := by
                ring
            _ = εBaseA6 ^ 2 * (β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
                  G₀₀BaseA6 + 1) / (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2)) := hs
            _ = β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
                  (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2) := by
                field_simp [hα, hε, hF, hG]
        rw [hmul, hw3_add]; dsimp only [T₁BaseInvVec, mk5_3]
        field_simp [hα, hβ, hε, hF, hG, hG1]; ring
      · dsimp only [T₁BaseNum, T₁BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change β₀BaseA6 ^ 2 * (T₁BaseInvVec 3 + 1) =
          G₀₀BaseA6 * (εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4)
        rw [hw3_add]
        have hmul : εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4 =
            β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
              (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2) := by
          have hs := congrArg (fun x ↦ εBaseA6 ^ 2 * x) hw_prod
          calc εBaseA6 ^ 2 * (α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4
              = εBaseA6 ^ 2 * ((α₀BaseA6 / εBaseA6) ^ 2 * T₁BaseInvVec 3 * T₁BaseInvVec 4) := by
                ring
            _ = εBaseA6 ^ 2 * (β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
                  G₀₀BaseA6 + 1) / (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2)) := hs
            _ = β₀BaseA6 ^ 2 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + G₀₀BaseA6 + 1) /
                  (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ^ 2) := by
                field_simp [hα, hε, hF, hG]
        rw [hmul]; field_simp [hα, hF, hG])

theorem fixesC_T₁BaseA6 : FixesC T₁BaseA6 := by unfold T₁BaseA6; exact mkEquivBaseA6_fixesC

@[simp] theorem T₁BaseA6_const (z : ℂ) : T₁BaseA6 (const 5 z) = const 5 z :=
  fixesC_T₁BaseA6.apply z

@[simp] theorem T₁BaseA6_α₀ : T₁BaseA6 α₀BaseA6 = εBaseA6 * α₀BaseA6 := by
  conv_lhs => rw [α₀BaseA6_def]
  unfold T₁BaseA6; rw [mkEquivBaseA6_apply_gen 0]; rfl

@[simp] theorem T₁BaseA6_β₀ : T₁BaseA6 β₀BaseA6 = β₀BaseA6 := by
  conv_lhs => rw [β₀BaseA6_def]
  unfold T₁BaseA6; rw [mkEquivBaseA6_apply_gen 1]; rfl

@[simp] theorem T₁BaseA6_ε : T₁BaseA6 εBaseA6 = εBaseA6 := by
  conv_lhs => rw [εBaseA6_def]
  unfold T₁BaseA6; rw [mkEquivBaseA6_apply_gen 2]; rfl

@[simp] theorem T₁BaseA6_F₀₀ :
    T₁BaseA6 F₀₀BaseA6 =
      (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 +
          β₀BaseA6 ^ 2 * F₀₀BaseA6 + β₀BaseA6 ^ 2) /
        (β₀BaseA6 ^ 2 * εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * (F₀₀BaseA6 + 1)) := by
  conv_lhs => rw [F₀₀BaseA6_def]
  unfold T₁BaseA6; rw [mkEquivBaseA6_apply_gen 3]; rfl

@[simp] theorem T₁BaseA6_G₀₀ :
    T₁BaseA6 G₀₀BaseA6 =
      β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6) := by
  conv_lhs => rw [G₀₀BaseA6_def]
  unfold T₁BaseA6; rw [mkEquivBaseA6_apply_gen 4]; rfl

private def T₂BaseNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) (MvPolynomial.X 2 * MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 4 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1))
    (MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 4 + 1) *
      (MvPolynomial.X 3 + MvPolynomial.X 4 + 1))

private def T₂BaseDen : Fin 5 → PolyRing 5 :=
  mk5 1 1 1 (MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 3 + MvPolynomial.X 4 + 1))
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
      (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1))

private def T₂BaseVec : Fin 5 → BaseRatFuncA6 :=
  mk5 α₀BaseA6 (εBaseA6 * β₀BaseA6) εBaseA6
    (G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1) /
      (β₀BaseA6 ^ 2 * (F₀₀BaseA6 + G₀₀BaseA6 + 1)))
    (β₀BaseA6 ^ 2 * (G₀₀BaseA6 + 1) * (F₀₀BaseA6 + G₀₀BaseA6 + 1) /
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1)))

private def T₂BaseInvNum : Fin 5 → PolyRing 5 :=
  mk5 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
        (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2) +
      MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 3 + 1))
    (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 *
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 + 1))

private def T₂BaseInvDen : Fin 5 → PolyRing 5 :=
  mk5 1 (MvPolynomial.X 2) 1
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
      (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 1 ^ 2))
    (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 1 ^ 2)

private def T₂BaseInvVec : Fin 5 → BaseRatFuncA6 :=
  mk5 α₀BaseA6 (β₀BaseA6 / εBaseA6) εBaseA6
    ((α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
        β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)) /
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 *
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2)))
    (β₀BaseA6 ^ 2 * F₀₀BaseA6 * (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + 1) /
      (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2))

/-- Birational translation $T_2$ acting directly on `BaseRatFuncA6`. -/
def T₂BaseA6 : BaseRatFuncA6 ≃+* BaseRatFuncA6 :=
  have hα := α₀BaseA6_ne_zero; have hβ := β₀BaseA6_ne_zero; have hε := εBaseA6_ne_zero
  have hF := F₀₀BaseA6_ne_zero; have hG := G₀₀BaseA6_ne_zero
  have hF1 := base_F_add_one_ne_zero; have hG1 := base_G_add_one_ne_zero
  have hd1 := base_F_add_G_add_one_ne_zero; have hd2 := base_β_F_add_G_add_one_ne_zero
  have hD := base_εαFG_add_β_ne_zero; have hP1 := base_αFG_add_one_ne_zero
  have hP : α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hF) hG
  have hN3 :
      α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
        β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1) ≠ 0 := by
    have h := rat5B_ne_zero
      (P := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
          (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2) +
        MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 3 + 1))
      (mk5 0 1 0 0 0) (by simp)
    simpa [gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6] using h
  have hv_prod : α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 = (G₀₀BaseA6 + 1) / F₀₀BaseA6 := by
    dsimp only [T₂BaseVec, mk5_3, mk5_4]; field_simp [hα, hβ, hF, hG, hd1, hd2]
  have hv_den :
      εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 + (εBaseA6 * β₀BaseA6) ^ 2 =
        εBaseA6 ^ 2 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1) / F₀₀BaseA6 := by
    have hmul : εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 =
        εBaseA6 ^ 2 * (α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4) := by ring
    rw [hmul, hv_prod]; field_simp [hF]; ring
  have hv_add : α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 + 1 =
      (F₀₀BaseA6 + G₀₀BaseA6 + 1) / F₀₀BaseA6 := by
    rw [hv_prod]; field_simp [hF]; ring
  have hw4_add : T₂BaseInvVec 4 + 1 =
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
          β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2) := by
    dsimp only [T₂BaseInvVec, mk5_4]; rw [div_add_one hD]; congr 1; ring
  have hw_sum : T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1 =
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + 1) *
          (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
            β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)) /
        (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 *
          (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2)) := by
    rw [add_assoc, hw4_add]; dsimp only [T₂BaseInvVec, mk5_3]
    rw [div_add_div _ _ (mul_ne_zero hP hD) hD,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hP hD) hD) (mul_ne_zero hP hD)]
    ring
  have hw_num : (β₀BaseA6 / εBaseA6) ^ 2 * T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1 =
      (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
          β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)) /
        (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6) := by
    rw [add_assoc, hw4_add]; dsimp only [T₂BaseInvVec, mk5_3]
    set N3 := α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) +
      β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)
    set D0 := εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2
    have hD0 : D0 ≠ 0 := hD
    rw [div_pow]; field_simp [hα, hβ, hε, hF, hG, hD0]; ring
  mkEquivBaseA6 T₂BaseNum T₂BaseDen T₂BaseInvNum T₂BaseInvDen T₂BaseVec T₂BaseInvVec
    (fun i ↦ by
      fin_cases i <;>
        simp [T₂BaseNum, T₂BaseDen, T₂BaseVec,
          gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6])
    (fun i ↦ by
      fin_cases i <;>
        simp [T₂BaseInvNum, T₂BaseInvDen, T₂BaseInvVec,
          gen0_baseA6, gen1_baseA6, gen2_baseA6, gen3_baseA6, gen4_baseA6])
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1)
      (by fin_cases i <;> simp [T₂BaseDen, mk5] <;> norm_num))
    (fun i ↦ poly_ne_zero_of_eval (mk5 1 1 1 1 1)
      (by fin_cases i <;> simp [T₂BaseInvDen, mk5]))
    (fun i ↦ by
      fin_cases i
      · simp [T₂BaseInvDen, T₂BaseVec]
      · simp [T₂BaseInvDen, T₂BaseVec, hε]
      · simp [T₂BaseInvDen, T₂BaseVec]
      · dsimp only [T₂BaseInvDen, mk5]; simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add,
          evalRat5B_pow]
        have hv3 : T₂BaseVec 3 ≠ 0 := div_ne_zero (mul_ne_zero hG hd2)
          (mul_ne_zero (pow_ne_zero 2 hβ) hd1)
        have hv4 : T₂BaseVec 4 ≠ 0 := div_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hG1) hd1) (mul_ne_zero hP hd2)
        have h1 : T₂BaseVec 1 = εBaseA6 * β₀BaseA6 := rfl
        have h2 : T₂BaseVec 2 = εBaseA6 := rfl
        have h0 : T₂BaseVec 0 = α₀BaseA6 := rfl
        rw [h0, h1, h2]
        have hd_ne :
            εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 +
              (εBaseA6 * β₀BaseA6) ^ 2 ≠ 0 := by
          rw [hv_den]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hd2) hF
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hv3) hv4) hd_ne
      · dsimp only [T₂BaseInvDen, mk5]; simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add,
          evalRat5B_pow]
        have h1 : T₂BaseVec 1 = εBaseA6 * β₀BaseA6 := rfl
        have h2 : T₂BaseVec 2 = εBaseA6 := rfl
        have h0 : T₂BaseVec 0 = α₀BaseA6 := rfl
        rw [h0, h1, h2, hv_den]
        exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hd2) hF)
    (fun i ↦ by
      fin_cases i
      · simp [T₂BaseDen, T₂BaseInvVec]
      · simp [T₂BaseDen, T₂BaseInvVec]
      · simp [T₂BaseDen, T₂BaseInvVec]
      · dsimp only [T₂BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        have h1 : T₂BaseInvVec 1 = β₀BaseA6 / εBaseA6 := rfl
        rw [h1, hw_sum]
        exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero hβ hε))
          (div_ne_zero (mul_ne_zero hP1 hN3) (mul_ne_zero hP hD))
      · dsimp only [T₂BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        have hw3 : T₂BaseInvVec 3 ≠ 0 := div_ne_zero hN3 (mul_ne_zero hP hD)
        have hw4 : T₂BaseInvVec 4 ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hF) hP1) hD
        have h0 : T₂BaseInvVec 0 = α₀BaseA6 := rfl
        have h1 : T₂BaseInvVec 1 = β₀BaseA6 / εBaseA6 := rfl
        rw [h0, h1, hw_num]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hw3) hw4)
          (div_ne_zero hN3
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hα)) hF) hG)))
    (fun i ↦ by
      fin_cases i
      · simp [T₂BaseInvNum, T₂BaseInvDen, T₂BaseVec, gen0_baseA6]
      · simp [T₂BaseInvNum, T₂BaseInvDen, T₂BaseVec, gen1_baseA6]; field_simp [hε]
      · simp [T₂BaseInvNum, T₂BaseInvDen, T₂BaseVec, gen2_baseA6]
      · dsimp only [T₂BaseInvNum, T₂BaseInvDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 *
              ((εBaseA6 * β₀BaseA6) ^ 2 * T₂BaseVec 3 + εBaseA6 ^ 2) +
            (εBaseA6 * β₀BaseA6) ^ 2 * (T₂BaseVec 3 + 1) =
          F₀₀BaseA6 * (α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 *
            (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 +
              (εBaseA6 * β₀BaseA6) ^ 2))
        rw [hv_den, hv_prod]; dsimp only [T₂BaseVec, mk5_3]
        field_simp [hα, hβ, hε, hF, hd1, hd2]; ring
      · dsimp only [T₂BaseInvNum, T₂BaseInvDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change (εBaseA6 * β₀BaseA6) ^ 2 * T₂BaseVec 3 *
            (α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 + 1) =
          G₀₀BaseA6 * (εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * T₂BaseVec 3 * T₂BaseVec 4 +
            (εBaseA6 * β₀BaseA6) ^ 2)
        rw [hv_add, hv_den]; dsimp only [T₂BaseVec, mk5_3]
        field_simp [hα, hβ, hε, hF, hd1, hd2])
    (fun i ↦ by
      fin_cases i
      · simp [T₂BaseNum, T₂BaseDen, T₂BaseInvVec, gen0_baseA6]
      · simp [T₂BaseNum, T₂BaseDen, T₂BaseInvVec, gen1_baseA6]; field_simp [hε]
      · simp [T₂BaseNum, T₂BaseDen, T₂BaseInvVec, gen2_baseA6]
      · dsimp only [T₂BaseNum, T₂BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change T₂BaseInvVec 4 *
            ((β₀BaseA6 / εBaseA6) ^ 2 * T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1) =
          F₀₀BaseA6 * ((β₀BaseA6 / εBaseA6) ^ 2 * (T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1))
        rw [hw_num, hw_sum]; dsimp only [T₂BaseInvVec, mk5_4]
        set N3 := α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 *
          (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) + β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)
        set D0 := εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2
        have hD0 : D0 ≠ 0 := hD
        rw [div_pow]; field_simp [hα, hβ, hε, hF, hG, hD0]
      · dsimp only [T₂BaseNum, T₂BaseDen, mk5]
        simp only [evalRat5B_mul, evalRat5B_X, evalRat5B_add, evalRat5B_one, evalRat5B_pow]
        change (β₀BaseA6 / εBaseA6) ^ 2 * (T₂BaseInvVec 4 + 1) *
            (T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1) =
          G₀₀BaseA6 * (α₀BaseA6 ^ 2 * T₂BaseInvVec 3 * T₂BaseInvVec 4 *
            ((β₀BaseA6 / εBaseA6) ^ 2 * T₂BaseInvVec 3 + T₂BaseInvVec 4 + 1))
        rw [hw4_add, hw_sum, hw_num]; dsimp only [T₂BaseInvVec, mk5_3, mk5_4]
        set N3 := α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 *
          (β₀BaseA6 ^ 2 * F₀₀BaseA6 + εBaseA6 ^ 2) + β₀BaseA6 ^ 2 * (F₀₀BaseA6 + 1)
        set D0 := εBaseA6 ^ 2 * α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + β₀BaseA6 ^ 2
        have hD0 : D0 ≠ 0 := hD
        rw [div_pow]; field_simp [hα, hβ, hε, hF, hG, hD0])

theorem fixesC_T₂BaseA6 : FixesC T₂BaseA6 := by unfold T₂BaseA6; exact mkEquivBaseA6_fixesC

@[simp] theorem T₂BaseA6_const (z : ℂ) : T₂BaseA6 (const 5 z) = const 5 z :=
  fixesC_T₂BaseA6.apply z

@[simp] theorem T₂BaseA6_α₀ : T₂BaseA6 α₀BaseA6 = α₀BaseA6 := by
  conv_lhs => rw [α₀BaseA6_def]
  unfold T₂BaseA6; rw [mkEquivBaseA6_apply_gen 0]; rfl

@[simp] theorem T₂BaseA6_β₀ : T₂BaseA6 β₀BaseA6 = εBaseA6 * β₀BaseA6 := by
  conv_lhs => rw [β₀BaseA6_def]
  unfold T₂BaseA6; rw [mkEquivBaseA6_apply_gen 1]; rfl

@[simp] theorem T₂BaseA6_ε : T₂BaseA6 εBaseA6 = εBaseA6 := by
  conv_lhs => rw [εBaseA6_def]
  unfold T₂BaseA6; rw [mkEquivBaseA6_apply_gen 2]; rfl

@[simp] theorem T₂BaseA6_F₀₀ :
    T₂BaseA6 F₀₀BaseA6 =
      G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1) /
        (β₀BaseA6 ^ 2 * (F₀₀BaseA6 + G₀₀BaseA6 + 1)) := by
  conv_lhs => rw [F₀₀BaseA6_def]
  unfold T₂BaseA6; rw [mkEquivBaseA6_apply_gen 3]; rfl

@[simp] theorem T₂BaseA6_G₀₀ :
    T₂BaseA6 G₀₀BaseA6 =
      β₀BaseA6 ^ 2 * (G₀₀BaseA6 + 1) * (F₀₀BaseA6 + G₀₀BaseA6 + 1) /
        (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 * (β₀BaseA6 ^ 2 * F₀₀BaseA6 + G₀₀BaseA6 + 1)) := by
  conv_lhs => rw [G₀₀BaseA6_def]
  unfold T₂BaseA6; rw [mkEquivBaseA6_apply_gen 4]; rfl

private lemma base_semiconj_of_gens (T_ext : ExtRatFuncA6 ≃+* ExtRatFuncA6)
    (T_base : BaseRatFuncA6 ≃+* BaseRatFuncA6)
    (hc : FixesC T_ext) (hTc : FixesC T_base)
    (hx : ∀ i : Fin 5, T_ext (baseToExtA6 (gen i)) = baseToExtA6 (T_base (gen i))) :
    ∀ x : BaseRatFuncA6, T_ext (baseToExtA6 x) = baseToExtA6 (T_base x) :=
  DFunLike.congr_fun (ratFunc_ringHom_ext
    (g := T_ext.toRingHom.comp baseToExtA6)
    (h := baseToExtA6.comp T_base.toRingHom)
    (fun z ↦ by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        baseToExtA6_const, hc.apply, hTc.apply]) hx)

/-- `T₁ExtA6` lifts `T₁BaseA6` along `baseToExtA6`. -/
theorem T₁BaseA6_semiconj (x : BaseRatFuncA6) :
    T₁ExtA6 (baseToExtA6 x) = baseToExtA6 (T₁BaseA6 x) := by
  refine base_semiconj_of_gens T₁ExtA6 T₁BaseA6 fixesC_T₁ExtA6 fixesC_T₁BaseA6 ?_ x
  have ha := a₀HalfA6_ne_zero; have hq := qQuarterA6_ne_zero; have hb := bHalfA6_ne_zero
  have hf₀ := f₀ExtA6_ne_zero; have hf₁ := f₁ExtA6_ne_zero
  have hf₀1 : f₀ExtA6 + 1 ≠ 0 := by
    have heq : algebraMap (PolyRing 5) ExtRatFuncA6 (MvPolynomial.X 3 + 1) = f₀ExtA6 + 1 := by
      simp only [map_add, map_one, ← gen_def, ← f₀ExtA6_def]
    rw [← heq]
    exact rat_ne_zero_of_eval (mk5 0 0 0 0 0) (by simp)
  intro i; fin_cases i
  · change T₁ExtA6 (baseToExtA6 (gen 0)) = baseToExtA6 (T₁BaseA6 (gen 0))
    rw [← α₀BaseA6_def, baseToExtA6_α₀, T₁BaseA6_α₀, map_mul, baseToExtA6_ε, baseToExtA6_α₀,
      T₁ExtA6_αA6]
  · change T₁ExtA6 (baseToExtA6 (gen 1)) = baseToExtA6 (T₁BaseA6 (gen 1))
    rw [← β₀BaseA6_def, baseToExtA6_β₀, T₁BaseA6_β₀, baseToExtA6_β₀, T₁ExtA6_βA6]
  · change T₁ExtA6 (baseToExtA6 (gen 2)) = baseToExtA6 (T₁BaseA6 (gen 2))
    rw [← εBaseA6_def, baseToExtA6_ε, T₁BaseA6_ε, baseToExtA6_ε, T₁ExtA6_εA6]
  · change T₁ExtA6 (baseToExtA6 (gen 3)) = baseToExtA6 (T₁BaseA6 (gen 3))
    rw [← F₀₀BaseA6_def, baseToExtA6_F₀₀, T₁BaseA6_F₀₀, FA6_def, T₁ExtA6_f₀]
    simp only [map_div₀, map_mul, map_add, map_pow, map_one, baseToExtA6_ε, baseToExtA6_α₀,
      baseToExtA6_β₀, baseToExtA6_F₀₀, baseToExtA6_G₀₀]
    rw [εA6_def, αA6_def, βA6_def, FA6_def, GA6_def]
    field_simp [ha, hq, hb, hf₀, hf₁, hf₀1]
  · change T₁ExtA6 (baseToExtA6 (gen 4)) = baseToExtA6 (T₁BaseA6 (gen 4))
    rw [← G₀₀BaseA6_def, baseToExtA6_G₀₀, T₁BaseA6_G₀₀, GA6_def, T₁ExtA6_f₁]
    simp only [map_div₀, map_mul, map_add, map_pow, map_one, baseToExtA6_ε, baseToExtA6_α₀,
      baseToExtA6_β₀, baseToExtA6_F₀₀, baseToExtA6_G₀₀]
    rw [εA6_def, αA6_def, βA6_def, FA6_def, GA6_def]
    field_simp [ha, hq, hb, hf₀, hf₁]

/-- `T₂ExtA6` lifts `T₂BaseA6` along `baseToExtA6`. -/
theorem T₂BaseA6_semiconj (x : BaseRatFuncA6) :
    T₂ExtA6 (baseToExtA6 x) = baseToExtA6 (T₂BaseA6 x) := by
  refine base_semiconj_of_gens T₂ExtA6 T₂BaseA6 fixesC_T₂ExtA6 fixesC_T₂BaseA6 ?_ x
  have ha := a₀HalfA6_ne_zero; have hq := qQuarterA6_ne_zero; have hb := bHalfA6_ne_zero
  have hf₀ := f₀ExtA6_ne_zero; have hf₁ := f₁ExtA6_ne_zero
  have hd2 : a₀HalfA6 ^ 2 * f₀ExtA6 + f₁ExtA6 + 1 ≠ 0 := by
    have heq :
        algebraMap (PolyRing 5) ExtRatFuncA6
            (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 4 + 1) =
          a₀HalfA6 ^ 2 * f₀ExtA6 + f₁ExtA6 + 1 := by
      simp only [map_add, map_mul, map_pow, map_one, ← gen_def, ← a₀HalfA6_def,
        ← f₀ExtA6_def, ← f₁ExtA6_def]
    rw [← heq]
    exact rat_ne_zero_of_eval (mk5 0 0 0 0 0) (by simp)
  intro i; fin_cases i
  · change T₂ExtA6 (baseToExtA6 (gen 0)) = baseToExtA6 (T₂BaseA6 (gen 0))
    rw [← α₀BaseA6_def, baseToExtA6_α₀, T₂BaseA6_α₀, baseToExtA6_α₀, T₂ExtA6_αA6]
  · change T₂ExtA6 (baseToExtA6 (gen 1)) = baseToExtA6 (T₂BaseA6 (gen 1))
    rw [← β₀BaseA6_def, baseToExtA6_β₀, T₂BaseA6_β₀, map_mul, baseToExtA6_ε, baseToExtA6_β₀,
      T₂ExtA6_βA6]
  · change T₂ExtA6 (baseToExtA6 (gen 2)) = baseToExtA6 (T₂BaseA6 (gen 2))
    rw [← εBaseA6_def, baseToExtA6_ε, T₂BaseA6_ε, baseToExtA6_ε, T₂ExtA6_εA6]
  · change T₂ExtA6 (baseToExtA6 (gen 3)) = baseToExtA6 (T₂BaseA6 (gen 3))
    rw [← F₀₀BaseA6_def, baseToExtA6_F₀₀, T₂BaseA6_F₀₀, FA6_def, T₂ExtA6_f₀]
    simp only [map_div₀, map_mul, map_add, map_pow, map_one, baseToExtA6_β₀,
      baseToExtA6_F₀₀, baseToExtA6_G₀₀]
    rw [βA6_def, FA6_def, GA6_def]
  · change T₂ExtA6 (baseToExtA6 (gen 4)) = baseToExtA6 (T₂BaseA6 (gen 4))
    rw [← G₀₀BaseA6_def, baseToExtA6_G₀₀, T₂BaseA6_G₀₀, GA6_def, T₂ExtA6_f₁]
    simp only [map_div₀, map_mul, map_add, map_pow, map_one, baseToExtA6_α₀, baseToExtA6_β₀,
      baseToExtA6_F₀₀, baseToExtA6_G₀₀]
    rw [αA6_def, βA6_def, FA6_def, GA6_def]
    field_simp [ha, hq, hb, hf₀, hf₁, hd2]

/-- Commutativity of the base translations: `T₁BaseA6 ∘ T₂BaseA6 = T₂BaseA6 ∘ T₁BaseA6`. -/
theorem T₁BaseA6_comm_T₂BaseA6 : compAut T₁BaseA6 T₂BaseA6 = compAut T₂BaseA6 T₁BaseA6 := by
  ext x
  apply baseToExtA6_injective
  simp only [compAut_apply, ← T₁BaseA6_semiconj, ← T₂BaseA6_semiconj]
  simpa only [compAut_apply] using DFunLike.congr_fun T₁ExtA6_comm_T₂ExtA6 (baseToExtA6 x)

end BaseTranslations

section BaseGridAndLemma21i

/-- Base-field lattice variable $F_{l,m} = T_1^l T_2^m(F_{0,0}) \in K(F_{0,0}, G_{0,0})$. -/
def FA6Base_grid (l m : ℤ) : BaseRatFuncA6 :=
  zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m F₀₀BaseA6)

/-- Unfolding lemma for `FA6Base_grid`. -/
theorem FA6Base_grid_def (l m : ℤ) :
    FA6Base_grid l m = zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m F₀₀BaseA6) := by rfl

/-- Base-field lattice variable $G_{l,m} = T_1^l T_2^m(G_{0,0}) \in K(F_{0,0}, G_{0,0})$. -/
def GA6Base_grid (l m : ℤ) : BaseRatFuncA6 :=
  zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m G₀₀BaseA6)

/-- Unfolding lemma for `GA6Base_grid`. -/
theorem GA6Base_grid_def (l m : ℤ) :
    GA6Base_grid l m = zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m G₀₀BaseA6) := by rfl

/-- Base-field lattice variable $H_{l,m} = T_1^l T_2^m(H_{0,0}) \in K(F_{0,0}, G_{0,0})$. -/
def HA6Base_grid (l m : ℤ) : BaseRatFuncA6 :=
  zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m H₀₀BaseA6)

/-- Unfolding lemma for `HA6Base_grid`. -/
theorem HA6Base_grid_def (l m : ℤ) :
    HA6Base_grid l m = zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m H₀₀BaseA6) := by rfl

@[simp] theorem FA6Base_grid_zero : FA6Base_grid 0 0 = F₀₀BaseA6 := by
  rw [FA6Base_grid_def, zpowAut_zero, zpowAut_zero]; rfl

@[simp] theorem GA6Base_grid_zero : GA6Base_grid 0 0 = G₀₀BaseA6 := by
  rw [GA6Base_grid_def, zpowAut_zero, zpowAut_zero]; rfl

@[simp] theorem HA6Base_grid_zero : HA6Base_grid 0 0 = H₀₀BaseA6 := by
  rw [HA6Base_grid_def, zpowAut_zero, zpowAut_zero]; rfl

/-- Path-order independence on `BaseRatFuncA6`: $T_1^l T_2^m = T_2^m T_1^l$ on
$(F_{0,0}, G_{0,0}, H_{0,0})$. -/
theorem lemma_dPtranscendents_i_commutativity_base (l m : ℤ) :
    zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m F₀₀BaseA6) =
        zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l F₀₀BaseA6) ∧
      zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m G₀₀BaseA6) =
        zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l G₀₀BaseA6) ∧
      zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m H₀₀BaseA6) =
        zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l H₀₀BaseA6) :=
  ⟨by
      simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA6_comm_T₂BaseA6 l m) F₀₀BaseA6,
    by
      simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA6_comm_T₂BaseA6 l m) G₀₀BaseA6,
    by
      simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁BaseA6_comm_T₂BaseA6 l m) H₀₀BaseA6⟩

private lemma zpowAut_semiconj {n : ℕ}
    {Te Tb : RatFunc n ≃+* RatFunc n} {ι : RatFunc n →+* RatFunc n}
    (hsemi : ∀ x : RatFunc n, Te (ι x) = ι (Tb x)) (k : ℤ) (x : RatFunc n) :
    zpowAut Te k (ι x) = ι (zpowAut Tb k x) := by
  have hsemi_symm : ∀ y : RatFunc n, Te.symm (ι y) = ι (Tb.symm y) := fun y ↦ by
    apply Te.injective
    rw [Te.apply_symm_apply, hsemi, Tb.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpowAut_add_one, zpowAut_add_one, compAut_apply, compAut_apply, ih, hsemi]
  | pred m ih =>
    rw [zpowAut_sub_one, zpowAut_sub_one, compAut_apply, compAut_apply, ih, hsemi_symm]

theorem baseToExtA6_FA6Base_grid (l m : ℤ) :
    baseToExtA6 (FA6Base_grid l m) = FA6_grid l m := by
  rw [FA6Base_grid_def, FA6_grid_def, ← zpowAut_semiconj T₁BaseA6_semiconj,
    ← zpowAut_semiconj T₂BaseA6_semiconj, baseToExtA6_F₀₀]

theorem baseToExtA6_GA6Base_grid (l m : ℤ) :
    baseToExtA6 (GA6Base_grid l m) = GA6_grid l m := by
  rw [GA6Base_grid_def, GA6_grid_def, ← zpowAut_semiconj T₁BaseA6_semiconj,
    ← zpowAut_semiconj T₂BaseA6_semiconj, baseToExtA6_G₀₀]

theorem baseToExtA6_HA6Base_grid (l m : ℤ) :
    baseToExtA6 (HA6Base_grid l m) = HA6_grid l m := by
  rw [HA6Base_grid_def, HA6_grid_def, ← zpowAut_semiconj T₁BaseA6_semiconj,
    ← zpowAut_semiconj T₂BaseA6_semiconj, baseToExtA6_H₀₀]

/-- The base-field rational function grid `(FA6Base_grid, GA6Base_grid, HA6Base_grid)` satisfies
`IsA6TranscendentSystem εBaseA6 α₀BaseA6 β₀BaseA6`. -/
theorem isA6TranscendentSystem_baseA6 :
    IsA6TranscendentSystem εBaseA6 α₀BaseA6 β₀BaseA6
      FA6Base_grid GA6Base_grid HA6Base_grid where
  sysL := by
    rw [isA6SystemL_iff]; intro l m; dsimp only
    have hs := (isA6SystemL_iff εA6 αA6 βA6 FA6_grid GA6_grid).mp
      isA6TranscendentSystem_extA6.sysL l m
    dsimp only at hs
    constructor
    · apply baseToExtA6_injective
      simpa only [map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one, baseToExtA6_ε,
        baseToExtA6_α₀, baseToExtA6_FA6Base_grid, baseToExtA6_GA6Base_grid] using hs.1
    · apply baseToExtA6_injective
      simpa only [map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one, baseToExtA6_ε,
        baseToExtA6_α₀, baseToExtA6_β₀, baseToExtA6_FA6Base_grid,
        baseToExtA6_GA6Base_grid] using hs.2
  sysM := by
    rw [isA6SystemM_iff]; intro l m; dsimp only
    have hs := (isA6SystemM_iff εA6 αA6 βA6 GA6_grid HA6_grid).mp
      isA6TranscendentSystem_extA6.sysM l m
    dsimp only at hs
    constructor
    · apply baseToExtA6_injective
      simpa only [map_mul, map_div₀, map_add, map_pow, map_zpow₀, baseToExtA6_ε,
        baseToExtA6_α₀, baseToExtA6_β₀, baseToExtA6_GA6Base_grid,
        baseToExtA6_HA6Base_grid] using hs.1
    · apply baseToExtA6_injective
      simpa only [map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one, baseToExtA6_ε,
        baseToExtA6_α₀, baseToExtA6_GA6Base_grid, baseToExtA6_HA6Base_grid] using hs.2
  relH l m := by
    apply baseToExtA6_injective
    simpa only [map_div₀, map_mul, map_one, baseToExtA6_FA6Base_grid, baseToExtA6_GA6Base_grid,
      baseToExtA6_HA6Base_grid] using isA6TranscendentSystem_extA6.relH l m

/-- The lattice shift automorphism $T_1^l T_2^m$ on `BaseRatFuncA6`. -/
def shiftBaseA6 (l m : ℤ) : BaseRatFuncA6 ≃+* BaseRatFuncA6 :=
  compAut (zpowAut T₁BaseA6 l) (zpowAut T₂BaseA6 m)

/-- Unfolding lemma for `shiftBaseA6`. -/
theorem shiftBaseA6_def (l m : ℤ) :
    shiftBaseA6 l m = compAut (zpowAut T₁BaseA6 l) (zpowAut T₂BaseA6 m) := by rfl

/-- Evaluation lemma for `shiftBaseA6`. -/
@[simp] theorem shiftBaseA6_apply (l m : ℤ) (x : BaseRatFuncA6) :
    shiftBaseA6 l m x = zpowAut T₁BaseA6 l (zpowAut T₂BaseA6 m x) := by
  rw [shiftBaseA6_def, compAut_apply]

private lemma shiftBaseA6_α₀ (l m : ℤ) :
    shiftBaseA6 l m α₀BaseA6 = εBaseA6 ^ l * α₀BaseA6 := by
  rw [shiftBaseA6_apply, zpowAut_fixed T₂BaseA6_α₀]
  exact zpowAut_linear_step εBaseA6_ne_zero T₁BaseA6_ε T₁BaseA6_α₀ l

private lemma shiftBaseA6_β₀ (l m : ℤ) :
    shiftBaseA6 l m β₀BaseA6 = εBaseA6 ^ m * β₀BaseA6 := by
  rw [shiftBaseA6_apply, zpowAut_linear_step εBaseA6_ne_zero T₂BaseA6_ε T₂BaseA6_β₀ m,
    map_mul, map_zpow₀, zpowAut_fixed T₁BaseA6_ε, zpowAut_fixed T₁BaseA6_β₀]

theorem FA6Base_grid_ne_zero (l m : ℤ) : FA6Base_grid l m ≠ 0 := by
  rw [FA6Base_grid_def, ← shiftBaseA6_apply]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr F₀₀BaseA6_ne_zero

theorem GA6Base_grid_ne_zero (l m : ℤ) : GA6Base_grid l m ≠ 0 := by
  rw [GA6Base_grid_def, ← shiftBaseA6_apply]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr G₀₀BaseA6_ne_zero

theorem HA6Base_grid_ne_zero (l m : ℤ) : HA6Base_grid l m ≠ 0 := by
  rw [HA6Base_grid_def, ← shiftBaseA6_apply]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr H₀₀BaseA6_ne_zero

theorem FA6Base_grid_add_one_ne_zero (l m : ℤ) : FA6Base_grid l m + 1 ≠ 0 := by
  have heq : shiftBaseA6 l m (F₀₀BaseA6 + 1) = FA6Base_grid l m + 1 := by
    rw [map_add, map_one, shiftBaseA6_apply, FA6Base_grid_def]
  rw [← heq]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr base_F_add_one_ne_zero

theorem GA6Base_grid_add_one_ne_zero (l m : ℤ) : GA6Base_grid l m + 1 ≠ 0 := by
  have heq : shiftBaseA6 l m (G₀₀BaseA6 + 1) = GA6Base_grid l m + 1 := by
    rw [map_add, map_one, shiftBaseA6_apply, GA6Base_grid_def]
  rw [← heq]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr base_G_add_one_ne_zero

theorem HA6Base_grid_add_α_sq_ne_zero (l m : ℤ) :
    HA6Base_grid l m + (εBaseA6 ^ l * α₀BaseA6) ^ 2 ≠ 0 := by
  have h0 : H₀₀BaseA6 + α₀BaseA6 ^ 2 ≠ 0 := by
    have hmul : H₀₀BaseA6 + α₀BaseA6 ^ 2 =
        (α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6 + 1) / (F₀₀BaseA6 * G₀₀BaseA6) := by
      rw [H₀₀BaseA6_def]; field_simp [F₀₀BaseA6_ne_zero, G₀₀BaseA6_ne_zero]; ring
    rw [hmul]
    exact div_ne_zero base_αFG_add_one_ne_zero
      (mul_ne_zero F₀₀BaseA6_ne_zero G₀₀BaseA6_ne_zero)
  have heq : shiftBaseA6 l m (H₀₀BaseA6 + α₀BaseA6 ^ 2) =
      HA6Base_grid l m + (εBaseA6 ^ l * α₀BaseA6) ^ 2 := by
    rw [map_add, map_pow, shiftBaseA6_α₀, shiftBaseA6_apply, HA6Base_grid_def]
  rw [← heq]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr h0

theorem HA6Base_grid_β_mul_add_α_sq_ne_zero (l m : ℤ) :
    (εBaseA6 ^ m * β₀BaseA6) ^ 2 * HA6Base_grid l m +
      (εBaseA6 ^ l * α₀BaseA6) ^ 2 ≠ 0 := by
  have h0 : β₀BaseA6 ^ 2 * H₀₀BaseA6 + α₀BaseA6 ^ 2 ≠ 0 := by
    have hmul : β₀BaseA6 ^ 2 * H₀₀BaseA6 + α₀BaseA6 ^ 2 =
        (β₀BaseA6 ^ 2 + α₀BaseA6 ^ 2 * F₀₀BaseA6 * G₀₀BaseA6) /
          (F₀₀BaseA6 * G₀₀BaseA6) := by
      rw [H₀₀BaseA6_def]; field_simp [F₀₀BaseA6_ne_zero, G₀₀BaseA6_ne_zero]
    rw [hmul]
    exact div_ne_zero base_βH_add_α_num_ne_zero
      (mul_ne_zero F₀₀BaseA6_ne_zero G₀₀BaseA6_ne_zero)
  have heq : shiftBaseA6 l m (β₀BaseA6 ^ 2 * H₀₀BaseA6 + α₀BaseA6 ^ 2) =
      (εBaseA6 ^ m * β₀BaseA6) ^ 2 * HA6Base_grid l m +
        (εBaseA6 ^ l * α₀BaseA6) ^ 2 := by
    rw [map_add, map_mul, map_pow, map_pow, shiftBaseA6_β₀, shiftBaseA6_α₀,
      shiftBaseA6_apply, HA6Base_grid_def]
  rw [← heq]
  exact (RingEquiv.map_ne_zero_iff (shiftBaseA6 l m)).mpr h0

/-- **Lemma 2.1 (i)**: Over the base rational function field
$K(F_{0,0}, G_{0,0}) \cong \mathbb{C}(\alpha_0, \beta_0, \varepsilon, F_{0,0}, G_{0,0})$, there
exist unique nowhere-vanishing rational functions $(F_{l,m}, G_{l,m}, H_{l,m})$ with initial values
$(F_{0,0}, G_{0,0}, H_{0,0})$ satisfying `IsA6TranscendentSystem`, all seven generic pole-avoidance
conditions, and path-order independence ($T_1^l T_2^m = T_2^m T_1^l$). -/
theorem lemma_dPtranscendents_i :
    ∃ F G H : ℤ → ℤ → BaseRatFuncA6,
      F 0 0 = F₀₀BaseA6 ∧ G 0 0 = G₀₀BaseA6 ∧ H 0 0 = H₀₀BaseA6 ∧
      (∀ l m : ℤ, F l m ≠ 0 ∧ G l m ≠ 0 ∧ H l m ≠ 0 ∧
        F l m + 1 ≠ 0 ∧ G l m + 1 ≠ 0 ∧
        H l m + (εBaseA6 ^ l * α₀BaseA6) ^ 2 ≠ 0 ∧
        (εBaseA6 ^ m * β₀BaseA6) ^ 2 * H l m + (εBaseA6 ^ l * α₀BaseA6) ^ 2 ≠ 0) ∧
      IsA6TranscendentSystem εBaseA6 α₀BaseA6 β₀BaseA6 F G H ∧
      (∀ l m : ℤ,
        F l m = zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l F₀₀BaseA6) ∧
          G l m = zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l G₀₀BaseA6) ∧
          H l m = zpowAut T₂BaseA6 m (zpowAut T₁BaseA6 l H₀₀BaseA6)) ∧
      (∀ F' G' H' : ℤ → ℤ → BaseRatFuncA6,
        (∀ l m : ℤ, F' l m ≠ 0) → (∀ l m : ℤ, G' l m ≠ 0) →
        IsA6TranscendentSystem εBaseA6 α₀BaseA6 β₀BaseA6 F' G' H' →
        F' 0 0 = F₀₀BaseA6 → G' 0 0 = G₀₀BaseA6 →
        ∀ l m : ℤ, F' l m = F l m ∧ G' l m = G l m ∧ H' l m = H l m) := by
  refine ⟨FA6Base_grid, GA6Base_grid, HA6Base_grid,
    FA6Base_grid_zero, GA6Base_grid_zero, HA6Base_grid_zero,
    fun l m ↦ ⟨FA6Base_grid_ne_zero l m, GA6Base_grid_ne_zero l m, HA6Base_grid_ne_zero l m,
      FA6Base_grid_add_one_ne_zero l m, GA6Base_grid_add_one_ne_zero l m,
      HA6Base_grid_add_α_sq_ne_zero l m, HA6Base_grid_β_mul_add_α_sq_ne_zero l m⟩,
    isA6TranscendentSystem_baseA6,
    fun l m ↦ lemma_dPtranscendents_i_commutativity_base l m, ?_⟩
  intro F' G' H' hF' hG' hsys' hF'0 hG'0
  exact lemma_dPtranscendents_i_unique hF' hG' FA6Base_grid_ne_zero GA6Base_grid_ne_zero
    hsys' isA6TranscendentSystem_baseA6
    (hF'0.trans FA6Base_grid_zero.symm) (hG'0.trans GA6Base_grid_zero.symm)

/-- **Lemma 2.1 (i) across arbitrary field extensions**: Pushing `(FA6Base_grid, GA6Base_grid,
HA6Base_grid)` forward along any ring homomorphism `ι : BaseRatFuncA6 →+* L` into a field `L`
yields the unique generic solution to `IsA6TranscendentSystem (ι εBaseA6) (ι α₀BaseA6)
(ι β₀BaseA6)` with initial values `(ι F₀₀BaseA6, ι G₀₀BaseA6)`. -/
theorem lemma_dPtranscendents_i_extension {L : Type*} [Field L] (ι : BaseRatFuncA6 →+* L) :
    let F : ℤ → ℤ → L := fun l m ↦ ι (FA6Base_grid l m)
    let G : ℤ → ℤ → L := fun l m ↦ ι (GA6Base_grid l m)
    let H : ℤ → ℤ → L := fun l m ↦ ι (HA6Base_grid l m)
    F 0 0 = ι F₀₀BaseA6 ∧ G 0 0 = ι G₀₀BaseA6 ∧ H 0 0 = ι H₀₀BaseA6 ∧
      (∀ l m : ℤ, F l m ≠ 0 ∧ G l m ≠ 0 ∧ H l m ≠ 0 ∧
        F l m + 1 ≠ 0 ∧ G l m + 1 ≠ 0 ∧
        H l m + (ι εBaseA6 ^ l * ι α₀BaseA6) ^ 2 ≠ 0 ∧
        (ι εBaseA6 ^ m * ι β₀BaseA6) ^ 2 * H l m + (ι εBaseA6 ^ l * ι α₀BaseA6) ^ 2 ≠ 0) ∧
      IsA6TranscendentSystem (ι εBaseA6) (ι α₀BaseA6) (ι β₀BaseA6) F G H ∧
      (∀ F' G' H' : ℤ → ℤ → L,
        (∀ l m : ℤ, F' l m ≠ 0) → (∀ l m : ℤ, G' l m ≠ 0) →
        IsA6TranscendentSystem (ι εBaseA6) (ι α₀BaseA6) (ι β₀BaseA6) F' G' H' →
        F' 0 0 = ι F₀₀BaseA6 → G' 0 0 = ι G₀₀BaseA6 →
        ∀ l m : ℤ, F' l m = F l m ∧ G' l m = G l m ∧ H' l m = H l m) := by
  intro F G H
  have hF0 : F 0 0 = ι F₀₀BaseA6 := by dsimp [F]; rw [FA6Base_grid_zero]
  have hG0 : G 0 0 = ι G₀₀BaseA6 := by dsimp [G]; rw [GA6Base_grid_zero]
  have hH0 : H 0 0 = ι H₀₀BaseA6 := by dsimp [H]; rw [HA6Base_grid_zero]
  have hF : ∀ l m : ℤ, F l m ≠ 0 := fun l m ↦
    (map_ne_zero ι).mpr (FA6Base_grid_ne_zero l m)
  have hG : ∀ l m : ℤ, G l m ≠ 0 := fun l m ↦
    (map_ne_zero ι).mpr (GA6Base_grid_ne_zero l m)
  have hH : ∀ l m : ℤ, H l m ≠ 0 := fun l m ↦
    (map_ne_zero ι).mpr (HA6Base_grid_ne_zero l m)
  have hF1 : ∀ l m : ℤ, F l m + 1 ≠ 0 := fun l m ↦ by
    dsimp [F]; rw [← map_one ι, ← map_add ι]
    exact (map_ne_zero ι).mpr (FA6Base_grid_add_one_ne_zero l m)
  have hG1 : ∀ l m : ℤ, G l m + 1 ≠ 0 := fun l m ↦ by
    dsimp [G]; rw [← map_one ι, ← map_add ι]
    exact (map_ne_zero ι).mpr (GA6Base_grid_add_one_ne_zero l m)
  have hHα : ∀ l m : ℤ, H l m + (ι εBaseA6 ^ l * ι α₀BaseA6) ^ 2 ≠ 0 := fun l m ↦ by
    dsimp [H]
    rw [← map_zpow₀ ι, ← map_mul ι, ← map_pow ι, ← map_add ι]
    exact (map_ne_zero ι).mpr (HA6Base_grid_add_α_sq_ne_zero l m)
  have hHβα : ∀ l m : ℤ,
      (ι εBaseA6 ^ m * ι β₀BaseA6) ^ 2 * H l m + (ι εBaseA6 ^ l * ι α₀BaseA6) ^ 2 ≠ 0 :=
    fun l m ↦ by
      dsimp [H]
      rw [← map_zpow₀ ι, ← map_zpow₀ ι, ← map_mul ι, ← map_mul ι, ← map_pow ι, ← map_pow ι,
        ← map_mul ι, ← map_add ι]
      exact (map_ne_zero ι).mpr (HA6Base_grid_β_mul_add_α_sq_ne_zero l m)
  have hsys : IsA6TranscendentSystem (ι εBaseA6) (ι α₀BaseA6) (ι β₀BaseA6) F G H :=
    { sysL := by
        rw [isA6SystemL_iff]; intro l m; dsimp only
        have hs := (isA6SystemL_iff εBaseA6 α₀BaseA6 β₀BaseA6 FA6Base_grid GA6Base_grid).mp
          isA6TranscendentSystem_baseA6.sysL l m
        dsimp only at hs
        constructor
        · have h := congrArg ι hs.1
          simpa only [F, G, map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one] using h
        · have h := congrArg ι hs.2
          simpa only [F, G, map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one] using h
      sysM := by
        rw [isA6SystemM_iff]; intro l m; dsimp only
        have hs := (isA6SystemM_iff εBaseA6 α₀BaseA6 β₀BaseA6 GA6Base_grid HA6Base_grid).mp
          isA6TranscendentSystem_baseA6.sysM l m
        dsimp only at hs
        constructor
        · have h := congrArg ι hs.1
          simpa only [G, H, map_mul, map_div₀, map_add, map_pow, map_zpow₀] using h
        · have h := congrArg ι hs.2
          simpa only [G, H, map_mul, map_div₀, map_add, map_pow, map_zpow₀, map_one] using h
      relH := fun l m ↦ by
        have h := congrArg ι (isA6TranscendentSystem_baseA6.relH l m)
        simpa only [F, G, H, map_div₀, map_mul, map_one] using h }
  refine ⟨hF0, hG0, hH0, fun l m ↦ ⟨hF l m, hG l m, hH l m, hF1 l m, hG1 l m, hHα l m, hHβα l m⟩,
    hsys, ?_⟩
  intro F' G' H' hF' hG' hsys' hF'0 hG'0
  exact lemma_dPtranscendents_i_unique hF' hG' hF hG hsys' hsys
    (hF'0.trans hF0.symm) (hG'0.trans hG0.symm)

/-- Instantiation of `lemma_dPtranscendents_i_extension` along `baseToExtA6`:
`(FA6_grid, GA6_grid, HA6_grid)` over `ExtRatFuncA6` avoids all seven generic poles and is the
unique solution to `IsA6TranscendentSystem εA6 αA6 βA6` matching `(FA6, GA6)` at `(0, 0)`. -/
theorem lemma_dPtranscendents_i_extA6 :
    (∀ l m : ℤ, FA6_grid l m ≠ 0 ∧ GA6_grid l m ≠ 0 ∧ HA6_grid l m ≠ 0 ∧
      FA6_grid l m + 1 ≠ 0 ∧ GA6_grid l m + 1 ≠ 0 ∧
      HA6_grid l m + (εA6 ^ l * αA6) ^ 2 ≠ 0 ∧
      (εA6 ^ m * βA6) ^ 2 * HA6_grid l m + (εA6 ^ l * αA6) ^ 2 ≠ 0) ∧
    (∀ F' G' H' : ℤ → ℤ → ExtRatFuncA6,
      (∀ l m : ℤ, F' l m ≠ 0) → (∀ l m : ℤ, G' l m ≠ 0) →
      IsA6TranscendentSystem εA6 αA6 βA6 F' G' H' →
      F' 0 0 = FA6 → G' 0 0 = GA6 →
      ∀ l m : ℤ, F' l m = FA6_grid l m ∧ G' l m = GA6_grid l m ∧ H' l m = HA6_grid l m) := by
  have hext := lemma_dPtranscendents_i_extension baseToExtA6
  simp only [baseToExtA6_ε, baseToExtA6_α₀, baseToExtA6_β₀, baseToExtA6_F₀₀, baseToExtA6_G₀₀,
    baseToExtA6_FA6Base_grid, baseToExtA6_GA6Base_grid, baseToExtA6_HA6Base_grid] at hext
  exact ⟨hext.2.2.2.1, hext.2.2.2.2.2⟩

end BaseGridAndLemma21i

end Papers.arxiv_2503_06013

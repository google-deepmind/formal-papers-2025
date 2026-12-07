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
public import Papers.arxiv_2503_06013.WeylGroupA5
public import Papers.arxiv_2503_06013.WeylRelationsA5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square-Root Extended Translations and $A_5^{(1)}$-Type Discrete Painlevé Solutions

This module formalizes the square-root extended rational function field
$\mathbb{C}(a_0, a_1, c, q^{1/2}, f_0, f_1)$, the lifted commuting translations $T_1$ and $T_2$,
the proof of path-order independence for Lemma 2.1 (ii), and
the discovery derivation of Theorem 2.2 (ii) from Section 3.2
(`\label{subsection:proof_A5}`, Equations (3.30a)–(3.33b)) of Nobutaka Nakazono's paper
(`arXiv:2503.06013v4`). All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `ExtRatFuncA5`, `a₀ExtA5`, `a₁ExtA5`, `cExtA5`, `qHalfExtA5`, `f₀ExtA5`, `f₁ExtA5`,
  `a₀ExtA5_def`, `a₁ExtA5_def`, `cExtA5_def`, `qHalfExtA5_def`, `f₀ExtA5_def`, `f₁ExtA5_def`,
  `a₀ExtA5_ne_zero`, `a₁ExtA5_ne_zero`, `cExtA5_ne_zero`, `qHalfExtA5_ne_zero`,
  `f₀ExtA5_ne_zero`, `f₁ExtA5_ne_zero`: the square-root extended rational function field
  $\mathbb{C}(a_0, a_1, c, q^{1/2}, f_0, f_1)$.
- `expQHalfA5`, `expQHalfA5_def`, `expQHalfA5_pos`, `sqQHomA5`, `sqQHomA5_def`, `sqQHomA5_c`,
  `sqQHomA5_gen`, `sqQHomA5_a₀`, `sqQHomA5_a₁`, `sqQHomA5_c'`, `sqQHomA5_q`, `sqQHomA5_f₀`,
  `sqQHomA5_f₁`: injective field embedding
  $\mathbb{C}(a_0, a_1, c, q, f_0, f_1) \hookrightarrow$
  $\mathbb{C}(a_0, a_1, c, q^{1/2}, f_0, f_1)$ sending $q \mapsto (q^{1/2})^2$.
- `T₁ExtA5`, `T₂ExtA5`, `fixesC_T₁ExtA5`, `fixesC_T₂ExtA5`, `T₁ExtA5_const`, `T₂ExtA5_const`,
  `T₁ExtA5_semiconj`, `T₂ExtA5_semiconj`, `T₁ExtA5_qHalf`, `T₂ExtA5_qHalf`,
  `T₁ExtA5_comm_T₂ExtA5`: lifted commuting translations on `ExtRatFuncA5`.
- `αA5`, `βA5`, `γA5`, `εA5`, `uA5`, `FA5`, `GA5`, `HA5`, `αA5_def`, `βA5_def`, `γA5_def`,
  `εA5_def`, `uA5_def`, `FA5_def`, `GA5_def`, `HA5_def`: Painlevé parameters and variables
  (Equations (3.30a)–(3.30b)).
- `base_A5_u_formula`, `base_A5_FGH`, `base_A5_systemL`, `base_A5_systemM`, `base_A5_dKdV`: base
  relations at $(l, m) = (0, 0)$ (Equations (3.32a)–(3.32d)).
- `αA5_grid`, `βA5_grid`, `uA5_grid`, `FA5_grid`, `GA5_grid`, `HA5_grid`, `αA5_grid_def`,
  `βA5_grid_def`, `uA5_grid_def`, `FA5_grid_def`, `GA5_grid_def`, `HA5_grid_def`,
  `αA5_grid_eq`, `βA5_grid_eq`, `uA5_grid_formula`, `isA5TranscendentSystem_grid`,
  `isAutonomousDKdV_uA5_grid`, `lemma_dPtranscendents_ii_commutativity`: lattice-wide
  $A_5^{(1)}$ discrete Painlevé system, path-order independence, and discovery derivation of
  Theorem 2.2 (ii).

## Source correspondence

- `\label{subsection:proof_A5}` (Equations (3.30a)–(3.33b)) & `\label{lemma:dPtranscendents}` (ii):
  `ExtRatFuncA5`, `sqQHomA5`, `T₁ExtA5`, `T₂ExtA5`, `T₁ExtA5_semiconj`, `T₂ExtA5_semiconj`,
  `T₁ExtA5_comm_T₂ExtA5`, `base_A5_systemL`, `base_A5_systemM`, `base_A5_dKdV`,
  `isA5TranscendentSystem_grid`, `isAutonomousDKdV_uA5_grid`,
  `lemma_dPtranscendents_ii_commutativity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06013

section SquareRootExtensionAndPainleveA5

/-- Square-root extended rational function field $\mathbb{C}(a_0, a_1, c, q^{1/2}, f_0, f_1)$
with $q = (q^{1/2})^2$ (Section 3.2). -/
abbrev ExtRatFuncA5 := RatFunc 6

/-- Parameter $a_0$ in `ExtRatFuncA5`. -/
def a₀ExtA5 : ExtRatFuncA5 := gen 0
/-- Unfolding lemma for `a₀ExtA5`. -/
theorem a₀ExtA5_def : a₀ExtA5 = gen 0 := by rfl
/-- Parameter $a_1$ in `ExtRatFuncA5`. -/
def a₁ExtA5 : ExtRatFuncA5 := gen 1
/-- Unfolding lemma for `a₁ExtA5`. -/
theorem a₁ExtA5_def : a₁ExtA5 = gen 1 := by rfl
/-- Parameter $c$ in `ExtRatFuncA5`. -/
def cExtA5 : ExtRatFuncA5 := gen 2
/-- Unfolding lemma for `cExtA5`. -/
theorem cExtA5_def : cExtA5 = gen 2 := by rfl
/-- Square-root parameter $q^{1/2}$ in `ExtRatFuncA5`. -/
def qHalfExtA5 : ExtRatFuncA5 := gen 3
/-- Unfolding lemma for `qHalfExtA5`. -/
theorem qHalfExtA5_def : qHalfExtA5 = gen 3 := by rfl
/-- Variable $f_0$ in `ExtRatFuncA5`. -/
def f₀ExtA5 : ExtRatFuncA5 := gen 4
/-- Unfolding lemma for `f₀ExtA5`. -/
theorem f₀ExtA5_def : f₀ExtA5 = gen 4 := by rfl
/-- Variable $f_1$ in `ExtRatFuncA5`. -/
def f₁ExtA5 : ExtRatFuncA5 := gen 5
/-- Unfolding lemma for `f₁ExtA5`. -/
theorem f₁ExtA5_def : f₁ExtA5 = gen 5 := by rfl

theorem a₀ExtA5_ne_zero : a₀ExtA5 ≠ 0 := by rw [a₀ExtA5_def]; exact gen_ne_zero 0
theorem a₁ExtA5_ne_zero : a₁ExtA5 ≠ 0 := by rw [a₁ExtA5_def]; exact gen_ne_zero 1
theorem cExtA5_ne_zero : cExtA5 ≠ 0 := by rw [cExtA5_def]; exact gen_ne_zero 2
theorem qHalfExtA5_ne_zero : qHalfExtA5 ≠ 0 := by rw [qHalfExtA5_def]; exact gen_ne_zero 3
theorem f₀ExtA5_ne_zero : f₀ExtA5 ≠ 0 := by rw [f₀ExtA5_def]; exact gen_ne_zero 4
theorem f₁ExtA5_ne_zero : f₁ExtA5 ≠ 0 := by rw [f₁ExtA5_def]; exact gen_ne_zero 5

/-- Exponent profile doubling the $q$-coordinate (`i = 3`) for `sqQHomA5`. -/
def expQHalfA5 (i : Fin 6) : ℕ := if i = 3 then 2 else 1

/-- Unfolding lemma for `expQHalfA5`. -/
theorem expQHalfA5_def (i : Fin 6) : expQHalfA5 i = if i = 3 then 2 else 1 := by rfl

/-- Positivity of all exponents in `expQHalfA5`. -/
theorem expQHalfA5_pos (i : Fin 6) : 0 < expQHalfA5 i := by
  fin_cases i <;> decide

/-- Injective field embedding $\mathbb{C}(a_0, a_1, c, q, f_0, f_1) \hookrightarrow
\mathbb{C}(a_0, a_1, c, q^{1/2}, f_0, f_1)$ sending $q \mapsto (q^{1/2})^2$. -/
def sqQHomA5 : RatFuncA5 →+* ExtRatFuncA5 := substPowRat expQHalfA5_pos

/-- Unfolding lemma for `sqQHomA5`. -/
theorem sqQHomA5_def : sqQHomA5 = substPowRat expQHalfA5_pos := by rfl

theorem sqQHomA5_c (z : ℂ) : sqQHomA5 (const 6 z) = const 6 z :=
  substPowRat_const expQHalfA5_pos z

theorem sqQHomA5_gen (i : Fin 6) :
    sqQHomA5 (gen i) = if i = 3 then qHalfExtA5 ^ 2 else gen i := by
  rw [sqQHomA5_def, substPowRat_gen]
  fin_cases i <;> simp [expQHalfA5, qHalfExtA5]

theorem sqQHomA5_a₀ : sqQHomA5 a₀A5 = a₀ExtA5 := by rw [a₀A5_def]; exact sqQHomA5_gen 0
theorem sqQHomA5_a₁ : sqQHomA5 a₁A5 = a₁ExtA5 := by rw [a₁A5_def]; exact sqQHomA5_gen 1
theorem sqQHomA5_c' : sqQHomA5 cA5 = cExtA5 := by rw [cA5_def]; exact sqQHomA5_gen 2
theorem sqQHomA5_q : sqQHomA5 qA5 = qHalfExtA5 ^ 2 := by rw [qA5_def]; exact sqQHomA5_gen 3
theorem sqQHomA5_f₀ : sqQHomA5 f₀A5 = f₀ExtA5 := by rw [f₀A5_def]; exact sqQHomA5_gen 4
theorem sqQHomA5_f₁ : sqQHomA5 f₁A5 = f₁ExtA5 := by rw [f₁A5_def]; exact sqQHomA5_gen 5

private lemma liftExt_ratInv_exists (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) :
    ∃ num den : Fin 6 → PolyRing 6,
      (∀ i : Fin 6, den i ≠ 0) ∧
      (∀ i : Fin 6,
        algebraMap (PolyRing 6) ExtRatFuncA5 (num i) /
          algebraMap (PolyRing 6) ExtRatFuncA5 (den i) =
          if i = 3 then qHalfExtA5 else sqQHomA5 (τ (gen i))) ∧
      (∀ i : Fin 6,
        MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5)
          (fun j ↦ if j = 3 then qHalfExtA5 else sqQHomA5 (τ.symm (gen j))) (den i) ≠ 0) ∧
      (∀ i : Fin 6,
        MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5)
          (fun j ↦ if j = 3 then qHalfExtA5 else sqQHomA5 (τ.symm (gen j))) (num i) =
        gen i * MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5)
          (fun j ↦ if j = 3 then qHalfExtA5 else sqQHomA5 (τ.symm (gen j))) (den i)) := by
  have hsymC : FixesC τ.symm := fixesC_symm hτC
  have hsymq : τ.symm qA5 = qA5 := by
    apply τ.injective; rw [τ.apply_symm_apply, hτq]
  let v : Fin 6 → ExtRatFuncA5 :=
    fun j ↦ if j = 3 then qHalfExtA5 else sqQHomA5 (τ.symm (gen j))
  have hdiv : ∀ i : Fin 6, ∃ n d : PolyRing 6, d ≠ 0 ∧
      algebraMap (PolyRing 6) RatFuncA5 n / algebraMap (PolyRing 6) RatFuncA5 d =
        τ (gen i) := by
    intro i
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (PolyRing 6) (τ (gen i))
    exact ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, hnd⟩
  let n : Fin 6 → PolyRing 6 := fun i ↦ (hdiv i).choose
  let d : Fin 6 → PolyRing 6 := fun i ↦ (hdiv i).choose_spec.choose
  have hd_ne : ∀ i : Fin 6, d i ≠ 0 := fun i ↦ (hdiv i).choose_spec.choose_spec.1
  have hfrac : ∀ i : Fin 6,
      algebraMap (PolyRing 6) RatFuncA5 (n i) / algebraMap (PolyRing 6) RatFuncA5 (d i) =
        τ (gen i) :=
    fun i ↦ (hdiv i).choose_spec.choose_spec.2
  let wNum : Fin 6 → PolyRing 6 :=
    fun i ↦ if i = 3 then MvPolynomial.X 3 else substPowPoly expQHalfA5 (n i)
  let wDen : Fin 6 → PolyRing 6 :=
    fun i ↦ if i = 3 then 1 else substPowPoly expQHalfA5 (d i)
  have hwDen : ∀ i : Fin 6, wDen i ≠ 0 := by
    intro i
    by_cases hi : i = 3
    · dsimp only [wDen]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact one_ne_zero
    · dsimp only [wDen]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact (map_ne_zero_iff (substPowPoly expQHalfA5)
        (substPowPoly_injective expQHalfA5_pos)).mpr (hd_ne i)
  have halg_comp : ∀ P : PolyRing 6,
      algebraMap (PolyRing 6) ExtRatFuncA5 (substPowPoly expQHalfA5 P) =
        sqQHomA5 (algebraMap (PolyRing 6) RatFuncA5 P) := by
    intro P
    have hcomp :
        (algebraMap (PolyRing 6) ExtRatFuncA5).comp (substPowPoly expQHalfA5) =
          sqQHomA5.comp (algebraMap (PolyRing 6) RatFuncA5) := by
      refine MvPolynomial.ringHom_ext' ?_ ?_
      · ext z
        simp only [RingHom.comp_apply, substPowPoly_C]
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℂ (PolyRing 6) ExtRatFuncA5, ← const_def, sqQHomA5_c]
      · intro i
        simp only [RingHom.comp_apply, substPowPoly_X, map_pow, ← gen_def]
        rw [sqQHomA5_def, substPowRat_gen]
    exact DFunLike.congr_fun hcomp P
  have heval_comp : ∀ P : PolyRing 6,
      MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5) v (substPowPoly expQHalfA5 P) =
        sqQHomA5 (τ.symm (algebraMap (PolyRing 6) RatFuncA5 P)) := by
    intro P
    have hcomp :
        (MvPolynomial.eval₂Hom (algebraMap ℂ ExtRatFuncA5) v).comp
            (substPowPoly expQHalfA5) =
          (sqQHomA5.comp τ.symm.toRingHom).comp (algebraMap (PolyRing 6) RatFuncA5) := by
      refine MvPolynomial.ringHom_ext' ?_ ?_
      · ext z
        simp only [RingHom.comp_apply, substPowPoly_C, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C]
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℂ (PolyRing 6) RatFuncA5, ← const_def,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hsymC.apply z, sqQHomA5_c, const_def]
      · intro i
        simp only [RingHom.comp_apply, substPowPoly_X, map_pow, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, ← gen_def]
        by_cases hi : i = 3
        · subst hi
          dsimp only [v]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, expQHalfA5_def,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, ← qA5_def, hsymq, sqQHomA5_q]
        · have hexp : expQHalfA5 i = 1 := by
            rw [expQHalfA5_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
          dsimp only [v]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hexp, pow_one,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact DFunLike.congr_fun hcomp P
  have hwfrac : ∀ i : Fin 6,
      algebraMap (PolyRing 6) ExtRatFuncA5 (wNum i) /
        algebraMap (PolyRing 6) ExtRatFuncA5 (wDen i) =
        if i = 3 then qHalfExtA5 else sqQHomA5 (τ (gen i)) := by
    intro i
    by_cases hi : i = 3
    · subst hi
      have h1 : wNum 3 = MvPolynomial.X 3 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have h2 : wDen 3 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [h1, h2, map_one, div_one, ← gen_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        qHalfExtA5_def]
    · have h1 : wNum i = substPowPoly expQHalfA5 (n i) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hi
      have h2 : wDen i = substPowPoly expQHalfA5 (d i) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rw [h1, h2, halg_comp, halg_comp, ← map_div₀, hfrac i,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  have hevalDen : ∀ i : Fin 6,
      MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5) v (wDen i) ≠ 0 := by
    intro i
    by_cases hi : i = 3
    · dsimp only [wDen]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, MvPolynomial.eval₂_one]
      exact one_ne_zero
    · dsimp only [wDen]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, heval_comp]
      have hd0 : algebraMap (PolyRing 6) RatFuncA5 (d i) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr (hd_ne i))
      exact (map_ne_zero_iff sqQHomA5 sqQHomA5.injective).mpr
        ((map_ne_zero_iff τ.symm τ.symm.injective).mpr hd0)
  have hinv : ∀ i : Fin 6,
      MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5) v (wNum i) =
        gen i * MvPolynomial.eval₂ (algebraMap ℂ ExtRatFuncA5) v (wDen i) := by
    intro i
    by_cases hi : i = 3
    · subst hi
      dsimp only [wNum, wDen]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, mul_one]
      dsimp only [v]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, qHalfExtA5_def]
    · dsimp only [wNum, wDen]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi, heval_comp, heval_comp]
      have hd0 : algebraMap (PolyRing 6) RatFuncA5 (d i) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr (hd_ne i))
      have hn_eq : algebraMap (PolyRing 6) RatFuncA5 (n i) =
          τ (gen i) * algebraMap (PolyRing 6) RatFuncA5 (d i) :=
        (div_eq_iff hd0).mp (hfrac i)
      have hsym_eq : τ.symm (algebraMap (PolyRing 6) RatFuncA5 (n i)) =
          gen i * τ.symm (algebraMap (PolyRing 6) RatFuncA5 (d i)) := by
        rw [hn_eq, map_mul, τ.symm_apply_apply]
      rw [hsym_eq, map_mul, sqQHomA5_gen, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  exact ⟨wNum, wDen, hwDen, hwfrac, hevalDen, hinv⟩

private lemma liftExt_inj (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℂ ExtRatFuncA5)
      (fun i : Fin 6 ↦ if i = 3 then qHalfExtA5 else sqQHomA5 (τ (gen i)))) := by
  obtain ⟨wNum, wDen, hwDen, hfrac, hevalDen, hinv⟩ := liftExt_ratInv_exists τ hτC hτq
  have hinj := eval₂_injective_of_ratInv _ wNum wDen hwDen hevalDen hinv
  rwa [show (fun i : Fin 6 ↦ algebraMap (PolyRing 6) ExtRatFuncA5 (wNum i) /
    algebraMap (PolyRing 6) ExtRatFuncA5 (wDen i)) =
      (fun i : Fin 6 ↦ if i = 3 then qHalfExtA5 else sqQHomA5 (τ (gen i))) from
        funext hfrac] at hinj

private lemma liftExt_sqQHom_aux {τ : RatFuncA5 ≃+* RatFuncA5} (hτC : FixesC τ) (hτq : τ qA5 = qA5)
    (φ : ExtRatFuncA5 →+* ExtRatFuncA5)
    (hφC : ∀ z : ℂ, φ (const 6 z) = const 6 z)
    (hφq : φ qHalfExtA5 = qHalfExtA5)
    (hφi : ∀ i : Fin 6, i ≠ 3 → φ (gen i) = sqQHomA5 (τ (gen i))) :
    ∀ x : RatFuncA5, φ (sqQHomA5 x) = sqQHomA5 (τ x) := by
  have hhom : φ.comp sqQHomA5 = sqQHomA5.comp τ.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (PolyRing 6)) ?_
    refine MvPolynomial.ringHom_ext' ?_ ?_
    · ext z
      have hc : algebraMap (PolyRing 6) RatFuncA5 (MvPolynomial.C z) = const 6 z := by
        rw [const_def, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      change φ (sqQHomA5 (algebraMap (PolyRing 6) RatFuncA5 (MvPolynomial.C z))) =
        sqQHomA5 (τ (algebraMap (PolyRing 6) RatFuncA5 (MvPolynomial.C z)))
      rw [hc, sqQHomA5_c, hτC.apply z, sqQHomA5_c, hφC z]
    · intro i
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← gen_def]
      rw [sqQHomA5_gen]; split_ifs with hi
      · subst hi; rw [map_pow, hφq, ← qA5_def, hτq, sqQHomA5_q]
      · exact hφi i hi
  exact fun x ↦ DFunLike.congr_fun hhom x

private def liftExtA5 (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) : ExtRatFuncA5 ≃+* ExtRatFuncA5 :=
  have hsymC : FixesC τ.symm := fixesC_symm hτC
  have hsymq : τ.symm qA5 = qA5 := by apply τ.injective; rw [τ.apply_symm_apply, hτq]
  let hdata := liftExt_ratInv_exists τ hτC hτq
  let hsdata := liftExt_ratInv_exists τ.symm hsymC hsymq
  mkBiratEquiv hdata.choose hdata.choose_spec.choose
    hsdata.choose hsdata.choose_spec.choose
    hdata.choose_spec.choose_spec.1 hsdata.choose_spec.choose_spec.1
    (fun i ↦ by
      rw [funext hdata.choose_spec.choose_spec.2.1]
      simpa only [RingEquiv.symm_symm] using hsdata.choose_spec.choose_spec.2.2.1 i)
    (fun i ↦ by
      rw [funext hsdata.choose_spec.choose_spec.2.1]
      exact hdata.choose_spec.choose_spec.2.2.1 i)
    (fun i ↦ by
      rw [funext hdata.choose_spec.choose_spec.2.1]
      simpa only [RingEquiv.symm_symm] using hsdata.choose_spec.choose_spec.2.2.2 i)
    (fun i ↦ by
      rw [funext hsdata.choose_spec.choose_spec.2.1]
      exact hdata.choose_spec.choose_spec.2.2.2 i)

private lemma liftExtA5_fixesC (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) : FixesC (liftExtA5 τ hτC hτq) :=
  mkBiratEquiv_fixesC

private lemma liftExtA5_gen (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) (i : Fin 6) :
    liftExtA5 τ hτC hτq (gen i) = if i = 3 then qHalfExtA5 else sqQHomA5 (τ (gen i)) := by
  dsimp only [liftExtA5]
  rw [mkBiratEquiv_apply_gen]
  exact (liftExt_ratInv_exists τ hτC hτq).choose_spec.choose_spec.2.1 i

private lemma liftExtA5_qHalf (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ) (hτq : τ qA5 = qA5) :
    liftExtA5 τ hτC hτq qHalfExtA5 = qHalfExtA5 := by
  conv_lhs => rw [qHalfExtA5_def, liftExtA5_gen, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma liftExtA5_sqQHom (τ : RatFuncA5 ≃+* RatFuncA5) (hτC : FixesC τ)
    (hτq : τ qA5 = qA5) (x : RatFuncA5) : liftExtA5 τ hτC hτq (sqQHomA5 x) = sqQHomA5 (τ x) :=
  liftExt_sqQHom_aux hτC hτq (liftExtA5 τ hτC hτq).toRingHom
    (liftExtA5_fixesC τ hτC hτq).apply (liftExtA5_qHalf τ hτC hτq)
    (fun i hi ↦ by
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, liftExtA5_gen,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]) x

private lemma liftExtA5_comp {τ₁ τ₂ : RatFuncA5 ≃+* RatFuncA5} (h₁C : FixesC τ₁)
    (h₁q : τ₁ qA5 = qA5) (h₂C : FixesC τ₂) (h₂q : τ₂ qA5 = qA5) :
    compAut (liftExtA5 τ₁ h₁C h₁q) (liftExtA5 τ₂ h₂C h₂q) =
      liftExtA5 (compAut τ₁ τ₂) (fixesC_comp h₁C h₂C) (by rw [compAut_apply, h₂q, h₁q]) := by
  refine ratFunc_ringEquiv_ext
    (fixesC_comp (liftExtA5_fixesC τ₁ h₁C h₁q) (liftExtA5_fixesC τ₂ h₂C h₂q))
    (liftExtA5_fixesC (compAut τ₁ τ₂) _ _) ?_
  intro i; simp only [compAut_apply]; by_cases hi : i = 3
  · subst hi; simp [← qHalfExtA5_def, liftExtA5_qHalf]
  · have hg : (gen i : ExtRatFuncA5) = sqQHomA5 (gen i) := by
      rw [sqQHomA5_gen, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    rw [hg, liftExtA5_sqQHom, liftExtA5_sqQHom, liftExtA5_sqQHom, compAut_apply]

/-- Lift of the translation $T_1$ to `ExtRatFuncA5` fixing $q^{1/2}$ (Section 3.2). -/
def T₁ExtA5 : ExtRatFuncA5 ≃+* ExtRatFuncA5 := liftExtA5 T₁A5 fixesC_T₁A5 T₁A5_q
/-- Lift of the translation $T_2$ to `ExtRatFuncA5` fixing $q^{1/2}$ (Section 3.2). -/
def T₂ExtA5 : ExtRatFuncA5 ≃+* ExtRatFuncA5 := liftExtA5 T₂A5 fixesC_T₂A5 T₂A5_q

theorem fixesC_T₁ExtA5 : FixesC T₁ExtA5 := liftExtA5_fixesC T₁A5 fixesC_T₁A5 T₁A5_q
theorem fixesC_T₂ExtA5 : FixesC T₂ExtA5 := liftExtA5_fixesC T₂A5 fixesC_T₂A5 T₂A5_q

@[simp] theorem T₁ExtA5_const (z : ℂ) : T₁ExtA5 (const 6 z) = const 6 z :=
  fixesC_T₁ExtA5.apply z
@[simp] theorem T₂ExtA5_const (z : ℂ) : T₂ExtA5 (const 6 z) = const 6 z :=
  fixesC_T₂ExtA5.apply z

/-- Semiconjugacy between `T₁ExtA5` and `T₁A5` along `sqQHomA5`. -/
theorem T₁ExtA5_semiconj (x : RatFuncA5) : T₁ExtA5 (sqQHomA5 x) = sqQHomA5 (T₁A5 x) :=
  liftExtA5_sqQHom T₁A5 fixesC_T₁A5 T₁A5_q x

/-- Semiconjugacy between `T₂ExtA5` and `T₂A5` along `sqQHomA5`. -/
theorem T₂ExtA5_semiconj (x : RatFuncA5) : T₂ExtA5 (sqQHomA5 x) = sqQHomA5 (T₂A5 x) :=
  liftExtA5_sqQHom T₂A5 fixesC_T₂A5 T₂A5_q x

/-- Square-root parameter $q^{1/2}$ is invariant under $T_1$. -/
@[simp] theorem T₁ExtA5_qHalf : T₁ExtA5 qHalfExtA5 = qHalfExtA5 :=
  liftExtA5_qHalf T₁A5 fixesC_T₁A5 T₁A5_q
/-- Square-root parameter $q^{1/2}$ is invariant under $T_2$. -/
@[simp] theorem T₂ExtA5_qHalf : T₂ExtA5 qHalfExtA5 = qHalfExtA5 :=
  liftExtA5_qHalf T₂A5 fixesC_T₂A5 T₂A5_q

/-- Commutativity $T_1 T_2 = T_2 T_1$ on the square-root extension `ExtRatFuncA5`. -/
theorem T₁ExtA5_comm_T₂ExtA5 : compAut T₁ExtA5 T₂ExtA5 = compAut T₂ExtA5 T₁ExtA5 := by
  dsimp [T₁ExtA5, T₂ExtA5]; rw [liftExtA5_comp, liftExtA5_comp]; simp only [T₁A5_comm_T₂A5]

/-- Parameter $\alpha = q c = (q^{1/2})^2 c$ (Equation (3.30a)). -/
def αA5 : ExtRatFuncA5 := qHalfExtA5 ^ 2 * cExtA5
/-- Unfolding lemma for `αA5`. -/
theorem αA5_def : αA5 = qHalfExtA5 ^ 2 * cExtA5 := by rfl
/-- Parameter $\beta = a_0$ (Equation (3.30a)). -/
def βA5 : ExtRatFuncA5 := a₀ExtA5
/-- Unfolding lemma for `βA5`. -/
theorem βA5_def : βA5 = a₀ExtA5 := by rfl
/-- Parameter $\gamma = a_1^{-1}$ (Equation (3.30a)). -/
def γA5 : ExtRatFuncA5 := a₁ExtA5⁻¹
/-- Unfolding lemma for `γA5`. -/
theorem γA5_def : γA5 = a₁ExtA5⁻¹ := by rfl
/-- Parameter $\varepsilon = q = (q^{1/2})^2$ (Equation (3.30a)). -/
def εA5 : ExtRatFuncA5 := qHalfExtA5 ^ 2
/-- Unfolding lemma for `εA5`. -/
theorem εA5_def : εA5 = qHalfExtA5 ^ 2 := by rfl
/-- Discrete KdV variable $u = f_1 / (q^{1/2} c)$ (Equation (3.30b)). -/
def uA5 : ExtRatFuncA5 := f₁ExtA5 / (qHalfExtA5 * cExtA5)
/-- Unfolding lemma for `uA5`. -/
theorem uA5_def : uA5 = f₁ExtA5 / (qHalfExtA5 * cExtA5) := by rfl
/-- Painlevé variable $F = a_0 f_0$ (Equation (3.30b)). -/
def FA5 : ExtRatFuncA5 := a₀ExtA5 * f₀ExtA5
/-- Unfolding lemma for `FA5`. -/
theorem FA5_def : FA5 = a₀ExtA5 * f₀ExtA5 := by rfl
/-- Painlevé variable $G = a_1 f_1$ (Equation (3.30b)). -/
def GA5 : ExtRatFuncA5 := a₁ExtA5 * f₁ExtA5
/-- Unfolding lemma for `GA5`. -/
theorem GA5_def : GA5 = a₁ExtA5 * f₁ExtA5 := by rfl
/-- Painlevé variable $H = a_2 f_2 = \frac{q}{a_0 a_1} \frac{q c^2}{f_0 f_1}$
(Equation (3.30b)). -/
def HA5 : ExtRatFuncA5 :=
  (qHalfExtA5 ^ 2 / (a₀ExtA5 * a₁ExtA5)) * (qHalfExtA5 ^ 2 * cExtA5 ^ 2 / (f₀ExtA5 * f₁ExtA5))
/-- Unfolding lemma for `HA5`. -/
theorem HA5_def :
    HA5 =
      (qHalfExtA5 ^ 2 / (a₀ExtA5 * a₁ExtA5)) *
        (qHalfExtA5 ^ 2 * cExtA5 ^ 2 / (f₀ExtA5 * f₁ExtA5)) := by rfl

private lemma αA5_eq_sqQ : αA5 = sqQHomA5 (qA5 * cA5) := by simp [αA5, sqQHomA5_q, sqQHomA5_c']
private lemma βA5_eq_sqQ : βA5 = sqQHomA5 a₀A5 := by simp [βA5, sqQHomA5_a₀]
private lemma γA5_eq_sqQ : γA5 = sqQHomA5 a₁A5⁻¹ := by simp [γA5, sqQHomA5_a₁]
private lemma εA5_eq_sqQ : εA5 = sqQHomA5 qA5 := by simp [εA5, sqQHomA5_q]
private lemma FA5_eq_sqQ : FA5 = sqQHomA5 (a₀A5 * f₀A5) := by simp [FA5, sqQHomA5_a₀, sqQHomA5_f₀]
private lemma GA5_eq_sqQ : GA5 = sqQHomA5 (a₁A5 * f₁A5) := by simp [GA5, sqQHomA5_a₁, sqQHomA5_f₁]
private lemma HA5_eq_sqQ : HA5 = sqQHomA5 (a₂A5 * f₂A5) := by
  simp [HA5, a₂A5_def, f₂A5_def, sqQHomA5_a₀, sqQHomA5_a₁, sqQHomA5_c',
    sqQHomA5_q, sqQHomA5_f₀, sqQHomA5_f₁]

/-- Translation action $T_1(\alpha) = \varepsilon \alpha$ (Equation (3.31a)). -/
@[simp] theorem T₁ExtA5_α : T₁ExtA5 αA5 = εA5 * αA5 := by
  rw [αA5_eq_sqQ, T₁ExtA5_semiconj, map_mul, T₁A5_q, T₁A5_c, map_mul,
    ← εA5_eq_sqQ, ← αA5_eq_sqQ]
/-- Translation action $T_1(\beta) = \beta$ (Equation (3.31a)). -/
@[simp] theorem T₁ExtA5_β : T₁ExtA5 βA5 = βA5 := by
  rw [βA5_eq_sqQ, T₁ExtA5_semiconj, T₁A5_a₀]
/-- Translation action $T_1(\gamma) = \gamma$ (Equation (3.31a)). -/
@[simp] theorem T₁ExtA5_γ : T₁ExtA5 γA5 = γA5 := by
  rw [γA5_eq_sqQ, T₁ExtA5_semiconj, map_inv₀, T₁A5_a₁]
/-- Translation action $T_1(\varepsilon) = \varepsilon$ (Equation (3.31a)). -/
@[simp] theorem T₁ExtA5_ε : T₁ExtA5 εA5 = εA5 := by
  rw [εA5_eq_sqQ, T₁ExtA5_semiconj, T₁A5_q]
/-- Translation action $T_2(\alpha) = \alpha$ (Equation (3.31b)). -/
@[simp] theorem T₂ExtA5_α : T₂ExtA5 αA5 = αA5 := by
  rw [αA5_eq_sqQ, T₂ExtA5_semiconj, map_mul, T₂A5_q, T₂A5_c]
/-- Translation action $T_2(\beta) = \varepsilon \beta$ (Equation (3.31b)). -/
@[simp] theorem T₂ExtA5_β : T₂ExtA5 βA5 = εA5 * βA5 := by
  rw [βA5_eq_sqQ, T₂ExtA5_semiconj, T₂A5_a₀, map_mul, ← εA5_eq_sqQ, ← βA5_eq_sqQ]
/-- Translation action $T_2(\gamma) = \gamma$ (Equation (3.31b)). -/
@[simp] theorem T₂ExtA5_γ : T₂ExtA5 γA5 = γA5 := by
  rw [γA5_eq_sqQ, T₂ExtA5_semiconj, map_inv₀, T₂A5_a₁]
/-- Translation action $T_2(\varepsilon) = \varepsilon$ (Equation (3.31b)). -/
@[simp] theorem T₂ExtA5_ε : T₂ExtA5 εA5 = εA5 := by
  rw [εA5_eq_sqQ, T₂ExtA5_semiconj, T₂A5_q]

private def ptA5 : Fin 6 → ℂ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 11 | ⟨5, _⟩ => 13

private def poly6 (P : PolyRing 6) : RatFuncA5 := algebraMap (PolyRing 6) RatFuncA5 P

@[simp] private lemma poly6_X (i : Fin 6) : poly6 (MvPolynomial.X i) = gen i := by
  rw [poly6, gen_def]
@[simp] private lemma poly6_one : poly6 1 = 1 := map_one _
@[simp] private lemma poly6_add (P Q : PolyRing 6) :
    poly6 (P + Q) = poly6 P + poly6 Q := map_add _ P Q
@[simp] private lemma poly6_mul (P Q : PolyRing 6) :
    poly6 (P * Q) = poly6 P * poly6 Q := map_mul _ P Q
@[simp] private lemma poly6_pow (P : PolyRing 6) (n : ℕ) :
    poly6 (P ^ n) = poly6 P ^ n := map_pow _ P n

private lemma gen0_A5 : (gen 0 : RatFuncA5) = a₀A5 := a₀A5_def.symm
private lemma gen1_A5 : (gen 1 : RatFuncA5) = a₁A5 := a₁A5_def.symm
private lemma gen2_A5 : (gen 2 : RatFuncA5) = cA5 := cA5_def.symm
private lemma gen3_A5 : (gen 3 : RatFuncA5) = qA5 := qA5_def.symm
private lemma gen4_A5 : (gen 4 : RatFuncA5) = f₀A5 := f₀A5_def.symm
private lemma gen5_A5 : (gen 5 : RatFuncA5) = f₁A5 := f₁A5_def.symm

private lemma rat6_ne_zero {P : PolyRing 6} (h : MvPolynomial.eval ptA5 P ≠ 0) : poly6 P ≠ 0 :=
  rat_ne_zero_of_eval ptA5 h

private lemma poly_1_add_a₀f₀_ne_zero : (1 : RatFuncA5) + a₀A5 * f₀A5 ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_a₀_add_f₀_ne_zero : a₀A5 + f₀A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 + MvPolynomial.X 4)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen4_A5] using h

private lemma poly_cycA_ne_zero : a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycF_ne_zero : a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 4 *
    MvPolynomial.X 5 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_cycC_ne_zero :
    f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 0 *
    MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 *
    MvPolynomial.X 5) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen4_A5, gen5_A5] using h

private lemma poly_1_cyc_ne_zero :
    (1 : RatFuncA5) + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5)
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_w1_den0_ne_zero :
    a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 *
    MvPolynomial.X 5 + MvPolynomial.X 3 ^ 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 *
    MvPolynomial.X 3 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 4) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] using h

private lemma poly_w1_num1_ne_zero :
    a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 0 *
    MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 3 ^ 2 *
    MvPolynomial.X 2 ^ 2) (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen2_A5, gen3_A5, gen4_A5, gen5_A5] using h

private lemma poly_s0s1_num_ne_zero :
    1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
  have h := rat6_ne_zero (P := 1 + MvPolynomial.X 0 * MvPolynomial.X 4 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma poly_s0s1_den_ne_zero :
    a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
  have h := rat6_ne_zero (P := MvPolynomial.X 0 * MvPolynomial.X 1 *
    (1 + MvPolynomial.X 0 * MvPolynomial.X 4) +
    MvPolynomial.X 5 * (MvPolynomial.X 0 + MvPolynomial.X 4))
    (by simp [ptA5]; norm_num)
  simpa [gen0_A5, gen1_A5, gen4_A5, gen5_A5] using h

private lemma w₀A5_f₀_simp :
    w₀A5 f₀A5 = f₀A5 * (a₀A5 * f₁A5 + f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2) /
      (cA5 ^ 2 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5)) := by
  rw [w₀A5_f₀, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycF_ne_zero]

private lemma w₀A5_f₁_simp :
    w₀A5 f₁A5 = f₁A5 * (a₀A5 * a₁A5 + a₀A5 * f₁A5 + f₀A5 * f₁A5) /
      (f₀A5 * f₁A5 + a₀A5 * a₁A5 * cA5 ^ 2 + a₀A5 * cA5 ^ 2 * f₁A5) := by
  rw [w₀A5_f₁, a₂A5_def, f₂A5_def]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_cycA_ne_zero, poly_cycC_ne_zero]

private lemma T₁A5_f₀_simp :
    T₁A5 f₀A5 =
      (a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5) /
        (f₀A5 * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5)) := by
  rw [T₁A5_def, compAut_apply, w₀A5_f₀_simp]
  simp only [map_div₀, map_mul, map_add, map_pow, rA5_a₀, rA5_a₁, rA5_c, rA5_f₀, rA5_f₁]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_1_cyc_ne_zero]
  ring

private lemma T₁A5_f₁_simp :
    T₁A5 f₁A5 =
      qA5 ^ 2 * cA5 ^ 2 * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5) /
        (f₁A5 * (a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2)) := by
  rw [T₁A5_def, compAut_apply, w₀A5_f₁_simp]
  simp only [map_div₀, map_mul, map_add, map_pow, rA5_a₀, rA5_a₁, rA5_c, rA5_f₀, rA5_f₁]
  field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
    poly_w1_num1_ne_zero]
  ring

private lemma T₂A5_f₂_simp : T₂A5 f₂A5 = f₁A5 * (a₀A5 + f₀A5) / (1 + a₀A5 * f₀A5) := by
  rw [T₂A5_def]; simp [compAut_apply]

private lemma T₂A5_f₀_simp :
    T₂A5 f₀A5 =
      f₂A5 * (1 + a₀A5 * f₀A5) * (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)) /
        ((a₀A5 + f₀A5) * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5))) := by
  have h10' : 1 + f₀A5 * a₀A5 ≠ 0 := by rw [mul_comm]; exact poly_1_add_a₀f₀_ne_zero
  rw [T₂A5_def]
  simp only [compAut_apply, πA5_f₀, πA5_f₁, s₁A5_f₂, map_div₀, map_mul, map_add, map_one,
    s₀A5_f₂, s₀A5_a₁, s₀A5_f₁]
  field_simp [poly_1_add_a₀f₀_ne_zero, h10', poly_a₀_add_f₀_ne_zero, poly_s0s1_num_ne_zero]

private lemma T₂A5_f₁_simp :
    T₂A5 f₁A5 =
      f₀A5 * (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)) /
        (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)) := by
  have h10' : 1 + f₀A5 * a₀A5 ≠ 0 := by rw [mul_comm]; exact poly_1_add_a₀f₀_ne_zero
  have hs0d : a₁A5 * a₀A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5) ≠ 0 := by
    convert poly_s0s1_den_ne_zero using 1; ring
  rw [T₂A5_def]
  simp only [compAut_apply, πA5_f₁, πA5_f₂, s₁A5_f₀, map_div₀, map_mul, map_add, map_one,
    s₀A5_f₀, s₀A5_a₁, s₀A5_f₁]
  field_simp [poly_1_add_a₀f₀_ne_zero, h10', poly_s0s1_den_ne_zero, hs0d]

/-- Algebraic relation $u = \varepsilon^{1/2} \gamma G / \alpha$ (Equation (3.32d)). -/
theorem base_A5_u_formula : uA5 = (qHalfExtA5 * γA5 * GA5) / αA5 := by
  rw [uA5_def, γA5_def, GA5_def, αA5_def]
  field_simp [a₁ExtA5_ne_zero, cExtA5_ne_zero, qHalfExtA5_ne_zero]

/-- Algebraic relation $H = \alpha^2 / (F G)$, i.e., $F G H = \alpha^2$ (Equation (3.32d)). -/
theorem base_A5_FGH : HA5 = αA5 ^ 2 / (FA5 * GA5) := by
  rw [HA5_def, αA5_def, FA5_def, GA5_def]
  field_simp [a₀ExtA5_ne_zero, a₁ExtA5_ne_zero, f₀ExtA5_ne_zero, f₁ExtA5_ne_zero]

/-- Base $l$-direction $q$-Painlevé system at $(l, m) = (0, 0)$ (Equation (3.32b)). -/
theorem base_A5_systemL :
    T₁ExtA5 FA5 / GA5 = (βA5 ^ 2 * (1 + HA5 + HA5 * FA5)) / (1 + FA5 + FA5 * GA5) ∧
      T₁ExtA5 GA5 / HA5 = (1 + FA5 + FA5 * GA5) / (γA5 ^ 2 * (1 + GA5 + GA5 * HA5)) ∧
      T₁ExtA5 HA5 / FA5 =
        (εA5 ^ 2 * γA5 ^ 2 * (1 + GA5 + GA5 * HA5)) / (βA5 ^ 2 * (1 + HA5 + HA5 * FA5)) := by
  rw [FA5_eq_sqQ, GA5_eq_sqQ, HA5_eq_sqQ, βA5_eq_sqQ, γA5_eq_sqQ, εA5_eq_sqQ]
  rw [T₁ExtA5_semiconj, T₁ExtA5_semiconj, T₁ExtA5_semiconj]
  set W1C : RatFuncA5 := 1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5
  set W1D0 : RatFuncA5 :=
    a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5
  set W1N1 : RatFuncA5 := a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2
  have hW1C : W1C ≠ 0 := poly_1_cyc_ne_zero
  have hW1D0 : W1D0 ≠ 0 := poly_w1_den0_ne_zero
  have hW1N1 : W1N1 ≠ 0 := poly_w1_num1_ne_zero
  have hT1f0 : T₁A5 f₀A5 = W1D0 / (f₀A5 * W1C) := T₁A5_f₀_simp
  have hT1f1 : T₁A5 f₁A5 = qA5 ^ 2 * cA5 ^ 2 * W1C / (f₁A5 * W1N1) := T₁A5_f₁_simp
  have hT1f2 : T₁A5 f₂A5 = qA5 * f₀A5 * f₁A5 * W1N1 / W1D0 := by
    rw [f₂A5_def, map_div₀, map_mul, map_pow, map_mul, T₁A5_q, T₁A5_c, hT1f0, hT1f1]
    field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero, hW1C, hW1D0, hW1N1]
  have hcycF : 1 + a₀A5 * f₀A5 + a₀A5 * f₀A5 * (a₁A5 * f₁A5) = W1C := by
    dsimp only [W1C]; ring
  have hcycG : 1 + a₁A5 * f₁A5 + a₁A5 * f₁A5 * (a₂A5 * f₂A5) = W1N1 / (a₀A5 * f₀A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
    dsimp only [W1N1]; ring
  have hcycH :
      1 + a₂A5 * f₂A5 + a₂A5 * f₂A5 * (a₀A5 * f₀A5) =
        W1D0 / (a₀A5 * a₁A5 * f₀A5 * f₁A5) := by
    rw [a₂A5_def, f₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero]
    dsimp only [W1D0]; ring
  have hL :
      T₁A5 (a₀A5 * f₀A5) / (a₁A5 * f₁A5) =
        (a₀A5 ^ 2 * (1 + a₂A5 * f₂A5 + a₂A5 * f₂A5 * (a₀A5 * f₀A5))) /
          (1 + a₀A5 * f₀A5 + a₀A5 * f₀A5 * (a₁A5 * f₁A5)) ∧
      T₁A5 (a₁A5 * f₁A5) / (a₂A5 * f₂A5) =
        (1 + a₀A5 * f₀A5 + a₀A5 * f₀A5 * (a₁A5 * f₁A5)) /
          (a₁A5⁻¹ ^ 2 * (1 + a₁A5 * f₁A5 + a₁A5 * f₁A5 * (a₂A5 * f₂A5))) ∧
      T₁A5 (a₂A5 * f₂A5) / (a₀A5 * f₀A5) =
        (qA5 ^ 2 * a₁A5⁻¹ ^ 2 * (1 + a₁A5 * f₁A5 + a₁A5 * f₁A5 * (a₂A5 * f₂A5))) /
          (a₀A5 ^ 2 * (1 + a₂A5 * f₂A5 + a₂A5 * f₂A5 * (a₀A5 * f₀A5))) := by
    simp only [map_mul, T₁A5_a₀, T₁A5_a₁, T₁A5_a₂, hT1f0, hT1f1, hT1f2, hcycF, hcycG, hcycH]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero, hW1C]
    · rw [a₂A5_def, f₂A5_def]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero,
        f₁A5_ne_zero, hW1N1]
    · rw [a₂A5_def]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero,
        f₁A5_ne_zero, hW1D0]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_div₀, map_add, map_mul, map_pow, map_one] using congrArg sqQHomA5 hL.1
  · simpa only [map_div₀, map_add, map_mul, map_pow, map_one] using congrArg sqQHomA5 hL.2.1
  · simpa only [map_div₀, map_add, map_mul, map_pow, map_one] using congrArg sqQHomA5 hL.2.2

/-- Base $m$-direction $q$-Painlevé system at $(l, m) = (0, 0)$ (Equation (3.32c)). -/
theorem base_A5_systemM :
    T₂ExtA5 FA5 * FA5 =
        (αA5 ^ 2 * βA5 ^ 2 * γA5 ^ 2 * (1 + T₂ExtA5 HA5)) /
          (T₂ExtA5 HA5 * (γA5 ^ 2 + βA5 ^ 2 * T₂ExtA5 HA5)) ∧
      T₂ExtA5 HA5 * HA5 =
        (αA5 ^ 2 * γA5 ^ 2 * (βA5 ^ 2 + FA5)) / (βA5 ^ 2 * FA5 * (1 + FA5)) := by
  rw [FA5_eq_sqQ, HA5_eq_sqQ, αA5_eq_sqQ, βA5_eq_sqQ, γA5_eq_sqQ]
  rw [T₂ExtA5_semiconj, T₂ExtA5_semiconj]
  set S01N : RatFuncA5 := 1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)
  set S01D : RatFuncA5 := a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)
  have hS01N : S01N ≠ 0 := poly_s0s1_num_ne_zero
  have hS01D : S01D ≠ 0 := poly_s0s1_den_ne_zero
  have hT2f0 :
      T₂A5 f₀A5 = f₂A5 * (1 + a₀A5 * f₀A5) * S01D / ((a₀A5 + f₀A5) * S01N) :=
    T₂A5_f₀_simp
  have hT2H :
      T₂A5 (a₂A5 * f₂A5) = f₁A5 * (a₀A5 + f₀A5) / (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5)) := by
    rw [map_mul, T₂A5_a₂, T₂A5_f₂_simp, a₂A5_def]
    field_simp [a₀A5_ne_zero, a₁A5_ne_zero, qA5_ne_zero, poly_1_add_a₀f₀_ne_zero]
  have h1T2H : 1 + T₂A5 (a₂A5 * f₂A5) = S01D / (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5)) := by
    rw [hT2H]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero]
    dsimp only [S01D]
  have hdT2H :
      a₁A5⁻¹ ^ 2 + a₀A5 ^ 2 * T₂A5 (a₂A5 * f₂A5) = S01N / (a₁A5 ^ 2 * (1 + a₀A5 * f₀A5)) := by
    rw [hT2H]; field_simp [a₀A5_ne_zero, a₁A5_ne_zero, poly_1_add_a₀f₀_ne_zero]
    dsimp only [S01N]; ring
  have hM :
      T₂A5 (a₀A5 * f₀A5) * (a₀A5 * f₀A5) =
        ((qA5 * cA5) ^ 2 * a₀A5 ^ 2 * a₁A5⁻¹ ^ 2 * (1 + T₂A5 (a₂A5 * f₂A5))) /
          (T₂A5 (a₂A5 * f₂A5) * (a₁A5⁻¹ ^ 2 + a₀A5 ^ 2 * T₂A5 (a₂A5 * f₂A5))) ∧
      T₂A5 (a₂A5 * f₂A5) * (a₂A5 * f₂A5) =
        ((qA5 * cA5) ^ 2 * a₁A5⁻¹ ^ 2 * (a₀A5 ^ 2 + a₀A5 * f₀A5)) /
          (a₀A5 ^ 2 * (a₀A5 * f₀A5) * (1 + a₀A5 * f₀A5)) := by
    refine ⟨?_, ?_⟩
    · rw [map_mul, T₂A5_a₀, hT2f0, h1T2H, hdT2H, hT2H, f₂A5_def]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
        poly_1_add_a₀f₀_ne_zero, poly_a₀_add_f₀_ne_zero, hS01N, hS01D]
    · rw [hT2H, a₂A5_def, f₂A5_def]
      field_simp [a₀A5_ne_zero, a₁A5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero,
        poly_1_add_a₀f₀_ne_zero, poly_a₀_add_f₀_ne_zero]
  refine ⟨?_, ?_⟩
  · simpa only [map_div₀, map_add, map_mul, map_pow, map_one] using congrArg sqQHomA5 hM.1
  · simpa only [map_div₀, map_add, map_mul, map_pow, map_one] using congrArg sqQHomA5 hM.2

/-- Base autonomous discrete KdV equation at $(l, m) = (0, 0)$ (Equation (3.32a)). -/
theorem base_A5_dKdV :
    εA5 * T₁ExtA5 (T₂ExtA5 uA5) - uA5 = εA5 / T₂ExtA5 uA5 - 1 / T₁ExtA5 uA5 := by
  have hu : uA5 = sqQHomA5 f₁A5 / (qHalfExtA5 * sqQHomA5 cA5) := by
    simp [uA5, sqQHomA5_f₁, sqQHomA5_c']
  have hT1u : T₁ExtA5 uA5 = sqQHomA5 (T₁A5 f₁A5) / (qHalfExtA5 * sqQHomA5 (T₁A5 cA5)) := by
    rw [hu]
    simp only [map_div₀, map_mul, T₁ExtA5_qHalf, T₁ExtA5_semiconj]
  have hT2u : T₂ExtA5 uA5 = sqQHomA5 (T₂A5 f₁A5) / (qHalfExtA5 * sqQHomA5 (T₂A5 cA5)) := by
    rw [hu]
    simp only [map_div₀, map_mul, T₂ExtA5_qHalf, T₂ExtA5_semiconj]
  have hT12u : T₁ExtA5 (T₂ExtA5 uA5) =
      sqQHomA5 (T₁A5 (T₂A5 f₁A5)) / (qHalfExtA5 * sqQHomA5 (T₁A5 (T₂A5 cA5))) := by
    rw [hT2u]
    simp only [map_div₀, map_mul, T₁ExtA5_qHalf, T₁ExtA5_semiconj]
  rw [hT12u, hT2u, hT1u, hu, εA5_eq_sqQ]
  simp only [T₁A5_c, T₂A5_c, map_mul, sqQHomA5_q]
  have hq : qHalfExtA5 ≠ 0 := qHalfExtA5_ne_zero
  set W1C : RatFuncA5 := 1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5
  set W1D0 : RatFuncA5 :=
    a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2 + a₀A5 * qA5 ^ 2 * cA5 ^ 2 * f₀A5
  set W1N1 : RatFuncA5 := a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₀A5 * f₁A5 + qA5 ^ 2 * cA5 ^ 2
  set S01N : RatFuncA5 := 1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)
  set S01D : RatFuncA5 := a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)
  have hW1C : W1C ≠ 0 := poly_1_cyc_ne_zero
  have hW1D0 : W1D0 ≠ 0 := poly_w1_den0_ne_zero
  have hW1N1 : W1N1 ≠ 0 := poly_w1_num1_ne_zero
  have hS01N : S01N ≠ 0 := poly_s0s1_num_ne_zero
  have hS01D : S01D ≠ 0 := poly_s0s1_den_ne_zero
  have hT1f0 : T₁A5 f₀A5 = W1D0 / (f₀A5 * W1C) := T₁A5_f₀_simp
  have hT1f1 : T₁A5 f₁A5 = qA5 ^ 2 * cA5 ^ 2 * W1C / (f₁A5 * W1N1) := T₁A5_f₁_simp
  have hT2f1 : T₂A5 f₁A5 = f₀A5 * S01N / S01D := T₂A5_f₁_simp
  have hT1_1af0 : T₁A5 (1 + a₀A5 * f₀A5) = (f₀A5 * W1C + a₀A5 * W1D0) / (f₀A5 * W1C) := by
    simp only [map_add, map_one, map_mul, T₁A5_a₀, hT1f0]
    field_simp [f₀A5_ne_zero, hW1C]
  have hT1_af0 : T₁A5 (a₀A5 + f₀A5) = (1 + a₀A5 * f₀A5) * W1N1 / (f₀A5 * W1C) := by
    simp only [map_add, T₁A5_a₀, hT1f0]
    field_simp [f₀A5_ne_zero, hW1C]
    dsimp only [W1C, W1D0, W1N1]; ring
  have hT1_prod :
      T₁A5 f₁A5 * T₁A5 (a₀A5 + f₀A5) = qA5 ^ 2 * cA5 ^ 2 * (1 + a₀A5 * f₀A5) / (f₀A5 * f₁A5) := by
    rw [hT1f1, hT1_af0]; field_simp [f₀A5_ne_zero, f₁A5_ne_zero, hW1C, hW1N1]
  have hT1_S01D : T₁A5 S01D = W1D0 * S01N / (f₀A5 * f₁A5 * W1C) := by
    change T₁A5 (a₀A5 * a₁A5 * (1 + a₀A5 * f₀A5) + f₁A5 * (a₀A5 + f₀A5)) = _
    rw [map_add, map_mul, map_mul, T₁A5_a₀, T₁A5_a₁, hT1_1af0, map_mul, hT1_prod]
    field_simp [f₀A5_ne_zero, f₁A5_ne_zero, hW1C]; dsimp only [W1C, W1D0, S01N]; ring
  have hT1_S01N :
      T₁A5 S01N =
        (f₀A5 * f₁A5 * S01N * W1C + qA5 ^ 2 * cA5 ^ 2 * S01D * W1C -
          f₀A5 * f₁A5 * S01N * W1N1) / (f₀A5 * f₁A5 * W1C) := by
    change T₁A5 (1 + a₀A5 * f₀A5 + a₀A5 * a₁A5 * f₁A5 * (a₀A5 + f₀A5)) = _
    rw [mul_assoc (a₀A5 * a₁A5) f₁A5 (a₀A5 + f₀A5), map_add, hT1_1af0, map_mul, map_mul,
      T₁A5_a₀, T₁A5_a₁, map_mul, hT1_prod]
    field_simp [f₀A5_ne_zero, f₁A5_ne_zero, hW1C]
    dsimp only [W1C, W1D0, W1N1, S01N, S01D]; ring
  have hT1T2f1 :
      T₁A5 (T₂A5 f₁A5) =
        (f₀A5 * f₁A5 * S01N * W1C + qA5 ^ 2 * cA5 ^ 2 * S01D * W1C -
          f₀A5 * f₁A5 * S01N * W1N1) / (f₀A5 * S01N * W1C) := by
    rw [hT2f1, map_div₀, map_mul, hT1f0, hT1_S01N, hT1_S01D]
    field_simp [f₀A5_ne_zero, f₁A5_ne_zero, hW1C, hW1D0, hS01N]
  have hrel :
      qA5 * (T₁A5 (T₂A5 f₁A5) / (qA5 * cA5)) - f₁A5 / cA5 =
        qA5 ^ 2 / (T₂A5 f₁A5 / cA5) - qA5 / (T₁A5 f₁A5 / (qA5 * cA5)) := by
    rw [hT1T2f1, hT2f1, hT1f1]
    field_simp [cA5_ne_zero, qA5_ne_zero, f₀A5_ne_zero, f₁A5_ne_zero, hW1C, hW1N1, hS01N, hS01D]
    ring
  have hsq := congrArg sqQHomA5 hrel
  have hq4 : (qHalfExtA5 ^ 2) ^ 2 = qHalfExtA5 ^ 4 := by ring
  simp only [map_sub, map_mul, map_div₀, map_pow, sqQHomA5_q, hq4] at hsq
  have hc_ne : sqQHomA5 cA5 ≠ 0 := by rw [sqQHomA5_c']; exact cExtA5_ne_zero
  have hf1_ne : sqQHomA5 (T₁A5 f₁A5) ≠ 0 :=
    (map_ne_zero_iff sqQHomA5 sqQHomA5.injective).mpr ((map_ne_zero T₁A5).mpr f₁A5_ne_zero)
  have hf2_ne : sqQHomA5 (T₂A5 f₁A5) ≠ 0 :=
    (map_ne_zero_iff sqQHomA5 sqQHomA5.injective).mpr ((map_ne_zero T₂A5).mpr f₁A5_ne_zero)
  calc
    qHalfExtA5 ^ 2 *
          (sqQHomA5 (T₁A5 (T₂A5 f₁A5)) / (qHalfExtA5 * (qHalfExtA5 ^ 2 * sqQHomA5 cA5))) -
        sqQHomA5 f₁A5 / (qHalfExtA5 * sqQHomA5 cA5) =
      (qHalfExtA5 ^ 2 * (sqQHomA5 (T₁A5 (T₂A5 f₁A5)) / (qHalfExtA5 ^ 2 * sqQHomA5 cA5)) -
        sqQHomA5 f₁A5 / sqQHomA5 cA5) / qHalfExtA5 := by field_simp [hq, hc_ne]
    _ = (qHalfExtA5 ^ 4 / (sqQHomA5 (T₂A5 f₁A5) / sqQHomA5 cA5) -
          qHalfExtA5 ^ 2 / (sqQHomA5 (T₁A5 f₁A5) / (qHalfExtA5 ^ 2 * sqQHomA5 cA5))) /
        qHalfExtA5 := by rw [hsq]
    _ = qHalfExtA5 ^ 2 / (sqQHomA5 (T₂A5 f₁A5) / (qHalfExtA5 * sqQHomA5 cA5)) -
          1 / (sqQHomA5 (T₁A5 f₁A5) / (qHalfExtA5 * (qHalfExtA5 ^ 2 * sqQHomA5 cA5))) := by
        field_simp [hq, hc_ne, hf1_ne, hf2_ne]

/-- Lattice parameter $\alpha_l = T_1^l(\alpha)$ (Equation (3.33a)). -/
def αA5_grid (l : ℤ) : ExtRatFuncA5 := zpowAut T₁ExtA5 l αA5
/-- Unfolding lemma for `αA5_grid`. -/
theorem αA5_grid_def (l : ℤ) : αA5_grid l = zpowAut T₁ExtA5 l αA5 := by rfl
/-- Lattice parameter $\beta_m = T_2^m(\beta)$ (Equation (3.33a)). -/
def βA5_grid (m : ℤ) : ExtRatFuncA5 := zpowAut T₂ExtA5 m βA5
/-- Unfolding lemma for `βA5_grid`. -/
theorem βA5_grid_def (m : ℤ) : βA5_grid m = zpowAut T₂ExtA5 m βA5 := by rfl
/-- Lattice solution $u_{l,m} = T_1^l T_2^m(u)$ (Equation (3.33a)). -/
def uA5_grid (l m : ℤ) : ExtRatFuncA5 := zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m uA5)
/-- Unfolding lemma for `uA5_grid`. -/
theorem uA5_grid_def (l m : ℤ) :
    uA5_grid l m = zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m uA5) := by rfl
/-- Lattice Painlevé variable $F_{l,m} = T_1^l T_2^m(F)$ (Equation (3.33b)). -/
def FA5_grid (l m : ℤ) : ExtRatFuncA5 := zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m FA5)
/-- Unfolding lemma for `FA5_grid`. -/
theorem FA5_grid_def (l m : ℤ) :
    FA5_grid l m = zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m FA5) := by rfl
/-- Lattice Painlevé variable $G_{l,m} = T_1^l T_2^m(G)$ (Equation (3.33b)). -/
def GA5_grid (l m : ℤ) : ExtRatFuncA5 := zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m GA5)
/-- Unfolding lemma for `GA5_grid`. -/
theorem GA5_grid_def (l m : ℤ) :
    GA5_grid l m = zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m GA5) := by rfl
/-- Lattice Painlevé variable $H_{l,m} = T_1^l T_2^m(H)$ (Equation (3.33b)). -/
def HA5_grid (l m : ℤ) : ExtRatFuncA5 := zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m HA5)
/-- Unfolding lemma for `HA5_grid`. -/
theorem HA5_grid_def (l m : ℤ) :
    HA5_grid l m = zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m HA5) := by rfl

/-- Explicit exponential evolution $\alpha_l = \varepsilon^l \alpha$
(Equations (2.5) and (3.33a)). -/
theorem αA5_grid_eq (l : ℤ) : αA5_grid l = εA5 ^ l * αA5 :=
  zpowAut_linear_step (pow_ne_zero 2 qHalfExtA5_ne_zero) T₁ExtA5_ε T₁ExtA5_α l

/-- Explicit exponential evolution $\beta_m = \varepsilon^m \beta$
(Equations (2.5) and (3.33a)). -/
theorem βA5_grid_eq (m : ℤ) : βA5_grid m = εA5 ^ m * βA5 :=
  zpowAut_linear_step (pow_ne_zero 2 qHalfExtA5_ne_zero) T₂ExtA5_ε T₂ExtA5_β m

private def shiftExtA5 (l m : ℤ) : ExtRatFuncA5 ≃+* ExtRatFuncA5 :=
  compAut (zpowAut T₁ExtA5 l) (zpowAut T₂ExtA5 m)

private lemma shiftExtA5_apply (l m : ℤ) (x : ExtRatFuncA5) :
    shiftExtA5 l m x = zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m x) := by
  rw [shiftExtA5, compAut_apply]

private lemma shiftExtA5_T₁ (l m : ℤ) (x : ExtRatFuncA5) :
    shiftExtA5 l m (T₁ExtA5 x) = shiftExtA5 (l + 1) m x := by
  rw [shiftExtA5_apply, shiftExtA5_apply, zpowAut_shift_l T₁ExtA5_comm_T₂ExtA5 l m x]

private lemma shiftExtA5_T₂ (l m : ℤ) (x : ExtRatFuncA5) :
    shiftExtA5 l m (T₂ExtA5 x) = shiftExtA5 l (m + 1) x := by
  have h := zpowAut_shift_l (g := T₂ExtA5) (h := T₂ExtA5) rfl m 0 x
  simp only [zpowAut_zero, RingEquiv.refl_apply] at h
  rw [shiftExtA5_apply, shiftExtA5_apply, ← h]

private lemma shiftExtA5_α (l m : ℤ) : shiftExtA5 l m αA5 = εA5 ^ l * αA5 := by
  rw [shiftExtA5_apply, zpowAut_fixed T₂ExtA5_α, ← αA5_grid_def, αA5_grid_eq]
private lemma shiftExtA5_β (l m : ℤ) : shiftExtA5 l m βA5 = εA5 ^ m * βA5 := by
  rw [shiftExtA5_apply, ← βA5_grid_def, βA5_grid_eq, map_mul, map_zpow₀,
    zpowAut_fixed T₁ExtA5_ε, zpowAut_fixed T₁ExtA5_β]
private lemma shiftExtA5_γ (l m : ℤ) : shiftExtA5 l m γA5 = γA5 := by
  rw [shiftExtA5_apply, zpowAut_fixed T₂ExtA5_γ, zpowAut_fixed T₁ExtA5_γ]
private lemma shiftExtA5_ε (l m : ℤ) : shiftExtA5 l m εA5 = εA5 := by
  rw [shiftExtA5_apply, zpowAut_fixed T₂ExtA5_ε, zpowAut_fixed T₁ExtA5_ε]
private lemma shiftExtA5_qHalf (l m : ℤ) : shiftExtA5 l m qHalfExtA5 = qHalfExtA5 := by
  rw [shiftExtA5_apply, zpowAut_fixed T₂ExtA5_qHalf, zpowAut_fixed T₁ExtA5_qHalf]
private lemma shiftExtA5_u (l m : ℤ) : shiftExtA5 l m uA5 = uA5_grid l m := by
  rw [shiftExtA5_apply, uA5_grid_def]
private lemma shiftExtA5_F (l m : ℤ) : shiftExtA5 l m FA5 = FA5_grid l m := by
  rw [shiftExtA5_apply, FA5_grid_def]
private lemma shiftExtA5_G (l m : ℤ) : shiftExtA5 l m GA5 = GA5_grid l m := by
  rw [shiftExtA5_apply, GA5_grid_def]
private lemma shiftExtA5_H (l m : ℤ) : shiftExtA5 l m HA5 = HA5_grid l m := by
  rw [shiftExtA5_apply, HA5_grid_def]

/-- Formula $u_{l,m} = (\varepsilon^{1/2} \gamma G_{l,m}) / \alpha_l$ matching Theorem 2.2 (ii)
(Equations (3.32d) and (2.10)). -/
theorem uA5_grid_formula (l m : ℤ) :
    uA5_grid l m = (qHalfExtA5 * γA5 * GA5_grid l m) / (εA5 ^ l * αA5) := by
  simpa only [map_div₀, map_mul, shiftExtA5_qHalf, shiftExtA5_γ, shiftExtA5_α,
    shiftExtA5_u, shiftExtA5_G] using
    congrArg (shiftExtA5 l m) base_A5_u_formula

/-- The lattice triple `(FA5_grid, GA5_grid, HA5_grid)` solves the $A_5^{(1)}$-surface type
discrete Painlevé system `IsA5TranscendentSystem εA5 αA5 βA5 γA5`
(Equations (3.32b)–(3.32d) and (2.6)–(2.8)). -/
theorem isA5TranscendentSystem_grid :
    IsA5TranscendentSystem εA5 αA5 βA5 γA5 FA5_grid GA5_grid HA5_grid where
  sysL := (isA5SystemL_iff _ _ _ _ _ _).mpr fun l m ↦ by
    obtain ⟨h1, h2, h3⟩ := base_A5_systemL; refine ⟨?_, ?_, ?_⟩
    · simpa only [map_div₀, map_add, map_mul, map_pow, map_one, shiftExtA5_T₁,
        shiftExtA5_β, shiftExtA5_F, shiftExtA5_G, shiftExtA5_H] using
        congrArg (shiftExtA5 l m) h1
    · simpa only [map_div₀, map_add, map_mul, map_pow, map_one, shiftExtA5_T₁,
        shiftExtA5_γ, shiftExtA5_F, shiftExtA5_G, shiftExtA5_H] using
        congrArg (shiftExtA5 l m) h2
    · simpa only [map_div₀, map_add, map_mul, map_pow, map_one, shiftExtA5_T₁,
        shiftExtA5_ε, shiftExtA5_γ, shiftExtA5_β, shiftExtA5_F, shiftExtA5_G,
        shiftExtA5_H] using congrArg (shiftExtA5 l m) h3
  sysM := (isA5SystemM_iff _ _ _ _ _ _).mpr fun l m ↦ by
    obtain ⟨h1, h2⟩ := base_A5_systemM; refine ⟨?_, ?_⟩
    · simpa only [map_div₀, map_add, map_mul, map_pow, map_one, shiftExtA5_T₂,
        shiftExtA5_α, shiftExtA5_β, shiftExtA5_γ, shiftExtA5_F, shiftExtA5_H] using
        congrArg (shiftExtA5 l m) h1
    · simpa only [map_div₀, map_add, map_mul, map_pow, map_one, shiftExtA5_T₂,
        shiftExtA5_α, shiftExtA5_β, shiftExtA5_γ, shiftExtA5_F, shiftExtA5_H] using
        congrArg (shiftExtA5 l m) h2
  relH l m := by
    simpa only [map_div₀, map_mul, map_pow, shiftExtA5_α, shiftExtA5_F, shiftExtA5_G,
      shiftExtA5_H] using congrArg (shiftExtA5 l m) base_A5_FGH

/-- The lattice function `uA5_grid` solves the autonomous discrete KdV equation
`isAutonomousDKdV εA5 uA5_grid` (Equations (3.32a), (3.33a), and (1.1)). -/
theorem isAutonomousDKdV_uA5_grid : isAutonomousDKdV εA5 uA5_grid := by
  rw [isAutonomousDKdV_iff]
  intro l m
  have h12 : shiftExtA5 l m (T₁ExtA5 (T₂ExtA5 uA5)) = uA5_grid (l + 1) (m + 1) := by
    rw [shiftExtA5_T₁, shiftExtA5_T₂, shiftExtA5_u]
  simpa only [map_sub, map_mul, map_div₀, map_one, shiftExtA5_ε, h12,
    shiftExtA5_T₂, shiftExtA5_T₁, shiftExtA5_u] using
    congrArg (shiftExtA5 l m) base_A5_dKdV

/-- **Lemma 2.1 (ii) (Birational Commutativity)**: For all $(l, m) \in \mathbb{Z}^2$, the
translations $T_1^l$ and $T_2^m$ commute on $(F, G, H)$, so $F_{l,m}, G_{l,m}, H_{l,m}$ are
uniquely defined rational functions independent of path order (Section 3.2). -/
theorem lemma_dPtranscendents_ii_commutativity (l m : ℤ) :
    zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m FA5) = zpowAut T₂ExtA5 m (zpowAut T₁ExtA5 l FA5) ∧
      zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m GA5) = zpowAut T₂ExtA5 m (zpowAut T₁ExtA5 l GA5) ∧
      zpowAut T₁ExtA5 l (zpowAut T₂ExtA5 m HA5) = zpowAut T₂ExtA5 m (zpowAut T₁ExtA5 l HA5) :=
  ⟨by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁ExtA5_comm_T₂ExtA5 l m) FA5,
   by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁ExtA5_comm_T₂ExtA5 l m) GA5,
   by simpa only [compAut_apply] using
        DFunLike.congr_fun (zpowAut_comm T₁ExtA5_comm_T₂ExtA5 l m) HA5⟩

end SquareRootExtensionAndPainleveA5

end Papers.arxiv_2503_06013

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Santanu Tantubay,
   "Representations of Hamiltonian Lie algebras", arXiv:2503.00749,
   https://arxiv.org/abs/2503.00749, DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00749.PolynomialOperators

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Irreducibility of Shen–Larsson Modules Outside Fundamental Representations

This module completes the formalization of Section 3 (Proof of Theorem `\label{thm1}`) of
Vyacheslav Futorny and Santanu Tantubay, *Representations of Hamiltonian Lie algebras*
(`arXiv:2503.00749v3`, `Type_H.tex`), under standard Lean axioms.

Given an irreducible `sp (Fin n) ℂ`-module `V` (finite- or infinite-dimensional) and shift
parameters `α, β : Fin n ⊕ Fin n → ℂ`, we prove that `ShenLarsson n α β V` is irreducible as a
`HamiltonianLie n`-module whenever `V` is not isomorphic to any of the finite-dimensional
fundamental representations `V(δ_k)` (`0 ≤ k ≤ n`, with `δ_0 = 0`), modeled canonically as
`TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)`.

## Main declarations

* `Papers.arxiv_2503_00749.iInf_weightSlice_ne_bot_of_ne_bot`: Claim (1), proving that
  `⨅ r, weightSlice P r ≠ ⊥` for any nonzero `HamiltonianLie n`-submodule `P ≤ ShenLarsson n α β V`
  when `V` is not isomorphic to any `V(δ_k)`.
* `Papers.arxiv_2503_00749.lie_mem_iInf_weightSlice`: Claim (2), proving that
  `⨅ r, weightSlice P r` is invariant under the `sp (Fin n) ℂ`-action on `V`.
* `Papers.arxiv_2503_00749.isIrreducible_shenLarsson`,
  `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_of_not_exists`: Theorem `\label{thm1}`.
* `Papers.arxiv_2503_00749.subcase2_counterexample_weight_eval`,
  `Papers.arxiv_2503_00749.subcase2_counterexample_rootVecDiff_sq_eq_zero`: concrete
  counterexample on `V(δ₁ + δ₂)` over `sp (Fin 3) ℂ` to the intermediate step in Section 3 Case II
  Subcase 2.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`), Section 3:
* Claim (1) (lines 239–270): `iInf_weightSlice_ne_bot_of_ne_bot` (Case I: infinite-dimensional `V`;
  Case II: finite-dimensional `V` not isomorphic to `V(δ_k)`).
* Claim (2) and Theorem `\label{thm1}` (lines 139–141, 273–278): `lie_mem_iInf_weightSlice`,
  `isIrreducible_shenLarsson`, `isIrreducible_shenLarsson_of_not_exists`.

## Formalization notes

Theorem `\label{thm1}` holds as stated. In the proof of Case II (`Type_H.tex`, line 268), Subcase 2
considers a dominant integral weight `λ = ∑_{j=1}^q a_{i_j} δ_{i_j}` with `q ≥ 2` and `i_q < n` and
writes `λ(h_{i_1} - h_{i_q}) = ∑_{j=1}^q a_{i_j} ≥ 2` to conclude `X_{ε_{i_q} - ε_{i_1}}^2 v_λ ≠ 0`.
Because `δ_{i_q}` contributes to both `h_{i_1}` and `h_{i_q}`, the pairing is in fact
`∑_{j=1}^{q-1} a_{i_j}`: for `n = 3` and `λ = δ₁ + δ₂` (`q = 2, i₁ = 1 < i₂ = 2 < 3`),
`subcase2_counterexample_weight_eval` and `subcase2_counterexample_rootVecDiff_sq_eq_zero` show
`(δ₁ + δ₂)(h₁ - h₂) = 1` and `X_{ε₂ - ε₁}^2 v_λ = 0`. In addition, line 247 omits single-support
weights `a_{i_1} δ_{i_1}` with `a_{i_1} ≥ 2`. Both cases are handled uniformly by Subcase 1's
argument at `2ε_{i_1}`, since `λ(h_{i_1}) = ∑_{k=1}^n a_k ≥ 2` holds unconditionally for the
smallest active index `i_1`. See `Papers/arxiv_2503_00749/README.md`.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix LieAlgebra LieModule Module MvPolynomial
open LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Nonvanishing of the Common Weight Slice -/

section ClaimOne

variable {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]

private lemma deg4Op_mem_iInf_weightSlice
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    {k : Fin n ⊕ Fin n → ℤ} {v : V} (hv : v ∈ weightSlice P k)
    {a : (Fin n ⊕ Fin n) →₀ ℕ} (ha : 4 ≤ ∑ x : Fin n ⊕ Fin n, a x) :
    deg4Op V a v ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r := by
  rw [Submodule.mem_iInf]
  intro r
  have heval : ∀ s : Fin n ⊕ Fin n → ℤ,
      (∑ idx : PolyG2Idx n, eval (fun j ↦ (s j : ℂ)) (g2Poly (r - k) k α idx) • g2Op V idx) v ∈
        weightSlice P r := fun s ↦ by
    rw [show (fun j : Fin n ⊕ Fin n ↦ (s j : ℂ)) = intToComplex s from
        (funext (intToComplex_apply s)).symm, ← g2Eval_apply, mem_weightSlice]
    have hact : ⁅hamGen n ((r - k) - s), ⁅hamGen n s, tmulMonomial v k⁆⁆ ∈ P :=
      P.lie_mem (P.lie_mem (mem_weightSlice.mp hv))
    rwa [lie_hamGen_lie_hamGen_tmulMonomial_eq_g2, show k + (r - k) = r by abel] at hact
  have hmem := sum_coeff_smul_apply_mem_of_forall_eval_int_mem
    Finset.univ (g2Poly (r - k) k α) (g2Op V) heval a
  rwa [deg4_g2Poly_coeff_eq ha V] at hmem

private lemma forall_exists_pow_toEnd_smul_eq_zero {x : sp (Fin n) ℂ} (c : ℂ)
    (h : ∀ m : V, ∃ k : ℕ, ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V x) ^ k) m = 0) :
    ∀ m : V, ∃ k : ℕ, ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V (c • x)) ^ k) m = 0 := fun m ↦ by
  obtain ⟨k, hk⟩ := h m
  exact ⟨k, by simp [smul_pow, hk]⟩

private lemma locallyNilpotent_of_pow_eq_zero [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    {αr : (diagCartan n ℂ).root} {x : sp (Fin n) ℂ}
    (hx : x ∈ rootSpace (diagCartan n ℂ) (αr : diagCartan n ℂ → ℂ))
    {w : V} (hw : w ≠ 0) {k : ℕ}
    (hk : ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V x) ^ k) w = 0) :
    ∀ m : V, ∃ l : ℕ, ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V x) ^ l) m = 0 := by
  rcases root_vector_injective_or_locallyNilpotent (V := V) hx with hinj | hloc
  · exfalso
    have hpow : Function.Injective ⇑((LieModule.toEnd ℂ (sp (Fin n) ℂ) V x) ^ k) := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hinj.iterate k
    exact hw (hpow (by rw [hk, map_zero]))
  · exact hloc

private lemma pow_four_eq_zero_of_commute {A B C : Module.End ℂ V} {v : V}
    (hcAB : Commute (A ^ 2) B) (hcAC : Commute (A ^ 2) C) (hcBC : Commute B C)
    (hC2 : (C ^ 2) v = 0) (hA2 : (A ^ 2) v = -((1 : ℂ) / 2) • (B * C) v) :
    (A ^ 4) v = 0 := by
  have h4 : A ^ 4 = A ^ 2 * A ^ 2 := by rw [← pow_add]
  have hcomm1 : (A ^ 2) ((B * C) v) = (B * C) ((A ^ 2) v) := by
    change (A ^ 2 * (B * C)) v = (B * C * A ^ 2) v
    rw [← mul_assoc, hcAB.eq, mul_assoc, hcAC.eq, ← mul_assoc]
  have hcomm2 : (B * C) ((B * C) v) = (B ^ 2) ((C ^ 2) v) := by
    change (B * C * (B * C)) v = (B ^ 2 * C ^ 2) v
    rw [mul_assoc B, ← mul_assoc C, hcBC.symm.eq, mul_assoc, ← mul_assoc B, ← pow_two, ← pow_two]
  rw [h4, mul_apply_eq_comp]
  conv_lhs => arg 2; rw [hA2]
  rw [map_smul, hcomm1, hA2, map_smul, smul_smul, hcomm2, hC2, map_zero, smul_zero]

private lemma coe_root_eq_of_toLinear_eq {αr : (diagCartan n ℂ).root}
    {φ : Dual ℂ (diagCartan n ℂ)} (hαr : (αr.1 : Dual ℂ (diagCartan n ℂ)) = φ) :
    (αr : diagCartan n ℂ → ℂ) = ⇑φ :=
  funext fun h ↦ by rw [hαr]

private lemma commonSlice_ne_bot_of_not_finiteDimensional
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V] (hinf : ¬ FiniteDimensional ℂ V)
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) (hP : P ≠ ⊥) :
    (⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r) ≠ ⊥ := by
  classical
  obtain ⟨k, v, hv0, hvP⟩ := exists_ne_zero_weightSlice_of_ne_bot P hP
  by_contra hbot
  have hzero : ∀ {a : (Fin n ⊕ Fin n) →₀ ℕ}, (4 ≤ ∑ x : Fin n ⊕ Fin n, a x) → deg4Op V a v = 0 :=
    fun ha ↦ (Submodule.mem_bot ℂ).mp (hbot ▸ deg4Op_mem_iInf_weightSlice P hvP ha)
  set φ : sp (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V := LieModule.toEnd ℂ (sp (Fin n) ℂ) V
  have hsum4 (x : Fin n ⊕ Fin n) :
      4 ≤ ∑ z : Fin n ⊕ Fin n, (4 • Finsupp.single x 1 : (Fin n ⊕ Fin n) →₀ ℕ) z := by simp
  have hsum22 (x y : Fin n ⊕ Fin n) :
      4 ≤ ∑ z : Fin n ⊕ Fin n,
        (2 • Finsupp.single x 1 + 2 • Finsupp.single y 1 : (Fin n ⊕ Fin n) →₀ ℕ) z := by
    simp [Finset.sum_add_distrib]
  have hsum31 (x y : Fin n ⊕ Fin n) :
      4 ≤ ∑ z : Fin n ⊕ Fin n,
        (3 • Finsupp.single x 1 + Finsupp.single y 1 : (Fin n ⊕ Fin n) →₀ ℕ) z := by
    simp [Finset.sum_add_distrib]
  have hpos_self (i : Fin n) : (φ (rootVecPosSum n ℂ i i) ^ 2) v = 0 := by
    have hz := hzero (hsum4 (.inl i))
    rw [deg4Coeff_inl_pow_four, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hneg_self (i : Fin n) : (φ (rootVecNegSum n ℂ i i) ^ 2) v = 0 := by
    have hz := hzero (hsum4 (.inr i))
    rw [deg4Coeff_inr_pow_four, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hpos_pair {i j : Fin n} (hij : i < j) : (φ (rootVecPosSum n ℂ i j) ^ 4) v = 0 := by
    have hz := hzero (hsum22 (.inl i) (.inl j))
    rw [deg4Coeff_inl_sq_inl_sq V hij, LinearMap.add_apply, LinearMap.smul_apply] at hz
    exact pow_four_eq_zero_of_commute
      ((commute_toEnd_of_lie_eq_zero (lie_rootVecPosSum_rootVecPosSum n ℂ i j i i)).pow_left 2)
      ((commute_toEnd_of_lie_eq_zero (lie_rootVecPosSum_rootVecPosSum n ℂ i j j j)).pow_left 2)
      (commute_toEnd_of_lie_eq_zero (lie_rootVecPosSum_rootVecPosSum n ℂ i i j j))
      (hpos_self j) (by simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz)
  have hneg_pair {i j : Fin n} (hij : i < j) : (φ (rootVecNegSum n ℂ i j) ^ 4) v = 0 := by
    have hz := hzero (hsum22 (.inr i) (.inr j))
    rw [deg4Coeff_inr_sq_inr_sq V hij, LinearMap.add_apply, LinearMap.smul_apply] at hz
    exact pow_four_eq_zero_of_commute
      ((commute_toEnd_of_lie_eq_zero (lie_rootVecNegSum_rootVecNegSum n ℂ i j j j)).pow_left 2)
      ((commute_toEnd_of_lie_eq_zero (lie_rootVecNegSum_rootVecNegSum n ℂ i j i i)).pow_left 2)
      (commute_toEnd_of_lie_eq_zero (lie_rootVecNegSum_rootVecNegSum n ℂ j j i i))
      (hneg_self i) (by simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz)
  have hloc : ∀ (αr : (diagCartan n ℂ).root) (x : sp (Fin n) ℂ),
      x ∈ rootSpace (diagCartan n ℂ) (αr : diagCartan n ℂ → ℂ) →
      ∀ m : V, ∃ k : ℕ, (φ x ^ k) m = 0 := by
    intro αr x hx
    rcases root_eq_diff_or_posSum_or_negSum n ℂ αr with
      ⟨i, j, hij, hαr⟩ | ⟨i, j, hαr⟩ | ⟨i, j, hαr⟩
    · have hcoe := coe_root_eq_of_toLinear_eq hαr
      have hspan := rootSpace_diff_eq_span n ℂ hij
      have hx' : x ∈ (rootSpace (diagCartan n ℂ)
          (eps n ℂ i - eps n ℂ j : Dual ℂ _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n ℂ) (eps n ℂ i - eps n ℂ j : Dual ℂ _)
        rwa [← hcoe]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
      refine forall_exists_pow_toEnd_smul_eq_zero c ?_
      have hroot : rootVecDiff n ℂ i j ∈
          rootSpace (diagCartan n ℂ) (αr : diagCartan n ℂ → ℂ) := by
        rw [hcoe]; exact rootVecDiff_mem_rootSpace n ℂ i j
      by_cases hxi : φ (rootVecPosSum n ℂ i i) v = 0
      · have hz := hzero (hsum22 (.inl i) (.inr j))
        rw [deg4Coeff_inl_sq_inr_sq V hij, LinearMap.sub_apply, LinearMap.smul_apply,
          mul_apply_eq_comp, hxi, map_zero, smul_zero, sub_zero] at hz
        exact locallyNilpotent_of_pow_eq_zero hroot hv0 hz
      · have hz := hzero (hsum31 (.inl i) (.inr j))
        rw [deg4Coeff_inl_cube_inr V hij, LinearMap.neg_apply, mul_apply_eq_comp,
          neg_eq_zero] at hz
        exact locallyNilpotent_of_pow_eq_zero hroot hxi (k := 1) (by rw [pow_one]; exact hz)
    · have hcoe := coe_root_eq_of_toLinear_eq hαr
      have hspan := rootSpace_posSum_eq_span n ℂ i j
      have hx' : x ∈ (rootSpace (diagCartan n ℂ)
          (eps n ℂ i + eps n ℂ j : Dual ℂ _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n ℂ) (eps n ℂ i + eps n ℂ j : Dual ℂ _)
        rwa [← hcoe]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
      refine forall_exists_pow_toEnd_smul_eq_zero c ?_
      have hroot : rootVecPosSum n ℂ i j ∈
          rootSpace (diagCartan n ℂ) (αr : diagCartan n ℂ → ℂ) := by
        rw [hcoe]; exact rootVecPosSum_mem_rootSpace n ℂ i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hpos_pair hij)
      · exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hpos_self i)
      · rw [rootVecPosSum_comm] at hroot ⊢
        exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hpos_pair hji)
    · have hcoe := coe_root_eq_of_toLinear_eq hαr
      have hspan := rootSpace_negSum_eq_span n ℂ i j
      have hx' : x ∈ (rootSpace (diagCartan n ℂ)
          (-(eps n ℂ i + eps n ℂ j) : Dual ℂ _)).toSubmodule := by
        change x ∈ rootSpace (diagCartan n ℂ) (-(eps n ℂ i + eps n ℂ j) : Dual ℂ _)
        rwa [← hcoe]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
      refine forall_exists_pow_toEnd_smul_eq_zero c ?_
      have hroot : rootVecNegSum n ℂ i j ∈
          rootSpace (diagCartan n ℂ) (αr : diagCartan n ℂ → ℂ) := by
        rw [hcoe]; exact rootVecNegSum_mem_rootSpace n ℂ i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hneg_pair hij)
      · exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hneg_self i)
      · rw [rootVecNegSum_comm] at hroot ⊢
        exact locallyNilpotent_of_pow_eq_zero hroot hv0 (hneg_pair hji)
  exact hinf ((finiteDimensional_iff_forall_root_locallyNilpotent (diagCartan n ℂ)).mpr hloc)

private lemma lie_rootVecDiff_consecutive {a b c : Fin n} (hac : a ≠ c) :
    ⁅rootVecDiff n ℂ a b, rootVecDiff n ℂ b c⁆ = rootVecDiff n ℂ a c := by
  apply Subtype.ext
  change (rootVecDiff n ℂ a b).1 * (rootVecDiff n ℂ b c).1 -
    (rootVecDiff n ℂ b c).1 * (rootVecDiff n ℂ a b).1 = (rootVecDiff n ℂ a c).1
  simp [sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hac, hac.symm]

private lemma lie_rootVecDiff_rootVecPosSum_self (i j : Fin n) :
    ⁅rootVecDiff n ℂ i j, rootVecPosSum n ℂ j j⁆ = (2 : ℂ) • rootVecPosSum n ℂ i j := by
  apply Subtype.ext
  change (rootVecDiff n ℂ i j).1 * (rootVecPosSum n ℂ j j).1 -
    (rootVecPosSum n ℂ j j).1 * (rootVecDiff n ℂ i j).1 = (2 : ℂ) • (rootVecPosSum n ℂ i j).1
  simp [sub_mul, mul_sub, add_mul, mul_add, Matrix.single_mul_single_of_ne, two_smul]
  abel

omit [Module ℂ V] [LieModule ℂ (sp (Fin n) ℂ) V] in
private lemma lie_rootVecDiff_eq_zero_of_consecutive {v : V}
    (hstep : ∀ j : Fin n, ∀ h : j.val + 1 < n, ⁅rootVecDiff n ℂ j ⟨j.val + 1, h⟩, v⁆ = 0) :
    ∀ {i j : Fin n}, i < j → ⁅rootVecDiff n ℂ i j, v⁆ = 0 := by
  intro i j hij
  suffices ∀ d : ℕ, ∀ {a b : Fin n}, a.val < b.val → b.val - a.val = d →
      ⁅rootVecDiff n ℂ a b, v⁆ = 0 from this (j.val - i.val) hij rfl
  intro d
  induction d with
  | zero => intro a b hab hd; omega
  | succ d ih =>
    intro a b hab hd
    by_cases hd0 : d = 0
    · subst hd0
      have hlt : a.val + 1 < n := by have := b.isLt; omega
      have hbeq : (⟨a.val + 1, hlt⟩ : Fin n) = b := Fin.ext (by simp; omega)
      subst hbeq
      exact hstep a hlt
    · have hlt : a.val + 1 < n := by have := b.isLt; omega
      let m : Fin n := ⟨a.val + 1, hlt⟩
      rw [← lie_rootVecDiff_consecutive (a := a) (b := m) (c := b) (by intro heq; subst heq; omega),
        lie_lie, hstep a hlt, ih (by simp [m]; omega) (by simp [m]; omega), lie_zero, lie_zero,
        sub_zero]

private lemma isHighestWeightVector_of_simple_lie_eq_zero
    {lam : Dual ℂ (diagCartan n ℂ)} {v : V} (hv0 : v ≠ 0)
    (hcartan : ∀ x : diagCartan n ℂ, ⁅(x : sp (Fin n) ℂ), v⁆ = lam x • v)
    (hposLong : ∀ i : Fin n, ⁅rootVecPosSum n ℂ i i, v⁆ = 0)
    (hstep : ∀ j : Fin n, ∀ h : j.val + 1 < n, ⁅rootVecDiff n ℂ j ⟨j.val + 1, h⟩, v⁆ = 0) :
    TauCeti.IsHighestWeightVector (spBase n ℂ) lam v := by
  refine TauCeti.isHighestWeightVector_of_forall_rootSpace hv0 hcartan fun α hα x hx ↦ ?_
  rw [mem_posRoots_spBase_iff] at hα
  have hdiff : ∀ {i j : Fin n}, i < j → ⁅rootVecDiff n ℂ i j, v⁆ = 0 :=
    lie_rootVecDiff_eq_zero_of_consecutive hstep
  rcases hα with ⟨i, j, hij, hα⟩ | ⟨i, j, hij, hα⟩
  · have hspan := rootSpace_diff_eq_span n ℂ hij.ne
    have hx' : x ∈ (rootSpace (diagCartan n ℂ)
        (eps n ℂ i - eps n ℂ j : Dual ℂ _)).toSubmodule := by
      change x ∈ rootSpace (diagCartan n ℂ) (eps n ℂ i - eps n ℂ j : Dual ℂ _)
      rw [← hα]; exact hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
    rw [smul_lie, hdiff hij, smul_zero]
  · have hspan := rootSpace_posSum_eq_span n ℂ i j
    have hx' : x ∈ (rootSpace (diagCartan n ℂ)
        (eps n ℂ i + eps n ℂ j : Dual ℂ _)).toSubmodule := by
      change x ∈ rootSpace (diagCartan n ℂ) (eps n ℂ i + eps n ℂ j : Dual ℂ _)
      rw [← hα]; exact hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
    rw [smul_lie]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [hposLong, smul_zero]
    · have hl : ⁅(2 : ℂ) • rootVecPosSum n ℂ i j, v⁆ = 0 := by
        rw [← lie_rootVecDiff_rootVecPosSum_self i j, lie_lie, hdiff hlt, hposLong j,
          lie_zero, lie_zero, sub_zero]
      rw [smul_lie] at hl
      rw [(smul_eq_zero.mp hl).resolve_left two_ne_zero, smul_zero]

private lemma lieModuleProjection_of_mem_weightSpace [DecidableEq (Weight ℂ (diagCartan n ℂ) V)]
    (hint : DirectSum.IsInternal fun χ : Weight ℂ (diagCartan n ℂ) V ↦
      (weightSpace V (χ : diagCartan n ℂ → ℂ)).toSubmodule)
    (χ₀ : Weight ℂ (diagCartan n ℂ) V) {ψ : diagCartan n ℂ → ℂ} {y : V}
    (hy : y ∈ weightSpace V ψ) (hne : ψ ≠ (χ₀ : diagCartan n ℂ → ℂ)) :
    hint.lieModuleProjection χ₀ y = 0 := by
  by_cases hbot : genWeightSpace V ψ = ⊥
  · have hymem := weightSpace_le_genWeightSpace _ _ hy
    rw [hbot, LieSubmodule.mem_bot] at hymem
    rw [hymem, map_zero]
  · exact hint.lieModuleProjection_apply_of_ne (j := ⟨ψ, hbot⟩)
      (fun h ↦ hne (congrArg (fun χ : Weight ℂ (diagCartan n ℂ) V ↦ (χ : diagCartan n ℂ → ℂ)) h))
      ⟨y, hy⟩

private lemma exists_weight_and_height
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ : Weight ℂ (diagCartan n ℂ) V) :
    ∃ (ν : Dual ℂ (diagCartan n ℂ)) (m : ℕ),
      ν ∈ TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n ℂ)) (spBase n ℂ) ∧
      ((lam - ν : Dual ℂ (diagCartan n ℂ)) : diagCartan n ℂ → ℂ) = (χ : diagCartan n ℂ → ℂ) ∧
      spHeight n ℂ ν = (m : ℂ) ∧ (m = 0 ↔ ν = 0) := by
  obtain ⟨ν, hν, hEq⟩ :=
    TauCeti.exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      hv₀ hgen χ.genWeightSpace_ne_bot
  obtain ⟨m, hm, hm0⟩ := exists_nat_spHeight_of_mem_posRootCone n ℂ hν
  exact ⟨ν, m, hν, hEq, hm, hm0⟩

private noncomputable def weightHt
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ : Weight ℂ (diagCartan n ℂ) V) : ℕ :=
  (exists_weight_and_height lam hv₀ hgen χ).choose_spec.choose

private lemma weightHt_spec
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ : Weight ℂ (diagCartan n ℂ) V) :
    ∃ ν : Dual ℂ (diagCartan n ℂ),
      ν ∈ TauCeti.posRootCone (IsKilling.rootSystem (diagCartan n ℂ)) (spBase n ℂ) ∧
      ((lam - ν : Dual ℂ (diagCartan n ℂ)) : diagCartan n ℂ → ℂ) = (χ : diagCartan n ℂ → ℂ) ∧
      spHeight n ℂ ν = (weightHt lam hv₀ hgen χ : ℂ) ∧
      (weightHt lam hv₀ hgen χ = 0 ↔ ν = 0) :=
  ⟨_, (exists_weight_and_height lam hv₀ hgen χ).choose_spec.choose_spec⟩

private lemma weightHt_eq_zero_iff
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ : Weight ℂ (diagCartan n ℂ) V) :
    weightHt lam hv₀ hgen χ = 0 ↔ (χ : diagCartan n ℂ → ℂ) = (lam : diagCartan n ℂ → ℂ) := by
  obtain ⟨ν, _, hEq, _, hm0⟩ := weightHt_spec lam hv₀ hgen χ
  rw [hm0]
  refine ⟨by rintro rfl; rw [sub_zero] at hEq; exact hEq.symm, fun hlam ↦ ?_⟩
  have h0 : lam - (lam - ν) = 0 := sub_eq_zero.mpr (DFunLike.coe_injective (hEq.trans hlam)).symm
  simpa only [sub_sub_cancel] using h0

private lemma weightHt_shift
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ₁ χ₂ : Weight ℂ (diagCartan n ℂ) V) (δ : Dual ℂ (diagCartan n ℂ))
    (hshift : (χ₂ : diagCartan n ℂ → ℂ) = ⇑δ + (χ₁ : diagCartan n ℂ → ℂ)) :
    (weightHt lam hv₀ hgen χ₁ : ℂ) = (weightHt lam hv₀ hgen χ₂ : ℂ) + spHeight n ℂ δ := by
  obtain ⟨ν₁, _, hEq₁, hht₁, _⟩ := weightHt_spec lam hv₀ hgen χ₁
  obtain ⟨ν₂, _, hEq₂, hht₂, _⟩ := weightHt_spec lam hv₀ hgen χ₂
  have hlin : lam - ν₂ = δ + (lam - ν₁) := DFunLike.coe_injective (by
    change ((lam - ν₂ : Dual ℂ _) : diagCartan n ℂ → ℂ) = ⇑δ + ((lam - ν₁ : Dual ℂ _) : _)
    rw [hEq₁, hEq₂, hshift])
  have hν : ν₁ = ν₂ + δ := by
    calc
      ν₁ = lam - (δ + (lam - ν₁)) + δ := by abel
      _ = lam - (lam - ν₂) + δ := by rw [← hlin]
      _ = ν₂ + δ := by abel
  rw [← hht₁, hν, map_add, hht₂]

private lemma weightHt_add_eps_two
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ₁ χ₂ : Weight ℂ (diagCartan n ℂ) V) (i : Fin n)
    (hshift : (χ₂ : diagCartan n ℂ → ℂ) = ⇑(eps n ℂ i + eps n ℂ i) + (χ₁ : diagCartan n ℂ → ℂ)) :
    weightHt lam hv₀ hgen χ₂ + (2 * n - 2 * i.val - 1) = weightHt lam hv₀ hgen χ₁ := by
  have hC := weightHt_shift lam hv₀ hgen χ₁ χ₂ (eps n ℂ i + eps n ℂ i) hshift
  rw [spHeight_eps_add] at hC
  have hZ : (weightHt lam hv₀ hgen χ₁ : ℤ) =
      (weightHt lam hv₀ hgen χ₂ : ℤ) + (2 * (n : ℤ) - (i.val + i.val) - 1) := by exact_mod_cast hC
  have hi := i.isLt
  omega

private lemma weightHt_sub_eps_two
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ₁ χ₂ : Weight ℂ (diagCartan n ℂ) V) (i : Fin n)
    (hshift : (χ₂ : diagCartan n ℂ → ℂ) =
      ⇑(-(eps n ℂ i + eps n ℂ i)) + (χ₁ : diagCartan n ℂ → ℂ)) :
    weightHt lam hv₀ hgen χ₂ = weightHt lam hv₀ hgen χ₁ + (2 * n - 2 * i.val - 1) := by
  have hC := weightHt_shift lam hv₀ hgen χ₁ χ₂ (-(eps n ℂ i + eps n ℂ i)) hshift
  rw [map_neg, spHeight_eps_add] at hC
  have hZ : (weightHt lam hv₀ hgen χ₁ : ℤ) =
      (weightHt lam hv₀ hgen χ₂ : ℤ) - (2 * (n : ℤ) - (i.val + i.val) - 1) := by exact_mod_cast hC
  have hi := i.isLt
  omega

private lemma weightHt_add_simpleDiff
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (χ₁ χ₂ : Weight ℂ (diagCartan n ℂ) V) (j : Fin n) (hj : j.val + 1 < n)
    (hshift : (χ₂ : diagCartan n ℂ → ℂ) =
      ⇑(eps n ℂ j - eps n ℂ ⟨j.val + 1, hj⟩) + (χ₁ : diagCartan n ℂ → ℂ)) :
    weightHt lam hv₀ hgen χ₂ + 1 = weightHt lam hv₀ hgen χ₁ := by
  have hC := weightHt_shift lam hv₀ hgen χ₁ χ₂ (eps n ℂ j - eps n ℂ ⟨j.val + 1, hj⟩) hshift
  rw [spHeight_eps_sub] at hC
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at hC
  have hZ : (weightHt lam hv₀ hgen χ₁ : ℤ) = (weightHt lam hv₀ hgen χ₂ : ℤ) + 1 := by
    exact_mod_cast hC
  omega

private lemma sum_proj_lie_rootVec [FiniteDimensional ℂ V]
    [DecidableEq (Weight ℂ (diagCartan n ℂ) V)]
    (hint : DirectSum.IsInternal fun χ : Weight ℂ (diagCartan n ℂ) V ↦
      (weightSpace V (χ : diagCartan n ℂ → ℂ)).toSubmodule)
    {x : sp (Fin n) ℂ} {δ : Dual ℂ (diagCartan n ℂ)}
    (hx : ∀ h : diagCartan n ℂ, ⁅(h : sp (Fin n) ℂ), x⁆ = δ h • x)
    (w : V) (μ target : Weight ℂ (diagCartan n ℂ) V)
    (htarget : (target : diagCartan n ℂ → ℂ) = ⇑δ + (μ : diagCartan n ℂ → ℂ)) :
    hint.lieModuleProjection target ⁅x, w⁆ = ⁅x, hint.lieModuleProjection μ w⁆ := by
  conv_lhs => rw [← hint.sum_lieModuleProjection_apply w]
  rw [lie_sum, map_sum, Finset.sum_eq_single μ]
  · refine hint.lieModuleProjection_apply_of_mem target ?_
    rw [htarget]
    exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace hx
      (by rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
  · intro χ' _ hne
    have hmem' : ⁅x, hint.lieModuleProjection χ' w⁆ ∈
        weightSpace V (⇑δ + (χ' : diagCartan n ℂ → ℂ)) :=
      TauCeti.lie_mem_weightSpace_of_mem_weightSpace hx
        (by rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
    refine lieModuleProjection_of_mem_weightSpace hint target hmem' fun heq ↦ hne ?_
    apply Weight.ext
    intro h
    simpa [htarget, add_right_inj] using congrFun heq h
  · simp

private lemma exists_mem_weightSlice_highest_component_ne_zero [FiniteDimensional ℂ V]
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    [DecidableEq (Weight ℂ (diagCartan n ℂ) V)]
    (lam : Dual ℂ (diagCartan n ℂ)) {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    (hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤)
    (hint : DirectSum.IsInternal fun χ : Weight ℂ (diagCartan n ℂ) V ↦
      (weightSpace V (χ : diagCartan n ℂ → ℂ)).toSubmodule)
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) (hP : P ≠ ⊥) :
    ∃ (k : Fin n ⊕ Fin n → ℤ) (w : V) (lamWt : Weight ℂ (diagCartan n ℂ) V),
      w ∈ weightSlice P k ∧
      (lamWt : diagCartan n ℂ → ℂ) = (lam : diagCartan n ℂ → ℂ) ∧
      hint.lieModuleProjection lamWt w ≠ 0 := by
  classical
  let ht := weightHt lam hv₀ hgen
  let S : Set ℕ := {m : ℕ | ∃ (k : Fin n ⊕ Fin n → ℤ) (w : V) (χ : Weight ℂ (diagCartan n ℂ) V),
    w ∈ weightSlice P k ∧ hint.lieModuleProjection χ w ≠ 0 ∧ ht χ = m}
  have hSne : S.Nonempty := by
    obtain ⟨k, w, hw0, hwP⟩ := exists_ne_zero_weightSlice_of_ne_bot P hP
    have hsum := hint.sum_lieModuleProjection_apply w
    have hex : ∃ χ : Weight ℂ (diagCartan n ℂ) V, hint.lieModuleProjection χ w ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero (fun χ _ ↦ hall χ)] at hsum
      exact hw0 hsum.symm
    obtain ⟨χ, hχ⟩ := hex
    exact ⟨ht χ, k, w, χ, hwP, hχ, rfl⟩
  let m : ℕ := Nat.find hSne
  obtain ⟨k, w, μ, hwP, hμne, hμht⟩ := Nat.find_spec hSne
  have hμht_m : ht μ = m := hμht
  have hmin : ∀ (k' : Fin n ⊕ Fin n → ℤ) (w' : V) (χ : Weight ℂ (diagCartan n ℂ) V),
      w' ∈ weightSlice P k' → hint.lieModuleProjection χ w' ≠ 0 → m ≤ ht χ :=
    fun k' w' χ hw' hχ' ↦ Nat.find_min' hSne ⟨k', w', χ, hw', hχ', rfl⟩
  have hproj_w_zero : ∀ ψWt : Weight ℂ (diagCartan n ℂ) V, ht ψWt < m →
      hint.lieModuleProjection ψWt w = 0 := fun ψWt hlt ↦ by
    by_contra hnz
    exact absurd (hmin k w ψWt hwP hnz) (by omega)
  have hkill : ∀ (i : Fin n) (χ : Weight ℂ (diagCartan n ℂ) V),
      ht χ < m + (2 * n - 2 * i.val - 1) →
      ⁅rootVecPosSum n ℂ i i, hint.lieModuleProjection χ w⁆ = 0 := by
    intro i χ hlt
    by_contra hnz
    let ψ : diagCartan n ℂ → ℂ := ⇑(eps n ℂ i + eps n ℂ i) + (χ : diagCartan n ℂ → ℂ)
    have hmem : ⁅rootVecPosSum n ℂ i i, hint.lieModuleProjection χ w⁆ ∈ weightSpace V ψ :=
      TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp)
        (by rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
    let ψWt : Weight ℂ (diagCartan n ℂ) V := ⟨ψ, fun h0 ↦ hnz (by
      have hm := weightSpace_le_genWeightSpace _ _ hmem; rwa [h0, LieSubmodule.mem_bot] at hm)⟩
    have hhtψ : ht ψWt + (2 * n - 2 * i.val - 1) = ht χ :=
      weightHt_add_eps_two lam hv₀ hgen χ ψWt i rfl
    have hi := i.isLt
    let w' : V := (-((k (.inr i) : ℂ) + α (.inr i))) • w -
      ((1 : ℂ) / 2) • ⁅rootVecPosSum n ℂ i i, w⁆
    have hw'P : w' ∈ weightSlice P (k + Pi.single (.inl i) 1) := by
      rw [mem_weightSlice, ← lie_hamGen_single_inl i k w]
      exact P.lie_mem (mem_weightSlice.mp hwP)
    have hproj_lie : hint.lieModuleProjection ψWt ⁅rootVecPosSum n ℂ i i, w⁆ =
        ⁅rootVecPosSum n ℂ i i, hint.lieModuleProjection χ w⁆ :=
      sum_proj_lie_rootVec (x := rootVecPosSum n ℂ i i) (δ := eps n ℂ i + eps n ℂ i)
        hint (fun h ↦ by simp) w χ ψWt rfl
    have hproj : hint.lieModuleProjection ψWt w' =
        -((1 : ℂ) / 2) • ⁅rootVecPosSum n ℂ i i, hint.lieModuleProjection χ w⁆ := by
      simp only [w', map_sub, map_smul, hproj_w_zero ψWt (by omega), smul_zero, zero_sub,
        ← neg_smul, hproj_lie]
    exact absurd (hmin _ w' ψWt hw'P (by rw [hproj]; exact smul_ne_zero (by norm_num) hnz))
      (by omega)
  have hm0 : m = 0 := by
    by_contra hmpos
    let v₁ : V := hint.lieModuleProjection μ w
    have hv₁mem : v₁ ∈ weightSpace V (μ : diagCartan n ℂ → ℂ) := by
      dsimp only [v₁]; rw [hint.lieModuleProjection_apply]; exact Subtype.property _
    have hv₁_long : ∀ i : Fin n, ⁅rootVecPosSum n ℂ i i, v₁⁆ = 0 := fun i ↦
      hkill i μ (by have := i.isLt; omega)
    have hex_step : ∃ (j : Fin n) (hj : j.val + 1 < n),
        ⁅rootVecDiff n ℂ j ⟨j.val + 1, hj⟩, v₁⁆ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨ν, _, hEq, _, _⟩ := weightHt_spec lam hv₀ hgen μ
      have hhw : TauCeti.IsHighestWeightVector (spBase n ℂ) (lam - ν) v₁ :=
        isHighestWeightVector_of_simple_lie_eq_zero hμne
          (fun x ↦ by rw [hEq]; exact (mem_weightSpace _ v₁).mp hv₁mem x) hv₁_long hall
      have hμeq := hhw.unique_of_isIrreducible hv₀
      have hzero : ht μ = 0 := (weightHt_eq_zero_iff lam hv₀ hgen μ).mpr (by rw [← hEq, hμeq])
      omega
    obtain ⟨j, hj, hjne⟩ := hex_step
    let j' : Fin n := ⟨j.val + 1, hj⟩
    have hjj' : j ≠ j' := by simp [j', Fin.ext_iff]
    let ν : diagCartan n ℂ → ℂ := ⇑(eps n ℂ j - eps n ℂ j') + (μ : diagCartan n ℂ → ℂ)
    have hv₁diff : ⁅rootVecDiff n ℂ j j', v₁⁆ ∈ weightSpace V ν :=
      TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp) hv₁mem
    let νWt : Weight ℂ (diagCartan n ℂ) V := ⟨ν, fun h0 ↦ hjne (by
      have hm := weightSpace_le_genWeightSpace _ _ hv₁diff; rwa [h0, LieSubmodule.mem_bot] at hm)⟩
    have hνht : ht νWt + 1 = ht μ := weightHt_add_simpleDiff lam hv₀ hgen μ νWt j hj rfl
    let w'' : V :=
      (((k (.inl j') : ℂ) + α (.inl j')) - ((k (.inr j) : ℂ) + α (.inr j))) • w +
        ⁅rootVecDiff n ℂ j j', w⁆ +
        ((1 : ℂ) / 2) • ⁅rootVecNegSum n ℂ j' j', w⁆ -
        ((1 : ℂ) / 2) • ⁅rootVecPosSum n ℂ j j, w⁆
    have hw''P : w'' ∈ weightSlice P (k + (Pi.single (.inl j) 1 + Pi.single (.inr j') 1)) := by
      rw [mem_weightSlice, ← lie_hamGen_single_inl_add_inr hjj' k w]
      exact P.lie_mem (mem_weightSlice.mp hwP)
    have ht3 : hint.lieModuleProjection νWt ⁅rootVecNegSum n ℂ j' j', w⁆ = 0 := by
      conv_lhs => rw [← hint.sum_lieModuleProjection_apply w]
      rw [lie_sum, map_sum]
      refine Finset.sum_eq_zero fun χ' _ ↦ ?_
      by_cases hχ'0 : hint.lieModuleProjection χ' w = 0
      · rw [hχ'0, lie_zero, map_zero]
      · have hmle := hmin k w χ' hwP hχ'0
        have hmem' : ⁅rootVecNegSum n ℂ j' j', hint.lieModuleProjection χ' w⁆ ∈
            weightSpace V (⇑(-(eps n ℂ j' + eps n ℂ j')) + (χ' : diagCartan n ℂ → ℂ)) :=
          TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp)
            (by rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
        refine lieModuleProjection_of_mem_weightSpace hint νWt hmem' fun heq ↦ ?_
        have hht_neg : ht νWt = ht χ' + (2 * n - 2 * j'.val - 1) :=
          weightHt_sub_eps_two lam hv₀ hgen χ' νWt j' heq.symm
        have hj'lt := j'.isLt
        omega
    have ht4 : hint.lieModuleProjection νWt ⁅rootVecPosSum n ℂ j j, w⁆ = 0 := by
      conv_lhs => rw [← hint.sum_lieModuleProjection_apply w]
      rw [lie_sum, map_sum]
      refine Finset.sum_eq_zero fun χ' _ ↦ ?_
      by_cases hχ'0 : hint.lieModuleProjection χ' w = 0
      · rw [hχ'0, lie_zero, map_zero]
      · have hmem' : ⁅rootVecPosSum n ℂ j j, hint.lieModuleProjection χ' w⁆ ∈
            weightSpace V (⇑(eps n ℂ j + eps n ℂ j) + (χ' : diagCartan n ℂ → ℂ)) :=
          TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp)
            (by rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
        by_cases heq : ⇑(eps n ℂ j + eps n ℂ j) + (χ' : diagCartan n ℂ → ℂ) =
            (νWt : diagCartan n ℂ → ℂ)
        · have hht_pos : ht νWt + (2 * n - 2 * j.val - 1) = ht χ' :=
            weightHt_add_eps_two lam hv₀ hgen χ' νWt j heq.symm
          rw [hkill j χ' (by omega), map_zero]
        · exact lieModuleProjection_of_mem_weightSpace hint νWt hmem' heq
    have hproj_lie : hint.lieModuleProjection νWt ⁅rootVecDiff n ℂ j j', w⁆ =
        ⁅rootVecDiff n ℂ j j', v₁⁆ :=
      sum_proj_lie_rootVec (x := rootVecDiff n ℂ j j') (δ := eps n ℂ j - eps n ℂ j')
        hint (fun h ↦ by simp) w μ νWt rfl
    have hproj : hint.lieModuleProjection νWt w'' = ⁅rootVecDiff n ℂ j j', v₁⁆ := by
      simp only [w'', map_sub, map_add, map_smul, hproj_w_zero νWt (by omega),
        hproj_lie, ht3, ht4, smul_zero, zero_add, add_zero, sub_zero]
    exact absurd (hmin _ w'' νWt hw''P (by rw [hproj]; exact hjne)) (by omega)
  exact ⟨k, w, μ, hwP, (weightHt_eq_zero_iff lam hv₀ hgen μ).mp (hμht.trans hm0), hμne⟩

private lemma two_le_sum_of_not_fundWeightOrZero
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    {lam : Dual ℂ (diagCartan n ℂ)} {v₀ : V}
    (hv₀ : TauCeti.IsHighestWeightVector (spBase n ℂ) lam v₀)
    {a : Fin n → ℕ} (ha : lam = ∑ i : Fin n, (a i : ℂ) • fundWeight n ℂ i)
    (hnot : ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ, sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))) :
    2 ≤ ∑ i : Fin n, a i := by
  classical
  by_contra hlt
  have hcase : (∑ i : Fin n, a i = 0) ∨ (∑ i : Fin n, a i = 1) := by omega
  rcases hcase with h0 | h1
  · have ha0 : ∀ i : Fin n, a i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq h0)
    have hlam0 : lam = fundWeightOrZero n ℂ 0 := by
      rw [ha, fundWeightOrZero_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [ha0 i]
    exact (hnot 0).false (TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector (hlam0 ▸ hv₀)
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ)
        (fundWeightOrZero n ℂ 0))).some
  · have hcard : (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).card = 1 := by
      by_contra hne
      have hpos : (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
        have hz : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i hi ↦ not_not.mp (hemp hi)
        omega
      obtain ⟨i₀, hi₀⟩ := hpos
      have hgt : 1 < (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).card := by
        have := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      obtain ⟨j₀, hj₀, hji⟩ := Finset.exists_mem_ne hgt i₀
      have hi_ge : 1 ≤ a i₀ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi₀).2
      have hj_ge : 1 ≤ a j₀ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hj₀).2
      have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      have hj_le := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j₀⟩)
      omega
    obtain ⟨k, hrest⟩ := Finset.card_eq_one.mp hcard
    have hkval : a k = 1 := by
      have hsum_eq : ∑ i : Fin n, a i = a k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ a i ≠ 0) a,
          hrest, Finset.sum_singleton]
        have : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬a i ≠ 0), a i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
        omega
      omega
    have hak_other : ∀ i : Fin n, i ≠ k → a i = 0 := fun i hik ↦ by
      by_contra hne
      have himem : i ∈ Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hrest, Finset.mem_singleton] at himem
      exact hik himem
    have hlamk : lam = fundWeightOrZero n ℂ k.succ := by
      rw [ha, fundWeightOrZero_succ, Finset.sum_eq_single k]
      · simp [hkval]
      · intro i _ hik; simp [hak_other i hik]
      · simp
    exact (hnot k.succ).false (TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector
      (hlamk ▸ hv₀) (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ)
        (fundWeightOrZero n ℂ k.succ))).some

private lemma commonSlice_ne_bot_of_finiteDimensional
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    (hnot : ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ, sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)))
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) (hP : P ≠ ⊥) :
    (⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r) ≠ ⊥ := by
  classical
  obtain ⟨lam, v₀, hv₀, hdom⟩ :=
    TauCeti.exists_isHighestWeightVector_and_isDominantIntegral_of_irreducible (M := V)
      (spBase n ℂ)
  have hgen : LieSubmodule.lieSpan ℂ (sp (Fin n) ℂ) {v₀} = ⊤ :=
    TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv₀.ne_zero
  obtain ⟨a, ha⟩ := (isDominantIntegral_spBase_iff_exists_sum_fundWeight n ℂ lam).mp hdom
  have hsum_ge_two := two_le_sum_of_not_fundWeightOrZero hv₀ ha hnot
  let active : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hactive : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hz : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i hi ↦ not_not.mp (hemp hi)
    omega
  let i₁ : Fin n := active.min' hactive
  let Nsum : ℕ := ∑ i : Fin n, a i
  have hlam_i₁ : lam (cartanGenDiag n ℂ i₁) = (Nsum : ℂ) := by
    rw [ha, LinearMap.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, fundWeight_apply]
    simp only [eps_cartanGenDiag, eq_comm, Finset.sum_ite_eq', Finset.mem_Iic, smul_eq_mul]
    by_cases hij : i₁ ≤ j
    · simp [hij]
    · have hj0 : a j = 0 := by
        by_contra hjnz
        exact (Finset.min'_le active j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjnz⟩)).not_gt
          (lt_of_not_ge hij)
      simp [hij, hj0]
  let hint := TauCeti.isInternal_weightSpace ℂ (diagCartan n ℂ) V
  obtain ⟨k, w, lamWt, hwP, hlamWt, hproj_ne⟩ :=
    exists_mem_weightSlice_highest_component_ne_zero lam hv₀ hgen hint P hP
  let w_lam : V := hint.lieModuleProjection lamWt w
  have hw_lam_mem : w_lam ∈ (genWeightSpace V ((lam : Dual ℂ (diagCartan n ℂ)) :
      diagCartan n ℂ → ℂ)).toSubmodule := by
    change w_lam ∈ genWeightSpace V ((lam : Dual ℂ (diagCartan n ℂ)) : diagCartan n ℂ → ℂ)
    rw [TauCeti.genWeightSpace_eq_weightSpace, ← hlamWt]
    dsimp only [w_lam]
    rw [hint.lieModuleProjection_apply]
    exact Subtype.property _
  rw [TauCeti.genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
    hv₀ hgen] at hw_lam_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_lam_mem
  have hc0 : c ≠ 0 := fun hz ↦ hproj_ne (by change w_lam = 0; rw [← hc, hz, zero_smul])
  let t := isSl2Triple_rootVecPosSum_self n ℂ i₁
  have hprim : t.HasPrimitiveVectorWith v₀ (Nsum : ℂ) :=
    { ne_zero := hv₀.ne_zero
      lie_h := by simpa [t, ← hlam_i₁] using hv₀.lie_eq_smul (cartanGenDiag n ℂ i₁)
      lie_e := by
        rw [smul_lie]
        let αpos : (diagCartan n ℂ).root :=
          ⟨posSumWeight n ℂ i₁ i₁,
            by simpa [LieSubalgebra.root] using posSumWeight_isNonZero n ℂ i₁ i₁⟩
        have hpos : αpos ∈
            TauCeti.posRoots (IsKilling.rootSystem (diagCartan n ℂ)) (spBase n ℂ) :=
          (mem_posRoots_spBase_iff n ℂ αpos).mpr
            (.inr ⟨i₁, i₁, le_rfl, toLinear_posSumWeight n ℂ i₁ i₁⟩)
        have hmem : rootVecPosSum n ℂ i₁ i₁ ∈
            rootSpace (diagCartan n ℂ)
              ((αpos.1 : Dual ℂ (diagCartan n ℂ)) : diagCartan n ℂ → ℂ) := by
          rw [toLinear_posSumWeight]; exact rootVecPosSum_mem_rootSpace n ℂ i₁ i₁
        rw [hv₀.lie_eq_zero_of_mem_rootSpace hpos hmem, smul_zero] }
  have hf2v₀ := hprim.pow_toEnd_f_ne_zero_of_eq_nat rfl hsum_ge_two
  have hneg2_wlam :
      ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i₁ i₁)) ^ 2) w_lam ≠ 0 := by
    rw [← hc, map_smul]
    refine smul_ne_zero hc0 fun hz ↦ hf2v₀ ?_
    rw [map_smul, smul_pow, LinearMap.smul_apply, hz, smul_zero]
  let ψ₁ : diagCartan n ℂ → ℂ := ⇑(-(eps n ℂ i₁ + eps n ℂ i₁)) + (lamWt : diagCartan n ℂ → ℂ)
  let ψ : diagCartan n ℂ → ℂ := ⇑(-(eps n ℂ i₁ + eps n ℂ i₁)) + ψ₁
  have hstep1 : LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i₁ i₁) w_lam ∈
      weightSpace V ψ₁ :=
    TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp)
      (by dsimp only [w_lam]; rw [hint.lieModuleProjection_apply]; exact Subtype.property _)
  have hstep2 : ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i₁ i₁)) ^ 2) w_lam ∈
      weightSpace V ψ := by
    rw [pow_two, mul_apply_eq_comp]
    exact TauCeti.lie_mem_weightSpace_of_mem_weightSpace (fun h ↦ by simp) hstep1
  let ψ₁Wt : Weight ℂ (diagCartan n ℂ) V := ⟨ψ₁, fun h0 ↦ hneg2_wlam (by
    have hm := weightSpace_le_genWeightSpace _ _ hstep1
    rw [h0, LieSubmodule.mem_bot] at hm
    rw [pow_two, mul_apply_eq_comp, hm, map_zero])⟩
  let ψWt : Weight ℂ (diagCartan n ℂ) V := ⟨ψ, fun h0 ↦ hneg2_wlam (by
    have hm := weightSpace_le_genWeightSpace _ _ hstep2
    rwa [h0, LieSubmodule.mem_bot] at hm)⟩
  have hproj_neg1 := sum_proj_lie_rootVec (x := rootVecNegSum n ℂ i₁ i₁)
    (δ := -(eps n ℂ i₁ + eps n ℂ i₁)) hint (fun h ↦ by simp) w lamWt ψ₁Wt rfl
  have hproj_neg2 := sum_proj_lie_rootVec (x := rootVecNegSum n ℂ i₁ i₁)
    (δ := -(eps n ℂ i₁ + eps n ℂ i₁)) hint (fun h ↦ by simp)
    ⁅rootVecNegSum n ℂ i₁ i₁, w⁆ ψ₁Wt ψWt rfl
  have hproj_deg4 :
      hint.lieModuleProjection ψWt (deg4Op V (4 • Finsupp.single (.inr i₁) 1) w) =
        ((1 : ℂ) / 4) •
          ((LieModule.toEnd ℂ (sp (Fin n) ℂ) V (rootVecNegSum n ℂ i₁ i₁)) ^ 2) w_lam := by
    rw [deg4Coeff_inr_pow_four, LinearMap.smul_apply, map_smul, pow_two, mul_apply_eq_comp,
      toEnd_apply_apply, toEnd_apply_apply, hproj_neg2, hproj_neg1]
    rfl
  have hdeg4_ne : deg4Op V (4 • Finsupp.single (.inr i₁) 1) w ≠ 0 := fun hz ↦ by
    rw [hz, map_zero] at hproj_deg4
    exact hneg2_wlam ((smul_eq_zero.mp hproj_deg4.symm).resolve_left (by norm_num))
  have hdeg4_mem := deg4Op_mem_iInf_weightSlice P hwP
    (a := 4 • Finsupp.single (.inr i₁) 1) (by simp)
  exact fun hbot ↦ hdeg4_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hdeg4_mem))

/-- For any nonzero `HamiltonianLie n`-submodule `P ≤ ShenLarsson n α β V`, the common
intersection `⨅ r, weightSlice P r` is nonzero whenever `V` is an irreducible `sp (Fin n) ℂ`-module
not isomorphic to any fundamental representation `V(δ_k)` (`0 ≤ k ≤ n`). -/
theorem iInf_weightSlice_ne_bot_of_ne_bot
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    (hnot : ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ, sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)))
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) (hP : P ≠ ⊥) :
    (⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r) ≠ ⊥ := by
  by_cases hfd : FiniteDimensional ℂ V
  · exact commonSlice_ne_bot_of_finiteDimensional hnot P hP
  · exact commonSlice_ne_bot_of_not_finiteDimensional hfd P hP

end ClaimOne

/-! ### 2. Symplectic Invariance of the Common Weight Slice and Main Irreducibility Theorem -/

section ClaimTwoAndMain

variable {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]

private lemma rankOneElem_lie_mem_iInf_weightSlice
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    (idx : RankOneIdx n) {v : V} (hv : v ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r) :
    ⁅rankOneElem idx, v⁆ ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r := by
  classical
  rw [Submodule.mem_iInf] at hv ⊢
  intro r
  have heval : ∀ s : Fin n ⊕ Fin n → ℤ,
      (∑ i : PolyG1Idx n, eval (fun j ↦ (s j : ℂ)) (g1Poly r α i) • g1Op V i) v ∈
        weightSlice P r := fun s ↦ by
    rw [show (fun j : Fin n ⊕ Fin n ↦ (s j : ℂ)) = intToComplex s from
        (funext (intToComplex_apply s)).symm, ← g1Eval_apply, mem_weightSlice,
      ← lie_hamGen_tmulMonomial_sub_eq_g1]
    exact P.lie_mem (mem_weightSlice.mp (hv (r - s)))
  have hmem := sum_coeff_smul_apply_mem_of_forall_eval_int_mem
    Finset.univ (g1Poly r α) (g1Op V) heval (rankOneDeg idx)
  have hnone : (sympBarDotPoly (intToComplex r + α)).coeff (rankOneDeg idx) = 0 := by
    refine coeff_eq_zero_of_totalDegree_lt ?_
    rw [rankOneDeg_sum_eq_two]
    exact (totalDegree_sympBarDotPoly_le _).trans_lt (by norm_num)
  have hsome (idx' : RankOneIdx n) :
      (rankOnePoly idx').coeff (rankOneDeg idx) =
        if idx' = idx then rankOneCoeff idx else 0 := by
    rw [rankOnePoly_eq_monomial, coeff_monomial]
    by_cases h : idx' = idx
    · subst h; simp
    · simp only [h, ↓reduceIte, ite_eq_right_iff]
      exact fun heq ↦ False.elim (h (rankOneDeg_injective heq))
  rw [Fintype.sum_option] at hmem
  simp only [g1Poly_none, g1Poly_some, g1Op_none, g1Op_some, hnone, zero_smul, zero_add,
    LinearMap.sum_apply, LinearMap.smul_apply, toEnd_apply_apply] at hmem
  have hterm : (∑ idx' : RankOneIdx n,
      (rankOnePoly idx').coeff (rankOneDeg idx) • ⁅rankOneElem idx', v⁆) =
      rankOneCoeff idx • ⁅rankOneElem idx, v⁆ := by
    rw [Finset.sum_eq_single idx]
    · simp [hsome idx]
    · intro idx' _ hne; simp [hsome idx', hne]
    · simp
  rw [hterm] at hmem
  have hinv := (weightSlice P r).smul_mem (rankOneCoeff idx)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ (rankOneCoeff_ne_zero idx), one_smul] at hinv

private lemma rootEntryBasis_eq_rankOneElem
    (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin n)) :
    ∃ (c : ℂ) (idx : RankOneIdx n),
      TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) ℂ p = c • rankOneElem idx := by
  rcases p with ⟨i, j⟩ | (q | q)
  · by_cases hij : i = j
    · subst hij; exact ⟨1, .cartan i, Subtype.ext (by simp)⟩
    · exact ⟨1, .diff ⟨(i, j), hij⟩, Subtype.ext (by simp)⟩
  · induction q using Sym2.inductionOn with
    | _ i j =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine ⟨1, .posShort ⟨(i, j), hij⟩, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; grind
      · refine ⟨1 / 2, .posLong i, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; ring_nf
      · refine ⟨1, .posShort ⟨(j, i), hji⟩, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; grind
  · induction q using Sym2.inductionOn with
    | _ i j =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine ⟨1, .negShort ⟨(i, j), hij⟩, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; grind
      · refine ⟨1 / 2, .negLong i, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; ring_nf
      · refine ⟨1, .negShort ⟨(j, i), hji⟩, Subtype.ext ?_⟩
        ext (a | a) (b | b) <;> simp [Matrix.single_apply, eq_comm, and_comm]; grind

/-- For any `HamiltonianLie n`-submodule `P ≤ ShenLarsson n α β V`, the common intersection
`⨅ r, weightSlice P r` is invariant under the `sp (Fin n) ℂ`-action on `V`. -/
theorem lie_mem_iInf_weightSlice
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    {x : sp (Fin n) ℂ} {v : V} (hv : v ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r) :
    ⁅x, v⁆ ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r := by
  have hx : x ∈ Submodule.span ℂ
      (Set.range (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) ℂ)) := by
    rw [(TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin n) ℂ).span_eq]
    trivial
  refine Submodule.span_induction (p := fun y _ ↦
      ⁅y, v⁆ ∈ ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_lie]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [smul_lie]; exact Submodule.smul_mem _ c h₁) hx
  rintro _ ⟨p, rfl⟩
  obtain ⟨c, idx, hp⟩ := rootEntryBasis_eq_rankOneElem p
  rw [hp, smul_lie]
  exact Submodule.smul_mem _ c (rankOneElem_lie_mem_iInf_weightSlice P idx hv)

/-- For any `α, β : Fin n ⊕ Fin n → ℂ` and any irreducible `sp (Fin n) ℂ`-module `V` (finite- or
infinite-dimensional) not isomorphic to any of the fundamental representations `V(δ_k)`
(`0 ≤ k ≤ n`, with `δ_0 = 0`), the Shen–Larsson module `ShenLarsson n α β V` is an irreducible
`HamiltonianLie n`-module. -/
theorem isIrreducible_shenLarsson (α β : Fin n ⊕ Fin n → ℂ)
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    (hnot : ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ, sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ (sp (Fin n) ℂ) V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have _ : Nontrivial (ShenLarsson n α β V) := ⟨⟨tmulMonomial v₀ 0, 0, fun h ↦ by
    have hc := congrArg (fun x : ShenLarsson n α β V ↦ shenLarssonCoord x 0) h
    simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte, shenLarssonCoord_zero] at hc
    exact hv₀ hc⟩⟩
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  let M : LieSubmodule ℂ (sp (Fin n) ℂ) V :=
    { toSubmodule := ⨅ r : Fin n ⊕ Fin n → ℤ, weightSlice P r
      lie_mem := fun hv ↦ lie_mem_iInf_weightSlice P hv }
  have hMne : M ≠ ⊥ := fun hbot ↦
    iInf_weightSlice_ne_bot_of_ne_bot hnot P hP (congrArg LieSubmodule.toSubmodule hbot)
  have hMtop : M = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top M).resolve_left hMne
  refine eq_top_of_forall_weightSlice_eq_top P fun r ↦ top_unique ?_
  have hMsub : (M : Submodule ℂ V) = ⊤ := by rw [hMtop, LieSubmodule.top_toSubmodule]
  rw [← hMsub]
  exact iInf_le (weightSlice P) r

/-- Equivalent formulation of `isIrreducible_shenLarsson` assuming `¬ ∃ k, Nonempty (...)`. -/
theorem isIrreducible_shenLarsson_of_not_exists (α β : Fin n ⊕ Fin n → ℂ)
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V]
    (hnot : ¬ ∃ k : Fin (n + 1), Nonempty (V ≃ₗ⁅ℂ, sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) :=
  isIrreducible_shenLarsson α β fun k ↦ not_nonempty_iff.mp fun hk ↦ hnot ⟨k, hk⟩

end ClaimTwoAndMain

/-! ### 3. Counterexample on `V(δ₁ + δ₂)` over `sp (Fin 3) ℂ` -/

section SubcaseTwoCounterexample

/-- On `sp (Fin 3) ℂ`, the dominant integral weight `δ₁ + δ₂`
(`fundWeight 3 ℂ 0 + fundWeight 3 ℂ 1`, supported on the two fundamental weights at indices
`0 < 1 < 2`) evaluates on `h₁ - h₂` to `1` rather than `2`. -/
theorem subcase2_counterexample_weight_eval :
    (fundWeight 3 ℂ 0 + fundWeight 3 ℂ 1)
      (cartanGenDiag 3 ℂ 0 - cartanGenDiag 3 ℂ 1) = 1 := by
  rw [LinearMap.add_apply, map_sub, map_sub]
  simp only [fundWeight_apply, eps_cartanGenDiag, eq_comm, Finset.sum_ite_eq', Finset.mem_Iic]
  norm_num [Fin.le_def]

/-- On the irreducible highest-weight `sp (Fin 3) ℂ`-module `V(δ₁ + δ₂)`, the squared negative root
operator `X_{ε₂ - ε₁}^2` annihilates the highest-weight generator `v₀`. -/
theorem subcase2_counterexample_rootVecDiff_sq_eq_zero :
    ((LieModule.toEnd ℂ (sp (Fin 3) ℂ)
        (TauCeti.irreducibleQuotient (spBase 3 ℂ) (fundWeight 3 ℂ 0 + fundWeight 3 ℂ 1))
        (rootVecDiff 3 ℂ 1 0)) ^ 2)
      (TauCeti.irreducibleQuotientGenerator (spBase 3 ℂ)
        (fundWeight 3 ℂ 0 + fundWeight 3 ℂ 1)) = 0 := by
  let lam : Dual ℂ (diagCartan 3 ℂ) := fundWeight 3 ℂ 0 + fundWeight 3 ℂ 1
  let V := TauCeti.irreducibleQuotient (spBase 3 ℂ) lam
  let v₀ : V := TauCeti.irreducibleQuotientGenerator (spBase 3 ℂ) lam
  have hv₀ : TauCeti.IsHighestWeightVector (spBase 3 ℂ) lam v₀ :=
    TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase 3 ℂ) lam
  have hdom : TauCeti.IsDominantIntegral (spBase 3 ℂ) lam := by
    rw [isDominantIntegral_spBase_iff_exists_sum_fundWeight]
    refine ⟨![1, 1, 0], ?_⟩
    rw [Fin.sum_univ_three]
    simp [lam]
  have : FiniteDimensional ℂ V :=
    TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  let t := isSl2Triple_rootVecDiff 3 ℂ h01
  have hprim : t.HasPrimitiveVectorWith v₀ ((1 : ℕ) : ℂ) :=
    { ne_zero := hv₀.ne_zero
      lie_h := by
        have hh : cartanGen 3 ℂ 0 - cartanGen 3 ℂ 1 =
            ((cartanGenDiag 3 ℂ 0 - cartanGenDiag 3 ℂ 1 : diagCartan 3 ℂ) : sp (Fin 3) ℂ) := by
          simp [coe_cartanGenDiag]
        rw [hh, hv₀.lie_eq_smul]
        dsimp only [lam]
        rw [subcase2_counterexample_weight_eval]
        simp
      lie_e := by
        let αdiff : (diagCartan 3 ℂ).root :=
          ⟨diffWeight 3 ℂ h01,
            by simpa [LieSubalgebra.root] using diffWeight_isNonZero 3 ℂ h01⟩
        have hpos : αdiff ∈
            TauCeti.posRoots (IsKilling.rootSystem (diagCartan 3 ℂ)) (spBase 3 ℂ) :=
          (mem_posRoots_spBase_iff 3 ℂ αdiff).mpr
            (.inl ⟨0, 1, by decide, toLinear_diffWeight 3 ℂ h01⟩)
        have hmem : rootVecDiff 3 ℂ 0 1 ∈
            rootSpace (diagCartan 3 ℂ)
              ((αdiff.1 : Dual ℂ (diagCartan 3 ℂ)) : diagCartan 3 ℂ → ℂ) := by
          rw [toLinear_diffWeight]; exact rootVecDiff_mem_rootSpace 3 ℂ 0 1
        exact hv₀.lie_eq_zero_of_mem_rootSpace hpos hmem }
  exact hprim.pow_toEnd_f_eq_zero_of_eq_nat rfl

end SubcaseTwoCounterexample

end Papers.arxiv_2503_00749

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha Jarali, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Some more constructions of $n-$cycle permutation polynomials",
   arXiv:2506.21936v1, https://arxiv.org/abs/2506.21936. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21936.Preliminary
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Boolean Perturbations, Trace-Kernel Involutions, and Quadruple/Quintuple Binomial Cycles

This module formalizes Sections 3 (Theorem 3.2, Remark 3.2) and 4 (Propositions 4.1, 4.2, 4.3) of
Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R.,
*Some more constructions of $n$-cycle permutation polynomials* (`arXiv:2506.21936v1`):

1. **Boolean-perturbed $n$-cycles (`isCycleMap_add_mul_bool_iff`,
   `isCyclePermPoly_add_mul_bool_iff`)**: over a finite field $F$ of characteristic $2$, for an
   $n$-cycle permutation $G$ of $F$, a $G$-invariant Boolean map $f$ ($f(x)^2 = f(x)$,
   $f(G(x)) = f(x)$), and $\gamma \in F^\times$, $F(x) = G(x) + \gamma f(x)$ is an $n$-cycle iff
   $\gamma$ is a $0$-linear structure of $f$ and
   $G^{[n - 1]}(x + \gamma) = (y \mapsto G(y) + \gamma)^{[n - 1]}(x)$ whenever $f(x) = 1$.
2. **Shift-commuting perturbations (`not_isCyclePermPoly_add_mul_bool_of_odd`,
   `isCyclePermPoly_add_mul_bool_of_even_comm`)**: when $G(y + \gamma) = G(y) + \gamma$ for all
   $y \in F$, $G(x) + \gamma f(x)$ cannot be an $n$-cycle if $n$ is odd and $f$ attains $1$,
   whereas if $n$ is even it is an $n$-cycle iff $\gamma$ is a $0$-linear structure of $f$.
3. **Trace-kernel involutions (`linearized_add_trace_involution`)**: for a $|K|$-linearized
   involution $L \in E[X]$ and $h \in K[X]$ vanishing on $\mathrm{Tr}_{E/K}(E)$,
   $L(x) + \gamma h(\mathrm{Tr}_{E/K}(x))$ is an involution over $E$.
4. **Quadruple and quintuple perturbations (`quadruple_pow_add_mul_bool_iff`,
   `quintuple_pow_add_mul_bool_iff`)**: characteristic-$2$ binomial characterizations for
   $x^d + \gamma f(x)$ to be a $4$-cycle ($d^4 \equiv 1 \pmod{2^m - 1}$) or a $5$-cycle
   ($d^5 \equiv 1 \pmod{2^m - 1}$).

## Main declarations

- `Papers.arxiv_2506_21936.isCycleMap_add_mul_bool_iff`,
  `Papers.arxiv_2506_21936.isCyclePermPoly_add_mul_bool_iff`
- `Papers.arxiv_2506_21936.not_isCyclePermPoly_add_mul_bool_of_odd`,
  `Papers.arxiv_2506_21936.isCyclePermPoly_add_mul_bool_of_even_comm`
- `Papers.arxiv_2506_21936.linearized_add_trace_involution`
- `Papers.arxiv_2506_21936.charTwo_add_pow`,
  `Papers.arxiv_2506_21936.quadruple_pow_add_mul_bool_map_iff`,
  `Papers.arxiv_2506_21936.quadruple_pow_add_mul_bool_iff`,
  `Papers.arxiv_2506_21936.quintuple_pow_add_mul_bool_map_iff`,
  `Papers.arxiv_2506_21936.quintuple_pow_add_mul_bool_iff`

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`, lines 310–480):
  - Theorem 3.2 (lines 312–318): `isCycleMap_add_mul_bool_iff`,
    `isCyclePermPoly_add_mul_bool_iff`.
  - Remark 3.2 (lines 390–392): `not_isCyclePermPoly_add_mul_bool_of_odd`,
    `isCyclePermPoly_add_mul_bool_of_even_comm`.
  - Proposition 4.1 (lines 395–397): `linearized_add_trace_involution`.
  - Proposition 4.2 (lines 410–417): `quadruple_pow_add_mul_bool_map_iff`,
    `quadruple_pow_add_mul_bool_iff`.
  - Proposition 4.3 (lines 466–480): `quintuple_pow_add_mul_bool_map_iff`,
    `quintuple_pow_add_mul_bool_iff`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_21936

/-! ### 1. Boolean Perturbations and Shift-Commuting $n$-Cycles -/

section BoolCycles

private lemma iterate_bool_invariant {α : Type*} (G : α → α) {f : α → α}
    (hinv : ∀ x : α, f (G x) = f x) (k : ℕ) (x : α) : f (G^[k] x) = f x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hinv, ih]

private lemma equiv_iterate_pred_eq_symm {F : Type*} (G : F ≃ F) {n : ℕ}
    (hn : 0 < n) (hG : IsCycleMap G n) (y : F) :
    G^[n - 1] y = G.symm y := by
  have hpred : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hn
  apply G.injective
  rw [G.apply_symm_apply, ← Function.iterate_succ_apply' G (n - 1) y, hpred, hG.iterate_eq y]

private lemma bool_add_eq_self_of_linear {F : Type*} [Field F] [CharP F 2]
    {f : F → F} {γ : F} (hlin : IsBoolLinearStructure f γ 0) (x : F) :
    f (x + γ) = f x := by
  have h := (isBoolLinearStructure_iff.mp hlin).2 x
  rw [CharTwo.add_eq_zero] at h
  exact h.symm

private lemma iterate_add_mul_bool {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (G : F → F) {f : F → F} (hf : ∀ x : F, f x ^ 2 = f x)
    (hinv : ∀ x : F, f (G x) = f x) {γ : F} (hlin : IsBoolLinearStructure f γ 0) :
    (∀ (k : ℕ) (x : F), f ((fun y ↦ G y + γ * f y)^[k] x) = f x) ∧
      (∀ (k : ℕ) (x : F),
        (fun y ↦ G y + γ * f y)^[k] x =
          if f x = 1 then (fun y ↦ G y + γ)^[k] x else G^[k] x) := by
  let S : F → F := fun y ↦ G y + γ * f y
  have hS_inv : ∀ y : F, f (S y) = f y := by
    intro y
    rcases (sq_eq_self_iff_zero_or_one (f y)).mp (hf y) with h0 | h1
    · simp [S, h0, hinv y]
    · simp [S, h1, bool_add_eq_self_of_linear hlin (G y), hinv y]
  have hS_iter_inv : ∀ (k : ℕ) (x : F), f (S^[k] x) = f x :=
    iterate_bool_invariant S hS_inv
  refine ⟨hS_iter_inv, fun k x ↦ ?_⟩
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    split_ifs <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases (sq_eq_self_iff_zero_or_one (f x)).mp (hf x) with h0 | h1
    · have hne : f x ≠ 1 := by rw [h0]; exact zero_ne_one
      rw [ite_eq_right hne, ite_eq_right hne]
      have hfk : f (G^[k] x) = 0 := (iterate_bool_invariant G hinv k x).trans h0
      simp [hfk, Function.iterate_succ_apply']
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hfk : f ((fun y ↦ G y + γ)^[k] x) = 1 := by
        have h1' : f (S^[k] x) = 1 := (hS_iter_inv k x).trans h1
        rwa [ih, ite_eq_left h1] at h1'
      simp [hfk, Function.iterate_succ_apply']

/-- Characterization of Boolean perturbations $x \mapsto G(x) + \gamma f(x)$ forming an
$n$-cycle map over a finite field of characteristic $2$. -/
theorem isCycleMap_add_mul_bool_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hn : 0 < n) (G : F ≃ F) (hG : IsCycleMap G n) (f : F → F)
    (hf : ∀ x : F, f x ^ 2 = f x) (hinv : ∀ x : F, f (G x) = f x)
    {γ : F} (hγ : γ ≠ 0) :
    IsCycleMap (fun x ↦ G x + γ * f x) n ↔
      IsBoolLinearStructure f γ 0 ∧
        ∀ x : F, f x = 1 → G^[n - 1] (x + γ) = (fun y ↦ G y + γ)^[n - 1] x := by
  classical
  let S : F → F := fun x ↦ G x + γ * f x
  have hG_symm_inv : ∀ y : F, f (G.symm y) = f y := by
    intro y
    rw [← equiv_iterate_pred_eq_symm G hn hG y]
    exact iterate_bool_invariant G hinv (n - 1) y
  have hlin_iff : IsBoolLinearStructure (fun y : F ↦ f (G.symm y)) γ 0 ↔
      IsBoolLinearStructure f γ 0 := by
    simp only [isBoolLinearStructure_iff, hG_symm_inv]
  have hpred : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hn
  constructor
  · intro hS
    have hS_bij : Function.Bijective S := hS.bijective
    have hlin : IsBoolLinearStructure f γ 0 :=
      hlin_iff.mp ((bijective_add_mul_bool_iff G hf hγ).mp hS_bij)
    refine ⟨hlin, fun x hx1 ↦ ?_⟩
    have hiter := (iterate_add_mul_bool G hf hinv hlin).2 (n - 1) x
    rw [ite_eq_left hx1] at hiter
    have hsymm1 : S^[n - 1] x = (Equiv.ofBijective S hS_bij).symm x :=
      hS.iterate_pred_eq_symm x
    have hsymm2 : (Equiv.ofBijective S hS_bij).symm x = G.symm (x + γ * f (G.symm x)) :=
      symm_add_mul_bool_eq G hf hγ hS_bij x
    rw [hG_symm_inv x, hx1, mul_one, ← equiv_iterate_pred_eq_symm G hn hG (x + γ)] at hsymm2
    exact (hsymm1.trans hsymm2).symm.trans hiter
  · rintro ⟨hlin, hcond⟩
    have hS_bij : Function.Bijective S :=
      (bijective_add_mul_bool_iff G hf hγ).mpr (hlin_iff.mpr hlin)
    refine isCycleMap_iff.mpr ⟨hn, fun x ↦ ?_⟩
    rw [← hpred, Function.iterate_succ_apply' S (n - 1) x]
    have hiter := (iterate_add_mul_bool G hf hinv hlin).2 (n - 1) x
    have hsymm : (Equiv.ofBijective S hS_bij).symm x = G^[n - 1] (x + γ * f x) := by
      rw [symm_add_mul_bool_eq G hf hγ hS_bij x, hG_symm_inv x]
      exact (equiv_iterate_pred_eq_symm G hn hG (x + γ * f x)).symm
    have hpred_eq : S^[n - 1] x = (Equiv.ofBijective S hS_bij).symm x := by
      rw [hiter, hsymm]
      rcases (sq_eq_self_iff_zero_or_one (f x)).mp (hf x) with h0 | h1
      · have hne : f x ≠ 1 := by rw [h0]; exact zero_ne_one
        rw [ite_eq_right hne, h0, mul_zero, add_zero]
      · rw [ite_eq_left h1, h1, mul_one, hcond x h1]
    change S (S^[n - 1] x) = x
    rw [hpred_eq]
    exact (Equiv.ofBijective S hS_bij).apply_symm_apply x

/-- Polynomial-level characterization of Boolean perturbations $G(X) + \gamma f(X)$ forming an
$n$-cycle permutation polynomial over a finite field of characteristic $2$. -/
theorem isCyclePermPoly_add_mul_bool_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hn : 0 < n) {G f : F[X]} (hG : IsCyclePermPoly G n)
    (hf : ∀ x : F, f.eval x ^ 2 = f.eval x) (hinv : ∀ x : F, f.eval (G.eval x) = f.eval x)
    {γ : F} (hγ : γ ≠ 0) :
    IsCyclePermPoly (G + C γ * f) n ↔
      IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 ∧
        ∀ x : F, f.eval x = 1 →
          (fun y ↦ G.eval y)^[n - 1] (x + γ) = (fun y ↦ G.eval y + γ)^[n - 1] x := by
  have hev : (fun x : F ↦ (G + C γ * f).eval x) =
      fun x : F ↦ hG.isPermutation.toEquiv x + γ * f.eval x := by
    ext x
    simp
  rw [isCyclePermPoly_def, hev]
  exact isCycleMap_add_mul_bool_iff hn hG.isPermutation.toEquiv hG (fun x ↦ f.eval x) hf hinv hγ

private lemma iterate_add_const_of_comm {F : Type*} [Field F] [CharP F 2]
    (g : F → F) (γ : F) (hcomm : ∀ y : F, g (y + γ) = g y + γ) (k : ℕ) :
    (∀ x : F, g^[k] (x + γ) = g^[k] x + γ) ∧
      (∀ x : F, (fun y ↦ g y + γ)^[k] x = if Even k then g^[k] x else g^[k] x + γ) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun x ↦ rfl, fun x ↦ ?_⟩
    simp
  | succ k ih =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [Function.iterate_succ_apply' g k (x + γ), ih.1 x, hcomm (g^[k] x),
        ← Function.iterate_succ_apply' g k x]
    · rw [Function.iterate_succ_apply' (fun y ↦ g y + γ) k x, ih.2 x]
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk_even.add_one
        rw [ite_eq_left hk_even, ite_eq_right hnot, Function.iterate_succ_apply']
      · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
        have hk1_even : Even (k + 1) := hk_odd.add_one
        rw [ite_eq_right hnot, ite_eq_left hk1_even, hcomm (g^[k] x), add_assoc,
          CharTwo.add_self_eq_zero, add_zero, Function.iterate_succ_apply']

/-- If $G(y + \gamma) = G(y) + \gamma$ for all $y \in F$, $n$ is odd, and $f$ attains $1$ on $F$,
then $G(X) + \gamma f(X)$ cannot be an $n$-cycle permutation polynomial. -/
theorem not_isCyclePermPoly_add_mul_bool_of_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hn_odd : Odd n) {G f : F[X]} (hG : IsCyclePermPoly G n)
    (hf : ∀ x : F, f.eval x ^ 2 = f.eval x) (hinv : ∀ x : F, f.eval (G.eval x) = f.eval x)
    {γ : F} (hγ : γ ≠ 0) (hx₁ : ∃ x : F, f.eval x = 1)
    (hcomm : ∀ y : F, G.eval (y + γ) = G.eval y + γ) :
    ¬ IsCyclePermPoly (G + C γ * f) n := by
  have hn : 0 < n := hn_odd.pos
  rw [isCyclePermPoly_add_mul_bool_iff hn hG hf hinv hγ]
  rintro ⟨_, hcond⟩
  obtain ⟨x, hx⟩ := hx₁
  have h1 := hcond x hx
  have hpred_even : Even (n - 1) := by
    rcases hn_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hiter := (iterate_add_const_of_comm (fun y ↦ G.eval y) γ hcomm (n - 1)).2 x
  rw [ite_eq_left hpred_even] at hiter
  have hinj : Function.Injective (fun y ↦ G.eval y)^[n - 1] :=
    (hG.isPermutation.iterate (n - 1)).injective
  have hxy : x + γ = x := hinj (h1.trans hiter)
  have hzero : γ = 0 := by
    calc γ = (x + γ) + x := by rw [add_comm x γ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = x + x := by rw [hxy]
      _ = 0 := CharTwo.add_self_eq_zero x
  exact hγ hzero

/-- If $G(y + \gamma) = G(y) + \gamma$ for all $y \in F$ and $n > 0$ is even, then the iterate
condition holds automatically and $G(X) + \gamma f(X)$ is an $n$-cycle permutation polynomial if
and only if $\gamma$ is a $0$-linear structure of $f$. -/
theorem isCyclePermPoly_add_mul_bool_of_even_comm {F : Type*} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hn : 0 < n) (hn_even : Even n) {G f : F[X]} (hG : IsCyclePermPoly G n)
    (hf : ∀ x : F, f.eval x ^ 2 = f.eval x) (hinv : ∀ x : F, f.eval (G.eval x) = f.eval x)
    {γ : F} (hγ : γ ≠ 0) (hcomm : ∀ y : F, G.eval (y + γ) = G.eval y + γ) :
    IsCyclePermPoly (G + C γ * f) n ↔ IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 := by
  rw [isCyclePermPoly_add_mul_bool_iff hn hG hf hinv hγ, and_iff_left]
  intro x _
  have hpred_odd : Odd (n - 1) := by
    rcases hn_even with ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨k, by omega⟩
  have hnot_even : ¬ Even (n - 1) := Nat.not_even_iff_odd.mpr hpred_odd
  have hiter := iterate_add_const_of_comm (fun y ↦ G.eval y) γ hcomm (n - 1)
  have h2 := hiter.2 x
  rw [ite_eq_right hnot_even] at h2
  exact (hiter.1 x).trans h2.symm

/-- Counterexample witness for the unqualified shift-commuting remark when $n$ is even. -/
theorem exists_shiftComm_even_cycle_counterexample :
    ∃ (G f : (GaloisField 2 2)[X]) (γ : GaloisField 2 2),
      IsCyclePermPoly G 2 ∧ (∀ x, f.eval x ^ 2 = f.eval x) ∧
        (∀ x, f.eval (G.eval x) = f.eval x) ∧ γ ≠ 0 ∧ (∃ x, f.eval x = 1) ∧
        (∀ y, G.eval (y + γ) = G.eval y + γ) ∧ IsCyclePermPoly (G + C γ * f) 2 := by
  refine ⟨X, 1, 1, ⟨by decide, fun x ↦ by simp⟩, fun x ↦ by simp, fun x ↦ by simp,
    one_ne_zero, ⟨0, by simp⟩, fun y ↦ by simp, ⟨by decide, fun x ↦ ?_⟩⟩
  simp [Function.iterate_succ_apply', add_assoc, CharTwo.add_self_eq_zero]

/-- Counterexample witness for the unqualified shift-commuting remark when $n$ is odd and
$S_1 = \emptyset$. -/
theorem exists_shiftComm_empty_odd_cycle_counterexample :
    ∃ (G f : (GaloisField 2 2)[X]) (γ : GaloisField 2 2),
      IsCyclePermPoly G 3 ∧ (∀ x, f.eval x ^ 2 = f.eval x) ∧
        (∀ x, f.eval (G.eval x) = f.eval x) ∧ γ ≠ 0 ∧
        (∀ y, G.eval (y + γ) = G.eval y + γ) ∧ IsCyclePermPoly (G + C γ * f) 3 := by
  refine ⟨X, 0, 1, ⟨by decide, fun x ↦ by simp [Function.iterate_succ_apply']⟩,
    fun x ↦ by simp, fun x ↦ by simp, one_ne_zero, fun y ↦ by simp,
    ⟨by decide, fun x ↦ by simp [Function.iterate_succ_apply']⟩⟩

end BoolCycles

/-! ### 2. Trace-Kernel Involutions from Linearized Involutions -/

section TraceInvolution

/-- If $L \in E[X]$ is a $|K|$-linearized involution over $E$, $h \in K[X]$ vanishes on
$\mathrm{Tr}_{E/K}(E)$, and $\gamma \in K^\times$, then
$F(X) = L(X) + \gamma h(\mathrm{Tr}_{E/K}(X))$ is an involution over $E$. -/
theorem linearized_add_trace_involution
    {K E : Type*} [Field K] [Finite K] [Field E] [Finite E] [Algebra K E]
    (L : E[X]) (hLlin : L.IsQLinearized (Nat.card K)) (hLinv : IsCyclePermPoly L 2)
    (h : K[X]) (γ : Kˣ)
    (hker : ∀ x : E, h.eval (Algebra.trace K E x) = 0) :
    IsCyclePermPoly
      (L + C (algebraMap K E (γ : K)) * (h.map (algebraMap K E)).comp (tracePoly K E)) 2 := by
  let F : E[X] :=
    L + C (algebraMap K E (γ : K)) * (h.map (algebraMap K E)).comp (tracePoly K E)
  have hhtrace : ∀ z : E, (h.map (algebraMap K E)).eval ((tracePoly K E).eval z) = 0 := by
    intro z
    rw [eval_tracePoly, eval_map, eval₂_eq_sum_range]
    simp only [← map_pow, ← map_mul, ← map_sum, ← eval_eq_sum_range, hker z, map_zero]
  refine isCyclePermPoly_iff.mpr ⟨by decide, fun x ↦ ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]
  calc F.eval (F.eval x)
      = L.eval (L.eval x + algebraMap K E (γ : K) *
          (h.map (algebraMap K E)).eval ((tracePoly K E).eval x)) +
          algebraMap K E (γ : K) *
            (h.map (algebraMap K E)).eval ((tracePoly K E).eval (F.eval x)) := by
          simp [F]
    _ = L.eval (L.eval x) + algebraMap K E (γ : K) *
          (L.eval ((h.map (algebraMap K E)).eval ((tracePoly K E).eval x)) +
            (h.map (algebraMap K E)).eval ((tracePoly K E).eval (F.eval x))) := by
          rw [hLlin.eval_add, ← Algebra.smul_def (γ : K), hLlin.eval_smul, Algebra.smul_def]
          ring
    _ = L.eval (L.eval x) := by
          rw [hhtrace x, hhtrace (F.eval x), hLlin.eval_zero Finite.one_lt_card, add_zero,
            mul_zero, add_zero]
    _ = x := by
          have h2 := hLinv.iterate_eval_eq x
          rwa [Function.iterate_succ_apply', Function.iterate_one] at h2

end TraceInvolution

/-! ### 3. Characteristic-2 Binomial Expansion and Quadruple / Quintuple Cycles -/

section BinomialCycles

/-- Binomial expansion splitting out the endpoints $j = 0$ and $j = k$ for $0 < k$:
$(a + b)^k = a^k + b^k + \sum_{0 < j < k} \binom{k}{j} b^{k - j} a^j$. -/
theorem charTwo_add_pow {F : Type*} [CommRing F]
    (a b : F) {k : ℕ} (hk : 0 < k) :
    (a + b) ^ k = a ^ k + b ^ k +
      ∑ j ∈ Finset.Ioo 0 k, (Nat.choose k j : F) * b ^ (k - j) * a ^ j := by
  rw [add_pow]
  have hIco : Finset.range (k + 1) = insert k (insert 0 (Finset.Ioo 0 k)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hk_not_mem : k ∉ insert 0 (Finset.Ioo 0 k) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo, not_or, not_and]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ioo 0 k := by simp
  rw [hIco, Finset.sum_insert hk_not_mem, Finset.sum_insert h0_not_mem]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
    Nat.choose_zero_right, one_mul, Nat.sub_zero]
  rw [← add_assoc, add_left_cancel_iff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma charTwo_eq_add_iff {F : Type*} [CommRing F] [CharP F 2] (u v w : F) :
    u = v + w ↔ u + v = w := by
  constructor <;> rintro rfl
  · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

private lemma iterate_pow_eq {F : Type*} [CommRing F] (d k : ℕ) (x : F) :
    (fun y : F ↦ y ^ d)^[k] x = x ^ d ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]

private lemma pow_d_pow_eq_self_of_modEq {F : Type*} [Field F] [Finite F]
    {m d n : ℕ} (hd : 0 < d) (hcard : Nat.card F = 2 ^ m) (hdn : d ^ n ≡ 1 [MOD 2 ^ m - 1])
    (x : F) :
    x ^ d ^ n = x := by
  by_cases hx : x = 0
  · subst hx
    exact zero_pow (pow_pos hd n).ne'
  · let _ := Fintype.ofFinite F
    have h1_le : 1 ≤ d ^ n := one_le_pow₀ hd
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1_le).mp hdn.symm
    have hdn_eq : d ^ n = 1 + (2 ^ m - 1) * t := by omega
    have hcard_sub : Fintype.card F - 1 = 2 ^ m - 1 := by
      rw [← Nat.card_eq_fintype_card, hcard]
    rw [hdn_eq, pow_add, pow_mul, ← hcard_sub, FiniteField.pow_card_sub_one_eq_one x hx,
      one_pow, mul_one, pow_one]

private lemma isCyclePermPoly_X_pow_of_modEq {F : Type*} [Field F] [Finite F]
    {m d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hcard : Nat.card F = 2 ^ m) (hdn : d ^ n ≡ 1 [MOD 2 ^ m - 1]) :
    IsCyclePermPoly (X ^ d : F[X]) n := by
  refine isCyclePermPoly_iff.mpr ⟨hn, fun x ↦ ?_⟩
  have hev : (fun y : F ↦ (X ^ d : F[X]).eval y) = fun y : F ↦ y ^ d := by
    ext y
    simp only [eval_pow, eval_X]
  rw [hev, iterate_pow_eq]
  exact pow_d_pow_eq_self_of_modEq hd hcard hdn x

private lemma mul_sum_Ioo_pow_add {F : Type*} [CommRing F] (c γ : F) (a b : ℕ)
    (h : ℕ → ℕ) (hh : ∀ k ∈ Ioo 0 b, k ≤ h k) (f g : ℕ → F) :
    c * γ ^ a * (∑ k ∈ Ioo 0 b, f k * γ ^ (h k - k) * g k) =
      ∑ k ∈ Ioo 0 b, c * f k * γ ^ (a + h k - k) * g k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show c * γ ^ a * (f k * γ ^ (h k - k) * g k) =
      c * f k * (γ ^ a * γ ^ (h k - k)) * g k by ring,
    ← pow_add, Nat.add_sub_assoc (hh k hk)]

private lemma quadruple_rhs_expand {F : Type*} [CommRing F]
    {d : ℕ} (hd : 0 < d) (x γ : F) :
    (fun y : F ↦ y ^ d + γ)^[3] x =
      x ^ d ^ 3 + (γ ^ d ^ 2 + γ ^ d + γ +
        (∑ j ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) j : F) * γ ^ (d ^ 2 - j) * x ^ (d * j)) +
        (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 2 * j)) +
        (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d * j + d - j)) +
        (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
            γ ^ (d - j + d * j - k) * x ^ (d * k))) := by
  let u : F := x ^ d + γ
  have hu_pow : ∀ {r : ℕ}, 0 < r →
      u ^ r = x ^ (d * r) + γ ^ r +
        ∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k) * x ^ (d * k) := by
    intro r hr
    rw [charTwo_add_pow (x ^ d) γ hr]
    congr 1
    · rw [← pow_mul]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]
  have hstep1 : (fun y : F ↦ y ^ d + γ)^[3] x =
      u ^ d ^ 2 + γ ^ d + γ +
        ∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * u ^ (d * j) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    change (u ^ d + γ) ^ d + γ = _
    rw [charTwo_add_pow (u ^ d) γ hd, ← pow_mul, show d * d = d ^ 2 by ring]
    simp_rw [← pow_mul]
    abel
  have hud2 : u ^ d ^ 2 = x ^ d ^ 3 + γ ^ d ^ 2 +
      ∑ j ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) j : F) * γ ^ (d ^ 2 - j) * x ^ (d * j) := by
    rw [hu_pow (pow_pos hd 2), show d * d ^ 2 = d ^ 3 by ring]
  have hsum_j :
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * u ^ (d * j)) =
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 2 * j)) +
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d * j + d - j)) +
      (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
        (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
          γ ^ (d - j + d * j - k) * x ^ (d * k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j := (Finset.mem_Ioo.mp hj).1
    have hj_lt : j < d := (Finset.mem_Ioo.mp hj).2
    rw [hu_pow (mul_pos hd hj_pos), mul_add, mul_add]
    have ht1 : (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d * (d * j)) =
        (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 2 * j) := by
      rw [show d * (d * j) = d ^ 2 * j by ring]
    have ht2 : (Nat.choose d j : F) * γ ^ (d - j) * γ ^ (d * j) =
        (Nat.choose d j : F) * γ ^ (d * j + d - j) := by
      rw [mul_assoc, ← pow_add, show d - j + d * j = d * j + d - j by omega]
    have ht3 := mul_sum_Ioo_pow_add (Nat.choose d j : F) γ (d - j) (d * j) (fun _ ↦ d * j)
      (fun _ hk ↦ (Finset.mem_Ioo.mp hk).2.le) (fun k ↦ (Nat.choose (d * j) k : F))
      (fun k ↦ x ^ (d * k))
    rw [ht1, ht2, ht3]
  rw [hstep1, hud2, hsum_j]
  abel

/-- Function-level characterization of quadruple permutation maps $x \mapsto x^d + \gamma f(x)$
over $F_{2^m}$ when $d^4 \equiv 1 \pmod{2^m - 1}$. -/
theorem quadruple_pow_add_mul_bool_map_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m d : ℕ} (hd : 0 < d) (hcard : Nat.card F = 2 ^ m)
    {γ : F} (hγ : γ ≠ 0) {f : F → F} (hf : ∀ x : F, f x ^ 2 = f x)
    (hinv : ∀ x : F, f (x ^ d) = f x) (hd4 : d ^ 4 ≡ 1 [MOD 2 ^ m - 1]) :
    IsCycleMap (fun x : F ↦ x ^ d + γ * f x) 4 ↔
      IsBoolLinearStructure f γ 0 ∧
        ∀ x : F, f x = 1 →
          γ ^ d ^ 3 + γ ^ d ^ 2 + γ ^ d + γ +
            (∑ j ∈ Ioo 0 (d ^ 2),
              (Nat.choose (d ^ 2) j : F) * γ ^ (d ^ 2 - j) * x ^ (d * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 2 * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d * j + d - j)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k) * x ^ (d * k)) =
          ∑ j ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) j : F) * γ ^ (d ^ 3 - j) * x ^ j := by
  let G : F ≃ F :=
    (isCyclePermPoly_X_pow_of_modEq hd (by decide : 0 < 4) hcard hd4).isPermutation.toEquiv
  have hG_cyc : IsCycleMap G 4 :=
    isCyclePermPoly_X_pow_of_modEq hd (by decide : 0 < 4) hcard hd4
  have hG_apply : ∀ y : F, G y = y ^ d := fun y ↦ by simp [G]
  have hG_fn : (G : F → F) = fun y : F ↦ y ^ d := funext hG_apply
  have hmap : (fun x : F ↦ x ^ d + γ * f x) = fun x : F ↦ G x + γ * f x := by
    ext x
    rw [hG_apply]
  rw [hmap, isCycleMap_add_mul_bool_iff (by decide : 0 < 4) G hG_cyc f hf
    (fun x ↦ by rw [hG_apply, hinv x]) hγ]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [Nat.reduceSub]
  rw [hG_fn, iterate_pow_eq, charTwo_add_pow x γ (pow_pos hd 3), quadruple_rhs_expand hd x γ,
    add_assoc (x ^ d ^ 3), add_left_cancel_iff, eq_comm, charTwo_eq_add_iff]
  have hrew : ∀ a b c e s1 s2 s3 s4 : F,
      (b + c + e + s1 + s2 + s3 + s4) + a = a + b + c + e + s1 + s2 + s3 + s4 := by
    intros
    abel
  rw [hrew]

/-- Polynomial-level characterization of quadruple permutation polynomials
$F(X) = X^d + \gamma f(X)$ over $F_{2^m}$ when $d^4 \equiv 1 \pmod{2^m - 1}$. -/
theorem quadruple_pow_add_mul_bool_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m d : ℕ} (hd : 0 < d) (hcard : Nat.card F = 2 ^ m)
    {γ : F} (hγ : γ ≠ 0) {f : F[X]} (hf : ∀ x : F, f.eval x ^ 2 = f.eval x)
    (hinv : ∀ x : F, f.eval (x ^ d) = f.eval x) (hd4 : d ^ 4 ≡ 1 [MOD 2 ^ m - 1]) :
    IsCyclePermPoly (X ^ d + C γ * f) 4 ↔
      IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 ∧
        ∀ x : F, f.eval x = 1 →
          γ ^ d ^ 3 + γ ^ d ^ 2 + γ ^ d + γ +
            (∑ j ∈ Ioo 0 (d ^ 2),
              (Nat.choose (d ^ 2) j : F) * γ ^ (d ^ 2 - j) * x ^ (d * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 2 * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d * j + d - j)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k) * x ^ (d * k)) =
          ∑ j ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) j : F) * γ ^ (d ^ 3 - j) * x ^ j := by
  have hev : (fun x : F ↦ (X ^ d + C γ * f).eval x) = fun x : F ↦ x ^ d + γ * f.eval x := by
    ext x
    simp
  rw [isCyclePermPoly_def, hev]
  exact quadruple_pow_add_mul_bool_map_iff hd hcard hγ hf hinv hd4

private lemma quintuple_inner_pow {F : Type*} [CommRing F]
    {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x γ : F) :
    ((x ^ d + γ) ^ d + γ) ^ r =
      x ^ (d ^ 2 * r) + γ ^ (d * r) + γ ^ r +
        (∑ l ∈ Ioo 0 (d * r), (Nat.choose (d * r) l : F) * γ ^ (d * r - l) * x ^ (d * l)) +
        (∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k) * x ^ (d ^ 2 * k)) +
        (∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k + d * k)) +
        (∑ k ∈ Ioo 0 r, ∑ l ∈ Ioo 0 (d * k),
          (Nat.choose r k : F) * (Nat.choose (d * k) l : F) *
            γ ^ (r - k + d * k - l) * x ^ (d * l)) := by
  let u : F := x ^ d + γ
  have hu : ∀ {s : ℕ}, 0 < s →
      u ^ s = x ^ (d * s) + γ ^ s +
        ∑ l ∈ Ioo 0 s, (Nat.choose s l : F) * γ ^ (s - l) * x ^ (d * l) := by
    intro s hs
    rw [charTwo_add_pow (x ^ d) γ hs]
    congr 1
    · rw [← pow_mul]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [← pow_mul]
  change (u ^ d + γ) ^ r = _
  rw [charTwo_add_pow (u ^ d) γ hr, ← pow_mul, hu (mul_pos hd hr),
    show d * (d * r) = d ^ 2 * r by ring]
  simp_rw [← pow_mul]
  have hsum :
      (∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k) * u ^ (d * k)) =
      (∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k) * x ^ (d ^ 2 * k)) +
      (∑ k ∈ Ioo 0 r, (Nat.choose r k : F) * γ ^ (r - k + d * k)) +
      (∑ k ∈ Ioo 0 r, ∑ l ∈ Ioo 0 (d * k),
        (Nat.choose r k : F) * (Nat.choose (d * k) l : F) *
          γ ^ (r - k + d * k - l) * x ^ (d * l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Ioo.mp hk).1
    rw [hu (mul_pos hd hk_pos), mul_add, mul_add]
    have ht1 : (Nat.choose r k : F) * γ ^ (r - k) * x ^ (d * (d * k)) =
        (Nat.choose r k : F) * γ ^ (r - k) * x ^ (d ^ 2 * k) := by
      rw [show d * (d * k) = d ^ 2 * k by ring]
    have ht2 : (Nat.choose r k : F) * γ ^ (r - k) * γ ^ (d * k) =
        (Nat.choose r k : F) * γ ^ (r - k + d * k) := by
      rw [mul_assoc, ← pow_add]
    have ht3 := mul_sum_Ioo_pow_add (Nat.choose r k : F) γ (r - k) (d * k) (fun _ ↦ d * k)
      (fun _ hl ↦ (Finset.mem_Ioo.mp hl).2.le) (fun l ↦ (Nat.choose (d * k) l : F))
      (fun l ↦ x ^ (d * l))
    rw [ht1, ht2, ht3]
  rw [hsum]
  abel

private lemma quintuple_rhs_expand {F : Type*} [CommRing F]
    {d : ℕ} (hd : 0 < d) (x γ : F) :
    (fun y : F ↦ y ^ d + γ)^[4] x =
      x ^ d ^ 4 + (γ ^ d ^ 3 + γ ^ d ^ 2 + γ ^ d + γ +
        (∑ l ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) l : F) * γ ^ (d ^ 3 - l) * x ^ (d * l)) +
        (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k) * x ^ (d ^ 2 * k)) +
        (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k + d * k)) +
        (∑ k ∈ Ioo 0 (d ^ 2), ∑ l ∈ Ioo 0 (d * k),
          (Nat.choose (d ^ 2) k : F) * (Nat.choose (d * k) l : F) *
            γ ^ (d ^ 2 - k + d * k - l) * x ^ (d * l)) +
        (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 3 * j)) +
        (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d ^ 2 * j)) +
        (∑ j ∈ Ioo 0 d, ∑ l ∈ Ioo 0 (d ^ 2 * j),
          (Nat.choose d j : F) * (Nat.choose (d ^ 2 * j) l : F) *
            γ ^ (d - j + d ^ 2 * j - l) * x ^ (d * l)) +
        (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d * j)) +
        (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
            γ ^ (d - j + d * j - k) * x ^ (d ^ 2 * k)) +
        (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
            γ ^ (d - j + d * j - k + d * k)) +
        (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k),
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
            γ ^ (d - j + d * j - k + d * k - l) * x ^ (d * l))) := by
  let v : F := (x ^ d + γ) ^ d + γ
  have hstep1 : (fun y : F ↦ y ^ d + γ)^[4] x =
      v ^ d ^ 2 + γ ^ d + γ +
        ∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * v ^ (d * j) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one]
    change (v ^ d + γ) ^ d + γ = _
    rw [charTwo_add_pow (v ^ d) γ hd, ← pow_mul, show d * d = d ^ 2 by ring]
    simp_rw [← pow_mul]
    abel
  have hvd2 : v ^ d ^ 2 =
      x ^ d ^ 4 + γ ^ d ^ 3 + γ ^ d ^ 2 +
        (∑ l ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) l : F) * γ ^ (d ^ 3 - l) * x ^ (d * l)) +
        (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k) * x ^ (d ^ 2 * k)) +
        (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k + d * k)) +
        (∑ k ∈ Ioo 0 (d ^ 2), ∑ l ∈ Ioo 0 (d * k),
          (Nat.choose (d ^ 2) k : F) * (Nat.choose (d * k) l : F) *
            γ ^ (d ^ 2 - k + d * k - l) * x ^ (d * l)) := by
    rw [quintuple_inner_pow hd (pow_pos hd 2) x γ,
      show d ^ 2 * d ^ 2 = d ^ 4 by ring, show d * d ^ 2 = d ^ 3 by ring]
  have hsum_j :
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * v ^ (d * j)) =
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 3 * j)) +
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d ^ 2 * j)) +
      (∑ j ∈ Ioo 0 d, ∑ l ∈ Ioo 0 (d ^ 2 * j),
        (Nat.choose d j : F) * (Nat.choose (d ^ 2 * j) l : F) *
          γ ^ (d - j + d ^ 2 * j - l) * x ^ (d * l)) +
      (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d * j)) +
      (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
        (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
          γ ^ (d - j + d * j - k) * x ^ (d ^ 2 * k)) +
      (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
        (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
          γ ^ (d - j + d * j - k + d * k)) +
      (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k),
        (Nat.choose d j : F) * (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
          γ ^ (d - j + d * j - k + d * k - l) * x ^ (d * l)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < j := (Finset.mem_Ioo.mp hj).1
    rw [quintuple_inner_pow hd (mul_pos hd hj_pos) x γ]
    simp only [mul_add]
    rw [show d ^ 2 * (d * j) = d ^ 3 * j by ring, show d * (d * j) = d ^ 2 * j by ring]
    have ha2 : (Nat.choose d j : F) * γ ^ (d - j) * γ ^ (d ^ 2 * j) =
        (Nat.choose d j : F) * γ ^ (d - j + d ^ 2 * j) := by rw [mul_assoc, ← pow_add]
    have ha3 : (Nat.choose d j : F) * γ ^ (d - j) * γ ^ (d * j) =
        (Nat.choose d j : F) * γ ^ (d - j + d * j) := by rw [mul_assoc, ← pow_add]
    have ha4 := mul_sum_Ioo_pow_add (Nat.choose d j : F) γ (d - j) (d ^ 2 * j)
      (fun _ ↦ d ^ 2 * j) (fun _ hl ↦ (Finset.mem_Ioo.mp hl).2.le)
      (fun l ↦ (Nat.choose (d ^ 2 * j) l : F)) (fun l ↦ x ^ (d * l))
    have ha5 := mul_sum_Ioo_pow_add (Nat.choose d j : F) γ (d - j) (d * j) (fun _ ↦ d * j)
      (fun _ hk ↦ (Finset.mem_Ioo.mp hk).2.le) (fun k ↦ (Nat.choose (d * j) k : F))
      (fun k ↦ x ^ (d ^ 2 * k))
    have ha6 : (Nat.choose d j : F) * γ ^ (d - j) *
        (∑ k ∈ Ioo 0 (d * j), (Nat.choose (d * j) k : F) * γ ^ (d * j - k + d * k)) =
        ∑ k ∈ Ioo 0 (d * j), (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
          γ ^ (d - j + d * j - k + d * k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < d * j := (Finset.mem_Ioo.mp hk).2
      rw [show (Nat.choose d j : F) * γ ^ (d - j) *
            ((Nat.choose (d * j) k : F) * γ ^ (d * j - k + d * k)) =
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
            (γ ^ (d - j) * γ ^ (d * j - k + d * k)) by ring,
        ← pow_add, show d - j + (d * j - k + d * k) = d - j + d * j - k + d * k by omega]
    have ha7 : (Nat.choose d j : F) * γ ^ (d - j) *
        (∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k), (Nat.choose (d * j) k : F) *
          (Nat.choose (d * k) l : F) * γ ^ (d * j - k + d * k - l) * x ^ (d * l)) =
        ∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k), (Nat.choose d j : F) *
          (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
          γ ^ (d - j + d * j - k + d * k - l) * x ^ (d * l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < d * j := (Finset.mem_Ioo.mp hk).2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_lt : l < d * k := (Finset.mem_Ioo.mp hl).2
      rw [show (Nat.choose d j : F) * γ ^ (d - j) * ((Nat.choose (d * j) k : F) *
            (Nat.choose (d * k) l : F) * γ ^ (d * j - k + d * k - l) * x ^ (d * l)) =
          (Nat.choose d j : F) * (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
            (γ ^ (d - j) * γ ^ (d * j - k + d * k - l)) * x ^ (d * l) by ring,
        ← pow_add, show d - j + (d * j - k + d * k - l) = d - j + d * j - k + d * k - l by omega]
    rw [ha2, ha3, ha4, ha5, ha6, ha7]; abel
  rw [hstep1, hvd2, hsum_j]; abel

/-- Function-level characterization of quintuple permutation maps $x \mapsto x^d + \gamma f(x)$
over $F_{2^m}$ when $d^5 \equiv 1 \pmod{2^m - 1}$. -/
theorem quintuple_pow_add_mul_bool_map_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m d : ℕ} (hd : 0 < d) (hcard : Nat.card F = 2 ^ m)
    {γ : F} (hγ : γ ≠ 0) {f : F → F} (hf : ∀ x : F, f x ^ 2 = f x)
    (hinv : ∀ x : F, f (x ^ d) = f x) (hd5 : d ^ 5 ≡ 1 [MOD 2 ^ m - 1]) :
    IsCycleMap (fun x : F ↦ x ^ d + γ * f x) 5 ↔
      IsBoolLinearStructure f γ 0 ∧
        ∀ x : F, f x = 1 →
          γ ^ d ^ 4 + γ ^ d ^ 3 + γ ^ d ^ 2 + γ ^ d + γ +
            (∑ l ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) l : F) * γ ^ (d ^ 3 - l) * x ^ (d * l)) +
            (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k) * x ^ (d ^ 2 * k)) +
            (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k + d * k)) +
            (∑ k ∈ Ioo 0 (d ^ 2), ∑ l ∈ Ioo 0 (d * k),
              (Nat.choose (d ^ 2) k : F) * (Nat.choose (d * k) l : F) *
                γ ^ (d ^ 2 - k + d * k - l) * x ^ (d * l)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 3 * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d ^ 2 * j)) +
            (∑ j ∈ Ioo 0 d, ∑ l ∈ Ioo 0 (d ^ 2 * j),
              (Nat.choose d j : F) * (Nat.choose (d ^ 2 * j) l : F) *
                γ ^ (d - j + d ^ 2 * j - l) * x ^ (d * l)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d * j)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k) * x ^ (d ^ 2 * k)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k + d * k)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
                γ ^ (d - j + d * j - k + d * k - l) * x ^ (d * l)) =
          ∑ j ∈ Ioo 0 (d ^ 4), (Nat.choose (d ^ 4) j : F) * γ ^ (d ^ 4 - j) * x ^ j := by
  let G : F ≃ F :=
    (isCyclePermPoly_X_pow_of_modEq hd (by decide : 0 < 5) hcard hd5).isPermutation.toEquiv
  have hG_cyc : IsCycleMap G 5 :=
    isCyclePermPoly_X_pow_of_modEq hd (by decide : 0 < 5) hcard hd5
  have hG_apply : ∀ y : F, G y = y ^ d := fun y ↦ by simp [G]
  have hG_fn : (G : F → F) = fun y : F ↦ y ^ d := funext hG_apply
  have hmap : (fun x : F ↦ x ^ d + γ * f x) = fun x : F ↦ G x + γ * f x := by
    ext x
    rw [hG_apply]
  rw [hmap, isCycleMap_add_mul_bool_iff (by decide : 0 < 5) G hG_cyc f hf
    (fun x ↦ by rw [hG_apply, hinv x]) hγ]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [Nat.reduceSub]
  rw [hG_fn, iterate_pow_eq, charTwo_add_pow x γ (pow_pos hd 4), quintuple_rhs_expand hd x γ,
    add_assoc (x ^ d ^ 4), add_left_cancel_iff, eq_comm, charTwo_eq_add_iff]
  have hrew : ∀ a rest : F, (rest + a) = a + rest := fun a rest ↦ add_comm rest a
  rw [hrew (γ ^ d ^ 4)]
  simp only [add_assoc]

/-- Polynomial-level characterization of quintuple permutation polynomials
$F(X) = X^d + \gamma f(X)$ over $F_{2^m}$ when $d^5 \equiv 1 \pmod{2^m - 1}$. -/
theorem quintuple_pow_add_mul_bool_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m d : ℕ} (hd : 0 < d) (hcard : Nat.card F = 2 ^ m)
    {γ : F} (hγ : γ ≠ 0) {f : F[X]} (hf : ∀ x : F, f.eval x ^ 2 = f.eval x)
    (hinv : ∀ x : F, f.eval (x ^ d) = f.eval x) (hd5 : d ^ 5 ≡ 1 [MOD 2 ^ m - 1]) :
    IsCyclePermPoly (X ^ d + C γ * f) 5 ↔
      IsBoolLinearStructure (fun x ↦ f.eval x) γ 0 ∧
        ∀ x : F, f.eval x = 1 →
          γ ^ d ^ 4 + γ ^ d ^ 3 + γ ^ d ^ 2 + γ ^ d + γ +
            (∑ l ∈ Ioo 0 (d ^ 3), (Nat.choose (d ^ 3) l : F) * γ ^ (d ^ 3 - l) * x ^ (d * l)) +
            (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k) * x ^ (d ^ 2 * k)) +
            (∑ k ∈ Ioo 0 (d ^ 2), (Nat.choose (d ^ 2) k : F) * γ ^ (d ^ 2 - k + d * k)) +
            (∑ k ∈ Ioo 0 (d ^ 2), ∑ l ∈ Ioo 0 (d * k),
              (Nat.choose (d ^ 2) k : F) * (Nat.choose (d * k) l : F) *
                γ ^ (d ^ 2 - k + d * k - l) * x ^ (d * l)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j) * x ^ (d ^ 3 * j)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d ^ 2 * j)) +
            (∑ j ∈ Ioo 0 d, ∑ l ∈ Ioo 0 (d ^ 2 * j),
              (Nat.choose d j : F) * (Nat.choose (d ^ 2 * j) l : F) *
                γ ^ (d - j + d ^ 2 * j - l) * x ^ (d * l)) +
            (∑ j ∈ Ioo 0 d, (Nat.choose d j : F) * γ ^ (d - j + d * j)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k) * x ^ (d ^ 2 * k)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) *
                γ ^ (d - j + d * j - k + d * k)) +
            (∑ j ∈ Ioo 0 d, ∑ k ∈ Ioo 0 (d * j), ∑ l ∈ Ioo 0 (d * k),
              (Nat.choose d j : F) * (Nat.choose (d * j) k : F) * (Nat.choose (d * k) l : F) *
                γ ^ (d - j + d * j - k + d * k - l) * x ^ (d * l)) =
          ∑ j ∈ Ioo 0 (d ^ 4), (Nat.choose (d ^ 4) j : F) * γ ^ (d ^ 4 - j) * x ^ j := by
  have hev : (fun x : F ↦ (X ^ d + C γ * f).eval x) = fun x : F ↦ x ^ d + γ * f.eval x := by
    ext x
    simp
  rw [isCyclePermPoly_def, hev]
  exact quintuple_pow_add_mul_bool_map_iff hd hcard hγ hf hinv hd5

/-- Counterexample witness for the unquantified constant-sum condition in the quadruple
proposition over `GaloisField 2 4`. -/
theorem exists_quadruple_empty_support_counterexample :
    ∃ γ : GaloisField 2 4, γ ≠ 0 ∧
      IsCyclePermPoly (X ^ 2 + C γ * (0 : (GaloisField 2 4)[X])) 4 ∧
      γ ^ 2 ^ 3 + γ ^ 2 ^ 2 + γ ^ 2 + γ ≠ 0 := by
  classical
  have hcard : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by decide)
  by_contra! hno
  have htr0 : ∀ γ : GaloisField 2 4, γ ^ 2 ^ 3 + γ ^ 2 ^ 2 + γ ^ 2 + γ = 0 := fun γ ↦ by
    by_cases h0 : γ = 0
    · simp [h0]
    · exact hno γ h0 (by
        rw [mul_zero, add_zero]
        exact isCyclePermPoly_X_pow_of_modEq (by decide) (by decide) hcard (by decide))
  let P : (GaloisField 2 4)[X] := X ^ 8 + X ^ 4 + X ^ 2 + X
  have hdeg84 : (X ^ 8 + X ^ 4 : (GaloisField 2 4)[X]).natDegree = 8 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hdeg842 : (X ^ 8 + X ^ 4 + X ^ 2 : (GaloisField 2 4)[X]).natDegree = 8 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg84]; simp), hdeg84]
  have hdegP : P.natDegree = 8 := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg842]; simp), hdeg842]
  have hdeg : P.natDegree ≤ 8 := hdegP.le
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdegP
  let _ := Fintype.ofFinite (GaloisField 2 4)
  have hroots : Fintype.card (GaloisField 2 4) ≤ P.roots.card := by
    have hle : (Finset.univ : Finset (GaloisField 2 4)).val ≤ P.roots := by
      rw [Finset.univ.val.le_iff_count]
      intro γ
      rw [Multiset.count_univ, Polynomial.count_roots]
      exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP_ne).mpr (by
        simpa [P, Polynomial.IsRoot] using htr0 γ))
    simpa using Multiset.card_le_card hle
  have hcard_eq : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, hcard]
    decide
  have hcard_roots : P.roots.card ≤ 8 := (Polynomial.card_roots' P).trans hdeg
  omega

/-- Counterexample witness for the unquantified constant-sum condition in the quintuple
proposition over `GaloisField 2 5` ($d = 2, f = 0, \gamma = 1$). -/
theorem exists_quintuple_empty_support_counterexample :
    ∃ γ : GaloisField 2 5, γ ≠ 0 ∧
      IsCyclePermPoly (X ^ 2 + C γ * (0 : (GaloisField 2 5)[X])) 5 ∧
      γ ^ 2 ^ 4 + γ ^ 2 ^ 3 + γ ^ 2 ^ 2 + γ ^ 2 + γ ≠ 0 := by
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · rw [mul_zero, add_zero]
    exact isCyclePermPoly_X_pow_of_modEq (by decide) (by decide)
      (GaloisField.card 2 5 (by decide)) (by decide)
  · simp only [one_pow]
    have h2 : (2 : GaloisField 2 5) = 0 := CharTwo.two_eq_zero
    intro h0
    have h1 : (1 : GaloisField 2 5) = 0 := by
      calc (1 : GaloisField 2 5) = (1 + 1 + 1 + 1 + 1) - 2 * (1 + 1 : GaloisField 2 5) := by ring
        _ = 0 - 0 := by rw [h0, h2, zero_mul]
        _ = 0 := sub_zero 0
    exact one_ne_zero h1

end BinomialCycles

end Papers.arxiv_2506_21936

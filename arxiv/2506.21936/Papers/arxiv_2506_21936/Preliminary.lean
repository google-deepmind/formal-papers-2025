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

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Preliminaries on $n$-Cycle Permutation Polynomials, Linear Structures, and Dickson Matrices

This module formalizes the foundational definitions and cited preliminary results from Section 2 of
Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R.,
*Some more constructions of $n$-cycle permutation polynomials* (`arXiv:2506.21936v1`):

1. **$n$-cycle permutation polynomials (`IsCycleMap`, `IsCyclePermPoly`)**: a polynomial $f$ over a
   semiring $R$ is an $n$-cycle permutation polynomial if $n > 0$ and the $n$-fold evaluation
   iterate satisfies $f^{(n)}(x) = x$ for all $x \in R$, which automatically implies bijectivity
   (`Polynomial.IsPermutation`) with compositional inverse $f^{(n-1)}$.
2. **$b$-linear structures (`IsLinearStructure`, `IsBoolLinearStructure`)**: for an extension
   $L / K$ of characteristic-$2$ fields, $\gamma \in L^\times$ is a $b$-linear structure ($b \in K$)
   of $f : L \to K$ if $f(x) + f(x + u\gamma) = u b$ for all $x \in L$ and $u \in K$, specializing
   for $K = \mathbb{F}_2$ to $f(x) + f(x + \gamma) = b$ for Boolean functions.
3. **Charpin–Kyureghyan and Charpin–Mesnager–Sarkar criteria**: over a finite field $F$ of
   characteristic $2$, for a permutation polynomial $G \in F[X]$, a Boolean function $f$, and
   $\gamma \in F^\times$, $S(x) = G(x) + \gamma f(x)$ is a permutation polynomial if and only if
   $\gamma$ is a $0$-linear structure of $f \circ G^{-1}$, with compositional inverse
   $S^{-1}(x) = G^{-1}(x + \gamma f(G^{-1}(x)))$.
4. **Wu–Liu Dickson matrix determinant and compositional inverse**: for a $q$-linearized polynomial
   $L(x) = \sum_{i=0}^{m-1} a_i x^{q^i}$ over $F$ ($|F| = q^m$), its $m \times m$ Dickson matrix
   $D_L$ with $(i, j)$-entry $a_{(j - i) \bmod m}^{q^i}$ and $(i, 0)$-cofactors $\bar{a}_i$
   satisfies $\det(D_L) = a_0 \bar{a}_0 + \sum_{i=1}^{m-1} a_{m-i}^{q^i} \bar{a}_i$, permutes $F$ if
   and only if $\det(D_L) \neq 0$, and has inverse
   $L^{-1}(x) = \det(D_L)^{-1} \sum_{i=0}^{m-1} \bar{a}_i x^{q^i}$.
5. **Trace polynomial (`tracePoly`, `eval_tracePoly`, `isQLinearized_tracePoly`)**: for a finite
   field extension $E / K$, $\mathrm{Tr}_{E/K}(X) = \sum_{i=0}^{[E:K]-1} X^{|K|^i} \in E[X]$ is a
   $|K|$-linearized polynomial evaluating to $\mathrm{Tr}_{E/K}(x)$ on $E$.

## Main declarations

- `Papers.arxiv_2506_21936.IsCycleMap`, `Papers.arxiv_2506_21936.IsCyclePermPoly`: $n$-cycle maps
  and $n$-cycle permutation polynomials.
- `Papers.arxiv_2506_21936.IsLinearStructure`,
  `Papers.arxiv_2506_21936.IsBoolLinearStructure`: $b$-linear structures and Boolean linear
  structures.
- `Papers.arxiv_2506_21936.charpinKyureghyan_isPermutation_add_mul`,
  `Papers.arxiv_2506_21936.symm_add_mul_bool_eq`,
  `Papers.arxiv_2506_21936.charpinMesnagerSarkar_symm_eq`: permutation characterization and
  compositional inverse for $G(x) + \gamma f(x)$.
- `Papers.arxiv_2506_21936.linearizedPoly`, `Papers.arxiv_2506_21936.dicksonMatrix`,
  `Papers.arxiv_2506_21936.dicksonCofactor`,
  `Papers.arxiv_2506_21936.det_dicksonMatrix_eq_cofactor_sum`,
  `Papers.arxiv_2506_21936.sum_pow_of_card_eq_pow`,
  `Papers.arxiv_2506_21936.pow_q_pow_eq_of_modEq`,
  `Papers.arxiv_2506_21936.eq_zero_of_sum_frobeniusPow_eq_zero`,
  `Papers.arxiv_2506_21936.wuLiu_isPermutation_iff_det_ne_zero`,
  `Papers.arxiv_2506_21936.wuLiu_inv_eq`: Dickson matrix cofactor expansion, Frobenius-power
  independence, permutation characterization, and inverse formula for $q$-linearized polynomials.
- `Papers.arxiv_2506_21936.tracePoly`, `Papers.arxiv_2506_21936.tracePoly_def`,
  `Papers.arxiv_2506_21936.eval_tracePoly`, `Papers.arxiv_2506_21936.isQLinearized_tracePoly`:
  trace polynomial over finite field extensions.

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`):
  - Section 2 unnumbered display: `linearizedPoly`, `eval_linearizedPoly`,
    `isQLinearized_linearizedPoly`.
  - Section 2 Eq. (1): `tracePoly`, `tracePoly_def`, `eval_tracePoly`, `isQLinearized_tracePoly`.
  - Definition 2.1: `IsCycleMap`, `IsCyclePermPoly`.
  - Definition 2.2: `IsLinearStructure`, `IsBoolLinearStructure`,
    `isLinearStructure_zmod_two_iff`.
  - Lemma 2.1: `bijective_add_mul_bool_iff`, `charpinKyureghyan_isPermutation_add_mul`.
  - Lemma 2.2: `symm_add_mul_bool_eq`, `charpinMesnagerSarkar_symm_eq`.
  - Theorem 2.1 (Eqs. (2)–(3)): `dicksonMatrix`, `dicksonCofactor`,
    `det_dicksonMatrix_eq_cofactor_sum`, `wuLiu_isPermutation_iff_det_ne_zero`, `wuLiu_inv_eq`.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2506_21936

/-! ### 1. $n$-Cycle Maps and $n$-Cycle Permutation Polynomials -/

section CyclePermPoly

/-- A self-map $g : \alpha \to \alpha$ is an $n$-cycle map if $n > 0$ and $g^{[n]}(x) = x$ for all
$x \in \alpha$. -/
@[expose, nolint defsWithUnderscore]
def IsCycleMap {α : Type*} (g : α → α) (n : ℕ) : Prop :=
  0 < n ∧ ∀ x : α, g^[n] x = x

/-- Definitional unfolding of `IsCycleMap`. -/
theorem isCycleMap_def {α : Type*} (g : α → α) (n : ℕ) :
    IsCycleMap g n = (0 < n ∧ ∀ x : α, g^[n] x = x) :=
  rfl

/-- Equivalence characterization of `IsCycleMap`. -/
@[simp, grind =]
theorem isCycleMap_iff {α : Type*} {g : α → α} {n : ℕ} :
    IsCycleMap g n ↔ 0 < n ∧ ∀ x : α, g^[n] x = x :=
  Iff.rfl

/-- An $n$-cycle map has $0 < n$. -/
theorem IsCycleMap.pos {α : Type*} {g : α → α} {n : ℕ} (hg : IsCycleMap g n) : 0 < n :=
  hg.1

/-- An $n$-cycle map satisfies $g^{[n]}(x) = x$ for every $x$. -/
theorem IsCycleMap.iterate_eq {α : Type*} {g : α → α} {n : ℕ} (hg : IsCycleMap g n) (x : α) :
    g^[n] x = x :=
  hg.2 x

/-- Every $n$-cycle map is bijective, with two-sided inverse $g^{[n - 1]}$. -/
theorem IsCycleMap.bijective {α : Type*} {g : α → α} {n : ℕ} (hg : IsCycleMap g n) :
    Function.Bijective g := by
  have hn : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hg.1
  refine Function.bijective_iff_has_inverse.mpr ⟨g^[n - 1], fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← Function.iterate_succ_apply g (n - 1) x, hn, hg.2 x]
  · rw [← Function.iterate_succ_apply' g (n - 1) x, hn, hg.2 x]

/-- For an $n$-cycle map $g$, the $(n - 1)$-st iterate equals the inverse equivalence. -/
theorem IsCycleMap.iterate_pred_eq_symm {α : Type*} {g : α → α} {n : ℕ} (hg : IsCycleMap g n)
    (x : α) : g^[n - 1] x = (Equiv.ofBijective g hg.bijective).symm x := by
  have hn : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hg.1
  apply (Equiv.ofBijective g hg.bijective).injective
  rw [Equiv.ofBijective_apply, Equiv.apply_symm_apply, ← Function.iterate_succ_apply' g (n - 1) x,
    hn, hg.2 x]

/-- A polynomial $f \in R[X]$ is an $n$-cycle permutation polynomial if $n > 0$ and its evaluation
map satisfies $f^{(n)}(x) = x$ for all $x \in R$. -/
@[expose, nolint defsWithUnderscore]
def IsCyclePermPoly {R : Type*} [Semiring R] (f : R[X])
    (n : ℕ) : Prop :=
  IsCycleMap (fun x : R ↦ f.eval x) n

/-- Definitional unfolding of `IsCyclePermPoly`. -/
theorem isCyclePermPoly_def {R : Type*} [Semiring R] (f : R[X]) (n : ℕ) :
    IsCyclePermPoly f n = (0 < n ∧ ∀ x : R, (fun y : R ↦ f.eval y)^[n] x = x) :=
  rfl

/-- Equivalence characterization of `IsCyclePermPoly`. -/
@[simp, grind =]
theorem isCyclePermPoly_iff {R : Type*} [Semiring R] {f : R[X]} {n : ℕ} :
    IsCyclePermPoly f n ↔ 0 < n ∧ ∀ x : R, (fun y : R ↦ f.eval y)^[n] x = x :=
  Iff.rfl

/-- An $n$-cycle permutation polynomial has $0 < n$. -/
theorem IsCyclePermPoly.pos {R : Type*} [Semiring R] {f : R[X]} {n : ℕ}
    (hf : IsCyclePermPoly f n) : 0 < n :=
  hf.1

/-- An $n$-cycle permutation polynomial satisfies $f^{(n)}(x) = x$ for all $x \in R$. -/
theorem IsCyclePermPoly.iterate_eval_eq {R : Type*} [Semiring R] {f : R[X]} {n : ℕ}
    (hf : IsCyclePermPoly f n) (x : R) : (fun y : R ↦ f.eval y)^[n] x = x :=
  hf.2 x

/-- Every $n$-cycle permutation polynomial is a permutation polynomial (`Polynomial.IsPermutation`).
-/
theorem IsCyclePermPoly.isPermutation {R : Type*} [Semiring R] {f : R[X]} {n : ℕ}
    (hf : IsCyclePermPoly f n) : f.IsPermutation :=
  IsCycleMap.bijective hf

/-- For an $n$-cycle permutation polynomial $f$, the $(n - 1)$-st iterate of evaluation equals the
compositional inverse `hf.isPermutation.toEquiv.symm`. -/
theorem IsCyclePermPoly.iterate_pred_eval_eq_symm {R : Type*} [Semiring R] {f : R[X]} {n : ℕ}
    (hf : IsCyclePermPoly f n) (x : R) :
    (fun y : R ↦ f.eval y)^[n - 1] x = hf.isPermutation.toEquiv.symm x :=
  IsCycleMap.iterate_pred_eq_symm hf x

end CyclePermPoly

/-! ### 2. $b$-Linear Structures and Boolean Linear Structures -/

section LinearStructure

/-- For an algebra $L / K$, $\gamma \in L^\times$ is a $b$-linear structure ($b \in K$) of
$f : L \to K$ if $f(x) + f(x + u \cdot \gamma) = u b$ for all $x \in L$ and $u \in K$. -/
@[expose, nolint defsWithUnderscore]
def IsLinearStructure {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (f : L → K) (γ : L) (b : K) : Prop :=
  γ ≠ 0 ∧ ∀ (x : L) (u : K), f x + f (x + u • γ) = u * b

/-- Definitional unfolding of `IsLinearStructure`. -/
theorem isLinearStructure_def {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (f : L → K) (γ : L) (b : K) :
    IsLinearStructure f γ b = (γ ≠ 0 ∧ ∀ (x : L) (u : K), f x + f (x + u • γ) = u * b) :=
  rfl

/-- Equivalence characterization of `IsLinearStructure`. -/
@[simp, grind =]
theorem isLinearStructure_iff {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {f : L → K} {γ : L} {b : K} :
    IsLinearStructure f γ b ↔ γ ≠ 0 ∧ ∀ (x : L) (u : K), f x + f (x + u • γ) = u * b :=
  Iff.rfl

/-- For a map $f : L \to F$ into a characteristic-$2$ ring, $\gamma \neq 0$ is a $b$-linear
structure of $f$ if $f(x) + f(x + \gamma) = b$ for all $x \in L$. -/
@[expose, nolint defsWithUnderscore]
def IsBoolLinearStructure {L F : Type*} [AddCommMonoid L]
    [AddCommMonoid F] (f : L → F) (γ : L) (b : F) : Prop :=
  γ ≠ 0 ∧ ∀ x : L, f x + f (x + γ) = b

/-- Definitional unfolding of `IsBoolLinearStructure`. -/
theorem isBoolLinearStructure_def {L F : Type*} [AddCommMonoid L] [AddCommMonoid F]
    (f : L → F) (γ : L) (b : F) :
    IsBoolLinearStructure f γ b = (γ ≠ 0 ∧ ∀ x : L, f x + f (x + γ) = b) :=
  rfl

/-- Equivalence characterization of `IsBoolLinearStructure`. -/
@[simp, grind =]
theorem isBoolLinearStructure_iff {L F : Type*} [AddCommMonoid L] [AddCommMonoid F]
    {f : L → F} {γ : L} {b : F} :
    IsBoolLinearStructure f γ b ↔ γ ≠ 0 ∧ ∀ x : L, f x + f (x + γ) = b :=
  Iff.rfl

/-- When the base field is `ZMod 2`, `IsLinearStructure` coincides with `IsBoolLinearStructure`. -/
theorem isLinearStructure_zmod_two_iff {L : Type*} [CommRing L] [Algebra (ZMod 2) L]
    {f : L → ZMod 2} {γ : L} {b : ZMod 2} :
    IsLinearStructure f γ b ↔ IsBoolLinearStructure f γ b := by
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x u ↦ ?_⟩
  · simpa using h x 1
  · fin_cases u
    · change f x + f (x + (0 : ZMod 2) • γ) = (0 : ZMod 2) * b
      rw [zero_smul, add_zero, zero_mul]
      exact CharTwo.add_self_eq_zero (f x)
    · change f x + f (x + (1 : ZMod 2) • γ) = (1 : ZMod 2) * b
      rw [one_smul, one_mul]
      exact h x

end LinearStructure

/-! ### 3. Permutation Criterion and Inverse for $G(x) + \gamma f(x)$ -/

section BoolPerturbation

/-- Over a field $F$, $y^2 = y$ holds if and only if $y = 0$ or $y = 1$. -/
theorem sq_eq_self_iff_zero_or_one {F : Type*} [Field F] (y : F) :
    y ^ 2 = y ↔ y = 0 ∨ y = 1 := by
  constructor
  · intro hy
    have hfac : y * (y - 1) = 0 := by
      calc y * (y - 1) = y ^ 2 - y := by ring
        _ = 0 := sub_eq_zero.mpr hy
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

/-- Function-level Charpin–Kyureghyan criterion: over a finite field $F$ of characteristic $2$, for
a bijection $G : F \simeq F$, a Boolean map $g : F \to F$, and $\gamma \in F^\times$, the map
$x \mapsto G(x) + \gamma g(x)$ is bijective if and only if $\gamma$ is a $0$-linear structure of
$g \circ G^{-1}$. -/
theorem bijective_add_mul_bool_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    (G : F ≃ F) {g : F → F} (hg : ∀ x : F, g x ^ 2 = g x) {γ : F} (hγ : γ ≠ 0) :
    Function.Bijective (fun x : F ↦ G x + γ * g x) ↔
      IsBoolLinearStructure (fun y : F ↦ g (G.symm y)) γ 0 := by
  have hcomp : (fun x : F ↦ G x + γ * g x) = (fun y : F ↦ y + γ * g (G.symm y)) ∘ G := by
    ext x
    simp
  rw [hcomp, G.bijective.of_comp_iff, ← Finite.injective_iff_bijective,
    isBoolLinearStructure_iff]
  refine ⟨fun hinj ↦ ⟨hγ, fun y ↦ ?_⟩, fun ⟨_, hlin⟩ y₁ y₂ heq ↦ ?_⟩
  · rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm y)) with h0 | h1
    · rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm (y + γ))) with h0'' | h1''
      · rw [h0, h0'', add_zero]
      · exfalso
        have hy_eq : y + γ = y := hinj (by simp [h0, h1'', add_assoc, CharTwo.add_self_eq_zero])
        have hy_zero : γ = 0 := by
          calc γ = (y + γ) + y := by
                rw [add_comm y γ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = y + y := by rw [hy_eq]
            _ = 0 := CharTwo.add_self_eq_zero y
        exact hγ hy_zero
    · rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm (y + γ))) with h0'' | h1''
      · exfalso
        have hy_eq : y = y + γ := hinj (by simp [h1, h0''])
        have hy_zero : γ = 0 := by
          calc γ = (y + γ) + y := by
                rw [add_comm y γ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = y + y := by rw [← hy_eq]
            _ = 0 := CharTwo.add_self_eq_zero y
        exact hγ hy_zero
      · rw [h1, h1'']
        exact CharTwo.add_self_eq_zero 1
  · dsimp only at heq
    rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm y₁)) with h1 | h1 <;>
      rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm y₂)) with h2 | h2
    · rw [h1, h2] at heq
      exact add_right_cancel heq
    · exfalso
      rw [h1, h2, mul_zero, add_zero, mul_one] at heq
      have hsum := hlin y₂
      rw [← heq, h1, h2, add_zero] at hsum
      exact one_ne_zero hsum
    · exfalso
      rw [h1, h2, mul_one, mul_zero, add_zero] at heq
      have hsum := hlin y₁
      rw [heq, h1, h2, add_zero] at hsum
      exact one_ne_zero hsum
    · rw [h1, h2] at heq
      exact add_right_cancel heq

/-- Function-level Charpin–Mesnager–Sarkar inverse formula: under the hypotheses of
`bijective_add_mul_bool_iff`, if $S(x) = G(x) + \gamma g(x)$ is bijective, then its inverse is
$S^{-1}(x) = G^{-1}(x + \gamma g(G^{-1}(x)))$. -/
theorem symm_add_mul_bool_eq {F : Type*} [Field F] [Finite F] [CharP F 2]
    (G : F ≃ F) {g : F → F} (hg : ∀ x : F, g x ^ 2 = g x) {γ : F} (hγ : γ ≠ 0)
    (hS : Function.Bijective (fun x : F ↦ G x + γ * g x)) (x : F) :
    (Equiv.ofBijective _ hS).symm x = G.symm (x + γ * g (G.symm x)) := by
  have hlin : ∀ y : F, g (G.symm y) + g (G.symm (y + γ)) = 0 :=
    ((bijective_add_mul_bool_iff G hg hγ).mp hS).2
  apply (Equiv.ofBijective _ hS).injective
  rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
  rcases (sq_eq_self_iff_zero_or_one _).mp (hg (G.symm x)) with h0 | h1
  · simp [h0]
  · have h01 : g (G.symm (x + γ)) = 1 := by
      have hs := hlin x
      rw [h1, CharTwo.add_eq_zero] at hs
      exact hs.symm
    rw [h1, mul_one, h01, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Charpin–Kyureghyan permutation criterion**: over a finite field $F$ of characteristic $2$,
let $G \in F[X]$ be a permutation polynomial, $f \in F[X]$ be a Boolean polynomial
($f(x)^2 = f(x)$ for all $x \in F$), and $\gamma \in F^\times$. Then $S(x) = G(x) + \gamma f(x)$
is a permutation polynomial over $F$ if and only if $\gamma$ is a $0$-linear structure of
$f \circ G^{-1}$. -/
theorem charpinKyureghyan_isPermutation_add_mul {F : Type*} [Field F] [Finite F] [CharP F 2]
    {G f : F[X]} (hG : G.IsPermutation) (hf : ∀ x : F, f.eval x ^ 2 = f.eval x)
    {γ : F} (hγ : γ ≠ 0) :
    (G + C γ * f).IsPermutation ↔
      IsBoolLinearStructure (fun y : F ↦ f.eval (hG.toEquiv.symm y)) γ 0 := by
  rw [Polynomial.isPermutation_iff]
  have hev : (fun x : F ↦ (G + C γ * f).eval x) = fun x : F ↦ hG.toEquiv x + γ * f.eval x := by
    ext x
    simp
  rw [hev]
  exact bijective_add_mul_bool_iff hG.toEquiv hf hγ

/-- **Charpin–Mesnager–Sarkar inverse formula**: under the hypotheses of
`charpinKyureghyan_isPermutation_add_mul`, if $S(x) = G(x) + \gamma f(x)$ is a permutation
polynomial over $F$, then $S^{-1}(x) = G^{-1}(x + \gamma f(G^{-1}(x)))$ for all $x \in F$. -/
theorem charpinMesnagerSarkar_symm_eq {F : Type*} [Field F] [Finite F] [CharP F 2]
    {G f : F[X]} (hG : G.IsPermutation) (hf : ∀ x : F, f.eval x ^ 2 = f.eval x)
    {γ : F} (hγ : γ ≠ 0) (hS : (G + C γ * f).IsPermutation) (x : F) :
    hS.toEquiv.symm x = hG.toEquiv.symm (x + γ * f.eval (hG.toEquiv.symm x)) := by
  have hev : (fun y : F ↦ (G + C γ * f).eval y) = fun y : F ↦ hG.toEquiv y + γ * f.eval y := by
    ext y
    simp
  have hS' : Function.Bijective (fun y : F ↦ hG.toEquiv y + γ * f.eval y) := by
    rw [← hev]
    exact hS
  have hsymm : hS.toEquiv.symm x = (Equiv.ofBijective _ hS').symm x := by
    apply hS.toEquiv.injective
    have hev' : ∀ y : F, (G + C γ * f).eval y = hG.toEquiv y + γ * f.eval y := fun y ↦ by simp
    rw [Equiv.apply_symm_apply, hS.toEquiv_apply, hev', ← Equiv.ofBijective_apply _ hS',
      Equiv.apply_symm_apply]
  rw [hsymm]
  exact symm_add_mul_bool_eq hG.toEquiv hf hγ hS' x

end BoolPerturbation

/-! ### 4. Dickson Matrices and Wu–Liu Compositional Inverse of Linearized Polynomials -/

section DicksonMatrix

/-- The $q$-linearized polynomial $L(X) = \sum_{i=0}^{m-1} a_i X^{q^i} \in F[X]$ associated to a
coefficient tuple $a : \mathrm{Fin}\, m \to F$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearizedPoly {F : Type*} [CommRing F]
    (q : ℕ) {m : ℕ} (a : Fin m → F) : F[X] :=
  ∑ i : Fin m, C (a i) * X ^ q ^ (i : ℕ)

/-- Definitional unfolding of `linearizedPoly`. -/
theorem linearizedPoly_def {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F) :
    linearizedPoly q a = ∑ i : Fin m, C (a i) * X ^ q ^ (i : ℕ) :=
  rfl

/-- Evaluation of `linearizedPoly q a` at $x \in F$. -/
@[simp]
theorem eval_linearizedPoly {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F) (x : F) :
    (linearizedPoly q a).eval x = ∑ i : Fin m, a i * x ^ q ^ (i : ℕ) := by
  rw [linearizedPoly_def, ← coe_evalRingHom, map_sum]
  simp

/-- `linearizedPoly q a` is $q$-linearized (`Polynomial.IsQLinearized`). -/
theorem isQLinearized_linearizedPoly {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F) :
    (linearizedPoly q a).IsQLinearized q := by
  rw [linearizedPoly_def]
  refine Finset.univ.sum_induction _ (fun (P : F[X]) ↦ P.IsQLinearized q)
    (fun _ _ hp hq ↦ hp.add hq) (IsQLinearized.zero q) fun i _ ↦ ?_
  exact IsQLinearized.C_mul_X_pow q i.1 (a i)

/-- The $m \times m$ Dickson matrix $D_L$ of $L(X) = \sum_{i=0}^{m-1} a_i X^{q^i}$, with
$(i, j)$-entry $a_{(j - i) \bmod m}^{q^i}$. -/
@[expose, nolint defsWithUnderscore]
def dicksonMatrix {F : Type*} [CommRing F] (q : ℕ) {m : ℕ}
    (a : Fin m → F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j ↦ a ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (Fin.pos i)⟩ ^ q ^ (i : ℕ)

/-- Definitional unfolding of `dicksonMatrix`. -/
theorem dicksonMatrix_def {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F) :
    dicksonMatrix q a =
      Matrix.of fun i j ↦ a ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (Fin.pos i)⟩ ^ q ^ (i : ℕ) :=
  rfl

/-- Entry formula for `dicksonMatrix`. -/
@[simp]
theorem dicksonMatrix_apply {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F)
    (i j : Fin m) :
    dicksonMatrix q a i j = a ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (Fin.pos i)⟩ ^ q ^ (i : ℕ) :=
  rfl

/-- The $(i, 0)$-th cofactor $\bar{a}_i$ of the Dickson matrix $D_L$. -/
@[expose, nolint defsWithUnderscore]
def dicksonCofactor {F : Type*} [CommRing F] (q : ℕ) {m : ℕ}
    (a : Fin m → F) (i : Fin m) : F :=
  (dicksonMatrix q a).adjugate ⟨0, Fin.pos i⟩ i

/-- Definitional unfolding of `dicksonCofactor`. -/
theorem dicksonCofactor_def {F : Type*} [CommRing F] (q : ℕ) {m : ℕ} (a : Fin m → F)
    (i : Fin m) :
    dicksonCofactor q a i = (dicksonMatrix q a).adjugate ⟨0, Fin.pos i⟩ i :=
  rfl

/-- Expressing `dicksonCofactor` directly as a determinant with row $i$ replaced by $e_0$. -/
theorem dicksonCofactor_eq_det_updateRow {F : Type*} [CommRing F] (q : ℕ) {m : ℕ}
    (a : Fin m → F) (i : Fin m) :
    dicksonCofactor q a i =
      ((dicksonMatrix q a).updateRow i (Pi.single ⟨0, Fin.pos i⟩ 1)).det := by
  rw [dicksonCofactor_def, Matrix.adjugate_apply]

/-- Column-$0$ cofactor expansion of $\det(D_L)$:
$\det(D_L) = a_0 \bar{a}_0 + \sum_{i \neq 0} a_{m - i}^{q^i} \bar{a}_i$. -/
theorem det_dicksonMatrix_eq_cofactor_sum {F : Type*} [CommRing F] (q : ℕ) {m : ℕ}
    (hm : 0 < m) (a : Fin m → F) :
    (dicksonMatrix q a).det =
      a ⟨0, hm⟩ * dicksonCofactor q a ⟨0, hm⟩ +
        ∑ i ∈ Finset.univ.erase ⟨0, hm⟩,
          a ⟨(m - i.1) % m, Nat.mod_lt _ hm⟩ ^ q ^ i.1 * dicksonCofactor q a i := by
  have hadj : ((dicksonMatrix q a).adjugate * dicksonMatrix q a) ⟨0, hm⟩ ⟨0, hm⟩ =
      (dicksonMatrix q a).det := by
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [← hadj, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
  congr 1
  · rw [dicksonMatrix_apply, dicksonCofactor_def, mul_comm]
    simp only [pow_zero, pow_one, zero_add, Nat.sub_zero, Nat.mod_self]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonMatrix_apply, dicksonCofactor_def, mul_comm, zero_add]

private lemma exists_prime_pow_of_card_eq_pow {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) :
    ∃ p k : ℕ, p.Prime ∧ CharP F p ∧ q = p ^ k := by
  let _ := Fintype.ofFinite F
  obtain ⟨p, _, r, hp, hcard_p⟩ := FiniteField.card' F
  have hpow_eq : q ^ m = p ^ (r : ℕ) :=
    hcard.symm.trans (Nat.card_eq_fintype_card.trans hcard_p)
  have hqdvd : q ∣ p ^ (r : ℕ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨q ^ m', by rw [← hpow_eq, Nat.pow_succ']⟩
  obtain ⟨k, _, hqk⟩ := (Nat.dvd_prime_pow hp).mp hqdvd
  exact ⟨p, k, hp, inferInstance, hqk⟩

private lemma add_pow_of_card_eq_pow {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) (x y : F) :
    (x + y) ^ q = x ^ q + y ^ q := by
  obtain ⟨p, k, hp, _, rfl⟩ := exists_prime_pow_of_card_eq_pow hm hcard
  have hfp : Fact p.Prime := ⟨hp⟩
  exact add_pow_char_pow x y p k

/-- Over a finite field $F$ of cardinality $q^m$ ($m > 0$), the $q$-th power distributes over
finite sums: $(\sum_{i \in s} f(i))^q = \sum_{i \in s} f(i)^q$. -/
theorem sum_pow_of_card_eq_pow {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) {ι : Type*} (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p, k, hp, _, rfl⟩ := exists_prime_pow_of_card_eq_pow hm hcard
    simp [zero_pow (pow_ne_zero k hp.ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_of_card_eq_pow hm hcard, ih, Finset.sum_insert ha]

/-- Over a finite field $F$ of cardinality $q^m$, $x^{q^{e_1}} = x^{q^{e_2}}$ whenever
$e_1 \equiv e_2 \pmod m$. -/
theorem pow_q_pow_eq_of_modEq {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hcard : Nat.card F = q ^ m) (x : F) {e₁ e₂ : ℕ} (hmod : e₁ ≡ e₂ [MOD m]) :
    x ^ q ^ e₁ = x ^ q ^ e₂ := by
  let _ := Fintype.ofFinite F
  have hqm : ∀ (y : F) (t : ℕ), y ^ q ^ (m * t) = y := by
    intro y t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [mul_add, mul_one, pow_add, pow_mul, ← hcard, Nat.card_eq_fintype_card,
        FiniteField.pow_card, iht]
  rcases le_or_gt e₁ e₂ with hle | hlt
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have he₂ : e₂ = e₁ + m * t := by omega
    rw [he₂, pow_add, pow_mul, hqm _ t]
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    have he₁ : e₁ = e₂ + m * t := by omega
    rw [he₁, pow_add, pow_mul, hqm _ t]

private lemma dicksonMatrix_mulVec_frobenius {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) (a : Fin m → F) (x : F) (i : Fin m) :
    (dicksonMatrix q a *ᵥ fun j : Fin m ↦ x ^ q ^ j.1) i =
      ((linearizedPoly q a).eval x) ^ q ^ i.1 := by
  rw [Matrix.mulVec, eval_linearizedPoly]
  have hpow_iter : ∀ (r : ℕ) (y : F), (∑ j : Fin m, a j * y ^ q ^ j.1) ^ q ^ r =
      ∑ j : Fin m, a j ^ q ^ r * y ^ q ^ (r + j.1) := by
    intro r y
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ, pow_mul, ihr, sum_pow_of_card_eq_pow hm hcard]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ, add_assoc, add_comm j.1 1,
        ← add_assoc]
  rw [hpow_iter i.1 x]
  let e : Fin m ≃ Fin m :=
    { toFun := fun j ↦ ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ hm⟩
      invFun := fun k ↦ ⟨(k.1 + i.1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun j ↦ Fin.ext (by
        have hi : i.1 < m := i.2
        have hj : j.1 < m := j.2
        dsimp only
        rw [Nat.mod_add_mod, show j.1 + m - i.1 + i.1 = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      right_inv := fun k ↦ Fin.ext (by
        have hi : i.1 < m := i.2
        have hk : k.1 < m := k.2
        dsimp only
        by_cases hlt : k.1 + i.1 < m
        · rw [Nat.mod_eq_of_lt hlt, show k.1 + i.1 + m - i.1 = k.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hlt2 : k.1 + i.1 - m < m := by omega
          rw [Nat.mod_eq_sub_mod (show m ≤ k.1 + i.1 by omega), Nat.mod_eq_of_lt hlt2,
            show k.1 + i.1 - m + m - i.1 = k.1 by omega, Nat.mod_eq_of_lt hk]) }
  refine Fintype.sum_equiv e _ (fun k ↦ a k ^ q ^ i.1 * x ^ q ^ (i.1 + k.1)) fun j ↦ ?_
  simp only [dicksonMatrix_apply, e, Equiv.coe_fn_mk]
  congr 1
  refine pow_q_pow_eq_of_modEq hcard x ?_
  have hi : i.1 < m := i.2
  have hj : j.1 < m := j.2
  rw [Nat.ModEq, Nat.add_mod_mod, show i.1 + (j.1 + m - i.1) = j.1 + m by omega,
    Nat.add_mod_right]

private lemma adjugate_dicksonMatrix_apply_zero {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) (a : Fin m → F) (x : F) :
    ∑ i : Fin m, dicksonCofactor q a i * ((linearizedPoly q a).eval x) ^ q ^ i.1 =
      (dicksonMatrix q a).det * x := by
  have h1 : ((dicksonMatrix q a).adjugate *ᵥ
      (dicksonMatrix q a *ᵥ fun j : Fin m ↦ x ^ q ^ j.1)) ⟨0, hm⟩ =
      ((dicksonMatrix q a).det • fun j : Fin m ↦ x ^ q ^ j.1) ⟨0, hm⟩ := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Pi.smul_apply, smul_eq_mul, pow_zero, pow_one] at h1
  rw [← h1, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dicksonCofactor_def, dicksonMatrix_mulVec_frobenius hm hcard a x i]

/-- Linear independence of the $q$-Frobenius powers $\{x \mapsto x^{q^i} : 0 \le i < m\}$ over
a finite field $F$ of cardinality $q^m$ ($m > 0$): if $\sum_{i=0}^{m-1} c_i x^{q^i} = 0$ for all
$x \in F$, then $c_i = 0$ for every $i$. -/
theorem eq_zero_of_sum_frobeniusPow_eq_zero {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) {c : Fin m → F}
    (hc : ∀ x : F, (∑ i : Fin m, c i * x ^ q ^ i.1) = 0) :
    ∀ i : Fin m, c i = 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hq1 : 1 < q := by
    by_contra hle
    have hq_le : q ≤ 1 := Nat.le_of_not_lt hle
    have hcard_le : Nat.card F ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with rfl | rfl <;>
        simp [hm.ne'] at hcard
      rw [Nat.card_eq_fintype_card]
      exact hcard.le
    exact absurd Finite.one_lt_card (Nat.not_lt.mpr hcard_le)
  have hlin_zero : linearizedPoly q c = 0 := by
    by_contra hne
    have hdeg_lt : (linearizedPoly q c).natDegree < Nat.card F := by
      rw [hcard, linearizedPoly_def]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨pow_pos (zero_lt_one.trans hq1) m, fun i _ ↦ ?_⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c i) (q ^ i.1)) ?_
      exact Nat.pow_lt_pow_right hq1 i.2
    have hroots : Fintype.card F ≤ (linearizedPoly q c).roots.card := by
      have : (Finset.univ : Finset F).val ≤ (linearizedPoly q c).roots := by
        rw [Finset.univ.val.le_iff_count]
        intro x
        rw [Multiset.count_univ, Polynomial.count_roots]
        exact Nat.succ_le_of_lt
          ((Polynomial.rootMultiplicity_pos hne).mpr (by simpa [Polynomial.IsRoot] using hc x))
      simpa using Multiset.card_le_card this
    rw [← Nat.card_eq_fintype_card] at hroots
    exact absurd hdeg_lt (not_lt_of_ge (hroots.trans (Polynomial.card_roots' _)))
  intro i
  have hcoeff := congr_arg (fun P : F[X] ↦ Polynomial.lcoeff F (q ^ i.1) P) hlin_zero
  rw [map_zero, linearizedPoly_def, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have hinj : q ^ j.1 ≠ q ^ i.1 := fun heq ↦
      hji (Fin.ext (Nat.pow_right_injective hq1 heq))
    simp [hinj.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Wu–Liu permutation criterion**: over a finite field $F$ of cardinality $q^m$ ($m > 0$), a
$q$-linearized polynomial $L(X) = \sum_{i=0}^{m-1} a_i X^{q^i}$ is a permutation polynomial over
$F$ if and only if $\det(D_L) \neq 0$. -/
theorem wuLiu_isPermutation_iff_det_ne_zero {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) (a : Fin m → F) :
    (linearizedPoly q a).IsPermutation ↔ (dicksonMatrix q a).det ≠ 0 := by
  rw [Polynomial.isPermutation_iff, Finite.injective_iff_bijective.symm]
  constructor
  · intro hinj hdet
    have hdetT : (dicksonMatrix q a)ᵀ.det = 0 := by simpa [Matrix.det_transpose] using hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hzero : ∀ x : F, (∑ i : Fin m, v i * ((linearizedPoly q a).eval x) ^ q ^ i.1) = 0 := by
      intro x
      have hdot : dotProduct v (dicksonMatrix q a *ᵥ fun j : Fin m ↦ x ^ q ^ j.1) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv_mul, zero_dotProduct]
      rw [← hdot]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dicksonMatrix_mulVec_frobenius hm hcard a x i]
    have hsurj : Function.Surjective (fun x : F ↦ (linearizedPoly q a).eval x) :=
      Finite.injective_iff_bijective.mp hinj |>.2
    have hzero_y : ∀ y : F, (∑ i : Fin m, v i * y ^ q ^ i.1) = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact hzero x
    exact hv_ne (funext (eq_zero_of_sum_frobeniusPow_eq_zero hm hcard hzero_y))
  · intro hdet x₁ x₂ heq
    dsimp only at heq
    have h1 := adjugate_dicksonMatrix_apply_zero hm hcard a x₁
    have h2 := adjugate_dicksonMatrix_apply_zero hm hcard a x₂
    rw [heq] at h1
    exact mul_left_cancel₀ hdet (h1.symm.trans h2)

/-- **Wu–Liu compositional inverse formula**: over a finite field $F$ of cardinality $q^m$
($m > 0$), if $L(X) = \sum_{i=0}^{m-1} a_i X^{q^i}$ is a permutation polynomial over $F$, then
its compositional inverse is
$L^{-1}(x) = \det(D_L)^{-1} \sum_{i=0}^{m-1} \bar{a}_i x^{q^i}$. -/
theorem wuLiu_inv_eq {F : Type*} [Field F] [Finite F] {q m : ℕ}
    (hm : 0 < m) (hcard : Nat.card F = q ^ m) (a : Fin m → F)
    (hL : (linearizedPoly q a).IsPermutation) (x : F) :
    hL.toEquiv.symm x =
      (dicksonMatrix q a).det⁻¹ * ∑ i : Fin m, dicksonCofactor q a i * x ^ q ^ (i : ℕ) := by
  have hdet : (dicksonMatrix q a).det ≠ 0 :=
    (wuLiu_isPermutation_iff_det_ne_zero hm hcard a).mp hL
  set y := hL.toEquiv.symm x
  have hy : (linearizedPoly q a).eval y = x := hL.eval_toEquiv_symm x
  have hadj := adjugate_dicksonMatrix_apply_zero hm hcard a y
  rw [hy] at hadj
  calc y = (dicksonMatrix q a).det⁻¹ * ((dicksonMatrix q a).det * y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    _ = (dicksonMatrix q a).det⁻¹ * ∑ i : Fin m, dicksonCofactor q a i * x ^ q ^ (i : ℕ) := by
        rw [hadj]

end DicksonMatrix

/-! ### 5. Trace Polynomial over Finite Field Extensions -/

section TracePoly

/-- The trace polynomial $\mathrm{Tr}_{E/K}(X) = \sum_{i=0}^{[E:K]-1} X^{|K|^i} \in E[X]$ for a
finite field extension $E / K$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tracePoly (K E : Type*) [Field K]
    [Field E] [Algebra K E] : E[X] :=
  ∑ i ∈ Finset.range (Module.finrank K E), X ^ Nat.card K ^ i

/-- Explicit unfolding of `tracePoly`. -/
theorem tracePoly_def (K E : Type*) [Field K] [Field E] [Algebra K E] :
    tracePoly K E = ∑ i ∈ Finset.range (Module.finrank K E), X ^ Nat.card K ^ i :=
  rfl

/-- Evaluating `tracePoly K E` at $x \in E$ yields `algebraMap K E (Algebra.trace K E x)`. -/
@[simp]
theorem eval_tracePoly {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E] (x : E) :
    (tracePoly K E).eval x = algebraMap K E (Algebra.trace K E x) := by
  rw [tracePoly_def, FiniteField.algebraMap_trace_eq_sum_pow, ← coe_evalRingHom, map_sum]
  simp

/-- `tracePoly K E` is $|K|$-linearized (`Polynomial.IsQLinearized`). -/
theorem isQLinearized_tracePoly (K E : Type*) [Field K] [Field E] [Algebra K E] :
    (tracePoly K E).IsQLinearized (Nat.card K) := by
  rw [tracePoly_def]
  refine Finset.sum_induction _ (fun P : E[X] ↦ P.IsQLinearized (Nat.card K))
    (fun _ _ hp hq ↦ hp.add hq) (IsQLinearized.zero (Nat.card K)) fun i _ ↦ ?_
  exact IsQLinearized.X_pow (Nat.card K) i

end TracePoly

end Papers.arxiv_2506_21936

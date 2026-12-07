module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09654.Defs
public import Papers.arxiv_2503_09654.PolynomialMatrices
public import Papers.arxiv_2503_09654.MPPowers
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases

/-!
# Products of $(m,p)$-Isometries and $m$-Sequence Maps

Formalization of Section 4 and Remark 6 (`\label{rem:5}`,
lines 380–396 and 552–555) of Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`),
in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_09654.IsMPIsometry.mul_of_commute`:
  if `T` and `S` commute and are `(m, p)`- and `(n, p)`-isometries respectively, then `T * S` is
  an `(m + n - 1, p)`-isometry, proved via polynomial matrices (`IsNatPolynomialMatrix`).
* `Papers.arxiv_2503_09654.IsMPIsometry.gcd_of_pow_of_isUnit`:
  invertible GCD root extraction via `IsMPIsometry.mul_of_commute` and `IsMPIsometry.min_of_pow`.
* `Papers.arxiv_2503_09654.IsMPMap`,
  `Papers.arxiv_2503_09654.isMPMap_def`, `Papers.arxiv_2503_09654.isMPMap_iff`,
  `Papers.arxiv_2503_09654.IsMPMap.one_le`,
  `Papers.arxiv_2503_09654.isMPMap_iff_exists_polynomial`,
  `Papers.arxiv_2503_09654.IsMPMap.succ`, `Papers.arxiv_2503_09654.IsMPMap.mono`,
  `Papers.arxiv_2503_09654.IsMPMap.pow`, `Papers.arxiv_2503_09654.IsMPMap.inv`,
  `Papers.arxiv_2503_09654.IsMPMap.pred_of_even_inv`,
  `Papers.arxiv_2503_09654.IsMPMap.min_of_pow`, `Papers.arxiv_2503_09654.IsMPMap.gcd_of_pow`,
  `Papers.arxiv_2503_09654.IsMPMap.comp_of_commute`,
  `Papers.arxiv_2503_09654.isMPIsometry_iff_isMPMap`:
  Remark 6 generalization to arbitrary (possibly nonlinear or unbounded) maps `T : X → X` on a
  normed type `[Norm X]`, together with the bridge to bounded linear operators.
* `Papers.arxiv_2503_09654.shearNilpotentCLM`, `Papers.arxiv_2503_09654.jordanShearCLM`,
  `Papers.arxiv_2503_09654.jordanShearT₀`, `Papers.arxiv_2503_09654.jordanShearS₀`:
  concrete commuting Jordan-shear `(3, 2)`-isometries on `EuclideanSpace ℝ (Fin 2)` witnessing
  non-vacuity (`IsMPIsometry 3 2 T₀`, `¬ IsMPIsometry 2 2 T₀`, `IsMPIsometry 3 2 S₀`,
  `Commute T₀ S₀`, `IsMPIsometry 5 2 (T₀ * S₀)`), plus a nonlinear `Equiv.Perm ℝ` example of
  `IsMPMap 3 2`.

## Source correspondence

* `main.tex`:
  - Section 4: `IsMPIsometry.mul_of_commute`.
  - Section 4: `IsMPIsometry.gcd_of_pow_of_isUnit`.
  - Section 2 (`\label{rem:5}`, lines 380–396) and Section 5 (lines 552–555):
    `IsMPMap`, `isMPMap_iff_exists_polynomial`, `IsMPMap.succ`, `IsMPMap.mono`, `IsMPMap.pow`,
    `IsMPMap.inv`, `IsMPMap.pred_of_even_inv`, `IsMPMap.min_of_pow`, `IsMPMap.gcd_of_pow`,
    `IsMPMap.comp_of_commute`, `isMPIsometry_iff_isMPMap`.

## Formalization Notes

* In the proof of `\label{thm:prod}` (`main.tex`, lines 510–520), the matrix $A$ with entries
  $a_{ij} = \norm{S^i T^j x}^p$ is called an $(n-1, m-1)$-polynomial matrix with rows in
  $\mathcal{P}^{n-1}$ and columns in $\mathcal{P}^{m-1}$, and the conclusion is written as an
  $(n+m-1, p)$-isometry. Because $T$ is an $(m, p)$-isometry and $S$ is an $(n, p)$-isometry,
  row $i$ ($j \mapsto \norm{T^j(S^i x)}^p$) is interpolated in degree $\le m - 1$ and column $j$
  ($i \mapsto \norm{S^i(T^j x)}^p$) in degree $\le n - 1$, so $A$ is actually an
  $(m - 1, n - 1)$-polynomial matrix (`IsNatPolynomialMatrix (m - 1) (n - 1) A`). The diagonal
  degree bound $(n - 1) + (m - 1) = m + n - 2$ and the theorem order $m + n - 1$ are unchanged.
* In `\label{rem:sp}` (`main.tex`, lines 524–531), Bézout coefficients $a r + b s = d$ have
  opposite signs when $r, s > 0$ do not divide one another; applying Theorem `\label{thm:prod}` to
  $(T^r)^a$ and $(T^{-s})^{-b}$ yields $(T^r)^a (T^s)^b = T^d$ as a $(2m - 1, p)$-isometry.
* In `\label{rem:5}` (`main.tex`, lines 383–387), an $m$-sequence requires vanishing of the $m$-th
  forward difference across all starting indices $n \in \mathbb{N}$ (not only $n = 0$).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2503_09654

/-! ### Helper lemmas -/

private lemma exists_bezout_pos_sub {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : Nat.Coprime r s) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * r = 1 + b * s := by
  let A : ℤ := Nat.gcdA r s
  let B : ℤ := Nat.gcdB r s
  have hbez : (1 : ℤ) = (r : ℤ) * A + (s : ℤ) * B := by
    simpa [A, B, hc.gcd_eq_one] using (Nat.gcd_eq_gcd_ab r s)
  let M : ℕ := A.natAbs + B.natAbs + 1
  let aZ : ℤ := A + (M : ℤ) * (s : ℤ)
  let bZ : ℤ := -B + (M : ℤ) * (r : ℤ)
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hAabs : -(A.natAbs : ℤ) ≤ A := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le A
  have hBabs : -(B.natAbs : ℤ) ≤ -B := by
    rw [Int.natCast_natAbs]
    linarith [le_abs_self B]
  have hMgeA : (A.natAbs : ℤ) + 1 ≤ (M : ℤ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Int.natCast_nonneg B.natAbs]
  have hMgeB : (B.natAbs : ℤ) + 1 ≤ (M : ℤ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Int.natCast_nonneg A.natAbs]
  have haZ_pos : 0 < aZ := by
    have hMs : (M : ℤ) ≤ (M : ℤ) * (s : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg M) hs1
    dsimp only [aZ]
    linarith
  have hbZ_pos : 0 < bZ := by
    have hMr : (M : ℤ) ≤ (M : ℤ) * (r : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg M) hr1
    dsimp only [bZ]
    linarith
  refine ⟨aZ.toNat, bZ.toNat, ?_, ?_, ?_⟩
  · exact Int.pos_iff_toNat_pos.mp haZ_pos
  · exact Int.pos_iff_toNat_pos.mp hbZ_pos
  · zify
    rw [Int.toNat_of_nonneg haZ_pos.le, Int.toNat_of_nonneg hbZ_pos.le]
    dsimp only [aZ, bZ]
    linarith

private lemma clm_pow_apply_eq_iterate {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = (T^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]

private lemma function_commute_iterate {X : Type*} {T S : X → X}
    (hcomm : Function.Commute T S) (i j : ℕ) (x : X) :
    (T^[j]) ((S^[i]) x) = (S^[i]) ((T^[j]) x) := by
  have hS : ∀ k y, T ((S^[k]) y) = (S^[k]) (T y) := by
    intro k y
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hS]

private lemma function_iterate_comp_of_commute {X : Type*} {T S : X → X}
    (hcomm : Function.Commute T S) (k : ℕ) (x : X) :
    ((T ∘ S)^[k]) x = (S^[k]) ((T^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc ((T ∘ S)^[k + 1]) x
        = T (S (((T ∘ S)^[k]) x)) := by
            rw [Function.iterate_succ_apply', Function.comp_apply]
      _ = T (S ((S^[k]) ((T^[k]) x))) := by rw [ih]
      _ = T ((S^[k + 1]) ((T^[k]) x)) := by rw [← Function.iterate_succ_apply' S k]
      _ = (S^[k + 1]) (T ((T^[k]) x)) := by
            have h := function_commute_iterate hcomm (k + 1) 1 ((T^[k]) x)
            simpa only [Function.iterate_one] using h
      _ = (S^[k + 1]) ((T^[k + 1]) x) := by rw [← Function.iterate_succ_apply' T k]

/-! ### Section 4: Products of commuting $(m, p)$-isometries and invertible GCD root extraction -/

section Products

/-- **Product of commuting $(m, p)$-isometries**: if `T` and `S` commute and are `(m, p)`- and
`(n, p)`-isometries respectively, then `T * S` is an `(m + n - 1, p)`-isometry. -/
theorem IsMPIsometry.mul_of_commute {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m n : ℕ} {p : ℝ} {T S : X →L[𝕜] X} (hcomm : Commute T S)
    (hT : IsMPIsometry m p T) (hS : IsMPIsometry n p S) :
    IsMPIsometry (m + n - 1) p (T * S) := by
  have hm : 1 ≤ m := hT.one_le
  have hn : 1 ≤ n := hS.one_le
  have hmn : 1 ≤ m + n - 1 := by omega
  refine (isMPIsometry_iff_exists_polynomial hmn).mpr fun x ↦ ?_
  let A : ℕ → ℕ → ℝ := fun i j ↦ ‖(S ^ i * T ^ j) x‖ ^ p
  have hA : IsNatPolynomialMatrix (m - 1) (n - 1) A := by
    rw [isNatPolynomialMatrix_iff]
    constructor
    · intro i
      obtain ⟨pi, hpi_deg, hpi⟩ := (isMPIsometry_iff_exists_polynomial hm).mp hT ((S ^ i) x)
      refine ⟨pi, hpi_deg, fun j ↦ ?_⟩
      dsimp only [A]
      have hcomm_ij : S ^ i * T ^ j = T ^ j * S ^ i := (hcomm.symm.pow_pow i j).eq
      rw [hcomm_ij, mul_apply_eq_comp, hpi j]
    · intro j
      obtain ⟨qj, hqj_deg, hqj⟩ := (isMPIsometry_iff_exists_polynomial hn).mp hS ((T ^ j) x)
      refine ⟨qj, hqj_deg, fun i ↦ ?_⟩
      dsimp only [A]
      rw [mul_apply_eq_comp, hqj i]
  obtain ⟨q, hq_deg, hq⟩ := hA.exists_diag_polynomial
  refine ⟨q, by omega, fun k ↦ ?_⟩
  have hdiag : ‖((T * S) ^ k) x‖ ^ p = A k k := by
    dsimp only [A]
    rw [hcomm.mul_pow, (hcomm.pow_pow k k).eq]
  rw [hdiag, hq k]

/-- **Invertible GCD root extraction**: if `T` is a unit and both `T ^ r` and `T ^ s`
(`0 < r`, `0 < s`) are `(m, p)`-isometries, then `T ^ Nat.gcd r s` is an `(m, p)`-isometry,
proved via `IsMPIsometry.mul_of_commute` and `IsMPIsometry.min_of_pow`. -/
theorem IsMPIsometry.gcd_of_pow_of_isUnit {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m r s : ℕ} {p : ℝ} {T : X →L[𝕜] X}
    (hr : 0 < r) (hs : 0 < s) (u : (X →L[𝕜] X)ˣ) (hu : (u : X →L[𝕜] X) = T)
    (hTr : IsMPIsometry m p (T ^ r)) (hTs : IsMPIsometry m p (T ^ s)) :
    IsMPIsometry m p (T ^ Nat.gcd r s) := by
  let d : ℕ := Nat.gcd r s
  have hd : 0 < d := Nat.gcd_pos_of_pos_left s hr
  let r' : ℕ := r / d
  let s' : ℕ := s / d
  have hdr : d * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hds : d * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hr' : 0 < r' := Nat.div_pos (Nat.gcd_le_left s hr) hd
  have hs' : 0 < s' := Nat.div_pos (Nat.gcd_le_right r hs) hd
  have hcop : Nat.Coprime r' s' := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨a, b, _, _, hab⟩ := exists_bezout_pos_sub hr' hs' hcop
  have hab_d : a * r = d + b * s := by
    calc a * r = a * (r' * d) := by rw [Nat.mul_comm r' d, hdr]
      _ = (a * r') * d := by ring
      _ = (1 + b * s') * d := by rw [hab]
      _ = d + b * (d * s') := by ring
      _ = d + b * s := by rw [hds]
  let U₁ : X →L[𝕜] X := (T ^ r) ^ a
  let U₂ : X →L[𝕜] X := ((((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ^ s)) ^ b
  have hU₁ : IsMPIsometry m p U₁ := hTr.pow a
  have hTs_inv : IsMPIsometry m p (((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ^ s) := by
    have hus : ((u ^ s : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) = T ^ s := by
      simp [hu]
    have hinv := hTs.inv (u ^ s) hus
    have hcoe : (((u ^ s)⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) =
        ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ^ s := by
      simp
    rwa [← hcoe]
  have hU₂ : IsMPIsometry m p U₂ := hTs_inv.pow b
  have hU₁_unit : U₁ = ((u ^ (r * a) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
    simp [U₁, hu, pow_mul]
  have hU₂_unit : U₂ = (((u⁻¹) ^ (s * b) : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) := by
    simp [U₂, pow_mul]
  have hcommU : Commute U₁ U₂ := by
    rw [hU₁_unit, hU₂_unit]
    have hcomm_base : Commute (u : (X →L[𝕜] X)ˣ) u⁻¹ := Commute.inv_right (Commute.refl u)
    have hcomm_unit : Commute (u ^ (r * a)) (u⁻¹ ^ (s * b)) :=
      (hcomm_base.pow_left (r * a)).pow_right (s * b)
    rw [Commute, SemiconjBy, ← Units.val_mul, ← Units.val_mul, hcomm_unit.eq]
  have hprod : U₁ * U₂ = T ^ d := by
    rw [hU₁_unit, hU₂_unit, ← Units.val_mul, ← hu, ← Units.val_pow_eq_pow_val]
    congr 1
    have hmul_comm : r * a = d + s * b := by linarith
    rw [hmul_comm, pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
  have hTd : IsMPIsometry (m + m - 1) p (T ^ d) := by
    rw [← hprod]
    exact hU₁.mul_of_commute hcommU hU₂
  have hm_le : 1 ≤ m := hTr.one_le
  have hmin : min m (m + m - 1) = m := by omega
  have hres := (IsMPIsometry.min_of_pow hr hd hTr hTd).2
  rwa [hmin] at hres

end Products

/-! ### Section 2 (Remark 6): General maps $T : X \to X$ via $m$-sequences -/

section MPMaps

/-- A (not necessarily linear or bounded) self-map `T : X → X` on a normed type `[Norm X]` is an
`$(m, p)$-map` when every orbit norm-power sequence `n ↦ ‖(T^[n]) x‖ ^ p` is an `$m$-sequence`.
-/
@[expose]
def IsMPMap {X : Type*} [Norm X] (m : ℕ) (p : ℝ) (T : X → X) : Prop :=
  ∀ x : X, IsMPSequence m (fun n ↦ ‖(T^[n]) x‖ ^ p)

/-- Definitional unfolding equation for `IsMPMap`. -/
theorem isMPMap_def {X : Type*} [Norm X] :
    IsMPMap (X := X) = fun m p T ↦ ∀ x : X, IsMPSequence m (fun n ↦ ‖(T^[n]) x‖ ^ p) :=
  rfl

/-- Sequence-level equivalence for `IsMPMap`. -/
theorem isMPMap_iff_isMPSequence {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {T : X → X} :
    IsMPMap m p T ↔ ∀ x : X, IsMPSequence m (fun n ↦ ‖(T^[n]) x‖ ^ p) :=
  Iff.rfl

/-- Characterization of `IsMPMap` in `simp`-normal form. -/
@[simp, grind =]
theorem isMPMap_iff {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {T : X → X} :
    IsMPMap m p T ↔
      ∀ x : X, 1 ≤ m ∧ ∀ n : ℕ,
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * ‖(T^[n + k]) x‖ ^ p = 0 :=
  Iff.rfl

/-- Any `IsMPMap m p T` on a nonempty normed type satisfies `1 ≤ m`. -/
theorem IsMPMap.one_le {X : Type*} [Norm X] [Nonempty X] {m : ℕ} {p : ℝ} {T : X → X}
    (hT : IsMPMap m p T) : 1 ≤ m :=
  (hT (Classical.arbitrary X)).one_le

/-- Polynomial interpolation characterization of `IsMPMap` (`1 ≤ m`). -/
theorem isMPMap_iff_exists_polynomial {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {T : X → X}
    (hm : 1 ≤ m) :
    IsMPMap m p T ↔
      ∀ x : X, ∃ q : ℝ[X], q.natDegree ≤ m - 1 ∧ ∀ n : ℕ, ‖(T^[n]) x‖ ^ p = q.eval (n : ℝ) := by
  constructor
  · intro h x
    obtain ⟨q, hdeg, hq⟩ := (isMPSequence_iff_exists_polynomial hm).mp (h x)
    exact ⟨q, hdeg, fun n ↦ (hq n).symm⟩
  · intro h x
    obtain ⟨q, hdeg, hq⟩ := h x
    exact (isMPSequence_iff_exists_polynomial hm).mpr ⟨q, hdeg, fun n ↦ (hq n).symm⟩

/-- Order successor monotonicity for `IsMPMap`. -/
theorem IsMPMap.succ {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {T : X → X} (hT : IsMPMap m p T) :
    IsMPMap (m + 1) p T :=
  fun x ↦ (hT x).succ

/-- Order monotonicity for `IsMPMap`: if `m ≤ n`, any `(m, p)`-map is an `(n, p)`-map. -/
theorem IsMPMap.mono {X : Type*} [Norm X] {m n : ℕ} {p : ℝ} {T : X → X} (hmn : m ≤ n)
    (hT : IsMPMap m p T) : IsMPMap n p T :=
  fun x ↦ (hT x).mono hmn

/-- Closure of `IsMPMap` under iterates `T^[r]`. -/
theorem IsMPMap.pow {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {T : X → X} (hT : IsMPMap m p T)
    (r : ℕ) : IsMPMap m p (T^[r]) := by
  intro x
  have hseq : (fun n : ℕ ↦ ‖((T^[r])^[n]) x‖ ^ p) = fun n ↦ ‖(T^[r * n]) x‖ ^ p := by
    ext n
    rw [← Function.iterate_mul, Nat.mul_comm]
  rw [hseq]
  exact (hT x).regular_subseq r

/-- Closure of `IsMPMap` under inverses of permutations `e : Equiv.Perm X`. -/
theorem IsMPMap.inv {X : Type*} [Norm X] {m : ℕ} {p : ℝ} {e : Equiv.Perm X}
    (he : IsMPMap m p (e : X → X)) : IsMPMap m p ((e⁻¹ : Equiv.Perm X) : X → X) := by
  intro x
  refine ⟨(he x).one_le, fun n ↦ ?_⟩
  let S : X → X := ((e⁻¹ : Equiv.Perm X) : X → X)
  let y : X := (S^[n]) x
  let z : X := (S^[m]) y
  have h0 : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * ‖((e : X → X)^[j]) z‖ ^ p = 0 := by
    simpa only [zero_add] using (isMPSequence_iff.mp (he z)).2 0
  have hstep : ∀ k : ℕ, (S^[n + k]) x = (S^[k]) y := fun k ↦ by
    dsimp only [y]
    rw [Nat.add_comm n k, Function.iterate_add_apply]
  have hpow : ∀ k ≤ m, ((e : X → X)^[k]) z = (S^[m - k]) y := fun k hk ↦ by
    dsimp only [z, S]
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply]
    have hgrp : e ^ k * (e⁻¹) ^ m = (e⁻¹) ^ (m - k) := by
      have hm : m = k + (m - k) := (Nat.add_sub_of_le hk).symm
      conv_lhs => rw [hm, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
    rw [hgrp, Equiv.Perm.coe_pow]
  have hsum :
      (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * ‖(S^[n + k]) x‖ ^ p) =
        (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (m.choose j : ℝ) * ‖((e : X → X)^[j]) z‖ ^ p := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.choose_symm hk', hstep (m - k), hpow k hk']
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
      rw [← pow_add, show m + k = 2 * k + (m - k) by omega, pow_add, pow_mul]
      simp
    rw [← hsign]
    ring
  rw [hsum, h0, mul_zero]

/-- Even-order reduction for invertible `IsMPMap` on `e : Equiv.Perm X`: any `(m, p)`-map
permutation with `Even m` is an `(m - 1, p)`-map. -/
theorem IsMPMap.pred_of_even_inv {X : Type*} [SeminormedAddGroup X] {m : ℕ} {p : ℝ}
    {e : Equiv.Perm X} (he : IsMPMap m p (e : X → X)) (hm : Even m) :
    IsMPMap (m - 1) p (e : X → X) := by
  intro x
  let a : ℤ → ℝ := fun z ↦ ‖((e ^ z : Equiv.Perm X) : X → X) x‖ ^ p
  have ha : IsMPSequence m (fun n : ℕ ↦ a n) := by
    have hfun : (fun n : ℕ ↦ a n) = fun n ↦ ‖((e : X → X)^[n]) x‖ ^ p := by
      ext n
      simp [a, Equiv.Perm.coe_pow]
    rw [hfun]
    exact he x
  have hshift : ∀ d : ℕ, IsMPSequence m (fun n : ℕ ↦ a ((n : ℤ) - d)) := by
    intro d
    have hfun : (fun n : ℕ ↦ a ((n : ℤ) - d)) =
        fun n ↦ ‖((e : X → X)^[n]) (((e⁻¹ : Equiv.Perm X)^[d]) x)‖ ^ p := by
      ext n
      dsimp only [a]
      rw [sub_eq_add_neg, zpow_add, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        Equiv.Perm.mul_apply, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    rw [hfun]
    exact he (((e⁻¹ : Equiv.Perm X)^[d]) x)
  have hnonneg : ∀ z : ℤ, 0 ≤ a z := fun z ↦ by
    dsimp only [a]
    exact Real.rpow_nonneg (norm_nonneg (((e ^ z : Equiv.Perm X) : X → X) x)) p
  have hpred := IsMPSequence.pred_of_even_int_shifts ha hshift hnonneg hm
  have hfun : (fun n : ℕ ↦ a n) = fun n ↦ ‖((e : X → X)^[n]) x‖ ^ p := by
    ext n
    simp [a, Equiv.Perm.coe_pow]
  rwa [hfun] at hpred

/-- Common-order minimization for iterates (`0 < r`, `0 < s`) of arbitrary maps `T : X → X`. -/
theorem IsMPMap.min_of_pow {X : Type*} [Norm X] {m n r s : ℕ} {p : ℝ} {T : X → X}
    (hr : 0 < r) (hs : 0 < s) (hTr : IsMPMap m p (T^[r])) (hTs : IsMPMap n p (T^[s])) :
    IsMPMap (min m n) p (T^[r]) ∧ IsMPMap (min m n) p (T^[s]) := by
  have hres : ∀ x : X,
      IsMPSequence (min m n) (fun k ↦ ‖((T^[r])^[k]) x‖ ^ p) ∧
        IsMPSequence (min m n) (fun k ↦ ‖((T^[s])^[k]) x‖ ^ p) := by
    intro x
    have hr' : IsMPSequence m (fun k ↦ ‖(T^[r * k]) x‖ ^ p) := by
      have h := hTr x
      simpa only [← Function.iterate_mul, Nat.mul_comm] using h
    have hs' : IsMPSequence n (fun k ↦ ‖(T^[s * k]) x‖ ^ p) := by
      have h := hTs x
      simpa only [← Function.iterate_mul, Nat.mul_comm] using h
    have hmin := IsMPSequence.min_of_subseq (a := fun t ↦ ‖(T^[t]) x‖ ^ p) hr hs hr' hs'
    simpa only [← Function.iterate_mul, Nat.mul_comm] using hmin
  exact ⟨fun x ↦ (hres x).1, fun x ↦ (hres x).2⟩

/-- GCD root extraction for iterates of arbitrary maps `T : X → X`. -/
theorem IsMPMap.gcd_of_pow {X : Type*} [Norm X] {m r s : ℕ} {p : ℝ} {T : X → X}
    (hTr : IsMPMap m p (T^[r])) (hTs : IsMPMap m p (T^[s])) :
    IsMPMap m p (T^[Nat.gcd r s]) := by
  intro x
  let a : ℕ → ℝ := fun n ↦ ‖(T^[n]) x‖ ^ p
  have hpow : ∀ (t k : ℕ),
      (fun j : ℕ ↦ a (k + t * j)) = fun j ↦ ‖((T^[t])^[j]) ((T^[k]) x)‖ ^ p := by
    intro t k
    ext j
    dsimp only [a]
    rw [Nat.add_comm k (t * j), Function.iterate_add_apply, ← Function.iterate_mul,
      Nat.mul_comm]
  have har : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + r * j)) := fun k ↦ by
    rw [hpow r k]
    exact hTr ((T^[k]) x)
  have has : ∀ k : ℕ, IsMPSequence m (fun j ↦ a (k + s * j)) := fun k ↦ by
    rw [hpow s k]
    exact hTs ((T^[k]) x)
  have hgcd : (fun j : ℕ ↦ ‖((T^[Nat.gcd r s])^[j]) x‖ ^ p) =
      fun j ↦ a (Nat.gcd r s * j) := by
    ext j
    dsimp only [a]
    rw [← Function.iterate_mul, Nat.mul_comm]
  rw [hgcd]
  exact IsMPSequence.gcd_of_subseq har has

/-- Product (composition) of commuting `(m, p)`- and `(n, p)`-maps via polynomial matrices. -/
theorem IsMPMap.comp_of_commute {X : Type*} [Norm X] {m n : ℕ} {p : ℝ} {T S : X → X}
    (hcomm : Function.Commute T S) (hT : IsMPMap m p T) (hS : IsMPMap n p S) :
    IsMPMap (m + n - 1) p (T ∘ S) := by
  intro x
  have hm : 1 ≤ m := (hT x).one_le
  have hn : 1 ≤ n := (hS x).one_le
  have hmn : 1 ≤ m + n - 1 := by omega
  refine (isMPSequence_iff_exists_polynomial hmn).mpr ?_
  let A : ℕ → ℕ → ℝ := fun i j ↦ ‖(S^[i]) ((T^[j]) x)‖ ^ p
  have hA : IsNatPolynomialMatrix (m - 1) (n - 1) A := by
    rw [isNatPolynomialMatrix_iff]
    constructor
    · intro i
      obtain ⟨pi, hpi_deg, hpi⟩ := (isMPSequence_iff_exists_polynomial hm).mp (hT ((S^[i]) x))
      refine ⟨pi, hpi_deg, fun j ↦ ?_⟩
      dsimp only [A]
      rw [← function_commute_iterate hcomm i j x]
      exact hpi j
    · intro j
      obtain ⟨qj, hqj_deg, hqj⟩ := (isMPSequence_iff_exists_polynomial hn).mp (hS ((T^[j]) x))
      refine ⟨qj, hqj_deg, fun i ↦ ?_⟩
      exact hqj i
  obtain ⟨q, hq_deg, hq⟩ := hA.exists_diag_polynomial
  refine ⟨q, by omega, fun k ↦ ?_⟩
  rw [hq k]
  dsimp only [A]
  rw [function_iterate_comp_of_commute hcomm k x]

/-- Bridge between bounded linear `(m, p)`-isometries (`IsMPIsometry`) and general `(m, p)`-maps
(`IsMPMap`). -/
theorem isMPIsometry_iff_isMPMap {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {p : ℝ} {T : X →L[𝕜] X} :
    IsMPIsometry m p T ↔ IsMPMap m p T := by
  rw [isMPIsometry_iff_isMPSequence]
  constructor
  · intro h x
    have hfun : (fun n : ℕ ↦ ‖(T^[n]) x‖ ^ p) = fun n ↦ ‖(T ^ n) x‖ ^ p := by
      ext n
      rw [clm_pow_apply_eq_iterate]
    rw [hfun]
    exact (h x).2
  · intro h x
    refine ⟨(h 0).one_le, ?_⟩
    have hfun : (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ p) = fun n ↦ ‖(T^[n]) x‖ ^ p := by
      ext n
      rw [clm_pow_apply_eq_iterate]
    rw [hfun]
    exact h x

end MPMaps

/-! ### Intended-domain non-vacuity witnesses -/

section NonVacuity

/-- The nilpotent Jordan shear operator `N (x₀, x₁) = (x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def shearNilpotentCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

/-- Definitional unfolding equation for `shearNilpotentCLM`. -/
theorem shearNilpotentCLM_def :
    shearNilpotentCLM =
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) :=
  rfl

/-- Action formula for `shearNilpotentCLM`. -/
@[simp]
theorem shearNilpotentCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    shearNilpotentCLM x = (x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  simp [shearNilpotentCLM_def]

/-- Zeroth coordinate of `shearNilpotentCLM x` equals `x 1`. -/
theorem shearNilpotentCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shearNilpotentCLM x 0 = x 1 := by
  simp

/-- First coordinate of `shearNilpotentCLM x` vanishes. -/
theorem shearNilpotentCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    shearNilpotentCLM x 1 = 0 := by
  simp

/-- `shearNilpotentCLM` is nilpotent of index `2`: `N ^ 2 = 0`. -/
@[simp]
theorem shearNilpotentCLM_sq : shearNilpotentCLM ^ 2 = 0 := by
  ext x i
  rw [sq, mul_apply_eq_comp]
  fin_cases i <;> simp

/-- The parametrized Jordan shear operator `I + c • N` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def jordanShearCLM (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  1 + c • shearNilpotentCLM

/-- Definitional unfolding equation for `jordanShearCLM`. -/
theorem jordanShearCLM_def :
    jordanShearCLM = fun c : ℝ ↦ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
      c • shearNilpotentCLM :=
  rfl

/-- Action formula for `jordanShearCLM c`. -/
@[simp]
theorem jordanShearCLM_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jordanShearCLM c x = x + (c * x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  simp [jordanShearCLM_def, smul_smul]

/-- Composition law `jordanShearCLM c₁ * jordanShearCLM c₂ = jordanShearCLM (c₁ + c₂)`. -/
theorem jordanShearCLM_mul (c₁ c₂ : ℝ) :
    jordanShearCLM c₁ * jordanShearCLM c₂ = jordanShearCLM (c₁ + c₂) := by
  ext x i
  rw [mul_apply_eq_comp]
  fin_cases i <;> simp
  ring

/-- Any two Jordan shears `jordanShearCLM c₁` and `jordanShearCLM c₂` commute. -/
theorem jordanShearCLM_commute (c₁ c₂ : ℝ) :
    Commute (jordanShearCLM c₁) (jordanShearCLM c₂) := by
  rw [Commute, SemiconjBy, jordanShearCLM_mul, jordanShearCLM_mul, add_comm]

/-- Power law `(jordanShearCLM c) ^ k = jordanShearCLM (k * c)`. -/
theorem jordanShearCLM_pow (c : ℝ) (k : ℕ) :
    jordanShearCLM c ^ k = jordanShearCLM ((k : ℝ) * c) := by
  induction k with
  | zero =>
    ext x i
    fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ, ih, jordanShearCLM_mul]
    congr 1
    push_cast
    ring

/-- Every Jordan shear `I + c • N` on `EuclideanSpace ℝ (Fin 2)` is a `(3, 2)`-isometry. -/
theorem jordanShearCLM_isMPIsometry (c : ℝ) : IsMPIsometry 3 2 (jordanShearCLM c) := by
  refine (isMPIsometry_iff_exists_polynomial (by decide : 1 ≤ 3)).mpr fun x ↦ ?_
  let q : ℝ[X] :=
    Polynomial.C (x 0 ^ 2 + x 1 ^ 2) +
      Polynomial.C (2 * c * x 0 * x 1) * Polynomial.X +
      Polynomial.C (c ^ 2 * x 1 ^ 2) * Polynomial.X ^ 2
  have hdeg : q.natDegree ≤ 3 - 1 := by
    dsimp only [q]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
  refine ⟨q, hdeg, fun k ↦ ?_⟩
  have hnorm : ‖(jordanShearCLM c ^ k) x‖ ^ (2 : ℝ) = ‖(jordanShearCLM c ^ k) x‖ ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_two ‖(jordanShearCLM c ^ k) x‖
  rw [hnorm, jordanShearCLM_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, jordanShearCLM_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
    add_zero]
  dsimp only [q]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- The concrete Jordan shear operator `T₀ = I + N` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def jordanShearT₀ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  jordanShearCLM 1

/-- Definitional unfolding equation for `jordanShearT₀`. -/
theorem jordanShearT₀_def : jordanShearT₀ = jordanShearCLM 1 :=
  rfl

/-- Action formula for `jordanShearT₀`. -/
@[simp]
theorem jordanShearT₀_apply (x : EuclideanSpace ℝ (Fin 2)) :
    jordanShearT₀ x = x + (x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  simp [jordanShearT₀_def]

/-- The concrete commuting Jordan shear operator `S₀ = I + 2N` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def jordanShearS₀ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  jordanShearCLM 2

/-- Definitional unfolding equation for `jordanShearS₀`. -/
theorem jordanShearS₀_def : jordanShearS₀ = jordanShearCLM 2 :=
  rfl

/-- Action formula for `jordanShearS₀`. -/
@[simp]
theorem jordanShearS₀_apply (x : EuclideanSpace ℝ (Fin 2)) :
    jordanShearS₀ x = x + (2 * x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  simp [jordanShearS₀_def]

/-- `T₀ = I + N` is a `(3, 2)`-isometry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem jordanShearT₀_isMPIsometry : IsMPIsometry 3 2 jordanShearT₀ := by
  rw [jordanShearT₀_def]
  exact jordanShearCLM_isMPIsometry 1

/-- `T₀ = I + N` is not a `(2, 2)`-isometry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem jordanShearT₀_not_isMPIsometry_two : ¬ IsMPIsometry 2 2 jordanShearT₀ := by
  intro hT
  have hx := (isMPIsometry_iff.mp hT).2 (EuclideanSpace.single 1 (1 : ℝ))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hx
  have hk : ∀ k : ℕ, ‖(jordanShearT₀ ^ k) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℝ) =
      (k : ℝ) ^ 2 + 1 := by
    intro k
    have hnorm : ‖(jordanShearT₀ ^ k) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℝ) =
        ‖(jordanShearT₀ ^ k) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_two _
    rw [hnorm, jordanShearT₀_def, jordanShearCLM_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, jordanShearCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one,
      mul_zero, zero_add, add_zero]
    ring
  simp only [hk] at hx
  norm_num at hx

/-- `S₀ = I + 2N` is a `(3, 2)`-isometry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem jordanShearS₀_isMPIsometry : IsMPIsometry 3 2 jordanShearS₀ := by
  rw [jordanShearS₀_def]
  exact jordanShearCLM_isMPIsometry 2

/-- `T₀` and `S₀` commute. -/
theorem jordanShearT₀_commute_jordanShearS₀ : Commute jordanShearT₀ jordanShearS₀ := by
  rw [jordanShearT₀_def, jordanShearS₀_def]
  exact jordanShearCLM_commute 1 2

/-- By `IsMPIsometry.mul_of_commute`, `T₀ * S₀` is a `(5, 2)`-isometry on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem jordanShearT₀_mul_jordanShearS₀_isMPIsometry :
    IsMPIsometry 5 2 (jordanShearT₀ * jordanShearS₀) :=
  jordanShearT₀_isMPIsometry.mul_of_commute jordanShearT₀_commute_jordanShearS₀
    jordanShearS₀_isMPIsometry

/-- Concrete nonlinear permutation witness for `IsMPMap`: translation `x ↦ x + 1` on `ℝ` is an
`IsMPMap 3 2` (and not `IsMPMap 2 2`). -/
theorem addRight_one_isMPMap : IsMPMap 3 2 ((Equiv.addRight (1 : ℝ)) : ℝ → ℝ) := by
  refine (isMPMap_iff_exists_polynomial (by decide : 1 ≤ 3)).mpr fun x ↦ ?_
  let q : ℝ[X] :=
    Polynomial.C (x ^ 2) + Polynomial.C (2 * x) * Polynomial.X + Polynomial.X ^ 2
  have hdeg : q.natDegree ≤ 3 - 1 := by
    dsimp only [q]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega
    · rw [Polynomial.natDegree_X_pow]
  refine ⟨q, hdeg, fun n ↦ ?_⟩
  have hiter : (((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[n]) x = x + (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [Equiv.addRight]
      ring
  have hnorm : ‖(((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[n]) x‖ ^ (2 : ℝ) =
      ‖(((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[n]) x‖ ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_two _
  rw [hnorm, hiter, Real.norm_eq_abs, sq_abs]
  dsimp only [q]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- Translation `x ↦ x + 1` on `ℝ` is not a `(2, 2)`-map. -/
theorem addRight_one_not_isMPMap_two : ¬ IsMPMap 2 2 ((Equiv.addRight (1 : ℝ)) : ℝ → ℝ) := by
  intro h
  have hx := (isMPSequence_iff.mp (h 0)).2 0
  have hiter : ∀ k : ℕ, (((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[k]) 0 = (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [Equiv.addRight]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hx
  have hnorm : ∀ k : ℕ, ‖(((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[0 + k]) 0‖ ^ (2 : ℝ) =
      (k : ℝ) ^ 2 := fun k ↦ by
    have hr : ‖(((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[0 + k]) 0‖ ^ (2 : ℝ) =
        ‖(((Equiv.addRight (1 : ℝ)) : ℝ → ℝ)^[0 + k]) 0‖ ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_two _
    rw [hr, zero_add, hiter k, Real.norm_eq_abs, sq_abs]
  simp only [hnorm] at hx
  norm_num at hx

end NonVacuity

end Papers.arxiv_2503_09654

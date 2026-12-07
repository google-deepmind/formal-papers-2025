module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalization of Diophantine
   Tuples", arXiv:2508.18550 (v5), https://arxiv.org/abs/2508.18550. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Polynomial.DivX

/-!
# Admissible Polynomials and Generalised Diophantine Tuples

This module formalizes the foundational definitions, root-multiplicity criteria, monomial-power
non-squareness theorem, classical rational and finite-field benchmarks, and multiplicative
character characterizations from Zijie Gu's *A Generalisation of Diophantine Tuples*
(`arXiv:2508.18550v5`, staged revision dated `2025-12-02`):

1. **Trailing-power division and admissible polynomials**: `divXPow` divides out a power
   of $X$ via iterated `Polynomial.divX`, giving the unique factorization
   $f = X^{\mathrm{natTrailingDegree}(f)} h$ with $h(0) \ne 0$ for $f \ne 0$.
   `IsAdmissible` formalizes admissibility over an arbitrary field $K$, together with
   its simplified trailing-quotient criterion `isAdmissible_iff_divXPow`, the
   root-multiplicity squareness characterization `isSquare_iff_forall_even_rootMultiplicity`
   over algebraically closed fields, existence of a nonzero root of odd multiplicity
   (`IsAdmissible.exists_odd_rootMultiplicity_ne_zero`), and positive/negative
   benchmarks on $a X + b$, $X + 1$, $X(X + 1)$, and $X$.
2. **Non-squareness under monomial-power substitution**: away from characteristic $2$,
   `odd_rootMultiplicity_comp_C_mul_X_pow` proves that a nonzero root $\alpha$ of odd
   multiplicity in $p \in L[X]$ lifts along $c \beta^k = \alpha$ ($c \ne 0$, $k > 0$) to a nonzero
   root $\beta$ of odd multiplicity in $p(c X^k)$, yielding
   `IsAdmissible.not_isSquare_comp_X_pow_algClosure`,
   `IsAdmissible.not_isSquare_comp_X_pow`, and `not_isSquare_comp_X_pow_of_odd_card`.
3. **Generalised $d$-$f$-Diophantine $m$-tuples**: `IsGenDiophantineSet`,
   `IsGenDiophantineTuple`, `genDiophantineTupleFinset`, and
   `genDiophantineTupleCount`, verified on Diophantus's rational quadruple
   $\{1/16, 33/16, 17/4, 105/16\} \subset \mathbb{Q}$ and
   $\{0, 1, 3\} \subset \mathbb{Z}/7\mathbb{Z}$.
4. **Multiplicative character and order characterizations**:
   `mulChar_exists_eq_iff_map_conditions` characterizes complex-valued multiplicative characters on
   a field by their values on $0$ and $F^\times$, and `mulChar_isLeast_orderOf_pow_eq_one`
   identifies `orderOf χ` as the least positive exponent trivializing $\chi$ on $F^\times$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_18550`:

- `divXPow`, `X_pow_natTrailingDegree_mul_divXPow`,
  `eval_zero_divXPow_natTrailingDegree_ne_zero`,
  `eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul`,
  `existsUnique_eq_X_pow_mul_eval_zero_ne_zero`
- `IsAdmissible`, `isAdmissible_iff_divXPow`,
  `isSquare_iff_forall_even_rootMultiplicity`,
  `IsAdmissible.exists_odd_rootMultiplicity_ne_zero`,
  `IsAdmissible.exists_odd_rootMultiplicity_ne_zero_algClosure`,
  `isAdmissible_C_mul_X_add_C`, `isAdmissible_X_add_one`,
  `isAdmissible_X_mul_X_add_one`, `not_isAdmissible_X`
- `odd_rootMultiplicity_comp_C_mul_X_pow`,
  `IsAdmissible.exists_odd_rootMultiplicity_comp_X_pow`,
  `IsAdmissible.not_isSquare_comp_X_pow_algClosure`,
  `IsAdmissible.not_isSquare_comp_X_pow`,
  `not_isSquare_comp_X_pow_of_odd_card`
- `IsGenDiophantineSet`, `IsGenDiophantineTuple`,
  `genDiophantineTupleFinset`, `genDiophantineTupleCount`,
  `isGenDiophantineTuple_diophantus_rat`,
  `isGenDiophantineTuple_zero_one_three_zmod_seven`
- `mulChar_exists_eq_iff_map_conditions`, `mulChar_isLeast_orderOf_pow_eq_one`

## Source correspondence

`A_Generalization_of_Diophantine_Tuples.tex`:
- Section 1, classical Diophantus example (line 40):
  `isGenDiophantineTuple_diophantus_rat`,
  `isGenDiophantineTuple_zero_one_three_zmod_seven`.
- Section 1, Definition 1.3 (lines 75–81): `IsAdmissible`,
  `isAdmissible_iff_divXPow`,
  `IsAdmissible.exists_odd_rootMultiplicity_ne_zero`,
  `isAdmissible_C_mul_X_add_C`, `isAdmissible_X_add_one`,
  `isAdmissible_X_mul_X_add_one`, `not_isAdmissible_X`.
- Section 1, Definition 1.4 and tuple count $N_f^{\binom{[m]}{d}}(q)$ (lines 87–100):
  `IsGenDiophantineSet`, `IsGenDiophantineTuple`,
  `genDiophantineTupleFinset`, `genDiophantineTupleCount`.
- Section 2, Definition 2.1 (lines 132–145): `mulChar_exists_eq_iff_map_conditions`,
  `mulChar_isLeast_orderOf_pow_eq_one`.
- Section 4, Theorem 4.7 (lines 329–355):
  `odd_rootMultiplicity_comp_C_mul_X_pow`,
  `IsAdmissible.exists_odd_rootMultiplicity_comp_X_pow`,
  `IsAdmissible.not_isSquare_comp_X_pow_algClosure`,
  `IsAdmissible.not_isSquare_comp_X_pow`,
  `not_isSquare_comp_X_pow_of_odd_card`.
-/

public section

namespace Papers.arxiv_2508_18550

open Polynomial

/-! ### 1. Trailing-power division and unique `X ^ r * h` factorization -/

section DivXPow

variable {R : Type*} [Semiring R]

/-- Quotient polynomial obtained by shifting down all exponents of `f : R[X]` by `n`, defined as
the `n`-th iterate `Polynomial.divX^[n] f` so that `(divXPow f n).coeff k = f.coeff (k + n)`. -/
noncomputable def divXPow (f : R[X]) (n : ℕ) : R[X] :=
  divX^[n] f

/-- Definitional formula for `divXPow`. -/
theorem divXPow_def (f : R[X]) (n : ℕ) : divXPow f n = divX^[n] f := by
  rfl

/-- Coefficient shift formula for `divXPow`:
`(divXPow f n).coeff k = f.coeff (k + n)`. -/
@[simp, grind =]
theorem coeff_divXPow (f : R[X]) (n k : ℕ) : (divXPow f n).coeff k = f.coeff (k + n) :=
  coeff_iterate_divX n f k

/-- Dividing `f` by `X ^ 0` leaves `f` unchanged. -/
@[simp]
theorem divXPow_zero (f : R[X]) : divXPow f 0 = f := by
  rfl

/-- Dividing the zero polynomial by `X ^ n` yields `0`. -/
@[simp]
theorem zero_divXPow (n : ℕ) : divXPow (0 : R[X]) n = 0 := by
  ext k
  simp

/-- `divXPow` commutes with `Polynomial.map` along any ring homomorphism. -/
theorem map_divXPow {S : Type*} [Semiring S] (φ : R →+* S) (f : R[X]) (n : ℕ) :
    (divXPow f n).map φ = divXPow (f.map φ) n := by
  ext k
  simp

/-- Every polynomial `f : R[X]` factors as
`X ^ f.natTrailingDegree * divXPow f f.natTrailingDegree`. -/
theorem X_pow_natTrailingDegree_mul_divXPow (f : R[X]) :
    X ^ f.natTrailingDegree * divXPow f f.natTrailingDegree = f := by
  ext k
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_divXPow, Nat.sub_add_cancel hk]
  · exact (coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hk)).symm

/-- For any nonzero polynomial `f : R[X]`, the trailing quotient
`divXPow f f.natTrailingDegree` has nonzero constant evaluation at `0`. -/
theorem eval_zero_divXPow_natTrailingDegree_ne_zero {f : R[X]} (hf : f ≠ 0) :
    (divXPow f f.natTrailingDegree).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_divXPow, zero_add]
  exact coeff_natTrailingDegree_ne_zero.mpr hf

/-- Uniqueness of the factorization `f = X ^ r * h` with `h(0) ≠ 0`: any such pair `(r, h)`
satisfies `r = f.natTrailingDegree` and `h = divXPow f f.natTrailingDegree`. -/
theorem eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul {f h : R[X]} {r : ℕ}
    (hf : f = X ^ r * h) (hh0 : h.eval 0 ≠ 0) :
    r = f.natTrailingDegree ∧ h = divXPow f f.natTrailingDegree := by
  have hc0 : h.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have hfr : f.coeff r ≠ 0 := by simpa [hf, coeff_X_pow_mul'] using hc0
  have hf_ne : f ≠ 0 := fun h0 ↦ hfr (by simp [h0])
  have hr_eq : r = f.natTrailingDegree := by
    refine le_antisymm ?_ (natTrailingDegree_le_of_ne_zero hfr)
    by_contra! hlt
    set d := f.natTrailingDegree
    have hzero : f.coeff d = 0 := by
      rw [hf, coeff_X_pow_mul', ite_eq_right_iff]
      exact fun hle ↦ (not_le.mpr hlt hle).elim
    exact coeff_natTrailingDegree_ne_zero.mpr hf_ne hzero
  refine ⟨hr_eq, ?_⟩
  ext k
  rw [← hr_eq, coeff_divXPow, hf, coeff_X_pow_mul]

/-- Every nonzero polynomial `f : R[X]` admits a unique pair `(r, h)` with `f = X ^ r * h` and
`h.eval 0 ≠ 0`, namely `(f.natTrailingDegree, divXPow f f.natTrailingDegree)`. -/
theorem existsUnique_eq_X_pow_mul_eval_zero_ne_zero {f : R[X]} (hf : f ≠ 0) :
    ∃! p : ℕ × R[X], f = X ^ p.1 * p.2 ∧ p.2.eval 0 ≠ 0 := by
  refine ⟨(f.natTrailingDegree, divXPow f f.natTrailingDegree),
    ⟨(X_pow_natTrailingDegree_mul_divXPow f).symm,
      eval_zero_divXPow_natTrailingDegree_ne_zero hf⟩, ?_⟩
  rintro ⟨r, h⟩ ⟨hfh, hh0⟩
  obtain ⟨rfl, rfl⟩ := eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul hfh hh0
  rfl

end DivXPow

/-! ### 2. Squareness via root multiplicities and admissible polynomials -/

section RootMultiplicitySquare

private lemma multiset_prod_X_sub_C_eq_finset_prod {L : Type*} [CommRing L] [DecidableEq L]
    (s : Multiset L) :
    (s.map fun a ↦ X - C a).prod = ∏ a ∈ s.toFinset, (X - C a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases hb : b ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem hb, ← Finset.mul_prod_erase s.toFinset _ hb]
      conv_rhs => rw [← Finset.mul_prod_erase s.toFinset _ hb]
      rw [Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hc)]
    · rw [Finset.prod_insert hb, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hb), zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [Multiset.count_cons_of_ne (by rintro rfl; exact hb hc)]

/-- Over an algebraically closed field `L`, a nonzero polynomial `p : L[X]` is a square in `L[X]`
if and only if every `α : L` occurs in `p` with even root multiplicity. -/
theorem isSquare_iff_forall_even_rootMultiplicity {L : Type*} [Field L] [IsAlgClosed L]
    {p : L[X]} (hp : p ≠ 0) :
    IsSquare p ↔ ∀ α : L, Even (rootMultiplicity α p) := by
  classical
  refine ⟨?_, fun heven ↦ ?_⟩
  · rintro ⟨q, rfl⟩ α
    have hqq : q * q ≠ 0 := hp
    exact ⟨rootMultiplicity α q, rootMultiplicity_mul hqq⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.isSquare p.leadingCoeff
    let g : L[X] :=
      C u * ∏ α ∈ p.roots.toFinset, (X - C α) ^ (rootMultiplicity α p / 2)
    refine ⟨g, ?_⟩
    have hp_fac : C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod = p :=
      C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
    rw [← hp_fac, multiset_prod_X_sub_C_eq_finset_prod]
    calc
      C p.leadingCoeff * ∏ α ∈ p.roots.toFinset, (X - C α) ^ p.roots.count α
        = (C u * C u) *
            ∏ α ∈ p.roots.toFinset,
              ((X - C α) ^ (rootMultiplicity α p / 2) *
                (X - C α) ^ (rootMultiplicity α p / 2)) := by
          rw [← C_mul, ← hu]
          congr 1
          refine Finset.prod_congr rfl fun α _ ↦ ?_
          rw [count_roots, ← pow_add]
          obtain ⟨m, hm⟩ := heven α
          have hdiv : rootMultiplicity α p / 2 = m := by omega
          rw [hdiv, ← hm]
      _ = g * g := by
          rw [Finset.prod_mul_distrib]
          dsimp [g]
          ring

private lemma rootMultiplicity_map_of_injective {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (p : K[X]) (α : K) :
    rootMultiplicity (φ α) (p.map φ) = rootMultiplicity α p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hpφ : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hp
    obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp α
    have hq_eval : q.eval α ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
    have hmap : p.map φ = (X - C (φ α)) ^ rootMultiplicity α p * q.map φ := by
      simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub] using congrArg (map φ) hpq
    refine le_antisymm ?_ ((le_rootMultiplicity_iff hpφ).mpr ⟨q.map φ, hmap⟩)
    rw [rootMultiplicity_le_iff hpφ]
    rintro ⟨r, hr⟩
    have hcancel : (X - C (φ α)) ^ rootMultiplicity α p * q.map φ =
        (X - C (φ α)) ^ rootMultiplicity α p * ((X - C (φ α)) * r) := by
      rw [← hmap, hr, pow_succ, mul_assoc]
    have hpow_ne : (X - C (φ α) : L[X]) ^ rootMultiplicity α p ≠ 0 :=
      pow_ne_zero _ (X_sub_C_ne_zero (φ α))
    have hqr := mul_left_cancel₀ hpow_ne hcancel
    have hev := congrArg (eval (φ α)) hqr
    rw [eval_map, eval₂_eq_eval_map, eval_map_apply, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul] at hev
    exact hq_eval (φ.injective (hev.trans (map_zero φ).symm))

private lemma isSquare_algClosure_iff_map_algClosed {K E : Type*} [Field K]
    [Field E] [Algebra K E] [IsAlgClosed E] (p : K[X]) :
    IsSquare (p.map (algebraMap K (AlgebraicClosure K))) ↔ IsSquare (p.map (algebraMap K E)) := by
  let ψ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have hmap : (p.map (algebraMap K (AlgebraicClosure K))).map ψ.toRingHom =
      p.map (algebraMap K E) := by
    ext k
    simp
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.map ψ.toRingHom, by rw [← hmap, hg, Polynomial.map_mul]⟩, fun hsq ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by simp⟩
  · have hp_bar : p.map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K (AlgebraicClosure K)).injective).mpr hp
    have hpE : p.map (algebraMap K E) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hp
    rw [isSquare_iff_forall_even_rootMultiplicity hp_bar]
    intro α
    rw [← rootMultiplicity_map_of_injective ψ.toRingHom _ α, hmap]
    exact (isSquare_iff_forall_even_rootMultiplicity hpE).mp hsq (ψ α)

private lemma isSquare_map_algClosed_iff {K L₁ L₂ : Type*} [Field K]
    [Field L₁] [Algebra K L₁] [IsAlgClosed L₁]
    [Field L₂] [Algebra K L₂] [IsAlgClosed L₂] (p : K[X]) :
    IsSquare (p.map (algebraMap K L₁)) ↔ IsSquare (p.map (algebraMap K L₂)) :=
  (isSquare_algClosure_iff_map_algClosed p).symm.trans (isSquare_algClosure_iff_map_algClosed p)

private lemma isSquare_of_isSquare_X_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {r : ℕ} {h : R[X]} (hh0 : h.eval 0 ≠ 0) (hsq : IsSquare (X ^ r * h)) : IsSquare h := by
  obtain ⟨g, hg⟩ := hsq
  have hh_ne : h ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
  have hf_ne : X ^ r * h ≠ 0 := mul_ne_zero (pow_ne_zero r X_ne_zero) hh_ne
  have hg_ne : g ≠ 0 := fun h0 ↦ hf_ne (by simp [hg, h0])
  let q := divXPow g g.natTrailingDegree
  have hq0 : (q * q).eval 0 ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (eval_zero_divXPow_natTrailingDegree_ne_zero hg_ne)
      (eval_zero_divXPow_natTrailingDegree_ne_zero hg_ne)
  have hg_fac : X ^ r * h = X ^ (g.natTrailingDegree + g.natTrailingDegree) * (q * q) := by
    calc
      X ^ r * h = g * g := hg
      _ = (X ^ g.natTrailingDegree * q) * (X ^ g.natTrailingDegree * q) := by
          rw [X_pow_natTrailingDegree_mul_divXPow]
      _ = X ^ (g.natTrailingDegree + g.natTrailingDegree) * (q * q) := by
          rw [pow_add]; ring
  have h1 :=
    (eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul (f := X ^ r * h) (r := r) rfl hh0).2
  have h2 := (eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul hg_fac hq0).2
  exact ⟨q, h1.trans h2.symm⟩

end RootMultiplicitySquare

section Admissible

/-- A polynomial $f \in K[X]$ over a field $K$ is *admissible* if $\deg f \ge 1$, $f$ is not a
square in $\overline{K}[X]$, and for every factorization $f = X^r h$ with $h(0) \ne 0$, the
polynomial $h$ is not a square in $\overline{K}[X]$. -/
def IsAdmissible {K : Type*} [Field K] (f : K[X]) : Prop :=
  1 ≤ f.natDegree ∧
    ¬ IsSquare (f.map (algebraMap K (AlgebraicClosure K))) ∧
    ∀ (r : ℕ) (h : K[X]), f = X ^ r * h → h.eval 0 ≠ 0 →
      ¬ IsSquare (h.map (algebraMap K (AlgebraicClosure K)))

/-- Definitional equality for `IsAdmissible`. -/
theorem isAdmissible_def {K : Type*} [Field K] (f : K[X]) :
    IsAdmissible f =
      (1 ≤ f.natDegree ∧
        ¬ IsSquare (f.map (algebraMap K (AlgebraicClosure K))) ∧
        ∀ (r : ℕ) (h : K[X]), f = X ^ r * h → h.eval 0 ≠ 0 →
          ¬ IsSquare (h.map (algebraMap K (AlgebraicClosure K)))) := by
  rfl

/-- Logical characterization of `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff {K : Type*} [Field K] {f : K[X]} :
    IsAdmissible f ↔
      1 ≤ f.natDegree ∧
        ¬ IsSquare (f.map (algebraMap K (AlgebraicClosure K))) ∧
        ∀ (r : ℕ) (h : K[X]), f = X ^ r * h → h.eval 0 ≠ 0 →
          ¬ IsSquare (h.map (algebraMap K (AlgebraicClosure K))) := by
  rfl

/-- An admissible polynomial has natural degree at least `1`. -/
theorem IsAdmissible.one_le_natDegree {K : Type*} [Field K] {f : K[X]} (hf : IsAdmissible f) :
    1 ≤ f.natDegree :=
  hf.1

/-- An admissible polynomial is nonzero. -/
theorem IsAdmissible.ne_zero {K : Type*} [Field K] {f : K[X]} (hf : IsAdmissible f) : f ≠ 0 := by
  intro h0
  have hd := hf.one_le_natDegree
  simp [h0] at hd

/-- An admissible polynomial is not a square over `AlgebraicClosure K`. -/
theorem IsAdmissible.not_isSquare_algClosure {K : Type*} [Field K] {f : K[X]}
    (hf : IsAdmissible f) :
    ¬ IsSquare (f.map (algebraMap K (AlgebraicClosure K))) :=
  hf.2.1

/-- An admissible polynomial over `K` is not a square over any algebraically closed extension
field `L` of `K`. -/
theorem IsAdmissible.not_isSquare_map_algClosed {K : Type*} [Field K] (L : Type*) [Field L]
    [Algebra K L] [IsAlgClosed L] {f : K[X]} (hf : IsAdmissible f) :
    ¬ IsSquare (f.map (algebraMap K L)) := by
  rw [← isSquare_map_algClosed_iff (L₁ := AlgebraicClosure K) (L₂ := L)]
  exact hf.not_isSquare_algClosure

/-- An admissible polynomial over `K` is not a square in `K[X]`. -/
theorem IsAdmissible.not_isSquare {K : Type*} [Field K] {f : K[X]} (hf : IsAdmissible f) :
    ¬ IsSquare f := by
  rintro ⟨g, rfl⟩
  exact hf.not_isSquare_algClosure
    ⟨g.map (algebraMap K (AlgebraicClosure K)), by rw [Polynomial.map_mul]⟩

/-- Simplified trailing-quotient characterization of `IsAdmissible`: `f` is admissible
if and only if `1 ≤ f.natDegree` and `divXPow f f.natTrailingDegree` is not a square over
`AlgebraicClosure K`. -/
theorem isAdmissible_iff_divXPow {K : Type*} [Field K] {f : K[X]} :
    IsAdmissible f ↔
      1 ≤ f.natDegree ∧
        ¬ IsSquare ((divXPow f f.natTrailingDegree).map (algebraMap K (AlgebraicClosure K))) := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.2 f.natTrailingDegree (divXPow f f.natTrailingDegree)
    (X_pow_natTrailingDegree_mul_divXPow f).symm
    (eval_zero_divXPow_natTrailingDegree_ne_zero hf.ne_zero)⟩, ?_⟩
  rintro ⟨hdeg, hnsq⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  refine ⟨hdeg, ?_, ?_⟩
  · intro hsq
    let φ := algebraMap K (AlgebraicClosure K)
    have hfac : f.map φ = X ^ f.natTrailingDegree * (divXPow f f.natTrailingDegree).map φ := by
      conv_lhs => rw [← X_pow_natTrailingDegree_mul_divXPow f]
      simp [Polynomial.map_mul]
    have hh0 : ((divXPow f f.natTrailingDegree).map φ).eval 0 ≠ 0 := by
      rw [eval_map, eval₂_at_zero]
      exact (_root_.map_ne_zero φ).mpr (by
        rw [coeff_zero_eq_eval_zero]
        exact eval_zero_divXPow_natTrailingDegree_ne_zero hf0)
    exact hnsq (isSquare_of_isSquare_X_pow_mul hh0 (hfac ▸ hsq))
  · intro r h hfh hh0
    obtain ⟨_, rfl⟩ := eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul hfh hh0
    exact hnsq

/-- For an admissible polynomial `f : K[X]` and any algebraically closed extension field `L` of
`K`, `f.map (algebraMap K L)` admits a nonzero root `α : L` of odd multiplicity. -/
theorem IsAdmissible.exists_odd_rootMultiplicity_ne_zero {K : Type*} [Field K] (L : Type*)
    [Field L] [Algebra K L] [IsAlgClosed L] {f : K[X]} (hf : IsAdmissible f) :
    ∃ α : L, α ≠ 0 ∧ Odd (rootMultiplicity α (f.map (algebraMap K L))) := by
  let h := divXPow f f.natTrailingDegree
  have hh0 : h.eval 0 ≠ 0 := eval_zero_divXPow_natTrailingDegree_ne_zero hf.ne_zero
  have hnsq_bar : ¬ IsSquare (h.map (algebraMap K (AlgebraicClosure K))) :=
    (isAdmissible_iff_divXPow.mp hf).2
  have hnsq : ¬ IsSquare (h.map (algebraMap K L)) := by
    rwa [isSquare_map_algClosed_iff (L₁ := AlgebraicClosure K) (L₂ := L)] at hnsq_bar
  have hhL_eval0 : (h.map (algebraMap K L)).eval 0 ≠ 0 := by
    rw [eval_map, eval₂_at_zero]
    exact (_root_.map_ne_zero (algebraMap K L)).mpr (by rwa [coeff_zero_eq_eval_zero])
  have hhL_ne : h.map (algebraMap K L) ≠ 0 := fun h0 ↦ hhL_eval0 (by simp [h0])
  rw [isSquare_iff_forall_even_rootMultiplicity hhL_ne, not_forall] at hnsq
  obtain ⟨α, hodd⟩ := hnsq
  replace hodd : Odd (rootMultiplicity α (h.map (algebraMap K L))) :=
    Nat.not_even_iff_odd.mp hodd
  have hα_root : IsRoot (h.map (algebraMap K L)) α :=
    (rootMultiplicity_pos hhL_ne).mp hodd.pos
  have hα_ne : α ≠ 0 := by
    rintro rfl
    exact hhL_eval0 hα_root
  refine ⟨α, hα_ne, ?_⟩
  have hfac : f.map (algebraMap K L) = X ^ f.natTrailingDegree * h.map (algebraMap K L) := by
    conv_lhs => rw [← X_pow_natTrailingDegree_mul_divXPow f]
    simp [h, Polynomial.map_mul]
  have hX_ne : (X : L[X]) ^ f.natTrailingDegree ≠ 0 := pow_ne_zero _ X_ne_zero
  have hX_nroot : ¬ IsRoot ((X : L[X]) ^ f.natTrailingDegree) α := by
    rw [IsRoot.def, eval_pow, eval_X]
    exact pow_ne_zero _ hα_ne
  rw [hfac, rootMultiplicity_mul (mul_ne_zero hX_ne hhL_ne),
    rootMultiplicity_eq_zero hX_nroot, zero_add]
  exact hodd

/-- Specialization of `IsAdmissible.exists_odd_rootMultiplicity_ne_zero` to
`AlgebraicClosure K`. -/
theorem IsAdmissible.exists_odd_rootMultiplicity_ne_zero_algClosure {K : Type*} [Field K]
    {f : K[X]} (hf : IsAdmissible f) :
    ∃ α : AlgebraicClosure K,
      α ≠ 0 ∧ Odd (rootMultiplicity α (f.map (algebraMap K (AlgebraicClosure K)))) :=
  hf.exists_odd_rootMultiplicity_ne_zero (AlgebraicClosure K)

private lemma not_isSquare_of_natDegree_eq_one {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p.natDegree = 1) : ¬ IsSquare p := by
  rintro ⟨g, rfl⟩
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hp
  rw [natDegree_mul hg0 hg0] at hp
  omega

/-- Every linear polynomial `C a * X + C b` with `a ≠ 0` and `b ≠ 0` over a field `K` is admissible
(and has degree `1`). -/
theorem isAdmissible_C_mul_X_add_C {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsAdmissible (C a * X + C b) := by
  have hdeg : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  have htrail : (C a * X + C b).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by simpa using hb))
  rw [isAdmissible_iff_divXPow, hdeg, htrail, divXPow_zero]
  refine ⟨le_rfl, not_isSquare_of_natDegree_eq_one ?_⟩
  rw [natDegree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective, hdeg]

/-- The classical Diophantine shift polynomial `X + 1` is admissible over every field `K`. -/
theorem isAdmissible_X_add_one {K : Type*} [Field K] : IsAdmissible (X + 1 : K[X]) := by
  simpa using isAdmissible_C_mul_X_add_C (one_ne_zero : (1 : K) ≠ 0) (one_ne_zero : (1 : K) ≠ 0)

/-- The polynomial `X * (X + 1)` is admissible over every field `K`, witnessing that an admissible
polynomial can vanish at `0`. -/
theorem isAdmissible_X_mul_X_add_one {K : Type*} [Field K] :
    IsAdmissible (X * (X + 1) : K[X]) := by
  have hfac : (X * (X + 1) : K[X]) = X ^ 1 * (X + 1) := by rw [pow_one]
  have hh0 : (X + 1 : K[X]).eval 0 ≠ 0 := by simp
  obtain ⟨htrail, hdiv⟩ := eq_natTrailingDegree_and_divXPow_of_eq_X_pow_mul hfac hh0
  have hdeg : (X * (X + 1) : K[X]).natDegree = 2 := by
    have hX1 : (X + 1 : K[X]) = X + C 1 := by simp
    rw [hX1, natDegree_mul X_ne_zero (X_add_C_ne_zero 1), natDegree_X, natDegree_X_add_C]
  rw [isAdmissible_iff_divXPow, hdeg, ← hdiv]
  exact ⟨by omega, isAdmissible_X_add_one.not_isSquare_algClosure⟩

/-- The monomial `X : K[X]` is not admissible (`X = X ^ 1 * 1` has square trailing quotient `1`),
showing that the trailing-quotient condition in `IsAdmissible` is irredundant. -/
theorem not_isAdmissible_X {K : Type*} [Field K] : ¬ IsAdmissible (X : K[X]) := by
  intro h
  exact h.2.2 1 1 (by simp) (by simp) ⟨1, by simp⟩

end Admissible

/-! ### 3. Monomial-power substitution and non-squareness of `f(X ^ k)` -/

section CompXPow

private lemma rootMultiplicity_pow_eq {L : Type*} [Field L] (n : ℕ) {q : L[X]} (hq : q ≠ 0)
    (α : L) : rootMultiplicity α (q ^ n) = n * rootMultiplicity α q := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, show (1 : L[X]) = C 1 from C_1.symm, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ', rootMultiplicity_mul (mul_ne_zero hq (pow_ne_zero n hq)), ih, Nat.succ_mul,
      add_comm]

private lemma rootMultiplicity_X_pow_sub_C_pow_eq_one {L : Type*} [Field L] {t : ℕ}
    (ht_pos : 0 < t) (ht_cast : (t : L) ≠ 0) {β : L} (hβ : β ≠ 0) :
    rootMultiplicity β (X ^ t - C (β ^ t)) = 1 := by
  have hp_ne : (X ^ t - C (β ^ t) : L[X]) ≠ 0 := by
    intro h0
    have hd := congrArg natDegree h0
    rw [natDegree_X_pow_sub_C, natDegree_zero] at hd
    exact ht_pos.ne' hd
  have hroot : IsRoot (X ^ t - C (β ^ t)) β := by simp [IsRoot.def]
  refine le_antisymm ?_ ((rootMultiplicity_pos hp_ne).mpr hroot)
  rw [rootMultiplicity_le_iff hp_ne]
  rintro ⟨r, hr⟩
  have hder := congrArg (fun q : L[X] ↦ (derivative q).eval β) hr
  have hder_lhs : (derivative (X ^ t - C (β ^ t))).eval β = (t : L) * β ^ (t - 1) := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C,
      eval_pow, eval_X]
  have hder_rhs : (derivative ((X - C β) ^ (1 + 1) * r)).eval β = 0 := by
    rw [derivative_mul, show 1 + 1 = 2 from rfl, sq (X - C β), derivative_mul, derivative_sub,
      derivative_X, derivative_C, sub_zero]
    simp
  rw [hder_lhs, hder_rhs] at hder
  exact mul_ne_zero ht_cast (pow_ne_zero _ hβ) hder

private lemma odd_rootMultiplicity_X_pow_sub_C_pow {L : Type*} [Field L] (hchar : ringChar L ≠ 2)
    {k : ℕ} (hk : 0 < k) {β : L} (hβ : β ≠ 0) :
    Odd (rootMultiplicity β (X ^ k - C (β ^ k))) := by
  set p := ringChar L
  rcases eq_or_ne p 0 with hp0 | hp_ne
  · have hcast : (k : L) ≠ 0 := by
      intro hk0
      obtain ⟨c, hc⟩ := (ringChar.spec L k).mp hk0
      change k = p * c at hc
      rw [hp0, zero_mul] at hc
      exact hk.ne' hc
    rw [rootMultiplicity_X_pow_sub_C_pow_eq_one hk hcast hβ]
    exact odd_one
  · have : CharP L p := ringChar.of_eq rfl
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero L p).resolve_right hp_ne
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hchar
    obtain ⟨s, t, ht_ndvd, hkst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp_prime.ne_one
    have ht_pos : 0 < t := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp at hkst; omega
      · exact Nat.pos_of_ne_zero ht0
    have ht_cast : (t : L) ≠ 0 := fun ht0 ↦ ht_ndvd ((ringChar.spec L t).mp ht0)
    have hxt_ne : (X ^ t - C (β ^ t) : L[X]) ≠ 0 := by
      intro h0
      have hd := congrArg natDegree h0
      rw [natDegree_X_pow_sub_C, natDegree_zero] at hd
      exact ht_pos.ne' hd
    have hfrob : (X ^ k - C (β ^ k) : L[X]) = (X ^ t - C (β ^ t)) ^ (p ^ s) := by
      rw [sub_pow_char_pow, ← pow_mul, ← C_pow, ← pow_mul, mul_comm t (p ^ s), ← hkst]
    rw [hfrob, rootMultiplicity_pow_eq (p ^ s) hxt_ne,
      rootMultiplicity_X_pow_sub_C_pow_eq_one ht_pos ht_cast hβ, mul_one]
    exact hp_odd.pow

/-- Over a field `L` with `ringChar L ≠ 2`, if `α ≠ 0` is a root of odd multiplicity of `p : L[X]`,
`c ≠ 0`, `0 < k`, and `c * β ^ k = α`, then `β` is a root of odd multiplicity of
`p.comp (C c * X ^ k)`. -/
theorem odd_rootMultiplicity_comp_C_mul_X_pow {L : Type*} [Field L] (hchar : ringChar L ≠ 2)
    {p : L[X]} {α : L} (hα : α ≠ 0) (hodd : Odd (rootMultiplicity α p))
    {c : L} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) {β : L} (hβ : c * β ^ k = α) :
    Odd (rootMultiplicity β (p.comp (C c * X ^ k))) := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne', mul_zero] at hβ
    exact hα hβ.symm
  have hp_ne : p ≠ 0 := (rootMultiplicity_pos'.mp hodd.pos).1
  set e := rootMultiplicity α p
  set q := p /ₘ (X - C α) ^ e
  have hp_fac : p = (X - C α) ^ e * q := (pow_mul_divByMonic_rootMultiplicity_eq p α).symm
  have hq_α : q.eval α ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero α hp_ne
  have hq_comp_eval : (q.comp (C c * X ^ k)).eval β ≠ 0 := by
    simpa [eval_comp, hβ] using hq_α
  have hq_comp_ne : q.comp (C c * X ^ k) ≠ 0 := fun h0 ↦ hq_comp_eval (by simp [h0])
  have hlin_eq : (C c * X ^ k - C α : L[X]) = C c * (X ^ k - C (β ^ k)) := by
    rw [← hβ, C_mul, mul_sub]
  have hxk_ne : (X ^ k - C (β ^ k) : L[X]) ≠ 0 := by
    intro h0
    have hd := congrArg natDegree h0
    rw [natDegree_X_pow_sub_C, natDegree_zero] at hd
    exact hk.ne' hd
  have hlin_ne : (C c * X ^ k - C α : L[X]) ≠ 0 := by
    rw [hlin_eq]
    exact mul_ne_zero (C_ne_zero.mpr hc) hxk_ne
  have hcomp_fac : p.comp (C c * X ^ k) =
      (C c * X ^ k - C α) ^ e * q.comp (C c * X ^ k) := by
    conv_lhs => rw [hp_fac]
    simp [mul_comp, pow_comp, sub_comp]
  rw [hcomp_fac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero e hlin_ne) hq_comp_ne),
    rootMultiplicity_eq_zero (show ¬ IsRoot (q.comp (C c * X ^ k)) β from hq_comp_eval), add_zero,
    rootMultiplicity_pow_eq e hlin_ne, hlin_eq,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hxk_ne), rootMultiplicity_C, zero_add]
  exact hodd.mul (odd_rootMultiplicity_X_pow_sub_C_pow hchar hk hβ0)

/-- For an admissible polynomial `f : K[X]` over a field `K` of characteristic `≠ 2` and any
`0 < k`, `(f.comp (X ^ k)).map (algebraMap K (AlgebraicClosure K))` admits a nonzero root of odd
multiplicity in `AlgebraicClosure K`. -/
theorem IsAdmissible.exists_odd_rootMultiplicity_comp_X_pow {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {f : K[X]} (hf : IsAdmissible f) {k : ℕ} (hk : 0 < k) :
    ∃ β : AlgebraicClosure K,
      β ≠ 0 ∧
        Odd (rootMultiplicity β ((f.comp (X ^ k)).map (algebraMap K (AlgebraicClosure K)))) := by
  obtain ⟨α, hα0, hodd⟩ := hf.exists_odd_rootMultiplicity_ne_zero_algClosure
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hk
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hβ
    exact hα0 hβ.symm
  have hcharL : ringChar (AlgebraicClosure K) ≠ 2 := by
    intro h2
    have h0L : ((2 : ℕ) : AlgebraicClosure K) = 0 :=
      (ringChar.spec (AlgebraicClosure K) 2).mpr (h2 ▸ dvd_rfl)
    have h0K : ((2 : ℕ) : K) = 0 := (algebraMap K (AlgebraicClosure K)).injective
      (by rw [map_natCast, h0L, map_zero])
    have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp h0K
    have hne1 : ringChar K ≠ 1 := fun h1 ↦
      one_ne_zero (by simpa using (ringChar.spec K 1).mpr (h1 ▸ dvd_rfl) : (1 : K) = 0)
    have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < ringChar K := Nat.pos_of_dvd_of_pos hdvd (by omega)
    omega
  have hmap_comp : (f.comp (X ^ k)).map (algebraMap K (AlgebraicClosure K)) =
      (f.map (algebraMap K (AlgebraicClosure K))).comp (C 1 * X ^ k) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, map_X, C_1, one_mul]
  refine ⟨β, hβ0, ?_⟩
  rw [hmap_comp]
  exact odd_rootMultiplicity_comp_C_mul_X_pow hcharL hα0 hodd one_ne_zero hk (by simpa using hβ)

/-- Over a field `K` of characteristic `≠ 2`, if `f : K[X]` is admissible and `0 < k`, then
`f(X ^ k)` is not a square in `(AlgebraicClosure K)[X]`. -/
theorem IsAdmissible.not_isSquare_comp_X_pow_algClosure {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {f : K[X]} (hf : IsAdmissible f) {k : ℕ} (hk : 0 < k) :
    ¬ IsSquare ((f.comp (X ^ k)).map (algebraMap K (AlgebraicClosure K))) := by
  obtain ⟨β, -, hodd⟩ := hf.exists_odd_rootMultiplicity_comp_X_pow hchar hk
  have hne : (f.comp (X ^ k)).map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
    (rootMultiplicity_pos'.mp hodd.pos).1
  rw [isSquare_iff_forall_even_rootMultiplicity hne]
  intro hall
  exact Nat.not_even_iff_odd.mpr hodd (hall β)

/-- Over a field `K` of characteristic `≠ 2`, if `f : K[X]` is admissible and `0 < k`, then
`f(X ^ k)` is not a square in `K[X]`. -/
theorem IsAdmissible.not_isSquare_comp_X_pow {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {f : K[X]} (hf : IsAdmissible f) {k : ℕ} (hk : 0 < k) :
    ¬ IsSquare (f.comp (X ^ k)) := by
  rintro ⟨g, hg⟩
  exact hf.not_isSquare_comp_X_pow_algClosure hchar hk
    ⟨g.map (algebraMap K (AlgebraicClosure K)), by rw [hg, Polynomial.map_mul]⟩

end CompXPow

/-! ### 4. Generalised $d$-$f$-Diophantine $m$-tuples and classical benchmarks -/

section GenDiophantineTuples

/-- A finite subset $S \subseteq R$ of a commutative semiring $R$ is a *$d$-$f$-Diophantine set*
if $f\bigl(\prod_{a \in A} a\bigr)$ is a square in $R$ for every $d$-element subset
$A \subseteq S$. -/
def IsGenDiophantineSet {R : Type*} [CommSemiring R] (d : ℕ) (f : R[X]) (S : Finset R) : Prop :=
  ∀ A ∈ S.powersetCard d, IsSquare (f.eval (∏ a ∈ A, a))

/-- Definitional equality for `IsGenDiophantineSet`. -/
theorem isGenDiophantineSet_def {R : Type*} [CommSemiring R] (d : ℕ) (f : R[X]) (S : Finset R) :
    IsGenDiophantineSet d f S = ∀ A ∈ S.powersetCard d, IsSquare (f.eval (∏ a ∈ A, a)) := by
  rfl

/-- Logical characterization of `IsGenDiophantineSet`. -/
@[simp, grind =]
theorem isGenDiophantineSet_iff {R : Type*} [CommSemiring R] {d : ℕ} {f : R[X]} {S : Finset R} :
    IsGenDiophantineSet d f S ↔ ∀ A ∈ S.powersetCard d, IsSquare (f.eval (∏ a ∈ A, a)) := by
  rfl

/-- Decidability of `IsGenDiophantineSet` over a finite commutative semiring with
decidable equality. -/
instance instDecidableIsGenDiophantineSet {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) (f : F[X]) (S : Finset F) : Decidable (IsGenDiophantineSet d f S) :=
  decidable_of_iff (∀ A ∈ S.powersetCard d, ∃ r : F, f.eval (∏ a ∈ A, a) = r * r)
    (by simp [isGenDiophantineSet_iff, IsSquare])

/-- A *$d$-$f$-Diophantine $m$-tuple* over a commutative semiring $R$ is a finite subset
$S \subseteq R$ of cardinality $m$ that satisfies `IsGenDiophantineSet d f S`. -/
def IsGenDiophantineTuple {R : Type*} [CommSemiring R] (d m : ℕ) (f : R[X])
    (S : Finset R) : Prop :=
  S.card = m ∧ IsGenDiophantineSet d f S

/-- Definitional equality for `IsGenDiophantineTuple`. -/
theorem isGenDiophantineTuple_def {R : Type*} [CommSemiring R] (d m : ℕ) (f : R[X])
    (S : Finset R) :
    IsGenDiophantineTuple d m f S = (S.card = m ∧ IsGenDiophantineSet d f S) := by
  rfl

/-- Logical characterization of `IsGenDiophantineTuple`. -/
@[simp, grind =]
theorem isGenDiophantineTuple_iff {R : Type*} [CommSemiring R] {d m : ℕ} {f : R[X]}
    {S : Finset R} :
    IsGenDiophantineTuple d m f S ↔ S.card = m ∧ IsGenDiophantineSet d f S := by
  rfl

/-- The `Finset` of all $d$-$f$-Diophantine $m$-tuples inside a finite commutative semiring $F$. -/
def genDiophantineTupleFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d m : ℕ) (f : F[X]) : Finset (Finset F) :=
  (Finset.univ : Finset F).powersetCard m |>.filter (IsGenDiophantineSet d f)

/-- Definitional equality for `genDiophantineTupleFinset`. -/
theorem genDiophantineTupleFinset_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d m : ℕ) (f : F[X]) :
    genDiophantineTupleFinset F d m f =
      ((Finset.univ : Finset F).powersetCard m |>.filter (IsGenDiophantineSet d f)) := by
  rfl

/-- Membership in `genDiophantineTupleFinset F d m f` is equivalent to
`IsGenDiophantineTuple d m f S`. -/
@[simp, grind =]
theorem mem_genDiophantineTupleFinset_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {d m : ℕ} {f : F[X]} {S : Finset F} :
    S ∈ genDiophantineTupleFinset F d m f ↔ IsGenDiophantineTuple d m f S := by
  simp [genDiophantineTupleFinset_def]

/-- The number $N_f^{\binom{[m]}{d}}(F)$ of $d$-$f$-Diophantine $m$-tuples in a finite commutative
semiring $F$. -/
noncomputable def genDiophantineTupleCount (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) : ℕ := by
  classical
  exact (genDiophantineTupleFinset F d m f).card

/-- Cardinality of `genDiophantineTupleFinset` equals `genDiophantineTupleCount`. -/
@[simp]
theorem card_genDiophantineTupleFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d m : ℕ) (f : F[X]) :
    (genDiophantineTupleFinset F d m f).card = genDiophantineTupleCount F d m f := by
  have heq : genDiophantineTupleFinset F d m f =
      @genDiophantineTupleFinset F _ _ (Classical.decEq F) d m f := by
    ext S
    simp only [mem_genDiophantineTupleFinset_iff]
  rw [genDiophantineTupleCount, heq]

/-- Definitional equality expressing `genDiophantineTupleCount` as the cardinality of
`genDiophantineTupleFinset`. -/
theorem genDiophantineTupleCount_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d m : ℕ) (f : F[X]) :
    genDiophantineTupleCount F d m f = (genDiophantineTupleFinset F d m f).card :=
  (card_genDiophantineTupleFinset F d m f).symm

/-- Diophantus of Alexandria's classical rational quadruple
$\{1/16, 33/16, 17/4, 105/16\} \subset \mathbb{Q}$ is a $2$-$(X + 1)$-Diophantine $4$-tuple. -/
theorem isGenDiophantineTuple_diophantus_rat :
    IsGenDiophantineTuple 2 4 (X + 1 : ℚ[X])
      ({1 / 16, 33 / 16, 17 / 4, 105 / 16} : Finset ℚ) := by
  rw [isGenDiophantineTuple_iff, isGenDiophantineSet_iff]
  refine ⟨by norm_num, ?_⟩
  intro A hA
  rw [Finset.mem_powersetCard, Finset.card_eq_two] at hA
  obtain ⟨hsub, x, y, hxy, rfl⟩ := hA
  have hx := hsub (Finset.mem_insert_self x {y})
  have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rw [Finset.prod_pair hxy, eval_add, eval_X, eval_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨17 / 16, by norm_num⟩
  · exact ⟨9 / 8, by norm_num⟩
  · exact ⟨19 / 16, by norm_num⟩
  · exact ⟨17 / 16, by norm_num⟩
  · exact absurd rfl hxy
  · exact ⟨25 / 8, by norm_num⟩
  · exact ⟨61 / 16, by norm_num⟩
  · exact ⟨9 / 8, by norm_num⟩
  · exact ⟨25 / 8, by norm_num⟩
  · exact absurd rfl hxy
  · exact ⟨43 / 8, by norm_num⟩
  · exact ⟨19 / 16, by norm_num⟩
  · exact ⟨61 / 16, by norm_num⟩
  · exact ⟨43 / 8, by norm_num⟩
  · exact absurd rfl hxy

/-- The finite-field subset $\{0, 1, 3\} \subseteq \mathbb{Z}/7\mathbb{Z}$ is a
$2$-$(X + 1)$-Diophantine $3$-tuple over $\mathbb{Z}/7\mathbb{Z}$. -/
theorem isGenDiophantineTuple_zero_one_three_zmod_seven :
    IsGenDiophantineTuple 2 3 (X + 1 : (ZMod 7)[X]) ({0, 1, 3} : Finset (ZMod 7)) := by
  rw [isGenDiophantineTuple_iff, isGenDiophantineSet_iff]
  refine ⟨by decide, ?_⟩
  intro A hA
  rw [Finset.mem_powersetCard, Finset.card_eq_two] at hA
  obtain ⟨hsub, x, y, hxy, rfl⟩ := hA
  have hx := hsub (Finset.mem_insert_self x {y})
  have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rw [Finset.prod_pair hxy, eval_add, eval_X, eval_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact absurd rfl hxy

end GenDiophantineTuples

/-! ### 5. Finite-field cardinality criterion and multiplicative character characterizations -/

section CharacterCriteria

/-- Over a finite field `F` of odd cardinality, if `f : F[X]` is admissible and `0 < k`, then
`f(X ^ k)` is not a square in `F[X]`. -/
theorem not_isSquare_comp_X_pow_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf : IsAdmissible f) {k : ℕ} (hk : 0 < k) :
    ¬ IsSquare (f.comp (X ^ k)) := by
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have _ : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    rw [hcard, h2] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero n.ne_zero)
  exact hf.not_isSquare_comp_X_pow hchar hk

/-- Over a field `F`, a function `χ : F → ℂ` satisfies `χ 0 = 0`, `χ a ≠ 0` for all `a ≠ 0`, and
`χ (a * b) = χ a * χ b` for all `a ≠ 0`, `b ≠ 0` if and only if `χ` agrees pointwise with a
multiplicative character `ψ : MulChar F ℂ`. -/
theorem mulChar_exists_eq_iff_map_conditions {F : Type*} [Field F] (χ : F → ℂ) :
    (χ 0 = 0 ∧ (∀ a ≠ 0, χ a ≠ 0) ∧ (∀ a ≠ 0, ∀ b ≠ 0, χ (a * b) = χ a * χ b)) ↔
      ∃ ψ : MulChar F ℂ, ∀ x, χ x = ψ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, hne, hmul⟩
    have h1 : χ 1 = 1 := by
      have h11 := hmul 1 one_ne_zero 1 one_ne_zero
      rw [mul_one] at h11
      exact mul_left_cancel₀ (hne 1 one_ne_zero) (by simpa using h11.symm)
    refine ⟨{
      toFun := χ
      map_one' := h1
      map_mul' := fun a b ↦ by
        rcases eq_or_ne a 0 with rfl | ha
        · rw [zero_mul, h0, zero_mul]
        · rcases eq_or_ne b 0 with rfl | hb
          · rw [mul_zero, h0, mul_zero]
          · exact hmul a ha b hb
      map_nonunit' := fun a ha ↦ by
        rw [isUnit_iff_ne_zero, not_not] at ha
        rw [ha, h0]
    }, fun _ ↦ rfl⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨by rw [hψ 0, ψ.map_zero], fun a ha ↦ ?_, fun a _ b _ ↦ by
      rw [hψ (a * b), hψ a, hψ b, map_mul]⟩
    rw [hψ a]
    exact ((isUnit_iff_ne_zero.mpr ha).map ψ).ne_zero

/-- For a multiplicative character `χ : MulChar F ℂ` on a finite field `F`, `orderOf χ` is the
smallest positive integer `e` such that `(χ a) ^ e = 1` for every nonzero `a : F`. -/
theorem mulChar_isLeast_orderOf_pow_eq_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) :
    IsLeast {e : ℕ | 0 < e ∧ ∀ a : F, a ≠ 0 → (χ a) ^ e = 1} (orderOf χ) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hpow_card : χ ^ (Fintype.card F - 1) = 1 := by
    classical
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
    have hu : u ^ (Fintype.card F - 1) = 1 := by
      simpa [Fintype.card_units] using pow_card_eq_one (x := u)
    rw [show (u : F) ^ (Fintype.card F - 1) = 1 by
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one], map_one]
  have hord_pos : 0 < orderOf χ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Fintype.card F - 1, Nat.sub_pos_of_lt Fintype.one_lt_card, hpow_card⟩)
  refine ⟨⟨hord_pos, fun a ha ↦ ?_⟩, ?_⟩
  · let u : Fˣ := Units.mk0 a ha
    have hcoe : (u : F) = a := rfl
    rw [← hcoe, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · rintro e ⟨he_pos, hpow⟩
    have hχe : χ ^ e = 1 := by
      ext u
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      exact hpow (u : F) u.ne_zero
    exact Nat.le_of_dvd he_pos (orderOf_dvd_of_pow_eq_one hχe)

end CharacterCriteria

end Papers.arxiv_2508_18550

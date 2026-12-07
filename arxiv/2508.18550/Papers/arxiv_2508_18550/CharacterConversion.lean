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

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2508_18550.AdmissibleTuples

/-!
# Conversion from Generalised Diophantine Tuples to Quadratic Character Sums

This module formalizes the combinatorial notation and the algebraic-to-character-sum reduction
from Section 1 (Notation) and Section 3 of Zijie Gu's *A Generalisation of Diophantine Tuples*
(`arXiv:2508.18550v5`, staged revision dated `2025-12-02`):

1. **Subset families and Boolean exponent vectors**: `subsetFamily m d` models
   $\binom{[m]}{d}$ on $\mathrm{Fin}\, m$, and `vecSupport` / `hammingWt` model the support
   $\mathrm{supp}(\varepsilon)$ and Hamming weight $\mathrm{wt}(\varepsilon)$ of
   $\varepsilon : \iota \to \mathrm{Fin}\, 2$.
2. **Algebraic solution set $D$, configuration locus $\mathrm{Conf}_m(F)$, strict solutions $D^*$,
   and quantitative conversion bounds**: `genDiophantineSolSet`,
   `genDiophantineSolCount`, `genDiophantineConfSet`,
   `genDiophantineStrictSolSet`, and `genDiophantineStrictSolCount` model the
   square-root variety $D$, its projection $\pi : D \to F^m$, and its injective locus $D^*$.
   We establish the exact $m!$ configuration quotient `natCard_genDiophantineConfSet`,
   the $2^{\binom{m}{d}}$ fiber formulas (`natCard_solSet_fiber_le`,
   `natCard_solSet_fiber_eq_two_pow`), the zero-fiber hypersurface bound
   (`natCard_exists_eval_prod_eq_zero_le`,
   `card_filter_exists_eval_prod_eq_zero_le`), the conversion estimate between
   $N_f^{\binom{[m]}{d}}(q)$ and $\mathrm{Card}(D^*)$
   (`abs_genDiophantineTupleCount_sub_strictSolCount_div_le`), the non-injective
   complement estimate (`abs_genDiophantineSolCount_sub_strictSolCount_le`), and the
   combined reduction of the main asymptotic formula to $|\mathrm{Card}(D) - q^m|$
   (`abs_genDiophantineTupleCount_sub_mainTerm_le`).
3. **Quadratic character expansion of $\mathrm{Card}(D)$**:
   `card_sq_eq_one_add_quadraticChar` (and `_int`) counts solutions to $x^2 = a$ via the
   quadratic character, `genDiophantineCharSum` defines the exponential-type character
   sum $R(\varepsilon)$, and `genDiophantineSolCount_eq_pow_add_sum` proves
   $\mathrm{Card}(D) = q^m + \sum_{\varepsilon \ne 0} R(\varepsilon)$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_18550`:

- `subsetFamily`, `subsetFamily_def`, `mem_subsetFamily_iff`, `card_subsetFamily`
- `vecSupport`, `vecSupport_def`, `mem_vecSupport_iff`, `mem_vecSupport_iff_eq_one`,
  `vecSupport_zero`, `hammingWt`, `hammingWt_def`, `hammingWt_zero`,
  `hammingWt_eq_zero_iff`, `hammingWt_eq_one_iff`, `one_lt_hammingWt_iff`,
  `hammingWt_eq_one_or_one_lt_of_ne_zero`
- `genDiophantineSolSet`, `genDiophantineSolCount`, `ncard_genDiophantineSolSet`,
  `genDiophantineConfSet`, `genDiophantineStrictSolSet`,
  `genDiophantineStrictSolCount`, `ncard_genDiophantineStrictSolSet`,
  `natCard_genDiophantineConfSet`
- `natCard_solSet_fiber_le`, `natCard_solSet_fiber_eq_two_pow`,
  `card_filter_exists_eval_prod_eq_zero_le`, `natCard_exists_eval_prod_eq_zero_le`,
  `card_filter_not_injective_le`,
  `abs_genDiophantineTupleCount_sub_strictSolCount_div_le`,
  `abs_genDiophantineSolCount_sub_strictSolCount_le`,
  `abs_genDiophantineTupleCount_sub_mainTerm_le`
- `card_sq_eq_one_add_quadraticChar_int`, `card_sq_eq_one_add_quadraticChar`,
  `genDiophantineCharSum`, `genDiophantineCharSum_zero`,
  `genDiophantineCharSum_eq_sum_prod_vecSupport`,
  `genDiophantineSolCount_eq_sum_prod_one_add_quadraticChar`,
  `genDiophantineSolCount_eq_pow_add_sum`

## Source correspondence

`A_Generalization_of_Diophantine_Tuples.tex`:
- Section 1, Notation (lines 118–127): `subsetFamily`, `card_subsetFamily`,
  `vecSupport`, `hammingWt`, `hammingWt_eq_zero_iff`, `hammingWt_eq_one_iff`,
  `one_lt_hammingWt_iff`.
- Section 3, Eq. (3.1) and solution/configuration spaces $D$, $\pi$, $\mathrm{Conf}_m(F)$,
  $D^*$ (lines 157–199): `genDiophantineSolSet`, `genDiophantineSolCount`,
  `genDiophantineConfSet`, `genDiophantineStrictSolSet`,
  `genDiophantineStrictSolCount`, `natCard_genDiophantineConfSet`,
  `natCard_solSet_fiber_le`, `natCard_solSet_fiber_eq_two_pow`,
  `card_filter_exists_eval_prod_eq_zero_le`,
  `natCard_exists_eval_prod_eq_zero_le`, `card_filter_not_injective_le`,
  `abs_genDiophantineTupleCount_sub_strictSolCount_div_le`,
  `abs_genDiophantineSolCount_sub_strictSolCount_le`,
  `abs_genDiophantineTupleCount_sub_mainTerm_le`.
- Section 3, Eqs. (3.3) and (3.4) (lines 210–226):
  `card_sq_eq_one_add_quadraticChar_int`, `card_sq_eq_one_add_quadraticChar`,
  `genDiophantineCharSum`, `genDiophantineCharSum_zero`,
  `genDiophantineCharSum_eq_sum_prod_vecSupport`,
  `genDiophantineSolCount_eq_sum_prod_one_add_quadraticChar`,
  `genDiophantineSolCount_eq_pow_add_sum`.

## Formalization notes

- Section 3, line 198: the source writes
  $\mathrm{Card}(\mathbb{F}_q^m \setminus \mathrm{Conf}_m(\mathbb{F}_q)) = O(q^{m - 1})$ after
  defining $\mathrm{Conf}_m(\mathbb{F}_q) \subseteq \pi(D)$ on lines 178–180; because
  $\mathrm{Conf}_m(\mathbb{F}_q)$ has density $2^{-\binom{m}{d}}$, its complement in $F^m$ has
  size $\Theta(|F|^m)$ (disproved in `MainAsymptotic.lean` by
  `not_exists_const_card_compl_genDiophantineConfSet_le`). The intended $O(|F|^{m - 1})$ bound
  applies to the non-injective diagonal (`card_filter_not_injective_le`), yielding
  `abs_genDiophantineSolCount_sub_strictSolCount_le`.
-/

public section

namespace Papers.arxiv_2508_18550

open Polynomial

/-! ### 1. Subset family $\binom{[m]}{d}$ and Boolean vector support / Hamming weight -/

section SubsetFamily

/-- The family $\binom{[m]}{d}$ of all $d$-element subsets of $\mathrm{Fin}\, m$. -/
def subsetFamily (m d : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard d

/-- Definitional equality for `subsetFamily`. -/
theorem subsetFamily_def (m d : ℕ) :
    subsetFamily m d = (Finset.univ : Finset (Fin m)).powersetCard d := by rfl

/-- Membership in `subsetFamily m d` is equivalent to having cardinality `d`. -/
@[simp, grind =]
theorem mem_subsetFamily_iff {m d : ℕ} {A : Finset (Fin m)} :
    A ∈ subsetFamily m d ↔ A.card = d := by simp [subsetFamily_def]

/-- The cardinality of `subsetFamily m d` is $\binom{m}{d}$. -/
@[simp]
theorem card_subsetFamily (m d : ℕ) : (subsetFamily m d).card = m.choose d := by
  simp [subsetFamily_def]

end SubsetFamily

section BooleanVec

variable {ι : Type*} [Fintype ι]

/-- Support $\mathrm{supp}(\varepsilon) = \{i \in \iota \mid \varepsilon_i \ne 0\}$ of a Boolean
exponent vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$. -/
def vecSupport (ε : ι → Fin 2) : Finset ι :=
  Finset.univ.filter (fun i ↦ ε i ≠ 0)

/-- Definitional equality for `vecSupport`. -/
theorem vecSupport_def (ε : ι → Fin 2) :
    vecSupport ε = Finset.univ.filter (fun i ↦ ε i ≠ 0) := by rfl

/-- Membership in `vecSupport ε` is equivalent to `ε i ≠ 0`. -/
@[simp, grind =]
theorem mem_vecSupport_iff {ε : ι → Fin 2} {i : ι} :
    i ∈ vecSupport ε ↔ ε i ≠ 0 := by simp [vecSupport_def]

/-- For $\varepsilon : \iota \to \mathrm{Fin}\, 2$, membership $i \in \mathrm{supp}(\varepsilon)$
is equivalent to $\varepsilon_i = 1$. -/
theorem mem_vecSupport_iff_eq_one {ε : ι → Fin 2} {i : ι} :
    i ∈ vecSupport ε ↔ ε i = 1 := by
  rw [mem_vecSupport_iff]
  rcases ε i with ⟨_ | _ | n, hn⟩ <;> [simp; simp; omega]

/-- The support of the zero vector `0 : ι → Fin 2` is empty. -/
@[simp]
theorem vecSupport_zero : vecSupport (0 : ι → Fin 2) = ∅ := by simp [vecSupport_def]

/-- Hamming weight $\mathrm{wt}(\varepsilon) = |\mathrm{supp}(\varepsilon)|$ of a Boolean exponent
vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$. -/
def hammingWt (ε : ι → Fin 2) : ℕ :=
  (vecSupport ε).card

/-- Definitional equality for `hammingWt`. -/
theorem hammingWt_def (ε : ι → Fin 2) : hammingWt ε = (vecSupport ε).card := by rfl

/-- The Hamming weight of the zero vector `0 : ι → Fin 2` is `0`. -/
@[simp]
theorem hammingWt_zero : hammingWt (0 : ι → Fin 2) = 0 := by simp [hammingWt_def]

/-- A Boolean vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$ has Hamming weight $0$ if and only
if $\varepsilon = 0$. -/
theorem hammingWt_eq_zero_iff {ε : ι → Fin 2} : hammingWt ε = 0 ↔ ε = 0 := by
  rw [hammingWt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [funext_iff]

/-- A Boolean vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$ has Hamming weight $1$ if and only
if there is a unique coordinate $i \in \iota$ with $\varepsilon_i = 1$. -/
theorem hammingWt_eq_one_iff {ε : ι → Fin 2} : hammingWt ε = 1 ↔ ∃! i, ε i = 1 := by
  rw [hammingWt_def, Finset.card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, mem_vecSupport_iff_eq_one.mp (by rw [hi]; exact Finset.mem_singleton_self i),
      fun j hj ↦ ?_⟩
    have hj_mem : j ∈ vecSupport ε := mem_vecSupport_iff_eq_one.mpr hj
    rwa [hi, Finset.mem_singleton] at hj_mem
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.ext fun j ↦ ?_⟩
    rw [mem_vecSupport_iff_eq_one, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hji ↦ hji ▸ hi⟩

/-- A Boolean vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$ satisfies
$1 < \mathrm{wt}(\varepsilon)$ if and only if at least two distinct coordinates equal $1$. -/
theorem one_lt_hammingWt_iff {ε : ι → Fin 2} :
    1 < hammingWt ε ↔ ∃ i j, i ≠ j ∧ ε i = 1 ∧ ε j = 1 := by
  rw [hammingWt_def, Finset.one_lt_card_iff]
  refine ⟨fun ⟨i, j, hi, hj, hij⟩ ↦
    ⟨i, j, hij, mem_vecSupport_iff_eq_one.mp hi, mem_vecSupport_iff_eq_one.mp hj⟩,
    fun ⟨i, j, hij, hi, hj⟩ ↦
      ⟨i, j, mem_vecSupport_iff_eq_one.mpr hi, mem_vecSupport_iff_eq_one.mpr hj, hij⟩⟩

/-- Every nonzero Boolean vector $\varepsilon : \iota \to \mathrm{Fin}\, 2$ satisfies either
$\mathrm{wt}(\varepsilon) = 1$ or $1 < \mathrm{wt}(\varepsilon)$. -/
theorem hammingWt_eq_one_or_one_lt_of_ne_zero {ε : ι → Fin 2} (hε : ε ≠ 0) :
    hammingWt ε = 1 ∨ 1 < hammingWt ε := by
  have h0 : hammingWt ε ≠ 0 := mt hammingWt_eq_zero_iff.mp hε
  omega

end BooleanVec

/-! ### 2. Quadratic character square-root counting over finite fields -/

section QuadraticCharCount

/-- Over a finite field `F` of characteristic `≠ 2`, the number of solutions `x : F` to `x ^ 2 = a`
equals `1 + quadraticChar F a` in `ℤ`. -/
theorem card_sq_eq_one_add_quadraticChar_int {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a : F) :
    ((Finset.univ.filter fun x : F ↦ x ^ 2 = a).card : ℤ) = 1 + quadraticChar F a := by
  have h := quadraticChar_card_sqrts hchar a
  have hset : {x : F | x ^ 2 = a}.toFinset = Finset.univ.filter (fun x : F ↦ x ^ 2 = a) := by
    ext x
    simp
  rw [hset] at h
  linarith

/-- Over a finite field `F` of characteristic `≠ 2`, the number of solutions `x : F` to `x ^ 2 = a`
equals `1 + (quadraticChar F a : ℝ)` in `ℝ`. -/
theorem card_sq_eq_one_add_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a : F) :
    ((Finset.univ.filter fun x : F ↦ x ^ 2 = a).card : ℝ) = 1 + (quadraticChar F a : ℝ) := by
  exact_mod_cast card_sq_eq_one_add_quadraticChar_int hchar a

end QuadraticCharCount

/-! ### 3. Solution variety $D$, configuration set $\mathrm{Conf}_m(F)$, and conversion bounds -/

section SolDefs

/-- Solution set $D \subseteq F^m \times F^{\binom{[m]}{d}}$ of the algebraic system
$f\bigl(\prod_{i \in A} a_i\bigr) = b_A^2$ for all $A \in \binom{[m]}{d}$. -/
def genDiophantineSolSet (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) :
    Set ((Fin m → F) × (subsetFamily m d → F)) :=
  {p | ∀ A : subsetFamily m d, f.eval (∏ i ∈ A.1, p.1 i) = (p.2 A) ^ 2}

/-- Definitional equality for `genDiophantineSolSet`. -/
theorem genDiophantineSolSet_def (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) :
    genDiophantineSolSet F d m f =
      {p | ∀ A : subsetFamily m d, f.eval (∏ i ∈ A.1, p.1 i) = (p.2 A) ^ 2} := by rfl

/-- Membership characterization for `genDiophantineSolSet`. -/
@[simp, grind =]
theorem mem_genDiophantineSolSet_iff {F : Type*} [CommSemiring F] {d m : ℕ} {f : F[X]}
    {p : (Fin m → F) × (subsetFamily m d → F)} :
    p ∈ genDiophantineSolSet F d m f ↔
      ∀ A : subsetFamily m d, f.eval (∏ i ∈ A.1, p.1 i) = (p.2 A) ^ 2 := by rfl

/-- Total solution count $\mathrm{Card}(D)$ of `genDiophantineSolSet` over a finite
commutative semiring $F$. -/
noncomputable def genDiophantineSolCount (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) : ℕ := by
  classical exact Fintype.card (genDiophantineSolSet F d m f)

/-- `Nat.card` of `genDiophantineSolSet` equals `genDiophantineSolCount`. -/
theorem natCard_genDiophantineSolSet (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    Nat.card (genDiophantineSolSet F d m f) = genDiophantineSolCount F d m f := by
  classical unfold genDiophantineSolCount; rw [Nat.card_eq_fintype_card]

/-- `Set.ncard` of `genDiophantineSolSet` equals `genDiophantineSolCount`. -/
@[simp]
theorem ncard_genDiophantineSolSet (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    (genDiophantineSolSet F d m f).ncard = genDiophantineSolCount F d m f := by
  rw [← Nat.card_coe_set_eq, natCard_genDiophantineSolSet]

/-- Definitional characterization of `genDiophantineSolCount` via `Nat.card`. -/
theorem genDiophantineSolCount_def (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    genDiophantineSolCount F d m f = Nat.card (genDiophantineSolSet F d m f) :=
  (natCard_genDiophantineSolSet F d m f).symm

/-- Configuration set $\mathrm{Conf}_m(F) \subseteq F^m$ consisting of injective $m$-tuples in the
projection $\pi(D)$ of `genDiophantineSolSet`. -/
def genDiophantineConfSet (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) : Set (Fin m → F) :=
  {a : Fin m → F | Function.Injective a ∧ a ∈ Prod.fst '' genDiophantineSolSet F d m f}

/-- Definitional equality for `genDiophantineConfSet`. -/
theorem genDiophantineConfSet_def (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) :
    genDiophantineConfSet F d m f =
      {a : Fin m → F | Function.Injective a ∧ a ∈ Prod.fst '' genDiophantineSolSet F d m f} := by
  rfl

/-- Membership characterization for `genDiophantineConfSet`. -/
@[simp, grind =]
theorem mem_genDiophantineConfSet_iff {F : Type*} [CommSemiring F] {d m : ℕ} {f : F[X]}
    {a : Fin m → F} :
    a ∈ genDiophantineConfSet F d m f ↔
      Function.Injective a ∧ a ∈ Prod.fst '' genDiophantineSolSet F d m f := by rfl

/-- An $m$-tuple $a : \mathrm{Fin}\, m \to F$ lies in the projection $\pi(D)$ if and only if
$f\bigl(\prod_{i \in A} a_i\bigr)$ is a square in $F$ for every $A \in \binom{[m]}{d}$. -/
theorem mem_image_fst_genDiophantineSolSet_iff {F : Type*} [CommSemiring F] {d m : ℕ} {f : F[X]}
    {a : Fin m → F} :
    a ∈ Prod.fst '' genDiophantineSolSet F d m f ↔
      ∀ A : subsetFamily m d, IsSquare (f.eval (∏ i ∈ A.1, a i)) := by
  refine ⟨fun ⟨⟨_, b⟩, hb, rfl⟩ A ↦ ⟨b A, by rw [← sq, ← hb A]⟩, fun hsq ↦ ?_⟩
  choose b hb using hsq
  exact ⟨(a, b), fun A ↦ by rw [sq, ← hb A], rfl⟩

/-- Strict solution set $D^* = \pi^{-1}(\mathrm{Conf}_m(F)) \subseteq D$ consisting of solutions
$(a, b) \in D$ whose coordinate tuple $a : \mathrm{Fin}\, m \to F$ is injective. -/
def genDiophantineStrictSolSet (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) :
    Set ((Fin m → F) × (subsetFamily m d → F)) :=
  {p ∈ genDiophantineSolSet F d m f | Function.Injective p.1}

/-- Definitional equality for `genDiophantineStrictSolSet`. -/
theorem genDiophantineStrictSolSet_def (F : Type*) [CommSemiring F] (d m : ℕ) (f : F[X]) :
    genDiophantineStrictSolSet F d m f =
      {p ∈ genDiophantineSolSet F d m f | Function.Injective p.1} := by rfl

/-- Membership characterization for `genDiophantineStrictSolSet`. -/
@[simp, grind =]
theorem mem_genDiophantineStrictSolSet_iff {F : Type*} [CommSemiring F] {d m : ℕ} {f : F[X]}
    {p : (Fin m → F) × (subsetFamily m d → F)} :
    p ∈ genDiophantineStrictSolSet F d m f ↔
      p ∈ genDiophantineSolSet F d m f ∧ Function.Injective p.1 := by rfl

/-- Identification of $D^*$ with the preimage $\{p \in D \mid p.1 \in \mathrm{Conf}_m(F)\}$. -/
theorem genDiophantineStrictSolSet_eq_preimage_confSet (F : Type*) [CommSemiring F] (d m : ℕ)
    (f : F[X]) :
    genDiophantineStrictSolSet F d m f =
      {p ∈ genDiophantineSolSet F d m f | p.1 ∈ genDiophantineConfSet F d m f} := by
  ext p
  simp only [mem_genDiophantineStrictSolSet_iff, Set.mem_ofPred_eq, mem_genDiophantineConfSet_iff]
  exact ⟨fun ⟨hp, hinj⟩ ↦ ⟨hp, hinj, ⟨p, hp, rfl⟩⟩, fun ⟨hp, hinj, _⟩ ↦ ⟨hp, hinj⟩⟩

/-- Strict solution count $\mathrm{Card}(D^*)$ of `genDiophantineStrictSolSet` over a
finite commutative semiring $F$. -/
noncomputable def genDiophantineStrictSolCount (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) : ℕ := by
  classical exact Fintype.card (genDiophantineStrictSolSet F d m f)

/-- `Nat.card` of `genDiophantineStrictSolSet` equals `genDiophantineStrictSolCount`. -/
theorem natCard_genDiophantineStrictSolSet (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    Nat.card (genDiophantineStrictSolSet F d m f) = genDiophantineStrictSolCount F d m f := by
  classical unfold genDiophantineStrictSolCount; rw [Nat.card_eq_fintype_card]

/-- `Set.ncard` of `genDiophantineStrictSolSet` equals `genDiophantineStrictSolCount`. -/
@[simp]
theorem ncard_genDiophantineStrictSolSet (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    (genDiophantineStrictSolSet F d m f).ncard = genDiophantineStrictSolCount F d m f := by
  rw [← Nat.card_coe_set_eq, natCard_genDiophantineStrictSolSet]

/-- Definitional characterization of `genDiophantineStrictSolCount` via `Nat.card`. -/
theorem genDiophantineStrictSolCount_def (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    genDiophantineStrictSolCount F d m f = Nat.card (genDiophantineStrictSolSet F d m f) :=
  (natCard_genDiophantineStrictSolSet F d m f).symm

end SolDefs

/-! ### 4. Configuration quotient, fiber counts, and explicit conversion estimates -/

section ConversionBounds

private lemma isGenDiophantineSet_image_univ_iff {F : Type*} [CommSemiring F] [DecidableEq F]
    {d m : ℕ} {f : F[X]} {a : Fin m → F} (ha : Function.Injective a) :
    IsGenDiophantineSet d f (Finset.univ.image a) ↔
      ∀ A : subsetFamily m d, IsSquare (f.eval (∏ i ∈ A.1, a i)) := by
  rw [isGenDiophantineSet_iff]
  refine ⟨fun h A ↦ ?_, fun h B hB ↦ ?_⟩
  · have hmem : A.1.image a ∈ (Finset.univ.image a).powersetCard d := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.image_subset_image (Finset.subset_univ _),
        (Finset.card_image_of_injective _ ha).trans (mem_subsetFamily_iff.mp A.2)⟩
    have hprod : ∏ x ∈ A.1.image a, x = ∏ i ∈ A.1, a i :=
      Finset.prod_image (fun i _ j _ hij ↦ ha hij)
    simpa [hprod] using h (A.1.image a) hmem
  · obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
    let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ a i ∈ B)
    have hA_img : A.image a = B := by
      ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hB_sub hx); exact ⟨i, hx, rfl⟩
    have hA_card : A.card = d := by rw [← Finset.card_image_of_injective A ha, hA_img, hB_card]
    rw [← hA_img, Finset.prod_image (fun i _ j _ hij ↦ ha hij)]
    exact h ⟨A, mem_subsetFamily_iff.mpr hA_card⟩

private lemma natCard_set_eq_finset_card {α : Type*} (T : Set α) (S : Finset α)
    (h : ∀ x, x ∈ T ↔ x ∈ S) : Nat.card T = S.card := by
  let inst : Fintype T := Fintype.ofFinset S fun x ↦ (h x).symm
  rw [@Nat.card_eq_fintype_card T inst]
  exact Fintype.card_ofFinset S fun x ↦ (h x).symm

private lemma card_eq_sum_card_fiberwise_aux {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {g : α → β} (hg : ∀ x ∈ s, g x ∈ t) :
    s.card = ∑ y ∈ t, (s.filter fun x ↦ g x = y).card := by
  classical
  have hbi : t.biUnion (fun y ↦ s.filter fun x ↦ g x = y) = s := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨g x, hg x hx, hx, rfl⟩⟩
  conv_lhs => rw [← hbi]
  exact Finset.card_biUnion fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

private lemma card_injective_image_eq_factorial {F : Type*} [Fintype F] [DecidableEq F]
    {m : ℕ} {S : Finset F} (hS : S.card = m) :
    (Finset.univ.filter fun a : Fin m → F ↦
        Function.Injective a ∧ Finset.univ.image a = S).card = m.factorial := by
  have hcard_eq : Fintype.card (Fin m) = Fintype.card S := by simp [hS]
  let e₀ : Fin m ≃ S := Fintype.equivOfCardEq hcard_eq
  have hm_eq : m.factorial = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hm_eq]; symm
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ fun i ↦ (e₀ (σ i)).1)
    (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ h12 ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subtype.val_injective.comp (e₀.injective.comp σ.injective), ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ (σ i)).2, fun hx ↦ ⟨σ.symm (e₀.symm ⟨x, hx⟩), by simp⟩⟩
  · exact Equiv.ext fun i ↦ e₀.injective (Subtype.ext (congrFun h12 i))
  · obtain ⟨-, ha_inj, ha_img⟩ := Finset.mem_filter.mp ha
    let g : Fin m → S := fun i ↦ ⟨a i, ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun i j hij ↦ ha_inj (congrArg Subtype.val hij), hcard_eq⟩
    refine ⟨(Equiv.ofBijective g hg_bij).trans e₀.symm, Finset.mem_univ _, ?_⟩
    ext i; simp [g]

/-- Exact $m!$-to-$1$ quotient identity
$\mathrm{Card}(\mathrm{Conf}_m(F)) = m! \, N_f^{\binom{[m]}{d}}(F)$ over any finite commutative
semiring $F$. -/
theorem natCard_genDiophantineConfSet (F : Type*) [CommSemiring F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    Nat.card (genDiophantineConfSet F d m f) =
      m.factorial * genDiophantineTupleCount F d m f := by
  classical
  let C : Finset (Fin m → F) := Finset.univ.filter fun a : Fin m → F ↦
    Function.Injective a ∧ ∀ A : subsetFamily m d, IsSquare (f.eval (∏ i ∈ A.1, a i))
  have hC_card : Nat.card (genDiophantineConfSet F d m f) = C.card :=
    natCard_set_eq_finset_card _ C fun a ↦ by
      rw [Finset.mem_filter, mem_genDiophantineConfSet_iff, mem_image_fst_genDiophantineSolSet_iff]
      simp
  rw [hC_card, genDiophantineTupleCount_def]
  have hmaps : ∀ a ∈ C, Finset.univ.image a ∈ genDiophantineTupleFinset F d m f := fun a ha ↦ by
    obtain ⟨-, ha_inj, ha_sq⟩ := Finset.mem_filter.mp ha
    rw [mem_genDiophantineTupleFinset_iff, isGenDiophantineTuple_iff]
    exact ⟨(Finset.card_image_of_injective _ ha_inj).trans (Finset.card_fin m),
      (isGenDiophantineSet_image_univ_iff ha_inj).mpr ha_sq⟩
  rw [card_eq_sum_card_fiberwise_aux hmaps]
  have hsum : ∑ S ∈ genDiophantineTupleFinset F d m f,
      (C.filter fun a ↦ Finset.univ.image a = S).card =
      ∑ _S ∈ genDiophantineTupleFinset F d m f, m.factorial := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hS_card, hS_set⟩ := isGenDiophantineTuple_iff.mp
      (mem_genDiophantineTupleFinset_iff.mp hS)
    have hfib_eq : C.filter (fun a ↦ Finset.univ.image a = S) =
        Finset.univ.filter (fun a : Fin m → F ↦
          Function.Injective a ∧ Finset.univ.image a = S) := by
      ext a; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hinj, _⟩, himg⟩ ↦ ⟨hinj, himg⟩, fun ⟨hinj, himg⟩ ↦
        ⟨⟨hinj, (isGenDiophantineSet_image_univ_iff hinj).mp (himg ▸ hS_set)⟩, himg⟩⟩
    rw [hfib_eq, card_injective_image_eq_factorial hS_card]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_filter_sq_eq_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : F) :
    (Finset.univ.filter fun x : F ↦ x ^ 2 = u).card ≤ 2 := by
  have hp_ne : (X ^ 2 - C u : F[X]) ≠ 0 := fun h0 ↦ by
    have hd := congrArg natDegree h0; rw [natDegree_X_pow_sub_C, natDegree_zero] at hd; omega
  have hsub : (Finset.univ.filter fun x : F ↦ x ^ 2 = u) ⊆ (X ^ 2 - C u : F[X]).roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr
      ((mem_roots hp_ne).mpr (by simp [(Finset.mem_filter.mp hx).2]))
  calc
    (Finset.univ.filter fun x : F ↦ x ^ 2 = u).card
      ≤ (X ^ 2 - C u : F[X]).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (X ^ 2 - C u : F[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ 2 - C u : F[X]).natDegree := card_roots' _
    _ = 2 := by rw [natDegree_X_pow_sub_C]

private lemma solFiber_card_eq_prod {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (d m : ℕ) (f : F[X]) (a : Fin m → F) :
    Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} =
      ∏ A : subsetFamily m d,
        (Finset.univ.filter fun x : F ↦ x ^ 2 = f.eval (∏ i ∈ A.1, a i)).card := by
  let S_pi : Finset (subsetFamily m d → F) :=
    Fintype.piFinset fun A : subsetFamily m d ↦
      Finset.univ.filter fun x : F ↦ x ^ 2 = f.eval (∏ i ∈ A.1, a i)
  have hequiv : ({p ∈ genDiophantineSolSet F d m f | p.1 = a} :
      Set ((Fin m → F) × (subsetFamily m d → F))) ≃ S_pi :=
    { toFun := fun ⟨p, hp, hpa⟩ ↦ ⟨p.2, Fintype.mem_piFinset.mpr fun A ↦ by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hpa ▸ hp A).symm⟩⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨(a, b), fun A ↦ by
        have hA := Fintype.mem_piFinset.mp hb A; rw [Finset.mem_filter] at hA
        exact hA.2.symm, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _, hpa⟩ ↦ by subst hpa; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]

/-- For every $m$-tuple $a : \mathrm{Fin}\, m \to F$ over a finite field $F$, the $\pi$-fiber of
`genDiophantineSolSet` over $a$ has cardinality at most $2^{\binom{m}{d}}$. -/
theorem natCard_solSet_fiber_le {F : Type*} [Field F] [Finite F]
    (d m : ℕ) (f : F[X]) (a : Fin m → F) :
    Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} ≤ 2 ^ (m.choose d) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [solFiber_card_eq_prod]
  refine (Finset.prod_le_prod fun _ _ ↦ card_filter_sq_eq_le_two _).trans ?_
  simp

/-- Over a finite field $F$ of characteristic $\ne 2$, if $a \in \pi(D)$ satisfies
$f\bigl(\prod_{i \in A} a_i\bigr) \ne 0$ for all $A \in \binom{[m]}{d}$, then the $\pi$-fiber of
`genDiophantineSolSet` over $a$ has cardinality exactly $2^{\binom{m}{d}}$. -/
theorem natCard_solSet_fiber_eq_two_pow {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {d m : ℕ} {f : F[X]} {a : Fin m → F}
    (ha : a ∈ Prod.fst '' genDiophantineSolSet F d m f)
    (hne : ∀ A : subsetFamily m d, f.eval (∏ i ∈ A.1, a i) ≠ 0) :
    Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} = 2 ^ (m.choose d) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [mem_image_fst_genDiophantineSolSet_iff] at ha
  rw [solFiber_card_eq_prod]
  have hfac : ∀ A : subsetFamily m d,
      (Finset.univ.filter fun x : F ↦ x ^ 2 = f.eval (∏ i ∈ A.1, a i)).card = 2 := fun A ↦ by
    have hint := card_sq_eq_one_add_quadraticChar_int hchar (f.eval (∏ i ∈ A.1, a i))
    rw [(quadraticChar_one_iff_isSquare (hne A)).mpr (ha A)] at hint; omega
  simp [hfac]

private lemma card_filter_coord_eq_pow_sub_one {F : Type*} [Fintype F] [DecidableEq F]
    {m : ℕ} (i₀ : Fin m) (φ : ({j : Fin m // j ≠ i₀} → F) → F) :
    (Finset.univ.filter fun a : Fin m → F ↦ a i₀ = φ (fun j ↦ a j.1)).card =
      (Fintype.card F) ^ (m - 1) := by
  have hcard_compl : Fintype.card {j : Fin m // j ≠ i₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_pi : Fintype.card ({j : Fin m // j ≠ i₀} → F) = (Fintype.card F) ^ (m - 1) := by
    rw [Fintype.card_fun, hcard_compl]
  rw [← hcard_pi, ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun (g : {j : Fin m // j ≠ i₀} → F) _ ↦ fun j ↦ if h : j = i₀ then φ g else g ⟨j, h⟩)
    (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h12 ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp only [↓reduceDIte]; congr 1; ext ⟨j, hj⟩; simp [hj]
  · ext ⟨j, hj⟩; simpa [hj] using congrFun h12 j
  · rw [Finset.mem_filter] at ha
    refine ⟨fun j ↦ a j.1, Finset.mem_univ _, ?_⟩
    ext j; by_cases hj : j = i₀ <;> [(subst hj; simpa using ha.2.symm); simp [hj]]

private lemma card_filter_prod_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d m : ℕ} (hd : 1 ≤ d) {A : Finset (Fin m)} (hA : A.card = d) (r : F) :
    (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r).card ≤
      d * (Fintype.card F) ^ (m - 1) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  rcases eq_or_ne r 0 with rfl | hr
  · have hsub : (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = 0) ⊆
        A.biUnion (fun i ↦ Finset.univ.filter fun a : Fin m → F ↦ a i = 0) := by
      intro a ha
      rw [Finset.mem_filter, Finset.prod_eq_zero_iff] at ha
      obtain ⟨-, i, hiA, hai⟩ := ha
      exact Finset.mem_biUnion.mpr ⟨i, hiA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩
    calc
      (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = 0).card
        ≤ (A.biUnion fun i ↦ Finset.univ.filter fun a : Fin m → F ↦ a i = 0).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ A, (Finset.univ.filter fun a : Fin m → F ↦ a i = 0).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ A, (Fintype.card F) ^ (m - 1) :=
          Finset.sum_congr rfl fun i _ ↦ card_filter_coord_eq_pow_sub_one i (fun _ ↦ 0)
      _ = d * (Fintype.card F) ^ (m - 1) := by simp [hA]
  · let φ : ({j : Fin m // j ≠ i₀} → F) → F := fun g ↦
      r * (∏ j ∈ A.erase i₀, if h : j = i₀ then 1 else g ⟨j, h⟩)⁻¹
    have hsub : (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r) ⊆
        Finset.univ.filter (fun a : Fin m → F ↦ a i₀ = φ (fun j ↦ a j.1)) := fun a ha ↦ by
      rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have hmul : a i₀ * (∏ j ∈ A.erase i₀, a j) = r := by
        rw [Finset.mul_prod_erase A a hi₀]; exact ha.2
      have hP_ne : (∏ j ∈ A.erase i₀, a j) ≠ 0 := fun h0 ↦ hr (by rw [← hmul, h0, mul_zero])
      have hP_eq : (∏ j ∈ A.erase i₀, a j) =
          ∏ j ∈ A.erase i₀, if h : j = i₀ then 1 else a j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      calc
        a i₀ = a i₀ * (∏ j ∈ A.erase i₀, a j) * (∏ j ∈ A.erase i₀, a j)⁻¹ :=
            (mul_inv_cancel_right₀ hP_ne (a i₀)).symm
        _ = φ (fun j ↦ a j.1) := by rw [hmul, hP_eq]
    calc
      (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r).card
        ≤ (Finset.univ.filter fun a : Fin m → F ↦ a i₀ = φ (fun j ↦ a j.1)).card :=
          Finset.card_le_card hsub
      _ = 1 * (Fintype.card F) ^ (m - 1) := by rw [one_mul, card_filter_coord_eq_pow_sub_one]
      _ ≤ d * (Fintype.card F) ^ (m - 1) := Nat.mul_le_mul_right _ hd

/-- Zero-fiber hypersurface bound (`Finset` form): over a finite field $F$, for $1 \le d$ and any
nonzero polynomial $f \in F[X]$, the number of $m$-tuples $a \in F^m$ for which
$f\bigl(\prod_{i \in A} a_i\bigr) = 0$ for some $A \in \binom{[m]}{d}$ is at most
$\binom{m}{d} \, d \, (\deg f) \, |F|^{m - 1}$. -/
theorem card_filter_exists_eval_prod_eq_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {f : F[X]} (hf0 : f ≠ 0) :
    (Finset.univ.filter fun a : Fin m → F ↦
        ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0).card ≤
      m.choose d * d * f.natDegree * (Fintype.card F) ^ (m - 1) := by
  have hA_bound : ∀ A ∈ subsetFamily m d,
      (Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0).card ≤
        d * f.natDegree * (Fintype.card F) ^ (m - 1) := fun A hA ↦ by
    have hA_card : A.card = d := mem_subsetFamily_iff.mp hA
    have hsub : (Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0) ⊆
        f.roots.toFinset.biUnion
          (fun r ↦ Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r) := fun a ha ↦ by
      rw [Finset.mem_filter] at ha
      exact Finset.mem_biUnion.mpr ⟨∏ i ∈ A, a i,
        Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr ha.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      (Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0).card
        ≤ (f.roots.toFinset.biUnion
            fun r ↦ Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ f.roots.toFinset,
            (Finset.univ.filter fun a : Fin m → F ↦ (∏ i ∈ A, a i) = r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ f.roots.toFinset, (d * (Fintype.card F) ^ (m - 1)) :=
          Finset.sum_le_sum fun r _ ↦ card_filter_prod_eq_le hd hA_card r
      _ = f.roots.toFinset.card * (d * (Fintype.card F) ^ (m - 1)) := by simp
      _ ≤ f.natDegree * (d * (Fintype.card F) ^ (m - 1)) :=
          Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))
      _ = d * f.natDegree * (Fintype.card F) ^ (m - 1) := by ring
  have hunion : (Finset.univ.filter fun a : Fin m → F ↦
        ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0) ⊆
      (subsetFamily m d).biUnion
        (fun A ↦ Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0) :=
    fun a ha ↦ by
      obtain ⟨-, A, hA, ha0⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
  calc
    (Finset.univ.filter fun a : Fin m → F ↦
        ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0).card
      ≤ ((subsetFamily m d).biUnion
          fun A ↦ Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0).card :=
        Finset.card_le_card hunion
    _ ≤ ∑ A ∈ subsetFamily m d,
          (Finset.univ.filter fun a : Fin m → F ↦ f.eval (∏ i ∈ A, a i) = 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ subsetFamily m d, (d * f.natDegree * (Fintype.card F) ^ (m - 1)) :=
        Finset.sum_le_sum hA_bound
    _ = m.choose d * d * f.natDegree * (Fintype.card F) ^ (m - 1) := by simp [mul_assoc]

/-- Zero-fiber hypersurface bound (`Nat.card` form): over a finite field $F$, for $1 \le d$ and any
nonzero polynomial $f \in F[X]$, the subset of $a \in F^m$ with
$f\bigl(\prod_{i \in A} a_i\bigr) = 0$ for some $A \in \binom{[m]}{d}$ has `Nat.card` at most
$\binom{m}{d} \, d \, (\deg f) \, |F|^{m - 1}$. -/
theorem natCard_exists_eval_prod_eq_zero_le {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {f : F[X]} (hf0 : f ≠ 0) :
    Nat.card {a : Fin m → F |
        ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0} ≤
      m.choose d * d * f.natDegree * (Fintype.card F) ^ (m - 1) := by
  let _ : DecidableEq F := Classical.decEq F
  refine (le_of_eq (natCard_set_eq_finset_card _ _ fun a ↦ ?_)).trans
    (card_filter_exists_eval_prod_eq_zero_le hd m hf0)
  rw [Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨Finset.mem_univ a, h⟩, fun h ↦ h.2⟩

private lemma natCard_solSet_inter_fst_eq_sum {F : Type*} [CommSemiring F] [Finite F]
    (d m : ℕ) (f : F[X]) (S : Finset (Fin m → F)) :
    Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 ∈ S} =
      ∑ a ∈ S, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let D_S : Finset ((Fin m → F) × (subsetFamily m d → F)) :=
    Finset.univ.filter fun p ↦ p ∈ genDiophantineSolSet F d m f ∧ p.1 ∈ S
  have hD_card : Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 ∈ S} = D_S.card :=
    natCard_set_eq_finset_card _ D_S fun p ↦ by
      rw [Finset.mem_filter, Set.mem_ofPred_eq]; exact ⟨fun h ↦ ⟨Finset.mem_univ p, h⟩, fun h ↦ h.2⟩
  rw [hD_card, card_eq_sum_card_fiberwise_aux (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)]
  refine Finset.sum_congr rfl fun a ha ↦ (natCard_set_eq_finset_card _ _ fun p ↦ ?_).symm
  simp only [D_S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hp, hpa⟩ ↦ ⟨⟨hp, hpa ▸ ha⟩, hpa⟩, fun ⟨⟨hp, _⟩, hpa⟩ ↦ ⟨hp, hpa⟩⟩

/-- Quantitative conversion between the tuple count $N_f^{\binom{[m]}{d}}(F)$ and the strict
solution count $\mathrm{Card}(D^*)$:
$$\left|N_f^{\binom{[m]}{d}}(F) - \frac{\mathrm{Card}(D^*)}{m! \, 2^{\binom{m}{d}}}\right|
  \le \binom{m}{d} \, d \, (\deg f) \, |F|^{m - 1}.$$ -/
theorem abs_genDiophantineTupleCount_sub_strictSolCount_div_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {f : F[X]} (hf0 : f ≠ 0) :
    |(genDiophantineTupleCount F d m f : ℝ) -
        (genDiophantineStrictSolCount F d m f : ℝ) /
          ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
      ((m.choose d * d * f.natDegree : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  classical
  let Conf : Finset (Fin m → F) := Finset.univ.filter fun a ↦ a ∈ genDiophantineConfSet F d m f
  let Conf_zero : Finset (Fin m → F) :=
    Conf.filter fun a ↦ ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0
  let Conf_good : Finset (Fin m → F) :=
    Conf.filter fun a ↦ ¬ ∃ A ∈ subsetFamily m d, f.eval (∏ i ∈ A, a i) = 0
  have hConf_card : Conf.card = m.factorial * genDiophantineTupleCount F d m f := by
    rw [← natCard_genDiophantineConfSet F d m f]
    exact (natCard_set_eq_finset_card _ Conf fun a ↦ by simp [Conf]).symm
  have hConf_part : Conf.card = Conf_good.card + Conf_zero.card := by
    rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  have hDstar_eq : genDiophantineStrictSolCount F d m f =
      ∑ a ∈ Conf, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} := by
    have hset : genDiophantineStrictSolSet F d m f =
        {p ∈ genDiophantineSolSet F d m f | p.1 ∈ Conf} := by
      rw [genDiophantineStrictSolSet_eq_preimage_confSet]; ext p; simp [Conf]
    rw [genDiophantineStrictSolCount_def, hset, natCard_solSet_inter_fst_eq_sum]
  have hsum_split : (∑ a ∈ Conf, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) =
      (∑ a ∈ Conf_good, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) +
      (∑ a ∈ Conf_zero, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hsum_good : (∑ a ∈ Conf_good, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) =
      Conf_good.card * 2 ^ (m.choose d) := by
    have hcongr : ∀ a ∈ Conf_good,
        Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} = 2 ^ (m.choose d) := fun a ha ↦ by
      simp only [Conf_good, Conf, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_genDiophantineConfSet_iff, not_exists, not_and] at ha
      exact natCard_solSet_fiber_eq_two_pow hchar ha.1.2 (fun A ↦ ha.2 A.1 A.2)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hDstar_ge : Conf_good.card * 2 ^ (m.choose d) ≤ genDiophantineStrictSolCount F d m f := by
    rw [hDstar_eq, hsum_split, hsum_good]; exact Nat.le_add_right _ _
  have hDstar_le : genDiophantineStrictSolCount F d m f ≤ Conf.card * 2 ^ (m.choose d) := by
    rw [hDstar_eq, hsum_split, hsum_good, hConf_part, add_mul]
    refine Nat.add_le_add_left ?_ _
    refine (Finset.sum_le_sum fun a _ ↦ natCard_solSet_fiber_le d m f a).trans ?_
    simp
  have hZ_le : Conf_zero.card ≤ m.choose d * d * f.natDegree * (Fintype.card F) ^ (m - 1) := by
    refine (Finset.card_le_card fun a ha ↦ ?_).trans
      (card_filter_exists_eval_prod_eq_zero_le hd m hf0)
    simp only [Conf_zero, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
  set W : ℝ := (m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)
  have hm_fac_pos : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hW_pos : 0 < W := by positivity
  have hdiff_nonneg : 0 ≤ (genDiophantineTupleCount F d m f : ℝ) -
      (genDiophantineStrictSolCount F d m f : ℝ) / W := by
    rw [sub_nonneg, div_le_iff₀ hW_pos]; dsimp [W]
    exact_mod_cast hDstar_le.trans_eq (by rw [hConf_card]; ring)
  have hdiff_le : (genDiophantineTupleCount F d m f : ℝ) -
      (genDiophantineStrictSolCount F d m f : ℝ) / W ≤ (Conf_zero.card : ℝ) := by
    rw [sub_le_iff_le_add, add_comm, div_add' _ _ _ hW_pos.ne', le_div_iff₀ hW_pos]; dsimp [W]
    have hnat : genDiophantineTupleCount F d m f * (m.factorial * 2 ^ (m.choose d)) ≤
        genDiophantineStrictSolCount F d m f +
          Conf_zero.card * (m.factorial * 2 ^ (m.choose d)) := by
      calc
        genDiophantineTupleCount F d m f * (m.factorial * 2 ^ (m.choose d))
          = Conf.card * 2 ^ (m.choose d) := by rw [hConf_card]; ring
        _ ≤ genDiophantineStrictSolCount F d m f + Conf_zero.card * 2 ^ (m.choose d) := by
            rw [hConf_part, add_mul]; exact Nat.add_le_add_right hDstar_ge _
        _ ≤ genDiophantineStrictSolCount F d m f +
            Conf_zero.card * (m.factorial * 2 ^ (m.choose d)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _
              (le_mul_of_one_le_left (Nat.zero_le _) (Nat.factorial_pos m))) _
    exact_mod_cast hnat
  rw [abs_of_nonneg hdiff_nonneg]
  exact hdiff_le.trans (by exact_mod_cast hZ_le)

/-- Over any finite type `F`, at most $\binom{m}{2} |F|^{m - 1}$ tuples `a : Fin m → F` fail to be
injective. -/
theorem card_filter_not_injective_le {F : Type*} [Fintype F] [DecidableEq F] (m : ℕ) :
    (Finset.univ.filter fun a : Fin m → F ↦ ¬ Function.Injective a).card ≤
      m.choose 2 * (Fintype.card F) ^ (m - 1) := by
  have hsub : (Finset.univ.filter fun a : Fin m → F ↦ ¬ Function.Injective a) ⊆
      (subsetFamily m 2).biUnion (fun P ↦
        Finset.univ.filter fun a : Fin m → F ↦ ∀ i ∈ P, ∀ j ∈ P, a i = a j) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hex : ∃ i j : Fin m, i ≠ j ∧ a i = a j := by
      by_contra! hall
      exact ha.2 (fun i j hij ↦ by_contra fun hne ↦ hall i j hne hij)
    obtain ⟨i, j, hij, haij⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · rw [mem_subsetFamily_iff]
      exact Finset.card_pair hij
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun u hu v hv ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [haij]
  calc
    (Finset.univ.filter fun a : Fin m → F ↦ ¬ Function.Injective a).card
      ≤ ((subsetFamily m 2).biUnion fun P ↦
          Finset.univ.filter fun a : Fin m → F ↦ ∀ i ∈ P, ∀ j ∈ P, a i = a j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ P ∈ subsetFamily m 2,
          (Finset.univ.filter fun a : Fin m → F ↦ ∀ i ∈ P, ∀ j ∈ P, a i = a j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ subsetFamily m 2, (Fintype.card F) ^ (m - 1) := by
        refine Finset.sum_le_sum fun P hP ↦ ?_
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_subsetFamily_iff.mp hP)
        have hP_sub : (Finset.univ.filter fun a : Fin m → F ↦
              ∀ u ∈ ({i, j} : Finset (Fin m)), ∀ v ∈ ({i, j} : Finset (Fin m)), a u = a v) ⊆
            Finset.univ.filter (fun a : Fin m → F ↦
              a i = (fun (g : {k : Fin m // k ≠ i} → F) ↦ g ⟨j, hij.symm⟩) (fun k ↦ a k.1)) := by
          intro a ha
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨Finset.mem_univ _, ha.2 i (by simp) j (by simp)⟩
        exact (Finset.card_le_card hP_sub).trans
          (card_filter_coord_eq_pow_sub_one i (fun g ↦ g ⟨j, hij.symm⟩)).le
    _ = m.choose 2 * (Fintype.card F) ^ (m - 1) := by simp

/-- Non-injective diagonal complement bound: over any finite field $F$,
$$|\mathrm{Card}(D) - \mathrm{Card}(D^*)| \le 2^{\binom{m}{d}} \binom{m}{2} |F|^{m - 1}.$$ -/
theorem abs_genDiophantineSolCount_sub_strictSolCount_le {F : Type*} [Field F] [Fintype F]
    (d m : ℕ) (f : F[X]) :
    |(genDiophantineSolCount F d m f : ℝ) -
        (genDiophantineStrictSolCount F d m f : ℝ)| ≤
      ((2 ^ (m.choose d) * m.choose 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  classical
  let S_inj : Finset (Fin m → F) := Finset.univ.filter fun a : Fin m → F ↦ Function.Injective a
  let S_noninj : Finset (Fin m → F) :=
    Finset.univ.filter fun a : Fin m → F ↦ ¬ Function.Injective a
  have hD_eq : genDiophantineSolCount F d m f =
      (∑ a ∈ S_inj, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) +
      (∑ a ∈ S_noninj, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a}) := by
    have huniv : genDiophantineSolSet F d m f =
        {p ∈ genDiophantineSolSet F d m f | p.1 ∈ (Finset.univ : Finset (Fin m → F))} := by
      ext p; simp
    conv_lhs => rw [genDiophantineSolCount_def, huniv, natCard_solSet_inter_fst_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin m → F ↦ Function.Injective a)
      (fun a ↦ Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a})).symm
  have hDstar_eq : genDiophantineStrictSolCount F d m f =
      ∑ a ∈ S_inj, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a} := by
    have hset : genDiophantineStrictSolSet F d m f =
        {p ∈ genDiophantineSolSet F d m f | p.1 ∈ S_inj} := by ext p; simp [S_inj]
    rw [genDiophantineStrictSolCount_def, hset, natCard_solSet_inter_fst_eq_sum]
  have hsub_le : genDiophantineSolCount F d m f - genDiophantineStrictSolCount F d m f ≤
      2 ^ (m.choose d) * m.choose 2 * (Fintype.card F) ^ (m - 1) := by
    rw [hD_eq, hDstar_eq, Nat.add_sub_cancel_left]
    calc
      (∑ a ∈ S_noninj, Nat.card {p ∈ genDiophantineSolSet F d m f | p.1 = a})
        ≤ ∑ _a ∈ S_noninj, 2 ^ (m.choose d) :=
          Finset.sum_le_sum fun a _ ↦ natCard_solSet_fiber_le d m f a
      _ = 2 ^ (m.choose d) * S_noninj.card := by simp [mul_comm]
      _ ≤ 2 ^ (m.choose d) * (m.choose 2 * (Fintype.card F) ^ (m - 1)) :=
          Nat.mul_le_mul_left _ (card_filter_not_injective_le m)
      _ = 2 ^ (m.choose d) * m.choose 2 * (Fintype.card F) ^ (m - 1) := by ring
  have hge : genDiophantineStrictSolCount F d m f ≤ genDiophantineSolCount F d m f := by
    rw [hD_eq, hDstar_eq]; exact Nat.le_add_right _ _
  have hdiff_nonneg : 0 ≤ (genDiophantineSolCount F d m f : ℝ) -
      (genDiophantineStrictSolCount F d m f : ℝ) := sub_nonneg.mpr (by exact_mod_cast hge)
  rw [abs_of_nonneg hdiff_nonneg, ← Nat.cast_sub hge]
  exact_mod_cast hsub_le

/-- Combined Section 3 reduction of the tuple-counting error to $|\mathrm{Card}(D) - |F|^m|$:
$$\left|N_f^{\binom{[m]}{d}}(F) - \frac{|F|^m}{m! \, 2^{\binom{m}{d}}}\right|
  \le \frac{|\mathrm{Card}(D) - |F|^m|}{m! \, 2^{\binom{m}{d}}}
      + \left(\binom{m}{d} \, d \, \deg f + \binom{m}{2}\right) |F|^{m - 1}.$$ -/
theorem abs_genDiophantineTupleCount_sub_mainTerm_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {f : F[X]} (hf0 : f ≠ 0) :
    |(genDiophantineTupleCount F d m f : ℝ) -
        (Fintype.card F : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d))| ≤
      |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| /
        ((m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)) +
      ((m.choose d * d * f.natDegree + m.choose 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
  set W : ℝ := (m.factorial : ℝ) * (2 : ℝ) ^ (m.choose d)
  have hm_fac_ge : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hW_pos : 0 < W := by positivity
  have hsplit : (genDiophantineTupleCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m / W =
      ((genDiophantineTupleCount F d m f : ℝ) -
        (genDiophantineStrictSolCount F d m f : ℝ) / W) +
      (((genDiophantineStrictSolCount F d m f : ℝ) -
          (genDiophantineSolCount F d m f : ℝ)) / W +
        ((genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m) / W) := by ring
  have h1 := abs_genDiophantineTupleCount_sub_strictSolCount_div_le hchar hd m hf0
  have h2_raw := abs_genDiophantineSolCount_sub_strictSolCount_le (F := F) d m f
  have h2 : |((genDiophantineStrictSolCount F d m f : ℝ) -
        (genDiophantineSolCount F d m f : ℝ)) / W| ≤
      (m.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := by
    rw [abs_div, abs_of_pos hW_pos, abs_sub_comm, div_le_iff₀ hW_pos]
    calc
      |(genDiophantineSolCount F d m f : ℝ) - (genDiophantineStrictSolCount F d m f : ℝ)|
        ≤ ((2 ^ (m.choose d) * m.choose 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) := h2_raw
      _ = 1 * ((2 : ℝ) ^ (m.choose d) * (m.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (m - 1)) := by
          push_cast; ring
      _ ≤ (m.factorial : ℝ) *
            ((2 : ℝ) ^ (m.choose d) * (m.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_right hm_fac_ge (by positivity)
      _ = (m.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) * W := by dsimp [W]; ring
  have h3 : |((genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m) / W| =
      |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| / W := by
    rw [abs_div, abs_of_pos hW_pos]
  calc
    |(genDiophantineTupleCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m / W|
      ≤ |(genDiophantineTupleCount F d m f : ℝ) -
            (genDiophantineStrictSolCount F d m f : ℝ) / W| +
          (|((genDiophantineStrictSolCount F d m f : ℝ) -
              (genDiophantineSolCount F d m f : ℝ)) / W| +
            |((genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m) / W|) := by
        rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ((m.choose d * d * f.natDegree : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) +
          ((m.choose 2 : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) +
            |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| / W) :=
        add_le_add h1 (add_le_add h2 h3.le)
    _ = |(genDiophantineSolCount F d m f : ℝ) - (Fintype.card F : ℝ) ^ m| / W +
          ((m.choose d * d * f.natDegree + m.choose 2 : ℕ) : ℝ) *
            (Fintype.card F : ℝ) ^ (m - 1) := by push_cast; ring

end ConversionBounds

/-! ### 5. Quadratic character expansion of $\mathrm{Card}(D)$ (`R(ε)`) -/

section CharacterSumExpansion

/-- Quadratic character sum
$$R(\varepsilon) = \sum_{a \in F^m} \prod_{A \in \binom{[m]}{d}}
  \chi\bigl(f(\prod_{i \in A} a_i)\bigr)^{\varepsilon_A}$$
associated to an exponent vector $\varepsilon : \mathrm{subsetFamily}\, m\, d \to \mathrm{Fin}\, 2$.
-/
noncomputable def genDiophantineCharSum (F : Type*) [Field F] [Fintype F] {d m : ℕ} (f : F[X])
    (ε : subsetFamily m d → Fin 2) : ℝ := by
  classical
  exact ∑ a : Fin m → F, ∏ A : subsetFamily m d,
    ((quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ) ^ (ε A : ℕ))

/-- Definitional equality for `genDiophantineCharSum`. -/
theorem genDiophantineCharSum_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d m : ℕ}
    (f : F[X]) (ε : subsetFamily m d → Fin 2) :
    genDiophantineCharSum F f ε =
      ∑ a : Fin m → F, ∏ A : subsetFamily m d,
        ((quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ) ^ (ε A : ℕ)) := by
  unfold genDiophantineCharSum; congr!

/-- At the zero exponent vector $\varepsilon = 0$, $R(0) = |F|^m$. -/
@[simp]
theorem genDiophantineCharSum_zero (F : Type*) [Field F] [Fintype F] {d m : ℕ} (f : F[X]) :
    genDiophantineCharSum F f (0 : subsetFamily m d → Fin 2) =
      (Fintype.card F : ℝ) ^ m := by
  classical simp [genDiophantineCharSum_def]

/-- Restriction of the inner product in `genDiophantineCharSum` to the support
`vecSupport ε` of $\varepsilon$. -/
theorem genDiophantineCharSum_eq_sum_prod_vecSupport (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {d m : ℕ} (f : F[X]) (ε : subsetFamily m d → Fin 2) :
    genDiophantineCharSum F f ε =
      ∑ a : Fin m → F, ∏ A ∈ vecSupport ε,
        (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ) := by
  rw [genDiophantineCharSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_subset (Finset.subset_univ (vecSupport ε))]
  · refine Finset.prod_congr rfl fun A hA ↦ ?_
    simp [mem_vecSupport_iff_eq_one.mp hA]
  · intro A _ hA; rw [mem_vecSupport_iff, not_not] at hA; simp [hA]

/-- Product-of-$(1 + \chi)$ formula for $\mathrm{Card}(D)$ over a finite field $F$ of
characteristic $\ne 2$:
$$\mathrm{Card}(D) = \sum_{a \in F^m} \prod_{A \in \binom{[m]}{d}}
  \left(1 + \chi\bigl(f(\prod_{i \in A} a_i)\bigr)\right).$$ -/
theorem genDiophantineSolCount_eq_sum_prod_one_add_quadraticChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (d m : ℕ) (f : F[X]) :
    (genDiophantineSolCount F d m f : ℝ) =
      ∑ a : Fin m → F, ∏ A : subsetFamily m d,
        (1 + (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ)) := by
  have hD_nat : genDiophantineSolCount F d m f =
      ∑ a : Fin m → F, ∏ A : subsetFamily m d,
        (Finset.univ.filter fun x : F ↦ x ^ 2 = f.eval (∏ i ∈ A.1, a i)).card := by
    have huniv : genDiophantineSolSet F d m f =
        {p ∈ genDiophantineSolSet F d m f | p.1 ∈ (Finset.univ : Finset (Fin m → F))} := by
      ext p; simp
    rw [genDiophantineSolCount_def, huniv, natCard_solSet_inter_fst_eq_sum]
    exact Finset.sum_congr rfl fun a _ ↦ solFiber_card_eq_prod d m f a
  rw [hD_nat]; push_cast
  exact Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun A _ ↦
    card_sq_eq_one_add_quadraticChar hchar _

/-- Exact quadratic character expansion of $\mathrm{Card}(D)$ over a finite field $F$ of
characteristic $\ne 2$:
$$\mathrm{Card}(D) = |F|^m + \sum_{\varepsilon \in \{0, 1\}^{\binom{[m]}{d}},\, \varepsilon \ne 0}
  R(\varepsilon).$$ -/
theorem genDiophantineSolCount_eq_pow_add_sum {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (d m : ℕ) (f : F[X]) :
    (genDiophantineSolCount F d m f : ℝ) =
      (Fintype.card F : ℝ) ^ m +
        ∑ ε ∈ Finset.univ.filter (fun ε : subsetFamily m d → Fin 2 ↦ ε ≠ 0),
          genDiophantineCharSum F f ε := by
  classical
  rw [genDiophantineSolCount_eq_sum_prod_one_add_quadraticChar hchar]
  have hexpand : (∑ a : Fin m → F, ∏ A : subsetFamily m d,
        (1 + (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ))) =
      ∑ ε : subsetFamily m d → Fin 2, genDiophantineCharSum F f ε := by
    have hinner : ∀ a : Fin m → F, (∏ A : subsetFamily m d,
        (1 + (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ))) =
      ∑ ε : subsetFamily m d → Fin 2, ∏ A : subsetFamily m d,
        ((quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ) ^ (ε A : ℕ)) := fun a ↦ by
      simp_rw [show ∀ A : subsetFamily m d,
          (1 + (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ)) =
          ∑ b : Fin 2, ((quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ) ^ (b : ℕ))
        from fun _ ↦ by rw [Fin.sum_univ_two]; simp]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [hinner, genDiophantineCharSum_def]; exact Finset.sum_comm
  rw [hexpand]; conv_lhs => rw [show (Finset.univ : Finset (subsetFamily m d → Fin 2)) =
    insert 0 (Finset.univ.filter fun ε : subsetFamily m d → Fin 2 ↦ ε ≠ 0)
      by ext ε; simp [em]]
  rw [Finset.sum_insert (by simp), genDiophantineCharSum_zero]

end CharacterSumExpansion

end Papers.arxiv_2508_18550

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shohei Satake, "On cyclotomic
   nearly-doubly-regular tournaments", arXiv:2502.12090v2, https://arxiv.org/abs/2502.12090v2.
   Original paper copyright (c) 2025 Shohei Satake, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12090.Defs
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.GaussSum.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Character Sums, Quadratic Gauss Sums, and Canonical Spectrum of Cyclotomic Tournaments

This module formalizes the character-theoretic and spectral arguments from Section 3 of
Shohei Satake, *On cyclotomic nearly-doubly-regular tournaments* (`arXiv:2502.12090v2`):

1. **Character-sum norm identity for almost difference sets** (Lemma 11 `\label{lem:cha}`,
   `main.tex:239-247`):
   - `lem_cha`: for any $(n, k, \lambda)$-almost difference set $D$ in a finite abelian group $G$
     and any non-trivial additive character $\chi : \mathrm{AddChar}\ G\ \mathbb{C}$,
     $\bigl|\sum_{d \in D} \chi(d)\bigr|^2 = (k - \lambda - 1) - \sum_{s \in S_D} \chi(s)$.
2. **Quadratic cyclotomic cosets $C_0^{(2)}, C_1^{(2)}$ and quadratic Gauss sums**
   (`main.tex:303-320`):
   - Partition of $\mathbb{F}_q^\times$ into $C_0^{(2)}$ and $C_1^{(2)}$ of size $(q - 1) / 2$,
     characterization via `quadraticChar F`, closure under negation when $q \equiv 1 \pmod 4$,
     and coset multiplication action.
   - Equation (`\ref{eq:eigen2}`) and Equation (`\ref{eq:Gauss2}`) relating
     $\sum_{s \in C_0^{(2)}} \psi(a s)$ to the quadratic Gauss sum over $\mathbb{F}_q$.
3. **Fourier diagonalization and canonical characteristic polynomial of
   $\mathrm{Cay}(\mathbb{F}_q^+, D)$** (`main.tex:281-381`):
   - `cayleyEigenvalue`, `charpoly_adjMatrix_cayleyDigraph`, Equations (`\ref{eq:eigen1}`),
     (`\ref{eq:eigen3}`), (`\ref{eq:real1}`), (`\ref{eq:real2}`), (`\ref{eq:eigenfinal}`),
     `charpoly_adjMatrix_of_almostDifferenceSet_coset`, and
     `roots_charpoly_adjMatrix_of_almostDifferenceSet_coset`.
-/

public section

open Finset Function Matrix Polynomial
open scoped Matrix Pointwise

namespace Papers.arxiv_2502_12090

/-! ### 1. Character-Sum Identity for Almost Difference Sets (Lemma 11) -/

section CharacterLemma

variable {G : Type*} [AddCommGroup G]

/-- Every value of a complex additive character on an additive abelian group is non-zero. -/
theorem addChar_apply_ne_zero (χ : AddChar G ℂ) (x : G) : χ x ≠ 0 :=
  (χ.val_isUnit x).ne_zero

/-- Every value of a complex additive character on a finite additive abelian group has unit norm. -/
theorem norm_addChar_apply [Finite G] (χ : AddChar G ℂ) (x : G) : ‖χ x‖ = 1 := by
  have : Fintype G := Fintype.ofFinite G
  refine Complex.norm_eq_one_of_pow_eq_one ?_ (Fintype.card_ne_zero (α := G))
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- On a finite additive abelian group `G`, complex conjugation on `χ : AddChar G ℂ` acts by
`starRingEnd ℂ (χ x) = χ (-x)`. -/
theorem starRingEnd_addChar_apply [Finite G] (χ : AddChar G ℂ) (x : G) :
    starRingEnd ℂ (χ x) = χ (-x) := by
  apply mul_left_cancel₀ (addChar_apply_ne_zero χ x)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar_apply, one_pow, Complex.ofReal_one,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

variable [Fintype G] [DecidableEq G]

/-- Expanding `(‖∑ d ∈ D, χ d‖ : ℂ) ^ 2` in terms of `Finset.addDiffCount D D a`. -/
theorem norm_sum_addChar_sq (D : Finset G) (χ : AddChar G ℂ) :
    (‖∑ d ∈ D, χ d‖ : ℂ) ^ 2 = ∑ a : G, (Finset.addDiffCount D D a : ℂ) * χ a := by
  have hnorm : (‖∑ d ∈ D, χ d‖ : ℂ) ^ 2 =
      (∑ x ∈ D, χ x) * starRingEnd ℂ (∑ y ∈ D, χ y) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hnorm, map_sum]
  simp_rw [starRingEnd_addChar_apply, sum_mul_sum, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [← sum_product']
  have hfib := Finset.sum_fiberwise_of_maps_to (s := D ×ˢ D) (t := (univ : Finset G))
    (g := fun p : G × G ↦ p.1 - p.2) (fun _ _ ↦ mem_univ _) (f := fun p : G × G ↦ χ (p.1 - p.2))
  rw [← hfib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcongr :
      ∑ p ∈ (D ×ˢ D).filter (fun p : G × G ↦ p.1 - p.2 = a), χ (p.1 - p.2) =
        ∑ _p ∈ (D ×ˢ D).filter (fun p : G × G ↦ p.1 - p.2 = a), χ a := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(mem_filter.mp hp).2]
  rw [hcongr, sum_const, nsmul_eq_mul, Finset.addDiffCount_eq_card_filter_sub]

/-- **Lemma 11 (`\label{lem:cha}`, `main.tex:239-247`)**: for an $(n, k, \lambda)$-almost
difference set $D$ in a finite abelian group $G$ and any non-trivial character
$\chi : \mathrm{AddChar}\ G\ \mathbb{C}$,
$\bigl|\sum_{d \in D} \chi(d)\bigr|^2 = (k - \lambda - 1) - \sum_{s \in S_D} \chi(s)$. -/
theorem lem_cha {n k l : ℕ} {D : Finset G} (hD : IsAlmostDifferenceSet n k l D)
    {χ : AddChar G ℂ} (hχ : χ ≠ 1) :
    (‖∑ d ∈ D, χ d‖ : ℂ) ^ 2 =
      ((k : ℂ) - (l : ℂ) - 1) - ∑ s ∈ almostDiffBaseSet l D, χ s := by
  rw [norm_sum_addChar_sq]
  set U := (univ : Finset G).erase 0
  set S := almostDiffBaseSet l D
  have hSU : S ⊆ U := by
    dsimp only [S]
    rw [almostDiffBaseSet_def]
    exact filter_subset _ _
  have hsum0 : ∑ a : G, χ a = 0 := AddChar.sum_eq_zero_of_ne_one hχ
  have hsumU : ∑ a ∈ U, χ a = -1 := by
    have h1 := add_sum_erase (univ : Finset G) (fun a ↦ χ a) (mem_univ (0 : G))
    rw [AddChar.map_zero_eq_one, hsum0] at h1
    linear_combination h1
  rw [← add_sum_erase (univ : Finset G) (fun a ↦ (Finset.addDiffCount D D a : ℂ) * χ a)
    (mem_univ (0 : G))]
  rw [Finset.addDiffCount_self_zero, hD.card_eq, AddChar.map_zero_eq_one, mul_one]
  rw [← sum_sdiff hSU]
  have hsum_S : ∑ a ∈ S, (Finset.addDiffCount D D a : ℂ) * χ a = (l : ℂ) * ∑ a ∈ S, χ a := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hD.addDiffCount_eq_of_mem ha]
  have hsum_compl :
      ∑ a ∈ U \ S, (Finset.addDiffCount D D a : ℂ) * χ a =
        ((l : ℂ) + 1) * ∑ a ∈ U \ S, χ a := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mem_sdiff] at ha
    have ha0 : a ≠ 0 := (mem_erase.mp ha.1).1
    rw [hD.addDiffCount_eq_of_notMem ha0 ha.2, Nat.cast_add, Nat.cast_one]
  have hsumU_split : ∑ a ∈ U \ S, χ a + ∑ a ∈ S, χ a = -1 := by
    rw [sum_sdiff hSU, hsumU]
  rw [hsum_S, hsum_compl]
  linear_combination ((l : ℂ) + 1) * hsumU_split

end CharacterLemma

/-! ### 2. Quadratic Cosets $C_0^{(2)}$ and $C_1^{(2)}$ and Quadratic Gauss Sum -/

section QuadraticCosetsAndGaussSum

variable {F : Type*} [Field F] [Fintype F]

/-- A finite field of odd cardinality has characteristic different from `2`. -/
theorem ringChar_ne_two_of_odd_card (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro hchar
  have heven := FiniteField.even_card_of_char_two hchar
  rcases hodd with ⟨k, hk⟩
  omega

omit [Field F] in
/-- If `Fintype.card F % 4 = 1`, then `Fintype.card F` is odd. -/
theorem odd_card_of_card_mod_four_eq_one (hmod : Fintype.card F % 4 = 1) :
    Odd (Fintype.card F) :=
  ⟨Fintype.card F / 2, by omega⟩

omit [Field F] in
private lemma card_mod_four_eq_one_of_card_mod_eight_eq_five (hmod : Fintype.card F % 8 = 5) :
    Fintype.card F % 4 = 1 := by
  omega

variable [DecidableEq F]

/-- An element `x : F` belongs to `cyclotomicSubgroup F 2` iff `x ≠ 0` and `IsSquare x`. -/
theorem mem_cyclotomicSubgroup_two_iff_isSquare {x : F} :
    x ∈ cyclotomicSubgroup F 2 ↔ x ≠ 0 ∧ IsSquare x := by
  rw [mem_cyclotomicSubgroup_iff, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨pow_ne_zero 2 hy, y, rfl⟩
  · rintro ⟨hx, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rintro rfl
    exact hx (by simp)

/-- An element `x : F` belongs to `cyclotomicSubgroup F 2` iff `quadraticChar F x = 1`. -/
theorem mem_cyclotomicSubgroup_two_iff_quadraticChar {x : F} :
    x ∈ cyclotomicSubgroup F 2 ↔ quadraticChar F x = 1 := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun h ↦ False.elim (zero_notMem_cyclotomicSubgroup 2 h),
      fun h ↦ by rw [quadraticChar_zero] at h; omega⟩
  · rw [mem_cyclotomicSubgroup_two_iff_isSquare, and_iff_right hx,
      quadraticChar_one_iff_isSquare hx]

/-- An element `x : F` belongs to `cyclotomicCoset g 2 0` iff `quadraticChar F x = 1`. -/
theorem mem_cyclotomicCoset_two_zero_iff_quadraticChar (g : F) {x : F} :
    x ∈ cyclotomicCoset g 2 0 ↔ quadraticChar F x = 1 := by
  rw [cyclotomicCoset_zero, mem_cyclotomicSubgroup_two_iff_quadraticChar]

/-- In a finite field `F` of odd cardinality, any primitive element `g` is a quadratic
non-residue (`quadraticChar F g = -1`). -/
theorem IsPrimitiveElement.quadraticChar_eq_neg_one {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) : quadraticChar F g = -1 := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  rcases quadraticChar_dichotomy hg.ne_zero with h1 | hneg1
  · exfalso
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hchar
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, quadraticChar_zero] at ha; omega
    obtain ⟨k, _, rfl⟩ := hg.exists_pow_eq ha0
    rw [map_pow, h1, one_pow] at ha
    omega
  · exact hneg1

/-- In a finite field `F` of odd cardinality with primitive element `g`, an element `x : F`
belongs to `cyclotomicCoset g 2 1` iff `quadraticChar F x = -1`. -/
theorem mem_cyclotomicCoset_two_one_iff_quadraticChar {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) {x : F} :
    x ∈ cyclotomicCoset g 2 1 ↔ quadraticChar F x = -1 := by
  rw [mem_cyclotomicCoset_iff]
  simp only [pow_one, mem_cyclotomicSubgroup_two_iff_quadraticChar]
  have hqg : quadraticChar F g = -1 := hg.quadraticChar_eq_neg_one hodd
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul, hqg, hy]
    ring
  · intro hx
    refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left₀ hg.ne_zero x⟩
    have h1 : quadraticChar F (g * (g⁻¹ * x)) = -1 := by
      rwa [mul_inv_cancel_left₀ hg.ne_zero x]
    rw [map_mul, hqg] at h1
    linarith

/-- The quadratic cosets $C_0^{(2)}$ and $C_1^{(2)}$ are disjoint. -/
theorem disjoint_cyclotomicCoset_two {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) :
    Disjoint (cyclotomicCoset g 2 0) (cyclotomicCoset g 2 1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rw [mem_cyclotomicCoset_two_zero_iff_quadraticChar] at hx0
  rw [mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd] at hx1
  omega

/-- The quadratic cosets $C_0^{(2)}$ and $C_1^{(2)}$ partition $\mathbb{F}_q^\times$. -/
theorem cyclotomicCoset_two_zero_union_one {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) :
    cyclotomicCoset g 2 0 ∪ cyclotomicCoset g 2 1 = (univ : Finset F).erase 0 := by
  ext x
  rw [mem_union, mem_cyclotomicCoset_two_zero_iff_quadraticChar,
    mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd, mem_erase]
  simp only [mem_univ, and_true]
  constructor
  · rintro (h1 | h2) h0
    · rw [h0, quadraticChar_zero] at h1; omega
    · rw [h0, quadraticChar_zero] at h2; omega
  · exact quadraticChar_dichotomy

/-- The index-2 subgroup $C_0^{(2)}$ has cardinality `(Fintype.card F - 1) / 2`. -/
theorem card_cyclotomicSubgroup_two (hodd : Odd (Fintype.card F)) :
    #(cyclotomicSubgroup F 2) = (Fintype.card F - 1) / 2 := by
  obtain ⟨g, hg⟩ := exists_isPrimitiveElement (F := F)
  have hunion := cyclotomicCoset_two_zero_union_one hg hodd
  have hdisj := disjoint_cyclotomicCoset_two hg hodd
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, cyclotomicCoset_zero, card_cyclotomicCoset hg.ne_zero 2 1,
    card_erase_of_mem (mem_univ 0), card_univ] at hcard
  omega

/-- The quadratic coset $C_0^{(2)}$ has cardinality `(Fintype.card F - 1) / 2`. -/
theorem card_cyclotomicCoset_two_zero (g : F) (hodd : Odd (Fintype.card F)) :
    #(cyclotomicCoset g 2 0) = (Fintype.card F - 1) / 2 := by
  rw [cyclotomicCoset_zero, card_cyclotomicSubgroup_two hodd]

/-- The quadratic coset $C_1^{(2)}$ has cardinality `(Fintype.card F - 1) / 2`. -/
theorem card_cyclotomicCoset_two_one {g : F} (hg : g ≠ 0) (hodd : Odd (Fintype.card F)) :
    #(cyclotomicCoset g 2 1) = (Fintype.card F - 1) / 2 := by
  rw [card_cyclotomicCoset hg 2 1, card_cyclotomicSubgroup_two hodd]

/-- When `Fintype.card F % 4 = 1`, `-1` is a square in `F`, so `quadraticChar F (-1) = 1`. -/
theorem quadraticChar_neg_one_of_card_mod_four_eq_one (hmod : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 := by
  have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq

/-- When `Fintype.card F % 4 = 1`, `-1 ∈ cyclotomicCoset g 2 0` (`main.tex:342`). -/
theorem neg_one_mem_cyclotomicCoset_two_zero (g : F) (hmod : Fintype.card F % 4 = 1) :
    (-1 : F) ∈ cyclotomicCoset g 2 0 := by
  rw [mem_cyclotomicCoset_two_zero_iff_quadraticChar]
  exact quadraticChar_neg_one_of_card_mod_four_eq_one hmod

private lemma quadraticChar_neg_of_card_mod_four_eq_one (hmod : Fintype.card F % 4 = 1) (a : F) :
    quadraticChar F (-a) = quadraticChar F a := by
  rw [neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_mod_four_eq_one hmod, one_mul]

/-- When `Fintype.card F % 4 = 1`, $C_0^{(2)}$ is closed under negation. -/
theorem neg_mem_cyclotomicCoset_two_zero_iff (g : F) (hmod : Fintype.card F % 4 = 1) (a : F) :
    -a ∈ cyclotomicCoset g 2 0 ↔ a ∈ cyclotomicCoset g 2 0 := by
  rw [mem_cyclotomicCoset_two_zero_iff_quadraticChar,
    mem_cyclotomicCoset_two_zero_iff_quadraticChar,
    quadraticChar_neg_of_card_mod_four_eq_one hmod]

/-- When `Fintype.card F % 4 = 1`, $C_1^{(2)}$ is closed under negation. -/
theorem neg_mem_cyclotomicCoset_two_one_iff {g : F} (hg : IsPrimitiveElement g)
    (hmod : Fintype.card F % 4 = 1) (a : F) :
    -a ∈ cyclotomicCoset g 2 1 ↔ a ∈ cyclotomicCoset g 2 1 := by
  have hodd : Odd (Fintype.card F) := odd_card_of_card_mod_four_eq_one hmod
  rw [mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd,
    mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd,
    quadraticChar_neg_of_card_mod_four_eq_one hmod]

/-- For `a ∈ cyclotomicCoset g 2 0`, left multiplication by `a` maps `cyclotomicCoset g 2 0` onto
`cyclotomicCoset g 2 0`. -/
theorem image_mul_cyclotomicCoset_two_zero_of_mem_zero {g a : F}
    (ha : a ∈ cyclotomicCoset g 2 0) :
    (cyclotomicCoset g 2 0).image (a * ·) = cyclotomicCoset g 2 0 := by
  have haq : quadraticChar F a = 1 := (mem_cyclotomicCoset_two_zero_iff_quadraticChar g).mp ha
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, quadraticChar_zero] at haq; omega
  ext x
  simp only [mem_image, mem_cyclotomicCoset_two_zero_iff_quadraticChar]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul, haq, hy, mul_one]
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha0 x⟩
    have h1 : quadraticChar F (a * (a⁻¹ * x)) = 1 := by rwa [mul_inv_cancel_left₀ ha0 x]
    rw [map_mul, haq, one_mul] at h1
    exact h1

/-- For `a ∈ cyclotomicCoset g 2 1`, left multiplication by `a` maps `cyclotomicCoset g 2 0` onto
`cyclotomicCoset g 2 1`. -/
theorem image_mul_cyclotomicCoset_two_zero_of_mem_one {g a : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) (ha : a ∈ cyclotomicCoset g 2 1) :
    (cyclotomicCoset g 2 0).image (a * ·) = cyclotomicCoset g 2 1 := by
  have haq : quadraticChar F a = -1 :=
    (mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd).mp ha
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, quadraticChar_zero] at haq; omega
  ext x
  simp only [mem_image, mem_cyclotomicCoset_two_zero_iff_quadraticChar,
    mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul, haq, hy, mul_one]
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha0 x⟩
    have h1 : quadraticChar F (a * (a⁻¹ * x)) = -1 := by rwa [mul_inv_cancel_left₀ ha0 x]
    rw [map_mul, haq] at h1
    linarith

variable (F) in
/-- The complex-valued quadratic multiplicative character $\eta : \mathbb{F}_q \to \mathbb{C}$
sending $x \in C_0^{(2)} \mapsto 1$, $x \in C_1^{(2)} \mapsto -1$, and $0 \mapsto 0$. -/
def quadraticMulCharC : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

variable (F) in
lemma quadraticMulCharC_def :
    quadraticMulCharC F = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by
  rfl

@[simp, grind =]
theorem quadraticMulCharC_apply (x : F) :
    quadraticMulCharC F x = (quadraticChar F x : ℂ) := by
  rfl

theorem quadraticMulCharC_isQuadratic : (quadraticMulCharC F).IsQuadratic :=
  (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)

theorem quadraticMulCharC_ne_one (hodd : Odd (Fintype.card F)) :
    quadraticMulCharC F ≠ 1 := by
  rw [quadraticMulCharC_def, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  exact quadraticChar_ne_one (ringChar_ne_two_of_odd_card hodd)

theorem quadraticMulCharC_neg_one (hmod : Fintype.card F % 4 = 1) :
    quadraticMulCharC F (-1) = 1 := by
  rw [quadraticMulCharC_apply, quadraticChar_neg_one_of_card_mod_four_eq_one hmod, Int.cast_one]

/-- Fiberwise expansion of the quadratic character sum `∑ s : F, ψ (a * s ^ 2)` in terms of
`quadraticMulCharC F`. -/
theorem sum_addChar_mul_sq_eq_sum_quadraticMulCharC (hodd : Odd (Fintype.card F))
    (ψ : AddChar F ℂ) (a : F) :
    ∑ s : F, ψ (a * s ^ 2) = ∑ b : F, (quadraticMulCharC F b + 1) * ψ (a * b) := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := (univ : Finset F))
    (g := fun s : F ↦ s ^ 2) (fun _ _ ↦ mem_univ _) (f := fun s : F ↦ ψ (a * s ^ 2))
  rw [← hfib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcongr :
      ∑ s ∈ univ.filter (fun s : F ↦ s ^ 2 = b), ψ (a * s ^ 2) =
        ∑ _s ∈ univ.filter (fun s : F ↦ s ^ 2 = b), ψ (a * b) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(mem_filter.mp hs).2]
  rw [hcongr, sum_const, nsmul_eq_mul]
  congr 1
  have hcard := quadraticChar_card_sqrts hchar b
  have hset : {x : F | x ^ 2 = b}.toFinset = univ.filter (fun s : F ↦ s ^ 2 = b) := by
    ext x; simp
  rw [hset] at hcard
  have hcardC := congrArg (Int.cast (R := ℂ)) hcard
  simpa using hcardC

/-- **Equation (`\ref{eq:eigen2}`, `main.tex:305-307`)**:
$2 \sum_{s \in C_0^{(2)}} \psi(a s) = \sum_{s \in \mathbb{F}_q} \psi(a s^2) - 1$. -/
theorem two_mul_sum_cyclotomicCoset_two_zero (g : F) (hodd : Odd (Fintype.card F))
    (ψ : AddChar F ℂ) (a : F) :
    2 * ∑ s ∈ cyclotomicCoset g 2 0, ψ (a * s) = (∑ s : F, ψ (a * s ^ 2)) - 1 := by
  rw [sum_addChar_mul_sq_eq_sum_quadraticMulCharC hodd ψ a]
  rw [← add_sum_erase (univ : Finset F) (fun b ↦ (quadraticMulCharC F b + 1) * ψ (a * b))
    (mem_univ (0 : F))]
  rw [quadraticMulCharC_apply, quadraticChar_zero, Int.cast_zero, zero_add, one_mul, mul_zero,
    AddChar.map_zero_eq_one]
  set U := (univ : Finset F).erase 0
  set C0 := cyclotomicCoset g 2 0
  have hsub : C0 ⊆ U := by
    intro b hb
    rw [mem_erase]
    refine ⟨?_, mem_univ b⟩
    rintro rfl
    simp only [C0, cyclotomicCoset_zero] at hb
    exact zero_notMem_cyclotomicSubgroup 2 hb
  rw [← sum_sdiff hsub]
  have hcompl : ∑ b ∈ U \ C0, (quadraticMulCharC F b + 1) * ψ (a * b) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [mem_sdiff, mem_erase, mem_cyclotomicCoset_two_zero_iff_quadraticChar] at hb
    have hqb : quadraticChar F b = -1 := (quadraticChar_dichotomy hb.1.1).resolve_left hb.2
    rw [quadraticMulCharC_apply, hqb, Int.cast_neg, Int.cast_one, neg_add_cancel, zero_mul]
  have hC0 : ∑ b ∈ C0, (quadraticMulCharC F b + 1) * ψ (a * b) = 2 * ∑ b ∈ C0, ψ (a * b) := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hqb : quadraticChar F b = 1 :=
      (mem_cyclotomicCoset_two_zero_iff_quadraticChar g).mp hb
    rw [quadraticMulCharC_apply, hqb, Int.cast_one]
    ring
  rw [hcompl, hC0, zero_add]
  ring

/-- Division form of Equation (`\ref{eq:eigen2}`, `main.tex:305-307`). -/
theorem sum_cyclotomicCoset_two_zero_eq_half (g : F) (hodd : Odd (Fintype.card F))
    (ψ : AddChar F ℂ) (a : F) :
    ∑ s ∈ cyclotomicCoset g 2 0, ψ (a * s) = ((∑ s : F, ψ (a * s ^ 2)) - 1) / 2 := by
  have h := two_mul_sum_cyclotomicCoset_two_zero g hodd ψ a
  linear_combination h / 2

/-- For a primitive additive character `ψ` and `a ≠ 0`, the quadratic sum
`∑ s : F, ψ (a * s ^ 2)` equals `quadraticMulCharC F a * gaussSum (quadraticMulCharC F) ψ`
(`main.tex:312-313`). -/
theorem sum_addChar_mul_sq_eq_mul_gaussSum (hodd : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ∑ s : F, ψ (a * s ^ 2) = quadraticMulCharC F a * gaussSum (quadraticMulCharC F) ψ := by
  rw [sum_addChar_mul_sq_eq_sum_quadraticMulCharC hodd ψ a]
  simp_rw [add_mul, one_mul]
  rw [sum_add_distrib]
  have hshift0 : ∑ b : F, ψ (a * b) = 0 := by
    simp_rw [mul_comm a]
    simpa [ha] using AddChar.sum_mulShift a hψ
  rw [hshift0, add_zero]
  let u : Fˣ := Units.mk0 a ha
  have hgs : ∑ b : F, quadraticMulCharC F b * ψ (a * b) =
      gaussSum (quadraticMulCharC F) (ψ.mulShift u) := rfl
  rw [hgs, gaussSum_mulShift_eq, (quadraticMulCharC_isQuadratic (F := F)).inv]
  rfl

/-- When `Fintype.card F % 4 = 1` and `ψ` is primitive, the square of the quadratic Gauss sum
`gaussSum (quadraticMulCharC F) ψ` equals `Fintype.card F` (`main.tex:311-319`). -/
theorem gaussSum_quadraticMulCharC_sq (hmod : Fintype.card F % 4 = 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (quadraticMulCharC F) ψ ^ 2 = Fintype.card F := by
  have hodd : Odd (Fintype.card F) := odd_card_of_card_mod_four_eq_one hmod
  rw [gaussSum_sq (quadraticMulCharC_ne_one hodd) quadraticMulCharC_isQuadratic hψ,
    quadraticMulCharC_neg_one hmod, one_mul]

/-- When `Fintype.card F % 4 = 1` and `ψ` is primitive, `gaussSum (quadraticMulCharC F) ψ` is
either `√(Fintype.card F)` or `-√(Fintype.card F)`. -/
theorem gaussSum_quadraticMulCharC_eq_sqrt_or_neg_sqrt (hmod : Fintype.card F % 4 = 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (quadraticMulCharC F) ψ = (Real.sqrt (Fintype.card F) : ℂ) ∨
      gaussSum (quadraticMulCharC F) ψ = -(Real.sqrt (Fintype.card F) : ℂ) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [gaussSum_quadraticMulCharC_sq hmod hψ]
  norm_cast
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq F] in
/-- When `Fintype.card F % 4 = 1`, `ψ` is primitive, and `a ≠ 0`,
`(∑ s : F, ψ (a * s ^ 2)) ^ 2 = Fintype.card F`. -/
theorem sum_addChar_mul_sq_sq (hmod : Fintype.card F % 4 = 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    (∑ s : F, ψ (a * s ^ 2)) ^ 2 = Fintype.card F := by
  classical
  rw [sum_addChar_mul_sq_eq_mul_gaussSum (odd_card_of_card_mod_four_eq_one hmod) hψ ha,
    mul_pow, gaussSum_quadraticMulCharC_sq hmod hψ, quadraticMulCharC_apply]
  have h1 : (quadraticChar F a : ℂ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one ha
  rw [h1, one_mul]

/-- For `a ≠ 0` and primitive `ψ`, the character sums of `ψ (a * ·)` over $C_0^{(2)}$ and
$C_1^{(2)}$ sum to `-1`. -/
theorem sum_cyclotomicCoset_two_zero_add_one {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    ∑ s ∈ cyclotomicCoset g 2 0, ψ (a * s) + ∑ s ∈ cyclotomicCoset g 2 1, ψ (a * s) = -1 := by
  rw [← sum_union (disjoint_cyclotomicCoset_two hg hodd),
    cyclotomicCoset_two_zero_union_one hg hodd]
  have h0 : ∑ s : F, ψ (a * s) = 0 := by
    simp_rw [mul_comm a]
    simpa [ha] using AddChar.sum_mulShift a hψ
  have h1 := add_sum_erase (univ : Finset F) (fun s ↦ ψ (a * s)) (mem_univ (0 : F))
  rw [mul_zero, AddChar.map_zero_eq_one, h0] at h1
  linear_combination h1

/-- Expressing `∑ s ∈ cyclotomicCoset g 2 0, ψ (a * s)` via `gaussSum (quadraticMulCharC F) ψ`. -/
theorem sum_cyclotomicCoset_two_zero_eq_gaussSum (g : F) (hodd : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ∑ s ∈ cyclotomicCoset g 2 0, ψ (a * s) =
      (quadraticMulCharC F a * gaussSum (quadraticMulCharC F) ψ - 1) / 2 := by
  rw [sum_cyclotomicCoset_two_zero_eq_half g hodd ψ a,
    sum_addChar_mul_sq_eq_mul_gaussSum hodd hψ ha]

/-- Expressing `∑ s ∈ cyclotomicCoset g 2 1, ψ (a * s)` via `gaussSum (quadraticMulCharC F) ψ`. -/
theorem sum_cyclotomicCoset_two_one_eq_gaussSum {g : F} (hg : IsPrimitiveElement g)
    (hodd : Odd (Fintype.card F)) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    ∑ s ∈ cyclotomicCoset g 2 1, ψ (a * s) =
      (-quadraticMulCharC F a * gaussSum (quadraticMulCharC F) ψ - 1) / 2 := by
  have hsum := sum_cyclotomicCoset_two_zero_add_one hg hodd hψ ha
  have h0 := sum_cyclotomicCoset_two_zero_eq_gaussSum g hodd hψ ha
  linear_combination hsum - h0

/-- Every finite field `F` with `Fintype.card F % 4 = 1` admits a primitive complex additive
character `ψ : AddChar F ℂ` whose quadratic Gauss sum is `+√(Fintype.card F)`
(Equation `\ref{eq:Gauss2}`, `main.tex:311-319`). -/
theorem exists_isPrimitive_addChar_gaussSum_eq_sqrt (hmod : Fintype.card F % 4 = 1) :
    ∃ ψ : AddChar F ℂ,
      ψ.IsPrimitive ∧
        gaussSum (quadraticMulCharC F) ψ = (Real.sqrt (Fintype.card F) : ℂ) := by
  let ψ₀ := AddChar.FiniteField.stdAddChar F
  have hψ₀ : ψ₀.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  rcases gaussSum_quadraticMulCharC_eq_sqrt_or_neg_sqrt hmod hψ₀ with hpos | hneg
  · exact ⟨ψ₀, hψ₀, hpos⟩
  · obtain ⟨g, hg⟩ := exists_isPrimitiveElement (F := F)
    let u : Fˣ := Units.mk0 g hg.ne_zero
    refine ⟨ψ₀.mulShift u, AddChar.IsPrimitive.of_ne_one (hψ₀ hg.ne_zero), ?_⟩
    rw [gaussSum_mulShift_eq, (quadraticMulCharC_isQuadratic (F := F)).inv]
    have hqg : quadraticMulCharC F u = -1 := by
      change (quadraticChar F g : ℂ) = -1
      rw [hg.quadraticChar_eq_neg_one (odd_card_of_card_mod_four_eq_one hmod), Int.cast_neg,
        Int.cast_one]
    rw [hqg, hneg]
    ring

/-- **Equations (`\ref{eq:eigen2}`) and (`\ref{eq:Gauss2}`, `main.tex:305-319`)**: for any
primitive additive character `ψ` and any `S ∈ {cyclotomicCoset g 2 0, cyclotomicCoset g 2 1}`,
one of the two quadratic cosets $C_0^{(2)}, C_1^{(2)}$ has
`∑ s ∈ S, ψ (a * s) = (√(Fintype.card F) - 1) / 2` for all its elements `a` and the other has
`∑ s ∈ S, ψ (a * s) = (-√(Fintype.card F) - 1) / 2` for all its elements `a`. -/
theorem sum_quadraticCoset_dichotomy {g : F} (hg : IsPrimitiveElement g)
    (hmod : Fintype.card F % 4 = 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {S : Finset F} (hS : S = cyclotomicCoset g 2 0 ∨ S = cyclotomicCoset g 2 1) :
    ((∀ a ∈ cyclotomicCoset g 2 0,
        ∑ s ∈ S, ψ (a * s) = ((Real.sqrt (Fintype.card F) : ℂ) - 1) / 2) ∧
      (∀ a ∈ cyclotomicCoset g 2 1,
        ∑ s ∈ S, ψ (a * s) = (-(Real.sqrt (Fintype.card F) : ℂ) - 1) / 2)) ∨
    ((∀ a ∈ cyclotomicCoset g 2 1,
        ∑ s ∈ S, ψ (a * s) = ((Real.sqrt (Fintype.card F) : ℂ) - 1) / 2) ∧
      (∀ a ∈ cyclotomicCoset g 2 0,
        ∑ s ∈ S, ψ (a * s) = (-(Real.sqrt (Fintype.card F) : ℂ) - 1) / 2)) := by
  have hodd : Odd (Fintype.card F) := odd_card_of_card_mod_four_eq_one hmod
  have h0_val : ∀ a ∈ cyclotomicCoset g 2 0, a ≠ 0 ∧ quadraticMulCharC F a = 1 := by
    intro a ha
    have hq : quadraticChar F a = 1 := (mem_cyclotomicCoset_two_zero_iff_quadraticChar g).mp ha
    refine ⟨fun h0 ↦ by rw [h0, quadraticChar_zero] at hq; omega, ?_⟩
    rw [quadraticMulCharC_apply, hq, Int.cast_one]
  have h1_val : ∀ a ∈ cyclotomicCoset g 2 1, a ≠ 0 ∧ quadraticMulCharC F a = -1 := by
    intro a ha
    have hq : quadraticChar F a = -1 :=
      (mem_cyclotomicCoset_two_one_iff_quadraticChar hg hodd).mp ha
    refine ⟨fun h0 ↦ by rw [h0, quadraticChar_zero] at hq; omega, ?_⟩
    rw [quadraticMulCharC_apply, hq, Int.cast_neg, Int.cast_one]
  rcases hS with rfl | rfl <;>
    rcases gaussSum_quadraticMulCharC_eq_sqrt_or_neg_sqrt hmod hψ with hgs | hgs
  · left
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨ha0, hqa⟩ := h0_val a ha
      rw [sum_cyclotomicCoset_two_zero_eq_gaussSum g hodd hψ ha0, hqa, hgs, one_mul]
    · obtain ⟨ha0, hqa⟩ := h1_val a ha
      rw [sum_cyclotomicCoset_two_zero_eq_gaussSum g hodd hψ ha0, hqa, hgs, neg_one_mul]
  · right
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨ha0, hqa⟩ := h1_val a ha
      rw [sum_cyclotomicCoset_two_zero_eq_gaussSum g hodd hψ ha0, hqa, hgs]
      ring
    · obtain ⟨ha0, hqa⟩ := h0_val a ha
      rw [sum_cyclotomicCoset_two_zero_eq_gaussSum g hodd hψ ha0, hqa, hgs]
      ring
  · right
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨ha0, hqa⟩ := h1_val a ha
      rw [sum_cyclotomicCoset_two_one_eq_gaussSum hg hodd hψ ha0, hqa, hgs]
      ring
    · obtain ⟨ha0, hqa⟩ := h0_val a ha
      rw [sum_cyclotomicCoset_two_one_eq_gaussSum hg hodd hψ ha0, hqa, hgs]
      ring
  · left
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨ha0, hqa⟩ := h0_val a ha
      rw [sum_cyclotomicCoset_two_one_eq_gaussSum hg hodd hψ ha0, hqa, hgs]
      ring
    · obtain ⟨ha0, hqa⟩ := h1_val a ha
      rw [sum_cyclotomicCoset_two_one_eq_gaussSum hg hodd hψ ha0, hqa, hgs]
      ring

end QuadraticCosetsAndGaussSum

/-! ### 3. Eigenvalues and Characteristic Polynomial of $\mathrm{Cay}(\mathbb{F}_q^+, D)$ -/

section CayleySpectrum

variable {F : Type*} [Field F]

/-- The character eigenvalue $\lambda_a = \sum_{d \in D} \psi(a d)$ of
$\mathrm{Cay}(\mathbb{F}_q^+, D)$ associated to $a \in \mathbb{F}_q$ (`main.tex:284`). -/
def cayleyEigenvalue (D : Finset F) (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∑ d ∈ D, ψ (a * d)

lemma cayleyEigenvalue_def (D : Finset F) (ψ : AddChar F ℂ) (a : F) :
    cayleyEigenvalue D ψ a = ∑ d ∈ D, ψ (a * d) := by
  rfl

/-- At $a = 0$, the Perron eigenvalue $\lambda_0$ equals `#D` (`main.tex:288`). -/
@[simp]
theorem cayleyEigenvalue_zero (D : Finset F) (ψ : AddChar F ℂ) :
    cayleyEigenvalue D ψ 0 = #D := by
  simp [cayleyEigenvalue_def]

/-- Under `a ↦ -a`, the eigenvalue $\lambda_{-a}$ is the complex conjugate of $\lambda_a$
(`main.tex:342`). -/
theorem cayleyEigenvalue_neg [Finite F] (D : Finset F) (ψ : AddChar F ℂ) (a : F) :
    cayleyEigenvalue D ψ (-a) = starRingEnd ℂ (cayleyEigenvalue D ψ a) := by
  rw [cayleyEigenvalue_def, cayleyEigenvalue_def, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [starRingEnd_addChar_apply, neg_mul]

variable [Fintype F] [DecidableEq F]

private def fourierU (ψ : AddChar F ℂ) : Matrix F F ℂ :=
  Matrix.of fun x a ↦ ψ (-a * x)

private noncomputable def fourierV (ψ : AddChar F ℂ) : Matrix F F ℂ :=
  Matrix.of fun a x ↦ (Fintype.card F : ℂ)⁻¹ * ψ (a * x)

private lemma fourierU_mul_fourierV {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    fourierU ψ * fourierV ψ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, fourierU, fourierV, Matrix.of_apply, Matrix.one_apply]
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      ∑ a : F, ψ (-a * x) * ((Fintype.card F : ℂ)⁻¹ * ψ (a * y)) =
        (Fintype.card F : ℂ)⁻¹ * ∑ a : F, ψ (a * (y - x)) := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hsum, AddChar.sum_mulShift (y - x) hψ]
  by_cases hxy : x = y
  · subst hxy
    simp [hcard]
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    simp [hxy, hsub]

private lemma fourierV_mul_fourierU {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    fourierV ψ * fourierU ψ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, fourierU, fourierV, Matrix.of_apply, Matrix.one_apply]
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      ∑ x : F, (Fintype.card F : ℂ)⁻¹ * ψ (a * x) * ψ (-b * x) =
        (Fintype.card F : ℂ)⁻¹ * ∑ x : F, ψ (x * (a - b)) := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hsum, AddChar.sum_mulShift (a - b) hψ]
  by_cases hab : a = b
  · subst hab
    simp [hcard]
  · have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    simp [hab, hsub]

private lemma adjMatrix_cayleyDigraph_mul_fourierU (D : Finset F) (ψ : AddChar F ℂ) :
    (cayleyDigraph F D).adjMatrix ℂ * fourierU ψ =
      fourierU ψ * Matrix.diagonal (cayleyEigenvalue D ψ) := by
  classical
  ext x a
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [fourierU, Matrix.of_apply, Digraph.adjMatrix_apply, cayleyDigraph_adj, boole_mul,
    cayleyEigenvalue_def]
  rw [← Finset.sum_filter, mul_sum]
  refine Finset.sum_bij (fun y _ ↦ x - y) ?_ ?_ ?_ ?_
  · intro y hy
    exact (mem_filter.mp hy).2
  · intro y₁ _ y₂ _ h
    exact sub_right_inj.mp h
  · intro d hd
    exact ⟨x - d, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩, sub_sub_cancel x d⟩
  · intro y _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring

/-- **Fourier Diagonalization of the Cayley Adjacency Matrix (`main.tex:282-287`)**:
for any primitive additive character `ψ : AddChar F ℂ`, the characteristic polynomial of the
complex adjacency matrix of `cayleyDigraph F D` factors as
`∏ a : F, (X - C (cayleyEigenvalue D ψ a))`. -/
theorem charpoly_adjMatrix_cayleyDigraph {D : Finset F} {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ((cayleyDigraph F D).adjMatrix ℂ).charpoly =
      ∏ a : F, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) := by
  set A := (cayleyDigraph F D).adjMatrix ℂ
  set U := fourierU ψ
  set V := fourierV ψ
  set Λ := Matrix.diagonal (cayleyEigenvalue D ψ)
  have hUV : U * V = 1 := fourierU_mul_fourierV hψ
  have hVU : V * U = 1 := fourierV_mul_fourierU hψ
  have hAU : A * U = U * Λ := adjMatrix_cayleyDigraph_mul_fourierU D ψ
  calc
    A.charpoly = (A * 1).charpoly := by rw [Matrix.mul_one]
    _ = (A * (U * V)).charpoly := by rw [hUV]
    _ = ((A * U) * V).charpoly := by rw [Matrix.mul_assoc]
    _ = (V * (A * U)).charpoly := Matrix.charpoly_mul_comm (A * U) V
    _ = (V * (U * Λ)).charpoly := by rw [hAU]
    _ = ((V * U) * Λ).charpoly := by rw [Matrix.mul_assoc]
    _ = (1 * Λ).charpoly := by rw [hVU]
    _ = Λ.charpoly := by rw [Matrix.one_mul]
    _ = ∏ a : F, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) :=
      Matrix.charpoly_diagonal (cayleyEigenvalue D ψ)

/-- **Equation (`\ref{eq:real1}`, `main.tex:336`)**: for a skew partition `D` of `F \ {0}`,
a primitive additive character `ψ`, and `a ≠ 0`,
`cayleyEigenvalue D ψ a + starRingEnd ℂ (cayleyEigenvalue D ψ a) = -1`. -/
theorem cayleyEigenvalue_add_conj {D : Finset F} (hskew : IsSkewPartition D)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    cayleyEigenvalue D ψ a + starRingEnd ℂ (cayleyEigenvalue D ψ a) = -1 := by
  rw [← cayleyEigenvalue_neg, cayleyEigenvalue_def, cayleyEigenvalue_def]
  have hneg : ∑ d ∈ D, ψ (-a * d) = ∑ d ∈ -D, ψ (a * d) := by
    refine Finset.sum_bij (fun d _ ↦ -d) ?_ ?_ ?_ ?_
    · intro d hd
      exact mem_neg'.mpr (by simpa using hd)
    · intro d₁ _ d₂ _ h
      exact neg_inj.mp h
    · intro d hd
      exact ⟨-d, mem_neg'.mp hd, neg_neg d⟩
    · intro d _
      ring_nf
  rw [hneg, ← sum_union hskew.disjoint_neg, hskew.union_neg]
  have h0 : ∑ d : F, ψ (a * d) = 0 := by
    simp_rw [mul_comm a]
    simpa [ha] using AddChar.sum_mulShift a hψ
  have h1 := add_sum_erase (univ : Finset F) (fun d ↦ ψ (a * d)) (mem_univ (0 : F))
  rw [mul_zero, AddChar.map_zero_eq_one, h0] at h1
  linear_combination h1

/-- For a skew partition `D` of `F \ {0}`, a primitive additive character `ψ`, and `a ≠ 0`,
`(cayleyEigenvalue D ψ a).re = -1 / 2` (`main.tex:340`). -/
theorem re_cayleyEigenvalue {D : Finset F} (hskew : IsSkewPartition D)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    (cayleyEigenvalue D ψ a).re = -1 / 2 := by
  have h := congrArg Complex.re (cayleyEigenvalue_add_conj hskew hψ ha)
  simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] at h
  linarith

/-- The principal canonical eigenvalue $\frac{q - 1}{2}$ of a cyclotomic $NDR_q$
(`main.tex:85, 288`). -/
noncomputable def canonicalEigenvalue0 (q : ℕ) : ℂ :=
  ((q : ℝ) - 1) / 2

lemma canonicalEigenvalue0_def (q : ℕ) :
    canonicalEigenvalue0 q = ((q : ℝ) - 1) / 2 := by
  rfl

/-- The canonical eigenvalue $\frac{-1 + i\sqrt{q - 2\sqrt{q}}}{2}$ (`main.tex:86, 369`). -/
noncomputable def canonicalEigenvalue1Pos (q : ℕ) : ℂ :=
  (-1 + Complex.I * Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ))) / 2

lemma canonicalEigenvalue1Pos_def (q : ℕ) :
    canonicalEigenvalue1Pos q =
      (-1 + Complex.I * Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ))) / 2 := by
  rfl

/-- The canonical eigenvalue $\frac{-1 - i\sqrt{q - 2\sqrt{q}}}{2}$ (`main.tex:86, 371`). -/
noncomputable def canonicalEigenvalue1Neg (q : ℕ) : ℂ :=
  (-1 - Complex.I * Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ))) / 2

lemma canonicalEigenvalue1Neg_def (q : ℕ) :
    canonicalEigenvalue1Neg q =
      (-1 - Complex.I * Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ))) / 2 := by
  rfl

/-- The canonical eigenvalue $\frac{-1 + i\sqrt{q + 2\sqrt{q}}}{2}$ (`main.tex:88, 373`). -/
noncomputable def canonicalEigenvalue2Pos (q : ℕ) : ℂ :=
  (-1 + Complex.I * Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ))) / 2

lemma canonicalEigenvalue2Pos_def (q : ℕ) :
    canonicalEigenvalue2Pos q =
      (-1 + Complex.I * Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ))) / 2 := by
  rfl

/-- The canonical eigenvalue $\frac{-1 - i\sqrt{q + 2\sqrt{q}}}{2}$ (`main.tex:88, 375`). -/
noncomputable def canonicalEigenvalue2Neg (q : ℕ) : ℂ :=
  (-1 - Complex.I * Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ))) / 2

lemma canonicalEigenvalue2Neg_def (q : ℕ) :
    canonicalEigenvalue2Neg q =
      (-1 - Complex.I * Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ))) / 2 := by
  rfl

theorem conj_canonicalEigenvalue1Pos (q : ℕ) :
    starRingEnd ℂ (canonicalEigenvalue1Pos q) = canonicalEigenvalue1Neg q := by
  apply Complex.ext
  · rw [Complex.conj_re]
    simp [canonicalEigenvalue1Pos_def, canonicalEigenvalue1Neg_def]
  · rw [Complex.conj_im]
    simp [canonicalEigenvalue1Pos_def, canonicalEigenvalue1Neg_def]
    ring

theorem conj_canonicalEigenvalue2Pos (q : ℕ) :
    starRingEnd ℂ (canonicalEigenvalue2Pos q) = canonicalEigenvalue2Neg q := by
  apply Complex.ext
  · rw [Complex.conj_re]
    simp [canonicalEigenvalue2Pos_def, canonicalEigenvalue2Neg_def]
  · rw [Complex.conj_im]
    simp [canonicalEigenvalue2Pos_def, canonicalEigenvalue2Neg_def]
    ring

private lemma sub_two_mul_sqrt_pos {q : ℕ} (hq : 5 ≤ q) :
    0 < (q : ℝ) - 2 * Real.sqrt (q : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hsqrt2 : (2 : ℝ) < Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg q)
  nlinarith

private lemma add_two_mul_sqrt_pos {q : ℕ} (hq : 5 ≤ q) :
    0 < (q : ℝ) + 2 * Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  linarith

theorem canonicalEigenvalue1Pos_ne_neg {q : ℕ} (hq : 5 ≤ q) :
    canonicalEigenvalue1Pos q ≠ canonicalEigenvalue1Neg q := by
  intro h
  have him := congrArg Complex.im h
  simp only [canonicalEigenvalue1Pos_def, canonicalEigenvalue1Neg_def, Complex.div_ofNat_im,
    Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him
  have hpos : 0 < Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) :=
    Real.sqrt_pos.mpr (sub_two_mul_sqrt_pos hq)
  linarith

theorem canonicalEigenvalue2Pos_ne_neg {q : ℕ} (hq : 5 ≤ q) :
    canonicalEigenvalue2Pos q ≠ canonicalEigenvalue2Neg q := by
  intro h
  have him := congrArg Complex.im h
  simp only [canonicalEigenvalue2Pos_def, canonicalEigenvalue2Neg_def, Complex.div_ofNat_im,
    Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him
  have hpos : 0 < Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) :=
    Real.sqrt_pos.mpr (add_two_mul_sqrt_pos hq)
  linarith

/-- For a skew partition `D` of `F \ {0}`, `cayleyEigenvalue D ψ 0 = canonicalEigenvalue0 q`
(`main.tex:288`). -/
theorem cayleyEigenvalue_zero_of_isSkewPartition {D : Finset F} (hskew : IsSkewPartition D)
    (ψ : AddChar F ℂ) :
    cayleyEigenvalue D ψ 0 = canonicalEigenvalue0 (Fintype.card F) := by
  rw [cayleyEigenvalue_zero, canonicalEigenvalue0_def]
  have h2 := hskew.two_mul_card
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hC : (2 : ℂ) * (#D : ℂ) = (Fintype.card F : ℂ) - 1 := by
    have hN : ((2 * #D : ℕ) : ℂ) = ((Fintype.card F - 1 : ℕ) : ℂ) := congrArg Nat.cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos, Nat.cast_one] at hN
    exact hN
  push_cast
  linear_combination hC / 2

/-- **Equation (`\ref{eq:eigen1}`, `main.tex:293-300`)**: for a $(q, (q-1)/2, (q-5)/4)$-almost
difference set $D$ of $\mathbb{F}_q^+$ with $q \equiv 1 \pmod 4$, $q \ge 5$, a primitive additive
character $\psi$, and $a \ne 0$,
$\bigl|\lambda_a\bigr|^2 = \frac{q - 1}{4} - \sum_{s \in S_D} \psi(a s)$. -/
theorem norm_cayleyEigenvalue_sq_of_almostDifferenceSet {D : Finset F}
    (hmod : Fintype.card F % 4 = 1) (hq5 : 5 ≤ Fintype.card F)
    (hads : IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) D)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    (‖cayleyEigenvalue D ψ a‖ : ℂ) ^ 2 =
      ((Fintype.card F : ℂ) - 1) / 4 -
        ∑ s ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) D, ψ (a * s) := by
  have hlem := lem_cha hads (hψ ha)
  have hshift : (∑ d ∈ D, (ψ.mulShift a) d) = cayleyEigenvalue D ψ a := rfl
  have hshiftS :
      (∑ s ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) D, (ψ.mulShift a) s) =
        ∑ s ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) D, ψ (a * s) := rfl
  rw [hshift, hshiftS] at hlem
  rw [hlem]
  congr 1
  set q := Fintype.card F
  set l := (q - 5) / 4
  have hq_eq : q = 4 * l + 5 := by omega
  have hk_eq : (q - 1) / 2 = 2 * l + 2 := by omega
  rw [hk_eq, hq_eq]
  push_cast
  ring

/-- **Equations (`\ref{eq:eigen3}`), (`\ref{eq:real2}`), and (`\ref{eq:eigenfinal}`,
`main.tex:323-376`), first branch**: when `∑ s ∈ S_D, ψ (a * s) = (√q - 1) / 2`, we have
`‖cayleyEigenvalue D ψ a‖ = (√q - 1) / 2`,
`(cayleyEigenvalue D ψ a).im ^ 2 = (q - 2√q) / 4`, and
`cayleyEigenvalue D ψ a ∈ {canonicalEigenvalue1Pos q, canonicalEigenvalue1Neg q}`. -/
theorem cayleyEigenvalue_branch_one {D : Finset F}
    (hmod : Fintype.card F % 4 = 1) (hq5 : 5 ≤ Fintype.card F)
    (hskew : IsSkewPartition D)
    (hads : IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) D)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0)
    (hsumS : ∑ s ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) D, ψ (a * s) =
      ((Real.sqrt (Fintype.card F) : ℂ) - 1) / 2) :
    let q := Fintype.card F
    ‖cayleyEigenvalue D ψ a‖ = (Real.sqrt (q : ℝ) - 1) / 2 ∧
      (cayleyEigenvalue D ψ a).im ^ 2 = ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 4 ∧
      (cayleyEigenvalue D ψ a = canonicalEigenvalue1Pos q ∨
        cayleyEigenvalue D ψ a = canonicalEigenvalue1Neg q) := by
  set q := Fintype.card F
  have hnormC := norm_cayleyEigenvalue_sq_of_almostDifferenceSet hmod hq5 hads hψ ha
  rw [hsumS] at hnormC
  have hnormR : ‖cayleyEigenvalue D ψ a‖ ^ 2 = ((q : ℝ) - 2 * Real.sqrt (q : ℝ) + 1) / 4 := by
    have hre := congrArg Complex.re hnormC
    simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re] at hre
    linarith
  have hsq_sqrt : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hnorm_sq : ‖cayleyEigenvalue D ψ a‖ ^ 2 = ((Real.sqrt (q : ℝ) - 1) / 2) ^ 2 := by
    rw [hnormR]
    linear_combination -hsq_sqrt / 4
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  have hnorm : ‖cayleyEigenvalue D ψ a‖ = (Real.sqrt (q : ℝ) - 1) / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm_sq with h1 | h2
    · exact h1
    · have : 0 ≤ ‖cayleyEigenvalue D ψ a‖ := norm_nonneg _
      linarith
  have hre : (cayleyEigenvalue D ψ a).re = -1 / 2 := re_cayleyEigenvalue hskew hψ ha
  have hre_im : (cayleyEigenvalue D ψ a).re ^ 2 + (cayleyEigenvalue D ψ a).im ^ 2 =
      ‖cayleyEigenvalue D ψ a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him_sq : (cayleyEigenvalue D ψ a).im ^ 2 = ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 4 := by
    rw [hre, hnormR] at hre_im
    linarith
  have hpos : 0 ≤ (q : ℝ) - 2 * Real.sqrt (q : ℝ) := le_of_lt (sub_two_mul_sqrt_pos hq5)
  have him_sq' :
      (cayleyEigenvalue D ψ a).im ^ 2 =
        (Real.sqrt ((q : ℝ) - 2 * Real.sqrt (q : ℝ)) / 2) ^ 2 := by
    rw [him_sq, div_pow, Real.sq_sqrt hpos]
    norm_num
  refine ⟨hnorm, him_sq, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq' with him | him
  · left
    apply Complex.ext
    · simp [hre, canonicalEigenvalue1Pos_def]
    · simp [him, canonicalEigenvalue1Pos_def]
  · right
    apply Complex.ext
    · simp [hre, canonicalEigenvalue1Neg_def]
    · simp [him, canonicalEigenvalue1Neg_def]
      ring

/-- **Equations (`\ref{eq:eigen3}`), (`\ref{eq:real2}`), and (`\ref{eq:eigenfinal}`,
`main.tex:323-376`), second branch**: when `∑ s ∈ S_D, ψ (a * s) = (-√q - 1) / 2`, we have
`‖cayleyEigenvalue D ψ a‖ = (√q + 1) / 2`,
`(cayleyEigenvalue D ψ a).im ^ 2 = (q + 2√q) / 4`, and
`cayleyEigenvalue D ψ a ∈ {canonicalEigenvalue2Pos q, canonicalEigenvalue2Neg q}`. -/
theorem cayleyEigenvalue_branch_two {D : Finset F}
    (hmod : Fintype.card F % 4 = 1) (hq5 : 5 ≤ Fintype.card F)
    (hskew : IsSkewPartition D)
    (hads : IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) D)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0)
    (hsumS : ∑ s ∈ almostDiffBaseSet ((Fintype.card F - 5) / 4) D, ψ (a * s) =
      (-(Real.sqrt (Fintype.card F) : ℂ) - 1) / 2) :
    let q := Fintype.card F
    ‖cayleyEigenvalue D ψ a‖ = (Real.sqrt (q : ℝ) + 1) / 2 ∧
      (cayleyEigenvalue D ψ a).im ^ 2 = ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 4 ∧
      (cayleyEigenvalue D ψ a = canonicalEigenvalue2Pos q ∨
        cayleyEigenvalue D ψ a = canonicalEigenvalue2Neg q) := by
  set q := Fintype.card F
  have hnormC := norm_cayleyEigenvalue_sq_of_almostDifferenceSet hmod hq5 hads hψ ha
  rw [hsumS] at hnormC
  have hnormR : ‖cayleyEigenvalue D ψ a‖ ^ 2 = ((q : ℝ) + 2 * Real.sqrt (q : ℝ) + 1) / 4 := by
    have hre := congrArg Complex.re hnormC
    simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re,
      Complex.one_re] at hre
    linarith
  have hsq_sqrt : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hnorm_sq : ‖cayleyEigenvalue D ψ a‖ ^ 2 = ((Real.sqrt (q : ℝ) + 1) / 2) ^ 2 := by
    rw [hnormR]
    linear_combination -hsq_sqrt / 4
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hnorm : ‖cayleyEigenvalue D ψ a‖ = (Real.sqrt (q : ℝ) + 1) / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm_sq with h1 | h2
    · exact h1
    · have : 0 ≤ ‖cayleyEigenvalue D ψ a‖ := norm_nonneg _
      linarith
  have hre : (cayleyEigenvalue D ψ a).re = -1 / 2 := re_cayleyEigenvalue hskew hψ ha
  have hre_im : (cayleyEigenvalue D ψ a).re ^ 2 + (cayleyEigenvalue D ψ a).im ^ 2 =
      ‖cayleyEigenvalue D ψ a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him_sq : (cayleyEigenvalue D ψ a).im ^ 2 = ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 4 := by
    rw [hre, hnormR] at hre_im
    linarith
  have hpos : 0 ≤ (q : ℝ) + 2 * Real.sqrt (q : ℝ) := le_of_lt (add_two_mul_sqrt_pos hq5)
  have him_sq' :
      (cayleyEigenvalue D ψ a).im ^ 2 =
        (Real.sqrt ((q : ℝ) + 2 * Real.sqrt (q : ℝ)) / 2) ^ 2 := by
    rw [him_sq, div_pow, Real.sq_sqrt hpos]
    norm_num
  refine ⟨hnorm, him_sq, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq' with him | him
  · left
    apply Complex.ext
    · simp [hre, canonicalEigenvalue2Pos_def]
    · simp [him, canonicalEigenvalue2Pos_def]
  · right
    apply Complex.ext
    · simp [hre, canonicalEigenvalue2Neg_def]
    · simp [him, canonicalEigenvalue2Neg_def]
      ring

omit [DecidableEq F] in
private lemma prod_coset_cayleyEigenvalue {D C : Finset F} {ψ : AddChar F ℂ} {z : ℂ}
    (hcardC : #C = (Fintype.card F - 1) / 2)
    (hnegC : ∀ a : F, -a ∈ C ↔ a ∈ C)
    (hz : z ≠ starRingEnd ℂ z)
    (hval : ∀ a ∈ C, cayleyEigenvalue D ψ a = z ∨ cayleyEigenvalue D ψ a = starRingEnd ℂ z) :
    ∏ a ∈ C, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
      (Polynomial.X - Polynomial.C z) ^ ((Fintype.card F - 1) / 4) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ ((Fintype.card F - 1) / 4) := by
  classical
  set Cpos := C.filter fun a ↦ cayleyEigenvalue D ψ a = z
  set Cneg := C.filter fun a ↦ cayleyEigenvalue D ψ a = starRingEnd ℂ z
  have hdisj : Disjoint Cpos Cneg := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    exact hz (h1.symm.trans h2)
  have hunion : Cpos ∪ Cneg = C := by
    ext a
    simp only [Cpos, Cneg, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun ha ↦ (hval a ha).elim (fun h1 ↦ Or.inl ⟨ha, h1⟩) (fun h2 ↦ Or.inr ⟨ha, h2⟩)⟩
  have hbij : #Cpos = #Cneg := by
    refine Finset.card_bij (fun a _ ↦ -a) ?_ ?_ ?_
    · intro a ha
      rw [mem_filter] at ha ⊢
      exact ⟨(hnegC a).mpr ha.1, by rw [cayleyEigenvalue_neg, ha.2]⟩
    · intro a₁ _ a₂ _ h
      exact neg_inj.mp h
    · intro b hb
      rw [mem_filter] at hb
      refine ⟨-b, mem_filter.mpr ⟨(hnegC b).mpr hb.1, ?_⟩, neg_neg b⟩
      rw [cayleyEigenvalue_neg, hb.2, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hcard_union := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, hcardC, ← hbij] at hcard_union
  have hcard_pos : #Cpos = (Fintype.card F - 1) / 4 := by omega
  have hcard_neg : #Cneg = (Fintype.card F - 1) / 4 := hbij ▸ hcard_pos
  rw [← hunion, prod_union hdisj]
  have hprod_pos :
      ∏ a ∈ Cpos, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
        (Polynomial.X - Polynomial.C z) ^ ((Fintype.card F - 1) / 4) := by
    calc
      ∏ a ∈ Cpos, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          ∏ _a ∈ Cpos, (Polynomial.X - Polynomial.C z) := by
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        rw [(mem_filter.mp ha).2]
      _ = (Polynomial.X - Polynomial.C z) ^ ((Fintype.card F - 1) / 4) := by
        rw [prod_const, hcard_pos]
  have hprod_neg :
      ∏ a ∈ Cneg, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ ((Fintype.card F - 1) / 4) := by
    calc
      ∏ a ∈ Cneg, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          ∏ _a ∈ Cneg, (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        rw [(mem_filter.mp ha).2]
      _ = (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ ((Fintype.card F - 1) / 4) := by
        rw [prod_const, hcard_neg]
  rw [hprod_pos, hprod_neg]

/-- **Canonical Characteristic Polynomial of $\mathrm{Cay}(\mathbb{F}_q^+, D)$
(`main.tex:379-381`)**: when $q = \mathrm{card}(F) \equiv 5 \pmod 8$, $(D, -D)$ is a skew partition
of $\mathbb{F}_q^\times$, $D$ is a $(q, (q-1)/2, (q-5)/4)$-almost difference set of
$\mathbb{F}_q^+$ with base set $S_D \in \{C_0^{(2)}, C_1^{(2)}\}$, the characteristic polynomial
of the complex adjacency matrix of $\mathrm{Cay}(\mathbb{F}_q^+, D)$ is the canonical polynomial
with roots $\frac{q-1}{2}$ (multiplicity $1$) and
$\frac{-1 \pm i\sqrt{q - 2\sqrt{q}}}{2}, \frac{-1 \pm i\sqrt{q + 2\sqrt{q}}}{2}$
(each with multiplicity $m = \frac{q-1}{4}$). -/
theorem charpoly_adjMatrix_of_almostDifferenceSet_coset {g : F}
    {D : Finset F} (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g)
    (hskew : IsSkewPartition D)
    (hads : IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) D)
    (hSD : almostDiffBaseSet ((Fintype.card F - 5) / 4) D = cyclotomicCoset g 2 0 ∨
      almostDiffBaseSet ((Fintype.card F - 5) / 4) D = cyclotomicCoset g 2 1) :
    let q := Fintype.card F
    let m := (q - 1) / 4
    ((cayleyDigraph F D).adjMatrix ℂ).charpoly =
      (Polynomial.X - Polynomial.C (canonicalEigenvalue0 q)) *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue1Pos q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue1Neg q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue2Pos q)) ^ m *
        (Polynomial.X - Polynomial.C (canonicalEigenvalue2Neg q)) ^ m := by
  set q := Fintype.card F
  set m := (q - 1) / 4
  have hmod4 : q % 4 = 1 := card_mod_four_eq_one_of_card_mod_eight_eq_five hmod
  have hodd : Odd q := odd_card_of_card_mod_four_eq_one hmod4
  have hq5 : 5 ≤ q := by omega
  obtain ⟨ψ, hψ, _⟩ := exists_isPrimitive_addChar_gaussSum_eq_sqrt hmod4
  rw [charpoly_adjMatrix_cayleyDigraph hψ]
  rw [← mul_prod_erase (univ : Finset F)
    (fun a ↦ Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) (mem_univ (0 : F))]
  rw [cayleyEigenvalue_zero_of_isSkewPartition hskew ψ]
  rw [← cyclotomicCoset_two_zero_union_one hg hodd,
    prod_union (disjoint_cyclotomicCoset_two hg hodd)]
  have h0_ne : ∀ a ∈ cyclotomicCoset g 2 0, a ≠ 0 :=
    fun a ha h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 2 0 (h0 ▸ ha)
  have h1_ne : ∀ a ∈ cyclotomicCoset g 2 1, a ≠ 0 :=
    fun a ha h0 ↦ zero_notMem_cyclotomicCoset hg.ne_zero 2 1 (h0 ▸ ha)
  have hz1 : canonicalEigenvalue1Pos q ≠ starRingEnd ℂ (canonicalEigenvalue1Pos q) := by
    rw [conj_canonicalEigenvalue1Pos]
    exact canonicalEigenvalue1Pos_ne_neg hq5
  have hz2 : canonicalEigenvalue2Pos q ≠ starRingEnd ℂ (canonicalEigenvalue2Pos q) := by
    rw [conj_canonicalEigenvalue2Pos]
    exact canonicalEigenvalue2Pos_ne_neg hq5
  rcases sum_quadraticCoset_dichotomy hg hmod4 hψ hSD with ⟨hC0, hC1⟩ | ⟨hC1, hC0⟩
  · have hprod0 :
        ∏ a ∈ cyclotomicCoset g 2 0, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          (Polynomial.X - Polynomial.C (canonicalEigenvalue1Pos q)) ^ m *
            (Polynomial.X - Polynomial.C (canonicalEigenvalue1Neg q)) ^ m := by
      have hp := prod_coset_cayleyEigenvalue (card_cyclotomicCoset_two_zero g hodd)
        (neg_mem_cyclotomicCoset_two_zero_iff g hmod4) hz1 fun a ha ↦ by
        rw [conj_canonicalEigenvalue1Pos]
        exact (cayleyEigenvalue_branch_one hmod4 hq5 hskew hads hψ (h0_ne a ha) (hC0 a ha)).2.2
      rwa [conj_canonicalEigenvalue1Pos] at hp
    have hprod1 :
        ∏ a ∈ cyclotomicCoset g 2 1, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          (Polynomial.X - Polynomial.C (canonicalEigenvalue2Pos q)) ^ m *
            (Polynomial.X - Polynomial.C (canonicalEigenvalue2Neg q)) ^ m := by
      have hp := prod_coset_cayleyEigenvalue (card_cyclotomicCoset_two_one hg.ne_zero hodd)
        (neg_mem_cyclotomicCoset_two_one_iff hg hmod4) hz2 fun a ha ↦ by
        rw [conj_canonicalEigenvalue2Pos]
        exact (cayleyEigenvalue_branch_two hmod4 hq5 hskew hads hψ (h1_ne a ha) (hC1 a ha)).2.2
      rwa [conj_canonicalEigenvalue2Pos] at hp
    rw [hprod0, hprod1]
    ring
  · have hprod1 :
        ∏ a ∈ cyclotomicCoset g 2 1, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          (Polynomial.X - Polynomial.C (canonicalEigenvalue1Pos q)) ^ m *
            (Polynomial.X - Polynomial.C (canonicalEigenvalue1Neg q)) ^ m := by
      have hp := prod_coset_cayleyEigenvalue (card_cyclotomicCoset_two_one hg.ne_zero hodd)
        (neg_mem_cyclotomicCoset_two_one_iff hg hmod4) hz1 fun a ha ↦ by
        rw [conj_canonicalEigenvalue1Pos]
        exact (cayleyEigenvalue_branch_one hmod4 hq5 hskew hads hψ (h1_ne a ha) (hC1 a ha)).2.2
      rwa [conj_canonicalEigenvalue1Pos] at hp
    have hprod0 :
        ∏ a ∈ cyclotomicCoset g 2 0, (Polynomial.X - Polynomial.C (cayleyEigenvalue D ψ a)) =
          (Polynomial.X - Polynomial.C (canonicalEigenvalue2Pos q)) ^ m *
            (Polynomial.X - Polynomial.C (canonicalEigenvalue2Neg q)) ^ m := by
      have hp := prod_coset_cayleyEigenvalue (card_cyclotomicCoset_two_zero g hodd)
        (neg_mem_cyclotomicCoset_two_zero_iff g hmod4) hz2 fun a ha ↦ by
        rw [conj_canonicalEigenvalue2Pos]
        exact (cayleyEigenvalue_branch_two hmod4 hq5 hskew hads hψ (h0_ne a ha) (hC0 a ha)).2.2
      rwa [conj_canonicalEigenvalue2Pos] at hp
    rw [hprod0, hprod1]
    ring

/-- **Canonical Eigenvalue Multiset of $\mathrm{Cay}(\mathbb{F}_q^+, D)$
(`main.tex:85-90, 379-381`)**: under the hypotheses of
`charpoly_adjMatrix_of_almostDifferenceSet_coset`, the multiset of roots of the characteristic
polynomial of `(cayleyDigraph F D).adjMatrix ℂ` consists of `canonicalEigenvalue0 q` (with
multiplicity `1`) and `canonicalEigenvalue1Pos q`, `canonicalEigenvalue1Neg q`,
`canonicalEigenvalue2Pos q`, `canonicalEigenvalue2Neg q` (each with multiplicity
`m = (q - 1) / 4`). -/
theorem roots_charpoly_adjMatrix_of_almostDifferenceSet_coset {g : F}
    {D : Finset F} (hmod : Fintype.card F % 8 = 5) (hg : IsPrimitiveElement g)
    (hskew : IsSkewPartition D)
    (hads : IsAlmostDifferenceSet (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) D)
    (hSD : almostDiffBaseSet ((Fintype.card F - 5) / 4) D = cyclotomicCoset g 2 0 ∨
      almostDiffBaseSet ((Fintype.card F - 5) / 4) D = cyclotomicCoset g 2 1) :
    let q := Fintype.card F
    let m := (q - 1) / 4
    ((cayleyDigraph F D).adjMatrix ℂ).charpoly.roots =
      {canonicalEigenvalue0 q} +
        Multiset.replicate m (canonicalEigenvalue1Pos q) +
        Multiset.replicate m (canonicalEigenvalue1Neg q) +
        Multiset.replicate m (canonicalEigenvalue2Pos q) +
        Multiset.replicate m (canonicalEigenvalue2Neg q) := by
  dsimp only
  rw [charpoly_adjMatrix_of_almostDifferenceSet_coset hmod hg hskew hads hSD]
  have hne0 : (Polynomial.X - Polynomial.C (canonicalEigenvalue0 (Fintype.card F))) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hne1P :
      (Polynomial.X - Polynomial.C (canonicalEigenvalue1Pos (Fintype.card F))) ^
        ((Fintype.card F - 1) / 4) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne1N :
      (Polynomial.X - Polynomial.C (canonicalEigenvalue1Neg (Fintype.card F))) ^
        ((Fintype.card F - 1) / 4) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne2P :
      (Polynomial.X - Polynomial.C (canonicalEigenvalue2Pos (Fintype.card F))) ^
        ((Fintype.card F - 1) / 4) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne2N :
      (Polynomial.X - Polynomial.C (canonicalEigenvalue2Neg (Fintype.card F))) ^
        ((Fintype.card F - 1) / 4) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne0 hne1P)
      hne1N) hne2P) hne2N),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne0 hne1P) hne1N) hne2P),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne0 hne1P) hne1N),
    Polynomial.roots_mul (mul_ne_zero hne0 hne1P)]
  simp [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

end CayleySpectrum

end Papers.arxiv_2502_12090

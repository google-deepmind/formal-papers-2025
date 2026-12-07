module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05009.AffineDim
public import Papers.arxiv_2509_05009.SymmetricModel

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Perm

/-!
# Partition Metapolynomial and Characteristic-Two Border Lower Bounds

Formalization of the partition metapolynomial framework and Claims 3.5 and 3.6 of Ian Orzel,
*"Computing the Elementary Symmetric Polynomials in Positive Characteristics"*
(`arXiv:2509.05009v3`):

* Partition metapolynomial `partitionMetapoly` and its vanishing on sums of `m` reducible
  degree-`(p + 1)` polynomials plus `(p + 1)`-th powers of linear forms whenever `m * (p - 1) < ℓ`,
  in both exact and border settings (`partitionMetapoly_sum_reducibles_eq_zero`,
  `pos_char_not_border_sum_reducibles`).
* Claim 3.5 (`clm:char_two_sym`, `char_two_not_in_border_sym`) and Claim 3.6
  (`clm:sum_char_two`, `char_two_not_in_border_sum_sym`).

The odd-characteristic Hessian-rank and Krull-dimension border lower bound (Claim 3.8) and the
main Section 3 theorems (Theorems 1.2 and 1.3) continue in `BorderLowerBound.lean` and
`MainTheorems.lean`.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial

/-! ### Disjoint-block multilinear target polynomial -/

section TargetPolynomial

/-- The multilinear monomial indicator exponent `∑ i ∈ S, single i 1` for a subset `S ⊆ Fin n`. -/
noncomputable def multilinearExp {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

/-- Evaluation of `multilinearExp S` at a coordinate `i`. -/
@[simp] theorem multilinearExp_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    multilinearExp S i = if i ∈ S then 1 else 0 := by
  classical
  simp [multilinearExp, Finsupp.single_apply]

/-- The total degree of `multilinearExp S` equals `S.card`. -/
theorem multilinearExp_degree {n : ℕ} (S : Finset (Fin n)) :
    (multilinearExp S).degree = S.card := by
  classical
  simp [multilinearExp, map_sum, Finsupp.degree_single]

/-- `multilinearExp` is injective on `Finset (Fin n)`. -/
theorem multilinearExp_injective {n : ℕ} :
    Function.Injective (multilinearExp (n := n)) := by
  intro S₁ S₂ h
  ext i
  have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
  simp only [multilinearExp_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

/-- On disjoint sets, `multilinearExp (A ∪ B) = multilinearExp A + multilinearExp B`. -/
theorem multilinearExp_union {n : ℕ} {A B : Finset (Fin n)} (h : Disjoint A B) :
    multilinearExp (A ∪ B) = multilinearExp A + multilinearExp B := by
  classical
  ext i
  simp only [multilinearExp_apply, Finsupp.add_apply, Finset.mem_union]
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.mp h hA
    simp [hA, hB]
  · by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The `i`-th disjoint block of size `d` inside `Fin n` (when `ℓ * d ≤ n`). -/
@[expose] def blockFinset {n d ℓ : ℕ} (h : ℓ * d ≤ n) (i : Fin ℓ) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin d ↦
    ⟨d * i.val + j.val, by
      have hmul : d * i.val + d ≤ ℓ * d := by
        rw [← Nat.mul_succ, Nat.mul_comm ℓ d]
        exact Nat.mul_le_mul_left d i.isLt
      have hj : j.val < d := j.isLt
      omega⟩

/-- Membership characterization of `blockFinset h i`. -/
theorem mem_blockFinset_iff {n d ℓ : ℕ} (h : ℓ * d ≤ n) (i : Fin ℓ) (x : Fin n) :
    x ∈ blockFinset h i ↔ ∃ j : Fin d, d * i.val + j.val = x.val := by
  rw [blockFinset, Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ j, Fin.ext hj⟩

/-- Each disjoint block `blockFinset h i` has cardinality `d`. -/
theorem card_blockFinset {n d ℓ : ℕ} (h : ℓ * d ≤ n) (i : Fin ℓ) :
    (blockFinset h i).card = d := by
  rw [blockFinset, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Fin.ext (by omega)

/-- Distinct blocks `blockFinset h i₁` and `blockFinset h i₂` are disjoint. -/
theorem disjoint_blockFinset {n d ℓ : ℕ} (h : ℓ * d ≤ n) {i₁ i₂ : Fin ℓ} (hne : i₁ ≠ i₂) :
    Disjoint (blockFinset h i₁) (blockFinset h i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hx₂
  have hv := congrArg Fin.val heq
  dsimp at hv
  have h1 : i₁.val < i₂.val ∨ i₂.val < i₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases h1 with hlt | hgt
  · have : d * i₁.val + d ≤ d * i₂.val := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d hlt
    omega
  · have : d * i₂.val + d ≤ d * i₁.val := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d hgt
    omega

/-- The disjoint-monomial target polynomial `∑_{i=0}^{ℓ-1} ∏_{j=0}^{d-1} x_{d·i + j}` in
`MvPolynomial (Fin n) F` (`main.tex`, Claims 3.5, 3.6, and 3.8). -/
@[expose] noncomputable def disjointBlocksPoly (F : Type*) [CommSemiring F] {n d ℓ : ℕ}
    (h : ℓ * d ≤ n) : MvPolynomial (Fin n) F :=
  ∑ i : Fin ℓ, ∏ x ∈ blockFinset h i, X x

/-- Expansion of `disjointBlocksPoly F h` as a sum of block monomials. -/
theorem disjointBlocksPoly_eq_sum (F : Type*) [CommSemiring F] {n d ℓ : ℕ}
    (h : ℓ * d ≤ n) :
    disjointBlocksPoly F h = ∑ i : Fin ℓ, ∏ x ∈ blockFinset h i, X x :=
  rfl

/-- `disjointBlocksPoly` commutes with coefficient ring homomorphisms `φ : F →+* K`. -/
theorem map_disjointBlocksPoly {F K : Type*} [CommSemiring F] [CommSemiring K] (φ : F →+* K)
    {n d ℓ : ℕ} (h : ℓ * d ≤ n) :
    MvPolynomial.map φ (disjointBlocksPoly F h) = disjointBlocksPoly K h := by
  simp only [disjointBlocksPoly, map_sum, map_prod, map_X]

/-- `disjointBlocksPoly F h` is homogeneous of degree `d`. -/
theorem isHomogeneous_disjointBlocksPoly (F : Type*) [CommSemiring F] {n d ℓ : ℕ}
    (h : ℓ * d ≤ n) :
    (disjointBlocksPoly F h).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have hc := card_blockFinset h i
  simpa [hc] using IsHomogeneous.prod (blockFinset h i) (fun x ↦ (X x : MvPolynomial (Fin n) F))
    (fun _ ↦ 1) (fun x _ ↦ isHomogeneous_X F x)

/-- Multilinear coefficients of `disjointBlocksPoly F h` indicate membership in the block family. -/
theorem coeff_disjointBlocksPoly_multilinear {F : Type*} [CommSemiring F] {n d ℓ : ℕ}
    (h : ℓ * d ≤ n) (hd : 1 ≤ d) (S : Finset (Fin n)) :
    (disjointBlocksPoly F h).coeff (multilinearExp S) =
      if ∃ i : Fin ℓ, S = blockFinset h i then 1 else 0 := by
  classical
  have hprod_mon : ∀ T : Finset (Fin n),
      (∏ x ∈ T, (X x : MvPolynomial (Fin n) F)) = monomial (multilinearExp T) 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [multilinearExp, monomial_zero']
    | insert a s has ih =>
      rw [Finset.prod_insert has, ih, X, monomial_mul_monomial, one_mul]
      congr 1
      simp [multilinearExp, Finset.sum_insert has]
  simp only [disjointBlocksPoly, hprod_mon, coeff_sum, coeff_monomial]
  by_cases hex : ∃ i : Fin ℓ, S = blockFinset h i
  · obtain ⟨i₀, rfl⟩ := hex
    have hhex : ∃ i : Fin ℓ, blockFinset h i₀ = blockFinset h i := ⟨i₀, rfl⟩
    simp only [hhex, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      have hne_set : blockFinset h i ≠ blockFinset h i₀ := by
        intro heq
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_blockFinset h i]; omega)
        have hx0 : x ∈ blockFinset h i₀ := heq ▸ hx
        exact Finset.disjoint_left.mp (disjoint_blockFinset h hne) hx hx0
      have hne_exp : multilinearExp (blockFinset h i) ≠ multilinearExp (blockFinset h i₀) :=
        fun heq ↦ hne_set (multilinearExp_injective heq)
      simp only [hne_exp, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne_exp : multilinearExp (blockFinset h i) ≠ multilinearExp S :=
      fun heq ↦ hex ⟨i, (multilinearExp_injective heq).symm⟩
    simp only [hne_exp, ↓reduceIte]

end TargetPolynomial

/-! ### Partition metapolynomial engine (Claims 3.5, 3.6, and general `m`-reducible bound) -/

section Metapolynomial

/-- In characteristic `p` (prime), for any linear form `q`, every multilinear monomial of degree
`p + 1` has coefficient `0` in `q ^ (p + 1)` (`main.tex`, L751 & L843). -/
theorem coeff_multilinear_linear_pow_succ_eq_zero {K : Type*} [CommRing K] {p n : ℕ}
    [hp : Fact p.Prime] [CharP K p] {q : MvPolynomial (Fin n) K} (hq : IsLinearForm q)
    (S : Finset (Fin n)) :
    (q ^ (p + 1)).coeff (multilinearExp S) = 0 := by
  classical
  have hCinj : Function.Injective (algebraMap K (MvPolynomial (Fin n) K)) := by
    simpa [MvPolynomial.algebraMap_eq] using MvPolynomial.C_injective (Fin n) K
  have : CharP (MvPolynomial (Fin n) K) p := charP_of_injective_algebraMap hCinj p
  have hlin : q = ∑ i : Fin n, C (q.coeff (Finsupp.single i 1)) * X i := hq.eq_sum_X
  have hqp : q ^ p = ∑ i : Fin n, C (q.coeff (Finsupp.single i 1) ^ p) * X i ^ p := by
    conv_lhs => rw [hlin]
    rw [sum_pow_char (R := MvPolynomial (Fin n) K) (p := p)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, map_pow]
  have hprod : q ^ (p + 1) =
      (∑ i : Fin n, C (q.coeff (Finsupp.single i 1) ^ p) * X i ^ p) *
        (∑ j : Fin n, C (q.coeff (Finsupp.single j 1)) * X j) := by
    rw [pow_succ]
    exact congrArg₂ (· * ·) hqp hlin
  rw [hprod, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hterm : (C (q.coeff (Finsupp.single i 1) ^ p) * X i ^ p) *
      (C (q.coeff (Finsupp.single j 1)) * X j) =
      monomial (Finsupp.single i p + Finsupp.single j 1)
        (q.coeff (Finsupp.single i 1) ^ p * q.coeff (Finsupp.single j 1)) := by
    rw [X_pow_eq_monomial, X, C_mul_monomial, C_mul_monomial, monomial_mul_monomial]
    ring_nf
  rw [hterm, coeff_monomial]
  have hne : Finsupp.single i p + Finsupp.single j 1 ≠ multilinearExp S := by
    intro heq
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, multilinearExp_apply] at hi
    have hp2 : 2 ≤ p := hp.out.two_le
    split_ifs at hi <;> omega
  simp only [hne, ↓reduceIte]

/-- The set `P_d[n]` of partitions of `Fin n` into blocks of uniform size `d`. -/
def uniformPartitions (n d : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun I : Finset (Finset (Fin n)) ↦
    I.biUnion id = Finset.univ ∧ (∀ S ∈ I, S.card = d) ∧
      ∀ S ∈ I, ∀ T ∈ I, S ≠ T → Disjoint S T

/-- Membership characterization of `uniformPartitions n d`. -/
theorem mem_uniformPartitions_iff {n d : ℕ} {I : Finset (Finset (Fin n))} :
    I ∈ uniformPartitions n d ↔
      I.biUnion id = Finset.univ ∧ (∀ S ∈ I, S.card = d) ∧
        (I : Set (Finset (Fin n))).PairwiseDisjoint id := by
  simp [uniformPartitions, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]

/-- The partition metapolynomial `∑_{I ∈ P_d[n]} ∏_{S ∈ I} coeff_{x_S}(f)`
(`main.tex`, eq. `eq:char_two_sym` & L910 & L980). -/
noncomputable def partitionMetapoly {K : Type*} [CommSemiring K] (n d : ℕ)
    (f : MvPolynomial (Fin n) K) : K :=
  ∑ I ∈ uniformPartitions n d, ∏ S ∈ I, f.coeff (multilinearExp S)

/-- Multiplying a polynomial by a constant `c` scales `partitionMetapoly n d` by `c ^ ℓ` when
`n = ℓ * d` (`d ≥ 1`). -/
theorem partitionMetapoly_C_mul {K : Type*} [CommSemiring K] {n d ℓ : ℕ} (hd : 1 ≤ d)
    (hn : n = ℓ * d) (c : K) (f : MvPolynomial (Fin n) K) :
    partitionMetapoly n d (C c * f) = c ^ ℓ * partitionMetapoly n d f := by
  classical
  rw [partitionMetapoly, partitionMetapoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [mem_uniformPartitions_iff] at hI
  have hmem := hI
  have hI_card : I.card = ℓ := by
    have hbi := Finset.card_biUnion hmem.2.2
    rw [hmem.1, Finset.card_univ, Fintype.card_fin] at hbi
    have hsum : ∑ S ∈ I, S.card = I.card * d := by
      calc ∑ S ∈ I, S.card = ∑ _S ∈ I, d := Finset.sum_congr rfl hmem.2.1
        _ = I.card * d := by simp
    have hbi' : ℓ * d = I.card * d := hn.symm.trans (hbi.trans hsum)
    exact Nat.eq_of_mul_eq_mul_right (by omega) hbi'.symm
  simp_rw [coeff_C_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hI_card]

/-- `partitionMetapoly` commutes with coefficient ring homomorphisms `φ : R →+* S`. -/
theorem map_partitionMetapoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n d : ℕ) (f : MvPolynomial (Fin n) R) :
    φ (partitionMetapoly n d f) = partitionMetapoly n d (MvPolynomial.map φ f) := by
  simp only [partitionMetapoly, map_sum, map_prod, coeff_map]

/-- If `f` and `g` have the same multilinear coefficients on all `d`-subsets, their
`partitionMetapoly n d` values coincide. -/
theorem partitionMetapoly_congr {K : Type*} [CommSemiring K] {n d : ℕ}
    {f g : MvPolynomial (Fin n) K}
    (h : ∀ S : Finset (Fin n), S.card = d →
      f.coeff (multilinearExp S) = g.coeff (multilinearExp S)) :
    partitionMetapoly n d f = partitionMetapoly n d g := by
  classical
  refine Finset.sum_congr rfl fun I hI ↦ Finset.prod_congr rfl fun S hS ↦ ?_
  rw [mem_uniformPartitions_iff] at hI
  exact h S (hI.2.1 S hS)

/-- `partitionMetapoly` on `disjointBlocksPoly K (le_of_eq hn.symm)` equals `1` (for `d ≥ 1`). -/
theorem partitionMetapoly_disjointBlocksPoly {K : Type*} [CommSemiring K] {n d ℓ : ℕ}
    (hd : 1 ≤ d) (hn : n = ℓ * d) :
    partitionMetapoly n d (disjointBlocksPoly K (le_of_eq hn.symm)) = 1 := by
  classical
  let hle : ℓ * d ≤ n := le_of_eq hn.symm
  let I₀ : Finset (Finset (Fin n)) := Finset.univ.image (blockFinset hle)
  have hI₀_mem : I₀ ∈ uniformPartitions n d := by
    rw [mem_uniformPartitions_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [I₀, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
        iff_true]
      let i : Fin ℓ := ⟨x.val / d, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn]; exact x.isLt)⟩
      let j : Fin d := ⟨x.val % d, Nat.mod_lt _ (by omega)⟩
      refine ⟨blockFinset hle i, ⟨i, rfl⟩, ?_⟩
      rw [blockFinset, Finset.mem_image]
      exact ⟨j, Finset.mem_univ _, Fin.ext (by dsimp [i, j]; exact Nat.div_add_mod x.val d)⟩
    · intro S hS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
      exact card_blockFinset hle i
    · intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hS₂
      exact disjoint_blockFinset hle fun h ↦ hne (h ▸ rfl)
  rw [partitionMetapoly, Finset.sum_eq_single I₀]
  · refine Finset.prod_eq_one fun S hS ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    have hcoeff : (disjointBlocksPoly K hle).coeff (multilinearExp (blockFinset hle i)) = 1 := by
      have hprod_mon : ∀ T : Finset (Fin n),
          (∏ x ∈ T, (X x : MvPolynomial (Fin n) K)) = monomial (multilinearExp T) 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [multilinearExp, monomial_zero']
        | insert a s has ih =>
          rw [Finset.prod_insert has, ih, X, monomial_mul_monomial, one_mul]
          congr 1
          simp [multilinearExp, Finset.sum_insert has]
      simp only [disjointBlocksPoly, hprod_mon, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        have hne_set : blockFinset hle i' ≠ blockFinset hle i := by
          intro heq
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_blockFinset hle i']; omega)
          exact Finset.disjoint_left.mp (disjoint_blockFinset hle hne) hx (heq ▸ hx)
        have hne_exp : multilinearExp (blockFinset hle i') ≠ multilinearExp (blockFinset hle i) :=
          fun h ↦ hne_set (multilinearExp_injective h)
        simp only [hne_exp, ↓reduceIte]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    exact hcoeff
  · intro I hI hIne
    -- Since `I ≠ I₀` and both partition `Fin n` into `ℓ` blocks of size `d`,
    -- some `S ∈ I` is not in `I₀`.
    have hex : ∃ S ∈ I, S ∉ I₀ := by
      by_contra hall; push Not at hall
      have hsub : I ⊆ I₀ := hall
      rw [mem_uniformPartitions_iff] at hI
      have hmem := hI
      have hI_card : I.card = ℓ := by
        have hbi := Finset.card_biUnion hmem.2.2
        rw [hmem.1, Finset.card_univ, Fintype.card_fin] at hbi
        have hsum : ∑ S ∈ I, S.card = I.card * d := by
          calc ∑ S ∈ I, S.card = ∑ _S ∈ I, d := Finset.sum_congr rfl hmem.2.1
            _ = I.card * d := by simp
        have hbi' : ℓ * d = I.card * d := hn.symm.trans (hbi.trans hsum)
        exact Nat.eq_of_mul_eq_mul_right (by omega) hbi'.symm
      have hI₀_card : I₀.card = ℓ := by
        dsimp only [I₀]
        rw [Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ heq
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_blockFinset hle i₁]; omega)
          exact Finset.disjoint_left.mp (disjoint_blockFinset hle hne) hx (heq ▸ hx)
      exact hIne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨S, hSI, hSnI₀⟩ := hex
    refine Finset.prod_eq_zero hSI ?_
    have hprod_mon : ∀ T : Finset (Fin n),
        (∏ x ∈ T, (X x : MvPolynomial (Fin n) K)) = monomial (multilinearExp T) 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [multilinearExp, monomial_zero']
      | insert a s has ih =>
        rw [Finset.prod_insert has, ih, X, monomial_mul_monomial, one_mul]
        congr 1
        simp [multilinearExp, Finset.sum_insert has]
    simp only [disjointBlocksPoly, hprod_mon, coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : blockFinset hle i ≠ S := fun h ↦
      hSnI₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have hne_exp : multilinearExp (blockFinset hle i) ≠ multilinearExp S :=
      fun h ↦ hne (multilinearExp_injective h)
    simp only [hne_exp, ↓reduceIte]
  · intro hnot; exact (hnot hI₀_mem).elim

/-- Border specialization of `partitionMetapoly`: if `BorderApprox P f` and
`partitionMetapoly n d P = 0` in `RatFunc F` (with `n = ℓ * d`, `1 ≤ d`), then
`partitionMetapoly n d f = 0` in `F`. -/
theorem partitionMetapoly_eq_zero_of_borderApprox {F : Type*} [Field F] {n d ℓ : ℕ}
    (hd : 1 ≤ d) (hn : n = ℓ * d) {P : MvPolynomial (Fin n) (RatFunc F)}
    {f : MvPolynomial (Fin n) F} (hB : BorderApprox P f) (hP : partitionMetapoly n d P = 0) :
    partitionMetapoly n d f = 0 := by
  obtain ⟨N, Q, rfl⟩ := hB
  -- Factor `P = C (X^N) * map (algebraMap F[ε] F(ε)) (f_ε + ε * Q)`.
  let fQ : MvPolynomial (Fin n) (Polynomial F) :=
    MvPolynomial.map Polynomial.C f + C Polynomial.X * Q
  have hP_eq : C (RatFunc.X ^ N) * MvPolynomial.map (algebraMap F (RatFunc F)) f +
      C (RatFunc.X ^ (N + 1)) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) Q =
      C (RatFunc.X ^ N) * MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) fQ := by
    simp only [fQ, map_add, map_mul, map_C, MvPolynomial.map_map, mul_add]
    congr 1
    rw [← mul_assoc, ← map_mul, RatFunc.algebraMap_X, ← pow_succ]
  rw [hP_eq, partitionMetapoly_C_mul hd hn, ← map_partitionMetapoly] at hP
  have hX_ne : (RatFunc.X : RatFunc F) ^ ℓ ≠ 0 := pow_ne_zero ℓ RatFunc.X_ne_zero
  have hXN_ne : ((RatFunc.X : RatFunc F) ^ N) ^ ℓ ≠ 0 :=
    pow_ne_zero ℓ (pow_ne_zero N RatFunc.X_ne_zero)
  have hmap0 : algebraMap (Polynomial F) (RatFunc F) (partitionMetapoly n d fQ) = 0 :=
    (mul_eq_zero.mp hP).resolve_left hXN_ne
  have hfQ0 : partitionMetapoly n d fQ = 0 :=
    (RatFunc.algebraMap_injective F) (by simpa using hmap0)
  -- Evaluate `partitionMetapoly n d fQ = 0` at `ε = 0`.
  have hev := congrArg (Polynomial.eval (0 : F)) hfQ0
  rw [Polynomial.eval_zero] at hev
  have hev_map : Polynomial.evalRingHom (0 : F) (partitionMetapoly n d fQ) =
      partitionMetapoly n d (MvPolynomial.map (Polynomial.evalRingHom (0 : F)) fQ) :=
    map_partitionMetapoly (Polynomial.evalRingHom (0 : F)) n d fQ
  have hfQ_at_0 : MvPolynomial.map (Polynomial.evalRingHom (0 : F)) fQ = f := by
    simp only [fQ, map_add, map_mul, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      map_zero, zero_mul, add_zero, MvPolynomial.map_map]
    have hcomp : (Polynomial.evalRingHom (0 : F)).comp Polynomial.C = RingHom.id F := by
      ext a; simp
    rw [hcomp, MvPolynomial.map_id]
  rw [← Polynomial.coe_evalRingHom, hev_map, hfQ_at_0] at hev
  exact hev

/-- Coefficient of a multilinear monomial `multilinearExp S` in a product `a * b` of homogeneous
polynomials of degrees `d₁, d₂` (`d₁ + d₂ = S.card`). -/
private theorem coeff_mul_multilinearExp {K : Type*} [CommSemiring K] {n d₁ d₂ : ℕ}
    {a b : MvPolynomial (Fin n) K} (ha : a.IsHomogeneous d₁) (hb : b.IsHomogeneous d₂)
    (S : Finset (Fin n)) (_hS : S.card = d₁ + d₂) :
    (a * b).coeff (multilinearExp S) =
      ∑ A ∈ S.powersetCard d₁, a.coeff (multilinearExp A) * b.coeff (multilinearExp (S \ A)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  -- Every pair `(u, v) ∈ antidiagonal (multilinearExp S)` with `a.coeff u ≠ 0` and `b.coeff v ≠ 0`
  -- corresponds bijectively to `A ∈ S.powersetCard d₁` via
  -- `u = multilinearExp A`, `v = multilinearExp (S \ A)`.
  let f_pair : Finset (Fin n) → (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
    fun A ↦ (multilinearExp A, multilinearExp (S \ A))
  rw [← Finset.sum_subset (s₁ := (S.powersetCard d₁).image f_pair)]
  · rw [Finset.sum_image]
    intro A₁ _ A₂ _ heq
    exact multilinearExp_injective (Prod.mk.inj heq).1
  · intro p hp
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_antidiagonal]
    have hsub := (Finset.mem_powersetCard.mp hA).1
    rw [← multilinearExp_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  · intro p hp hp_nmem
    by_cases ha0 : a.coeff p.1 = 0
    · rw [ha0, zero_mul]
    · by_cases hb0 : b.coeff p.2 = 0
      · rw [hb0, mul_zero]
      · exfalso
        have hsum := Finset.mem_antidiagonal.mp hp
        have hu_deg : p.1.degree = d₁ := by
          rw [Finsupp.degree_eq_weight_one]; exact ha ha0
        have hv_deg : p.2.degree = d₂ := by
          rw [Finsupp.degree_eq_weight_one]; exact hb hb0
        have hle1 : ∀ i, p.1 i ≤ if i ∈ S then 1 else 0 := fun i ↦ by
          have := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hsum
          simp only [Finsupp.add_apply, multilinearExp_apply] at this
          omega
        let A : Finset (Fin n) := Finset.univ.filter fun i ↦ p.1 i = 1
        have hA_sub : A ⊆ S := by
          intro i hi
          have h1 : p.1 i = 1 := (Finset.mem_filter.mp hi).2
          have hle := hle1 i
          by_contra hni
          simp only [hni, ↓reduceIte] at hle
          omega
        have hp1_eq : p.1 = multilinearExp A := by
          ext i
          rw [multilinearExp_apply]
          have hle := hle1 i
          by_cases h1 : p.1 i = 1
          · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
            simp only [hiA, ↓reduceIte, h1]
          · have hiA : i ∉ A := by simp [A, h1]
            simp only [hiA, ↓reduceIte]
            split_ifs at hle <;> omega
        have hp2_eq : p.2 = multilinearExp (S \ A) := by
          ext i
          have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hsum
          simp only [Finsupp.add_apply, hp1_eq, multilinearExp_apply, Finset.mem_sdiff] at hi ⊢
          by_cases hiS : i ∈ S <;> by_cases hiA : i ∈ A
          · simp_all
          · simp_all
          · exact (hiS (hA_sub hiA)).elim
          · simp_all
        have hA_card : A.card = d₁ := by
          rw [← multilinearExp_degree A, ← hp1_eq, hu_deg]
        exact hp_nmem (Finset.mem_image.mpr
          ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩, Prod.ext hp1_eq.symm hp2_eq.symm⟩)

/-- **Metapolynomial vanishing theorem** (`main.tex`, Claims 3.5, 3.6, and proof of Claim 3.8):
in characteristic `p` (prime), if `n = ℓ * (p + 1)` and `m * (p - 1) < ℓ`, then for any `m`
reducible homogeneous degree-`(p + 1)` polynomials `g₁, …, g_m ∈ K[x₁,…,xₙ]`,
`partitionMetapoly n (p + 1) (∑ t, g t) = 0`. -/
theorem partitionMetapoly_sum_reducibles_eq_zero {K : Type*} [CommRing K] {p n ℓ m : ℕ}
    [hp : Fact p.Prime] [CharP K p] (hn : n = ℓ * (p + 1)) (hℓ : m * (p - 1) < ℓ)
    (g : Fin m → MvPolynomial (Fin n) K)
    (hg : ∀ t : Fin m, IsReducibleHomogeneous (p + 1) (g t)) :
    partitionMetapoly n (p + 1) (∑ t : Fin m, g t) = 0 := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  choose d₁ d₂ hd₁ hd₂ hd12 a b ha hb hgeq using hg
  -- Rewrite each multilinear coefficient `(∑ t, g t).coeff (multilinearExp S)` as a sum over
  -- `Σ t : Fin m, S.powersetCard (d₁ t)`.
  have hcoeff_S : ∀ S : Finset (Fin n), S.card = p + 1 →
      (∑ t : Fin m, g t).coeff (multilinearExp S) =
        ∑ x ∈ (Finset.univ : Finset (Fin m)).sigma (fun t ↦ S.powersetCard (d₁ t)),
          (a x.1).coeff (multilinearExp x.2) * (b x.1).coeff (multilinearExp (S \ x.2)) := by
    intro S hS
    rw [coeff_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hgeq t, coeff_mul_multilinearExp (ha t) (hb t) S (by rw [hS, hd12 t])]
  -- Define the type of expanded choices `(I, ch)` where `I ∈ uniformPartitions n (p + 1)` and
  -- `ch : ∀ S ∈ I, Σ t : Fin m, S.powersetCard (d₁ t)`.
  let Choice (I : Finset (Finset (Fin n))) : Finset (∀ S ∈ I, Σ t : Fin m, Finset (Fin n)) :=
    Finset.pi I fun S ↦ (Finset.univ : Finset (Fin m)).sigma fun t ↦ S.powersetCard (d₁ t)
  let Total := (uniformPartitions n (p + 1)).sigma Choice
  let termWeight :
      (Σ I : Finset (Finset (Fin n)), ∀ S ∈ I, Σ t : Fin m, Finset (Fin n)) → K := fun ⟨I, ch⟩ ↦
    ∏ S ∈ I.attach,
      (a (ch S.1 S.2).1).coeff (multilinearExp (ch S.1 S.2).2) *
        (b (ch S.1 S.2).1).coeff (multilinearExp (S.1 \ (ch S.1 S.2).2))
  have hexpand : partitionMetapoly n (p + 1) (∑ t : Fin m, g t) =
      ∑ y ∈ Total, termWeight y := by
    rw [partitionMetapoly, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [mem_uniformPartitions_iff] at hI
    have hcards := hI.2.1
    calc ∏ S ∈ I, (∑ t : Fin m, g t).coeff (multilinearExp S)
        = ∏ S ∈ I, ∑ x ∈ (Finset.univ : Finset (Fin m)).sigma (fun t ↦ S.powersetCard (d₁ t)),
            (a x.1).coeff (multilinearExp x.2) * (b x.1).coeff (multilinearExp (S \ x.2)) :=
          Finset.prod_congr rfl fun S hS ↦ hcoeff_S S (hcards S hS)
      _ = ∑ ch ∈ Choice I, ∏ S ∈ I.attach,
            (a (ch S.1 S.2).1).coeff (multilinearExp (ch S.1 S.2).2) *
              (b (ch S.1 S.2).1).coeff (multilinearExp (S.1 \ (ch S.1 S.2).2)) := by
          rw [Finset.prod_sum]
  rw [hexpand]
  -- Group `Total` by the fiber key `key ⟨I, ch⟩ = (LA, RB)` where for each `t : Fin m`,
  -- `LA t = { A_S | S ∈ I, t_S = t }` and `RB t = { S \ A_S | S ∈ I, t_S = t }`.
  let Key := (Fin m → Finset (Finset (Fin n))) × (Fin m → Finset (Finset (Fin n)))
  let keyOf :
      (Σ I : Finset (Finset (Fin n)), ∀ S ∈ I, Σ t : Fin m, Finset (Fin n)) → Key :=
    fun ⟨I, ch⟩ ↦
      (fun t ↦ (I.attach.filter fun S ↦ (ch S.1 S.2).1 = t).image fun S ↦ (ch S.1 S.2).2,
       fun t ↦ (I.attach.filter fun S ↦ (ch S.1 S.2).1 = t).image fun S ↦ S.1 \ (ch S.1 S.2).2)
  -- Show that every fiber `Total.filter (fun y ↦ keyOf y = k)` has constant weight and cardinality
  -- divisible by `p` (namely `∏ t, (k.1 t).card.factorial`)!
  rw [← Finset.sum_fiberwise_of_maps_to (g := keyOf) (t := Total.image keyOf)
    (fun y hy ↦ Finset.mem_image_of_mem keyOf hy)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨y₀, hy₀_mem, hy₀_key⟩ := Finset.mem_image.mp hk
  -- First prove basic disjointness/cardinality facts on any `y ∈ Total`.
  have hfacts : ∀ y ∈ Total,
      (∀ S₁ S₂ : {S // S ∈ y.1}, S₁ ≠ S₂ →
        Disjoint (y.2 S₁.1 S₁.2).2 (y.2 S₂.1 S₂.2).2 ∧
        Disjoint (S₁.1 \ (y.2 S₁.1 S₁.2).2) (S₂.1 \ (y.2 S₂.1 S₂.2).2)) ∧
      (∀ S : {S // S ∈ y.1},
        ((y.2 S.1 S.2).2).Nonempty ∧ (S.1 \ (y.2 S.1 S.2).2).Nonempty ∧
        (y.2 S.1 S.2).2 ⊆ S.1 ∧
        ((y.2 S.1 S.2).2).card = d₁ (y.2 S.1 S.2).1) ∧
      y.1.card = ℓ := by
    intro ⟨I, ch⟩ hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hI, hch⟩ := hy
    rw [mem_uniformPartitions_iff] at hI
    have hImem := hI
    have hch' : ∀ S (hS : S ∈ I), (ch S hS).2 ∈ S.powersetCard (d₁ (ch S hS).1) := fun S hS ↦ by
      have := Finset.mem_pi.mp hch S hS
      exact (Finset.mem_sigma.mp this).2
    have hI_card : I.card = ℓ := by
      have hbi := Finset.card_biUnion hImem.2.2
      rw [hImem.1, Finset.card_univ, Fintype.card_fin] at hbi
      have hsum : ∑ S ∈ I, S.card = I.card * (p + 1) := by
        calc ∑ S ∈ I, S.card = ∑ _S ∈ I, (p + 1) := Finset.sum_congr rfl hImem.2.1
          _ = I.card * (p + 1) := by simp
      have hbi' : ℓ * (p + 1) = I.card * (p + 1) := hn.symm.trans (hbi.trans hsum)
      exact Nat.eq_of_mul_eq_mul_right (by omega) hbi'.symm
    refine ⟨fun S₁ S₂ hne ↦ ?_, fun S ↦ ?_, hI_card⟩
    · have hd := hImem.2.2 S₁.2 S₂.2 (fun h ↦ hne (Subtype.ext h))
      have hsub₁ := (Finset.mem_powersetCard.mp (hch' S₁.1 S₁.2)).1
      have hsub₂ := (Finset.mem_powersetCard.mp (hch' S₂.1 S₂.2)).1
      exact ⟨(hd.mono_left hsub₁).mono_right hsub₂,
        (hd.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset⟩
    · have hm := Finset.mem_powersetCard.mp (hch' S.1 S.2)
      have hScard := hImem.2.1 S.1 S.2
      have hd1p := hd₁ (ch S.1 S.2).1
      have hd2p := hd₂ (ch S.1 S.2).1
      have hdsum := hd12 (ch S.1 S.2).1
      refine ⟨Finset.card_pos.mp (by rw [hm.2]; omega), ?_, hm.1, hm.2⟩
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hm.1, hScard, hm.2]
      omega
  -- Weight of any `y ∈ Total` with `keyOf y = k` depends only on `k`.
  let fiberWeight : K :=
    ∏ t : Fin m, (∏ A ∈ k.1 t, (a t).coeff (multilinearExp A)) *
      (∏ B ∈ k.2 t, (b t).coeff (multilinearExp B))
  have hwt : ∀ y ∈ Total.filter (fun y ↦ keyOf y = k), termWeight y = fiberWeight := by
    intro y hy
    obtain ⟨hyT, hyk⟩ := Finset.mem_filter.mp hy
    obtain ⟨hdisj, hsub_ne, _⟩ := hfacts y hyT
    rcases y with ⟨I, ch⟩
    dsimp [termWeight, fiberWeight]
    rw [Finset.prod_mul_distrib]
    have hpart_t : ∀ (f_val : {S // S ∈ I} → K),
        ∏ S ∈ I.attach, f_val S =
          ∏ t : Fin m, ∏ S ∈ I.attach.filter (fun S ↦ (ch S.1 S.2).1 = t), f_val S := by
      intro f_val
      exact (Finset.prod_fiberwise_of_maps_to (g := fun S : {S // S ∈ I} ↦ (ch S.1 S.2).1)
        (fun _ _ ↦ Finset.mem_univ _) f_val).symm
    rw [hpart_t, hpart_t, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hk1 : k.1 t =
        (I.attach.filter fun S ↦ (ch S.1 S.2).1 = t).image fun S ↦ (ch S.1 S.2).2 := by
      rw [← hyk]
    have hk2 : k.2 t =
        (I.attach.filter fun S ↦ (ch S.1 S.2).1 = t).image fun S ↦ S.1 \ (ch S.1 S.2).2 := by
      rw [← hyk]
    rw [hk1, hk2, Finset.prod_image, Finset.prod_image]
    · congr 1
      · refine Finset.prod_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      · refine Finset.prod_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    · intro S₁ _ S₂ _ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨x, hx⟩ := (hsub_ne S₁).2.1
      exact Finset.disjoint_left.mp (hdisj S₁ S₂ hne).2 hx (heq ▸ hx)
    · intro S₁ _ S₂ _ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨x, hx⟩ := (hsub_ne S₁).1
      exact Finset.disjoint_left.mp (hdisj S₁ S₂ hne).1 hx (heq ▸ hx)
  rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
  -- Now prove the fiber cardinality equals `∏ t : Fin m, (k.1 t).card.factorial` (`≡ 0 mod p`)!
  -- First, from `y₀`, establish that all blocks in `⋃_t (k.1 t ∪ k.2 t)` are nonempty, pairwise
  -- disjoint, and partition `Fin n`, with `(k.1 t).card = (k.2 t).card`, `∑ t, (k.1 t).card = ℓ`.
  obtain ⟨hdisj₀, hsub_ne₀, hcard₀⟩ := hfacts y₀ hy₀_mem
  have hcards_eq : ∀ t : Fin m, (k.1 t).card = (k.2 t).card := by
    intro t
    have hk1 : k.1 t = (y₀.1.attach.filter fun S ↦ (y₀.2 S.1 S.2).1 = t).image
        fun S ↦ (y₀.2 S.1 S.2).2 := by rw [← hy₀_key]
    have hk2 : k.2 t = (y₀.1.attach.filter fun S ↦ (y₀.2 S.1 S.2).1 = t).image
        fun S ↦ S.1 \ (y₀.2 S.1 S.2).2 := by rw [← hy₀_key]
    rw [hk1, hk2, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro S₁ _ S₂ _ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨x, hx⟩ := (hsub_ne₀ S₁).2.1
      exact Finset.disjoint_left.mp (hdisj₀ S₁ S₂ hne).2 hx (heq ▸ hx)
    · intro S₁ _ S₂ _ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨x, hx⟩ := (hsub_ne₀ S₁).1
      exact Finset.disjoint_left.mp (hdisj₀ S₁ S₂ hne).1 hx (heq ▸ hx)
  have hsum_cards : ∑ t : Fin m, (k.1 t).card = ℓ := by
    have h1 : ∑ t : Fin m, (k.1 t).card =
        ∑ t : Fin m, (y₀.1.attach.filter fun S ↦ (y₀.2 S.1 S.2).1 = t).card := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hk1 : k.1 t = (y₀.1.attach.filter fun S ↦ (y₀.2 S.1 S.2).1 = t).image
          fun S ↦ (y₀.2 S.1 S.2).2 := by rw [← hy₀_key]
      rw [hk1, Finset.card_image_of_injOn]
      intro S₁ _ S₂ _ heq
      dsimp only at heq
      by_contra hne
      obtain ⟨x, hx⟩ := (hsub_ne₀ S₁).1
      exact Finset.disjoint_left.mp (hdisj₀ S₁ S₂ hne).1 hx (heq ▸ hx)
    rw [h1, Finset.sum_card_fiberwise_eq_card_filter]
    simpa using hcard₀
  -- Bijection between the fiber `Total.filter (fun y ↦ keyOf y = k)` and
  -- `Π t : Fin m, {A // A ∈ k.1 t} ≃ {B // B ∈ k.2 t}`!
  let BijType := ∀ t : Fin m, {A : Finset (Fin n) // A ∈ k.1 t} ≃ {B : Finset (Fin n) // B ∈ k.2 t}
  -- Extract the exact partition properties of `k.1, k.2` from `y₀`.
  have hI₀_mem : y₀.1.biUnion id = Finset.univ ∧ (∀ S ∈ y₀.1, S.card = p + 1) ∧
      (y₀.1 : Set (Finset (Fin n))).PairwiseDisjoint id := by
    exact mem_uniformPartitions_iff.mp (Finset.mem_sigma.mp hy₀_mem).1
  have hA_disj_all : ∀ t₁ t₂ A₁, A₁ ∈ k.1 t₁ → ∀ A₂, A₂ ∈ k.1 t₂ →
      (t₁ ≠ t₂ ∨ A₁ ≠ A₂) → Disjoint A₁ A₂ := by
    intro t₁ t₂ A₁ hA₁ A₂ hA₂ hne
    rw [← hy₀_key] at hA₁ hA₂
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hS_ne : S₁ ≠ S₂ := by
      rintro rfl
      rcases hne with ht | hA
      · exact ht ((Finset.mem_filter.mp hS₁).2.symm.trans (Finset.mem_filter.mp hS₂).2)
      · exact hA rfl
    exact (hdisj₀ S₁ S₂ hS_ne).1
  have hB_disj_all : ∀ t₁ t₂ B₁, B₁ ∈ k.2 t₁ → ∀ B₂, B₂ ∈ k.2 t₂ →
      (t₁ ≠ t₂ ∨ B₁ ≠ B₂) → Disjoint B₁ B₂ := by
    intro t₁ t₂ B₁ hB₁ B₂ hB₂ hne
    rw [← hy₀_key] at hB₁ hB₂
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hS_ne : S₁ ≠ S₂ := by
      rintro rfl
      rcases hne with ht | hB
      · exact ht ((Finset.mem_filter.mp hS₁).2.symm.trans (Finset.mem_filter.mp hS₂).2)
      · exact hB rfl
    exact (hdisj₀ S₁ S₂ hS_ne).2
  have hAB_disj_all : ∀ t₁ t₂ A, A ∈ k.1 t₁ → ∀ B, B ∈ k.2 t₂ → Disjoint A B := by
    intro t₁ t₂ A hA B hB
    rw [← hy₀_key] at hA hB
    obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨S₂, _, rfl⟩ := Finset.mem_image.mp hB
    by_cases hS : S₁ = S₂
    · subst hS; exact disjoint_sdiff_self_right
    · have hd := hI₀_mem.2.2 S₁.2 S₂.2 (fun h ↦ hS (Subtype.ext h))
      exact (hd.mono_left (hsub_ne₀ S₁).2.2.1).mono_right Finset.sdiff_subset
  have hA_card_eq : ∀ t A, A ∈ k.1 t → A.card = d₁ t := by
    intro t A hA
    rw [← hy₀_key] at hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    have ht := (Finset.mem_filter.mp hS).2
    rw [← ht]
    exact (hsub_ne₀ S).2.2.2
  have hB_card_eq : ∀ t B, B ∈ k.2 t → B.card = d₂ t := by
    intro t B hB
    rw [← hy₀_key] at hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    have ht := (Finset.mem_filter.mp hS).2
    have hSc := hI₀_mem.2.1 S.1 S.2
    rw [Finset.card_sdiff_of_subset (hsub_ne₀ S).2.2.1, hSc, (hsub_ne₀ S).2.2.2, ht]
    have := hd12 t; omega
  have hAB_cover : (Finset.univ.biUnion fun t : Fin m ↦ (k.1 t).biUnion id ∪ (k.2 t).biUnion id) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, id_eq, iff_true]
    have hx : x ∈ y₀.1.biUnion id := by rw [hI₀_mem.1]; exact Finset.mem_univ x
    obtain ⟨S, hSI, hxS⟩ := Finset.mem_biUnion.mp hx
    let t := (y₀.2 S hSI).1
    let A := (y₀.2 S hSI).2
    refine ⟨t, ?_⟩
    by_cases hxA : x ∈ A
    · refine Or.inl ⟨A, ?_, hxA⟩
      rw [← hy₀_key]
      exact Finset.mem_image.mpr ⟨⟨S, hSI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
    · refine Or.inr ⟨S \ A, ?_, Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩
      rw [← hy₀_key]
      exact Finset.mem_image.mpr ⟨⟨S, hSI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
  -- Construct the bijection `toBij : {y // y ∈ Total.filter (fun y ↦ keyOf y = k)} ≃ BijType`.
  have hk1_fn : ∀ (y : {y // y ∈ Total.filter (fun y ↦ keyOf y = k)}) (t : Fin m)
      (A : {A // A ∈ k.1 t}), ∃ S : {S // S ∈ y.1.1},
      (y.1.2 S.1 S.2).1 = t ∧ (y.1.2 S.1 S.2).2 = A.1 := by
    rintro ⟨⟨I, ch⟩, hy⟩ t A
    have hyk1 : (keyOf ⟨I, ch⟩).1 t = k.1 t :=
      congrArg (fun x : Key ↦ x.1 t) (Finset.mem_filter.mp hy).2
    have hA : A.1 ∈ (keyOf ⟨I, ch⟩).1 t := Eq.mp (congrArg (A.1 ∈ ·) hyk1.symm) A.2
    obtain ⟨S, hSf, hSA⟩ := Finset.mem_image.mp hA
    exact ⟨S, (Finset.mem_filter.mp hSf).2, hSA⟩
  let toBij : {y // y ∈ Total.filter (fun y ↦ keyOf y = k)} → BijType := fun ⟨⟨I, ch⟩, hy⟩ t ↦
    have hyT := (Finset.mem_filter.mp hy).1
    have hyk := (Finset.mem_filter.mp hy).2
    have hyk1 : (keyOf ⟨I, ch⟩).1 t = k.1 t := congrArg (fun x : Key ↦ x.1 t) hyk
    have hyk2 : (keyOf ⟨I, ch⟩).2 t = k.2 t := congrArg (fun x : Key ↦ x.2 t) hyk
    have hdisj := (hfacts ⟨I, ch⟩ hyT).1
    have hsub := (hfacts ⟨I, ch⟩ hyT).2.1
    have hk1 : ∀ A : {A // A ∈ k.1 t}, ∃ S : {S // S ∈ I},
        (ch S.1 S.2).1 = t ∧ (ch S.1 S.2).2 = A.1 := hk1_fn ⟨⟨I, ch⟩, hy⟩ t
    have hk2 : ∀ B : {B // B ∈ k.2 t}, ∃ S : {S // S ∈ I},
        (ch S.1 S.2).1 = t ∧ S.1 \ (ch S.1 S.2).2 = B.1 := fun B ↦ by
      have hB : B.1 ∈ (keyOf ⟨I, ch⟩).2 t := Eq.mp (congrArg (B.1 ∈ ·) hyk2.symm) B.2
      obtain ⟨S, hSf, hSB⟩ := Finset.mem_image.mp hB
      exact ⟨S, (Finset.mem_filter.mp hSf).2, hSB⟩
    { toFun := fun A ↦
        ⟨(hk1 A).choose.1 \ A.1, by
          rw [← hyk2]
          exact Finset.mem_image.mpr ⟨(hk1 A).choose,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hk1 A).choose_spec.1⟩,
            by rw [(hk1 A).choose_spec.2]⟩⟩
      invFun := fun B ↦
        ⟨(ch (hk2 B).choose.1 (hk2 B).choose.2).2, by
          rw [← hyk1]
          exact Finset.mem_image.mpr ⟨(hk2 B).choose,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hk2 B).choose_spec.1⟩, rfl⟩⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        dsimp
        set S₁ := (hk1 A).choose
        set S₂ := (hk2 ⟨S₁.1 \ A.1, _⟩).choose
        have hS12 : S₁ = S₂ := by
          by_contra hne
          have hB_eq : S₂.1 \ (ch S₂.1 S₂.2).2 = S₁.1 \ (ch S₁.1 S₁.2).2 := by
            rw [(hk1 A).choose_spec.2]
            exact (hk2 _).choose_spec.2
          obtain ⟨x, hx⟩ := (hsub S₁).2.1
          exact Finset.disjoint_left.mp (hdisj S₁ S₂ hne).2 hx (hB_eq.symm ▸ hx)
        rw [← hS12]
        exact (hk1 A).choose_spec.2
      right_inv := fun B ↦ by
        apply Subtype.ext
        dsimp
        set S₁ := (hk2 B).choose
        have hmem1 : (ch S₁.1 S₁.2).2 ∈ k.1 t := by
          rw [← hyk1]
          exact Finset.mem_image.mpr ⟨S₁,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hk2 B).choose_spec.1⟩, rfl⟩
        set S₂ := (hk1 ⟨(ch S₁.1 S₁.2).2, hmem1⟩).choose
        have hS12 : S₁ = S₂ := by
          by_contra hne
          have hA_eq : (ch S₂.1 S₂.2).2 = (ch S₁.1 S₁.2).2 :=
            (hk1 ⟨(ch S₁.1 S₁.2).2, hmem1⟩).choose_spec.2
          obtain ⟨x, hx⟩ := (hsub S₁).1
          exact Finset.disjoint_left.mp (hdisj S₁ S₂ hne).1 hx (hA_eq.symm ▸ hx)
        rw [← hS12]
        exact (hk2 B).choose_spec.2 }
  -- Prove `toBij` is bijective!
  have htoBij_bij : Function.Bijective toBij := by
    constructor
    · -- Injectivity: `I` and `ch` are uniquely recovered from `toBij y`!
      rintro ⟨⟨I₁, ch₁⟩, hy₁⟩ ⟨⟨I₂, ch₂⟩, hy₂⟩ heq
      have hy₁T := (Finset.mem_filter.mp hy₁).1
      have hy₁k := (Finset.mem_filter.mp hy₁).2
      have hy₂T := (Finset.mem_filter.mp hy₂).1
      have hy₂k := (Finset.mem_filter.mp hy₂).2
      have hsub₁ := (hfacts ⟨I₁, ch₁⟩ hy₁T).2.1
      have hsub₂ := (hfacts ⟨I₂, ch₂⟩ hy₂T).2.1
      have hdisj₁ := (hfacts ⟨I₁, ch₁⟩ hy₁T).1
      have hdisj₂ := (hfacts ⟨I₂, ch₂⟩ hy₂T).1
      -- Helper: for any `y = ⟨I, ch⟩` in the fiber and `S ∈ I`, `toBij y t A = S \ A` where
      -- `(t, A) = ch S hS`.
      have htoBij_apply : ∀ (I : Finset (Finset (Fin n)))
          (ch : ∀ S ∈ I, Σ t : Fin m, Finset (Fin n))
          (hy : (⟨I, ch⟩ : Σ I, ∀ S ∈ I, Σ t : Fin m, Finset (Fin n)) ∈
            Total.filter (fun y ↦ keyOf y = k))
          (t : Fin m) (A : {A // A ∈ k.1 t}) (S : {S // S ∈ I}),
          (ch S.1 S.2).1 = t → (ch S.1 S.2).2 = A.1 →
          (toBij ⟨⟨I, ch⟩, hy⟩ t A).1 = S.1 \ A.1 := by
        intro I ch hy t A S _ht hA
        have hyT := (Finset.mem_filter.mp hy).1
        have hdisj := (hfacts ⟨I, ch⟩ hyT).1
        have hsub := (hfacts ⟨I, ch⟩ hyT).2.1
        dsimp only [toBij, Equiv.coe_fn_mk]
        have hSS' : (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose = S := by
          by_contra hne
          have hAeq : (ch (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose.1
              (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose.2).2 = (ch S.1 S.2).2 :=
            (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose_spec.2.trans hA.symm
          obtain ⟨x, hx⟩ := (hsub S).1
          exact Finset.disjoint_left.mp
            (hdisj (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose S hne).1 (hAeq.symm ▸ hx) hx
        change (hk1_fn ⟨⟨I, ch⟩, hy⟩ t A).choose.1 \ A.1 = S.1 \ A.1
        rw [hSS']
      have hI_eq : I₁ = I₂ := by
        ext S
        constructor <;> intro hS
        · let t := (ch₁ S hS).1
          let A := (ch₁ S hS).2
          have hA_mem : A ∈ k.1 t := by
            rw [← hy₁k]
            exact Finset.mem_image.mpr ⟨⟨S, hS⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
          have hA_in2 : A ∈ (I₂.attach.filter fun S' ↦ (ch₂ S'.1 S'.2).1 = t).image
              fun S' ↦ (ch₂ S'.1 S'.2).2 := by
            simpa [keyOf] using Eq.mp (congrArg (A ∈ ·.1 t) hy₂k.symm) hA_mem
          obtain ⟨S₂, hS₂f, hS₂A⟩ := Finset.mem_image.mp hA_in2
          have hS₂t : (ch₂ S₂.1 S₂.2).1 = t := (Finset.mem_filter.mp hS₂f).2
          have hB₁ := htoBij_apply I₁ ch₁ hy₁ t ⟨A, hA_mem⟩ ⟨S, hS⟩ rfl rfl
          have hB₂' := htoBij_apply I₂ ch₂ hy₂ t ⟨A, hA_mem⟩ S₂ hS₂t hS₂A
          have heq_t := congrArg (fun f : BijType ↦ (f t ⟨A, hA_mem⟩).1) heq
          have hB_eq : S \ A = S₂.1 \ A := by rw [← hB₁, heq_t, hB₂']
          have hsubA : A ⊆ S := (hsub₁ ⟨S, hS⟩).2.2.1
          have hSeq : S = S₂.1 := by
            rw [← Finset.union_sdiff_of_subset hsubA, hB_eq,
              ← hS₂A, Finset.union_sdiff_of_subset (hsub₂ S₂).2.2.1]
          exact hSeq ▸ S₂.2
        · let t := (ch₂ S hS).1
          let A := (ch₂ S hS).2
          have hA_mem : A ∈ k.1 t := by
            rw [← hy₂k]
            exact Finset.mem_image.mpr ⟨⟨S, hS⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
          have hA_in1 : A ∈ (I₁.attach.filter fun S' ↦ (ch₁ S'.1 S'.2).1 = t).image
              fun S' ↦ (ch₁ S'.1 S'.2).2 := by
            simpa [keyOf] using Eq.mp (congrArg (A ∈ ·.1 t) hy₁k.symm) hA_mem
          obtain ⟨S₁, hS₁f, hS₁A⟩ := Finset.mem_image.mp hA_in1
          have hS₁t : (ch₁ S₁.1 S₁.2).1 = t := (Finset.mem_filter.mp hS₁f).2
          have hB₂ := htoBij_apply I₂ ch₂ hy₂ t ⟨A, hA_mem⟩ ⟨S, hS⟩ rfl rfl
          have hB₁' := htoBij_apply I₁ ch₁ hy₁ t ⟨A, hA_mem⟩ S₁ hS₁t hS₁A
          have heq_t := congrArg (fun f : BijType ↦ (f t ⟨A, hA_mem⟩).1) heq
          have hB_eq : S₁.1 \ A = S \ A := by rw [← hB₁', heq_t, hB₂]
          have hsubA : A ⊆ S := (hsub₂ ⟨S, hS⟩).2.2.1
          have hSeq : S = S₁.1 := by
            rw [← Finset.union_sdiff_of_subset hsubA, ← hB_eq,
              ← hS₁A, Finset.union_sdiff_of_subset (hsub₁ S₁).2.2.1]
          exact hSeq ▸ S₁.2
      apply Subtype.ext
      cases hI_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext S hS
      -- Both `ch₁ S hS` and `ch₂ S hS` give `(t, A)` with `A ⊆ S`, `A ∈ k.1 t`, `A` nonempty.
      -- Since all `k.1 t` blocks are pairwise disjoint and disjoint from all `k.2 t` blocks,
      -- `(t₁, A₁) = (t₂, A₂)`!
      let t₁ := (ch₁ S hS).1
      let A₁ := (ch₁ S hS).2
      let t₂ := (ch₂ S hS).1
      let A₂ := (ch₂ S hS).2
      have hA₁k : A₁ ∈ k.1 t₁ := by
        rw [← hy₁k]
        exact Finset.mem_image.mpr ⟨⟨S, hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      have hA₂k : A₂ ∈ k.1 t₂ := by
        rw [← hy₂k]
        exact Finset.mem_image.mpr ⟨⟨S, hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      have hB₂k : S \ A₂ ∈ k.2 t₂ := by
        rw [← hy₂k]
        exact Finset.mem_image.mpr ⟨⟨S, hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      obtain ⟨x, hxA₁⟩ := (hsub₁ ⟨S, hS⟩).1
      have hxS : x ∈ S := (hsub₁ ⟨S, hS⟩).2.2.1 hxA₁
      have hxA₂ : x ∈ A₂ := by
        by_contra hnx
        have hxB₂ : x ∈ S \ A₂ := Finset.mem_sdiff.mpr ⟨hxS, hnx⟩
        exact Finset.disjoint_left.mp (hAB_disj_all t₁ t₂ A₁ hA₁k (S \ A₂) hB₂k) hxA₁ hxB₂
      have heq_tA : t₁ = t₂ ∧ A₁ = A₂ := by
        by_contra hnot
        have hor : t₁ ≠ t₂ ∨ A₁ ≠ A₂ := by tauto
        exact Finset.disjoint_left.mp (hA_disj_all t₁ t₂ A₁ hA₁k A₂ hA₂k hor) hxA₁ hxA₂
      exact Sigma.ext heq_tA.1 (heq_of_eq heq_tA.2)
    · -- Surjectivity: given `σ : BijType`, build `I = ⋃_t {A ∪ σ t A | A ∈ k.1 t}` and `ch`.
      intro σ
      let blockOf : (Σ t : Fin m, {A // A ∈ k.1 t}) → Finset (Fin n) :=
        fun ⟨t, A⟩ ↦ A.1 ∪ (σ t A).1
      let I : Finset (Finset (Fin n)) := Finset.univ.image blockOf
      have hblock_disj : ∀ u₁ u₂ : (Σ t : Fin m, {A // A ∈ k.1 t}), u₁ ≠ u₂ →
          Disjoint (blockOf u₁) (blockOf u₂) := by
        rintro ⟨t₁, A₁⟩ ⟨t₂, A₂⟩ hne
        have horA : t₁ ≠ t₂ ∨ A₁.1 ≠ A₂.1 := by
          by_contra h; push Not at h
          rcases h with ⟨rfl, hA⟩
          exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hA)))
        have horB : t₁ ≠ t₂ ∨ (σ t₁ A₁).1 ≠ (σ t₂ A₂).1 := by
          by_cases ht : t₁ = t₂
          · subst ht
            refine Or.inr fun hB ↦ hne ?_
            have hA : A₁ = A₂ := (σ t₁).injective (Subtype.ext hB)
            exact Sigma.ext rfl (heq_of_eq hA)
          · exact Or.inl ht
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hA_disj_all t₁ t₂ A₁.1 A₁.2 A₂.1 A₂.2 horA,
            hAB_disj_all t₁ t₂ A₁.1 A₁.2 (σ t₂ A₂).1 (σ t₂ A₂).2⟩,
          ⟨(hAB_disj_all t₂ t₁ A₂.1 A₂.2 (σ t₁ A₁).1 (σ t₁ A₁).2).symm,
            hB_disj_all t₁ t₂ (σ t₁ A₁).1 (σ t₁ A₁).2 (σ t₂ A₂).1 (σ t₂ A₂).2 horB⟩⟩
      have hblock_inj : Function.Injective blockOf := by
        intro u₁ u₂ heq
        by_contra hne
        have hA_ne : u₁.2.1.Nonempty := Finset.card_pos.mp (by
          rw [hA_card_eq u₁.1 u₁.2.1 u₁.2.2]; exact hd₁ u₁.1)
        obtain ⟨x, hx⟩ := hA_ne
        have hx1 : x ∈ blockOf u₁ := Finset.mem_union_left _ hx
        exact Finset.disjoint_left.mp (hblock_disj u₁ u₂ hne) hx1 (heq ▸ hx1)
      have hI_mem : I ∈ uniformPartitions n (p + 1) := by
        rw [mem_uniformPartitions_iff]
        refine ⟨?_, ?_, ?_⟩
        · ext x
          simp only [I, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
            iff_true]
          have hx : x ∈ (Finset.univ.biUnion fun t : Fin m ↦
              (k.1 t).biUnion id ∪ (k.2 t).biUnion id) := by rw [hAB_cover]; exact Finset.mem_univ x
          obtain ⟨t, -, hxt⟩ := Finset.mem_biUnion.mp hx
          rcases Finset.mem_union.mp hxt with hxA | hxB
          · obtain ⟨A, hA, hxA'⟩ := Finset.mem_biUnion.mp hxA
            exact ⟨blockOf ⟨t, ⟨A, hA⟩⟩, ⟨⟨t, ⟨A, hA⟩⟩, rfl⟩, Finset.mem_union_left _ hxA'⟩
          · obtain ⟨B, hB, hxB'⟩ := Finset.mem_biUnion.mp hxB
            let A := (σ t).symm ⟨B, hB⟩
            refine ⟨blockOf ⟨t, A⟩, ⟨⟨t, A⟩, rfl⟩, ?_⟩
            dsimp [blockOf]
            rw [Equiv.apply_symm_apply]
            exact Finset.mem_union_right _ hxB'
        · intro S hS
          obtain ⟨⟨t, A⟩, -, rfl⟩ := Finset.mem_image.mp hS
          dsimp [blockOf]
          rw [Finset.card_union_of_disjoint (hAB_disj_all t t A.1 A.2 (σ t A).1 (σ t A).2),
            hA_card_eq t A.1 A.2, hB_card_eq t (σ t A).1 (σ t A).2, hd12 t]
        · intro S₁ hS₁ S₂ hS₂ hne
          obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hS₁
          obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hS₂
          exact hblock_disj u₁ u₂ fun h ↦ hne (h ▸ rfl)
      let ch : ∀ S ∈ I, Σ t : Fin m, Finset (Fin n) := fun S hS ↦
        let u := (Finset.mem_image.mp hS).choose
        ⟨u.1, u.2.1⟩
      have hch_eq : ∀ u : (Σ t : Fin m, {A // A ∈ k.1 t}),
          ch (blockOf u) (Finset.mem_image_of_mem blockOf (Finset.mem_univ u)) = ⟨u.1, u.2.1⟩ := by
        intro u
        dsimp [ch]
        have hspec :=
          (Finset.mem_image.mp (Finset.mem_image_of_mem blockOf (Finset.mem_univ u))).choose_spec.2
        have hu : (Finset.mem_image.mp
            (Finset.mem_image_of_mem blockOf (Finset.mem_univ u))).choose = u :=
          hblock_inj hspec
        rw [hu]
      have hch_mem : ch ∈ Choice I := by
        rw [Finset.mem_pi]
        intro S hS
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS
        rw [hch_eq u, Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,
          hA_card_eq u.1 u.2.1 u.2.2⟩⟩
      have hy_key : keyOf ⟨I, ch⟩ = k := by
        ext t S
        · simp only [keyOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨S', hS'⟩, ht, rfl⟩
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS'
            rw [hch_eq u] at ht ⊢
            exact ht ▸ u.2.2
          · intro hSt
            let u : Σ t' : Fin m, {A // A ∈ k.1 t'} := ⟨t, ⟨S, hSt⟩⟩
            refine ⟨⟨blockOf u, Finset.mem_image_of_mem blockOf (Finset.mem_univ u)⟩, ?_, ?_⟩
            · rw [hch_eq u]
            · rw [hch_eq u]
        · simp only [keyOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨S', hS'⟩, ht, rfl⟩
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS'
            rw [hch_eq u] at ht ⊢
            dsimp [blockOf]
            have hdj := hAB_disj_all u.1 u.1 u.2.1 u.2.2 (σ u.1 u.2).1 (σ u.1 u.2).2
            rw [Finset.union_sdiff_cancel_left hdj]
            exact ht ▸ (σ u.1 u.2).2
          · intro hSt
            let A := (σ t).symm ⟨S, hSt⟩
            let u : Σ t' : Fin m, {A // A ∈ k.1 t'} := ⟨t, A⟩
            refine ⟨⟨blockOf u, Finset.mem_image_of_mem blockOf (Finset.mem_univ u)⟩, ?_, ?_⟩
            · rw [hch_eq u]
            · rw [hch_eq u]
              dsimp [blockOf, u]
              rw [Finset.union_sdiff_cancel_left (hAB_disj_all t t A.1 A.2 (σ t A).1 (σ t A).2)]
              simp [A]
      have hy_filt : (⟨I, ch⟩ : Σ I, ∀ S ∈ I, Σ t : Fin m, Finset (Fin n)) ∈
          Total.filter (fun y ↦ keyOf y = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hI_mem, hch_mem⟩, hy_key⟩
      refine ⟨⟨⟨I, ch⟩, hy_filt⟩, ?_⟩
      funext t
      apply Equiv.ext
      intro A
      apply Subtype.ext
      dsimp only [toBij, Equiv.coe_fn_mk]
      let S' : {S // S ∈ I} := (hk1_fn ⟨⟨I, ch⟩, hy_filt⟩ t A).choose
      have hS'_spec : (ch S'.1 S'.2).1 = t ∧ (ch S'.1 S'.2).2 = A.1 :=
        (hk1_fn ⟨⟨I, ch⟩, hy_filt⟩ t A).choose_spec
      obtain ⟨u, -, huS'⟩ := Finset.mem_image.mp S'.2
      have hch_u : ch S'.1 S'.2 = ⟨u.1, u.2.1⟩ :=
        (by rintro _ hS rfl; exact hch_eq u :
          ∀ S (hS : S ∈ I), blockOf u = S → ch S hS = ⟨u.1, u.2.1⟩) S'.1 S'.2 huS'
      rw [hch_u] at hS'_spec
      have hu_eq : u = ⟨t, A⟩ := by
        rcases u with ⟨tu, Au⟩
        dsimp only at hS'_spec
        rcases hS'_spec with ⟨rfl, hAeq⟩
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hAeq))
      change S'.1 \ A.1 = (σ t A).1
      rw [← huS', hu_eq]
      dsimp [blockOf]
      rw [Finset.union_sdiff_cancel_left (hAB_disj_all t t A.1 A.2 (σ t A).1 (σ t A).2)]
  -- Therefore the fiber size equals `∏ t : Fin m, (k.1 t).card.factorial`.
  have hfiber_card : (Total.filter (fun y ↦ keyOf y = k)).card =
      ∏ t : Fin m, (k.1 t).card.factorial := by
    have h1 : (Total.filter (fun y ↦ keyOf y = k)).card = Fintype.card BijType := by
      rw [← Fintype.card_coe]
      exact Fintype.card_of_bijective htoBij_bij
    rw [h1, Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have heq : Fintype.card {A : Finset (Fin n) // A ∈ k.1 t} =
        Fintype.card {B : Finset (Fin n) // B ∈ k.2 t} := by
      simp [hcards_eq t]
    let e' : {A : Finset (Fin n) // A ∈ k.1 t} ≃ {B : Finset (Fin n) // B ∈ k.2 t} :=
      Fintype.equivOfCardEq heq
    have hcard_equiv : Fintype.card ({A : Finset (Fin n) // A ∈ k.1 t} ≃
        {B : Finset (Fin n) // B ∈ k.2 t}) =
        Fintype.card (Equiv.Perm {A : Finset (Fin n) // A ∈ k.1 t}) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e'.symm)
    rw [hcard_equiv, Fintype.card_perm, Fintype.card_coe]
  -- By Pigeonhole Principle, since `∑ t : Fin m, (k.1 t).card = ℓ > m * (p - 1)`,
  -- some `t₀ : Fin m` has `(k.1 t₀).card ≥ p`, so `p ∣ ∏ t, (k.1 t).card.factorial`.
  have hp_dvd : p ∣ (Total.filter (fun y ↦ keyOf y = k)).card := by
    rw [hfiber_card]
    have hex_t : ∃ t : Fin m, p ≤ (k.1 t).card := by
      by_contra hall; push Not at hall
      have hle_sum : ∑ t : Fin m, (k.1 t).card ≤ ∑ _t : Fin m, (p - 1) :=
        Finset.sum_le_sum fun t _ ↦ by have := hall t; omega
      rw [hsum_cards, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle_sum
      omega
    obtain ⟨t₀, ht₀⟩ := hex_t
    exact (Nat.dvd_factorial hp.out.pos ht₀).trans
      (Finset.dvd_prod_of_mem (fun t ↦ (k.1 t).card.factorial) (Finset.mem_univ t₀))
  have hzero : ((Total.filter (fun y ↦ keyOf y = k)).card : K) = 0 :=
    (CharP.cast_eq_zero_iff K p _).mpr hp_dvd
  rw [hzero, zero_mul]

/-- General `m`-reducible border lower bound via the partition metapolynomial:
in positive prime characteristic `p`, if `n = ℓ * (p + 1)` and `m * (p - 1) < ℓ`, then
`disjointBlocksPoly F (le_of_eq hn.symm)` cannot be border-approximated by any sum of `m`
reducible homogeneous degree-`(p + 1)` polynomials plus scalar multiples of `(p + 1)`-th powers
of linear forms. -/
theorem pos_char_not_border_sum_reducibles {F : Type*} [Field F] {p n ℓ m : ℕ}
    [hp : Fact p.Prime] [CharP F p] (hn : n = ℓ * (p + 1)) (hℓ : m * (p - 1) < ℓ)
    {P : MvPolynomial (Fin n) (RatFunc F)}
    (g : Fin m → MvPolynomial (Fin n) (RatFunc F))
    (hg : ∀ t, IsReducibleHomogeneous (p + 1) (g t))
    (r : ℕ) (c : Fin r → RatFunc F) (q : Fin r → MvPolynomial (Fin n) (RatFunc F))
    (hq : ∀ j, IsLinearForm (q j))
    (hP : P = (∑ t : Fin m, g t) + ∑ j : Fin r, C (c j) * (q j) ^ (p + 1)) :
    ¬ BorderApprox P (disjointBlocksPoly F (le_of_eq hn.symm)) := by
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  intro hB
  have hP0 : partitionMetapoly n (p + 1) P = 0 := by
    have hcongr : partitionMetapoly n (p + 1) P =
        partitionMetapoly n (p + 1) (∑ t : Fin m, g t) := by
      refine partitionMetapoly_congr fun S _ ↦ ?_
      change (lcoeff (RatFunc F) (multilinearExp S)) P = _
      rw [hP, map_add]
      change (∑ t : Fin m, g t).coeff (multilinearExp S) +
        (∑ j : Fin r, C (c j) * (q j) ^ (p + 1)).coeff (multilinearExp S) = _
      rw [coeff_sum, coeff_sum]
      have hq0 : ∑ j : Fin r, (C (c j) * (q j) ^ (p + 1)).coeff (multilinearExp S) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_C_mul, coeff_multilinear_linear_pow_succ_eq_zero (hq j) S, mul_zero]
      rw [hq0, add_zero]
    rw [hcongr]
    exact partitionMetapoly_sum_reducibles_eq_zero hn hℓ g hg
  have hf0 := partitionMetapoly_eq_zero_of_borderApprox (by omega : 1 ≤ p + 1) hn hB hP0
  rw [partitionMetapoly_disjointBlocksPoly (by omega) hn] at hf0
  exact one_ne_zero hf0

/-- **Claim 3.6** (`clm:sum_char_two`, `main.tex`, L889–921):
in characteristic 2, the polynomial `f = ∑_{i=1}^ℓ x_{3i-2} x_{3i-1} x_{3i} ∈ F[x₁,…,x_{3ℓ}]`
is not in `overline{Σ^[k] Sym}_3` (nor in `Σ^[k] Sym_3`) for any `k < ℓ`. -/
theorem char_two_not_in_border_sum_sym {F : Type*} [Field F] [CharP F 2] {ℓ k : ℕ}
    (hk : k < ℓ) :
    let f : MvPolynomial (Fin (ℓ * 3)) F := disjointBlocksPoly F le_rfl
    ¬ InBorderSumSym k 3 f ∧ ¬ InSumSym k 3 f := by
  intro f
  have : CharP (RatFunc F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective 2
  have hborder : ¬ InBorderSumSym k 3 f := by
    rintro ⟨P, ⟨c, m, L, hL, hP⟩, hB⟩
    -- Apply Claim 3.7 (char 2 case, `p - 1 = 1`) to each `e_3^{m i}(L i)` over `RatFunc F`!
    have hterm : ∀ i : Fin k,
        ∃ (g : MvPolynomial (Fin (ℓ * 3)) (RatFunc F)) (r : ℕ)
          (q : Fin r → MvPolynomial (Fin (ℓ * 3)) (RatFunc F)),
          IsReducibleHomogeneous 3 g ∧ (∀ j, IsLinearForm (q j)) ∧
          C (c i) * aeval (L i) (esymm (Fin (m i)) (RatFunc F) 3) =
            g + ∑ j : Fin r, C (c i) * (q j) ^ 3 := by
      intro i
      obtain ⟨gs, r, q, hgs, hq, heq⟩ := pos_char_sym_to_reducibles (p := 2) ⟨m i, L i, hL i, rfl⟩
      obtain ⟨d₁, d₂, hd₁, hd₂, hd12, g₁, g₂, hg₁, hg₂, hg0⟩ := hgs 0
      refine ⟨C (c i) * gs 0, r, q, ⟨d₁, d₂, hd₁, hd₂, hd12, C (c i) * g₁, g₂,
        by simpa using (isHomogeneous_C (Fin (ℓ * 3)) (c i)).mul hg₁, hg₂,
        by rw [hg0, mul_assoc]⟩, hq, ?_⟩
      rw [heq, Fin.sum_univ_one, mul_add, Finset.mul_sum]
    choose g r q hg hq hteq using hterm
    let R := ∑ i : Fin k, r i
    let eR : (Σ i : Fin k, Fin (r i)) ≃ Fin R :=
      Fintype.equivFinOfCardEq (by simp [R, Fintype.card_sigma])
    have hP_decomp : P = (∑ i : Fin k, g i) +
        ∑ u : Fin R, C (c (eR.symm u).1) * (q (eR.symm u).1 (eR.symm u).2) ^ 3 := by
      rw [← hP]
      simp_rw [hteq, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_sigma (fun x : Σ i : Fin k, Fin (r i) ↦ C (c x.1) * (q x.1 x.2) ^ 3)]
      exact Fintype.sum_equiv eR
        (fun x : Σ i : Fin k, Fin (r i) ↦ C (c x.1) * (q x.1 x.2) ^ 3)
        (fun u : Fin R ↦ C (c (eR.symm u).1) * (q (eR.symm u).1 (eR.symm u).2) ^ 3)
        (fun x ↦ by rw [Equiv.symm_apply_apply])
    exact pos_char_not_border_sum_reducibles (p := 2) rfl (by omega) g hg R
      (fun u ↦ c (eR.symm u).1) (fun u ↦ q (eR.symm u).1 (eR.symm u).2)
      (fun u ↦ hq (eR.symm u).1 (eR.symm u).2) hP_decomp hB
  exact ⟨hborder, fun h ↦ hborder h.toBorder⟩

/-- **Claim 3.5** (`clm:char_two_sym`, `main.tex`, L836–879):
in characteristic 2, the polynomial `f = x₁x₂x₃ + x₄x₅x₆ ∈ F[x₁,…,x₆]` is not in `overline{Sym}`
(nor in `Sym`). -/
theorem char_two_not_in_border_sym {F : Type*} [Field F] [CharP F 2] :
    let f : MvPolynomial (Fin 6) F := disjointBlocksPoly F (d := 3) (ℓ := 2) (by omega)
    ¬ InBorderSym 3 f ∧ ¬ InSym 3 f := by
  intro f
  have h := char_two_not_in_border_sum_sym (F := F) (ℓ := 2) (k := 1) (by omega)
  have hf_eq : f = disjointBlocksPoly F (n := 2 * 3) (d := 3) (ℓ := 2) le_rfl := rfl
  rw [hf_eq]
  exact ⟨fun hb ↦ h.1 hb.toBorderSumSym, fun hs ↦ h.2 hs.toSumSym⟩

end Metapolynomial

end Papers.arxiv_2509_05009

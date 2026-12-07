module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2509_15656.SymmetricInverseSemigroup
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Symmetric Inverse Semigroups: Vertex Degrees and Edge Counts

Formalizes the enumerative results of Subsection 5.1 (Theorem 5.7 and Corollary 5.8, lines 293–313)
of `main.tex` (C S Preenu, R S Indu, and Sijo George, "On the
structure and skeletals of principal ideal graphs of inverse semigroups", arXiv:2509.15656),
computing vertex degrees and the total edge count of $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ via the
intersection graph isomorphism of `Papers.arxiv_2509_15656.SymmetricInverseSemigroup`.

## Main declarations

- **Vertex degrees (Theorem 5.7)**:
  `Papers.arxiv_2509_15656.degree_nonemptyFinsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.smPiGL_partialPerm_neighborSet_ncard_idempotent`,
  `Papers.arxiv_2509_15656.smPiGL_partialPerm_degree_idempotent`.
- **Edge counts (Corollary 5.8)**:
  `Papers.arxiv_2509_15656.two_mul_card_edgeFinset_nonemptyFinsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.card_edgeFinset_nonemptyFinsetIntersectionGraph`,
  `Papers.arxiv_2509_15656.two_mul_ncard_edgeSet_smPiGL_partialPerm`,
  `Papers.arxiv_2509_15656.ncard_edgeSet_smPiGL_partialPerm`,
  `Papers.arxiv_2509_15656.ncard_edgeSet_smPiGL_partialPerm_cast_rat`,
  `Papers.arxiv_2509_15656.card_edgeFinset_smPiGL_partialPerm`,
  `Papers.arxiv_2509_15656.ncard_edgeSet_smPiGL_partialPerm_two_and_three`.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`), Subsection 5.1 (lines 293–313):
  - Theorem 5.7 (L293–299): `degree_nonemptyFinsetIntersectionGraph`,
    `smPiGL_partialPerm_neighborSet_ncard_idempotent`, `smPiGL_partialPerm_degree_idempotent`.
  - Corollary 5.8 (L301–313): `two_mul_card_edgeFinset_nonemptyFinsetIntersectionGraph`,
    `card_edgeFinset_nonemptyFinsetIntersectionGraph`,
    `two_mul_ncard_edgeSet_smPiGL_partialPerm`, `ncard_edgeSet_smPiGL_partialPerm`,
    `ncard_edgeSet_smPiGL_partialPerm_cast_rat`, `card_edgeFinset_smPiGL_partialPerm`,
    `ncard_edgeSet_smPiGL_partialPerm_two_and_three`.
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup InverseSemigroup

/-! ### 1. Vertex Degrees in $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ (Theorem 5.7) -/

section Degrees

private lemma card_nonempty_finsets (n : ℕ) :
    Fintype.card {A : Finset (Fin n) // A.Nonempty} = 2 ^ n - 1 := by
  have hcard : Fintype.card {A : Finset (Fin n) // A.Nonempty} =
      ((Finset.univ : Finset (Finset (Fin n))).erase ∅).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext A
    simp [Finset.nonempty_iff_ne_empty]
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

private lemma card_nonempty_disjoint_finsets (n : ℕ) (A : Finset (Fin n)) :
    (Finset.univ.filter fun B : {B : Finset (Fin n) // B.Nonempty} ↦ Disjoint A B.1).card =
      2 ^ (n - A.card) - 1 := by
  let S : Finset (Finset (Fin n)) := (Finset.univ \ A).powerset.erase ∅
  have heq : (Finset.univ.filter fun B : {B : Finset (Fin n) // B.Nonempty} ↦
      Disjoint A B.1).card = S.card := by
    refine Finset.card_bij (fun B _ ↦ B.1) ?_ ?_ ?_
    · intro B hB
      have hdisj : Disjoint A B.1 := (Finset.mem_filter.mp hB).2
      refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp B.2,
        Finset.mem_powerset.mpr ?_⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
    · intro B₁ _ B₂ _ h
      exact Subtype.ext h
    · intro C hC
      have hCne : C ≠ ∅ := (Finset.mem_erase.mp hC).1
      have hCsub : C ⊆ Finset.univ \ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hC).2
      refine ⟨⟨C, Finset.nonempty_iff_ne_empty.mpr hCne⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mpr fun x hx ↦ ?_⟩
      exact (Finset.mem_sdiff.mp (hCsub hx)).2
  rw [heq, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Degree formula on `nonemptyFinsetIntersectionGraph (Fin n)`: a non-empty subset $A$ of
cardinality $k$ has degree $2^n - 2^{n-k} - 1$. -/
theorem degree_nonemptyFinsetIntersectionGraph (n : ℕ)
    (A : {A : Finset (Fin n) // A.Nonempty}) :
    (nonemptyFinsetIntersectionGraph (Fin n)).degree A = 2 ^ n - 2 ^ (n - A.1.card) - 1 := by
  let G := nonemptyFinsetIntersectionGraph (Fin n)
  let N := G.neighborFinset A
  let D := Finset.univ.filter fun B : {B : Finset (Fin n) // B.Nonempty} ↦ Disjoint A.1 B.1
  have hcompl : Nᶜ = insert A D := by
    ext B
    simp only [N, D, G, Finset.mem_compl, SimpleGraph.mem_neighborFinset,
      nonemptyFinsetIntersectionGraph_adj_iff_not_disjoint, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hBA : B = A
    · subst hBA; simp
    · have hAB : A ≠ B := fun h ↦ hBA h.symm
      simp [hBA, hAB]
  have hAnotD : A ∉ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, disjoint_self]
    exact Finset.nonempty_iff_ne_empty.mp A.2
  have hcompl_card : Nᶜ.card = 2 ^ (n - A.1.card) := by
    rw [hcompl, Finset.card_insert_of_notMem hAnotD, card_nonempty_disjoint_finsets]
    have hpos : 1 ≤ 2 ^ (n - A.1.card) := Nat.one_le_two_pow
    omega
  have htot : N.card + Nᶜ.card = 2 ^ n - 1 := by
    rw [Finset.card_add_card_compl, card_nonempty_finsets]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  change N.card = 2 ^ n - 2 ^ (n - A.1.card) - 1
  omega

/-- For any non-zero idempotent $\alpha \in IS_n$ of rank $k$, the number of neighbors of
$L_\alpha$ in $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ equals $2^n - 2^{n-k} - 1$. -/
theorem smPiGL_partialPerm_neighborSet_ncard_idempotent (n : ℕ)
    (e : NonzeroIdempotent (PartialPerm (Fin n))) :
    ((smPiGL (PartialPerm (Fin n))).neighborSet
        (Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩)).ncard =
      2 ^ n - 2 ^ (n - partialPermRank e.1) - 1 := by
  let φ := smPiGLPartialPermIsoFinsetIntersectionGraph (Fin n)
  let u : NonzeroGreenLClass (PartialPerm (Fin n)) :=
    Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩
  have himg : φ '' (smPiGL (PartialPerm (Fin n))).neighborSet u =
      (nonemptyFinsetIntersectionGraph (Fin n)).neighborSet (φ u) := by
    ext B
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact φ.map_adj_iff.mpr hv
    · intro hB
      refine ⟨φ.symm B, ?_, RelIso.apply_symm_apply φ B⟩
      exact φ.map_adj_iff.mp (by simpa only [RelIso.apply_symm_apply] using hB)
  rw [← Set.ncard_image_of_injective _ φ.injective, himg,
    ← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree, degree_nonemptyFinsetIntersectionGraph]
  have hcard : (φ u).1.card = partialPermRank e.1 := by
    rw [← Set.ncard_coe_finset, partialPermRank_def]
    exact congrArg Set.ncard (smPiGLPartialPermIsoFinsetIntersectionGraph_apply_idempotent e)
  rw [hcard]

/-- For any non-zero idempotent $\alpha \in IS_n$ of rank $k$, the `SimpleGraph.degree` of
$L_\alpha$ in $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ equals $2^n - 2^{n-k} - 1$. -/
theorem smPiGL_partialPerm_degree_idempotent (n : ℕ)
    [Fintype (NonzeroGreenLClass (PartialPerm (Fin n)))]
    [DecidableRel (smPiGL (PartialPerm (Fin n))).Adj]
    (e : NonzeroIdempotent (PartialPerm (Fin n))) :
    (smPiGL (PartialPerm (Fin n))).degree
        (Quotient.mk (greenLSetoidNonzero _) ⟨e.1, e.2.1⟩) =
      2 ^ n - 2 ^ (n - partialPermRank e.1) - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]
  exact smPiGL_partialPerm_neighborSet_ncard_idempotent n e

end Degrees

/-! ### 2. Edge Count of $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ (Corollary 5.8) -/

section EdgeCount

private lemma sum_choose_mul_two_pow_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, n.choose k * 2 ^ (n - k) = 3 ^ n - 2 ^ n := by
  have hfull : ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) = 3 ^ n := by
    have h := add_pow (1 : ℕ) 2 n
    simp only [one_pow, one_mul, show (1 : ℕ) + 2 = 3 from rfl] at h
    calc ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * n.choose k :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = 3 ^ n := h.symm
  have hsplit : ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) =
      2 ^ n + ∑ k ∈ Finset.Icc 1 n, n.choose k * 2 ^ (n - k) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  omega

private lemma sum_choose_Icc_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, n.choose k = 2 ^ n - 1 := by
  have hfull : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have hsplit : ∑ k ∈ Finset.range (n + 1), n.choose k =
      1 + ∑ k ∈ Finset.Icc 1 n, n.choose k := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, Nat.choose_zero_right]
  omega

/-- Twice the number of edges of `nonemptyFinsetIntersectionGraph (Fin n)` equals
$(2^n - 1)^2 - (3^n - 2^n)$. -/
theorem two_mul_card_edgeFinset_nonemptyFinsetIntersectionGraph (n : ℕ) :
    2 * (nonemptyFinsetIntersectionGraph (Fin n)).edgeFinset.card =
      (2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_nonemptyFinsetIntersectionGraph]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun A : {A : Finset (Fin n) // A.Nonempty} ↦ A.1.card)
    (t := Finset.Icc 1 n)
    (fun A _ ↦ Finset.mem_Icc.mpr ⟨Finset.Nonempty.card_pos A.2,
      by simpa only [Fintype.card_fin] using Finset.card_le_univ A.1⟩)]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (∑ A ∈ Finset.univ.filter (fun A : {A : Finset (Fin n) // A.Nonempty} ↦ A.1.card = k),
        (2 ^ n - 2 ^ (n - A.1.card) - 1)) = n.choose k * (2 ^ n - 2 ^ (n - k) - 1) := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hconst :
        (∑ A ∈ Finset.univ.filter (fun A : {A : Finset (Fin n) // A.Nonempty} ↦ A.1.card = k),
          (2 ^ n - 2 ^ (n - A.1.card) - 1)) =
        (∑ _ ∈ Finset.univ.filter (fun A : {A : Finset (Fin n) // A.Nonempty} ↦ A.1.card = k),
          (2 ^ n - 2 ^ (n - k) - 1)) :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij : (Finset.univ.filter
        (fun A : {A : Finset (Fin n) // A.Nonempty} ↦ A.1.card = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun A _ ↦ A.1) ?_ ?_ ?_
      · intro A hA
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro C hC
        have hCcard : C.card = k := (Finset.mem_powersetCard.mp hC).2
        refine ⟨⟨C, Finset.card_pos.mp (hCcard ▸ hkpos)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCcard⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm]
  have hle_each : ∀ k ∈ Finset.Icc 1 n, 2 ^ (n - k) ≤ 2 ^ n - 1 := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hlt : n - k < n := by omega
    have hpow : 2 ^ (n - k) < 2 ^ n := Nat.pow_lt_pow_right (by decide) hlt
    omega
  have hadd : (∑ k ∈ Finset.Icc 1 n, n.choose k * (2 ^ n - 2 ^ (n - k) - 1)) +
      (∑ k ∈ Finset.Icc 1 n, n.choose k * 2 ^ (n - k)) =
      ∑ k ∈ Finset.Icc 1 n, n.choose k * (2 ^ n - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_add]
    have hle := hle_each k hk
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    congr 1
    omega
  rw [← Finset.sum_mul, sum_choose_Icc_one, sum_choose_mul_two_pow_sub, ← sq] at hadd
  omega

/-- The number of edges of `nonemptyFinsetIntersectionGraph (Fin n)` equals
$\frac{1}{2}((2^n - 1)^2 - (3^n - 2^n))$. -/
theorem card_edgeFinset_nonemptyFinsetIntersectionGraph (n : ℕ) :
    (nonemptyFinsetIntersectionGraph (Fin n)).edgeFinset.card =
      ((2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n)) / 2 := by
  have h := two_mul_card_edgeFinset_nonemptyFinsetIntersectionGraph n
  omega

/-- Twice the number of edges of $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ equals
$(2^n - 1)^2 - (3^n - 2^n)$. -/
theorem two_mul_ncard_edgeSet_smPiGL_partialPerm (n : ℕ) :
    2 * (smPiGL (PartialPerm (Fin n))).edgeSet.ncard = (2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n) := by
  let φ := smPiGLPartialPermIsoFinsetIntersectionGraph (Fin n)
  have hmap : Sym2.map φ '' (smPiGL (PartialPerm (Fin n))).edgeSet =
      (nonemptyFinsetIntersectionGraph (Fin n)).edgeSet := by
    ext e
    refine Sym2.ind (fun A B ↦ ?_) e
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e', he', heq⟩
      refine Sym2.ind (fun u v he' heq ↦ ?_) e' he' heq
      change s(φ u, φ v) = s(A, B) at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact φ.map_adj_iff.mpr he'
      · exact (φ.map_adj_iff.mpr he').symm
    · intro hAB
      refine ⟨s(φ.symm A, φ.symm B), ?_, by simp⟩
      exact φ.map_adj_iff.mp (by simpa only [RelIso.apply_symm_apply] using hAB)
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  rw [← Set.ncard_image_of_injective _ hinj, hmap, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]
  exact two_mul_card_edgeFinset_nonemptyFinsetIntersectionGraph n

/-- The number of edges of $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ equals
$\frac{1}{2}((2^n - 1)^2 - (3^n - 2^n))$ (with exact division by `2`). -/
theorem ncard_edgeSet_smPiGL_partialPerm (n : ℕ) :
    (smPiGL (PartialPerm (Fin n))).edgeSet.ncard =
      ((2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n)) / 2 := by
  have h := two_mul_ncard_edgeSet_smPiGL_partialPerm n
  omega

/-- Over $\mathbb{Q}$, the number of edges of $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$ equals
$\frac{1}{2}((2^n - 1)^2 - (3^n - 2^n))$. -/
theorem ncard_edgeSet_smPiGL_partialPerm_cast_rat (n : ℕ) :
    ((smPiGL (PartialPerm (Fin n))).edgeSet.ncard : ℚ) =
      (1 / 2 : ℚ) * (((2 : ℚ) ^ n - 1) ^ 2 - ((3 : ℚ) ^ n - (2 : ℚ) ^ n)) := by
  have h2 := two_mul_ncard_edgeSet_smPiGL_partialPerm n
  have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow23 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
  have hsub : 3 ^ n - 2 ^ n ≤ (2 ^ n - 1) ^ 2 := by
    have h3 : (3 ^ n - 2 ^ n) ≤ ∑ k ∈ Finset.Icc 1 n, n.choose k * (2 ^ n - 1) := by
      rw [← sum_choose_mul_two_pow_sub]
      refine Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_left _ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hpow : 2 ^ (n - k) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rwa [← Finset.sum_mul, sum_choose_Icc_one, ← sq] at h3
  have hcast : (2 : ℚ) * ((smPiGL (PartialPerm (Fin n))).edgeSet.ncard : ℚ) =
      ((2 : ℚ) ^ n - 1) ^ 2 - ((3 : ℚ) ^ n - (2 : ℚ) ^ n) := by
    have hq : ((2 * (smPiGL (PartialPerm (Fin n))).edgeSet.ncard : ℕ) : ℚ) =
        (((2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n) : ℕ) : ℚ) := congrArg Nat.cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_sub hpow1,
      Nat.cast_sub hpow23, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_ofNat] at hq
    exact hq
  linarith

/-- For any `Fintype` and `DecidableRel` instances on $\mathbf{smPiG}_{\mathcal{L}}(IS_n)$, its
`edgeFinset.card` equals $\frac{1}{2}((2^n - 1)^2 - (3^n - 2^n))$. -/
theorem card_edgeFinset_smPiGL_partialPerm (n : ℕ)
    [Fintype (NonzeroGreenLClass (PartialPerm (Fin n)))]
    [DecidableRel (smPiGL (PartialPerm (Fin n))).Adj] :
    (smPiGL (PartialPerm (Fin n))).edgeFinset.card =
      ((2 ^ n - 1) ^ 2 - (3 ^ n - 2 ^ n)) / 2 := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  exact ncard_edgeSet_smPiGL_partialPerm n

/-- Concrete edge-count witnesses for $IS_2$ (2 edges) and $IS_3$ (15 edges). -/
theorem ncard_edgeSet_smPiGL_partialPerm_two_and_three :
    (smPiGL (PartialPerm (Fin 2))).edgeSet.ncard = 2 ∧
    (smPiGL (PartialPerm (Fin 3))).edgeSet.ncard = 15 := by
  rw [ncard_edgeSet_smPiGL_partialPerm, ncard_edgeSet_smPiGL_partialPerm]
  decide

end EdgeCount

end Papers.arxiv_2509_15656

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.MethodB
public import Papers.arxiv_2508_15628.EpsilonSequence

import Mathlib.Data.PNat.Basic

/-!
# Concrete Grassmann Automorphisms of Type 4 (Method C and Theorem 14)

This module formalizes Section 3.4 (Method C and Theorem 14) of Alan Guimarães, *Interplay between
$\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey* (`arXiv:2508.15628`),
all proved under standard Lean axioms:

Using the dyadic sign sequence $(\epsilon_i)$ and the odd-length words
$w_n = e_1 e_2 \cdots e_{2n+1}$, the generator assignment $\varphi(e_i) = \epsilon_i e_i + w_i$
extends to an involutive automorphism of canonical type and of type 4
(`theorem14_methodCAut_isType4`).

## Main declarations

- `Papers.arxiv_2508_15628.methodCWord`, `Papers.arxiv_2508_15628.methodCGenMap`,
  `Papers.arxiv_2508_15628.methodCGenMap_mem_canonical_one`,
  `Papers.arxiv_2508_15628.methodC_antiComm`, `Papers.arxiv_2508_15628.methodCEnd_methodCWord`,
  `Papers.arxiv_2508_15628.methodC_involutive`, `Papers.arxiv_2508_15628.methodCAut`,
  `Papers.arxiv_2508_15628.methodCAut_involutive`,
  `Papers.arxiv_2508_15628.methodCAut_isCanonicalType`,
  `Papers.arxiv_2508_15628.methodCWord_linearIndependent`,
  `Papers.arxiv_2508_15628.theorem14_methodCAut_isType4`: Method C and Theorem 14 constructing
  an order-two automorphism of canonical type and type 4.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.4, Theorem 14 (lines 711–770): Method C construction
  $\varphi(e_i) = \epsilon_i e_i + w_i$ ($w_i = e_1 \cdots e_{2i+1}$), proof that $\varphi$ is an
  involution of canonical type and type 4 via Lemma 6 — `methodCWord`,
  `methodCGenMap`, `methodCGenMap_mem_canonical_one`, `methodC_antiComm`,
  `methodCEnd_methodCWord`, `methodC_involutive`, `methodCAut`, `methodCAut_isCanonicalType`,
  `methodCWord_linearIndependent`, `theorem14_methodCAut_isType4`.
-/

public section

namespace Papers.arxiv_2508_15628

/-! ### Section 3.4: Concrete automorphisms of type 4 (Method C / Theorem 14) -/

section MethodCAndTheorem14

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The odd-length initial generator word $w_n = e_1 e_2 \cdots e_{2n+1}$ used in Method C. -/
@[expose] noncomputable def methodCWord (b : Module.Basis ℕ+ F L) (n : ℕ+) :
    ExteriorAlgebra F L :=
  orderedGenProd b (2 * (n : ℕ) + 1)

/-- Definitional unfolding of `methodCWord`. -/
theorem methodCWord_def (b : Module.Basis ℕ+ F L) (n : ℕ+) :
    methodCWord b n = orderedGenProd b (2 * (n : ℕ) + 1) := rfl

/-- The generator assignment $\varphi(e_i) = \epsilon_i e_i + w_i$ of Method C. -/
@[expose] noncomputable def methodCGenMap (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    ExteriorAlgebra F L :=
  epsilonVal F i • grassmannGen b i + methodCWord b i

/-- Definitional unfolding of `methodCGenMap`. -/
theorem methodCGenMap_def (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    methodCGenMap b i = epsilonVal F i • grassmannGen b i + methodCWord b i := rfl

/-- Every image `methodCGenMap b i` belongs to the canonical odd subspace
`canonicalGrassmannGrading F L 1` ($E_{(1)}$). -/
theorem methodCGenMap_mem_canonical_one (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    methodCGenMap b i ∈ canonicalGrassmannGrading F L 1 := by
  rw [methodCGenMap_def]
  refine add_mem (Submodule.smul_mem _ _ (grassmannGen_mem_canonical_one b i)) ?_
  rw [methodCWord_def, orderedGenProd_eq_monomialBasis, canonicalGrassmannGrading_one_eq_span b]
  refine Submodule.subset_span ⟨orderedGenFinset (2 * (i : ℕ) + 1), ?_, rfl⟩
  rw [card_orderedGenFinset]
  exact ⟨(i : ℕ), rfl⟩

/-- Any two words `methodCWord b i` and `methodCWord b j` multiply to zero: $w_i w_j = 0$. -/
theorem methodCWord_mul_eq_zero (b : Module.Basis ℕ+ F L) (i j : ℕ+) :
    methodCWord b i * methodCWord b j = 0 := by
  rw [methodCWord_def, methodCWord_def]
  have h1 : ((1 : ℕ+) : ℕ) ≤ 2 * (i : ℕ) + 1 := by change 1 ≤ 2 * (i : ℕ) + 1; omega
  have hw_one : orderedGenProd b (2 * (i : ℕ) + 1) * grassmannGen b 1 = 0 :=
    orderedGenProd_mul_grassmannGen_eq_zero b h1
  have hdecomp :
      orderedGenProd b (2 * (j : ℕ) + 1) =
        grassmannGen b 1 *
          ((List.finRange (2 * (j : ℕ))).map
            fun k ↦ grassmannGen b ⟨k.1 + 2, Nat.succ_pos _⟩).prod := by
    rw [orderedGenProd_def, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rfl
  rw [hdecomp, ← mul_assoc, hw_one, zero_mul]

/-- Pairwise anticommutation `methodCGenMap b i * methodCGenMap b j +
methodCGenMap b j * methodCGenMap b i = 0` for Method C. -/
theorem methodC_antiComm (b : Module.Basis ℕ+ F L) (i j : ℕ+) :
    methodCGenMap b i * methodCGenMap b j + methodCGenMap b j * methodCGenMap b i = 0 := by
  have hew : ∀ a c : ℕ+,
      (epsilonVal F a • grassmannGen b a) * methodCWord b c +
        methodCWord b c * (epsilonVal F a • grassmannGen b a) = 0 := by
    intro a c
    have hodd : Odd (2 * (c : ℕ) + 1) := ⟨(c : ℕ), rfl⟩
    rw [methodCWord_def, smul_mul_assoc, mul_smul_comm, ← smul_add,
      grassmannGen_mul_orderedGenProd b a (2 * (c : ℕ) + 1),
      hodd.neg_one_pow, neg_one_smul, neg_add_cancel, smul_zero]
  rw [methodCGenMap_def, methodCGenMap_def]
  have hexpand :
      (epsilonVal F i • grassmannGen b i + methodCWord b i) *
        (epsilonVal F j • grassmannGen b j + methodCWord b j) +
      (epsilonVal F j • grassmannGen b j + methodCWord b j) *
        (epsilonVal F i • grassmannGen b i + methodCWord b i) =
      (epsilonVal F i * epsilonVal F j) •
        (grassmannGen b i * grassmannGen b j + grassmannGen b j * grassmannGen b i) +
      ((epsilonVal F i • grassmannGen b i) * methodCWord b j +
        methodCWord b j * (epsilonVal F i • grassmannGen b i)) +
      ((epsilonVal F j • grassmannGen b j) * methodCWord b i +
        methodCWord b i * (epsilonVal F j • grassmannGen b j)) +
      methodCWord b i * methodCWord b j + methodCWord b j * methodCWord b i := by
    simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add, mul_comm (epsilonVal F j)]
    abel
  rw [hexpand, grassmannGen_mul_add, smul_zero, zero_add, hew i j, hew j i,
    methodCWord_mul_eq_zero, methodCWord_mul_eq_zero, add_zero, add_zero, add_zero]

/-- The algebra endomorphism of `ExteriorAlgebra F L` induced by `methodCGenMap`. -/
@[expose] noncomputable def methodCEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodCGenMap b) (methodC_antiComm b)

/-- Action of `methodCEnd` on $w_i = e_1 \cdots e_{2i+1}$:
$\varphi(w_i) = \epsilon_1 \cdots \epsilon_{2i+1} w_i = -\epsilon_i w_i$. -/
theorem methodCEnd_methodCWord (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    methodCEnd hchar b (methodCWord b i) = -epsilonVal F i • methodCWord b i := by
  let g := methodCEnd hchar b
  have hprefix : ∀ r : ℕ, 2 ≤ r →
      g (orderedGenProd b r) =
        ((List.finRange r).map (fun k ↦ epsilonVal F ⟨k.1 + 1, Nat.succ_pos _⟩)).prod •
          orderedGenProd b r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      have h2 : orderedGenProd b 2 = grassmannGen b 1 * grassmannGen b 2 := by
        rw [orderedGenProd_succ b 1, orderedGenProd_succ b 0, orderedGenProd_zero, one_mul]
        rfl
      rw [h2, map_mul]
      have hg1 : g (grassmannGen b 1) = methodCGenMap b 1 :=
        endomorphismOfAntiComm_grassmannGen hchar b _ _ 1
      have hg2 : g (grassmannGen b 2) = methodCGenMap b 2 :=
        endomorphismOfAntiComm_grassmannGen hchar b _ _ 2
      rw [hg1, hg2, methodCGenMap_def, methodCGenMap_def]
      have h1w : grassmannGen b 1 * methodCWord b 2 = 0 :=
        grassmannGen_mul_orderedGenProd_eq_zero b (j := 1) (m := 2 * 2 + 1) (by decide)
      have hw2 : methodCWord b 1 * grassmannGen b 2 = 0 :=
        orderedGenProd_mul_grassmannGen_eq_zero b (j := 2) (m := 2 * 1 + 1) (by decide)
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, h1w, hw2,
        methodCWord_mul_eq_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
      have hlist2 :
          ((List.finRange 2).map (fun k ↦ epsilonVal F ⟨k.1 + 1, Nat.succ_pos _⟩)).prod =
            epsilonVal F 1 * epsilonVal F 2 := by
        simp [List.finRange_succ]
      rw [hlist2]
    | succ r hr ih =>
      let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
      rw [orderedGenProd_succ b r, map_mul, ih]
      have hgr : g (grassmannGen b idx) = methodCGenMap b idx :=
        endomorphismOfAntiComm_grassmannGen hchar b _ _ idx
      rw [hgr, methodCGenMap_def, mul_add, smul_mul_smul_comm, smul_mul_assoc]
      have hw_tail : orderedGenProd b r * methodCWord b idx = 0 := by
        rw [methodCWord_def]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        let idx' : ℕ+ := ⟨r' + 1, Nat.succ_pos _⟩
        have hle : (idx' : ℕ) ≤ 2 * (idx : ℕ) + 1 := by
          change r' + 1 ≤ 2 * (r' + 1 + 1) + 1
          omega
        rw [orderedGenProd_succ b r', mul_assoc,
          grassmannGen_mul_orderedGenProd_eq_zero b (j := idx') hle, mul_zero]
      rw [hw_tail, smul_zero, add_zero, List.finRange_succ_last,
        List.map_append, List.prod_append, List.map_map, List.map_singleton, List.prod_singleton]
      rfl
  rw [methodCWord_def, hprefix (2 * (i : ℕ) + 1) (by have := i.pos; omega),
    list_prod_epsilonVal_eq_neg F i]

/-- Involutivity of `methodCEnd` on every generator `grassmannGen b i`. -/
theorem methodC_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    methodCEnd hchar b (methodCGenMap b i) = grassmannGen b i := by
  have hgi : methodCEnd hchar b (grassmannGen b i) = methodCGenMap b i :=
    endomorphismOfAntiComm_grassmannGen hchar b _ _ i
  rw [methodCGenMap_def, map_add, map_smul, hgi, methodCGenMap_def,
    methodCEnd_methodCWord hchar b i, smul_add, smul_smul, epsilonVal_mul_self F i, one_smul,
    neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- The bundled order-$\le 2$ `F`-algebra automorphism of `ExteriorAlgebra F L` produced by
Method C (`arXiv:2508.15628`, Section 3.4, Theorem 14). -/
@[expose] noncomputable def methodCAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  automorphismOfAntiCommInvolutive hchar b (methodCGenMap b)
    (methodC_antiComm b) (methodC_involutive hchar b)

/-- Definitional unfolding of `methodCAut`. -/
theorem methodCAut_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    methodCAut hchar b =
      automorphismOfAntiCommInvolutive hchar b (methodCGenMap b)
        (methodC_antiComm b) (methodC_involutive hchar b) := rfl

/-- Evaluation of `methodCAut` on a Grassmann generator `grassmannGen b i`. -/
@[simp, grind =]
theorem methodCAut_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    methodCAut hchar b (grassmannGen b i) = methodCGenMap b i :=
  automorphismOfAntiCommInvolutive_grassmannGen hchar b _ _ _ i

/-- `methodCAut` has order at most `2` on `ExteriorAlgebra F L`. -/
@[simp, grind =]
theorem methodCAut_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (x : ExteriorAlgebra F L) :
    methodCAut hchar b (methodCAut hchar b x) = x :=
  automorphismOfAntiCommInvolutive_involutive hchar b _ _ _ x

/-- `methodCAut` is of canonical type ($\varphi(v) \in E_{(1)}$ for all $v \in L$). -/
theorem methodCAut_isCanonicalType (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    IsCanonicalType (methodCAut hchar b).toAlgHom := by
  rw [isCanonicalType_iff_forall_basis b]
  intro i
  rw [AlgEquiv.toAlgHom_apply, methodCAut_grassmannGen]
  exact methodCGenMap_mem_canonical_one b i

/-- The family of odd-length words $\{w_n = e_1 e_2 \cdots e_{2n+1} \mid n \in \mathbb{N}_+\}$ is
`F`-linearly independent in `ExteriorAlgebra F L`. -/
theorem methodCWord_linearIndependent (b : Module.Basis ℕ+ F L) :
    LinearIndependent F (methodCWord b) := by
  let idx : ℕ+ → Finset ℕ+ := fun n ↦ orderedGenFinset (2 * (n : ℕ) + 1)
  have hinj : Function.Injective idx := by
    intro n₁ n₂ heq
    have hcard := congrArg Finset.card heq
    dsimp only [idx] at hcard
    rw [card_orderedGenFinset, card_orderedGenFinset] at hcard
    exact PNat.eq (by omega)
  have heq : methodCWord b = b.ExteriorAlgebra ∘ idx := by
    ext n
    rw [Function.comp_apply, methodCWord_def, orderedGenProd_eq_basis]
  rw [heq]
  exact b.ExteriorAlgebra.linearIndependent.comp idx hinj

/-- **Theorem 14** (`arXiv:2508.15628`, Section 3.4, lines 725–767): the automorphism
`methodCAut hchar b` defined on generators by $\varphi(e_i) = \epsilon_i e_i + w_i$ is of type 4.
-/
theorem theorem14_methodCAut_isType4 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    IsType4 (methodCAut hchar b) := by
  rw [lemma_v_eq_zero ⟨b⟩]
  intro v hpm
  let φ := methodCAut hchar b
  let supp := (b.repr v).support
  let c := b.repr v
  have hv_sum : v = ∑ k ∈ supp, c k • b k := by
    have hlin := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply] at hlin
    exact hlin.symm
  have hιv : ExteriorAlgebra.ι F v = ∑ k ∈ supp, c k • grassmannGen b k := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, grassmannGen_def]
  have hφ_ιv :
      φ (ExteriorAlgebra.ι F v) =
        (∑ k ∈ supp, (c k * epsilonVal F k) • grassmannGen b k) +
          ∑ k ∈ supp, c k • methodCWord b k := by
    rw [hιv, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    dsimp only [φ]
    rw [methodCAut_grassmannGen, methodCGenMap_def, smul_add, smul_smul]
  have hlinear_rel : ∀ sgn : F, φ (ExteriorAlgebra.ι F v) = sgn • ExteriorAlgebra.ι F v →
      v = 0 := by
    intro sgn hsgn
    let term : ℕ+ → (Finset ℕ+ →₀ F) := fun m ↦
      Finsupp.single (orderedGenFinset (2 * (m : ℕ) + 1)) (c m) +
        Finsupp.single {m} (c m * epsilonVal F m - sgn * c m)
    have hcomb :
        Finsupp.linearCombination F b.ExteriorAlgebra (∑ k ∈ supp, term k) = 0 := by
      rw [map_sum]
      have hterm : ∀ k ∈ supp,
          Finsupp.linearCombination F b.ExteriorAlgebra (term k) =
            c k • methodCWord b k +
              ((c k * epsilonVal F k) • grassmannGen b k - sgn • (c k • grassmannGen b k)) := by
        intro k _
        dsimp only [term]
        rw [map_add, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, ← monomialBasis_def, ← monomialBasis_def,
          monomialBasis_singleton, ← orderedGenProd_eq_monomialBasis, ← methodCWord_def,
          mul_smul, sub_smul, mul_smul, mul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ← hιv, add_comm, sub_add_eq_add_sub, ← hφ_ιv, hsgn, sub_self]
    have hsupp_empty : supp = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun k hk ↦ ?_
      have hk_pos := k.pos
      have hne_sing : ∀ m : ℕ+,
          ({m} : Finset ℕ+) ≠ orderedGenFinset (2 * (k : ℕ) + 1) := fun m heq ↦ by
        have hcard := congrArg Finset.card heq
        rw [Finset.card_singleton, card_orderedGenFinset] at hcard
        omega
      have hinj_ord : ∀ m : ℕ+,
          orderedGenFinset (2 * (m : ℕ) + 1) = orderedGenFinset (2 * (k : ℕ) + 1) → m = k := by
        intro m heq
        have hcard := congrArg Finset.card heq
        rw [card_orderedGenFinset, card_orderedGenFinset] at hcard
        exact PNat.eq (by omega)
      have hcoord :
          (∑ m ∈ supp, term m) (orderedGenFinset (2 * (k : ℕ) + 1)) = 0 := by
        rw [linearIndependent_iff.mp b.ExteriorAlgebra.linearIndependent _ hcomb,
          Finsupp.zero_apply]
      have hsum_apply :
          (∑ m ∈ supp, term m) (orderedGenFinset (2 * (k : ℕ) + 1)) =
          ∑ m ∈ supp, term m (orderedGenFinset (2 * (k : ℕ) + 1)) := by
        induction supp using Finset.induction_on with
        | empty => simp
        | @insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_apply, Finset.sum_eq_single k] at hcoord
      · dsimp only [term] at hcoord
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hne_sing k).symm, add_zero] at hcoord
        exact Finsupp.mem_support_iff.mp hk hcoord
      · intro m _ hmk
        dsimp only [term]
        rw [Finsupp.add_apply,
          Finsupp.single_eq_of_ne fun h ↦ hmk (hinj_ord m h.symm),
          Finsupp.single_eq_of_ne (hne_sing m).symm, add_zero]
      · intro hnot
        exact absurd hk hnot
    have hrepr_zero : b.repr v = 0 := Finsupp.support_eq_empty.mp hsupp_empty
    exact b.repr.injective (by rw [hrepr_zero, map_zero])
  rcases hpm with hpos | hneg
  · exact hlinear_rel 1 (by rwa [one_smul])
  · exact hlinear_rel (-1) (by rwa [neg_one_smul])

end MethodCAndTheorem14

end Papers.arxiv_2508_15628

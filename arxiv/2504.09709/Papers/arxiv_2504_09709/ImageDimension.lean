module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.IdempotenceAndSpectrum
public import Papers.arxiv_2504_09709.QIntegers
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Image Space Dimension, Linear Relations, and the $q = -1$ Expansion

This module formalizes Section 3.3 of Grinberg and Vassilieva (`arXiv:2504.09709`), establishing
under standard Lean axioms:

- **Linear relations on the image (`eq.linrel0q.1`, `eq.linrel0q.2`, `L679–705`)**:
  `coeffB_eq_zero_of_dvd_getLast` and `coeffB_erase_cutPoint_eq_neg`.
- **Image space dimension (`corollary.rank`, `L629–716`)**:
  `linearIndependent_dynkinLeftMul_of_eigenval_ne_zero`,
  `range_dynkinLeftMul_eq_top_of_not_rootOfUnity`,
  `bijective_dynkinLeftMul_of_not_rootOfUnity`,
  `finrank_range_dynkinLeftMul_of_not_rootOfUnity`, `goodSubsets`, `goodSubsets_def`,
  `mem_goodSubsets_iff`, `card_goodSubsets_eq_pFib`,
  `finrank_range_dynkinLeftMul_of_isPrimitiveRoot`, `map_mulLeft_dynkinQ_descentSubmodule_eq`,
  `finrank_map_mulLeft_dynkinQ_descentSubmodule_of_not_rootOfUnity`,
  `finrank_map_mulLeft_dynkinQ_descentSubmodule_of_isPrimitiveRoot`,
  `range_dynkinLeftMul_lt_top_of_le`, `range_dynkinLeftMul_eq_top_at_one`, and
  `corollary_rank_nonvacuous`.
- **Explicit `q = -1` expansion (`L718–721`)**: `dynkinQ_neg_one_mul_basisB`,
  `dynkinQ_neg_one_mul_basisB_zero_n`, `dynkinQ_neg_one_mul_basisB_nonvacuous`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 3.3 (`corollary.rank`, lines 629–674):
  `linearIndependent_dynkinLeftMul_of_eigenval_ne_zero`,
  `range_dynkinLeftMul_eq_top_of_not_rootOfUnity`,
  `bijective_dynkinLeftMul_of_not_rootOfUnity`,
  `finrank_range_dynkinLeftMul_of_not_rootOfUnity`, `goodSubsets`,
  `card_goodSubsets_eq_pFib`.
- Section 3.3 (`eq.linrel0q.1`, `eq.linrel0q.2`, lines 676–712):
  `coeffB_eq_zero_of_dvd_getLast`, `coeffB_erase_cutPoint_eq_neg`,
  `finrank_range_dynkinLeftMul_of_isPrimitiveRoot`,
  `range_dynkinLeftMul_lt_top_of_le` (line 714), `range_dynkinLeftMul_eq_top_at_one`.
- Section 3.3 (`L718–721`): `dynkinQ_neg_one_mul_basisB`,
  `dynkinQ_neg_one_mul_basisB_zero_n`, `dynkinQ_neg_one_mul_basisB_nonvacuous`.

## Formalization Notes

Under the standing convention `\mathbb{N} = \{0, 1, 2, \dots\}` (`L44`):
1. At `20241107GrinbergVassilieva.tex:714`, the remark that `\mathbf{V}_n^{(q)} \Sigma_n` is a
   proper subspace of `\Sigma_n` when `q` is a primitive `p`-th root of unity with `p ≤ n` omits
   the explicit `1 < p` hypothesis from Corollary 4: at `n = 1, p = 1, q = 1`, `1` is a primitive
   `1`-st root of unity with `1 ≤ 1`, yet `LinearMap.range (dynkinLeftMul ℚ 1 1) = ⊤`
   (`range_dynkinLeftMul_eq_top_at_one`).
2. At `20241107GrinbergVassilieva.tex:718–721` (Section 3.3, item 1), the expansion of
   `\mathbf{V}_n^+ \mathbf{B}_I` invokes Theorem 2 (`thm.vnq`, `0 < n`) without repeating
   `0 < n`: literally at `n = 0, I = \emptyset`, the left-hand side is `0` while the right-hand
   side evaluates to `-1 ≠ 0` (`dynkinQ_neg_one_mul_basisB_zero_n`). Non-vacuity under `0 < n`
   is witnessed by `dynkinQ_neg_one_mul_basisB_nonvacuous`.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset
open QAnalogue

/-! ### 1. Linear Relations on the Image of `V_n^{(q)}` -/

section LinearRelations

private theorem coeffB_dynkinQ_mul_basisB_of_not_subset (k : Type*) [CommRing k] (n : ℕ) (q : k)
    {I K : Finset (Fin (n - 1))} (hIK : ¬ I ⊆ K) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 := by
  rw [dynkinQ_eq_sum_dynkinPiece, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [smul_mul_assoc, map_smul, coeffB_dynkinPiece_mul_basisB_of_not_subset k m.1 I K hIK,
    smul_zero]

private theorem eval_dynkinLeftMul_eq_sum {k : Type*} [CommRing k] {n : ℕ} {q : k}
    (φ : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k] k) (g : descentSubalgebra k n) :
    φ (dynkinLeftMul k n q g).1 =
      ∑ I : Finset (Fin (n - 1)), coeffB k n I g.1 * φ (dynkinQ k n q * basisB k n I) := by
  have hgmem : g.1 ∈ descentSubmodule k n := (mem_descentSubalgebra_iff k n g.1).mp g.2
  calc φ (dynkinLeftMul k n q g).1
      = φ (dynkinQ k n q * g.1) := by rw [dynkinLeftMul_apply]
    _ = φ (dynkinQ k n q * ∑ I : Finset (Fin (n - 1)), coeffB k n I g.1 • basisB k n I) := by
          conv_lhs => rw [eq_sum_coeffB_smul_basisB k n hgmem]
    _ = ∑ I : Finset (Fin (n - 1)),
          coeffB k n I g.1 * φ (dynkinQ k n q * basisB k n I) := by
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]

private theorem coeffB_dynkinQ_mul_basisB_eq_zero_of_dvd_getLast (k : Type*) [Field k]
    {n p : ℕ} (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p)
    (I K : Finset (Fin (n - 1)))
    (hdvd : p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ)) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 := by
  rw [coeffB_dynkinQ_mul_basisB_eq_zero_iff_of_isPrimitiveRoot k hn hp hq I K]
  by_cases hIK : I ⊆ K
  · exact Or.inr ⟨_, getLast_mem_subsetSplitRight hn hIK, hdvd⟩
  · exact Or.inl hIK

/-- When `q` is a primitive `p`-th root of unity with `1 < p` and the last part of `comp(K)` is
divisible by `p`, the `\mathbf{B}_K`-coefficient of every element in `\mathbf{V}_n^{(q)}\Sigma_n`
vanishes. -/
theorem coeffB_eq_zero_of_dvd_getLast (k : Type*) [Field k] {n p : ℕ} (hn : 0 < n) (hp : 1 < p)
    {q : k} (hq : IsPrimitiveRoot q p) (K : Finset (Fin (n - 1)))
    (hdvd : p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ)) :
    ∀ f ∈ LinearMap.range (dynkinLeftMul k n q), coeffB k n K f.1 = 0 := by
  rintro f ⟨g, rfl⟩
  rw [eval_dynkinLeftMul_eq_sum (coeffB k n K) g]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [coeffB_dynkinQ_mul_basisB_eq_zero_of_dvd_getLast k hn hp hq I K hdvd, mul_zero]

private theorem coeffB_erase_cutPoint_dynkinQ_mul_basisB (k : Type*) [Field k]
    {n p : ℕ} (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p)
    (I K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length)
    (hdiv : p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ)) :
    coeffB k n (K.erase (cutPoint K m hm)) (dynkinQ k n q * basisB k n I) =
      -coeffB k n K (dynkinQ k n q * basisB k n I) := by
  let K' := K.erase (cutPoint K m hm)
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq1 : q ≠ 1 := hq.ne_one hp
  have hqinv1 : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
  by_cases hIK : I ⊆ K
  · by_cases hIK' : I ⊆ K'
    · rw [coeffB_dynkinQ_mul_basisB_field k hn hq0 I K',
        coeffB_dynkinQ_mul_basisB_field k hn hq0 I K, ite_eq_left hIK', ite_eq_left hIK]
      have hcut_mem : cutPoint K m hm ∈ K := cutPoint_mem K m hm
      have hcard : K.card = K'.card + 1 := (Finset.card_erase_add_one hcut_mem).symm
      have hsign : (-1 : k) ^ K'.card = -(-1 : k) ^ K.card := by
        rw [hcard, pow_succ, mul_neg_one, neg_neg]
      have hqinv_pow : (q⁻¹) ^ p = 1 := by
        rw [inv_pow, hq.pow_eq_one, inv_one]
      have hprod :
          ((subsetSplitRight n K' I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod =
            ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod := by
        refine prod_map_subsetSplitRight_erase_cutPoint hn (fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ))
          hm hIK' ?_
        rw [PNat.add_coe]
        exact qInt_dvd_add_eq hqinv1 hqinv_pow hdiv _
      rw [hsign, hprod]
      ring
    · have hcut : cutPoint K m hm ∈ I := by
        rw [Finset.not_subset] at hIK'
        rcases hIK' with ⟨x, hxI, hxnot⟩
        have hxK : x ∈ K := hIK hxI
        by_contra hnot
        exact hxnot (Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hxI), hxK⟩)
      have hmem : (DualEquivalence.descentSetToComp n K)[m]'(by omega) ∈
          subsetSplitRight n K I :=
        mem_subsetSplitRight_of_cutPoint_mem hn hIK hm hcut
      have hrhs : coeffB k n K (dynkinQ k n q * basisB k n I) = 0 :=
        (coeffB_dynkinQ_mul_basisB_eq_zero_iff_of_isPrimitiveRoot k hn hp hq I K).mpr
          (Or.inr ⟨_, hmem, hdiv⟩)
      have hlhs : coeffB k n K' (dynkinQ k n q * basisB k n I) = 0 :=
        coeffB_dynkinQ_mul_basisB_of_not_subset k n q hIK'
      rw [hlhs, hrhs, neg_zero]
  · have hIK' : ¬ I ⊆ K' := fun h ↦ hIK (h.trans (Finset.erase_subset _ _))
    rw [coeffB_dynkinQ_mul_basisB_of_not_subset k n q hIK',
      coeffB_dynkinQ_mul_basisB_of_not_subset k n q hIK, neg_zero]

/-- When `q` is a primitive `p`-th root of unity with `1 < p` and the `m`-th part of `comp(K)`
(with `m + 1 < (comp(K)).length`) is divisible by `p`, every `f \in \mathbf{V}_n^{(q)}\Sigma_n`
satisfies `[\mathbf{B}_{K \setminus \{c_m\}}] f = -[\mathbf{B}_K] f`. -/
theorem coeffB_erase_cutPoint_eq_neg (k : Type*) [Field k] {n p : ℕ} (hn : 0 < n) (hp : 1 < p)
    {q : k} (hq : IsPrimitiveRoot q p) (K : Finset (Fin (n - 1))) (m : ℕ)
    (hm : m + 1 < (DualEquivalence.descentSetToComp n K).length)
    (hdiv : p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ)) :
    ∀ f ∈ LinearMap.range (dynkinLeftMul k n q),
      coeffB k n (K.erase (cutPoint K m hm)) f.1 = -coeffB k n K f.1 := by
  rintro f ⟨g, rfl⟩
  rw [eval_dynkinLeftMul_eq_sum (coeffB k n (K.erase (cutPoint K m hm))) g,
    eval_dynkinLeftMul_eq_sum (coeffB k n K) g, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [coeffB_erase_cutPoint_dynkinQ_mul_basisB k hn hp hq I K m hm hdiv, mul_neg]

end LinearRelations

/-! ### 2. Image Space Dimension -/

section ImageSpaceDimension

private noncomputable def subalgebraEquivSubmodule (k : Type*) [CommRing k] (n : ℕ) :
    descentSubalgebra k n ≃ₗ[k] descentSubmodule k n where
  toFun x := ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finite_descentSubalgebra (k : Type*) [CommRing k] (n : ℕ) :
    Module.Finite k (descentSubalgebra k n) :=
  let b : Module.Basis (Finset (Fin (n - 1))) k (descentSubalgebra k n) :=
    (descentBasisB k n).map (subalgebraEquivSubmodule k n).symm
  Module.Finite.of_basis b

/-- Any family of images `\mathbf{V}_n^{(q)} \mathbf{B}_I` indexed by a subset `S` on which the
eigenvalues `dynkinEigenval k n q I` are nonzero is linearly independent over `k`. -/
theorem linearIndependent_dynkinLeftMul_of_eigenval_ne_zero (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) (q : k) (S : Finset (Finset (Fin (n - 1))))
    (hS : ∀ I ∈ S, dynkinEigenval k n q I ≠ 0) :
    LinearIndependent k
      (fun I : S ↦ dynkinLeftMul k n q
        ⟨basisB k n I.1, basisB_mem_descentSubalgebra k n I.1⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  let T : Finset S := Finset.univ.filter fun I : S ↦ c I ≠ 0
  have hTne : T.Nonempty := by
    rcases hne with ⟨I, hI⟩
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩⟩
  obtain ⟨K, hKT, hKmin⟩ := Finset.exists_min_image T (fun I : S ↦ I.1.card) hTne
  have hcK : c K ≠ 0 := (Finset.mem_filter.mp hKT).2
  have hval : coeffB k n K.1 (∑ I : S, c I • dynkinLeftMul k n q
      ⟨basisB k n I.1, basisB_mem_descentSubalgebra k n I.1⟩).1 = 0 := by
    rw [hsum, ZeroMemClass.coe_zero, map_zero]
  rw [← Subalgebra.val_apply, map_sum, map_sum] at hval
  have hterm :
      (∑ I : S, coeffB k n K.1 ((descentSubalgebra k n).val (c I • dynkinLeftMul k n q
        ⟨basisB k n I.1, basisB_mem_descentSubalgebra k n I.1⟩))) =
      c K * dynkinEigenval k n q K.1 := by
    refine (Finset.sum_eq_single K (fun I _ hIK ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ K) h)).trans ?_
    · rw [Subalgebra.val_apply, SetLike.val_smul, dynkinLeftMul_apply, map_smul, smul_eq_mul]
      by_cases hcI : c I = 0
      · rw [hcI, zero_mul]
      · have hIT : I ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hcI⟩
        have hcard : K.1.card ≤ I.1.card := hKmin I hIT
        have hnot : ¬ I.1 ⊆ K.1 := fun hsub ↦
          hIK (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard))
        rw [coeffB_dynkinQ_mul_basisB_of_not_subset k n q hnot, mul_zero]
    · rw [Subalgebra.val_apply, SetLike.val_smul, dynkinLeftMul_apply, map_smul, smul_eq_mul,
        coeffB_dynkinQ_mul_basisB_self k hn q K.1]
  rw [hterm] at hval
  rcases mul_eq_zero.mp hval with h1 | h2
  · exact hcK h1
  · exact hS K.1 K.2 h2

private theorem card_le_finrank_range_of_eigenval_ne_zero (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) (q : k) (S : Finset (Finset (Fin (n - 1))))
    (hS : ∀ I ∈ S, dynkinEigenval k n q I ≠ 0) :
    S.card ≤ Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) := by
  have hfin : Module.Finite k (descentSubalgebra k n) := finite_descentSubalgebra k n
  let v : S → LinearMap.range (dynkinLeftMul k n q) := fun I ↦
    (dynkinLeftMul k n q).rangeRestrict
      ⟨basisB k n I.1, basisB_mem_descentSubalgebra k n I.1⟩
  have hcomp :
      (LinearMap.range (dynkinLeftMul k n q)).subtype ∘ v =
        fun I : S ↦ dynkinLeftMul k n q
          ⟨basisB k n I.1, basisB_mem_descentSubalgebra k n I.1⟩ := by
    ext I
    rfl
  have hli : LinearIndependent k v :=
    LinearIndependent.of_comp (LinearMap.range (dynkinLeftMul k n q)).subtype
      (hcomp ▸ linearIndependent_dynkinLeftMul_of_eigenval_ne_zero k hn q S hS)
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

private theorem dynkinEigenval_ne_zero_of_not_rootOfUnity (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) {q : k} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (I : Finset (Fin (n - 1))) :
    dynkinEigenval k n q I ≠ 0 := by
  have hprod :
      ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ 1 - q ^ (v : ℕ)).prod ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro hmem
    rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
    exact hq (v : ℕ) v.pos (sub_eq_zero.mp hv).symm
  rw [← one_sub_mul_dynkinEigenval k hn q I] at hprod
  exact right_ne_zero_of_mul hprod

/-- When `0 < n` and `q` is not a root of unity, the image of `\mathbf{V}_n^{(q)}` on `\Sigma_n`
is the entire descent algebra `\Sigma_n`. -/
theorem range_dynkinLeftMul_eq_top_of_not_rootOfUnity (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) {q : k} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    LinearMap.range (dynkinLeftMul k n q) = ⊤ := by
  have hfin : Module.Finite k (descentSubalgebra k n) := finite_descentSubalgebra k n
  have hle : 2 ^ (n - 1) ≤ Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) := by
    simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using
      card_le_finrank_range_of_eigenval_ne_zero k hn q Finset.univ
        fun I _ ↦ dynkinEigenval_ne_zero_of_not_rootOfUnity k hn hq I
  have hge : Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) ≤ 2 ^ (n - 1) := by
    calc Module.finrank k (LinearMap.range (dynkinLeftMul k n q))
        ≤ Module.finrank k (descentSubalgebra k n) := Submodule.finrank_le _
      _ = 2 ^ (n - 1) := finrank_descentSubalgebra k n
  exact Submodule.eq_top_of_finrank_eq
    ((le_antisymm hge hle).trans (finrank_descentSubalgebra k n).symm)

/-- When `0 < n` and `q` is not a root of unity, left multiplication by `\mathbf{V}_n^{(q)}` on
`\Sigma_n` is bijective. -/
theorem bijective_dynkinLeftMul_of_not_rootOfUnity (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) {q : k} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    Function.Bijective (dynkinLeftMul k n q) := by
  have hfin : Module.Finite k (descentSubalgebra k n) := finite_descentSubalgebra k n
  have hsurj : Function.Surjective (dynkinLeftMul k n q) :=
    LinearMap.range_eq_top.mp (range_dynkinLeftMul_eq_top_of_not_rootOfUnity k hn hq)
  exact ⟨(LinearMap.injective_iff_surjective).mpr hsurj, hsurj⟩

/-- When `0 < n` and `q` is not a root of unity, the `k`-dimension of
`\mathbf{V}_n^{(q)} \Sigma_n` is `2^{n - 1}`. -/
theorem finrank_range_dynkinLeftMul_of_not_rootOfUnity (k : Type*) [Field k] {n : ℕ}
    (hn : 0 < n) {q : k} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) = 2 ^ (n - 1) := by
  rw [range_dynkinLeftMul_eq_top_of_not_rootOfUnity k hn hq, finrank_top,
    finrank_descentSubalgebra k n]

/-- The finset of subsets `I ⊆ [n - 1]` whose associated composition `comp(I)` contains no
multiple of `p`. -/
@[nolint defsWithUnderscore]
def goodSubsets (p n : ℕ) : Finset (Finset (Fin (n - 1))) :=
  Finset.univ.filter fun I : Finset (Fin (n - 1)) ↦
    ∀ v ∈ DualEquivalence.descentSetToComp n I, ¬ p ∣ (v : ℕ)

/-- Definitional expansion of `goodSubsets`. -/
theorem goodSubsets_def (p n : ℕ) :
    goodSubsets p n =
      Finset.univ.filter fun I : Finset (Fin (n - 1)) ↦
        ∀ v ∈ DualEquivalence.descentSetToComp n I, ¬ p ∣ (v : ℕ) := by
  rw [goodSubsets]

/-- Membership characterization for `goodSubsets`. -/
@[simp]
theorem mem_goodSubsets_iff {p n : ℕ} {I : Finset (Fin (n - 1))} :
    I ∈ goodSubsets p n ↔ ∀ v ∈ DualEquivalence.descentSetToComp n I, ¬ p ∣ (v : ℕ) := by
  simp only [goodSubsets_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `1 < p` and `0 < n`, the number of subsets avoiding multiples of `p` in `comp(I)`
equals the generalized order-`p` Fibonacci number `pFib p n`. -/
theorem card_goodSubsets_eq_pFib {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    (goodSubsets p n).card = pFib p n := by
  have hbij : (goodSubsets p n).card = (compsAvoidMult p n).card := by
    refine Finset.card_bij (fun I _ ↦ DualEquivalence.descentSetToComp n I) ?_ ?_ ?_
    · intro I hI
      exact mem_compsAvoidMult_iff.mpr
        ⟨DualEquivalence.compWeight_descentSetToComp n I, mem_goodSubsets_iff.mp hI⟩
    · intro I₁ _ I₂ _ heq
      exact (DualEquivalence.descentSetCompEquiv n).injective
        (Subtype.ext (by simpa only [DualEquivalence.descentSetCompEquiv_apply] using heq))
    · intro α hα
      rw [mem_compsAvoidMult_iff] at hα
      let I := (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hα.1⟩
      have hcomp : DualEquivalence.descentSetToComp n I = α := by
        rw [← DualEquivalence.descentSetCompEquiv_apply n I]
        exact congrArg Subtype.val ((DualEquivalence.descentSetCompEquiv n).apply_symm_apply _)
      refine ⟨I, mem_goodSubsets_iff.mpr ?_, hcomp⟩
      simpa only [hcomp] using hα.2
  rw [hbij, card_compsAvoidMult_eq_pFib hp hn]

private noncomputable def coeffBSub (k : Type*) [CommRing k] (n : ℕ)
    (K : Finset (Fin (n - 1))) : descentSubalgebra k n →ₗ[k] k :=
  (coeffB k n K).comp (descentSubalgebra k n).val.toLinearMap

private noncomputable def badRel (k : Type*) [CommRing k] {n p : ℕ} (hn : 0 < n)
    (K : Finset (Fin (n - 1))) : descentSubalgebra k n →ₗ[k] k := by
  classical
  exact if _ : p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ) then
    coeffBSub k n K
  else if hm : ∃ m : ℕ, ∃ _ : m + 1 < (DualEquivalence.descentSetToComp n K).length,
      p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ) then
    let m := Classical.choose hm
    let hm' : m + 1 < (DualEquivalence.descentSetToComp n K).length :=
      (Classical.choose_spec hm).1
    coeffBSub k n (K.erase (cutPoint K m hm')) + coeffBSub k n K
  else 0

private theorem exists_cut_dvd_of_not_good (p : ℕ) {n : ℕ} (hn : 0 < n)
    {K : Finset (Fin (n - 1))} (hK : K ∉ goodSubsets p n)
    (hnotlast : ¬ p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ)) :
    ∃ m : ℕ, ∃ _ : m + 1 < (DualEquivalence.descentSetToComp n K).length,
      p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ) := by
  rw [mem_goodSubsets_iff, not_forall] at hK
  rcases hK with ⟨v, hv⟩
  rw [not_imp, not_not] at hv
  rcases List.mem_iff_getElem.mp hv.1 with ⟨m, hm_lt, hvm⟩
  have hne : m + 1 ≠ (DualEquivalence.descentSetToComp n K).length := by
    intro heq
    have hlast : (DualEquivalence.descentSetToComp n K)[m]'hm_lt =
        (DualEquivalence.descentSetToComp n K).getLast
          (descentSetToComp_ne_nil_of_pos hn K) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    apply hnotlast
    rw [← hlast, hvm]
    exact hv.2
  refine ⟨m, by omega, ?_⟩
  simpa only [hvm] using hv.2

private theorem badRel_apply_range_eq_zero (k : Type*) [Field k] {n p : ℕ} (hn : 0 < n)
    (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p) {K : Finset (Fin (n - 1))}
    (hK : K ∉ goodSubsets p n) {f : descentSubalgebra k n}
    (hf : f ∈ LinearMap.range (dynkinLeftMul k n q)) :
    badRel k hn (p := p) K f = 0 := by
  classical
  rw [badRel]
  by_cases hlast : p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ)
  · rw [dite_eq_left hlast]
    exact coeffB_eq_zero_of_dvd_getLast k hn hp hq K hlast f hf
  · have hm : ∃ m : ℕ, ∃ _ : m + 1 < (DualEquivalence.descentSetToComp n K).length,
        p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ) :=
      exists_cut_dvd_of_not_good p hn hK hlast
    rw [dite_eq_right hlast, dite_eq_left hm]
    let m := Classical.choose hm
    let hm' : m + 1 < (DualEquivalence.descentSetToComp n K).length :=
      (Classical.choose_spec hm).1
    have hdiv : p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ) :=
      (Classical.choose_spec hm).2
    change coeffB k n (K.erase (cutPoint K m hm')) f.1 + coeffB k n K f.1 = 0
    rw [coeffB_erase_cutPoint_eq_neg k hn hp hq K m hm' hdiv f hf, neg_add_cancel]

private theorem badRel_basisB_self (k : Type*) [CommRing k] {n p : ℕ} (hn : 0 < n)
    {K : Finset (Fin (n - 1))} (hK : K ∉ goodSubsets p n) :
    badRel k hn (p := p) K ⟨basisB k n K, basisB_mem_descentSubalgebra k n K⟩ = 1 := by
  classical
  rw [badRel]
  by_cases hlast : p ∣ ((DualEquivalence.descentSetToComp n K).getLast
      (descentSetToComp_ne_nil_of_pos hn K) : ℕ)
  · rw [dite_eq_left hlast]
    change coeffB k n K (basisB k n K) = 1
    rw [coeffB_basisB, ite_eq_left rfl]
  · have hm : ∃ m : ℕ, ∃ _ : m + 1 < (DualEquivalence.descentSetToComp n K).length,
        p ∣ ((DualEquivalence.descentSetToComp n K)[m]'(by omega) : ℕ) :=
      exists_cut_dvd_of_not_good p hn hK hlast
    rw [dite_eq_right hlast, dite_eq_left hm]
    let m := Classical.choose hm
    let hm' : m + 1 < (DualEquivalence.descentSetToComp n K).length :=
      (Classical.choose_spec hm).1
    have hmem : cutPoint K m hm' ∈ K := cutPoint_mem K m hm'
    have hcard : (K.erase (cutPoint K m hm')).card < K.card := by
      have hpos : 0 < K.card := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [Finset.card_erase_of_mem hmem]
      omega
    have hne : K ≠ K.erase (cutPoint K m hm') := fun heq ↦ by
      rw [← heq] at hcard
      exact lt_irrefl _ hcard
    change coeffB k n (K.erase (cutPoint K m hm')) (basisB k n K) +
        coeffB k n K (basisB k n K) = 1
    rw [coeffB_basisB, coeffB_basisB, ite_eq_right hne, ite_eq_left rfl, zero_add]

private theorem badRel_basisB_of_card_le_ne (k : Type*) [CommRing k] {n p : ℕ} (hn : 0 < n)
    {L K : Finset (Fin (n - 1))} (hle : L.card ≤ K.card) (hne : L ≠ K) :
    badRel k hn (p := p) L ⟨basisB k n K, basisB_mem_descentSubalgebra k n K⟩ = 0 := by
  classical
  rw [badRel]
  by_cases hlast : p ∣ ((DualEquivalence.descentSetToComp n L).getLast
      (descentSetToComp_ne_nil_of_pos hn L) : ℕ)
  · rw [dite_eq_left hlast]
    change coeffB k n L (basisB k n K) = 0
    rw [coeffB_basisB, ite_eq_right hne.symm]
  · rw [dite_eq_right hlast]
    by_cases hm : ∃ m : ℕ, ∃ _ : m + 1 < (DualEquivalence.descentSetToComp n L).length,
        p ∣ ((DualEquivalence.descentSetToComp n L)[m]'(by omega) : ℕ)
    · rw [dite_eq_left hm]
      let m := Classical.choose hm
      let hm' : m + 1 < (DualEquivalence.descentSetToComp n L).length :=
        (Classical.choose_spec hm).1
      have hmem : cutPoint L m hm' ∈ L := cutPoint_mem L m hm'
      have hcard : (L.erase (cutPoint L m hm')).card < K.card := by
        have hpos : 0 < L.card := Finset.card_pos.mpr ⟨_, hmem⟩
        rw [Finset.card_erase_of_mem hmem]
        omega
      have hne' : K ≠ L.erase (cutPoint L m hm') := fun heq ↦ by
        rw [← heq] at hcard
        exact lt_irrefl _ hcard
      change coeffB k n (L.erase (cutPoint L m hm')) (basisB k n K) +
          coeffB k n L (basisB k n K) = 0
      rw [coeffB_basisB, coeffB_basisB, ite_eq_right hne', ite_eq_right hne.symm, add_zero]
    · rw [dite_eq_right hm]
      rfl

/-- When `0 < n` and `q` is a primitive `p`-th root of unity with `1 < p`, the `k`-dimension of
`\mathbf{V}_n^{(q)} \Sigma_n` equals the order-`p` Fibonacci number `pFib p n`. -/
theorem finrank_range_dynkinLeftMul_of_isPrimitiveRoot (k : Type*) [Field k] {n p : ℕ}
    (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p) :
    Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) = pFib p n := by
  have hfin : Module.Finite k (descentSubalgebra k n) := finite_descentSubalgebra k n
  have hlower : (goodSubsets p n).card ≤
      Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) := by
    refine card_le_finrank_range_of_eigenval_ne_zero k hn q (goodSubsets p n) fun I hI h0 ↦ ?_
    rw [dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot k hn hp hq I] at h0
    rcases h0 with ⟨v, hv, hdvd⟩
    exact mem_goodSubsets_iff.mp hI v hv hdvd
  let bad : Finset (Finset (Fin (n - 1))) := Finset.univ \ goodSubsets p n
  let Φ : descentSubalgebra k n →ₗ[k] (bad → k) :=
    LinearMap.pi fun L ↦ badRel k hn (p := p) L.1
  have hle_ker : LinearMap.range (dynkinLeftMul k n q) ≤ LinearMap.ker Φ := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext L
    exact badRel_apply_range_eq_zero k hn hp hq (Finset.mem_sdiff.mp L.2).2 hf
  have hsingle : ∀ d : ℕ, ∀ L : bad, n - 1 - L.1.card = d →
      Pi.single L (1 : k) ∈ LinearMap.range Φ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro L hLd
      let bL : descentSubalgebra k n := ⟨basisB k n L.1, basisB_mem_descentSubalgebra k n L.1⟩
      let F : Finset bad := Finset.univ.filter fun L' : bad ↦ L.1.card < L'.1.card
      have hexp : Φ bL =
          Pi.single L (1 : k) + ∑ L' ∈ F, badRel k hn (p := p) L'.1 bL • Pi.single L' (1 : k) := by
        ext M
        rw [Pi.add_apply, Finset.sum_apply]
        simp only [Φ, LinearMap.pi_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, eq_comm (a := M), Finset.sum_ite_eq']
        by_cases hML : M = L
        · subst hML
          have hnotF : M ∉ F := by simp [F]
          rw [ite_eq_left rfl, ite_eq_right hnotF, add_zero]
          exact badRel_basisB_self k hn (Finset.mem_sdiff.mp M.2).2
        · rw [ite_eq_right (Ne.symm hML), zero_add]
          rcases lt_or_ge L.1.card M.1.card with hlt | hle
          · have hinF : M ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ M, hlt⟩
            rw [ite_eq_left hinF]
          · have hnotF : M ∉ F := fun hinF ↦
              not_lt_of_ge hle (Finset.mem_filter.mp hinF).2
            rw [ite_eq_right hnotF]
            exact badRel_basisB_of_card_le_ne k hn hle (fun h ↦ hML (Subtype.ext h))
      have hsum_mem :
          (∑ L' ∈ F, badRel k hn (p := p) L'.1 bL • Pi.single L' (1 : k)) ∈
            LinearMap.range Φ := by
        refine Submodule.sum_mem _ fun L' hL' ↦ Submodule.smul_mem _ _ ?_
        have hlt : L.1.card < L'.1.card := (Finset.mem_filter.mp hL').2
        have hle' : L'.1.card ≤ n - 1 :=
          (Finset.card_le_univ L'.1).trans_eq (Fintype.card_fin (n - 1))
        exact ih (n - 1 - L'.1.card) (by omega) L' rfl
      have hsub : Pi.single L (1 : k) =
          Φ bL - ∑ L' ∈ F, badRel k hn (p := p) L'.1 bL • Pi.single L' (1 : k) := by
        rw [hexp, add_sub_cancel_right]
      rw [hsub]
      exact (LinearMap.range Φ).sub_mem ⟨bL, rfl⟩ hsum_mem
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = ∑ L : bad, y L • Pi.single L (1 : k) := by
      ext M
      rw [Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun L _ ↦ Submodule.smul_mem _ _ (hsingle _ L rfl)
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_descentSubalgebra k n] at hrk
  have hgood_le : (goodSubsets p n).card ≤ 2 ^ (n - 1) := by
    calc (goodSubsets p n).card
        ≤ (Finset.univ : Finset (Finset (Fin (n - 1)))).card :=
          Finset.card_le_univ _
      _ = 2 ^ (n - 1) := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hbad_card : bad.card = 2 ^ (n - 1) - (goodSubsets p n).card := by
    dsimp only [bad]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hker_card : Module.finrank k (LinearMap.ker Φ) = (goodSubsets p n).card := by
    omega
  have hupper : Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) ≤
      (goodSubsets p n).card := by
    calc Module.finrank k (LinearMap.range (dynkinLeftMul k n q))
        ≤ Module.finrank k (LinearMap.ker Φ) := Submodule.finrank_mono hle_ker
      _ = (goodSubsets p n).card := hker_card
  exact (le_antisymm hupper hlower).trans (card_goodSubsets_eq_pFib hp hn)

/-- Identifying the embedded image of `dynkinLeftMul k n q` in `k S_n` with the image of
`descentSubmodule k n` under left multiplication by `\mathbf{V}_n^{(q)}`. -/
theorem map_mulLeft_dynkinQ_descentSubmodule_eq (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    Submodule.map (LinearMap.mulLeft k (dynkinQ k n q)) (descentSubmodule k n) =
      Submodule.map (descentSubalgebra k n).val.toLinearMap
        (LinearMap.range (dynkinLeftMul k n q)) := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply, LinearMap.mem_range,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hf' : f ∈ descentSubalgebra k n := (mem_descentSubalgebra_iff k n f).mpr hf
    exact ⟨⟨dynkinQ k n q * f, (descentSubalgebra k n).mul_mem
      (dynkinQ_mem_descentSubalgebra k n q) hf'⟩,
      ⟨⟨f, hf'⟩, Subtype.ext (dynkinLeftMul_apply k n q ⟨f, hf'⟩)⟩, rfl⟩
  · rintro ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    exact ⟨g, (mem_descentSubalgebra_iff k n g).mp hg, (dynkinLeftMul_apply k n q ⟨g, hg⟩).symm⟩

private theorem finrank_map_mulLeft_dynkinQ_eq (k : Type*) [Field k] (n : ℕ) (q : k) :
    Module.finrank k
        (Submodule.map (LinearMap.mulLeft k (dynkinQ k n q)) (descentSubmodule k n)) =
      Module.finrank k (LinearMap.range (dynkinLeftMul k n q)) := by
  let f : LinearMap.range (dynkinLeftMul k n q) →ₗ[k]
      MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    (descentSubalgebra k n).val.toLinearMap.comp
      (LinearMap.range (dynkinLeftMul k n q)).subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hrange : LinearMap.range f =
      Submodule.map (LinearMap.mulLeft k (dynkinQ k n q)) (descentSubmodule k n) := by
    rw [map_mulLeft_dynkinQ_descentSubmodule_eq]
    change LinearMap.range
        ((descentSubalgebra k n).val.toLinearMap.comp
          (LinearMap.range (dynkinLeftMul k n q)).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrange, LinearMap.finrank_range_of_inj hf]

/-- Dimension of `\mathbf{V}_n^{(q)} \Sigma_n` viewed as a submodule of `k S_n` when `0 < n` and
`q` is not a root of unity. -/
theorem finrank_map_mulLeft_dynkinQ_descentSubmodule_of_not_rootOfUnity (k : Type*) [Field k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    Module.finrank k
        (Submodule.map (LinearMap.mulLeft k (dynkinQ k n q)) (descentSubmodule k n)) =
      2 ^ (n - 1) := by
  rw [finrank_map_mulLeft_dynkinQ_eq,
    finrank_range_dynkinLeftMul_of_not_rootOfUnity k hn hq]

/-- Dimension of `\mathbf{V}_n^{(q)} \Sigma_n` viewed as a submodule of `k S_n` when `0 < n` and
`q` is a primitive `p`-th root of unity with `1 < p`. -/
theorem finrank_map_mulLeft_dynkinQ_descentSubmodule_of_isPrimitiveRoot (k : Type*) [Field k]
    {n p : ℕ} (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p) :
    Module.finrank k
        (Submodule.map (LinearMap.mulLeft k (dynkinQ k n q)) (descentSubmodule k n)) =
      pFib p n := by
  rw [finrank_map_mulLeft_dynkinQ_eq,
    finrank_range_dynkinLeftMul_of_isPrimitiveRoot k hn hp hq]

/-- When `1 < p ≤ n` and `q` is a primitive `p`-th root of unity, the image
`\mathbf{V}_n^{(q)} \Sigma_n` is a proper subspace of `\Sigma_n`. -/
theorem range_dynkinLeftMul_lt_top_of_le (k : Type*) [Field k] {n p : ℕ} (hn : 0 < n)
    (hp : 1 < p) (hpn : p ≤ n) {q : k} (hq : IsPrimitiveRoot q p) :
    LinearMap.range (dynkinLeftMul k n q) < ⊤ := by
  have hne : ∃ K : Finset (Fin (n - 1)), K ∉ goodSubsets p n := by
    let pPos : ℕ+ := ⟨p, by omega⟩
    by_cases hlt : p < n
    · let remPos : ℕ+ := ⟨n - p, Nat.sub_pos_of_lt hlt⟩
      let α : List ℕ+ := [pPos, remPos]
      have hw : NSym.compWeight α = n := by
        rw [NSym.compWeight_cons, NSym.compWeight_singleton]
        change p + (n - p) = n
        omega
      let K := (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩
      refine ⟨K, fun hmem ↦ ?_⟩
      have hcomp : DualEquivalence.descentSetToComp n K = α := by
        rw [← DualEquivalence.descentSetCompEquiv_apply n K]
        exact congrArg Subtype.val ((DualEquivalence.descentSetCompEquiv n).apply_symm_apply _)
      exact mem_goodSubsets_iff.mp hmem pPos (hcomp ▸ List.mem_cons_self ..) (dvd_refl p)
    · let α : List ℕ+ := [pPos]
      have hw : NSym.compWeight α = n := by
        rw [NSym.compWeight_singleton]
        change p = n
        omega
      let K := (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩
      refine ⟨K, fun hmem ↦ ?_⟩
      have hcomp : DualEquivalence.descentSetToComp n K = α := by
        rw [← DualEquivalence.descentSetCompEquiv_apply n K]
        exact congrArg Subtype.val ((DualEquivalence.descentSetCompEquiv n).apply_symm_apply _)
      exact mem_goodSubsets_iff.mp hmem pPos (hcomp ▸ List.mem_cons_self ..) (dvd_refl p)
  rcases hne with ⟨K, hK⟩
  have hsub : goodSubsets p n ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
      hK (heq.symm ▸ Finset.mem_univ K)⟩
  have hlt_card : (goodSubsets p n).card < 2 ^ (n - 1) := by
    simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using
      Finset.card_lt_card hsub
  rw [card_goodSubsets_eq_pFib hp hn,
    ← finrank_range_dynkinLeftMul_of_isPrimitiveRoot k hn hp hq] at hlt_card
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  rw [htop, finrank_top, finrank_descentSubalgebra k n] at hlt_card
  exact lt_irrefl _ hlt_card

private theorem isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 :=
  IsPrimitiveRoot.neg_one 0 (by decide)

private theorem pFib_two_three : pFib 2 3 = 2 := by
  have h1 : pFib 2 1 = 1 := by rw [pFib_of_lt (by decide) (by decide)]; norm_num
  have h2 : pFib 2 2 = 1 := by
    rw [pFib_of_le le_rfl (by decide)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), Nat.sub_self, pFib_zero, h1]
  rw [pFib_of_le (by decide) (by decide)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), h2, h1]

/-- Non-vacuity witness for the image-dimension theorem: over `ℚ` at `n = 3, p = 2, q = -1`,
the image has dimension `pFib 2 3 = 2 < 2^2 = 4`. -/
theorem corollary_rank_nonvacuous :
    IsPrimitiveRoot (-1 : ℚ) 2 ∧ 1 < 2 ∧ 2 ≤ 3 ∧
      Module.finrank ℚ (LinearMap.range (dynkinLeftMul ℚ 3 (-1))) = pFib 2 3 ∧
      pFib 2 3 = 2 ∧ LinearMap.range (dynkinLeftMul ℚ 3 (-1)) < ⊤ := by
  have hdim : Module.finrank ℚ (LinearMap.range (dynkinLeftMul ℚ 3 (-1))) = pFib 2 3 :=
    finrank_range_dynkinLeftMul_of_isPrimitiveRoot ℚ (by decide) (by decide)
      isPrimitiveRoot_neg_one_rat
  have hlt : LinearMap.range (dynkinLeftMul ℚ 3 (-1)) < ⊤ :=
    range_dynkinLeftMul_lt_top_of_le ℚ (by decide) (by decide) (by decide)
      isPrimitiveRoot_neg_one_rat
  exact ⟨isPrimitiveRoot_neg_one_rat, by decide, by decide, hdim, pFib_two_three, hlt⟩

end ImageSpaceDimension

/-! ### 3. Explicit `q = -1` Expansion -/

section NegOneExpansion

/-- Explicit `\mathbf{B}`-basis expansion at `q = -1` (`\mathbf{V}_n^+ = \mathbf{V}_n^{(-1)}`)
over any commutative ring `k` with `0 < n`:
`\mathbf{V}_n^{(-1)} \mathbf{B}_I = 2^{|I|} \sum_{K \supseteq I,\,
\overline{K|I} \cap 2\mathbb{N} = \emptyset} (-1)^{n - 1 - |K|} \mathbf{B}_K`. -/
theorem dynkinQ_neg_one_mul_basisB (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin (n - 1))) :
    dynkinQ k n (-1) * basisB k n I =
      ((2 : k) ^ I.card) •
        ∑ K : Finset (Fin (n - 1)) with
            I ⊆ K ∧ ∀ v ∈ subsetSplitRight n K I, ¬ 2 ∣ (v : ℕ),
          ((-1 : k) ^ (n - 1 - K.card)) • basisB k n K := by
  have hinv : Ring.inverse (-1 : k) = -1 := by
    have hmul : (-1 : k) * Ring.inverse (-1 : k) = 1 :=
      Ring.mul_inverse_cancel (-1 : k) isUnit_neg_one
    calc Ring.inverse (-1 : k)
        = (-1 : k) * ((-1 : k) * Ring.inverse (-1 : k)) := by
            rw [← mul_assoc, neg_one_mul, neg_neg, one_mul]
      _ = -1 := by rw [hmul, mul_one]
  have htwo : (1 : k) - (-1 : k) = 2 := by ring
  rw [dynkinQ_mul_basisB k hn isUnit_neg_one I, hinv, htwo, Finset.smul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (I ⊆ ·))
    (fun K ↦ ∀ v ∈ subsetSplitRight n K I, ¬ 2 ∣ (v : ℕ))]
  have hzero :
      (∑ K ∈ (Finset.univ.filter (I ⊆ ·)).filter
          (fun K ↦ ¬ ∀ v ∈ subsetSplitRight n K I, ¬ 2 ∣ (v : ℕ)),
        ((-1 : k) ^ K.card * (-1 : k) ^ (n - 1) * (2 : k) ^ I.card *
          ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt (-1 : k) (v : ℕ)).prod) •
            basisB k n K) = 0 := by
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have hnot : ¬ ∀ v ∈ subsetSplitRight n K I, ¬ 2 ∣ (v : ℕ) := (Finset.mem_filter.mp hK).2
    push Not at hnot
    rcases hnot with ⟨v, hv, hv2⟩
    have hq0 : qInt (-1 : k) (v : ℕ) = 0 := by
      rw [qInt_neg_one, ite_eq_left (even_iff_two_dvd.mpr hv2)]
    have hmem : (0 : k) ∈ (subsetSplitRight n K I).map fun u : ℕ+ ↦ qInt (-1 : k) (u : ℕ) :=
      List.mem_map.mpr ⟨v, hv, hq0⟩
    rw [List.prod_eq_zero hmem, mul_zero, zero_smul]
  rw [hzero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hodd : ∀ v ∈ subsetSplitRight n K I, ¬ 2 ∣ (v : ℕ) := (Finset.mem_filter.mp hK).2.2
  have hprod :
      ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt (-1 : k) (v : ℕ)).prod = 1 := by
    refine List.prod_eq_one fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    rw [qInt_neg_one, ite_eq_right (mt even_iff_two_dvd.mp (hodd v hv))]
  have hcard : K.card ≤ n - 1 :=
    (Finset.card_le_univ K).trans_eq (Fintype.card_fin (n - 1))
  have hsign : (-1 : k) ^ K.card * (-1 : k) ^ (n - 1) = (-1 : k) ^ (n - 1 - K.card) := by
    calc (-1 : k) ^ K.card * (-1 : k) ^ (n - 1)
        = (-1 : k) ^ K.card * ((-1 : k) ^ K.card * (-1 : k) ^ (n - 1 - K.card)) := by
            conv_lhs => rhs; rw [← Nat.add_sub_of_le hcard, pow_add]
      _ = ((-1 : k) * (-1 : k)) ^ K.card * (-1 : k) ^ (n - 1 - K.card) := by
            rw [← mul_assoc, ← mul_pow]
      _ = (-1 : k) ^ (n - 1 - K.card) := by
            rw [neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hprod, mul_one, hsign, mul_comm ((-1 : k) ^ (n - 1 - K.card)), smul_smul]

/-- Counterexample at `n = 1, p = 1, q = 1` showing the missing `1 < p` hypothesis in line 714:
`1` is a primitive `1`-st root of unity in `ℚ` with `1 ≤ 1`, yet the image of
`\mathbf{V}_1^{(1)}` is all of `\Sigma_1`, not a proper subspace. -/
theorem range_dynkinLeftMul_eq_top_at_one :
    IsPrimitiveRoot (1 : ℚ) 1 ∧ 1 ≤ 1 ∧
      LinearMap.range (dynkinLeftMul ℚ 1 1) = ⊤ ∧
      ¬ LinearMap.range (dynkinLeftMul ℚ 1 1) < ⊤ := by
  have htop : LinearMap.range (dynkinLeftMul ℚ 1 1) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    refine ⟨g, Subtype.ext ?_⟩
    rw [dynkinLeftMul_apply, dynkinQ_one, one_mul]
  exact ⟨IsPrimitiveRoot.one, le_rfl, htop, by rw [htop]; exact lt_irrefl ⊤⟩

/-- Counterexample at `n = 0, I = \emptyset` showing that lines 718–721 literally require the
`0 < n` hypothesis of Theorem 2 (`thm.vnq`): `\mathbf{V}_0^{(-1)} \mathbf{B}_\emptyset = 0`
whereas the right-hand side equals `-1` (with exact integer exponent `-1`). -/
theorem dynkinQ_neg_one_mul_basisB_zero_n :
    dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1))) = 0 ∧
      ((2 : ℚ) ^ (∅ : Finset (Fin (0 - 1))).card) •
        ∑ K : Finset (Fin (0 - 1)) with
            ∅ ⊆ K ∧ ∀ v ∈ subsetSplitRight 0 K ∅, ¬ 2 ∣ (v : ℕ),
          ((-1 : ℚ) ^ ((0 : ℤ) - 1 - (K.card : ℤ))) • basisB ℚ 0 K = -1 ∧
      dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1))) ≠
        ((2 : ℚ) ^ (∅ : Finset (Fin (0 - 1))).card) •
          ∑ K : Finset (Fin (0 - 1)) with
              ∅ ⊆ K ∧ ∀ v ∈ subsetSplitRight 0 K ∅, ¬ 2 ∣ (v : ℕ),
            ((-1 : ℚ) ^ ((0 : ℤ) - 1 - (K.card : ℤ))) • basisB ℚ 0 K := by
  have hlhs : dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1))) = 0 := by
    rw [dynkinQ_zero_n, zero_mul]
  have hcomp0 : DualEquivalence.descentSetToComp 0 (∅ : Finset (Fin (0 - 1))) = [] := by
    have hw := DualEquivalence.compWeight_descentSetToComp 0 (∅ : Finset (Fin (0 - 1)))
    cases h : DualEquivalence.descentSetToComp 0 (∅ : Finset (Fin (0 - 1))) with
    | nil => rfl
    | cons a _ => rw [h, NSym.compWeight_cons] at hw; have := a.pos; omega
  have hsplit0 : subsetSplitRight 0 (∅ : Finset (Fin (0 - 1))) ∅ = [] := by
    rw [subsetSplitRight_of_subset Subset.rfl, hcomp0]
    exact List.length_eq_zero_iff.mp
      (length_compSplitRight (coarsens_iff_exists_flatten.mpr ⟨[], rfl, rfl⟩))
  have hfilt : (Finset.univ.filter fun K : Finset (Fin (0 - 1)) ↦
      ∅ ⊆ K ∧ ∀ v ∈ subsetSplitRight 0 K ∅, ¬ 2 ∣ (v : ℕ)) = {∅} := by
    ext K
    have hK : K = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    rw [hK]
    simp only [Finset.mem_filter, Finset.mem_univ, Subset.rfl, hsplit0,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self, Finset.mem_singleton]
  have hrhs :
      ((2 : ℚ) ^ (∅ : Finset (Fin (0 - 1))).card) •
          ∑ K : Finset (Fin (0 - 1)) with
              ∅ ⊆ K ∧ ∀ v ∈ subsetSplitRight 0 K ∅, ¬ 2 ∣ (v : ℕ),
            ((-1 : ℚ) ^ ((0 : ℤ) - 1 - (K.card : ℤ))) • basisB ℚ 0 K = -1 := by
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul, basisB_empty]
    rw [show ((-1 : ℚ) ^ ((0 : ℤ) - 1 - ((0 : ℕ) : ℤ))) = -1 by norm_num, neg_one_smul]
  have hne : (0 : MonoidAlgebra ℚ (Equiv.Perm (Fin 0))) ≠ -1 := by
    intro h
    have hc := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 0)) ↦ x.coeff 1) h
    simp [MonoidAlgebra.one_def] at hc
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact hne⟩

/-- Non-vacuity witness for `dynkinQ_neg_one_mul_basisB` under `0 < n` (`n = 1, I = \emptyset`). -/
theorem dynkinQ_neg_one_mul_basisB_nonvacuous :
    dynkinQ ℚ 1 (-1) * basisB ℚ 1 (∅ : Finset (Fin (1 - 1))) = 1 ∧
      ((2 : ℚ) ^ (∅ : Finset (Fin (1 - 1))).card) •
        ∑ K : Finset (Fin (1 - 1)) with
            ∅ ⊆ K ∧ ∀ v ∈ subsetSplitRight 1 K ∅, ¬ 2 ∣ (v : ℕ),
          ((-1 : ℚ) ^ (1 - 1 - K.card)) • basisB ℚ 1 K = 1 := by
  have hlhs : dynkinQ ℚ 1 (-1) * basisB ℚ 1 (∅ : Finset (Fin (1 - 1))) = 1 := by
    rw [dynkinQ_one, basisB_empty, mul_one]
  exact ⟨hlhs, (dynkinQ_neg_one_mul_basisB ℚ Nat.one_pos ∅).symm.trans hlhs⟩

end NegOneExpansion

end Papers.arxiv_2504_09709

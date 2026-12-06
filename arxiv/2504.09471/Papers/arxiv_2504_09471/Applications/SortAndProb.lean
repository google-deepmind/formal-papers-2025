module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.Projection
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: Parallel Merge Sort and Probabilistic Urn Sampling

Formalization of Section 7.1.4 (parallel merge sort, `sections/7app_and_comp/7_1_4sort.tex`) and
Section 7.3 (simultaneous vs. sequential balls-in-urn sampling,
`sections/7app_and_comp/7_3_math_app.tex`) of arXiv:2504.09471v8 under standard Lean axioms.

- Matrix factorization & commutativity: `permMatrix_commute_of_disjoint_support`,
  `mergeRange_disjoint_commute`, `mergeSort8_pass1_commute`, `mergeSort8_pass2_commute`,
  `mergeSort8_cross_pass_not_commute`, `mergeSort8_matrix_prod_eq_revPerm`,
  `mergeSort8_exact_sorting`.
- OIE merge sort & complexity (see Formalization Note 3 in `README.md`): `oieMerge8`,
  `oieMergePasses_permEquiv`, `oieMerge8_ne_void_and_isComb`, `layerCost`,
  `totalParallelMergeTime`, `preCritical_sum_le`, `parallelMerge_upper_bound`,
  `erratum3_unbounded_ratio_at_k_eq_n`, `parallelMerge_sharp_bound`,
  `parallelMerge_isBigO_of_le_logb2`.
- Urn sampling (`⊕` vs. `⊗` & `m / n` projection): `drawAtomOIE`, `oieSimul`, `oieSeq`,
  `oieSimul_nonvoid_and_single_orbit`, `oieSeq_nonvoid_and_order_sensitive`, `drawSpace`,
  `redBalls`, `uniformDrawPMF`, `uniformDrawPMF_perm_invariant`, `uniformDrawPMF_marginal_ball`,
  `uniformDrawPMF_marginal_red`, `urnSampling_projection_equivalence`.
-/

public section

namespace Papers.arxiv_2504_09471

section ParallelMergeSortMatrices

/-- Permutations with disjoint fixed-point complements commute, and so do their permutation
matrices over any `NonAssocSemiring` (`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem permMatrix_commute_of_disjoint_support {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hdisj : Disjoint { i : Fin n | σ₁ i ≠ i } { i : Fin n | σ₂ i ≠ i }) :
    σ₁ * σ₂ = σ₂ * σ₁ ∧
      σ₁.permMatrix R * σ₂.permMatrix R = σ₂.permMatrix R * σ₁.permMatrix R := by
  have hp : Equiv.Perm.Disjoint σ₁ σ₂ := fun i ↦ by
    by_cases h1 : σ₁ i = i
    · exact Or.inl h1
    · right; by_contra h2; exact Set.disjoint_left.mp hdisj h1 h2
  exact ⟨hp.commute.eq, by rw [← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, hp.commute.eq]⟩

/-- Disjoint merge-range version of permutation-matrix commutativity
(`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeRange_disjoint_commute {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hfix₁ : ∀ i : Fin n, i ∉ Set.Icc a₁ b₁ → σ₁ i = i)
    (hfix₂ : ∀ i : Fin n, i ∉ Set.Icc a₂ b₂ → σ₂ i = i) :
    σ₁.permMatrix ℝ * σ₂.permMatrix ℝ = σ₂.permMatrix ℝ * σ₁.permMatrix ℝ :=
  (permMatrix_commute_of_disjoint_support (R := ℝ) (hdisj.mono
    (fun _ hi ↦ by by_contra hnot; exact hi (hfix₁ _ hnot))
    (fun _ hi ↦ by by_contra hnot; exact hi (hfix₂ _ hnot)))).2

/-- Unsorted 8-element input array `(499, 375, 233, 168, 100, 57, 28, 14)`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
def mergeSortInput8 : Fin 8 → ℝ := ![499, 375, 233, 168, 100, 57, 28, 14]
/-- Sorted 8-element output array `(14, 28, 57, 100, 168, 233, 375, 499)`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
def mergeSortOutput8 : Fin 8 → ℝ := ![14, 28, 57, 100, 168, 233, 375, 499]
/-- Pass-1 merge permutation swapping `0 ↔ 1`. -/
def perm1122 : Equiv.Perm (Fin 8) := Equiv.swap 0 1
/-- Pass-1 merge permutation swapping `2 ↔ 3`. -/
def perm3344 : Equiv.Perm (Fin 8) := Equiv.swap 2 3
/-- Pass-1 merge permutation swapping `4 ↔ 5`. -/
def perm5566 : Equiv.Perm (Fin 8) := Equiv.swap 4 5
/-- Pass-1 merge permutation swapping `6 ↔ 7`. -/
def perm7788 : Equiv.Perm (Fin 8) := Equiv.swap 6 7
/-- Pass-2 merge permutation swapping blocks `(0, 1) ↔ (2, 3)`. -/
def perm1234 : Equiv.Perm (Fin 8) := Equiv.swap 0 2 * Equiv.swap 1 3
/-- Pass-2 merge permutation swapping blocks `(4, 5) ↔ (6, 7)`. -/
def perm5678 : Equiv.Perm (Fin 8) := Equiv.swap 4 6 * Equiv.swap 5 7
/-- Pass-3 merge permutation swapping blocks `(0, 1, 2, 3) ↔ (4, 5, 6, 7)` (`i ↦ i + 4`). -/
def perm1458 : Equiv.Perm (Fin 8) :=
  ⟨fun i ↦ i + 4, fun i ↦ i + 4, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩

private lemma fin8_Icc_commute (σ₁ σ₂ : Equiv.Perm (Fin 8)) (a₁ b₁ a₂ b₂ : Fin 8)
    (h1 : ∀ i : Fin 8, (a₁ ≤ i ∧ i ≤ b₁) ∨ σ₁ i = i)
    (h2 : ∀ i : Fin 8, (a₂ ≤ i ∧ i ≤ b₂) ∨ σ₂ i = i)
    (hdisj : ∀ i : Fin 8, ¬ (a₁ ≤ i ∧ i ≤ b₁ ∧ a₂ ≤ i ∧ i ≤ b₂)) :
    σ₁.permMatrix ℝ * σ₂.permMatrix ℝ = σ₂.permMatrix ℝ * σ₁.permMatrix ℝ :=
  mergeRange_disjoint_commute
    (Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ hdisj i ⟨hi₁.1, hi₁.2, hi₂.1, hi₂.2⟩)
    (fun i hi ↦ (h1 i).resolve_left hi) (fun i hi ↦ (h2 i).resolve_left hi)

/-- All four Pass-1 merge permutation matrices commute pairwise
(`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeSort8_pass1_commute :
    perm1122.permMatrix ℝ * perm3344.permMatrix ℝ =
      perm3344.permMatrix ℝ * perm1122.permMatrix ℝ ∧
    perm1122.permMatrix ℝ * perm5566.permMatrix ℝ =
      perm5566.permMatrix ℝ * perm1122.permMatrix ℝ ∧
    perm1122.permMatrix ℝ * perm7788.permMatrix ℝ =
      perm7788.permMatrix ℝ * perm1122.permMatrix ℝ ∧
    perm3344.permMatrix ℝ * perm5566.permMatrix ℝ =
      perm5566.permMatrix ℝ * perm3344.permMatrix ℝ ∧
    perm3344.permMatrix ℝ * perm7788.permMatrix ℝ =
      perm7788.permMatrix ℝ * perm3344.permMatrix ℝ ∧
    perm5566.permMatrix ℝ * perm7788.permMatrix ℝ =
      perm7788.permMatrix ℝ * perm5566.permMatrix ℝ :=
  ⟨fin8_Icc_commute _ _ 0 1 2 3 (by decide) (by decide) (by decide),
    fin8_Icc_commute _ _ 0 1 4 5 (by decide) (by decide) (by decide),
    fin8_Icc_commute _ _ 0 1 6 7 (by decide) (by decide) (by decide),
    fin8_Icc_commute _ _ 2 3 4 5 (by decide) (by decide) (by decide),
    fin8_Icc_commute _ _ 2 3 6 7 (by decide) (by decide) (by decide),
    fin8_Icc_commute _ _ 4 5 6 7 (by decide) (by decide) (by decide)⟩

/-- Both Pass-2 merge permutation matrices commute (`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeSort8_pass2_commute :
    perm1234.permMatrix ℝ * perm5678.permMatrix ℝ =
      perm5678.permMatrix ℝ * perm1234.permMatrix ℝ :=
  fin8_Icc_commute _ _ 0 3 4 7 (by decide) (by decide) (by decide)

private lemma permMatrix_mul_ne_of_apply_ne {n : ℕ} {σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)}
    (i : Fin n) (h : (σ₂ * σ₁) i ≠ (τ₂ * τ₁) i) :
    σ₁.permMatrix ℝ * σ₂.permMatrix ℝ ≠ τ₁.permMatrix ℝ * τ₂.permMatrix ℝ := by
  intro heq; rw [← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul] at heq
  have h0 := congrFun (congrFun heq i) ((σ₂ * σ₁) i)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_true] at h0
  split_ifs at h0 with h2
  · exact h h2.symm
  · norm_num at h0

/-- Operations from distinct passes need not commute (`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeSort8_cross_pass_not_commute :
    perm1122.permMatrix ℝ * perm1234.permMatrix ℝ ≠
      perm1234.permMatrix ℝ * perm1122.permMatrix ℝ ∧
    perm1234.permMatrix ℝ * perm1458.permMatrix ℝ ≠
      perm1458.permMatrix ℝ * perm1234.permMatrix ℝ :=
  ⟨permMatrix_mul_ne_of_apply_ne 0 (by decide), permMatrix_mul_ne_of_apply_ne 0 (by decide)⟩

/-- The parenthesized 7-matrix merge-sort product equals `Fin.revPerm.permMatrix ℝ`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeSort8_matrix_prod_eq_revPerm :
    (perm1122.permMatrix ℝ * perm3344.permMatrix ℝ *
        perm5566.permMatrix ℝ * perm7788.permMatrix ℝ) *
      (perm1234.permMatrix ℝ * perm5678.permMatrix ℝ) *
      perm1458.permMatrix ℝ = Fin.revPerm.permMatrix ℝ := by
  simp only [← Matrix.permMatrix_mul, mul_assoc]
  rw [show perm1458 * (perm5678 * (perm1234 *
      (perm7788 * (perm5566 * (perm3344 * perm1122))))) = Fin.revPerm by
    ext i; fin_cases i <;> decide]

/-- Exact 8-element sorting theorem (`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem mergeSort8_exact_sorting :
    Matrix.vecMul mergeSortInput8
        ((perm1122.permMatrix ℝ * perm3344.permMatrix ℝ *
            perm5566.permMatrix ℝ * perm7788.permMatrix ℝ) *
          (perm1234.permMatrix ℝ * perm5678.permMatrix ℝ) *
          perm1458.permMatrix ℝ) = mergeSortOutput8 ∧
      Matrix.vecMul mergeSortInput8 (Fin.revPerm.permMatrix ℝ) = mergeSortOutput8 := by
  have hrev : Matrix.vecMul mergeSortInput8 (Fin.revPerm.permMatrix ℝ) = mergeSortOutput8 := by
    rw [Matrix.vecMul_permMatrix, Fin.revPerm_symm]
    ext i; fin_cases i <;> norm_num [mergeSortInput8, mergeSortOutput8]
  exact ⟨mergeSort8_matrix_prod_eq_revPerm ▸ hrev, hrev⟩

end ParallelMergeSortMatrices

section ParallelMergeSortOIE

/-- Atomic `OIE` with feasible intervals `I = { p | α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β }`. -/
def intervalAtomOIE (atom : String) (α β : ℝ) : OIE ℝ String :=
  let I : Set (ℝ × ℝ) := { p | α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β }
  OIE.mk [] { [p] | p ∈ I } I {atom}

private lemma fin_le_encard_iUnion_of_pairwiseDisjoint {n : ℕ} {A : Type*}
    {oies : Fin n → OIE ℝ A} (π : IdxTuple n)
    (hat : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i : Fin n ↦ (oies i).atoms)) :
    (n : ℕ∞) ≤ (⋃ i : Fin n, (oies (π i)).atoms).encard := by
  classical
  let f : Fin n → A := fun k ↦ (hat (π k)).choose
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hpi : π i ≠ π j := fun h ↦ hne (π.injective h)
    have hmemj : f i ∈ (oies (π j)).atoms := by
      have heq : f i = f j := hij
      rw [heq]
      exact (hat (π j)).choose_spec
    exact Set.disjoint_left.mp (hdisj trivial trivial hpi) (hat (π i)).choose_spec hmemj
  have hsub : Set.range f ⊆ ⋃ i : Fin n, (oies (π i)).atoms := by
    rintro a ⟨k, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, (hat (π k)).choose_spec⟩
  calc (n : ℕ∞) = ((Finset.univ.image f).card : ℕ∞) := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    _ = ((Finset.univ.image f : Finset A) : Set A).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ = (Set.range f).encard := by congr 1; ext a; simp
    _ ≤ (⋃ i : Fin n, (oies (π i)).atoms).encard := Set.encard_le_encard hsub

private lemma completeSeqAdd_uniformInterval_props {n : ℕ} (hn : 0 < n)
    (oies : Fin n → OIE ℝ String) (π : IdxTuple n) (α β : ℝ) (I : Set (ℝ × ℝ))
    (hI : ∀ i : Fin n, (oies i).intervals = I)
    (hbd : ∀ p ∈ I, α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β)
    (p₁ : ℝ × ℝ) (hp₁ : p₁ ∈ I) (hp₁_fst : p₁.1 = α)
    (p₂ : ℝ × ℝ) (hp₂ : p₂ ∈ I) (hp₂_snd : p₂.2 = β)
    (hat : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i : Fin n ↦ (oies i).atoms)) :
    completeSeqAdd oies ∅ π α β ≠ OIE.oieVoid ∧
      IsWellFormedOIE (completeSeqAdd oies ∅ π α β) ∧
      (1 < n → IsCombOIE (completeSeqAdd oies ∅ π α β)) ∧
      (completeSeqAdd oies ∅ π α β).atoms = (⋃ i : Fin n, (oies i).atoms) ∧
      (∀ p ∈ (completeSeqAdd oies ∅ π α β).intervals, α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β) ∧
      ((α, β) ∈ I → (α, β) ∈ (completeSeqAdd oies ∅ π α β).intervals) := by
  have hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2 := fun i p hp ↦
    (hbd p (hI i ▸ hp)).2.1
  have hl_fs : ∀ q ∈ I, List.replicate n q ∈ feasibleTuples oies ∅ π := fun q hq ↦
    ⟨(natIsoCP_mem_iff _ _ _).mpr ⟨hn, List.length_replicate, fun k ↦ by
      simp [intervalSets_apply, hI, hq]⟩, fun ⟨_, _, hinf⟩ ↦ hinf⟩
  have hbd_rep : ∀ q ∈ I, ∀ p ∈ List.replicate n q, α ≤ p.1 ∧ p.2 ≤ β := fun q hq p hp ↦
    (List.mem_replicate.mp hp).2 ▸ ⟨(hbd q hq).1, (hbd q hq).2.2⟩
  have hl_dom : ∀ q ∈ I, List.replicate n q ∈
      domainFilteredSubset n α β (feasibleTuples oies ∅ π) := fun q hq ↦
    domainFilteredSubset_mem_iff.mpr ⟨hn, hl_fs q hq, List.length_replicate, hbd_rep q hq,
      fun _ ↦ ⟨List.replicate n p₁, ⟨hl_fs p₁ hp₁, List.length_replicate, hbd_rep p₁ hp₁⟩,
        List.length_replicate, by simp [hp₁_fst]⟩,
      fun _ ↦ ⟨List.replicate n p₂, ⟨hl_fs p₂ hp₂, List.length_replicate, hbd_rep p₂ hp₂⟩,
        List.length_replicate, by simp [hp₂_snd]⟩⟩
  have h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies) := not_or.mpr ⟨fun h ↦ h hdisj,
    fun ⟨i, hi⟩ ↦ by obtain ⟨a, ha⟩ := hat i; rw [hi] at ha; simp at ha⟩
  have h2 : ¬ (feasibleTuples oies ∅ π = ∅ ∨
      domainFilteredSubset n α β (feasibleTuples oies ∅ π) = ∅) := by
    rintro (h | h) <;> [have hp := hl_fs p₁ hp₁; have hp := hl_dom p₁ hp₁] <;>
      rw [h] at hp <;> exact hp
  have hmk := completeSeqAdd_eq_mk oies ∅ π α β hn h1 h2
  have hne : completeSeqAdd oies ∅ π α β ≠ OIE.oieVoid := fun h ↦ by
    have hlen := congrArg (fun o : OIE ℝ String ↦ o.components.length) h
    rw [hmk] at hlen; simp at hlen; omega
  refine ⟨hne, completeSeqAdd_wellFormed oies ∅ π α β hvalid, fun hn1 ↦ ?_, ?_, ?_, ?_⟩
  · rw [hmk]
    refine ⟨by simpa using hn,
      fun l hl ↦ by simpa [domainFilteredSubset_length hl] using hn1, ?_⟩
    simpa only [OIE.components_mk, OIE.atoms_mk, List.length_ofFn] using
      fin_le_encard_iUnion_of_pairwiseDisjoint π hat hdisj
  · rw [hmk, OIE.atoms_mk]; ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simpa using hk⟩⟩
  · intro p hp; rw [hmk] at hp; obtain ⟨l, hl_dom, hl_ne, rfl⟩ := hp
    have hmem := (domainFilteredSubset_mem_iff.mp hl_dom).2.2.2.1
    obtain ⟨q, hqm, hqe⟩ := exists_mem_fst_eq_listMinFirst l hl_ne
    obtain ⟨r, hrm, hre⟩ := exists_mem_snd_eq_listMaxSecond l hl_ne
    refine ⟨by rw [bound2tuple_def, ← hqe]; exact (hmem q hqm).1,
      bound2tuple_fst_lt_snd hl_ne fun q hq ↦ ?_,
      by rw [bound2tuple_def, ← hre]; exact (hmem r hrm).2⟩
    have hcp := feasibleTuples_subset oies ∅ π (domainFilteredSubset_subset n α β _ hl_dom)
    rw [natIsoCP_mem_iff] at hcp; obtain ⟨_, hlen, hmem'⟩ := hcp
    rw [List.mem_iff_getElem] at hq; obtain ⟨j, hj, rfl⟩ := hq
    exact hvalid (π ⟨j, hlen ▸ hj⟩) _ (hmem' ⟨j, hlen ▸ hj⟩)
  · intro hαβ; rw [hmk]
    have hlne : List.replicate n (α, β) ≠ [] := List.ne_nil_of_length_pos (by simp [hn])
    refine ⟨List.replicate n (α, β), hl_dom (α, β) hαβ, hlne, Prod.ext ?_ ?_⟩
    · simp only [bound2tuple_def]
      refine le_antisymm (listMinFirst_le_of_mem _ hlne (List.mem_replicate.mpr ⟨hn.ne', rfl⟩)) ?_
      obtain ⟨q, hqm, hqe⟩ := exists_mem_fst_eq_listMinFirst (List.replicate n (α, β)) hlne
      exact ((List.mem_replicate.mp hqm).2 ▸ hqe).le
    · simp only [bound2tuple_def]
      refine le_antisymm ?_ (le_listMaxSecond_of_mem _ hlne (List.mem_replicate.mpr ⟨hn.ne', rfl⟩))
      obtain ⟨q, hqm, hqe⟩ := exists_mem_snd_eq_listMaxSecond (List.replicate n (α, β)) hlne
      exact ((List.mem_replicate.mp hqm).2 ▸ hqe).ge

private lemma completeSeqAdd_intervalAtom_props {n : ℕ} (hn : 0 < n) {α β : ℝ}
    (oies : Fin n → OIE ℝ String) (names : Fin n → String)
    (hoies : ∀ i, oies i = intervalAtomOIE (names i) α β)
    (hinj : Function.Injective names) (hαβ : α < β) (π : IdxTuple n) :
    completeSeqAdd oies ∅ π α β ≠ OIE.oieVoid ∧
      IsWellFormedOIE (completeSeqAdd oies ∅ π α β) ∧
      (1 < n → IsCombOIE (completeSeqAdd oies ∅ π α β)) ∧
      (completeSeqAdd oies ∅ π α β).atoms = (⋃ i : Fin n, {names i}) ∧
      (∀ p ∈ (completeSeqAdd oies ∅ π α β).intervals, α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β) ∧
      (α, β) ∈ (completeSeqAdd oies ∅ π α β).intervals := by
  have heq : oies = fun i ↦ intervalAtomOIE (names i) α β := funext hoies; subst heq
  have h := completeSeqAdd_uniformInterval_props hn (fun i ↦ intervalAtomOIE (names i) α β) π
    α β { p | α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β } (fun _ ↦ rfl) (fun _ hp ↦ hp)
    (α, β) ⟨le_rfl, hαβ, le_rfl⟩ rfl (α, β) ⟨le_rfl, hαβ, le_rfl⟩ rfl
    (fun i ↦ ⟨_, Set.mem_singleton _⟩) (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr (hinj.ne hij))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 ⟨le_rfl, hαβ, le_rfl⟩⟩

private lemma completeSeqMul_props {n : ℕ} (hn : 1 < n) (oies : Fin n → OIE ℝ String)
    (π : IdxTuple n) (hdisj : Set.univ.PairwiseDisjoint (fun i : Fin n ↦ (oies i).atoms))
    (hat : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2)
    (f : Fin n → ℝ × ℝ) (hf_mem : ∀ j : Fin n, f j ∈ (oies (π j)).intervals)
    (hf_ord : ∀ a b : Fin n, a < b → (f a).2 ≤ (f b).1) :
    completeSeqMul oies ∅ π ≠ OIE.oieVoid ∧ IsCombOIE (completeSeqMul oies ∅ π) ∧
      IsWellFormedOIE (completeSeqMul oies ∅ π) ∧
      projectedOrderSet π (completeSeqMul oies ∅ π) = {π} := by
  let l₀ : List (ℝ × ℝ) := List.ofFn f
  have hl₀_fs : l₀ ∈ feasibleTuples oies ∅ π :=
    ⟨(natIsoCP_mem_iff _ _ _).mpr ⟨by omega, List.length_ofFn, fun j ↦ by
      simp [l₀, intervalSets_apply, hf_mem j]⟩, fun ⟨_, _, hinf⟩ ↦ hinf⟩
  have hl₀_asc : l₀ ∈ ascOrderFilteredSubset (feasibleTuples oies ∅ π) := by
    refine ⟨hl₀_fs, List.ne_nil_of_length_pos (by simp [l₀]; omega), ?_⟩
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [l₀, List.length_ofFn] at ha hb; simp only [l₀, List.getElem_ofFn]
    exact hf_ord ⟨a, ha⟩ ⟨b, hb⟩ hab
  have h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies) := not_or.mpr ⟨fun h ↦ h hdisj,
    fun ⟨i, hi⟩ ↦ by obtain ⟨a, ha⟩ := hat i; rw [hi] at ha; simp at ha⟩
  have h2 : ¬ (feasibleTuples oies ∅ π = ∅ ∨
      ascOrderFilteredSubset (feasibleTuples oies ∅ π) = ∅) := by
    rintro (h | h) <;> [rw [h] at hl₀_fs; rw [h] at hl₀_asc] <;> assumption
  have hmk := completeSeqMul_eq_mk oies ∅ π (by omega) h1 h2
  have hne : completeSeqMul oies ∅ π ≠ OIE.oieVoid := fun h ↦ by
    have hlen := congrArg (fun o : OIE ℝ String ↦ o.components.length) h
    rw [hmk] at hlen; simp at hlen; omega
  have hcomb : IsCombOIE (completeSeqMul oies ∅ π) := by
    rw [hmk]
    refine ⟨by simp; omega, fun l hl ↦ by
      simpa [feasibleTuples_length (ascOrderFilteredSubset_subset _ hl)] using hn, ?_⟩
    simpa only [OIE.components_mk, OIE.atoms_mk, List.length_ofFn] using
      fin_le_encard_iUnion_of_pairwiseDisjoint π hat hdisj
  exact ⟨hne, hcomb, completeSeqMul_wellFormed oies ∅ π hvalid,
    (projectedOrderFinset_mul_eq_singleton oies ∅ π hne hvalid).1⟩

/-- Atomic `OIE` for Pass 1 task `(1, 2)`. -/
def oieMerge1122 (α₁ β₁ : ℝ) : OIE ℝ String := intervalAtomOIE "M_11_22" α₁ β₁
/-- Atomic `OIE` for Pass 1 task `(3, 4)`. -/
def oieMerge3344 (α₁ β₁ : ℝ) : OIE ℝ String := intervalAtomOIE "M_33_44" α₁ β₁
/-- Atomic `OIE` for Pass 1 task `(5, 6)`. -/
def oieMerge5566 (α₁ β₁ : ℝ) : OIE ℝ String := intervalAtomOIE "M_55_66" α₁ β₁
/-- Atomic `OIE` for Pass 1 task `(7, 8)`. -/
def oieMerge7788 (α₁ β₁ : ℝ) : OIE ℝ String := intervalAtomOIE "M_77_88" α₁ β₁
/-- Atomic `OIE` for Pass 2 task `(1..2, 3..4)`. -/
def oieMerge1234 (α₂ β₂ : ℝ) : OIE ℝ String := intervalAtomOIE "M_12_34" α₂ β₂
/-- Atomic `OIE` for Pass 2 task `(5..6, 7..8)`. -/
def oieMerge5678 (α₂ β₂ : ℝ) : OIE ℝ String := intervalAtomOIE "M_56_78" α₂ β₂
/-- Atomic `OIE` for Pass 3 task `(1..4, 5..8)`. -/
def oieMerge1458 (α₃ β₃ : ℝ) : OIE ℝ String := intervalAtomOIE "M_14_58" α₃ β₃

/-- Pass-1 parallel merge `OIE` built via `completeSeqAdd`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
noncomputable def oieMergePass1 (α₁ β₁ : ℝ) (π₁ : IdxTuple 4) : OIE ℝ String :=
  completeSeqAdd ![oieMerge1122 α₁ β₁, oieMerge3344 α₁ β₁,
    oieMerge5566 α₁ β₁, oieMerge7788 α₁ β₁] ∅ π₁ α₁ β₁

/-- Pass-2 parallel merge `OIE` built via `completeSeqAdd`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
noncomputable def oieMergePass2 (α₂ β₂ : ℝ) (π₂ : IdxTuple 2) : OIE ℝ String :=
  completeSeqAdd ![oieMerge1234 α₂ β₂, oieMerge5678 α₂ β₂] ∅ π₂ α₂ β₂

/-- Hierarchical 3-pass `OIE` model for 8-element parallel merge sort
(`sections/7app_and_comp/7_1_4sort.tex`). -/
noncomputable def oieMerge8 (α₁ β₁ α₂ β₂ α₃ β₃ : ℝ)
    (π₁ : IdxTuple 4) (π₂ : IdxTuple 2) : OIE ℝ String :=
  completeSeqMul ![oieMergePass1 α₁ β₁ π₁, oieMergePass2 α₂ β₂ π₂, oieMerge1458 α₃ β₃] ∅ 1

/-- Within Pass 1 and Pass 2, any two scheduling permutations yield permutationally equivalent
`OIE`s. -/
theorem oieMergePasses_permEquiv (α₁ β₁ α₂ β₂ : ℝ) (π₁ π₁' : IdxTuple 4) (π₂ π₂' : IdxTuple 2) :
    PermEquiv (oieMergePass1 α₁ β₁ π₁) (oieMergePass1 α₁ β₁ π₁') ∧
      PermEquiv (oieMergePass2 α₂ β₂ π₂) (oieMergePass2 α₂ β₂ π₂') :=
  ⟨completeSeqAdd_permEquiv _ ∅ π₁ π₁' α₁ β₁, completeSeqAdd_permEquiv _ ∅ π₂ π₂' α₂ β₂⟩

/-- Whenever `α₁ < β₁ ≤ α₂ < β₂ ≤ α₃ < β₃`, `oieMerge8` is non-void, composite (`IsCombOIE`),
well-formed, and projects onto the unique pass order `1`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem oieMerge8_ne_void_and_isComb {α₁ β₁ α₂ β₂ α₃ β₃ : ℝ}
    (h1 : α₁ < β₁) (h12 : β₁ ≤ α₂) (h2 : α₂ < β₂) (h23 : β₂ ≤ α₃) (h3 : α₃ < β₃)
    (π₁ : IdxTuple 4) (π₂ : IdxTuple 2) :
    oieMerge8 α₁ β₁ α₂ β₂ α₃ β₃ π₁ π₂ ≠ OIE.oieVoid ∧
      IsCombOIE (oieMerge8 α₁ β₁ α₂ β₂ α₃ β₃ π₁ π₂) ∧
      IsWellFormedOIE (oieMerge8 α₁ β₁ α₂ β₂ α₃ β₃ π₁ π₂) ∧
      projectedOrderSet (1 : IdxTuple 3) (oieMerge8 α₁ β₁ α₂ β₂ α₃ β₃ π₁ π₂) =
        {(1 : IdxTuple 3)} := by
  let names₁ : Fin 4 → String := !["M_11_22", "M_33_44", "M_55_66", "M_77_88"]
  let names₂ : Fin 2 → String := !["M_12_34", "M_56_78"]
  have hf₁ := completeSeqAdd_intervalAtom_props (by decide)
    ![oieMerge1122 α₁ β₁, oieMerge3344 α₁ β₁, oieMerge5566 α₁ β₁, oieMerge7788 α₁ β₁] names₁
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)) h1 π₁
  have hf₂ := completeSeqAdd_intervalAtom_props (by decide)
    ![oieMerge1234 α₂ β₂, oieMerge5678 α₂ β₂] names₂ (fun i ↦ by fin_cases i <;> rfl)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)) h2 π₂
  let passes : Fin 3 → OIE ℝ String :=
    ![oieMergePass1 α₁ β₁ π₁, oieMergePass2 α₂ β₂ π₂, oieMerge1458 α₃ β₃]
  have hdisj12 : Disjoint (⋃ k, ({names₁ k} : Set String)) (⋃ l, {names₂ l}) :=
    Set.disjoint_iUnion_left.mpr fun k ↦ Set.disjoint_iUnion_right.mpr fun l ↦ by
      fin_cases k <;> fin_cases l <;> exact Set.disjoint_singleton.mpr (by decide)
  have hdisj13 : Disjoint (⋃ k, ({names₁ k} : Set String)) {"M_14_58"} :=
    Set.disjoint_iUnion_left.mpr fun k ↦ by
      fin_cases k <;> exact Set.disjoint_singleton.mpr (by decide)
  have hdisj23 : Disjoint (⋃ l, ({names₂ l} : Set String)) {"M_14_58"} :=
    Set.disjoint_iUnion_left.mpr fun l ↦ by
      fin_cases l <;> exact Set.disjoint_singleton.mpr (by decide)
  refine completeSeqMul_props (by decide) passes 1 ?_ ?_ ?_ ![(α₁, β₁), (α₂, β₂), (α₃, β₃)] ?_ ?_
  · intro i _ j _ hij; dsimp only [Function.onFun]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hf₁.2.2.2.1 ▸ hf₂.2.2.2.1 ▸ hdisj12
      | exact hf₁.2.2.2.1 ▸ hf₂.2.2.2.1 ▸ hdisj12.symm
      | exact hf₁.2.2.2.1 ▸ hdisj13 | exact hf₁.2.2.2.1 ▸ hdisj13.symm
      | exact hf₂.2.2.2.1 ▸ hdisj23 | exact hf₂.2.2.2.1 ▸ hdisj23.symm
  · intro i; fin_cases i
    · exact ⟨names₁ 0, hf₁.2.2.2.1 ▸ Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩⟩
    · exact ⟨names₂ 0, hf₂.2.2.2.1 ▸ Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩⟩
    · exact ⟨"M_14_58", Set.mem_singleton _⟩
  · intro i p hp; fin_cases i
    · exact (hf₁.2.2.2.2.1 p hp).2.1
    · exact (hf₂.2.2.2.2.1 p hp).2.1
    · exact hp.2.1
  · intro j; fin_cases j <;> [exact hf₁.2.2.2.2.2; exact hf₂.2.2.2.2.2; exact ⟨le_rfl, h3, le_rfl⟩]
  · intro a b hab; fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide) | exact h12 | exact h12.trans (h2.le.trans h23) | exact h23

end ParallelMergeSortOIE

section ParallelMergeSortComplexity

/-- Layer-`d` time cost for parallel merge sort on `n` elements with `k` processes
(`sections/7app_and_comp/7_1_4sort.tex`). -/
noncomputable def layerCost (n k d : ℕ) : ℝ :=
  if 2 ^ d ≤ k then (n : ℝ) / (2 : ℝ) ^ d
  else ((Nat.ceil ((2 ^ d : ℝ) / (k : ℝ)) : ℕ) : ℝ) * ((n : ℝ) / (2 : ℝ) ^ d)

lemma layerCost_def (n k d : ℕ) : layerCost n k d =
    if 2 ^ d ≤ k then (n : ℝ) / (2 : ℝ) ^ d
    else ((Nat.ceil ((2 ^ d : ℝ) / (k : ℝ)) : ℕ) : ℝ) * ((n : ℝ) / (2 : ℝ) ^ d) := by rfl

lemma layerCost_nonneg (n k d : ℕ) : 0 ≤ layerCost n k d := by
  rw [layerCost_def]; split_ifs <;> positivity

/-- Total time cost over `L` layers (`sections/7app_and_comp/7_1_4sort.tex`). -/
noncomputable def totalParallelMergeTime (n k L : ℕ) : ℝ :=
  ∑ d ∈ Finset.range L, layerCost n k d

lemma totalParallelMergeTime_def (n k L : ℕ) :
    totalParallelMergeTime n k L = ∑ d ∈ Finset.range L, layerCost n k d := by rfl

lemma totalParallelMergeTime_nonneg (n k L : ℕ) : 0 ≤ totalParallelMergeTime n k L :=
  Finset.sum_nonneg fun d _ ↦ layerCost_nonneg n k d

/-- Geometric upper bound on the pre-critical layers (`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem preCritical_sum_le (n d₀ : ℕ) :
    ∑ d ∈ Finset.range d₀, (n : ℝ) / (2 : ℝ) ^ d ≤ 2 * (n : ℝ) := by
  have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsum : ∑ d ∈ Finset.range d₀, (n : ℝ) / (2 : ℝ) ^ d =
      (n : ℝ) * ∑ d ∈ Finset.range d₀, (1 / 2 : ℝ) ^ d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hsum, hgeom]
  have hle : 2 - 2 * (1 / 2 : ℝ) ^ d₀ ≤ 2 := by
    linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ d₀ by positivity]
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)]

/-- Uniform upper bound for parallel merge sort on `n = 2^L` elements with `1 ≤ k` processes
(`sections/7app_and_comp/7_1_4sort.tex`). -/
theorem parallelMerge_upper_bound {L k : ℕ} (hk : 1 ≤ k) :
    totalParallelMergeTime (2 ^ L) k L ≤
      2 * (2 ^ L : ℝ) + 2 * ((2 ^ L : ℝ) / (k : ℝ)) * (L : ℝ) := by
  have hlayer : ∀ d : ℕ, layerCost (2 ^ L) k d ≤
      (2 ^ L : ℝ) / (2 : ℝ) ^ d + 2 * ((2 ^ L : ℝ) / (k : ℝ)) := fun d ↦ by
    rw [layerCost_def]; split_ifs with hle
    · push_cast; linarith [show (0 : ℝ) ≤ 2 * ((2 ^ L : ℝ) / (k : ℝ)) by positivity]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hratio : (1 : ℝ) < (2 ^ d : ℝ) / (k : ℝ) := by
        rw [one_lt_div hkpos]; exact_mod_cast lt_of_not_ge hle
      have hceil : ((Nat.ceil ((2 ^ d : ℝ) / (k : ℝ)) : ℕ) : ℝ) < 2 * ((2 ^ d : ℝ) / (k : ℝ)) := by
        linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 ^ d : ℝ) / (k : ℝ) by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hceil.le
        (show (0 : ℝ) ≤ (2 ^ L : ℝ) / (2 : ℝ) ^ d by positivity)
      have hpow : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hterm : ((Nat.ceil ((2 ^ d : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
          ((2 ^ L : ℝ) / (2 : ℝ) ^ d) ≤ 2 * ((2 ^ L : ℝ) / (k : ℝ)) :=
        h1.trans_eq (by field_simp [hpow])
      push_cast; linarith [show (0 : ℝ) ≤ (2 ^ L : ℝ) / (2 : ℝ) ^ d by positivity]
  have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.range L) ↦ hlayer d
  rw [← totalParallelMergeTime_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hpre : ∑ d ∈ Finset.range L, (2 ^ L : ℝ) / (2 : ℝ) ^ d ≤ 2 * (2 ^ L : ℝ) := by
    simpa using preCritical_sum_le (2 ^ L) L
  linarith

/-- Illustrative example (`sections/7app_and_comp/7_1_4sort.tex`): `n = 16`, `k = 4`, `L = 4`
gives total cost `32`. -/
theorem parallelMerge_example_16_4 : totalParallelMergeTime 16 4 4 = 32 := by
  have hceil2 : Nat.ceil ((2 ^ 3 : ℝ) / (4 : ℝ)) = 2 := by
    rw [show ((2 ^ 3 : ℝ) / (4 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num]; exact Nat.ceil_natCast 2
  rw [totalParallelMergeTime_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [layerCost_def]; norm_num [hceil2]

/-- Filter over valid `(L, k)` configurations `1 ≤ k ≤ 2^L` as `L → ∞`. -/
def parallelMergeFilter : Filter (ℕ × ℕ) :=
  Filter.comap Prod.fst Filter.atTop ⊓ Filter.principal { p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1 }

lemma parallelMergeFilter_neBot : parallelMergeFilter.NeBot := by
  rw [parallelMergeFilter, Filter.neBot_iff]; intro hbot
  rw [Filter.inf_principal_eq_bot] at hbot
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hbot)
  exact hL₀ L₀ le_rfl (L₀, 1) rfl ⟨le_rfl, Nat.one_le_two_pow⟩

private lemma pow_two_gt_mul_log (L₀ : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ L : ℕ, L₀ ≤ L ∧ 1 ≤ L ∧ C * Real.log (2 ^ L : ℝ) < (2 ^ L : ℝ) := by
  have hsq : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))
  let L : ℕ := max (max L₀ 4) (Nat.ceil C + 1)
  have hCL : C < (L : ℝ) := by
    have hcast : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_max_right (max L₀ 4) (Nat.ceil C + 1)
    push_cast at hcast; linarith [Nat.le_ceil C]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlogL : Real.log (2 ^ L : ℝ) ≤ (L : ℝ) := by
    rw [Real.log_pow]; nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hsqR : ((L : ℝ) ^ 2) ≤ (2 ^ L : ℝ) := by
    exact_mod_cast hsq L ((le_max_right L₀ 4).trans (le_max_left _ _))
  have h1 := mul_le_mul_of_nonneg_left hlogL hC.le
  have h2 := mul_lt_mul_of_pos_right hCL (by positivity : (0 : ℝ) < L)
  refine ⟨L, (le_max_left L₀ 4).trans (le_max_left _ _), by omega, ?_⟩
  linarith [show (L : ℝ) ^ 2 = (L : ℝ) * (L : ℝ) by ring]

/-- Counterexample to the uniform `O((n / k) * log n)` simplification
(`sections/7app_and_comp/7_1_4sort.tex`, Formalization Note 3): along `k = n = 2^L` (`L ≥ 1`),
`T_total ≥ n = 2^L`, whereas `(n / k) * log n = log (2^L)` and `2^L / log (2^L) → ∞`. -/
theorem erratum3_unbounded_ratio_at_k_eq_n :
    (∀ L : ℕ, 1 ≤ L →
      (2 ^ L : ℝ) ≤ totalParallelMergeTime (2 ^ L) (2 ^ L) L ∧
        ((2 ^ L : ℝ) / (2 ^ L : ℝ)) * Real.log (2 ^ L : ℝ) = Real.log (2 ^ L : ℝ)) ∧
    (∀ C : ℝ, 0 < C → ∃ L : ℕ, 1 ≤ L ∧ C * Real.log (2 ^ L : ℝ) < (2 ^ L : ℝ)) ∧
    ¬ ((fun L : ℕ ↦ totalParallelMergeTime (2 ^ L) (2 ^ L) L) =O[Filter.atTop]
        (fun L : ℕ ↦ ((2 ^ L : ℝ) / (2 ^ L : ℝ)) * Real.log (2 ^ L : ℝ))) ∧
    ¬ ((fun p : ℕ × ℕ ↦ totalParallelMergeTime (2 ^ p.1) p.2 p.1) =O[parallelMergeFilter]
        (fun p : ℕ × ℕ ↦ ((2 ^ p.1 : ℝ) / (p.2 : ℝ)) * Real.log (2 ^ p.1 : ℝ))) := by
  have hdiag : ∀ L : ℕ, 1 ≤ L →
      (2 ^ L : ℝ) ≤ totalParallelMergeTime (2 ^ L) (2 ^ L) L ∧
        ((2 ^ L : ℝ) / (2 ^ L : ℝ)) * Real.log (2 ^ L : ℝ) = Real.log (2 ^ L : ℝ) := fun L hL ↦
    ⟨(by simp [layerCost_def, Nat.one_le_two_pow] : layerCost (2 ^ L) (2 ^ L) 0 = (2 ^ L : ℝ)) ▸
      Finset.single_le_sum (fun d _ ↦ layerCost_nonneg (2 ^ L) (2 ^ L) d)
        (Finset.mem_range.mpr hL), by rw [div_self (by positivity), one_mul]⟩
  have hnot_diag : ¬ ((fun L : ℕ ↦ totalParallelMergeTime (2 ^ L) (2 ^ L) L) =O[Filter.atTop]
      (fun L : ℕ ↦ ((2 ^ L : ℝ) / (2 ^ L : ℝ)) * Real.log (2 ^ L : ℝ))) := by
    intro hO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hC
    let C' : ℝ := max C 1 + 1
    obtain ⟨L, hLL₀, hL1, hlt'⟩ := pow_two_gt_mul_log L₀ (by positivity : 0 < C')
    have hbd := hL₀ L hLL₀; have hdg := hdiag L hL1
    have hlog_nn : 0 ≤ Real.log (2 ^ L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow (n := L))
    rw [Real.norm_of_nonneg (totalParallelMergeTime_nonneg _ _ _), hdg.2,
      Real.norm_of_nonneg hlog_nn] at hbd
    have hCC' : C * Real.log (2 ^ L : ℝ) ≤ C' * Real.log (2 ^ L : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [C']; linarith [le_max_left C 1]) hlog_nn
    linarith [hdg.1]
  refine ⟨hdiag, fun C hC ↦ let ⟨L, _, hL1, hlt⟩ := pow_two_gt_mul_log 1 hC; ⟨L, hL1, hlt⟩,
    hnot_diag, fun hO ↦ hnot_diag ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  rw [parallelMergeFilter, Filter.eventually_inf_principal, Filter.eventually_comap] at hC
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hC
  exact Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨L₀, fun L hL ↦ by
    simpa using hL₀ L hL (L, 2 ^ L) rfl ⟨Nat.one_le_two_pow, le_rfl⟩⟩⟩

/-- Sharp uniform asymptotic bound (`sections/7app_and_comp/7_1_4sort.tex`):
`T_total = O(n + (n / k) * log n)` uniformly over all `1 ≤ k ≤ n = 2^L`. -/
theorem parallelMerge_sharp_bound :
    (∀ {L k : ℕ}, 1 ≤ k →
      totalParallelMergeTime (2 ^ L) k L ≤
        (2 / Real.log 2) * ((2 ^ L : ℝ) + ((2 ^ L : ℝ) / (k : ℝ)) * Real.log (2 ^ L : ℝ))) ∧
    ((fun p : ℕ × ℕ ↦ totalParallelMergeTime (2 ^ p.1) p.2 p.1) =O[parallelMergeFilter]
      (fun p : ℕ × ℕ ↦ (2 ^ p.1 : ℝ) + ((2 ^ p.1 : ℝ) / (p.2 : ℝ)) * Real.log (2 ^ p.1 : ℝ))) := by
  have hpt : ∀ {L k : ℕ}, 1 ≤ k →
      totalParallelMergeTime (2 ^ L) k L ≤
        (2 / Real.log 2) * ((2 ^ L : ℝ) + ((2 ^ L : ℝ) / (k : ℝ)) * Real.log (2 ^ L : ℝ)) := by
    intro L k hk
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h2le : 2 ≤ 2 / Real.log 2 := by rw [le_div_iff₀ hlog2_pos]; nlinarith
    have hL_eq : (2 / Real.log 2) * (((2 ^ L : ℝ) / (k : ℝ)) * Real.log (2 ^ L : ℝ)) =
        2 * ((2 ^ L : ℝ) / (k : ℝ)) * (L : ℝ) := by rw [Real.log_pow]; field_simp [hlog2_pos.ne']
    have hn_le := mul_le_mul_of_nonneg_right h2le (by positivity : (0 : ℝ) ≤ 2 ^ L)
    linarith [parallelMerge_upper_bound (L := L) hk,
      mul_add (2 / Real.log 2) (2 ^ L : ℝ) (((2 ^ L : ℝ) / (k : ℝ)) * Real.log (2 ^ L : ℝ))]
  refine ⟨hpt, Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_⟩
  rw [parallelMergeFilter, Filter.eventually_inf_principal]
  exact Filter.Eventually.of_forall fun p hp ↦ by
    have hlog_nn : 0 ≤ Real.log (2 ^ p.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow (n := p.1))
    rw [Real.norm_of_nonneg (totalParallelMergeTime_nonneg _ _ _),
      Real.norm_of_nonneg (by positivity)]
    exact hpt hp.1

/-- Filter over the regime `1 ≤ k ≤ log₂(2^L)` as `L → ∞`
(`sections/7app_and_comp/7_1_4sort.tex`). -/
def parallelMergeLogRegimeFilter : Filter (ℕ × ℕ) :=
  Filter.comap Prod.fst Filter.atTop ⊓
    Filter.principal { p : ℕ × ℕ | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Real.logb 2 ((2 ^ p.1 : ℕ) : ℝ) }

lemma parallelMergeLogRegimeFilter_neBot : parallelMergeLogRegimeFilter.NeBot := by
  rw [parallelMergeLogRegimeFilter, Filter.neBot_iff]; intro hbot
  rw [Filter.inf_principal_eq_bot] at hbot
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hbot)
  let L : ℕ := max L₀ 1
  have hlog : Real.logb 2 ((2 ^ L : ℕ) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact hL₀ L (le_max_left _ _) (L, 1) rfl ⟨le_rfl, by rw [hlog]; exact_mod_cast le_max_right L₀ 1⟩

/-- In the regime `1 ≤ k ≤ log₂ n` (`sections/7app_and_comp/7_1_4sort.tex`),
`n ≤ (n / k) * log₂ n`, so `T_total = O((n / k) * log₂ n)` holds uniformly. -/
theorem parallelMerge_isBigO_of_le_logb2 :
    (∀ {L k : ℕ}, 1 ≤ k → (k : ℝ) ≤ Real.logb 2 ((2 ^ L : ℕ) : ℝ) →
      (2 ^ L : ℝ) ≤ ((2 ^ L : ℝ) / (k : ℝ)) * Real.logb 2 ((2 ^ L : ℕ) : ℝ) ∧
        totalParallelMergeTime (2 ^ L) k L ≤
          4 * (((2 ^ L : ℝ) / (k : ℝ)) * Real.logb 2 ((2 ^ L : ℕ) : ℝ))) ∧
    ((fun p : ℕ × ℕ ↦ totalParallelMergeTime (2 ^ p.1) p.2 p.1) =O[parallelMergeLogRegimeFilter]
      (fun p : ℕ × ℕ ↦ ((2 ^ p.1 : ℝ) / (p.2 : ℝ)) * Real.logb 2 ((2 ^ p.1 : ℕ) : ℝ))) := by
  have hpt : ∀ {L k : ℕ}, 1 ≤ k → (k : ℝ) ≤ Real.logb 2 ((2 ^ L : ℕ) : ℝ) →
      (2 ^ L : ℝ) ≤ ((2 ^ L : ℝ) / (k : ℝ)) * Real.logb 2 ((2 ^ L : ℕ) : ℝ) ∧
        totalParallelMergeTime (2 ^ L) k L ≤
          4 * (((2 ^ L : ℝ) / (k : ℝ)) * Real.logb 2 ((2 ^ L : ℕ) : ℝ)) := by
    intro L k hk hkl
    have hlog_eq : Real.logb 2 ((2 ^ L : ℕ) : ℝ) = (L : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hdom := mul_le_mul_of_nonneg_left hkl (show 0 ≤ (2 ^ L : ℝ) / (k : ℝ) by positivity)
    rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hk).ne'] at hdom
    have hup := parallelMerge_upper_bound (L := L) hk
    rw [← hlog_eq] at hup
    exact ⟨hdom, by linarith⟩
  refine ⟨hpt, Asymptotics.IsBigO.of_bound 4 ?_⟩
  rw [parallelMergeLogRegimeFilter, Filter.eventually_inf_principal]
  exact Filter.Eventually.of_forall fun p hp ↦ by
    have hlog_nn : 0 ≤ Real.logb 2 ((2 ^ p.1 : ℕ) : ℝ) := le_trans (by positivity) hp.2
    rw [Real.norm_of_nonneg (totalParallelMergeTime_nonneg _ _ _),
      Real.norm_of_nonneg (by positivity)]
    exact (hpt hp.1 hp.2).2

end ParallelMergeSortComplexity

section UrnSamplingOIEAndProb

/-- Atomic `OIE` for participant `i : Fin k` drawing a ball during `[α, β]` in duration `δ`
(`sections/7app_and_comp/7_3_math_app.tex`). -/
def drawAtomOIE {k : ℕ} (α β δ : ℝ) (i : Fin k) : OIE ℝ String :=
  let I : Set (ℝ × ℝ) := { p | α ≤ p.1 ∧ p.2 ≤ β ∧ p.2 - p.1 = δ }
  OIE.mk [] { [p] | p ∈ I } I {"draw_" ++ String.ofList (List.replicate i.1 '1')}

private lemma drawAtomOIE_injective {k : ℕ} (α β δ : ℝ) :
    Function.Injective (drawAtomOIE (k := k) α β δ) := fun i j hij ↦ by
  have hmem : "draw_" ++ String.ofList (List.replicate i.1 '1') ∈
      (drawAtomOIE (k := k) α β δ j).atoms := by rw [← hij]; exact Set.mem_singleton _
  simp only [drawAtomOIE, OIE.atoms_mk, Set.mem_singleton_iff] at hmem
  have hlen := congrArg (fun s : String ↦ s.toList.length) hmem
  simp only [String.toList_append, String.toList_ofList, List.length_append,
    List.length_replicate] at hlen
  exact Fin.ext (by omega)

private lemma drawAtomOIE_atoms_disjoint {k : ℕ} (α β δ : ℝ) :
    Set.univ.PairwiseDisjoint (fun i : Fin k ↦ (drawAtomOIE α β δ i).atoms) := fun i _ j _ hij ↦
  Set.disjoint_singleton.mpr fun heq ↦
    hij (drawAtomOIE_injective α β δ (by ext1 <;> simp [drawAtomOIE, heq]))

private lemma drawAtomOIE_valid {k : ℕ} (α β δ : ℝ) (hδ : 0 < δ) :
    ∀ i : Fin k, ∀ p ∈ (drawAtomOIE α β δ i).intervals, p.1 < p.2 := fun _ p hp ↦ by
  have : p.2 - p.1 = δ := hp.2.2; linarith

/-- Simultaneous urn-sampling `OIE` `⊕|_{α}^{β}(drawAtomOIE)`
(`sections/7app_and_comp/7_3_math_app.tex`). -/
noncomputable def oieSimul {k : ℕ} (α β δ : ℝ) (π : IdxTuple k) : OIE ℝ String :=
  completeSeqAdd (drawAtomOIE α β δ) ∅ π α β

/-- Sequential urn-sampling `OIE` `⊗(drawAtomOIE)`
(`sections/7app_and_comp/7_3_math_app.tex`). -/
noncomputable def oieSeq {k : ℕ} (α β δ : ℝ) (π : IdxTuple k) : OIE ℝ String :=
  completeSeqMul (drawAtomOIE α β δ) ∅ π

/-- Simultaneous urn sampling is non-void, composite, well-formed, and collapses all drawing
permutations into a single orbit class in `orbitSpaceAdd`
(`sections/7app_and_comp/7_3_math_app.tex`). -/
theorem oieSimul_nonvoid_and_single_orbit {k : ℕ} (hk : 1 < k) {α β δ : ℝ} (hδ : 0 < δ)
    (hdom : α + (k : ℝ) * δ ≤ β) (π : IdxTuple k) :
    oieSimul α β δ π ≠ OIE.oieVoid ∧
      IsCombOIE (oieSimul α β δ π) ∧
      IsWellFormedOIE (oieSimul α β δ π) ∧
      ∃ q₀ : OIEPermQuot ℝ String,
        orbitSpaceAdd (drawAtomOIE (k := k) α β δ) ∅ α β = {q₀} ∧
        ∀ π₁ π₂ : IdxTuple k,
          PermEquiv (oieSimul α β δ π₁) (oieSimul α β δ π₂) ∧
          Quotient.mk (oiePermSetoid ℝ String) (oieSimul α β δ π₁) = q₀ := by
  have hαδ : α + δ ≤ β := by nlinarith [(by exact_mod_cast hk.le : (1 : ℝ) ≤ k)]
  have hres := completeSeqAdd_uniformInterval_props (by omega) (drawAtomOIE α β δ) π α β
    { p | α ≤ p.1 ∧ p.2 ≤ β ∧ p.2 - p.1 = δ } (fun _ ↦ rfl)
    (fun p hp ↦ ⟨hp.1, by linarith [hp.2.2], hp.2.1⟩)
    (α, α + δ) ⟨le_rfl, hαδ, by ring⟩ rfl (β - δ, β) ⟨by linarith, le_rfl, by ring⟩ rfl
    (fun i ↦ ⟨_, Set.mem_singleton _⟩) (drawAtomOIE_atoms_disjoint α β δ)
  obtain ⟨q₀, hq₀⟩ := orbitSpaceAdd_eq_singleton (drawAtomOIE α β δ) ∅ α β
  refine ⟨hres.1, hres.2.2.1 hk, hres.2.1, q₀, hq₀, fun π₁ π₂ ↦
    ⟨completeSeqAdd_permEquiv (drawAtomOIE α β δ) ∅ π₁ π₂ α β, ?_⟩⟩
  have hmem : Quotient.mk (oiePermSetoid ℝ String) (oieSimul α β δ π₁) ∈
      orbitSpaceAdd (drawAtomOIE α β δ) ∅ α β := ⟨π₁, rfl⟩
  simpa [hq₀] using hmem

/-- Sequential urn sampling is non-void, composite, well-formed, projects onto `{π}`, and
distinct orders yield distinct orbits (`sections/7app_and_comp/7_3_math_app.tex`). -/
theorem oieSeq_nonvoid_and_order_sensitive {k : ℕ} (hk : 1 < k) {α β δ : ℝ} (hδ : 0 < δ)
    (hdom : α + (k : ℝ) * δ ≤ β) :
    (∀ π : IdxTuple k,
      oieSeq α β δ π ≠ OIE.oieVoid ∧ IsCombOIE (oieSeq α β δ π) ∧
      IsWellFormedOIE (oieSeq α β δ π) ∧ projectedOrderSet π (oieSeq α β δ π) = {π}) ∧
    (∀ π₁ π₂ : IdxTuple k, π₁ ≠ π₂ →
      projectedOrderSet π₁ (oieSeq α β δ π₁) ≠ projectedOrderSet π₂ (oieSeq α β δ π₂) ∧
      ¬ PermEquiv (oieSeq α β δ π₁) (oieSeq α β δ π₂)) := by
  have hsingle : ∀ π : IdxTuple k,
      oieSeq α β δ π ≠ OIE.oieVoid ∧ IsCombOIE (oieSeq α β δ π) ∧
      IsWellFormedOIE (oieSeq α β δ π) ∧ projectedOrderSet π (oieSeq α β δ π) = {π} := fun π ↦
    completeSeqMul_props hk (drawAtomOIE α β δ) π (drawAtomOIE_atoms_disjoint α β δ)
      (fun i ↦ ⟨_, Set.mem_singleton _⟩) (drawAtomOIE_valid α β δ hδ)
      (fun j ↦ (α + (j.1 : ℝ) * δ, α + ((j.1 : ℝ) + 1) * δ))
      (fun j ↦ by
        dsimp [drawAtomOIE]
        have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
        have : (j.1 : ℝ) + 1 ≤ k := by exact_mod_cast j.2
        exact ⟨by nlinarith, by nlinarith, by ring⟩)
      (fun a b hab ↦ by
        dsimp
        have hmul : ((a.1 : ℝ) + 1) * δ ≤ (b.1 : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hδ.le
        linarith)
  refine ⟨hsingle, fun π₁ π₂ hne_π ↦ ?_⟩
  have hord_ne : projectedOrderSet π₁ (oieSeq α β δ π₁) ≠
      projectedOrderSet π₂ (oieSeq α β δ π₂) := by
    rw [(hsingle π₁).2.2.2, (hsingle π₂).2.2.2]
    exact fun heq ↦ hne_π (Set.singleton_eq_singleton_iff.mp heq)
  exact ⟨hord_ne, fun hpe ↦ hord_ne (projectedOrderSet_eq_of_permEquiv
    (completeSeqMul_permEquivWith_of_permEquiv (drawAtomOIE_injective α β δ) ∅
      (hsingle π₁).1 hpe))⟩

/-- Sample space of `k`-draws without replacement from `n` distinct balls (`Fin k ↪ Fin n`). -/
abbrev drawSpace (n k : ℕ) : Type := Fin k ↪ Fin n

/-- Finset of the `m` red balls inside `Fin n`. -/
def redBalls (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < m

lemma redBalls_card {n m : ℕ} (hm : m ≤ n) : (redBalls n m).card = m := by
  have himg : redBalls n m = Finset.univ.image (Fin.castLE hm) := by
    ext j; simp only [redBalls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, h⟩ ↦ h ▸ a.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

lemma drawSpace_card (n k : ℕ) : Fintype.card (drawSpace n k) = Nat.descFactorial n k := by
  simp [drawSpace]

lemma drawSpace_nonempty {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ : Finset (drawSpace n k)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨Fin.castLE hk, Fin.castLE_injective hk⟩⟩

/-- Uniform probability mass function on `drawSpace n k` (`k ≤ n`). -/
noncomputable def uniformDrawPMF {n k : ℕ} (hk : k ≤ n) : PMF (drawSpace n k) :=
  ⟨fun _ ↦ ((Finset.univ : Finset (drawSpace n k)).card : ENNReal)⁻¹, by
    have hsum : ∑ _f : drawSpace n k,
        ((Finset.univ : Finset (drawSpace n k)).card : ENNReal)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (drawSpace_nonempty hk).card_pos.ne')
          (ENNReal.natCast_ne_top _)]
    rw [← hsum]
    exact hasSum_fintype _⟩

private lemma uniformDrawPMF_apply {n k : ℕ} (hk : k ≤ n) (f : drawSpace n k) :
    uniformDrawPMF hk f = ((Finset.univ : Finset (drawSpace n k)).card : ENNReal)⁻¹ := rfl

private lemma toReal_map_uniformDrawPMF {n k : ℕ} {β : Type*} [DecidableEq β]
    (hk : k ≤ n) (g : drawSpace n k → β) (b : β) :
    (PMF.bind (uniformDrawPMF hk) (fun f : drawSpace n k ↦ PMF.pure (g f)) b).toReal =
      ((Finset.univ.filter fun f : drawSpace n k ↦ g f = b).card : ℝ) /
        ((Finset.univ : Finset (drawSpace n k)).card : ℝ) := by
  have hval : PMF.bind (uniformDrawPMF hk) (fun f : drawSpace n k ↦ PMF.pure (g f)) b =
      ((Finset.univ.filter fun f : drawSpace n k ↦ g f = b).card : ENNReal) *
        ((Finset.univ : Finset (drawSpace n k)).card : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
    trans ∑ f ∈ (Finset.univ : Finset (drawSpace n k)),
        if g f = b then ((Finset.univ : Finset (drawSpace n k)).card : ENNReal)⁻¹ else 0
    · refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [PMF.pure_apply, uniformDrawPMF_apply]
      by_cases h : g f = b
      · rw [h]; simp
      · have h' : b ≠ g f := Ne.symm h
        simp only [ite_eq_right h, ite_eq_right h', mul_zero]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Permuting participant indices by `σ : Equiv.Perm (Fin k)` leaves `uniformDrawPMF` invariant
(`sections/7app_and_comp/7_3_math_app.tex`). -/
theorem uniformDrawPMF_perm_invariant {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    PMF.bind (uniformDrawPMF hk) (fun f : drawSpace n k ↦ PMF.pure (σ.toEmbedding.trans f)) =
      uniformDrawPMF hk := by
  let e : drawSpace n k ≃ drawSpace n k := Equiv.embeddingCongr σ.symm (Equiv.refl (Fin n))
  have he_eq : ∀ f : drawSpace n k, σ.toEmbedding.trans f = e f := fun f ↦ by
    ext i; simp [e, Function.Embedding.congr_apply]
  simp_rw [he_eq]; ext g; rw [PMF.bind_apply, tsum_eq_single (e.symm g)]
  · rw [PMF.pure_apply]; simp [uniformDrawPMF_apply]
  · intro f hf
    rw [PMF.pure_apply]
    split_ifs with h
    · exact False.elim (hf (e.eq_symm_apply.mpr h.symm))
    · exact mul_zero _

private lemma drawSpace_fiber_card_eq {n k : ℕ} (i : Fin k) (j₁ j₂ : Fin n) :
    (Finset.univ.filter fun f : drawSpace n k ↦ f i = j₁).card =
      (Finset.univ.filter fun f : drawSpace n k ↦ f i = j₂).card := by
  refine Finset.card_equiv (Equiv.embeddingCongr (Equiv.refl (Fin k)) (Equiv.swap j₁ j₂))
    fun f ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.embeddingCongr_apply,
    Function.Embedding.congr_apply, Equiv.refl_symm, Equiv.coe_refl]
  change f i = j₁ ↔ (Equiv.swap j₁ j₂) (f i) = j₂
  nth_rw 2 [← Equiv.swap_apply_left j₁ j₂]
  exact ((Equiv.swap j₁ j₂).injective.eq_iff).symm

private lemma drawSpace_fiber_mul {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (i : Fin k) :
    ∃ c : ℕ, (∀ j : Fin n, (Finset.univ.filter fun f : drawSpace n k ↦ f i = j).card = c) ∧
      (Finset.univ : Finset (drawSpace n k)).card = n * c := by
  let j₀ : Fin n := ⟨0, lt_of_lt_of_le hk1 hk⟩
  refine ⟨_, fun j ↦ drawSpace_fiber_card_eq i j j₀, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : drawSpace n k ↦ f i)
    (s := Finset.univ) (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_congr rfl (fun j _ ↦ drawSpace_fiber_card_eq i j j₀),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma uniformDrawPMF_card_div {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) (m c : ℕ)
    (s : Finset (drawSpace n k)) (hs : s.card = m * c)
    (htot : (Finset.univ : Finset (drawSpace n k)).card = n * c) :
    (s.card : ℝ) / ((Finset.univ : Finset (drawSpace n k)).card : ℝ) = (m : ℝ) / (n : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Finset.univ : Finset (drawSpace n k)).card :=
    Nat.cast_pos.mpr (drawSpace_nonempty hk).card_pos
  rw [div_eq_div_iff hcard_pos.ne' (Nat.cast_pos.mpr hn).ne']
  exact_mod_cast (by rw [hs, htot]; ring :
    s.card * n = m * (Finset.univ : Finset (drawSpace n k)).card)

/-- Exact single-ball marginal probability `1 / n` for every coordinate `i` and ball `j`. -/
theorem uniformDrawPMF_marginal_ball {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (i : Fin k) (j : Fin n) :
    (PMF.bind (uniformDrawPMF hk) (fun f : drawSpace n k ↦ PMF.pure (f i)) j).toReal =
      1 / (n : ℝ) := by
  rw [toReal_map_uniformDrawPMF hk (fun f : drawSpace n k ↦ f i) j]
  obtain ⟨c, hc_eq, hc_tot⟩ := drawSpace_fiber_mul hk1 hk i
  simpa using uniformDrawPMF_card_div hk (lt_of_lt_of_le hk1 hk) 1 c _
    (by rw [hc_eq j, one_mul]) hc_tot

/-- Exact marginal probability `m / n` that coordinate `i : Fin k` draws a red ball
(`sections/7app_and_comp/7_3_math_app.tex`). -/
theorem uniformDrawPMF_marginal_red {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hm : m ≤ n)
    (i : Fin k) :
    (PMF.bind (uniformDrawPMF hk)
      (fun f : drawSpace n k ↦ PMF.pure (decide ((f i).1 < m))) true).toReal =
      (m : ℝ) / (n : ℝ) := by
  rw [toReal_map_uniformDrawPMF hk (fun f : drawSpace n k ↦ decide ((f i).1 < m)) true]
  obtain ⟨c, hc_eq, hc_tot⟩ := drawSpace_fiber_mul hk1 hk i
  have hfilter_eq : (Finset.univ.filter fun f : drawSpace n k ↦ f i ∈ redBalls n m) =
      (Finset.univ.filter fun f : drawSpace n k ↦ decide ((f i).1 < m) = true) := by
    ext f; simp [redBalls]
  have hcount : (Finset.univ.filter fun f : drawSpace n k ↦
      decide ((f i).1 < m) = true).card = m * c := by
    rw [← hfilter_eq, ← Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (drawSpace n k))) (t := redBalls n m)
      (g := fun f : drawSpace n k ↦ f i),
      Finset.sum_congr rfl fun j _ ↦ hc_eq j, Finset.sum_const, smul_eq_mul, redBalls_card hm]
  exact uniformDrawPMF_card_div hk (lt_of_lt_of_le hk1 hk) m c _ hcount hc_tot

/-- Permutation invariance of the `m / n` marginal probability across participant permutations
`σ : Equiv.Perm (Fin k)` (`sections/7app_and_comp/7_3_math_app.tex`). -/
theorem uniformDrawPMF_perm_marginal_red {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hm : m ≤ n)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (PMF.bind (uniformDrawPMF hk)
      (fun f : drawSpace n k ↦ PMF.pure (decide ((f (σ i)).1 < m))) true).toReal =
      (m : ℝ) / (n : ℝ) :=
  uniformDrawPMF_marginal_red hk1 hk hm (σ i)

/-- Projection equivalence (`sections/7app_and_comp/7_3_math_app.tex`): both simultaneous
(`oieSimul`) and sequential (`oieSeq`) OIE executions project under marginal red-ball probability
onto `{(m : ℝ) / (n : ℝ)}` despite distinct `projectedOrderFinset` cardinalities (`≥ k` vs `1`). -/
theorem urnSampling_projection_equivalence {n k m : ℕ} (hk1 : 1 < k) (hk : k ≤ n) (hm : m ≤ n)
    {α β δ : ℝ} (hδ : 0 < δ) (hdom : α + (k : ℝ) * δ ≤ β)
    (π₁ π₂ : IdxTuple k) (i₀ : Fin k) :
    let op : (Fin k → Fin k) → ℝ := fun order ↦
      (PMF.bind (uniformDrawPMF hk)
        (fun f : drawSpace n k ↦ PMF.pure (decide ((f (order i₀)).1 < m))) true).toReal
    IsPermInvariantOp op ∧
      projectedOpSet π₁ (oieSimul α β δ π₁) op id = {(m : ℝ) / (n : ℝ)} ∧
      projectedOpSet π₂ (oieSeq α β δ π₂) op id = {(m : ℝ) / (n : ℝ)} ∧
      (projectedOrderFinset π₂ (oieSeq α β δ π₂)).card = 1 ∧
      k ≤ (projectedOrderFinset π₁ (oieSimul α β δ π₁)).card := by
  intro op
  have hop_const : ∀ order : Fin k → Fin k, op order = (m : ℝ) / (n : ℝ) := fun order ↦
    uniformDrawPMF_marginal_red hk1.le hk hm (order i₀)
  have hinv : IsPermInvariantOp op := fun σ x ↦ by simp [hop_const]
  have hsim := oieSimul_nonvoid_and_single_orbit hk1 hδ hdom π₁
  have hseq := oieSeq_nonvoid_and_order_sensitive hk1 hδ hdom
  have hfit_sim := (fit_add_of_permInvariant (drawAtomOIE α β δ) ∅ π₁ α β hinv id).2 hsim.1
  have hvalid := drawAtomOIE_valid (k := k) α β δ hδ
  have hfit_seq := fit_mul_unique (drawAtomOIE α β δ) ∅ π₂ (hseq.1 π₂).1 hvalid op id
  rw [hop_const id] at hfit_sim
  rw [hop_const (fun j : Fin k ↦ id (π₂ j))] at hfit_seq
  exact ⟨hinv, hfit_sim, hfit_seq,
    (projectedOrderFinset_mul_eq_singleton (drawAtomOIE α β δ) ∅ π₂ (hseq.1 π₂).1 hvalid).2,
    (projectedOrderFinset_add_bounds (drawAtomOIE α β δ) ∅ π₁ α β hsim.1).1⟩

end UrnSamplingOIEAndProb

end Papers.arxiv_2504_09471

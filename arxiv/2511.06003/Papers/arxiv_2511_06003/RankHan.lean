module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2511_06003.Defs
public import Papers.arxiv_2511_06003.Privacy

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# Matrix-Rank Submodularity, Han's Inequality, and Conditional Response Entropy

Provides structural linear-algebraic, combinatorial, and information-theoretic tools for the
capacity analysis of linear PIR schemes in Miki–Matsushima (`arXiv:2511.06003v4`):

- **Row spaces and submodularity of query-submatrix ranks** (`LinearPIRQuery.rowSpace`,
  `LinearPIRQuery.rank_subsetSubmatrix_submodular`, `LinearPIRQuery.rank_subsetSubmatrix_mono`,
  `LinearPIRQuery.rank_subsetSubmatrix_le_sum`).
- **Discrete submodular Han's inequality and exact equality characterization**
  (`submodular_han_step`, `submodular_han_avg_mono`, `submodular_han_inequality`,
  `submodular_han_eq_iff`, and their specializations `LinearPIRQuery.han_rank_inequality`,
  `LinearPIRQuery.han_rank_eq_iff_sum_rank`).
- **Column-restriction rank persistence** (`LinearPIRQuery.rank_subsetSubmatrix_eq_of_subset_cols`):
  if $\mathrm{rank}\ Q_{1:S}[\mathcal{I}] = \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$ and
  $\mathcal{J} \subseteq \mathcal{I}$, then
  $\mathrm{rank}\ Q_{1:S}[\mathcal{J}] = \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{J}]$.
- **Privacy invariance of expected subset ranks**
  (`sum_rank_subsetSubmatrix_eq_of_card_feasibleFactors_eq`).
- **Conditional Shannon entropy of linear responses over uniform $(F, W)$**
  (`condEntropyRVReal_serverResponse_given_known_eq_expected_rank`,
  `condEntropyRVReal_subsetResponse_given_known_eq_expected_rank`,
  `condEntropyRVReal_stackedResponse_given_known_eq_expected_rank`,
  `condEntropyRVReal_serverResponse_eq_expected_rank`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Matrix

namespace Papers.arxiv_2511_06003

/-! ### Row Spaces and Submodularity of Linear PIR Query Matrix Ranks -/

namespace LinearPIRQuery

section RowSpaceSubmodularity

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {K : Type*} [Field K]

/-- The row space of the server-subset query submatrix $Q_{\mathcal{T}}[\mathcal{I}]$ as a
$K$-submodule of $\mathrm{SubsetCol}\ \mathcal{I}\ L_w \to K$. -/
def rowSpace (Q : LinearPIRQuery S M Lw ℓ K) (T_set : Finset (Fin S)) (I : Finset (Fin M)) :
    Submodule K (SubsetCol I Lw → K) :=
  LinearMap.range (Q.subsetSubmatrix T_set I)ᵀ.mulVecLin

theorem rowSpace_def (Q : LinearPIRQuery S M Lw ℓ K) (T_set : Finset (Fin S))
    (I : Finset (Fin M)) :
    Q.rowSpace T_set I = LinearMap.range (Q.subsetSubmatrix T_set I)ᵀ.mulVecLin := by
  rfl

/-- The dimension of the row space `Q.rowSpace T_set I` equals the rank of
`Q.subsetSubmatrix T_set I`. -/
theorem finrank_rowSpace_eq_rank (Q : LinearPIRQuery S M Lw ℓ K) (T_set : Finset (Fin S))
    (I : Finset (Fin M)) :
    Module.finrank K (Q.rowSpace T_set I) = (Q.subsetSubmatrix T_set I).rank := by
  rw [rowSpace_def]
  exact Matrix.rank_transpose (Q.subsetSubmatrix T_set I)

/-- Monotonicity of row spaces with respect to the server subset $\mathcal{T}$. -/
theorem rowSpace_mono (Q : LinearPIRQuery S M Lw ℓ K) {A B : Finset (Fin S)} (hAB : A ⊆ B)
    (I : Finset (Fin M)) :
    Q.rowSpace A I ≤ Q.rowSpace B I := by
  classical
  rintro y ⟨v, rfl⟩
  let w : SubsetRow ℓ B → K := fun ⟨j, r⟩ ↦
    if hj : j.1 ∈ A then v ⟨⟨j.1, hj⟩, r⟩ else 0
  refine ⟨w, ?_⟩
  ext ⟨k, c⟩
  change ∑ jr : SubsetRow ℓ B, Q.block jr.1.1 k.1 jr.2 c * w jr =
    ∑ jr : SubsetRow ℓ A, Q.block jr.1.1 k.1 jr.2 c * v jr
  simp only [Fintype.sum_sigma, w]
  rw [Finset.sum_coe_sort B (fun j ↦
      ∑ r : Fin (ℓ j), Q.block j k.1 r c * (if hj : j ∈ A then v ⟨⟨j, hj⟩, r⟩ else 0))]
  rw [← Finset.sum_subset hAB]
  · rw [← Finset.sum_coe_sort A (fun j ↦
      ∑ r : Fin (ℓ j), Q.block j k.1 r c * (if hj : j ∈ A then v ⟨⟨j, hj⟩, r⟩ else 0))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp [j.2]
  · intro j _ hj
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hj]

/-- The row space of $Q_{\mathcal{T}}[\mathcal{I}]$ is the join of the singleton server row spaces
for $j \in \mathcal{T}$. -/
theorem rowSpace_eq_iSup_singleton (Q : LinearPIRQuery S M Lw ℓ K) (T_set : Finset (Fin S))
    (I : Finset (Fin M)) :
    Q.rowSpace T_set I = ⨆ j ∈ T_set, Q.rowSpace {j} I := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    let term : T_set → (SubsetCol I Lw → K) := fun j ↦
      (Q.subsetSubmatrix {j.1} I)ᵀ.mulVecLin (fun jr ↦
        v ⟨j, (Finset.mem_singleton.mp jr.1.2) ▸ jr.2⟩)
    have hsum : (Q.subsetSubmatrix T_set I)ᵀ.mulVecLin v = ∑ j : T_set, term j := by
      ext ⟨k, c⟩
      change ∑ jr : SubsetRow ℓ T_set, Q.block jr.1.1 k.1 jr.2 c * v jr =
        (∑ j : T_set, term j) (k, c)
      rw [Fintype.sum_sigma, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ r : Fin (ℓ j.1), Q.block j.1 k.1 r c * v ⟨j, r⟩ =
        ∑ jr : SubsetRow ℓ {j.1}, Q.block jr.1.1 k.1 jr.2 c *
          v ⟨j, (Finset.mem_singleton.mp jr.1.2) ▸ jr.2⟩
      rw [Fintype.sum_sigma]
      symm
      rw [Finset.sum_eq_single
        (⟨j.1, Finset.mem_singleton_self j.1⟩ : {x // x ∈ ({j.1} : Finset _)})]
      · intro x _ hx
        exact (hx (Subtype.ext (Finset.mem_singleton.mp x.2))).elim
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    refine Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem j.2 ?_)
    exact ⟨_, rfl⟩
  · exact iSup₂_le fun j hj ↦ Q.rowSpace_mono (Finset.singleton_subset_iff.mpr hj) I

/-- Row spaces distribute over union of server subsets:
$\mathrm{rowSpace}(A \cup B) = \mathrm{rowSpace}(A) \sqcup \mathrm{rowSpace}(B)$. -/
theorem rowSpace_union (Q : LinearPIRQuery S M Lw ℓ K) (A B : Finset (Fin S))
    (I : Finset (Fin M)) :
    Q.rowSpace (A ∪ B) I = Q.rowSpace A I ⊔ Q.rowSpace B I := by
  apply le_antisymm
  · rw [rowSpace_eq_iSup_singleton]
    refine iSup₂_le fun j hj ↦ ?_
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact le_sup_of_le_left (Q.rowSpace_mono (Finset.singleton_subset_iff.mpr hjA) I)
    · exact le_sup_of_le_right (Q.rowSpace_mono (Finset.singleton_subset_iff.mpr hjB) I)
  · exact sup_le (Q.rowSpace_mono Finset.subset_union_left I)
      (Q.rowSpace_mono Finset.subset_union_right I)

/-- Row spaces satisfy $\mathrm{rowSpace}(A \cap B) \le \mathrm{rowSpace}(A) \sqcap
\mathrm{rowSpace}(B)$. -/
theorem rowSpace_inter_le (Q : LinearPIRQuery S M Lw ℓ K) (A B : Finset (Fin S))
    (I : Finset (Fin M)) :
    Q.rowSpace (A ∩ B) I ≤ Q.rowSpace A I ⊓ Q.rowSpace B I :=
  le_inf (Q.rowSpace_mono Finset.inter_subset_left I)
    (Q.rowSpace_mono Finset.inter_subset_right I)

/-- Submodularity of server-subset query matrix ranks:
$\mathrm{rank}\ Q_{A \cup B}[\mathcal{I}] + \mathrm{rank}\ Q_{A \cap B}[\mathcal{I}] \le
\mathrm{rank}\ Q_A[\mathcal{I}] + \mathrm{rank}\ Q_B[\mathcal{I}]$. -/
theorem rank_subsetSubmatrix_submodular (Q : LinearPIRQuery S M Lw ℓ K) (A B : Finset (Fin S))
    (I : Finset (Fin M)) :
    (Q.subsetSubmatrix (A ∪ B) I).rank + (Q.subsetSubmatrix (A ∩ B) I).rank ≤
      (Q.subsetSubmatrix A I).rank + (Q.subsetSubmatrix B I).rank := by
  rw [← Q.finrank_rowSpace_eq_rank, ← Q.finrank_rowSpace_eq_rank,
    ← Q.finrank_rowSpace_eq_rank, ← Q.finrank_rowSpace_eq_rank, Q.rowSpace_union]
  have hinf := Submodule.finrank_mono (Q.rowSpace_inter_le A B I)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Q.rowSpace A I) (Q.rowSpace B I)
  omega

/-- The empty server subset has rank $0$. -/
@[simp]
theorem rank_subsetSubmatrix_empty (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M)) :
    (Q.subsetSubmatrix ∅ I).rank = 0 := by
  have hle := (Q.subsetSubmatrix ∅ I).rank_le_card_height
  have hcard : Fintype.card (SubsetRow ℓ (∅ : Finset (Fin S))) = 0 := by
    simp
  omega

/-- The full server subset `Finset.univ` has the same rank as `Q.stackedSubmatrix I`. -/
@[simp]
theorem rank_subsetSubmatrix_univ (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M)) :
    (Q.subsetSubmatrix Finset.univ I).rank = (Q.stackedSubmatrix I).rank := by
  let e : SubsetRow ℓ (Finset.univ : Finset (Fin S)) ≃ StackedRow S ℓ :=
    { toFun := fun ⟨j, r⟩ ↦ ⟨j.1, r⟩
      invFun := fun ⟨j, r⟩ ↦ ⟨⟨j, Finset.mem_univ j⟩, r⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub : Q.subsetSubmatrix Finset.univ I =
      (Q.stackedSubmatrix I).submatrix e (Equiv.refl _) := rfl
  rw [hsub, Matrix.rank_submatrix]

/-- A singleton server subset `{j}` has the same rank as `Q.serverSubmatrix j I`. -/
@[simp]
theorem rank_subsetSubmatrix_singleton_eq_server (Q : LinearPIRQuery S M Lw ℓ K) (j : Fin S)
    (I : Finset (Fin M)) :
    (Q.subsetSubmatrix {j} I).rank = (Q.serverSubmatrix j I).rank := by
  let e : SubsetRow ℓ ({j} : Finset (Fin S)) ≃ Fin (ℓ j) :=
    { toFun := fun ⟨⟨k, hk⟩, r⟩ ↦ (Finset.mem_singleton.mp hk) ▸ r
      invFun := fun r ↦ ⟨⟨j, Finset.mem_singleton_self j⟩, r⟩
      left_inv := fun ⟨⟨k, hk⟩, r⟩ ↦ by
        have hkj : k = j := Finset.mem_singleton.mp hk
        subst hkj
        rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Q.subsetSubmatrix {j} I =
      (Q.serverSubmatrix j I).submatrix e (Equiv.refl _) := by
    ext ⟨⟨k, hk⟩, r⟩ ⟨k', c⟩
    have hkj : k = j := Finset.mem_singleton.mp hk
    subst hkj
    rfl
  rw [hsub, Matrix.rank_submatrix]

/-- The single-server submatrix over all messages `Finset.univ` has the same rank as
`Q.serverMatrix j`. -/
@[simp]
theorem rank_serverSubmatrix_univ (Q : LinearPIRQuery S M Lw ℓ K) (j : Fin S) :
    (Q.serverSubmatrix j Finset.univ).rank = (Q.serverMatrix j).rank := by
  let e : SubsetCol (Finset.univ : Finset (Fin M)) Lw ≃ MessageCol M Lw :=
    { toFun := fun kc ↦ (kc.1.1, kc.2)
      invFun := fun kc ↦ (⟨kc.1, Finset.mem_univ kc.1⟩, kc.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub : Q.serverSubmatrix j Finset.univ =
      (Q.serverMatrix j).submatrix (Equiv.refl _) e := rfl
  rw [hsub, Matrix.rank_submatrix]

/-- Monotonicity of server-subset query matrix rank: $A \subseteq B \implies
\mathrm{rank}\ Q_A[\mathcal{I}] \le \mathrm{rank}\ Q_B[\mathcal{I}]$. -/
theorem rank_subsetSubmatrix_mono (Q : LinearPIRQuery S M Lw ℓ K) {A B : Finset (Fin S)}
    (hAB : A ⊆ B) (I : Finset (Fin M)) :
    (Q.subsetSubmatrix A I).rank ≤ (Q.subsetSubmatrix B I).rank := by
  rw [← Q.finrank_rowSpace_eq_rank, ← Q.finrank_rowSpace_eq_rank]
  exact Submodule.finrank_mono (Q.rowSpace_mono hAB I)

/-- Subadditivity of server-subset query matrix rank:
$\mathrm{rank}\ Q_A[\mathcal{I}] \le \sum_{j \in A} \mathrm{rank}\ Q_j[\mathcal{I}]$. -/
theorem rank_subsetSubmatrix_le_sum (Q : LinearPIRQuery S M Lw ℓ K) (A : Finset (Fin S))
    (I : Finset (Fin M)) :
    (Q.subsetSubmatrix A I).rank ≤ ∑ j ∈ A, (Q.serverSubmatrix j I).rank := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : ({a} : Finset (Fin S)) ∩ s = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact ha
    have hsub := Q.rank_subsetSubmatrix_submodular {a} s I
    rw [Finset.singleton_union, hdisj, Q.rank_subsetSubmatrix_empty, add_zero,
      Q.rank_subsetSubmatrix_singleton_eq_server] at hsub
    rw [Finset.sum_insert ha]
    omega

/-- **Column-restriction rank lemma**: If a server subset $\mathcal{T}$ achieves the full stacked
rank on message set $\mathcal{I}$ ($\mathrm{rank}\ Q_{1:S}[\mathcal{I}] =
\mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$), then it also achieves the full stacked rank on
every smaller message set $\mathcal{J} \subseteq \mathcal{I}$. -/
theorem rank_subsetSubmatrix_eq_of_subset_cols (Q : LinearPIRQuery S M Lw ℓ K)
    (T_set : Finset (Fin S)) {J I : Finset (Fin M)} (hJI : J ⊆ I)
    (heq : (Q.stackedSubmatrix I).rank = (Q.subsetSubmatrix T_set I).rank) :
    (Q.stackedSubmatrix J).rank = (Q.subsetSubmatrix T_set J).rank := by
  have hle : Q.rowSpace T_set I ≤ Q.rowSpace Finset.univ I :=
    Q.rowSpace_mono (Finset.subset_univ T_set) I
  have hfin : Module.finrank K (Q.rowSpace T_set I) =
      Module.finrank K (Q.rowSpace Finset.univ I) := by
    rw [Q.finrank_rowSpace_eq_rank, Q.finrank_rowSpace_eq_rank, Q.rank_subsetSubmatrix_univ, heq]
  have hrowI : Q.rowSpace T_set I = Q.rowSpace Finset.univ I :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  let π : (SubsetCol I Lw → K) →ₗ[K] (SubsetCol J Lw → K) :=
    { toFun := fun v ⟨⟨k, hk⟩, c⟩ ↦ v (⟨k, hJI hk⟩, c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap (A : Finset (Fin S)) : Submodule.map π (Q.rowSpace A I) = Q.rowSpace A J := by
    rw [rowSpace_def, rowSpace_def, ← LinearMap.range_comp]
    congr 1
  have hrowJ : Q.rowSpace T_set J = Q.rowSpace Finset.univ J := by
    rw [← hmap T_set, ← hmap Finset.univ, hrowI]
  rw [← Q.rank_subsetSubmatrix_univ, ← Q.finrank_rowSpace_eq_rank,
    ← Q.finrank_rowSpace_eq_rank, hrowJ]

end RowSpaceSubmodularity

end LinearPIRQuery

/-! ### Discrete Submodular Han's Inequality and Equality Characterization -/

section SubmodularHan

variable {S : ℕ}

private lemma submodular_card_mul_add_le {r : Finset (Fin S) → ℕ}
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (B C : Finset (Fin S)) (hdisj : Disjoint B C) :
    B.card * r (B ∪ C) + r C ≤ r (B ∪ C) + ∑ x ∈ B, r ((B ∪ C).erase x) := by
  classical
  induction B using Finset.induction_on generalizing C with
  | empty => simp
  | @insert a B' ha ih =>
    have haC : a ∉ C := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a B')
    have hdisj' : Disjoint B' (insert a C) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨ha, Disjoint.mono_left (Finset.subset_insert a B') hdisj⟩
    have hunion : B' ∪ insert a C = insert a B' ∪ C := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hIH := ih (insert a C) hdisj'
    rw [hunion] at hIH
    set W : Finset (Fin S) := insert a B' ∪ C
    have herase : W.erase a = B' ∪ C := by
      ext x
      simp only [W, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hne, (rfl | hxB) | hxC⟩
        · exact (hne rfl).elim
        · exact Or.inl hxB
        · exact Or.inr hxC
      · rintro (hxB | hxC)
        · exact ⟨fun h ↦ ha (h ▸ hxB), Or.inl (Or.inr hxB)⟩
        · exact ⟨fun h ↦ haC (h ▸ hxC), Or.inr hxC⟩
    have hU : insert a C ∪ W.erase a = W := by
      rw [herase]
      ext x
      simp only [W, Finset.mem_union, Finset.mem_insert]
      tauto
    have hI : insert a C ∩ W.erase a = C := by
      rw [herase]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hxC, hxB | hxC'⟩
        · exact (ha hxB).elim
        · exact hxC'
        · exact hxC
        · exact hxC
      · intro hxC
        exact ⟨Or.inr hxC, Or.inr hxC⟩
    have hstep := hsub (insert a C) (W.erase a)
    rw [hU, hI] at hstep
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.add_mul, one_mul]
    omega

private lemma submodular_le_sum_singleton {r : Finset (Fin S) → ℕ}
    (hr0 : r ∅ = 0)
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (A : Finset (Fin S)) :
    r A ≤ ∑ j ∈ A, r {j} := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hr0]
  | @insert a s ha ih =>
    have hdisj : ({a} : Finset (Fin S)) ∩ s = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact ha
    have h := hsub {a} s
    rw [Finset.singleton_union, hdisj, hr0, add_zero] at h
    rw [Finset.sum_insert ha]
    omega

/-- **One-step discrete submodular Han inequality**: for any normalized submodular function
$r : \mathrm{Finset}(\mathrm{Fin}\ S) \to \mathbb{N}$ and $2 \le k \le S$,
$$(k - 1) \sum_{|B| = k} r(B) \le (S - k + 1) \sum_{|A| = k - 1} r(A).$$ -/
theorem submodular_han_step {r : Finset (Fin S) → ℕ}
    (hr0 : r ∅ = 0)
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {k : ℕ} (hk2 : 2 ≤ k) (hkS : k ≤ S) :
    (k - 1) * (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k), r B) ≤
      (S - k + 1) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = k - 1), r A) := by
  classical
  have hsingle : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k),
      (k - 1) * r B ≤ ∑ x ∈ B, r (B.erase x) := by
    intro B hB
    have hcard : B.card = k := (Finset.mem_filter.mp hB).2
    have hbase := submodular_card_mul_add_le hsub B ∅ (Finset.disjoint_empty_right B)
    rw [Finset.union_empty, hr0, add_zero, hcard] at hbase
    have hsplit : k * r B = (k - 1) * r B + r B := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), add_mul, one_mul]
    omega
  have hsum_le :
      (k - 1) * (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k), r B) ≤
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k),
          ∑ x ∈ B, r (B.erase x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hsingle
  have hdouble :
      (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k),
          ∑ x ∈ B, r (B.erase x)) =
        (S - k + 1) *
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = k - 1), r A) := by
    let 𝓕k := Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k)
    let 𝓕km1 := Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = k - 1)
    have hsigma :
        (∑ p ∈ 𝓕k.sigma (fun B ↦ B), r (p.1.erase p.2)) =
          ∑ q ∈ 𝓕km1.sigma (fun A ↦ Aᶜ), r q.1 := by
      refine Finset.sum_nbij (fun p ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp ⊢
        rcases hp with ⟨hB, hx⟩
        have hBcard : p.1.card = k := (Finset.mem_filter.mp hB).2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hx, hBcard]
        · simp
      · intro p₁ hp₁ p₂ hp₂ hEq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
        have hx : p₁.2 = p₂.2 := by simpa using congr_arg Sigma.snd hEq
        have hA : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by simpa using congr_arg Sigma.fst hEq
        have hB : p₁.1 = p₂.1 := by
          rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hA, hx]
        cases p₁; cases p₂; simp only at hx hB; subst hB; subst hx; rfl
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_sigma] at hq
        rcases hq with ⟨hA, hx⟩
        have hAcard : q.1.card = k - 1 := (Finset.mem_filter.mp hA).2
        have hxA : q.2 ∉ q.1 := Finset.mem_compl.mp hx
        refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_sigma]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem hxA, hAcard]
          omega
        · simp [Finset.erase_insert hxA]
      · intro _ _
        rfl
    change (∑ B ∈ 𝓕k, ∑ x ∈ B, r (B.erase x)) = (S - k + 1) * ∑ A ∈ 𝓕km1, r A
    have hL : (∑ B ∈ 𝓕k, ∑ x ∈ B, r (B.erase x)) =
        ∑ p ∈ 𝓕k.sigma (fun B ↦ B), r (p.1.erase p.2) :=
      Finset.sum_sigma' 𝓕k (fun B ↦ B) (fun B x ↦ r (B.erase x))
    have hR : (∑ q ∈ 𝓕km1.sigma (fun A ↦ Aᶜ), r q.1) = ∑ A ∈ 𝓕km1, ∑ _x ∈ Aᶜ, r A :=
      (Finset.sum_sigma' 𝓕km1 (fun A ↦ Aᶜ) (fun A _ ↦ r A)).symm
    rw [hL, hsigma, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAcard : A.card = k - 1 := (Finset.mem_filter.mp hA).2
    rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin, hAcard]
    congr 1
    omega
  exact hdouble ▸ hsum_le

/-- **Monotonicity of Han's normalized subset averages**: for $1 \le T \le k \le S$,
$$\frac{1}{k \binom{S}{k}} \sum_{|B| = k} r(B) \le
  \frac{1}{T \binom{S}{T}} \sum_{|A| = T} r(A).$$ -/
theorem submodular_han_avg_mono {r : Finset (Fin S) → ℕ}
    (hr0 : r ∅ = 0)
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) (hkS : k ≤ S) :
    (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = k), (r B : ℝ)) /
        ((Nat.choose S k : ℝ) * (k : ℝ)) ≤
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r A : ℝ)) /
        ((Nat.choose S T : ℝ) * (T : ℝ)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hEq : T = m + 1
    · subst hEq
      exact le_rfl
    · have hTm : T ≤ m := by omega
      have hm1 : 1 ≤ m := by omega
      have hstep_nat := submodular_han_step hr0 hsub (k := m + 1) (by omega) hkS
      have hstep : ((m : ℝ)) *
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = m + 1), (r B : ℝ)) ≤
          ((S - m : ℕ) : ℝ) *
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = m), (r A : ℝ)) := by
        have h' : (((m + 1 - 1) *
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = m + 1), r B : ℕ) : ℝ) ≤
            (((S - (m + 1) + 1) *
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = m + 1 - 1), r A :
                ℕ) : ℝ) := by
          exact_mod_cast hstep_nat
        have hSm : S - (m + 1) + 1 = S - m := by omega
        simpa [hSm, Nat.cast_sum] using h'
      have hbin_nat : Nat.choose S (m + 1) * (m + 1) = Nat.choose S m * (S - m) :=
        Nat.choose_succ_right_eq S m
      have hbin : (Nat.choose S (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (Nat.choose S m : ℝ) * ((S - m : ℕ) : ℝ) := by
        exact_mod_cast hbin_nat
      have hSm_pos : (0 : ℝ) < ((S - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hCm_pos : (0 : ℝ) < (Nat.choose S m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1step :
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = m + 1), (r B : ℝ)) /
              ((Nat.choose S (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = m), (r A : ℝ)) /
              ((Nat.choose S m : ℝ) * (m : ℝ)) := by
        rw [hbin, div_le_div_iff₀ (mul_pos hCm_pos hSm_pos) (mul_pos hCm_pos hm_pos)]
        have hmul := mul_le_mul_of_nonneg_left hstep hCm_pos.le
        linarith
      have h2step := ih hTm (by omega)
      simpa using h1step.trans h2step

/-- **Discrete submodular Han's inequality**: for any normalized submodular function
$r : \mathrm{Finset}(\mathrm{Fin}\ S) \to \mathbb{N}$ and $1 \le T \le S$,
$$\frac{T}{S} r([1:S]) \le \frac{1}{\binom{S}{T}} \sum_{|A| = T} r(A).$$ -/
theorem submodular_han_inequality {r : Finset (Fin S) → ℕ}
    (hr0 : r ∅ = 0)
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {T : ℕ} (hT1 : 1 ≤ T) (hTS : T ≤ S) :
    ((T : ℝ) / (S : ℝ)) * (r Finset.univ : ℝ) ≤
      (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r T_set : ℝ)) /
        (Nat.choose S T : ℝ) := by
  have hmono := submodular_han_avg_mono hr0 hsub hT1 hTS le_rfl
  have hfilt : Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = S) = {Finset.univ} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Finset.eq_univ_iff_forall]
    constructor
    · intro hcard
      have hcompl : Bᶜ = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, hcard, Nat.sub_self]
      intro x
      by_contra hx
      have : x ∈ Bᶜ := Finset.mem_compl.mpr hx
      simp [hcompl] at this
    · intro hall
      have : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      simp [this]
  rw [hfilt, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul] at hmono
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hmul := mul_le_mul_of_nonneg_left hmono hT_pos.le
  calc ((T : ℝ) / (S : ℝ)) * (r Finset.univ : ℝ)
      = (T : ℝ) * ((r Finset.univ : ℝ) / (S : ℝ)) := by ring
    _ ≤ (T : ℝ) *
        ((∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r T_set : ℝ)) /
          ((Nat.choose S T : ℝ) * (T : ℝ))) := hmul
    _ = (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r T_set : ℝ)) /
        (Nat.choose S T : ℝ) := by
      field_simp [hT_ne]

/-- **Exact equality characterization in submodular Han's inequality**: for $1 \le T < S$,
equality holds in Han's inequality if and only if $r([1:S]) = \sum_{j=1}^S r(\{j\})$. -/
theorem submodular_han_eq_iff {r : Finset (Fin S) → ℕ}
    (hr0 : r ∅ = 0)
    (hsub : ∀ A B : Finset (Fin S), r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {T : ℕ} (hT1 : 1 ≤ T) (hTS : T < S) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r T_set : ℝ)) /
        (Nat.choose S T : ℝ) =
      ((T : ℝ) / (S : ℝ)) * (r Finset.univ : ℝ) ↔
      r Finset.univ = ∑ j : Fin S, r {j} := by
  classical
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCT_pos : (0 : ℝ) < (Nat.choose S T : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  constructor
  · intro heq
    have hfiltS : Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = S) = {Finset.univ} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcard
        exact Finset.eq_univ_of_card B (by simpa using hcard)
      · rintro rfl
        simp
    have havg_eq_T :
        (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = S), (r B : ℝ)) /
            ((Nat.choose S S : ℝ) * (S : ℝ)) =
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r A : ℝ)) /
            ((Nat.choose S T : ℝ) * (T : ℝ)) := by
      rw [hfiltS, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
        ← div_div, heq]
      field_simp [hT_pos.ne', hS_pos.ne']
    have hle1 := submodular_han_avg_mono hr0 hsub (T := S - 1) (k := S)
      (by omega) (by omega) le_rfl
    have hle2 := submodular_han_avg_mono hr0 hsub (T := T) (k := S - 1)
      hT1 (by omega) (by omega)
    have havg_Sm1 :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = S - 1), (r A : ℝ)) /
            ((Nat.choose S (S - 1) : ℝ) * ((S - 1 : ℕ) : ℝ)) =
          (r Finset.univ : ℝ) / (S : ℝ) := by
      have hEqSm1 :
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = S - 1), (r A : ℝ)) /
              ((Nat.choose S (S - 1) : ℝ) * ((S - 1 : ℕ) : ℝ)) =
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = S), (r B : ℝ)) /
              ((Nat.choose S S : ℝ) * (S : ℝ)) :=
        le_antisymm (havg_eq_T ▸ hle2) hle1
      rw [hfiltS, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul] at hEqSm1
      exact hEqSm1
    have hchoose_Sm1 : Nat.choose S (S - 1) = S := by
      rw [← Nat.choose_symm (by omega : S - 1 ≤ S),
        show S - (S - 1) = 1 by omega, Nat.choose_one_right]
    have hsum_Sm1_real :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = S - 1), (r A : ℝ)) =
          ((S - 1 : ℕ) : ℝ) * (r Finset.univ : ℝ) := by
      rw [hchoose_Sm1] at havg_Sm1
      have hSm1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hS_pos.ne', hSm1_pos.ne'] at havg_Sm1
      linarith
    have hsum_Sm1_nat :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = S - 1), r A) =
          (S - 1) * r Finset.univ := by
      have hcast :
          ((∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = S - 1), r A : ℕ) : ℝ) =
            (((S - 1) * r Finset.univ : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hsum_Sm1_real
      exact_mod_cast hcast
    have hsum_erase :
        (∑ j : Fin S, r (Finset.univ.erase j)) = (S - 1) * r Finset.univ := by
      rw [← hsum_Sm1_nat]
      refine Finset.sum_nbij (fun j ↦ Finset.univ.erase j) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro j₁ _ j₂ _ hEq
        dsimp only at hEq
        by_contra hne
        have hmem : j₁ ∈ Finset.univ.erase j₂ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
        rw [← hEq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      · intro A hA
        have hAcard : A.card = S - 1 := (Finset.mem_filter.mp hA).2
        have hccard : Aᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hAcard]
          omega
        rcases Finset.card_eq_one.mp hccard with ⟨j, hj⟩
        refine ⟨j, Finset.mem_univ j, ?_⟩
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have hx : x ∈ Aᶜ ↔ x = j := by rw [hj, Finset.mem_singleton]
        rw [Finset.mem_compl] at hx
        tauto
      · intro _ _
        rfl
    have hpair (j₀ : Fin S) : r {j₀} + r (Finset.univ.erase j₀) = r Finset.univ := by
      have hdisj : Disjoint (Finset.univ.erase j₀) {j₀} := by simp
      have hunion : Finset.univ.erase j₀ ∪ {j₀} = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton, iff_true]
        tauto
      have hcard_e : (Finset.univ.erase j₀).card = S - 1 := by simp
      have hbase := submodular_card_mul_add_le hsub (Finset.univ.erase j₀) {j₀} hdisj
      rw [hunion, hcard_e] at hbase
      have hsum_split :
          (∑ x ∈ Finset.univ.erase j₀, r (Finset.univ.erase x)) + r (Finset.univ.erase j₀) =
            ∑ x : Fin S, r (Finset.univ.erase x) :=
        Finset.sum_erase_add Finset.univ (fun x ↦ r (Finset.univ.erase x)) (Finset.mem_univ j₀)
      have hle_u : r {j₀} + r (Finset.univ.erase j₀) ≤ r Finset.univ := by
        omega
      have hinter : ({j₀} : Finset (Fin S)) ∩ Finset.univ.erase j₀ = ∅ := by simp
      have hunion' : ({j₀} : Finset (Fin S)) ∪ Finset.univ.erase j₀ = Finset.univ := by
        rw [Finset.union_comm, hunion]
      have hge_u := hsub {j₀} (Finset.univ.erase j₀)
      rw [hunion', hinter, hr0, add_zero] at hge_u
      omega
    have htot :
        (∑ j : Fin S, r {j}) + (∑ j : Fin S, r (Finset.univ.erase j)) = S * r Finset.univ := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ hpair j,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hSsplit : S * r Finset.univ = (S - 1) * r Finset.univ + r Finset.univ := by
      have h1 : S = (S - 1) + 1 := by omega
      calc S * r Finset.univ = ((S - 1) + 1) * r Finset.univ := by rw [← h1]
        _ = (S - 1) * r Finset.univ + r Finset.univ := by rw [Nat.add_mul, one_mul]
    omega
  · intro hadd
    have hadd_all (A : Finset (Fin S)) : r A = ∑ j ∈ A, r {j} := by
      have h1 := submodular_le_sum_singleton hr0 hsub A
      have h2 := submodular_le_sum_singleton hr0 hsub Aᶜ
      have h3 := hsub A Aᶜ
      rw [Finset.union_compl, Finset.inter_compl, hr0, add_zero] at h3
      have hsum_compl : (∑ j ∈ A, r {j}) + (∑ j ∈ Aᶜ, r {j}) = ∑ j : Fin S, r {j} :=
        Finset.sum_add_sum_compl A (fun j ↦ r {j})
      omega
    have hsum_T_nat :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), r A) =
          Nat.choose (S - 1) (T - 1) * r Finset.univ := by
      rw [hadd]
      let 𝓕T := Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T)
      calc (∑ A ∈ 𝓕T, r A)
          = ∑ A ∈ 𝓕T, ∑ j ∈ A, r {j} := Finset.sum_congr rfl fun A _ ↦ hadd_all A
        _ = ∑ A ∈ 𝓕T, ∑ j : Fin S, if j ∈ A then r {j} else 0 := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j : Fin S, ∑ A ∈ 𝓕T, if j ∈ A then r {j} else 0 := Finset.sum_comm
        _ = ∑ j : Fin S, (𝓕T.filter (fun A ↦ j ∈ A)).card * r {j} := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = ∑ j : Fin S, Nat.choose (S - 1) (T - 1) * r {j} := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            have hbij : (𝓕T.filter (fun A ↦ j ∈ A)).card =
                ((Finset.univ.erase j).powersetCard (T - 1)).card := by
              refine Finset.card_nbij (fun A ↦ A.erase j) ?_ ?_ ?_
              · intro A hA
                rw [Finset.mem_coe, Finset.mem_filter] at hA
                have hAcard : A.card = T := (Finset.mem_filter.mp hA.1).2
                rw [Finset.mem_coe, Finset.mem_powersetCard]
                refine ⟨fun x hx ↦ Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
                rw [Finset.card_erase_of_mem hA.2, hAcard]
              · intro A₁ hA₁ A₂ hA₂ hEq
                dsimp only at hEq
                have hj₁ : j ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).2
                have hj₂ : j ∈ A₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).2
                rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, hEq]
              · intro B hB
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
                have hjB : j ∉ B := fun hj ↦ (Finset.mem_erase.mp (hB.1 hj)).1 rfl
                refine ⟨insert j B, ?_, Finset.erase_insert hjB⟩
                rw [Finset.mem_coe, Finset.mem_filter]
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  Finset.mem_insert_self j B⟩
                rw [Finset.card_insert_of_notMem hjB, hB.2]
                omega
            rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
        _ = Nat.choose (S - 1) (T - 1) * ∑ j : Fin S, r {j} := (Finset.mul_sum _ _ _).symm
    have hsum_T_real :
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), (r A : ℝ)) =
          (Nat.choose (S - 1) (T - 1) : ℝ) * (r Finset.univ : ℝ) := by
      have hcast :
          ((∑ A ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T), r A : ℕ) : ℝ) =
            ((Nat.choose (S - 1) (T - 1) * r Finset.univ : ℕ) : ℝ) := by
        exact_mod_cast hsum_T_nat
      simpa [Nat.cast_sum] using hcast
    have hbin_nat : S * Nat.choose (S - 1) (T - 1) = Nat.choose S T * T := by
      have h := Nat.add_one_mul_choose_eq (S - 1) (T - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ S), Nat.sub_add_cancel hT1] at h
    have hbin_real : (S : ℝ) * (Nat.choose (S - 1) (T - 1) : ℝ) =
        (Nat.choose S T : ℝ) * (T : ℝ) := by
      exact_mod_cast hbin_nat
    rw [hsum_T_real]
    field_simp [hCT_pos.ne', hS_pos.ne']
    nlinarith

end SubmodularHan

namespace LinearPIRQuery

section HanRankSpecialization

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {K : Type*} [Field K]

/-- **Han's inequality for linear PIR query submatrix ranks**: for $1 \le T \le S$,
$$\frac{T}{S} \mathrm{rank}\ Q_{1:S}[\mathcal{I}] \le
\frac{1}{\binom{S}{T}} \sum_{|\mathcal{T}| = T} \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}].$$ -/
theorem han_rank_inequality (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M))
    {T : ℕ} (hT1 : 1 ≤ T) (hTS : T ≤ S) :
    ((T : ℝ) / (S : ℝ)) * ((Q.stackedSubmatrix I).rank : ℝ) ≤
      (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        ((Q.subsetSubmatrix T_set I).rank : ℝ)) / (Nat.choose S T : ℝ) := by
  have h := submodular_han_inequality (r := fun A ↦ (Q.subsetSubmatrix A I).rank)
    (Q.rank_subsetSubmatrix_empty I) (fun A B ↦ Q.rank_subsetSubmatrix_submodular A B I) hT1 hTS
  simpa [Q.rank_subsetSubmatrix_univ I] using h

/-- **Exact equality characterization in Han's rank inequality**: for $1 \le T < S$, equality
holds if and only if $\mathrm{rank}\ Q_{1:S}[\mathcal{I}] =
\sum_{j=1}^S \mathrm{rank}\ Q_j[\mathcal{I}]$. -/
theorem han_rank_eq_iff_sum_rank (Q : LinearPIRQuery S M Lw ℓ K) (I : Finset (Fin M))
    {T : ℕ} (hT1 : 1 ≤ T) (hTS : T < S) :
    (∑ T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T),
        ((Q.subsetSubmatrix T_set I).rank : ℝ)) / (Nat.choose S T : ℝ) =
      ((T : ℝ) / (S : ℝ)) * ((Q.stackedSubmatrix I).rank : ℝ) ↔
      (Q.stackedSubmatrix I).rank = ∑ j : Fin S, (Q.serverSubmatrix j I).rank := by
  have h := submodular_han_eq_iff (r := fun A ↦ (Q.subsetSubmatrix A I).rank)
    (Q.rank_subsetSubmatrix_empty I) (fun A B ↦ Q.rank_subsetSubmatrix_submodular A B I) hT1 hTS
  simpa [Q.rank_subsetSubmatrix_univ I, Q.rank_subsetSubmatrix_singleton_eq_server] using h

end HanRankSpecialization

end LinearPIRQuery

/-! ### Privacy Invariance of Expected Subset Ranks -/

section PrivacyRankInvariance

variable {S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [Field K] [DecidableEq K]

/-- **Privacy invariance of subset rank sums**: if two desired message indices $m, m' \in [1:M]$
have identical feasible random-factor cardinalities for every colluding-subset query realization
$q_{\mathcal{T}}$, then the sum (and hence uniform expectation) of
$\mathrm{rank}\ Q_{\mathcal{T}}^{(m)}[\mathcal{I}]$ over $f \in F$ is invariant under replacing
$m$ by $m'$. -/
theorem sum_rank_subsetSubmatrix_eq_of_card_feasibleFactors_eq
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K)
    (T_set : Finset (Fin S)) (I : Finset (Fin M)) (m m' : Fin M)
    (hpriv : ∀ qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K),
      (feasibleFactors (fun mf j k ↦ (Q mf.1 mf.2).block j k) m T_set qT).card =
        (feasibleFactors (fun mf j k ↦ (Q mf.1 mf.2).block j k) m' T_set qT).card) :
    ∑ f : F, ((Q m f).subsetSubmatrix T_set I).rank =
      ∑ f : F, ((Q m' f).subsetSubmatrix T_set I).rank := by
  classical
  let ψ : Fin M × F → (Fin S → Fin M → Matrix (Fin Lq) (Fin Lw) K) :=
    fun mf j k ↦ (Q mf.1 mf.2).block j k
  let matOf : (T_set → Fin M → Matrix (Fin Lq) (Fin Lw) K) →
      Matrix (LinearPIRQuery.SubsetRow (fun _ ↦ Lq) T_set) (LinearPIRQuery.SubsetCol I Lw) K :=
    fun qT ↦ Matrix.of fun ⟨j, r⟩ ⟨k, c⟩ ↦ qT j k.1 r c
  let U : Finset (T_set → Fin M → Matrix (Fin Lq) (Fin Lw) K) :=
    Finset.univ.image (subsetQuery ψ m T_set) ∪ Finset.univ.image (subsetQuery ψ m' T_set)
  have hfiber (m₀ : Fin M)
      (hm₀ : ∀ f : F, subsetQuery ψ m₀ T_set f ∈ U) :
      (∑ f : F, ((Q m₀ f).subsetSubmatrix T_set I).rank) =
        ∑ qT ∈ U, (feasibleFactors ψ m₀ T_set qT).card * (matOf qT).rank := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := U)
      (g := subsetQuery ψ m₀ T_set) (fun f _ ↦ hm₀ f)]
    refine Finset.sum_congr rfl fun qT _ ↦ ?_
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : F ↦ subsetQuery ψ m₀ T_set f = qT),
        ((Q m₀ f).subsetSubmatrix T_set I).rank = (matOf qT).rank := by
      intro f hf
      have hq : subsetQuery ψ m₀ T_set f = qT := (Finset.mem_filter.mp hf).2
      have hmat : (Q m₀ f).subsetSubmatrix T_set I = matOf qT := by
        rw [← hq]
        rfl
      rw [hmat]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rfl
  rw [hfiber m (fun f ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))),
    hfiber m' (fun f ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)))]
  exact Finset.sum_congr rfl fun qT _ ↦ by rw [hpriv qT]

end PrivacyRankInvariance

/-! ### Conditional Shannon Entropy of Linear Responses over Uniform $(F, W)$ -/

section LinearResponseCondEntropy

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {F K : Type*}
  [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
  [Field K] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]

private def splitMsgEquiv (I_bar : Finset (Fin M)) :
    (Fin M → Fin Lw → K) ≃
      (LinearPIRQuery.SubsetCol I_bar Lw → K) × (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) where
  toFun W := (LinearPIRQuery.flattenSubsetMessages W I_bar,
    LinearPIRQuery.flattenSubsetMessages W I_barᶜ)
  invFun p k c :=
    if hk : k ∈ I_bar then p.1 (⟨k, hk⟩, c) else p.2 (⟨k, Finset.mem_compl.mpr hk⟩, c)
  left_inv W := by
    funext k c
    by_cases hk : k ∈ I_bar <;> simp [hk]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext ⟨⟨k, hk⟩, c⟩
      simp [hk]
    · funext ⟨⟨k, hk⟩, c⟩
      have hk' : k ∉ I_bar := Finset.mem_compl.mp hk
      simp [hk']

omit [Field K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private lemma card_messages_eq_mul_split (I_bar : Finset (Fin M)) :
    Fintype.card (Fin M → Fin Lw → K) =
      Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) *
        Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) := by
  rw [Fintype.card_congr (splitMsgEquiv (K := K) (Lw := Lw) I_bar), Fintype.card_prod]

omit [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private lemma mulVec_flattenMessages_split {ρ : Type*}
    (A : Matrix ρ (LinearPIRQuery.MessageCol M Lw) K) (I_bar : Finset (Fin M))
    (W : Fin M → Fin Lw → K) :
    A *ᵥ LinearPIRQuery.flattenMessages W =
      A.submatrix id (fun kc : LinearPIRQuery.SubsetCol I_bar Lw ↦ (kc.1.1, kc.2)) *ᵥ
          LinearPIRQuery.flattenSubsetMessages W I_bar +
        A.submatrix id (fun kc : LinearPIRQuery.SubsetCol I_barᶜ Lw ↦ (kc.1.1, kc.2)) *ᵥ
          LinearPIRQuery.flattenSubsetMessages W I_barᶜ := by
  ext r
  rw [Pi.add_apply]
  change ∑ kc : LinearPIRQuery.MessageCol M Lw, A r kc * W kc.1 kc.2 =
    (∑ kc : LinearPIRQuery.SubsetCol I_bar Lw, A r (kc.1.1, kc.2) * W kc.1.1 kc.2) +
      (∑ kc : LinearPIRQuery.SubsetCol I_barᶜ Lw, A r (kc.1.1, kc.2) * W kc.1.1 kc.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_coe_sort I_bar (fun k ↦ ∑ c : Fin Lw, A r (k, c) * W k c),
    Finset.sum_coe_sort I_barᶜ (fun k ↦ ∑ c : Fin Lw, A r (k, c) * W k c),
    Finset.sum_add_sum_compl]

private lemma condEntropyRVReal_linearMatrix_given_known
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : F → Matrix ρ (LinearPIRQuery.MessageCol M Lw) K) (I_bar : Finset (Fin M)) :
    let μFW : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ A ω.1 *ᵥ LinearPIRQuery.flattenMessages ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦
        (LinearPIRQuery.flattenSubsetMessages ω.2 I_bar, ω.1))
      μFW =
    ((∑ f : F, ((A f).submatrix id
        (fun kc : LinearPIRQuery.SubsetCol I_barᶜ Lw ↦ (kc.1.1, kc.2))).rank : ℝ) /
        (Fintype.card F : ℝ)) * Real.log (Fintype.card K : ℝ) := by
  classical
  intro μFW
  let U : F × (Fin M → Fin Lw → K) → (ρ → K) :=
    fun ω ↦ A ω.1 *ᵥ LinearPIRQuery.flattenMessages ω.2
  let V : F × (Fin M → Fin Lw → K) → (LinearPIRQuery.SubsetCol I_bar Lw → K) × F :=
    fun ω ↦ (LinearPIRQuery.flattenSubsetMessages ω.2 I_bar, ω.1)
  have hU : AEMeasurable U μFW := Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable V μFW := Measurable.of_discrete.aemeasurable
  have hμ_finset (Sset : Finset (F × (Fin M → Fin Lw → K))) :
      μFW.real (Sset : Set (F × (Fin M → Fin Lw → K))) =
        (Sset.card : ℝ) / ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ)) := by
    rw [Measure.real, ← sum_measure_singleton (s := Sset),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μFW _]
    have hpt (ω : F × (Fin M → Fin Lw → K)) :
        (μFW {ω}).toReal =
          ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ))⁻¹ := by
      rcases ω with ⟨f₀, W₀⟩
      have hprod : ({(f₀, W₀)} : Set (F × (Fin M → Fin Lw → K))) = {f₀} ×ˢ {W₀} :=
        Set.singleton_prod_singleton.symm
      rw [hprod, show μFW = ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure from rfl, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_inv]
    simp_rw [hpt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [condEntropyRVReal_def, condEntropyReal_def]
  set σ := μFW.map fun ω ↦ (U ω, V ω)
  have hsnd : σ.snd = μFW.map V := Measure.snd_map_prodMk₀ hU hV
  have hcardW : (Fintype.card (Fin M → Fin Lw → K) : ℝ) =
      (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) *
        (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ) := by
    exact_mod_cast card_messages_eq_mul_split (K := K) (Lw := Lw) I_bar
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hWbar_pos : (0 : ℝ) < (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hWrem_pos : (0 : ℝ) < (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hfiber_val (w_bar : LinearPIRQuery.SubsetCol I_bar Lw → K) (f : F) :
      (∑ x : ρ → K, σ.real {(x, (w_bar, f))} *
          Real.log (σ.snd.real {(w_bar, f)} / σ.real {(x, (w_bar, f))})) =
        (((A f).submatrix id
            (fun kc : LinearPIRQuery.SubsetCol I_barᶜ Lw ↦ (kc.1.1, kc.2))).rank : ℝ) *
          Real.log (Fintype.card K : ℝ) /
          ((Fintype.card F : ℝ) *
            (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ)) := by
    let Abar : Matrix ρ (LinearPIRQuery.SubsetCol I_bar Lw) K :=
      (A f).submatrix id (fun kc ↦ (kc.1.1, kc.2))
    let Arem : Matrix ρ (LinearPIRQuery.SubsetCol I_barᶜ Lw) K :=
      (A f).submatrix id (fun kc ↦ (kc.1.1, kc.2))
    let L : (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) →ₗ[K] (ρ → K) := Arem.mulVecLin
    let c0 : ρ → K := Abar *ᵥ w_bar
    have hsnd_val : σ.snd.real {(w_bar, f)} =
        (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ) /
          ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ)) := by
      rw [hsnd, Measure.real,
        Measure.map_apply_of_aemeasurable hV (measurableSet_singleton _), ← Measure.real]
      let S_y : Finset (F × (Fin M → Fin Lw → K)) :=
        Finset.univ.filter fun ω ↦ V ω = (w_bar, f)
      have hpre : V ⁻¹' {(w_bar, f)} = (S_y : Set _) := by
        ext ω
        simp [S_y]
      rw [hpre, hμ_finset]
      congr 1
      have hcard_Sy : S_y.card = Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) := by
        rw [← Fintype.card_coe S_y]
        refine Fintype.card_congr
          { toFun := fun ω ↦ LinearPIRQuery.flattenSubsetMessages ω.1.2 I_barᶜ
            invFun := fun w_rem ↦ ⟨(f, (splitMsgEquiv I_bar).symm (w_bar, w_rem)), by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hfst : LinearPIRQuery.flattenSubsetMessages
                  ((splitMsgEquiv I_bar).symm (w_bar, w_rem)) I_bar = w_bar :=
                congr_arg Prod.fst ((splitMsgEquiv I_bar).apply_symm_apply (w_bar, w_rem))
              exact Prod.ext hfst rfl⟩
            left_inv := fun ⟨⟨f', W'⟩, hmem⟩ ↦ by
              have hV' : V (f', W') = (w_bar, f) := (Finset.mem_filter.mp hmem).2
              rcases Prod.mk.inj hV' with ⟨hwb, rfl⟩
              apply Subtype.ext
              refine Prod.ext rfl ?_
              dsimp only
              have hsp : (splitMsgEquiv I_bar) W' =
                  (w_bar, LinearPIRQuery.flattenSubsetMessages W' I_barᶜ) :=
                Prod.ext hwb rfl
              rw [← hsp, Equiv.symm_apply_apply]
            right_inv := fun w_rem ↦ by
              have hsp := (splitMsgEquiv I_bar).apply_symm_apply (w_bar, w_rem)
              exact congr_arg Prod.snd hsp }
      exact_mod_cast hcard_Sy
    have hjoint_val (x : ρ → K) :
        σ.real {(x, (w_bar, f))} =
          if x - c0 ∈ LinearMap.range L then
            (Fintype.card (LinearMap.ker L) : ℝ) /
              ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ))
          else 0 := by
      rw [Measure.real,
        Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _),
        ← Measure.real]
      let S_xy : Finset (F × (Fin M → Fin Lw → K)) :=
        Finset.univ.filter fun ω ↦ U ω = x ∧ V ω = (w_bar, f)
      have hpre : (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, (w_bar, f))} = (S_xy : Set _) := by
        ext ω
        simp [S_xy]
      rw [hpre, hμ_finset]
      by_cases hx : x - c0 ∈ LinearMap.range L
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
        congr 1
        rcases hx with ⟨w0, hw0⟩
        have hcard_Sxy : S_xy.card = Fintype.card (LinearMap.ker L) := by
          rw [← Fintype.card_coe S_xy]
          refine Fintype.card_congr
            { toFun := fun ω ↦
                ⟨LinearPIRQuery.flattenSubsetMessages ω.1.2 I_barᶜ - w0, by
                  have hUV := (Finset.mem_filter.mp ω.2).2
                  rcases Prod.mk.inj hUV.2 with ⟨hwb, hf'⟩
                  rw [LinearMap.mem_ker, map_sub, hw0]
                  have hU' : A f *ᵥ LinearPIRQuery.flattenMessages ω.1.2 = x := by
                    have h1 : A ω.1.1 *ᵥ LinearPIRQuery.flattenMessages ω.1.2 = x := hUV.1
                    have h2 : ω.1.1 = f := hf'
                    rwa [h2] at h1
                  rw [mulVec_flattenMessages_split (A f) I_bar ω.1.2, hwb] at hU'
                  have hL : L (LinearPIRQuery.flattenSubsetMessages ω.1.2 I_barᶜ) = x - c0 := by
                    change Arem *ᵥ LinearPIRQuery.flattenSubsetMessages ω.1.2 I_barᶜ =
                      x - Abar *ᵥ w_bar
                    exact eq_sub_of_add_eq' hU'
                  rw [hL, sub_self]⟩
              invFun := fun z ↦
                ⟨(f, (splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)), by
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_, ?_⟩
                  · have hsp := (splitMsgEquiv I_bar).apply_symm_apply (w_bar, w0 + z.1)
                    have h1 : LinearPIRQuery.flattenSubsetMessages
                        ((splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)) I_bar = w_bar :=
                      congr_arg Prod.fst hsp
                    have h2 : LinearPIRQuery.flattenSubsetMessages
                        ((splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)) I_barᶜ = w0 + z.1 :=
                      congr_arg Prod.snd hsp
                    change A f *ᵥ LinearPIRQuery.flattenMessages _ = x
                    rw [mulVec_flattenMessages_split (A f) I_bar _, h1, h2]
                    change c0 + L (w0 + z.1) = x
                    rw [map_add, hw0, LinearMap.mem_ker.mp z.2, add_zero, add_sub_cancel]
                  · have hfst : LinearPIRQuery.flattenSubsetMessages
                        ((splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)) I_bar = w_bar :=
                      congr_arg Prod.fst
                        ((splitMsgEquiv I_bar).apply_symm_apply (w_bar, w0 + z.1))
                    exact Prod.ext hfst rfl⟩
              left_inv := fun ⟨⟨f', W'⟩, hmem⟩ ↦ by
                have hUV := (Finset.mem_filter.mp hmem).2
                rcases Prod.mk.inj hUV.2 with ⟨hwb, rfl⟩
                apply Subtype.ext
                refine Prod.ext rfl ?_
                dsimp only
                have hadd : w0 + (LinearPIRQuery.flattenSubsetMessages W' I_barᶜ - w0) =
                    LinearPIRQuery.flattenSubsetMessages W' I_barᶜ := add_sub_cancel w0 _
                rw [hadd]
                have hsp : (splitMsgEquiv I_bar) W' =
                    (w_bar, LinearPIRQuery.flattenSubsetMessages W' I_barᶜ) :=
                  Prod.ext hwb rfl
                rw [← hsp, Equiv.symm_apply_apply]
              right_inv := fun z ↦ by
                apply Subtype.ext
                have hsp := congr_arg Prod.snd
                  ((splitMsgEquiv I_bar).apply_symm_apply (w_bar, w0 + z.1))
                dsimp only
                change LinearPIRQuery.flattenSubsetMessages
                    ((splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)) I_barᶜ - w0 = z.1
                rw [show LinearPIRQuery.flattenSubsetMessages
                    ((splitMsgEquiv I_bar).symm (w_bar, w0 + z.1)) I_barᶜ = w0 + z.1 from hsp,
                  add_sub_cancel_left] }
        exact_mod_cast hcard_Sxy
      · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
        have hemp : S_xy = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨f', W'⟩ hmem
          have hUV := (Finset.mem_filter.mp hmem).2
          rcases Prod.mk.inj hUV.2 with ⟨hwb, hf'⟩
          have hfEq : f' = f := hf'
          subst hfEq
          have hU' : A f' *ᵥ LinearPIRQuery.flattenMessages W' = x := hUV.1
          rw [mulVec_flattenMessages_split (A f') I_bar W', hwb] at hU'
          apply hx
          refine ⟨LinearPIRQuery.flattenSubsetMessages W' I_barᶜ, ?_⟩
          exact eq_sub_of_add_eq' hU'
        simp [hemp]
    have hcard_dom :
        Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) =
          Fintype.card (LinearMap.range L) * Fintype.card (LinearMap.ker L) := by
      rw [Module.card_eq_pow_finrank (K := K) (V := LinearPIRQuery.SubsetCol I_barᶜ Lw → K),
        Module.card_eq_pow_finrank (K := K) (V := LinearMap.range L),
        Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L),
        ← pow_add, LinearMap.finrank_range_add_finrank_ker]
    have hcard_dom_real :
        (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ) =
          (Fintype.card (LinearMap.range L) : ℝ) * (Fintype.card (LinearMap.ker L) : ℝ) := by
      exact_mod_cast hcard_dom
    have hcard_range_real :
        (Fintype.card (LinearMap.range L) : ℝ) = (Fintype.card K : ℝ) ^ Arem.rank := by
      have hnat : Fintype.card (LinearMap.range L) = (Fintype.card K) ^ Arem.rank :=
        Module.card_eq_pow_finrank (K := K) (V := LinearMap.range L)
      exact_mod_cast hnat
    have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    let Rset : Finset (ρ → K) := Finset.univ.filter fun x ↦ x - c0 ∈ LinearMap.range L
    have hRcard : Rset.card = Fintype.card (LinearMap.range L) := by
      rw [← Fintype.card_coe Rset]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1 - c0, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨y.1 + c0, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [y.2]⟩⟩
          left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 c0)
          right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 c0) }
    rw [← Finset.sum_subset (Finset.subset_univ Rset)]
    · have hterm (x : ρ → K) (hx : x ∈ Rset) :
          σ.real {(x, (w_bar, f))} *
            Real.log (σ.snd.real {(w_bar, f)} / σ.real {(x, (w_bar, f))}) =
          ((Fintype.card (LinearMap.ker L) : ℝ) /
            ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ))) *
            ((Arem.rank : ℝ) * Real.log (Fintype.card K : ℝ)) := by
        have hx' : x - c0 ∈ LinearMap.range L := (Finset.mem_filter.mp hx).2
        rw [hjoint_val x, ite_eq_left_iff.mpr fun h ↦ (h hx').elim, hsnd_val]
        congr 1
        have hdenom_ne : ((Fintype.card F : ℝ) * (Fintype.card (Fin M → Fin Lw → K) : ℝ)) ≠ 0 :=
          (mul_pos hF_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
        rw [div_div_div_cancel_right₀ hdenom_ne, hcard_dom_real,
          mul_div_cancel_right₀ _ hker_pos.ne', hcard_range_real, Real.log_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hRcard]
      rw [hcardW]
      have hmul_eq :
          (Fintype.card (LinearMap.range L) : ℝ) *
              ((Fintype.card (LinearMap.ker L) : ℝ) /
                ((Fintype.card F : ℝ) *
                  ((Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) *
                    (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ)))) =
            1 / ((Fintype.card F : ℝ) *
              (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ)) := by
        rw [hcard_dom_real]
        have hr_ne : (Fintype.card (LinearMap.range L) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr Fintype.card_pos).ne'
        field_simp [hF_pos.ne', hWbar_pos.ne', hr_ne, hker_pos.ne']
      calc (Fintype.card (LinearMap.range L) : ℝ) *
            (((Fintype.card (LinearMap.ker L) : ℝ) /
              ((Fintype.card F : ℝ) *
                ((Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) *
                  (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ)))) *
              ((Arem.rank : ℝ) * Real.log (Fintype.card K : ℝ)))
          = ((Fintype.card (LinearMap.range L) : ℝ) *
              ((Fintype.card (LinearMap.ker L) : ℝ) /
                ((Fintype.card F : ℝ) *
                  ((Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) *
                    (Fintype.card (LinearPIRQuery.SubsetCol I_barᶜ Lw → K) : ℝ))))) *
              ((Arem.rank : ℝ) * Real.log (Fintype.card K : ℝ)) := by ring
        _ = (1 / ((Fintype.card F : ℝ) *
              (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ))) *
              ((Arem.rank : ℝ) * Real.log (Fintype.card K : ℝ)) := by rw [hmul_eq]
        _ = (Arem.rank : ℝ) * Real.log (Fintype.card K : ℝ) /
              ((Fintype.card F : ℝ) *
                (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ)) := by ring
    · intro x _ hx
      have hx' : x - c0 ∉ LinearMap.range L := by simpa [Rset] using hx
      rw [hjoint_val x, ite_eq_right_iff.mpr fun h ↦ (hx' h).elim, zero_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hfiber_val]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel (f : F) :
      (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ) *
          (((A f).submatrix id
              (fun kc : LinearPIRQuery.SubsetCol I_barᶜ Lw ↦ (kc.1.1, kc.2))).rank *
            Real.log (Fintype.card K : ℝ) /
            ((Fintype.card F : ℝ) *
              (Fintype.card (LinearPIRQuery.SubsetCol I_bar Lw → K) : ℝ))) =
        (((A f).submatrix id
            (fun kc : LinearPIRQuery.SubsetCol I_barᶜ Lw ↦ (kc.1.1, kc.2))).rank : ℝ) /
          (Fintype.card F : ℝ) * Real.log (Fintype.card K : ℝ) := by
    field_simp [hF_pos.ne', hWbar_pos.ne']
  simp_rw [hcancel]
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- **Conditional Shannon entropy of a single-server linear response given known messages
$W_{\bar{\mathcal{I}}}$ and query factor $F$**: under uniform independent $(F, W)$,
$$H(X_j \mid W_{\bar{\mathcal{I}}}, F) =
\frac{1}{|F|} \sum_{f \in F} \mathrm{rank}(Q_j(f)[\bar{\mathcal{I}}^c]) \log |K|.$$ -/
theorem condEntropyRVReal_serverResponse_given_known_eq_expected_rank
    (Q : F → LinearPIRQuery S M Lw ℓ K) (j : Fin S) (I_bar : Finset (Fin M)) :
    let μFW : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).serverResponse j ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦
        (LinearPIRQuery.flattenSubsetMessages ω.2 I_bar, ω.1))
      μFW =
    ((∑ f : F, (((Q f).serverSubmatrix j I_barᶜ).rank : ℝ)) / (Fintype.card F : ℝ)) *
      Real.log (Fintype.card K : ℝ) :=
  condEntropyRVReal_linearMatrix_given_known (fun f ↦ (Q f).serverMatrix j) I_bar

/-- **Conditional Shannon entropy of a server-subset linear response given known messages
$W_{\bar{\mathcal{I}}}$ and query factor $F$**: under uniform independent $(F, W)$,
$$H(X_{\mathcal{T}} \mid W_{\bar{\mathcal{I}}}, F) =
\frac{1}{|F|} \sum_{f \in F} \mathrm{rank}(Q_{\mathcal{T}}(f)[\bar{\mathcal{I}}^c]) \log |K|.$$ -/
theorem condEntropyRVReal_subsetResponse_given_known_eq_expected_rank
    (Q : F → LinearPIRQuery S M Lw ℓ K) (T_set : Finset (Fin S)) (I_bar : Finset (Fin M)) :
    let μFW : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).subsetResponse T_set ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦
        (LinearPIRQuery.flattenSubsetMessages ω.2 I_bar, ω.1))
      μFW =
    ((∑ f : F, (((Q f).subsetSubmatrix T_set I_barᶜ).rank : ℝ)) / (Fintype.card F : ℝ)) *
      Real.log (Fintype.card K : ℝ) :=
  condEntropyRVReal_linearMatrix_given_known (fun f ↦ (Q f).subsetMatrix T_set) I_bar

/-- **Conditional Shannon entropy of the full stacked linear response given known messages
$W_{\bar{\mathcal{I}}}$ and query factor $F$**: under uniform independent $(F, W)$,
$$H(X_{1:S} \mid W_{\bar{\mathcal{I}}}, F) =
\frac{1}{|F|} \sum_{f \in F} \mathrm{rank}(Q_{1:S}(f)[\bar{\mathcal{I}}^c]) \log |K|.$$ -/
theorem condEntropyRVReal_stackedResponse_given_known_eq_expected_rank
    (Q : F → LinearPIRQuery S M Lw ℓ K) (I_bar : Finset (Fin M)) :
    let μFW : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).stackedResponse ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦
        (LinearPIRQuery.flattenSubsetMessages ω.2 I_bar, ω.1))
      μFW =
    ((∑ f : F, (((Q f).stackedSubmatrix I_barᶜ).rank : ℝ)) / (Fintype.card F : ℝ)) *
      Real.log (Fintype.card K : ℝ) :=
  condEntropyRVReal_linearMatrix_given_known (fun f ↦ (Q f).stackedMatrix) I_bar

/-- **Conditional Shannon entropy of a single-server linear response given $F$** (the
$\bar{\mathcal{I}} = \emptyset$ specialization):
$$H(X_j \mid F) = \frac{1}{|F|} \sum_{f \in F} \mathrm{rank}(Q_j(f)) \log |K|.$$ -/
theorem condEntropyRVReal_serverResponse_eq_expected_rank
    (Q : F → LinearPIRQuery S M Lw ℓ K) (j : Fin S) :
    let μFW : Measure (F × (Fin M → Fin Lw → K)) :=
      ((PMF.uniformFintype F).toMeasure).prod
        (PMF.uniformFintype (Fin M → Fin Lw → K)).toMeasure
    condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).serverResponse j ω.2)
      (fun ω : F × (Fin M → Fin Lw → K) ↦ ω.1)
      μFW =
    ((∑ f : F, (((Q f).serverMatrix j).rank : ℝ)) / (Fintype.card F : ℝ)) *
      Real.log (Fintype.card K : ℝ) := by
  intro μFW
  let e : (LinearPIRQuery.SubsetCol (∅ : Finset (Fin M)) Lw → K) × F ≃ᵐ F :=
    { toFun := Prod.snd
      invFun := fun f ↦ (fun kc ↦ (Finset.notMem_empty kc.1.1 kc.1.2).elim, f)
      left_inv := fun ⟨g, f⟩ ↦
        Prod.ext (funext fun kc ↦ (Finset.notMem_empty kc.1.1 kc.1.2).elim) rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp :
      condEntropyRVReal
        (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).serverResponse j ω.2)
        (e ∘ fun ω : F × (Fin M → Fin Lw → K) ↦
          (LinearPIRQuery.flattenSubsetMessages ω.2 ∅, ω.1)) μFW =
      condEntropyRVReal
        (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).serverResponse j ω.2)
        (fun ω : F × (Fin M → Fin Lw → K) ↦
          (LinearPIRQuery.flattenSubsetMessages ω.2 ∅, ω.1)) μFW :=
    condEntropyRVReal_comp_equiv_right e Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have hbase := condEntropyRVReal_serverResponse_given_known_eq_expected_rank Q j ∅
  change condEntropyRVReal
      (fun ω : F × (Fin M → Fin Lw → K) ↦ (Q ω.1).serverResponse j ω.2)
      (e ∘ fun ω : F × (Fin M → Fin Lw → K) ↦
        (LinearPIRQuery.flattenSubsetMessages ω.2 ∅, ω.1)) μFW = _
  have hce : (∅ : Finset (Fin M))ᶜ = Finset.univ := by ext x; simp
  rw [hcomp, hbase]
  congr 2
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hce, LinearPIRQuery.rank_serverSubmatrix_univ]

end LinearResponseCondEntropy

end Papers.arxiv_2511_06003

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil S. Mande, Swagato Sanyal, Viktor
   Zamaraev, "Complexity of learning matchings and half graphs via edge queries",
   arXiv:2507.03151 (v2), https://arxiv.org/abs/2507.03151. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.DiscreteAdversary
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2507_03151.SearchSubroutines

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sorting Equivalences, Column-Permuted Half Graphs, and Zero-Certificate Bounds

This module formalizes Sections 4.1 and 4.2, Theorem 1.2, and Appendix B Lemma B.1 of Mande,
Sanyal, and Zamaraev (`arXiv:2507.03151v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_03151.thresholdSortingOracle`,
  `Papers.arxiv_2507_03151.thresholdSortingFamily`,
  `Papers.arxiv_2507_03151.lem_sorting_thr_equiv_colpermuted`: equivalence between threshold
  sorting $\mathcal{T}_n$ and learning column-permuted half graphs $\mathcal{C}_n$.
- `Papers.arxiv_2507_03151.bipartiteSortingOracle`,
  `Papers.arxiv_2507_03151.bipartiteSortingFamily`,
  `Papers.arxiv_2507_03151.lem_bip_sorting_thr_equiv_permuted`: equivalence between perfectly
  interleaved bipartite sorting $\mathcal{B}_n$ and learning general half graphs $\mathcal{H}_n$.
- `Papers.arxiv_2507_03151.lem_adversary`: unweighted Ambainis quantum adversary lower bound on
  Boolean domains.
- `Papers.arxiv_2507_03151.thm_col_permuted_half_graphs`: tight $\Theta(n \log n)$ deterministic
  and randomized complexity and $\Omega(n), O(n \log n)$ quantum complexity for $\mathcal{C}_n$.
- `Papers.arxiv_2507_03151.lem_inductive_proof`: $O(n)$-sized $0$-certificate uniquely
  determining any half graph $M \in \mathcal{H}_n$.

## Source correspondence

Anchored to `main-journal.tex` (`arXiv:2507.03151v2`):

- Section 4.1.1 (`\label{lem:sorting-thr-equiv-colpermuted}`, lines 483–508):
  `thresholdSortingOracle`, `thresholdSortingFamily`, `lem_sorting_thr_equiv_colpermuted`.
- Section 4.1.2 (`\label{lem:bip-sorting-thr-equiv-permuted}`, lines 511–542):
  `interleavedEvenList`, `interleavedOddList`, `bipartiteSortingOracle`, `bipartiteSortingFamily`,
  `lem_bip_sorting_thr_equiv_permuted`.
- Section 4.2 (`\label{lem:adversary}`, lines 554–563): `lem_adversary`.
- Section 1.1 & Section 4.2 (`\label{thm-col-permuted-half-graphs}`, lines 236–253, 564–577):
  `detGraphComplexity_colPermHalfGraphFamily_le`, `thm_col_permuted_half_graphs`.
- Appendix B (`\label{lem: inductive proof}`, lines 759–805): `lem_inductive_proof`.
-/

public section

open scoped Asymptotics

namespace Papers.arxiv_2507_03151

/-! ### Section 4.1.1: Sorting with Threshold Queries -/

/-- Threshold comparison oracle on a permutation `X` of `Fin n`, answering `i ≤ X j` for
query `(i, j)`. -/
def thresholdSortingOracle {n : ℕ} (X : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p ↦ decide (p.1 ≤ X p.2)

theorem thresholdSortingOracle_def {n : ℕ} (X : Equiv.Perm (Fin n)) :
    thresholdSortingOracle X = fun p ↦ decide (p.1 ≤ X p.2) := by rfl

@[simp, grind =]
theorem thresholdSortingOracle_apply {n : ℕ} (X : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    thresholdSortingOracle X p = decide (p.1 ≤ X p.2) := by rfl

/-- Distinct permutations induce distinct threshold comparison oracles. -/
theorem thresholdSortingOracle_injective (n : ℕ) :
    Function.Injective (thresholdSortingOracle (n := n)) := by
  intro X₁ X₂ h
  ext j
  have h1 : thresholdSortingOracle X₂ (X₁ j, j) = true := by
    rw [← h]; simp [thresholdSortingOracle_apply]
  have h2 : thresholdSortingOracle X₁ (X₂ j, j) = true := by
    rw [h]; simp [thresholdSortingOracle_apply]
  simp only [thresholdSortingOracle_apply, decide_eq_true_eq] at h1 h2
  exact le_antisymm h1 h2

/-- Family $\mathcal{T}_n$ of threshold comparison oracles of permutations of `Fin n`. -/
def thresholdSortingFamily (n : ℕ) : Set (Fin n × Fin n → Bool) :=
  Set.range (thresholdSortingOracle (n := n))

theorem thresholdSortingFamily_def (n : ℕ) :
    thresholdSortingFamily n = Set.range (thresholdSortingOracle (n := n)) := by rfl

@[simp, grind =]
theorem mem_thresholdSortingFamily_iff {n : ℕ} {x : Fin n × Fin n → Bool} :
    x ∈ thresholdSortingFamily n ↔ ∃ X : Equiv.Perm (Fin n), thresholdSortingOracle X = x := by
  rfl

/-- Canonical equivalence between permutations of `Fin n` and `thresholdSortingFamily n`. -/
noncomputable def thresholdSortingEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ thresholdSortingFamily n :=
  Equiv.ofInjective (thresholdSortingOracle (n := n)) (thresholdSortingOracle_injective n)

/-- Deterministic threshold sorting complexity $\mathsf{D}^t(\mathcal{T}_n)$. -/
noncomputable def detThresholdSortingComplexity (n : ℕ) : ℕ :=
  detComplexity (thresholdSortingFamily n) id

theorem detThresholdSortingComplexity_def (n : ℕ) :
    detThresholdSortingComplexity n = detComplexity (thresholdSortingFamily n) id := by rfl

/-- Bounded-error ($1/3$) randomized threshold sorting complexity $\mathsf{R}^t(\mathcal{T}_n)$. -/
noncomputable def randThresholdSortingComplexity (n : ℕ) : ℕ :=
  randComplexity (thresholdSortingFamily n) id

theorem randThresholdSortingComplexity_def (n : ℕ) :
    randThresholdSortingComplexity n = randComplexity (thresholdSortingFamily n) id := by rfl

/-- Bounded-error ($1/3$) quantum threshold sorting complexity $\mathsf{Q}^t(\mathcal{T}_n)$. -/
noncomputable def quantumThresholdSortingComplexity (n : ℕ) : ℕ :=
  quantumComplexity (thresholdSortingFamily n) id

theorem quantumThresholdSortingComplexity_def (n : ℕ) :
    quantumThresholdSortingComplexity n = quantumComplexity (thresholdSortingFamily n) id := by
  rfl

/-- Recovering the oracle in `thresholdSortingFamily n` has the same deterministic complexity as
recovering the underlying permutation `X : Equiv.Perm (Fin n)`. -/
theorem detThresholdSortingComplexity_eq_perm (n : ℕ) :
    detThresholdSortingComplexity n =
      detComplexity (thresholdSortingFamily n) (thresholdSortingEquiv n).symm :=
  detComplexity_congr (Equiv.refl _) (thresholdSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

/-- Recovering the oracle in `thresholdSortingFamily n` has the same randomized complexity as
recovering the underlying permutation `X : Equiv.Perm (Fin n)`. -/
theorem randThresholdSortingComplexity_eq_perm (n : ℕ) :
    randThresholdSortingComplexity n =
      randComplexity (thresholdSortingFamily n) (thresholdSortingEquiv n).symm :=
  randComplexity_congr (Equiv.refl _) (thresholdSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

/-- Recovering the oracle in `thresholdSortingFamily n` has the same quantum complexity as
recovering the underlying permutation `X : Equiv.Perm (Fin n)`. -/
theorem quantumThresholdSortingComplexity_eq_perm (n : ℕ) :
    quantumThresholdSortingComplexity n =
      quantumComplexity (thresholdSortingFamily n) (thresholdSortingEquiv n).symm :=
  quantumComplexity_congr (Equiv.refl _) (thresholdSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

private def revRowEquiv (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n :=
  Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))

private lemma revRowEquiv_self (n : ℕ) (p : Fin n × Fin n) :
    revRowEquiv n (revRowEquiv n p) = p := by
  rcases p with ⟨i, j⟩
  simp [revRowEquiv]

private lemma thresholdSortingOracle_comp_revRowEquiv {n : ℕ} (X : Equiv.Perm (Fin n)) :
    thresholdSortingOracle X ∘ revRowEquiv n = colPermHalfGraph (X.trans Fin.revPerm) := by
  funext ⟨i, j⟩
  simp only [Function.comp_apply, revRowEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, thresholdSortingOracle_apply, colPermHalfGraph_apply,
    Equiv.trans_apply]
  refine decide_eq_decide.mpr ?_
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.le_def, Fin.le_def, Fin.val_rev, Fin.val_rev]
  have hi := i.isLt
  have hX := (X j).isLt
  omega

private lemma colPermHalfGraph_comp_revRowEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    colPermHalfGraph π ∘ revRowEquiv n = thresholdSortingOracle (π.trans Fin.revPerm) := by
  funext ⟨i, j⟩
  simp only [Function.comp_apply, revRowEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, colPermHalfGraph_apply, thresholdSortingOracle_apply,
    Equiv.trans_apply]
  refine decide_eq_decide.mpr ?_
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.le_def, Fin.le_def, Fin.val_rev, Fin.val_rev]
  have hi := i.isLt
  have hπ := (π j).isLt
  omega

private lemma mem_thresholdSortingFamily_iff_comp {n : ℕ} (y : Fin n × Fin n → Bool) :
    y ∈ thresholdSortingFamily n ↔ y ∘ revRowEquiv n ∈ colPermHalfGraphFamily n := by
  constructor
  · rintro ⟨X, rfl⟩
    exact mem_colPermHalfGraphFamily_iff.mpr
      ⟨X.trans Fin.revPerm, (thresholdSortingOracle_comp_revRowEquiv X).symm⟩
  · intro hy
    rcases mem_colPermHalfGraphFamily_iff.mp hy with ⟨π, hπ⟩
    refine ⟨π.trans Fin.revPerm, ?_⟩
    rw [← colPermHalfGraph_comp_revRowEquiv, hπ]
    ext p
    simp [revRowEquiv_self]

private def colPermToThresholdEquiv (n : ℕ) :
    colPermHalfGraphFamily n ≃ thresholdSortingFamily n where
  toFun M := ⟨M.1 ∘ revRowEquiv n, (mem_thresholdSortingFamily_iff_comp _).mpr (by
    have hcomp : (M.1 ∘ revRowEquiv n) ∘ revRowEquiv n = M.1 := by
      ext p; simp [revRowEquiv_self]
    rw [hcomp]; exact M.2)⟩
  invFun y := ⟨y.1 ∘ revRowEquiv n, (mem_thresholdSortingFamily_iff_comp y.1).mp y.2⟩
  left_inv M := Subtype.ext (funext fun p ↦ by simp [revRowEquiv_self])
  right_inv y := Subtype.ext (funext fun p ↦ by simp [revRowEquiv_self])

/-- Equivalence of threshold sorting $\mathcal{T}_n$ and learning column-permuted half graphs
$\mathcal{C}_n$ in the deterministic, randomized, and quantum models, for every `n : ℕ`. -/
theorem lem_sorting_thr_equiv_colpermuted (n : ℕ) :
    detThresholdSortingComplexity n = detGraphComplexity (colPermHalfGraphFamily n) ∧
      randThresholdSortingComplexity n = randGraphComplexity (colPermHalfGraphFamily n) ∧
        quantumThresholdSortingComplexity n =
          quantumGraphComplexity (colPermHalfGraphFamily n) := by
  have hf : ∀ (y : Fin n × Fin n → Bool) (hy : y ∈ thresholdSortingFamily n),
      (id : thresholdSortingFamily n → thresholdSortingFamily n) ⟨y, hy⟩ =
        colPermToThresholdEquiv n (id ⟨y ∘ revRowEquiv n,
          (mem_thresholdSortingFamily_iff_comp y).mp hy⟩) := fun y hy ↦
    Subtype.ext (funext fun p ↦ by simp [colPermToThresholdEquiv, revRowEquiv_self])
  rw [detThresholdSortingComplexity_def, detGraphComplexity_def,
    randThresholdSortingComplexity_def, randGraphComplexity_def,
    quantumThresholdSortingComplexity_def, quantumGraphComplexity_def]
  refine ⟨?_, ?_, ?_⟩
  · symm
    exact detComplexity_congr (revRowEquiv n) (colPermToThresholdEquiv n)
      (colPermHalfGraphFamily n) (thresholdSortingFamily n) mem_thresholdSortingFamily_iff_comp
      id id hf
  · symm
    exact randComplexity_congr (revRowEquiv n) (colPermToThresholdEquiv n)
      (colPermHalfGraphFamily n) (thresholdSortingFamily n) mem_thresholdSortingFamily_iff_comp
      id id hf
  · symm
    exact quantumComplexity_congr (revRowEquiv n) (colPermToThresholdEquiv n)
      (colPermHalfGraphFamily n) (thresholdSortingFamily n) mem_thresholdSortingFamily_iff_comp
      id id hf

/-! ### Section 4.1.2: Perfectly Interleaved Bipartite Sorting -/

/-- Even-valued list `R'[i] = 2 * (R(i) + 1)` in $[2n]$ representing the left part of a perfectly
interleaved bipartite sorting instance. -/
def interleavedEvenList {n : ℕ} (R : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  2 * ((R i).val + 1)

theorem interleavedEvenList_def {n : ℕ} (R : Equiv.Perm (Fin n)) (i : Fin n) :
    interleavedEvenList R i = 2 * ((R i).val + 1) := by rfl

/-- Odd-valued list `B'[j] = 2 * (B(j) + 1) - 1` in $[2n]$ representing the right part of a
perfectly interleaved bipartite sorting instance. -/
def interleavedOddList {n : ℕ} (B : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  2 * ((B j).val + 1) - 1

theorem interleavedOddList_def {n : ℕ} (B : Equiv.Perm (Fin n)) (j : Fin n) :
    interleavedOddList B j = 2 * ((B j).val + 1) - 1 := by rfl

/-- Cross-list comparison oracle answering `B'[j] < R'[i]` for `(i, j)`. -/
def bipartiteSortingOracle {n : ℕ} (R B : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p ↦ decide (interleavedOddList B p.2 < interleavedEvenList R p.1)

theorem bipartiteSortingOracle_def {n : ℕ} (R B : Equiv.Perm (Fin n)) :
    bipartiteSortingOracle R B =
      fun p ↦ decide (interleavedOddList B p.2 < interleavedEvenList R p.1) := by rfl

@[simp, grind =]
theorem bipartiteSortingOracle_apply {n : ℕ} (R B : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    bipartiteSortingOracle R B p =
      decide (interleavedOddList B p.2 < interleavedEvenList R p.1) := by rfl

/-- `bipartiteSortingOracle R B` coincides identically with `halfGraphOfPerms R B`. -/
@[simp]
theorem bipartiteSortingOracle_eq_halfGraphOfPerms {n : ℕ} (R B : Equiv.Perm (Fin n)) :
    bipartiteSortingOracle R B = halfGraphOfPerms R B := by
  ext ⟨i, j⟩
  simp only [bipartiteSortingOracle_apply, interleavedOddList, interleavedEvenList,
    halfGraphOfPerms_apply]
  refine decide_eq_decide.mpr ?_
  rw [Fin.le_def]
  omega

/-- Distinct permutation pairs induce distinct bipartite sorting oracles. -/
theorem bipartiteSortingOracle_uncurry_injective (n : ℕ) :
    Function.Injective (Function.uncurry (bipartiteSortingOracle (n := n))) := by
  intro p₁ p₂ h
  apply halfGraphOfPerms_uncurry_injective n
  simpa [Function.uncurry] using h

/-- Family $\mathcal{B}_n$ of perfectly interleaved bipartite sorting instances. -/
def bipartiteSortingFamily (n : ℕ) : Set (Fin n × Fin n → Bool) :=
  Set.range (Function.uncurry (bipartiteSortingOracle (n := n)))

theorem bipartiteSortingFamily_def (n : ℕ) :
    bipartiteSortingFamily n = Set.range (Function.uncurry (bipartiteSortingOracle (n := n))) := by
  rfl

/-- `bipartiteSortingFamily n` equals `halfGraphFamily n` as a set of Boolean matrices. -/
@[simp]
theorem bipartiteSortingFamily_eq_halfGraphFamily (n : ℕ) :
    bipartiteSortingFamily n = halfGraphFamily n := by
  ext M
  rw [bipartiteSortingFamily_def, mem_halfGraphFamily_iff]
  simp [Function.uncurry, Prod.exists]

/-- Canonical equivalence between permutation pairs `(R, B)` and `bipartiteSortingFamily n`. -/
noncomputable def bipartiteSortingEquiv (n : ℕ) :
    (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃ bipartiteSortingFamily n :=
  Equiv.ofInjective (Function.uncurry (bipartiteSortingOracle (n := n)))
    (bipartiteSortingOracle_uncurry_injective n)

/-- Deterministic bipartite sorting complexity $\mathsf{D}^{>}(\mathcal{B}_n)$. -/
noncomputable def detBipartiteSortingComplexity (n : ℕ) : ℕ :=
  detComplexity (bipartiteSortingFamily n) id

theorem detBipartiteSortingComplexity_def (n : ℕ) :
    detBipartiteSortingComplexity n = detComplexity (bipartiteSortingFamily n) id := by rfl

/-- Bounded-error ($1/3$) randomized bipartite sorting complexity $\mathsf{R}^{>}(\mathcal{B}_n)$.
-/
noncomputable def randBipartiteSortingComplexity (n : ℕ) : ℕ :=
  randComplexity (bipartiteSortingFamily n) id

theorem randBipartiteSortingComplexity_def (n : ℕ) :
    randBipartiteSortingComplexity n = randComplexity (bipartiteSortingFamily n) id := by rfl

/-- Bounded-error ($1/3$) quantum bipartite sorting complexity $\mathsf{Q}^{>}(\mathcal{B}_n)$. -/
noncomputable def quantumBipartiteSortingComplexity (n : ℕ) : ℕ :=
  quantumComplexity (bipartiteSortingFamily n) id

theorem quantumBipartiteSortingComplexity_def (n : ℕ) :
    quantumBipartiteSortingComplexity n = quantumComplexity (bipartiteSortingFamily n) id := by rfl

/-- Recovering the oracle in `bipartiteSortingFamily n` has the same deterministic complexity as
recovering the underlying permutation pair `(R, B)`. -/
theorem detBipartiteSortingComplexity_eq_perms (n : ℕ) :
    detBipartiteSortingComplexity n =
      detComplexity (bipartiteSortingFamily n) (bipartiteSortingEquiv n).symm :=
  detComplexity_congr (Equiv.refl _) (bipartiteSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

/-- Recovering the oracle in `bipartiteSortingFamily n` has the same randomized complexity as
recovering the underlying permutation pair `(R, B)`. -/
theorem randBipartiteSortingComplexity_eq_perms (n : ℕ) :
    randBipartiteSortingComplexity n =
      randComplexity (bipartiteSortingFamily n) (bipartiteSortingEquiv n).symm :=
  randComplexity_congr (Equiv.refl _) (bipartiteSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

/-- Recovering the oracle in `bipartiteSortingFamily n` has the same quantum complexity as
recovering the underlying permutation pair `(R, B)`. -/
theorem quantumBipartiteSortingComplexity_eq_perms (n : ℕ) :
    quantumBipartiteSortingComplexity n =
      quantumComplexity (bipartiteSortingFamily n) (bipartiteSortingEquiv n).symm :=
  quantumComplexity_congr (Equiv.refl _) (bipartiteSortingEquiv n).symm _ _ (fun _ ↦ Iff.rfl) id _
    fun _ _ ↦ rfl

/-- Equivalence of perfectly interleaved bipartite sorting $\mathcal{B}_n$ and learning half
graphs $\mathcal{H}_n$ in the deterministic, randomized, and quantum models, for every `n : ℕ`. -/
theorem lem_bip_sorting_thr_equiv_permuted (n : ℕ) :
    detBipartiteSortingComplexity n = detGraphComplexity (halfGraphFamily n) ∧
      randBipartiteSortingComplexity n = randGraphComplexity (halfGraphFamily n) ∧
        quantumBipartiteSortingComplexity n = quantumGraphComplexity (halfGraphFamily n) := by
  let hEq := bipartiteSortingFamily_eq_halfGraphFamily n
  let eR : bipartiteSortingFamily n ≃ halfGraphFamily n :=
    { toFun := fun x ↦ ⟨x.1, hEq ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hEq.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hS : ∀ y : Fin n × Fin n → Bool,
      y ∈ halfGraphFamily n ↔ y ∘ Equiv.refl _ ∈ bipartiteSortingFamily n := fun y ↦ by
    rw [bipartiteSortingFamily_eq_halfGraphFamily]; rfl
  have hf : ∀ (y : Fin n × Fin n → Bool) (hy : y ∈ halfGraphFamily n),
      (id : halfGraphFamily n → halfGraphFamily n) ⟨y, hy⟩ =
        eR (id ⟨y ∘ Equiv.refl _, (hS y).mp hy⟩) := fun _ _ ↦ Subtype.ext rfl
  rw [detBipartiteSortingComplexity_def, detGraphComplexity_def,
    randBipartiteSortingComplexity_def, randGraphComplexity_def,
    quantumBipartiteSortingComplexity_def, quantumGraphComplexity_def]
  exact ⟨detComplexity_congr (Equiv.refl _) eR _ _ hS id id hf,
    randComplexity_congr (Equiv.refl _) eR _ _ hS id id hf,
    quantumComplexity_congr (Equiv.refl _) eR _ _ hS id id hf⟩

/-! ### Section 4.2: Unweighted Quantum Adversary Lower Bound -/

private lemma adversary_const_pos : 0 < (1 - 2 * Real.sqrt (2 / 9)) / 2 := by
  have hlt : 2 * Real.sqrt (2 / 9) < 1 := by
    have hsq : (2 * Real.sqrt (2 / 9)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (2 / 9)]
  linarith

/-- Unweighted bipartite Ambainis adversary lower bound for bounded-error ($1/3$) bit-oracle
quantum query complexity on `D ⊆ (Fin n → Bool)`. -/
theorem lem_adversary {n : ℕ} {R : Type*}
    (D : Set (Fin n → Bool)) (f : D → R)
    (X Y : Finset D) (hXY : ∀ x ∈ X, ∀ y ∈ Y, f x ≠ f y)
    (Rel : Finset (D × D)) (hRel_ne : Rel.Nonempty)
    (hRel_sub : ∀ p ∈ Rel, p.1 ∈ X ∧ p.2 ∈ Y)
    {m m' ℓ ℓ' : ℕ}
    (hm : ∀ x ∈ X, m ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card)
    (hm' : ∀ y ∈ Y, m' ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card)
    (hℓ_bd : ∀ x ∈ X, ∀ i : Fin n, (Y.filter fun y ↦ (x, y) ∈ Rel ∧ x.1 i ≠ y.1 i).card ≤ ℓ)
    (hℓ'_bd : ∀ y ∈ Y, ∀ i : Fin n, (X.filter fun x ↦ (x, y) ∈ Rel ∧ x.1 i ≠ y.1 i).card ≤ ℓ') :
    (1 - 2 * Real.sqrt (2 / 9)) / 2 * Real.sqrt ((m * m' : ℝ) / ((ℓ * ℓ' : ℕ) : ℝ)) ≤
      (quantumComplexity D f : ℝ) := by
  obtain ⟨⟨x₀, y₀⟩, hp⟩ := hRel_ne
  obtain ⟨hx₀, hy₀⟩ := hRel_sub (x₀, y₀) hp
  have _ : Nonempty R := ⟨f x₀⟩
  have hne : x₀.1 ≠ y₀.1 := fun heq ↦ hXY x₀ hx₀ y₀ hy₀ (congrArg f (Subtype.ext heq))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have _ : Nonempty (Fin n) := ⟨i₀⟩
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt
    ((Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hp, hi₀⟩⟩).trans_le
      (hℓ_bd x₀ hx₀ i₀))
  have hℓ' : 1 ≤ ℓ' := Nat.succ_le_of_lt
    ((Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hp, hi₀⟩⟩).trans_le
      (hℓ'_bd y₀ hy₀ i₀))
  have h1 := QuantumQuery.le_partialQueryComplexity_of_ambainisAdversary
    (θ := (1 / 3 : ℝ)) (by norm_num) (by norm_num) X Y hXY Rel ⟨(x₀, y₀), hp⟩ hRel_sub
    hℓ hℓ' hm hm' hℓ_bd hℓ'_bd
  have h2 : (QuantumQuery.partialQueryComplexity (1 / 3) D f : ℝ) ≤ (quantumComplexity D f : ℝ) :=
    Nat.cast_le.mpr (partialQueryComplexity_le_quantumComplexity D f)
  have hθ : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
  rw [hθ] at h1
  exact h1.trans h2

/-! ### Section 4.2 & Theorem 1.2: Bounds for Column-Permuted Half Graphs -/

private def seqDTree {I A O₁ O₂ : Type*} :
    QueryComplexity.DTree I A O₁ → (O₁ → QueryComplexity.DTree I A O₂) →
      QueryComplexity.DTree I A O₂
  | .leaf a, k => k a
  | .node i br, k => .node i fun b ↦ seqDTree (br b) k

@[simp]
private lemma eval_seqDTree {I A O₁ O₂ : Type*} (T : QueryComplexity.DTree I A O₁)
    (k : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (seqDTree T k).eval x = (k (T.eval x)).eval x := by
  induction T with
  | leaf a => rfl
  | node i br ih => simp [seqDTree, ih]

private lemma depth_seqDTree_le {I A O₁ O₂ : Type*} [Fintype A]
    (T : QueryComplexity.DTree I A O₁) (k : O₁ → QueryComplexity.DTree I A O₂)
    {B : ℕ} (hB : ∀ o, (k o).depth ≤ B) :
    (seqDTree T k).depth ≤ T.depth + B := by
  induction T with
  | leaf a =>
    simp only [seqDTree, QueryComplexity.DTree.depth_leaf, zero_add]
    exact hB a
  | node i br ih =>
    simp only [seqDTree, QueryComplexity.DTree.depth_node]
    have hsup : (Finset.univ.sup fun a ↦ (seqDTree (br a) k).depth) ≤
        (Finset.univ.sup fun a ↦ (br a).depth) + B :=
      Finset.sup_le fun a _ ↦ (ih a).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun b ↦ (br b).depth) (Finset.mem_univ a)) B)
    omega

private def binSearchCol {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ℕ → ℕ → ℕ → QueryComplexity.DTree (Fin n × Fin n) Bool (Fin n)
  | 0, lo, _ => .leaf ⟨min lo (n - 1), by omega⟩
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      .node (⟨min mid (n - 1), by omega⟩, j) fun b ↦
        if b then binSearchCol hn j fuel lo mid
        else binSearchCol hn j fuel (mid + 1) hi
    else
      .leaf ⟨min lo (n - 1), by omega⟩

private lemma depth_binSearchCol_le {n : ℕ} (hn : 0 < n) (j : Fin n) (fuel lo hi : ℕ) :
    (binSearchCol hn j fuel lo hi).depth ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchCol]
  | succ f ih =>
    dsimp only [binSearchCol]
    split_ifs
    · rw [QueryComplexity.DTree.depth_node]
      have hsup : (Finset.univ.sup fun b : Bool ↦
          (if b then binSearchCol hn j f lo ((lo + hi) / 2)
            else binSearchCol hn j f ((lo + hi) / 2 + 1) hi).depth) ≤ f := by
        refine Finset.sup_le fun b _ ↦ ?_
        cases b <;> simp [ih]
      omega
    · simp

private lemma eval_binSearchCol {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∀ fuel lo hi : ℕ, hi < n → lo ≤ (π j).val → (π j).val ≤ hi → hi - lo + 1 ≤ 2 ^ fuel →
      (binSearchCol hn j fuel lo hi).eval (colPermHalfGraph π) = π j := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hhi hlo hle hsz
    simp only [pow_zero] at hsz
    dsimp only [binSearchCol]
    rw [QueryComplexity.DTree.eval_leaf]
    exact Fin.ext (by dsimp only; omega)
  | succ f ih =>
    intro lo hi hhi hlo hle hsz
    dsimp only [binSearchCol]
    split_ifs with hlt
    · rw [QueryComplexity.DTree.eval_node, colPermHalfGraph_apply]
      have hpow : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      rw [pow_succ'] at hsz
      have hmid_lt : (lo + hi) / 2 < n := by omega
      have hmin : min ((lo + hi) / 2) (n - 1) = (lo + hi) / 2 := by omega
      simp only [Fin.le_def, hmin]
      split_ifs with hb
      · simp only [decide_eq_true_eq] at hb
        exact ih lo ((lo + hi) / 2) hmid_lt hlo hb (by omega)
      · simp only [decide_eq_true_eq, not_le] at hb
        exact ih ((lo + hi) / 2 + 1) hi hhi hb hle (by omega)
    · rw [QueryComplexity.DTree.eval_leaf]
      exact Fin.ext (by dsimp only; omega)

private def binSearchCols {n : ℕ} (hn : 0 < n) (fuel : ℕ) :
    (k : ℕ) → QueryComplexity.DTree (Fin n × Fin n) Bool (Fin k → Fin n)
  | 0 => .leaf Fin.elim0
  | k + 1 =>
    seqDTree (binSearchCols hn fuel k) fun v ↦
      seqDTree (binSearchCol hn ⟨min k (n - 1), by omega⟩ fuel 0 (n - 1)) fun a ↦
        .leaf (Fin.snoc (α := fun _ ↦ Fin n) v a)

private lemma depth_binSearchCols_le {n : ℕ} (hn : 0 < n) (fuel k : ℕ) :
    (binSearchCols hn fuel k).depth ≤ k * fuel := by
  induction k with
  | zero => simp [binSearchCols]
  | succ k ih =>
    dsimp only [binSearchCols]
    have h1 : ∀ v : Fin k → Fin n,
        (seqDTree (binSearchCol hn ⟨min k (n - 1), by omega⟩ fuel 0 (n - 1)) fun a ↦
          QueryComplexity.DTree.leaf (Fin.snoc (α := fun _ ↦ Fin n) v a)).depth ≤ fuel :=
      fun v ↦ (depth_seqDTree_le (B := 0)
        (binSearchCol hn ⟨min k (n - 1), by omega⟩ fuel 0 (n - 1))
        (fun a ↦ QueryComplexity.DTree.leaf (Fin.snoc (α := fun _ ↦ Fin n) v a))
        (fun _ ↦ by simp)).trans (by simpa using depth_binSearchCol_le hn _ fuel 0 (n - 1))
    have h2 := depth_seqDTree_le (binSearchCols hn fuel k) _ h1
    calc (seqDTree (binSearchCols hn fuel k) _).depth
        ≤ (binSearchCols hn fuel k).depth + fuel := h2
      _ ≤ k * fuel + fuel := Nat.add_le_add_right ih fuel
      _ = (k + 1) * fuel := by ring

private lemma eval_binSearchCols {n : ℕ} (hn : 0 < n) (fuel : ℕ) (hpow : n ≤ 2 ^ fuel)
    (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin k),
      (binSearchCols hn fuel k).eval (colPermHalfGraph π) i = π ⟨i.val, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk i
    dsimp only [binSearchCols]
    rw [eval_seqDTree, eval_seqDTree, QueryComplexity.DTree.eval_leaf]
    have hmin : (⟨min k (n - 1), by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hcol : (binSearchCol hn ⟨min k (n - 1), by omega⟩ fuel 0 (n - 1)).eval
        (colPermHalfGraph π) = π ⟨k, by omega⟩ := by
      rw [hmin]
      exact eval_binSearchCol hn π ⟨k, by omega⟩ fuel 0 (n - 1) (by omega) (Nat.zero_le _)
        (by have := (π ⟨k, by omega⟩).isLt; omega) (by omega)
    rw [hcol]
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      rw [Fin.snoc_castSucc]
      exact ih (by omega) j

private noncomputable def permVecToColHalfGraph {n : ℕ} (v : Fin n → Fin n) :
    colPermHalfGraphFamily n := by
  classical
  exact if hv : Function.Injective v then
    ⟨colPermHalfGraph (Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)),
      mem_colPermHalfGraphFamily_iff.mpr ⟨_, rfl⟩⟩
  else ⟨colPermHalfGraph (Equiv.refl (Fin n)), mem_colPermHalfGraphFamily_iff.mpr ⟨_, rfl⟩⟩

private lemma permVecToColHalfGraph_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permVecToColHalfGraph (fun j ↦ π j) =
      ⟨colPermHalfGraph π, mem_colPermHalfGraphFamily_iff.mpr ⟨π, rfl⟩⟩ := by
  classical
  have hinj : Function.Injective (fun j ↦ π j) := π.injective
  dsimp only [permVecToColHalfGraph]
  split_ifs
  ext p
  simp

/-- Deterministic edge-query upper bound `n * ⌈log₂ n⌉` for learning column-permuted half
graphs $\mathcal{C}_n$ by column-wise binary search. -/
theorem detGraphComplexity_colPermHalfGraphFamily_le (n : ℕ) :
    detGraphComplexity (colPermHalfGraphFamily n) ≤ n * Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (colPermHalfGraphFamily 0).Subsingleton := by
      intro M₁ h₁ M₂ h₂
      rcases mem_colPermHalfGraphFamily_iff.mp h₁ with ⟨π₁, rfl⟩
      rcases mem_colPermHalfGraphFamily_iff.mp h₂ with ⟨π₂, rfl⟩
      ext ⟨i, _⟩; exact Fin.elim0 i
    rw [detGraphComplexity_eq_zero_of_subsingleton (colPermHalfGraphFamily_nonempty 0) hsub]
    simp
  · let T : QueryComplexity.DTree (Fin n × Fin n) Bool (colPermHalfGraphFamily n) :=
      seqDTree (binSearchCols hn (Nat.clog 2 n) n) fun v ↦ .leaf (permVecToColHalfGraph v)
    have hT : ∀ x : colPermHalfGraphFamily n, T.eval x.1 = x := by
      rintro ⟨M, hM⟩
      rcases mem_colPermHalfGraphFamily_iff.mp hM with ⟨π, rfl⟩
      dsimp only [T]
      rw [eval_seqDTree, QueryComplexity.DTree.eval_leaf]
      have hvec : (binSearchCols hn (Nat.clog 2 n) n).eval (colPermHalfGraph π) = fun j ↦ π j := by
        ext j
        have he := eval_binSearchCols hn (Nat.clog 2 n) (Nat.le_pow_clog (by decide) n) π n le_rfl j
        exact congrArg Fin.val he
      rw [hvec, permVecToColHalfGraph_eq]
    have hdepth : T.depth ≤ n * Nat.clog 2 n := by
      simpa using (depth_seqDTree_le (binSearchCols hn (Nat.clog 2 n) n) _
        (fun _ ↦ by simp)).trans (Nat.add_le_add_right (depth_binSearchCols_le hn _ n) 0)
    rw [detGraphComplexity_def]
    exact (detComplexity_le_of_computes hT).trans hdepth

/-- Randomized edge-query upper bound `n * ⌈log₂ n⌉` for $\mathcal{C}_n$. -/
theorem randGraphComplexity_colPermHalfGraphFamily_le (n : ℕ) :
    randGraphComplexity (colPermHalfGraphFamily n) ≤ n * Nat.clog 2 n := by
  have _ : Nonempty (colPermHalfGraphFamily n) := (colPermHalfGraphFamily_nonempty n).to_subtype
  have hub := detGraphComplexity_colPermHalfGraphFamily_le n
  rw [randGraphComplexity_def]
  rw [detGraphComplexity_def] at hub
  exact (randComplexity_le_detComplexity _ _).trans hub

/-- Quantum edge-query upper bound `n * ⌈log₂ n⌉` for $\mathcal{C}_n$. -/
theorem quantumGraphComplexity_colPermHalfGraphFamily_le (n : ℕ) :
    quantumGraphComplexity (colPermHalfGraphFamily n) ≤ n * Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (colPermHalfGraphFamily 0).Subsingleton := by
      intro M₁ h₁ M₂ h₂
      rcases mem_colPermHalfGraphFamily_iff.mp h₁ with ⟨π₁, rfl⟩
      rcases mem_colPermHalfGraphFamily_iff.mp h₂ with ⟨π₂, rfl⟩
      ext ⟨i, _⟩; exact Fin.elim0 i
    rw [quantumGraphComplexity_eq_zero_of_subsingleton (colPermHalfGraphFamily_nonempty 0) hsub]
    simp
  · have _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    have _ : Nonempty (colPermHalfGraphFamily n) := (colPermHalfGraphFamily_nonempty n).to_subtype
    have hub := detGraphComplexity_colPermHalfGraphFamily_le n
    rw [quantumGraphComplexity_def]
    rw [detGraphComplexity_def] at hub
    exact (quantumComplexity_le_detComplexity _ _).trans hub

private lemma half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ n.factorial := by
  rcases lt_or_ge n 2 with hlt | hge
  · interval_cases n <;> simp
  · have hsub : Finset.Ico (n - n / 2 + 1) (n + 1) ⊆ Finset.Ico 1 (n + 1) := by
      intro x hx
      rw [Finset.mem_Ico] at hx ⊢
      omega
    have hcard : (Finset.Ico (n - n / 2 + 1) (n + 1)).card = n / 2 := by
      rw [Nat.card_Ico]
      omega
    have hle : (n / 2) ^ (n / 2) ≤ ∏ x ∈ Finset.Ico (n - n / 2 + 1) (n + 1), x := by
      calc (n / 2) ^ (n / 2)
          = ∏ _x ∈ Finset.Ico (n - n / 2 + 1) (n + 1), (n / 2) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ x ∈ Finset.Ico (n - n / 2 + 1) (n + 1), x := by
            refine Finset.prod_le_prod fun x hx ↦ ?_
            rw [Finset.mem_Ico] at hx
            omega
    have hprod_le : ∏ x ∈ Finset.Ico (n - n / 2 + 1) (n + 1), x ≤
        ∏ x ∈ Finset.Ico 1 (n + 1), x :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦ by
        rw [Finset.mem_Ico] at hx; exact hx.1
    exact hle.trans (hprod_le.trans_eq (Finset.prod_Ico_id_eq_factorial n))

private lemma one_sixth_mul_logb_le_logb_factorial {n : ℕ} (hn : 4 ≤ n) :
    (1 / 6 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow : (n / 2) ^ (n / 2) ≤ n.factorial := half_pow_half_le_factorial n
  have hpow_r : (((n / 2 : ℕ) : ℝ) ^ (n / 2)) ≤ (n.factorial : ℝ) := by exact_mod_cast hpow
  have hhalf_ge2 : (2 : ℕ) ≤ n / 2 := by omega
  have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by positivity
  have hlog_pow : ((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) ≤
      Real.logb 2 (n.factorial : ℝ) := by
    calc ((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ)
        = Real.logb 2 (((n / 2 : ℕ) : ℝ) ^ (n / 2)) := by rw [Real.logb_pow]
      _ ≤ Real.logb 2 (n.factorial : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos hhalf_pos _) hpow_r
  by_cases hn5 : n = 5
  · subst hn5
    have hpow5 : (5 : ℝ) ^ 5 ≤ ((5 / 2 : ℕ) : ℝ) ^ (6 * (5 / 2)) := by norm_num
    have hlog5 : 5 * Real.logb 2 5 ≤ 6 * ((5 / 2 : ℕ) : ℝ) * Real.logb 2 ((5 / 2 : ℕ) : ℝ) := by
      have h1 : Real.logb 2 ((5 : ℝ) ^ 5) ≤ Real.logb 2 (((5 / 2 : ℕ) : ℝ) ^ (6 * (5 / 2))) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow5
      rw [Real.logb_pow, Real.logb_pow] at h1
      push_cast at h1 ⊢
      linarith
    linarith
  · have hn_le_sq : n ≤ (n / 2) ^ 2 := by
      rcases eq_or_lt_of_le hn with rfl | hgt
      · norm_num
      · have hge6 : 6 ≤ n := by omega
        have hk : 3 ≤ n / 2 := by omega
        nlinarith [Nat.div_add_mod n 2, Nat.mod_lt n (by decide : 0 < 2)]
    have h3 : n ≤ 3 * (n / 2) := by omega
    have h3r : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have hlog_half : (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n / 2 : ℕ) : ℝ) := by
      have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (((n / 2 : ℕ) : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos (by exact_mod_cast hn_le_sq)
      rw [Real.logb_pow] at h1
      push_cast at h1
      linarith
    have hlog_n0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hmul : ((n : ℝ) / 3) * ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ≤
        ((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) :=
      mul_le_mul h3r hlog_half (by positivity) (by positivity)
    linarith

/-- Explicit deterministic lower bound $\frac{1}{6} n \log_2 n \le \mathsf{D}(\mathcal{C}_n)$
for $n \ge 4$. -/
theorem detGraphComplexity_colPermHalfGraphFamily_ge {n : ℕ} (hn : 4 ≤ n) :
    (1 / 6 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      (detGraphComplexity (colPermHalfGraphFamily n) : ℝ) := by
  classical
  have hcard : Fintype.card (colPermHalfGraphFamily n) = n.factorial := by
    rw [← Nat.card_eq_fintype_card, card_colPermHalfGraphFamily]
  have hlb := logb_card_le_detComplexity (D := colPermHalfGraphFamily n)
    (f := (id : colPermHalfGraphFamily n → colPermHalfGraphFamily n)) Function.surjective_id
  rw [hcard, ← detGraphComplexity_def] at hlb
  exact (one_sixth_mul_logb_le_logb_factorial hn).trans hlb

/-- Explicit randomized lower bound $\frac{1}{12} n \log_2 n \le \mathsf{R}(\mathcal{C}_n)$
for $n \ge 4$. -/
theorem randGraphComplexity_colPermHalfGraphFamily_ge {n : ℕ} (hn : 4 ≤ n) :
    (1 / 12 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      (randGraphComplexity (colPermHalfGraphFamily n) : ℝ) := by
  classical
  have hcard : Fintype.card (colPermHalfGraphFamily n) = n.factorial := by
    rw [← Nat.card_eq_fintype_card, card_colPermHalfGraphFamily]
  have hlb := half_logb_card_le_randComplexity (D := colPermHalfGraphFamily n)
    (f := (id : colPermHalfGraphFamily n → colPermHalfGraphFamily n)) Function.surjective_id
  rw [hcard, ← randGraphComplexity_def] at hlb
  have h1 := one_sixth_mul_logb_le_logb_factorial hn
  linarith

private def adjSwap {n : ℕ} (r : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩

private lemma sign_adjSwap {n : ℕ} (r : Fin (n - 1)) : (adjSwap r).sign = -1 := by
  apply Equiv.Perm.sign_swap
  intro h
  have := congrArg Fin.val h
  dsimp only at this
  omega

private lemma adjSwap_mul_self {n : ℕ} (r : Fin (n - 1)) :
    (adjSwap r).trans (adjSwap r) = Equiv.refl (Fin n) := by
  ext i
  simp [adjSwap]

private lemma adjSwap_injective (n : ℕ) : Function.Injective (adjSwap (n := n)) := by
  intro r₁ r₂ h
  have hval : Equiv.swap (⟨r₂.val, by omega⟩ : Fin n) ⟨r₂.val + 1, by omega⟩
      ⟨r₁.val, by omega⟩ = ⟨r₁.val + 1, by omega⟩ := by
    change adjSwap r₂ ⟨r₁.val, by omega⟩ = ⟨r₁.val + 1, by omega⟩
    rw [← h]; simp [adjSwap]
  by_cases h1 : (⟨r₁.val, by omega⟩ : Fin n) = ⟨r₂.val, by omega⟩
  · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
  · by_cases h2 : (⟨r₁.val, by omega⟩ : Fin n) = ⟨r₂.val + 1, by omega⟩
    · have hlt : Equiv.swap (⟨r₂.val, by omega⟩ : Fin n) ⟨r₂.val + 1, by omega⟩
          ⟨r₁.val, by omega⟩ = ⟨r₂.val, by omega⟩ := by
        rw [h2]; exact Equiv.swap_apply_right _ _
      rw [hlt] at hval
      have heq := congrArg (Fin.val : Fin n → ℕ) hval
      have heq2 := congrArg (Fin.val : Fin n → ℕ) h2
      dsimp only at heq heq2
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hval
      have heq := congrArg (Fin.val : Fin n → ℕ) hval
      dsimp only at heq
      omega

private lemma adjSwap_right_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) {r₁ r₂ : Fin (n - 1)}
    (h : π.trans (adjSwap r₁) = π.trans (adjSwap r₂)) : r₁ = r₂ := by
  apply adjSwap_injective n
  apply Equiv.ext
  intro i
  simpa using congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (π.symm i)) h

private lemma adjSwap_diff_row {n : ℕ} (r : Fin (n - 1)) (i k : Fin n)
    (hne : decide (k ≤ i) ≠ decide (adjSwap r k ≤ i)) : r.val = i.val := by
  simp only [ne_eq, decide_eq_decide, Fin.le_def, adjSwap] at hne
  by_cases h1 : k = ⟨r.val, by omega⟩
  · subst h1
    rw [Equiv.swap_apply_left] at hne
    dsimp only at hne
    by_cases hle : r.val ≤ i.val <;> simp_all <;> omega
  · by_cases h2 : k = ⟨r.val + 1, by omega⟩
    · subst h2
      rw [Equiv.swap_apply_right] at hne
      dsimp only at hne
      by_cases hle : r.val + 1 ≤ i.val <;> simp_all <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hne
      exact absurd Iff.rfl hne

private lemma comp_finProdFinEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin (n * n)) :
    (colPermHalfGraph π ∘ finProdFinEquiv.symm) d =
      decide (π (finProdFinEquiv.symm d).2 ≤ (finProdFinEquiv.symm d).1) := by
  simp [colPermHalfGraph_apply]

/-- Quantum $\Omega(n)$ lower bound for learning column-permuted half graphs $\mathcal{C}_n$
for $n \ge 2$, via `lem_adversary`. -/
theorem quantumGraphComplexity_colPermHalfGraphFamily_ge {n : ℕ} (hn : 2 ≤ n) :
    ((1 - 2 * Real.sqrt (2 / 9)) / 2) * ((n - 1 : ℕ) : ℝ) ≤
      (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ) := by
  classical
  let S₂ : Set (Fin (n * n) → Bool) := {y | y ∘ finProdFinEquiv ∈ colPermHalfGraphFamily n}
  let toS₂ (π : Equiv.Perm (Fin n)) : S₂ :=
    ⟨colPermHalfGraph π ∘ finProdFinEquiv.symm, by
      change (colPermHalfGraph π ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv ∈
        colPermHalfGraphFamily n
      have hcomp : (colPermHalfGraph π ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv =
          colPermHalfGraph π := by ext p; simp
      rw [hcomp]
      exact mem_colPermHalfGraphFamily_iff.mpr ⟨π, rfl⟩⟩
  have htoS₂_inj : Function.Injective toS₂ := by
    intro π₁ π₂ h
    apply colPermHalfGraph_injective n
    ext p
    have hval := congrFun (congrArg Subtype.val h) (finProdFinEquiv p)
    simpa [toS₂] using hval
  let eR : colPermHalfGraphFamily n ≃ S₂ :=
    { toFun := fun M ↦ ⟨M.1 ∘ finProdFinEquiv.symm, by
        change (M.1 ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv ∈ colPermHalfGraphFamily n
        have hcomp : (M.1 ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = M.1 := by ext p; simp
        rw [hcomp]; exact M.2⟩
      invFun := fun y ↦ ⟨y.1 ∘ finProdFinEquiv, y.2⟩
      left_inv := fun M ↦ Subtype.ext (funext fun p ↦ by simp)
      right_inv := fun y ↦ Subtype.ext (funext fun p ↦ by
        change (y.1 ∘ finProdFinEquiv) (finProdFinEquiv.symm p) = y.1 p
        exact congrArg y.1 (finProdFinEquiv.apply_symm_apply p)) }
  have hcongr : quantumGraphComplexity (colPermHalfGraphFamily n) = quantumComplexity S₂ id := by
    rw [quantumGraphComplexity_def]
    exact quantumComplexity_congr finProdFinEquiv eR (colPermHalfGraphFamily n) S₂
      (fun _ ↦ Iff.rfl) id id fun y hy ↦ Subtype.ext (funext fun p ↦ by
        change y p = (y ∘ finProdFinEquiv) (finProdFinEquiv.symm p)
        exact (congrArg y (finProdFinEquiv.apply_symm_apply p)).symm)
  rw [hcongr]
  let P₁ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ Equiv.Perm.sign π = 1
  let Pneg : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ Equiv.Perm.sign π = -1
  let X : Finset S₂ := P₁.image toS₂
  let Y : Finset S₂ := Pneg.image toS₂
  let Rel : Finset (S₂ × S₂) :=
    (P₁ ×ˢ (Finset.univ : Finset (Fin (n - 1)))).image
      fun p ↦ (toS₂ p.1, toS₂ (p.1.trans (adjSwap p.2)))
  have hsign_trans : ∀ (π : Equiv.Perm (Fin n)) (r : Fin (n - 1)),
      Equiv.Perm.sign (π.trans (adjSwap r)) = -Equiv.Perm.sign π := fun π r ↦ by
    change Equiv.Perm.sign (adjSwap r * π) = -Equiv.Perm.sign π
    rw [map_mul, sign_adjSwap, neg_one_mul]
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, (id x : S₂) ≠ id y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨π₁, hπ₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨π₂, hπ₂, rfl⟩
    have heq : π₁ = π₂ := htoS₂_inj hxy
    rw [heq] at hπ₁
    have hs1 : Equiv.Perm.sign π₂ = 1 := (Finset.mem_filter.mp hπ₁).2
    have hs2 : Equiv.Perm.sign π₂ = -1 := (Finset.mem_filter.mp hπ₂).2
    rw [hs1] at hs2
    exact absurd hs2 (by decide)
  have hRel_ne : Rel.Nonempty := by
    refine ⟨(toS₂ 1, toS₂ ((1 : Equiv.Perm (Fin n)).trans (adjSwap ⟨0, by omega⟩))), ?_⟩
    exact Finset.mem_image.mpr ⟨(1, ⟨0, by omega⟩),
      Finset.mem_product.mpr ⟨by simp [P₁], Finset.mem_univ _⟩, rfl⟩
  have hRel_sub : ∀ p ∈ Rel, p.1 ∈ X ∧ p.2 ∈ Y := by
    rintro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨π, r⟩, hpr, rfl⟩
    have hπ : π ∈ P₁ := (Finset.mem_product.mp hpr).1
    refine ⟨Finset.mem_image_of_mem toS₂ hπ, Finset.mem_image.mpr ⟨π.trans (adjSwap r),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
    rw [hsign_trans, (Finset.mem_filter.mp hπ).2]
  have hm : ∀ x ∈ X, n - 1 ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨π, hπ, rfl⟩
    have hcard_le : (Finset.univ : Finset (Fin (n - 1))).card ≤
        (Y.filter fun y ↦ (toS₂ π, y) ∈ Rel).card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ toS₂ (π.trans (adjSwap r)))
        (fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        (fun r₁ _ r₂ _ h ↦ adjSwap_right_cancel π (htoS₂_inj h))
      · refine Finset.mem_image.mpr ⟨π.trans (adjSwap r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hsign_trans, (Finset.mem_filter.mp hπ).2]
      · exact Finset.mem_image.mpr ⟨(π, r), Finset.mem_product.mpr ⟨hπ, Finset.mem_univ _⟩, rfl⟩
    simpa using hcard_le
  have hm' : ∀ y ∈ Y, n - 1 ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩
    have hcard_le : (Finset.univ : Finset (Fin (n - 1))).card ≤
        (X.filter fun x ↦ (x, toS₂ σ) ∈ Rel).card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ toS₂ (σ.trans (adjSwap r)))
        (fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        (fun r₁ _ r₂ _ h ↦ adjSwap_right_cancel σ (htoS₂_inj h))
      · refine Finset.mem_image.mpr ⟨σ.trans (adjSwap r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hsign_trans, (Finset.mem_filter.mp hσ).2, neg_neg]
      · have hs1 : σ.trans (adjSwap r) ∈ P₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hsign_trans, (Finset.mem_filter.mp hσ).2, neg_neg]
        have hback : (σ.trans (adjSwap r)).trans (adjSwap r) = σ := by
          rw [Equiv.trans_assoc, adjSwap_mul_self, Equiv.trans_refl]
        exact Finset.mem_image.mpr ⟨(σ.trans (adjSwap r), r),
          Finset.mem_product.mpr ⟨hs1, Finset.mem_univ _⟩, by simp [hback]⟩
    simpa using hcard_le
  have hℓ_bd : ∀ x ∈ X, ∀ d : Fin (n * n),
      (Y.filter fun y ↦ (x, y) ∈ Rel ∧ x.1 d ≠ y.1 d).card ≤ 1 := by
    intro x hx d
    rcases Finset.mem_image.mp hx with ⟨π, _, rfl⟩
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hrel₁, hdiff₁⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hrel₂, hdiff₂⟩
    rcases Finset.mem_image.mp hrel₁ with ⟨⟨π₁, r₁⟩, _, hp₁⟩
    rcases Finset.mem_image.mp hrel₂ with ⟨⟨π₂, r₂⟩, _, hp₂⟩
    have hπ₁ : π₁ = π := htoS₂_inj (Prod.mk.inj hp₁).1
    have hπ₂ : π₂ = π := htoS₂_inj (Prod.mk.inj hp₂).1
    have hy₁_eq : y₁ = toS₂ (π.trans (adjSwap r₁)) := hπ₁ ▸ (Prod.mk.inj hp₁).2.symm
    have hy₂_eq : y₂ = toS₂ (π.trans (adjSwap r₂)) := hπ₂ ▸ (Prod.mk.inj hp₂).2.symm
    rw [hy₁_eq] at hdiff₁
    rw [hy₂_eq] at hdiff₂
    change (colPermHalfGraph π ∘ finProdFinEquiv.symm) d ≠
      (colPermHalfGraph (π.trans (adjSwap r₁)) ∘ finProdFinEquiv.symm) d at hdiff₁
    change (colPermHalfGraph π ∘ finProdFinEquiv.symm) d ≠
      (colPermHalfGraph (π.trans (adjSwap r₂)) ∘ finProdFinEquiv.symm) d at hdiff₂
    rw [comp_finProdFinEquiv_symm_apply, comp_finProdFinEquiv_symm_apply] at hdiff₁ hdiff₂
    have hr1 := adjSwap_diff_row r₁ (finProdFinEquiv.symm d).1 (π (finProdFinEquiv.symm d).2) hdiff₁
    have hr2 := adjSwap_diff_row r₂ (finProdFinEquiv.symm d).1 (π (finProdFinEquiv.symm d).2) hdiff₂
    rw [hy₁_eq, hy₂_eq, Fin.ext (hr1.trans hr2.symm)]
  have hℓ'_bd : ∀ y ∈ Y, ∀ d : Fin (n * n),
      (X.filter fun x ↦ (x, y) ∈ Rel ∧ x.1 d ≠ y.1 d).card ≤ 1 := by
    intro y hy d
    rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩
    refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hrel₁, hdiff₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hrel₂, hdiff₂⟩
    rcases Finset.mem_image.mp hrel₁ with ⟨⟨π₁, r₁⟩, _, hp₁⟩
    rcases Finset.mem_image.mp hrel₂ with ⟨⟨π₂, r₂⟩, _, hp₂⟩
    have hπ₁ : π₁ = σ.trans (adjSwap r₁) := by
      have hσ₁ : π₁.trans (adjSwap r₁) = σ := htoS₂_inj (Prod.mk.inj hp₁).2
      rw [← hσ₁, Equiv.trans_assoc, adjSwap_mul_self, Equiv.trans_refl]
    have hπ₂ : π₂ = σ.trans (adjSwap r₂) := by
      have hσ₂ : π₂.trans (adjSwap r₂) = σ := htoS₂_inj (Prod.mk.inj hp₂).2
      rw [← hσ₂, Equiv.trans_assoc, adjSwap_mul_self, Equiv.trans_refl]
    have hx₁_eq : x₁ = toS₂ (σ.trans (adjSwap r₁)) := hπ₁ ▸ (Prod.mk.inj hp₁).1.symm
    have hx₂_eq : x₂ = toS₂ (σ.trans (adjSwap r₂)) := hπ₂ ▸ (Prod.mk.inj hp₂).1.symm
    rw [hx₁_eq] at hdiff₁
    rw [hx₂_eq] at hdiff₂
    change (colPermHalfGraph (σ.trans (adjSwap r₁)) ∘ finProdFinEquiv.symm) d ≠
      (colPermHalfGraph σ ∘ finProdFinEquiv.symm) d at hdiff₁
    change (colPermHalfGraph (σ.trans (adjSwap r₂)) ∘ finProdFinEquiv.symm) d ≠
      (colPermHalfGraph σ ∘ finProdFinEquiv.symm) d at hdiff₂
    rw [comp_finProdFinEquiv_symm_apply, comp_finProdFinEquiv_symm_apply] at hdiff₁ hdiff₂
    have hr1 :=
      adjSwap_diff_row r₁ (finProdFinEquiv.symm d).1 (σ (finProdFinEquiv.symm d).2) hdiff₁.symm
    have hr2 :=
      adjSwap_diff_row r₂ (finProdFinEquiv.symm d).1 (σ (finProdFinEquiv.symm d).2) hdiff₂.symm
    rw [hx₁_eq, hx₂_eq, Fin.ext (hr1.trans hr2.symm)]
  have hadv := lem_adversary S₂ (id : S₂ → S₂) X Y hXY Rel hRel_ne
    hRel_sub (m := n - 1) (m' := n - 1) (ℓ := 1) (ℓ' := 1) hm hm' hℓ_bd hℓ'_bd
  have hsqrt : Real.sqrt (((n - 1 : ℕ) * (n - 1 : ℕ) : ℝ) / ((1 * 1 : ℕ) : ℝ)) =
      ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, div_one, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  simpa [hsqrt] using hadv

private lemma clog_two_le_two_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hpow_r : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_lt
  have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hpow_r
  have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  linarith

private lemma isBigO_logb_of_le_mul_clog {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n * Nat.clog 2 n) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hub : (f n : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast hf n
  have hlog := clog_two_le_two_logb hn
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0)]
  calc (f n : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := hub
    _ ≤ (n : ℝ) * (2 * Real.logb 2 (n : ℝ)) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = 2 * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by ring

/-- Asymptotic characterization of learning column-permuted half graphs $\mathcal{C}_n$:
$\mathsf{D}(\mathcal{C}_n) = \Theta(n \log_2 n)$, $\mathsf{R}(\mathcal{C}_n) = \Theta(n \log_2 n)$,
and $\mathsf{Q}(\mathcal{C}_n) = \Omega(n), O(n \log_2 n)$. -/
theorem thm_col_permuted_half_graphs :
    ((fun n : ℕ ↦ (detGraphComplexity (colPermHalfGraphFamily n) : ℝ)) =Θ[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      ((fun n : ℕ ↦ (randGraphComplexity (colPermHalfGraphFamily n) : ℝ)) =Θ[Filter.atTop]
          fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
          fun n : ℕ ↦ (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ)) ∧
      ((fun n : ℕ ↦ (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ)) =O[Filter.atTop]
          fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hdet_Om : (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (detGraphComplexity (colPermHalfGraphFamily n) : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨6, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    have hlb := detGraphComplexity_colPermHalfGraphFamily_ge hn
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hrand_Om : (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (randGraphComplexity (colPermHalfGraphFamily n) : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨12, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    have hlb := randGraphComplexity_colPermHalfGraphFamily_ge hn
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hq_Om : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ)) := by
    let c : ℝ := (1 - 2 * Real.sqrt (2 / 9)) / 2
    have hc : 0 < c := adversary_const_pos
    refine Asymptotics.isBigO_iff.mpr ⟨2 / c, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hlb := quantumGraphComplexity_colPermHalfGraphFamily_ge hn
    have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    have hq_ge : (c / 2) * (n : ℝ) ≤ (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ) := by
      have h1 : (c / 2) * (n : ℝ) ≤ c * ((n - 1 : ℕ) : ℝ) := by nlinarith
      exact h1.trans hlb
    have hfinal : (n : ℝ) ≤ (2 / c) * (quantumGraphComplexity (colPermHalfGraphFamily n) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 2 / c)
      have hcancel : (2 / c) * ((c / 2) * (n : ℝ)) = (n : ℝ) := by field_simp [hc.ne']
      linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hfinal
  exact ⟨⟨isBigO_logb_of_le_mul_clog detGraphComplexity_colPermHalfGraphFamily_le, hdet_Om⟩,
    ⟨isBigO_logb_of_le_mul_clog randGraphComplexity_colPermHalfGraphFamily_le, hrand_Om⟩,
    hq_Om, isBigO_logb_of_le_mul_clog quantumGraphComplexity_colPermHalfGraphFamily_le⟩

/-- Concrete $n = 4$ non-vacuity check for column-permuted half graphs: all three query
complexities are strictly positive and at most $8$. -/
theorem colPermHalfGraph_four_nonvacuity :
    2 ≤ detGraphComplexity (colPermHalfGraphFamily 4) ∧
      detGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 ∧
      1 ≤ randGraphComplexity (colPermHalfGraphFamily 4) ∧
      randGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 ∧
      1 ≤ quantumGraphComplexity (colPermHalfGraphFamily 4) ∧
      quantumGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 := by
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hclog4 : 4 * Nat.clog 2 4 = 8 := by decide
  have hdet_ub : detGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 :=
    hclog4 ▸ detGraphComplexity_colPermHalfGraphFamily_le 4
  have hrand_ub : randGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 :=
    hclog4 ▸ randGraphComplexity_colPermHalfGraphFamily_le 4
  have hq_ub : quantumGraphComplexity (colPermHalfGraphFamily 4) ≤ 8 :=
    hclog4 ▸ quantumGraphComplexity_colPermHalfGraphFamily_le 4
  have hdet_lb : 2 ≤ detGraphComplexity (colPermHalfGraphFamily 4) := by
    have h := detGraphComplexity_colPermHalfGraphFamily_ge (n := 4) le_rfl
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hlog4] at h
    have hgt : (1 : ℝ) < (detGraphComplexity (colPermHalfGraphFamily 4) : ℝ) := by linarith
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hgt)
  have hrand_lb : 1 ≤ randGraphComplexity (colPermHalfGraphFamily 4) := by
    have h := randGraphComplexity_colPermHalfGraphFamily_ge (n := 4) le_rfl
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hlog4] at h
    have hgt : (0 : ℝ) < (randGraphComplexity (colPermHalfGraphFamily 4) : ℝ) := by linarith
    exact Nat.pos_of_ne_zero fun hz ↦ by rw [hz, Nat.cast_zero] at hgt; exact lt_irrefl 0 hgt
  have hq_lb : 1 ≤ quantumGraphComplexity (colPermHalfGraphFamily 4) := by
    have h := quantumGraphComplexity_colPermHalfGraphFamily_ge (n := 4) (by decide)
    have hpos : (0 : ℝ) < ((1 - 2 * Real.sqrt (2 / 9)) / 2) * ((4 - 1 : ℕ) : ℝ) :=
      mul_pos adversary_const_pos (by norm_num)
    have hgt : (0 : ℝ) < (quantumGraphComplexity (colPermHalfGraphFamily 4) : ℝ) := hpos.trans_le h
    exact Nat.pos_of_ne_zero fun hz ↦ by rw [hz, Nat.cast_zero] at hgt; exact lt_irrefl 0 hgt
  exact ⟨hdet_lb, hdet_ub, hrand_lb, hrand_ub, hq_lb, hq_ub⟩

/-! ### Appendix B Lemma B.1: Small Zero-Certificate for Half Graphs -/

private def diagZeroCert (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2.val = p.1.val + 1 ∨ p.2.val = p.1.val + 2

private lemma diagZeroCert_card_le (n : ℕ) : (diagZeroCert n).card ≤ 2 * n := by
  let S₁ := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val = p.1.val + 1
  let S₂ := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val = p.1.val + 2
  have hsub : diagZeroCert n ⊆ S₁ ∪ S₂ := fun p hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with h | h
    · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h1 : S₁.card ≤ n := by
    have hinj : Set.InjOn Prod.fst (↑S₁ : Set (Fin n × Fin n)) := by
      intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      exact Prod.ext hpq (Fin.ext (by omega))
    simpa using Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj
  have h2 : S₂.card ≤ n := by
    have hinj : Set.InjOn Prod.fst (↑S₂ : Set (Fin n × Fin n)) := by
      intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      exact Prod.ext hpq (Fin.ext (by omega))
    simpa using Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj
  calc (diagZeroCert n).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ n + n := Nat.add_le_add h1 h2
    _ = 2 * n := by omega

private lemma lowerTriAdj_diagZeroCert_false {n : ℕ} {p : Fin n × Fin n}
    (hp : p ∈ diagZeroCert n) : lowerTriAdj n p = false := by
  have hp' := (Finset.mem_filter.mp hp).2
  simp only [lowerTriAdj_apply, decide_eq_false_iff_not, Fin.le_def]
  omega

private lemma halfGraphOfPerms_eq_lowerTriAdj_of_diagZeroCert {n : ℕ} (hn : 0 < n)
    (σ_R σ_C : Equiv.Perm (Fin n))
    (hzero : ∀ p ∈ diagZeroCert n, halfGraphOfPerms σ_R σ_C p = false) :
    σ_R = Equiv.refl (Fin n) ∧ σ_C = Equiv.refl (Fin n) := by
  have hrel : ∀ i j : Fin n, j.val = i.val + 1 ∨ j.val = i.val + 2 →
      (σ_R i).val < (σ_C j).val := by
    intro i j hij
    have hz := hzero (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    simp only [halfGraphOfPerms_apply, decide_eq_false_iff_not, Fin.le_def] at hz
    omega
  have h_inv_ge : ∀ (k : ℕ) (hk : k ≤ n),
      (∀ (m : ℕ) (hm : m < k), (σ_R ⟨m, by omega⟩).val = m) →
      ∀ i : Fin n, k ≤ i.val → k ≤ (σ_R i).val := by
    intro k hk hprev i hi
    by_contra hlt
    have hm := hprev (σ_R i).val (by omega)
    have hfin : (⟨(σ_R i).val, by omega⟩ : Fin n) = σ_R i := Fin.ext rfl
    have heq := σ_R.injective (hfin.symm.trans (Fin.ext hm.symm))
    have hv := congrArg (Fin.val : Fin n → ℕ) heq
    dsimp only at hv
    omega
  have hstep : ∀ (s : ℕ) (hs : s < n),
      (∀ (m : ℕ) (hm : m ≤ s), (σ_C ⟨m, by omega⟩).val = m) ∧
        (∀ (m : ℕ) (hm : m < s), (σ_R ⟨m, by omega⟩).val = m) := by
    intro s
    induction s with
    | zero =>
      intro hs
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ by omega⟩
      have hm0 : m = 0 := by omega
      subst hm0
      let j := σ_C.symm ⟨0, hs⟩
      have hj_val : (σ_C j).val = 0 := by simp [j]
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hs⟩ := Fin.ext hj0
        simpa [← hj_eq] using hj_val
      · have hlt := hrel ⟨j.val - 1, by omega⟩ j (Or.inl (by dsimp only; omega))
        omega
    | succ s ih =>
      intro hs
      obtain ⟨hC_prev, hR_prev⟩ := ih (by omega)
      have hCs : (σ_C ⟨s + 1, hs⟩).val = s + 1 := by
        let j := σ_C.symm ⟨s + 1, hs⟩
        have hj_val : (σ_C j).val = s + 1 := by simp [j]
        have hj_ge : s + 1 ≤ j.val := by
          by_contra hlt
          have hCm := hC_prev j.val (by omega)
          have hj_eq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
          rw [hj_eq, hj_val] at hCm
          omega
        by_contra hne
        have hj_gt : s + 2 ≤ j.val := by
          have : j.val ≠ s + 1 := fun heq ↦
            hne (by have hj_eq : j = ⟨s + 1, hs⟩ := Fin.ext heq; simpa [hj_eq] using hj_val)
          omega
        let i₁ : Fin n := ⟨j.val - 2, by omega⟩
        let i₂ : Fin n := ⟨j.val - 1, by omega⟩
        have hi_ne : i₁ ≠ i₂ := fun h ↦ by
          have := congrArg (Fin.val : Fin n → ℕ) h; dsimp only [i₁, i₂] at this; omega
        have hi₁_ge : s ≤ (σ_R i₁).val :=
          h_inv_ge s (by omega) hR_prev i₁ (by dsimp only [i₁]; omega)
        have hi₂_ge : s ≤ (σ_R i₂).val :=
          h_inv_ge s (by omega) hR_prev i₂ (by dsimp only [i₂]; omega)
        have hi₁_lt : (σ_R i₁).val < s + 1 :=
          hj_val ▸ hrel i₁ j (Or.inr (by dsimp only [i₁]; omega))
        have hi₂_lt : (σ_R i₂).val < s + 1 :=
          hj_val ▸ hrel i₂ j (Or.inl (by dsimp only [i₂]; omega))
        exact hi_ne (σ_R.injective (Fin.ext (by omega)))
      have hRs : (σ_R ⟨s, by omega⟩).val = s := by
        have hlt : (σ_R ⟨s, by omega⟩).val < (σ_C ⟨s + 1, hs⟩).val :=
          hrel ⟨s, by omega⟩ ⟨s + 1, hs⟩ (Or.inl rfl)
        rw [hCs] at hlt
        have hge : s ≤ (σ_R ⟨s, by omega⟩).val :=
          h_inv_ge s (by omega) hR_prev ⟨s, by omega⟩ le_rfl
        omega
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · rcases eq_or_lt_of_le hm with rfl | hlt
        · exact hCs
        · exact hC_prev m (by omega)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
        · exact hRs
        · exact hR_prev m hlt
  obtain ⟨hC_all, hR_lt⟩ := hstep (n - 1) (by omega)
  refine ⟨Equiv.ext fun i ↦ Fin.ext ?_, Equiv.ext fun j ↦ Fin.ext ?_⟩
  · simp only [Equiv.refl_apply]
    by_cases hi : i.val < n - 1
    · exact hR_lt i.val hi
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
      have hge := h_inv_ge (n - 1) (by omega) hR_lt ⟨n - 1, by omega⟩ le_rfl
      have hlt := (σ_R ⟨n - 1, by omega⟩).isLt
      dsimp only
      omega
  · have := hC_all j.val (by omega)
    simpa using this

/-- Every half graph $M \in \mathcal{H}_n$ admits a subset $S$ of at most $2n$ of its $0$-entries
that uniquely identifies $M$ within $\mathcal{H}_n$. -/
theorem lem_inductive_proof {n : ℕ} (hn : 0 < n) {M : BipartiteAdj n} (hM : M ∈ halfGraphFamily n) :
    ∃ S : Finset (Fin n × Fin n), S.card ≤ 2 * n ∧ (∀ p ∈ S, M p = false) ∧
      ∀ M' ∈ halfGraphFamily n, (∀ p ∈ S, M' p = false) → M' = M := by
  rcases mem_halfGraphFamily_iff.mp hM with ⟨π_R, π_C, rfl⟩
  let f : Fin n × Fin n → Fin n × Fin n := Equiv.prodCongr π_R.symm π_C.symm
  refine ⟨(diagZeroCert n).image f, (Finset.card_image_le).trans (diagZeroCert_card_le n),
    fun p hp ↦ ?_, fun M' hM' hz ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hfalse := lowerTriAdj_diagZeroCert_false hq
    simpa [f, halfGraphOfPerms_apply] using hfalse
  · rcases mem_halfGraphFamily_iff.mp hM' with ⟨σ_R, σ_C, rfl⟩
    have hzero : ∀ q ∈ diagZeroCert n,
        halfGraphOfPerms (π_R.symm.trans σ_R) (π_C.symm.trans σ_C) q = false := fun q hq ↦ by
      have hmem : f q ∈ (diagZeroCert n).image f := Finset.mem_image_of_mem f hq
      have hfq := hz (f q) hmem
      rw [halfGraphOfPerms_apply] at hfq ⊢
      exact hfq
    obtain ⟨hR, hC⟩ :=
      halfGraphOfPerms_eq_lowerTriAdj_of_diagZeroCert hn (π_R.symm.trans σ_R) (π_C.symm.trans σ_C)
        hzero
    ext ⟨i, j⟩
    have hRi : σ_R i = π_R i := by
      have := congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ (π_R i)) hR
      simpa using this
    have hCj : σ_C j = π_C j := by
      have := congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ (π_C j)) hC
      simpa using this
    simp [hRi, hCj]

end Papers.arxiv_2507_03151

end

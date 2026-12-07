module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_22784.Partitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allelic Type Matrices, Induced Locus Partitions, and Single-Event Proximity Jumps

This module bridges the individual-based allelic type matrix representation
$A = (A_{i, K})_{1 \le i \le N,\, 1 \le K \le L}$ of a monomorphic $N$-population, $L$-locus
metapopulation to the multi-locus allelic partition configuration space $\mathcal{P}_N^{\otimes L}$
formalized in `Partitions.lean`:

1. **Single-locus and multi-locus allelic type maps**:
   `allelicPartitionOfTypes` maps any single-locus allele vector $a : \mathrm{Fin}\,N \to \alpha$
   to its kernel partition in $\mathcal{P}_N$ (`sameBlock` iff $a_i = a_j$), and
   `locusPartitionsOfTypes` maps an $N \times L$ allelic type matrix
   $A : \mathrm{Fin}\,N \to \mathrm{Fin}\,L \to \alpha$ to $\mathcal{P}_N^{\otimes L}$, recovering
   the pairwise genetic proximity formula
   $P^L_{ij}(A) = \frac{1}{L}\sum_{K=1}^L \mathbf{1}_{\{A_{i, K} = A_{j, K}\}}$
   (`empiricalProximity_locusPartitionsOfTypes`).
2. **Mutation and migration compatibility**:
   infinite-allele mutation at $(i, K)$ to a fresh allele maps the induced locus partition to
   `isolatePartition`, and migration from $i$ to $j$ at locus $K$ (replacing $A_{j, K}$ by
   $A_{i, K}$) maps the induced locus partition to `migratePartition`.
3. **Single-event $\pm 1/L$ genetic proximity jumps**:
   exact $\pm 1/L$ step formulas for `empiricalProximity` after single-locus mutation and migration
   events, both on multi-locus partition configurations and on allelic type matrices.

## Main declarations

* `Papers.«arxiv-2503.22784».allelicPartitionOfTypes`,
  `Papers.«arxiv-2503.22784».sameBlock_allelicPartitionOfTypes_iff`,
  `Papers.«arxiv-2503.22784».allelicPartitionOfTypes_part`,
  `Papers.«arxiv-2503.22784».allelicPartitionOfTypes_update_fresh`,
  `Papers.«arxiv-2503.22784».allelicPartitionOfTypes_update_migrate`.
* `Papers.«arxiv-2503.22784».locusPartitionsOfTypes`,
  `Papers.«arxiv-2503.22784».empiricalProximity_locusPartitionsOfTypes`,
  `Papers.«arxiv-2503.22784».mutateTypeMatrix`,
  `Papers.«arxiv-2503.22784».migrateTypeMatrix`,
  `Papers.«arxiv-2503.22784».locusPartitionsOfTypes_mutateTypeMatrix`,
  `Papers.«arxiv-2503.22784».locusPartitionsOfTypes_migrateTypeMatrix`.
* `Papers.«arxiv-2503.22784».empiricalProximity_update`,
  `Papers.«arxiv-2503.22784».empiricalProximity_update_isolatePartition`,
  `Papers.«arxiv-2503.22784».empiricalProximity_update_migratePartition`,
  `Papers.«arxiv-2503.22784».empiricalProximity_mutateTypeMatrix`,
  `Papers.«arxiv-2503.22784».empiricalProximity_migrateTypeMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section 2 (`\label{chap:model}`, lines 368–409): allelic type matrix $A = (A_{i, K})$,
    `\eqref{eq:def_genprox}` (`empiricalProximity_locusPartitionsOfTypes`), single-locus mutation
    and migration updates (`mutateTypeMatrix`, `migrateTypeMatrix`), and single-event $\pm 1/L$
    genetic proximity changes (`empiricalProximity_update_isolatePartition`,
    `empiricalProximity_update_migratePartition`, `empiricalProximity_mutateTypeMatrix`,
    `empiricalProximity_migrateTypeMatrix`).
  - Supporting Information Section 1.1 (`\label{chap:master_eq_part}`, lines 1448–1469):
    induced allelic partition $\Pi^K_t \in \mathcal{P}_N$ (`allelicPartitionOfTypes`,
    `locusPartitionsOfTypes`) and equivalence with `\eqref{eq:DefProxGen}`.
-/

public section

namespace Papers.arxiv_2503_22784

/-! ### 1. Single-Locus Allelic Type Assignments and Induced Partitions -/

section SingleLocusTypes

/-- Allelic partition $\pi \in \mathcal{P}_N$ induced by a single-locus allelic type assignment
$a : \mathrm{Fin}\,N \to \alpha$, grouping populations that carry the same allele. -/
noncomputable def allelicPartitionOfTypes {α : Type*} {N : ℕ} (a : Fin N → α) :
    AllelicPartition N :=
  @Finpartition.ofSetoid (Fin N) _ _ (Setoid.ker a)
    (fun x y ↦ Classical.propDecidable (a x = a y))

/-- Two populations share a block in `allelicPartitionOfTypes a` if and only if they carry the
same allelic type. -/
@[simp, grind =]
theorem sameBlock_allelicPartitionOfTypes_iff {α : Type*} {N : ℕ} (a : Fin N → α)
    (i j : Fin N) :
    sameBlock (allelicPartitionOfTypes a) i j ↔ a i = a j := by
  rw [← mem_part_iff_sameBlock, allelicPartitionOfTypes,
    @Finpartition.mem_part_ofSetoid_iff_rel (Fin N) _ j _ (Setoid.ker a)
      (fun x y ↦ Classical.propDecidable (a x = a y)) i]
  exact eq_comm

/-- Definitional expansion of `allelicPartitionOfTypes` as the kernel finpartition of $a$. -/
theorem allelicPartitionOfTypes_def {α : Type*} {N : ℕ} [DecidableEq α] (a : Fin N → α) :
    allelicPartitionOfTypes a = Finpartition.ofSetoid (Setoid.ker a) := by
  rw [allelicPartition_ext_iff]
  intro i j
  rw [sameBlock_allelicPartitionOfTypes_iff, ← mem_part_iff_sameBlock,
    Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-- Two single-locus allele assignments induce the same allelic partition if and only if they
induce the same pairwise allele-sharing relation. -/
theorem allelicPartitionOfTypes_eq_iff {α β : Type*} {N : ℕ} (a : Fin N → α) (b : Fin N → β) :
    allelicPartitionOfTypes a = allelicPartitionOfTypes b ↔
      ∀ i j : Fin N, (a i = a j ↔ b i = b j) := by
  simp only [allelicPartition_ext_iff, sameBlock_allelicPartitionOfTypes_iff]

/-- A monomorphic locus where all $N$ populations carry allele $c$ induces the indiscrete single
block partition $\top$. -/
@[simp]
theorem allelicPartitionOfTypes_const {α : Type*} {N : ℕ} (c : α) :
    allelicPartitionOfTypes (fun _ : Fin N ↦ c) = ⊤ := by
  rw [allelicPartition_ext_iff]
  intro i j
  simp

/-- When all $N$ populations carry pairwise distinct alleles, `allelicPartitionOfTypes a` equals
the discrete singleton partition $\bot$. -/
theorem allelicPartitionOfTypes_of_injective {α : Type*} {N : ℕ} {a : Fin N → α}
    (ha : Function.Injective a) :
    allelicPartitionOfTypes a = ⊥ := by
  rw [allelicPartition_ext_iff]
  intro i j
  simp [ha.eq_iff]

/-- Every allelic partition $\pi \in \mathcal{P}_N$ is realized as `allelicPartitionOfTypes` of its
own block assignment `π.part`. -/
@[simp]
theorem allelicPartitionOfTypes_part {N : ℕ} (π : AllelicPartition N) :
    allelicPartitionOfTypes π.part = π := by
  rw [allelicPartition_ext_iff]
  intro i j
  rw [sameBlock_allelicPartitionOfTypes_iff, ← sameBlock_iff]

/-- Mutating population $i$'s allele to any type $c$ absent from all other populations $j \ne i$
isolates $i$ into a singleton block via `isolatePartition`. -/
theorem allelicPartitionOfTypes_update_fresh_of_ne {α : Type*} {N : ℕ} (a : Fin N → α)
    (i : Fin N) {c : α} (hc : ∀ j : Fin N, j ≠ i → c ≠ a j) :
    allelicPartitionOfTypes (Function.update a i c) =
      isolatePartition (allelicPartitionOfTypes a) i := by
  rw [allelicPartition_ext_iff]
  intro u v
  rw [sameBlock_allelicPartitionOfTypes_iff, sameBlock_isolatePartition_iff,
    sameBlock_allelicPartitionOfTypes_iff]
  by_cases hui : u = i <;> by_cases hvi : v = i
  · subst hui hvi; simp
  · subst hui
    rw [Function.update_self, Function.update_of_ne hvi]
    exact ⟨fun h ↦ absurd h (hc v hvi),
      fun h ↦ by rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> contradiction⟩
  · subst hvi
    rw [Function.update_of_ne hui, Function.update_self]
    exact ⟨fun h ↦ absurd h.symm (hc u hui),
      fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨_, h2, _⟩ <;> contradiction⟩
  · rw [Function.update_of_ne hui, Function.update_of_ne hvi]
    simp [hui, hvi]

/-- Infinite-allele mutation at population $i$ (replacing $a_i$ by a fresh allele $c \ne a_j$ for
all $j$) maps `allelicPartitionOfTypes a` to `isolatePartition (allelicPartitionOfTypes a) i`. -/
theorem allelicPartitionOfTypes_update_fresh {α : Type*} {N : ℕ} (a : Fin N → α)
    (i : Fin N) {c : α} (hc : ∀ j : Fin N, c ≠ a j) :
    allelicPartitionOfTypes (Function.update a i c) =
      isolatePartition (allelicPartitionOfTypes a) i :=
  allelicPartitionOfTypes_update_fresh_of_ne a i fun j _ ↦ hc j

/-- Single-locus migration from population $i$ to population $j$ (replacing $a_j$ by $a_i$) maps
`allelicPartitionOfTypes a` to `migratePartition (allelicPartitionOfTypes a) i j`. -/
@[simp]
theorem allelicPartitionOfTypes_update_migrate {α : Type*} {N : ℕ} (a : Fin N → α)
    (i j : Fin N) :
    allelicPartitionOfTypes (Function.update a j (a i)) =
      migratePartition (allelicPartitionOfTypes a) i j := by
  rw [allelicPartition_ext_iff]
  intro u v
  rw [sameBlock_allelicPartitionOfTypes_iff, sameBlock_migratePartition_iff]
  have hpart : ∀ x y : Fin N,
      (allelicPartitionOfTypes a).part x = (allelicPartitionOfTypes a).part y ↔ a x = a y :=
    fun x y ↦ (sameBlock_iff _ x y).symm.trans (sameBlock_allelicPartitionOfTypes_iff a x y)
  by_cases huj : u = j <;> by_cases hvj : v = j <;> simp [huj, hvj, hpart]

end SingleLocusTypes

/-! ### 2. Multi-Locus Allelic Type Matrices and Genetic Proximities -/

section MultiLocusTypes

/-- Multi-locus partition configuration $(\Pi^1, \dots, \Pi^L) \in \mathcal{P}_N^{\otimes L}$
induced columnwise by an $N \times L$ allelic type matrix $A : \mathrm{Fin}\,N \to \mathrm{Fin}\,L
\to \alpha$. -/
noncomputable def locusPartitionsOfTypes {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) :
    LocusPartitions N L :=
  fun K ↦ allelicPartitionOfTypes (fun i ↦ A i K)

/-- Definitional expansion of `locusPartitionsOfTypes`. -/
theorem locusPartitionsOfTypes_def {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) :
    locusPartitionsOfTypes A = fun K ↦ allelicPartitionOfTypes (fun i ↦ A i K) := by
  rfl

/-- Evaluation of `locusPartitionsOfTypes A` at locus $K$. -/
@[simp, grind =]
theorem locusPartitionsOfTypes_apply {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (K : Fin L) :
    locusPartitionsOfTypes A K = allelicPartitionOfTypes (fun i ↦ A i K) := by
  rfl

/-- **Genetic proximity of an allelic type matrix**: `empiricalProximity` evaluated on
`locusPartitionsOfTypes A` equals the fraction of loci at which populations $i$ and $j$ carry
identical alleles, $\frac{1}{L}\sum_{K=1}^L \mathbf{1}_{\{A_{i, K} = A_{j, K}\}}$. -/
theorem empiricalProximity_locusPartitionsOfTypes {α : Type*} [DecidableEq α] {N L : ℕ}
    (A : Fin N → Fin L → α) (i j : Fin N) :
    empiricalProximity (locusPartitionsOfTypes A) i j =
      (L : ℝ)⁻¹ * ∑ K : Fin L, if A i K = A j K then (1 : ℝ) else 0 := by
  rw [empiricalProximity_def, div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp

/-- Single-event mutation on an $N \times L$ allelic type matrix $A$, replacing entry $(i, K)$ by
an allele $c$. -/
def mutateTypeMatrix {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i : Fin N) (K : Fin L)
    (c : α) : Fin N → Fin L → α :=
  Function.update A i (Function.update (A i) K c)

/-- Definitional expansion of `mutateTypeMatrix`. -/
theorem mutateTypeMatrix_def {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i : Fin N)
    (K : Fin L) (c : α) :
    mutateTypeMatrix A i K c = Function.update A i (Function.update (A i) K c) := by
  rfl

/-- Entrywise evaluation of `mutateTypeMatrix`. -/
@[simp, grind =]
theorem mutateTypeMatrix_apply {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i : Fin N)
    (K : Fin L) (c : α) (r : Fin N) (K' : Fin L) :
    mutateTypeMatrix A i K c r K' = if r = i ∧ K' = K then c else A r K' := by
  rw [mutateTypeMatrix_def]
  by_cases hr : r = i <;> by_cases hK : K' = K <;> simp [hr, hK]

/-- Single-event migration on an $N \times L$ allelic type matrix $A$ from donor population $i$ to
recipient population $j$ at locus $K$, replacing $A_{j, K}$ by $A_{i, K}$. -/
def migrateTypeMatrix {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i j : Fin N) (K : Fin L) :
    Fin N → Fin L → α :=
  Function.update A j (Function.update (A j) K (A i K))

/-- Definitional expansion of `migrateTypeMatrix`. -/
theorem migrateTypeMatrix_def {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i j : Fin N)
    (K : Fin L) :
    migrateTypeMatrix A i j K = Function.update A j (Function.update (A j) K (A i K)) := by
  rfl

/-- Entrywise evaluation of `migrateTypeMatrix`. -/
@[simp, grind =]
theorem migrateTypeMatrix_apply {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α) (i j : Fin N)
    (K : Fin L) (r : Fin N) (K' : Fin L) :
    migrateTypeMatrix A i j K r K' = if r = j ∧ K' = K then A i K else A r K' := by
  rw [migrateTypeMatrix_def]
  by_cases hr : r = j <;> by_cases hK : K' = K <;> simp [hr, hK]

/-- Mutating entry $(i, K)$ of $A$ to a fresh allele $c$ updates locus $K$ of
`locusPartitionsOfTypes A` via `isolatePartition` while leaving all other loci unchanged. -/
theorem locusPartitionsOfTypes_mutateTypeMatrix {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α)
    (i : Fin N) (K : Fin L) {c : α} (hc : ∀ r : Fin N, c ≠ A r K) :
    locusPartitionsOfTypes (mutateTypeMatrix A i K c) =
      Function.update (locusPartitionsOfTypes A) K
        (isolatePartition (locusPartitionsOfTypes A K) i) := by
  funext K'
  by_cases hK : K' = K
  · subst hK
    rw [locusPartitionsOfTypes_apply, Function.update_self, locusPartitionsOfTypes_apply,
      ← allelicPartitionOfTypes_update_fresh (fun r ↦ A r K') i hc]
    congr 1; funext r
    by_cases hr : r = i <;> simp [hr]
  · rw [locusPartitionsOfTypes_apply, Function.update_of_ne hK, locusPartitionsOfTypes_apply]
    congr 1; funext r
    simp [hK]

/-- Migrating from population $i$ to population $j$ at locus $K$ updates locus $K$ of
`locusPartitionsOfTypes A` via `migratePartition` while leaving all other loci unchanged. -/
@[simp]
theorem locusPartitionsOfTypes_migrateTypeMatrix {α : Type*} {N L : ℕ} (A : Fin N → Fin L → α)
    (i j : Fin N) (K : Fin L) :
    locusPartitionsOfTypes (migrateTypeMatrix A i j K) =
      Function.update (locusPartitionsOfTypes A) K
        (migratePartition (locusPartitionsOfTypes A K) i j) := by
  funext K'
  by_cases hK : K' = K
  · subst hK
    rw [locusPartitionsOfTypes_apply, Function.update_self, locusPartitionsOfTypes_apply,
      ← allelicPartitionOfTypes_update_migrate (fun r ↦ A r K') i j]
    congr 1; funext r
    by_cases hr : r = j <;> simp [hr]
  · rw [locusPartitionsOfTypes_apply, Function.update_of_ne hK, locusPartitionsOfTypes_apply]
    congr 1; funext r
    simp [hK]

end MultiLocusTypes

/-! ### 3. Single-Event $\pm 1/L$ Genetic Proximity Jump Formulas -/

section SingleEventJumps

/-- Exact change in `empiricalProximity` when locus $K$ of $\vec{\sigma}$ is updated to $\pi'$. -/
theorem empiricalProximity_update {N L : ℕ} (σ : LocusPartitions N L) (K : Fin L)
    (π' : AllelicPartition N) (i j : Fin N) :
    empiricalProximity (Function.update σ K π') i j =
      empiricalProximity σ i j +
        ((if sameBlock π' i j then (1 : ℝ) else 0) -
          (if sameBlock (σ K) i j then 1 else 0)) / L := by
  have hdiff : empiricalProximity (Function.update σ K π') i j - empiricalProximity σ i j =
      ((if sameBlock π' i j then (1 : ℝ) else 0) -
        (if sameBlock (σ K) i j then 1 else 0)) / L := by
    simp only [empiricalProximity_def, Finset.card_filter, Nat.cast_sum, ← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ K), Function.update_self,
      Finset.sum_eq_zero fun K' hK' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hK'), sub_self], add_zero]
    simp
  linarith

/-- **Single-event mutation proximity jump**: after a mutation event in population $i$ at locus $K$,
the genetic proximity between $i$ and any other population $j \ne i$ decreases by $1/L$ if $i$ and
$j$ shared an allele at locus $K$ prior to mutation, and remains unchanged otherwise. -/
theorem empiricalProximity_update_isolatePartition {N L : ℕ} (σ : LocusPartitions N L) (K : Fin L)
    {i j : Fin N} (hij : j ≠ i) :
    empiricalProximity (Function.update σ K (isolatePartition (σ K) i)) i j =
      if sameBlock (σ K) i j then empiricalProximity σ i j - 1 / (L : ℝ)
      else empiricalProximity σ i j := by
  rw [empiricalProximity_update]
  have hnot : ¬ sameBlock (isolatePartition (σ K) i) i j := by
    rw [sameBlock_isolatePartition_iff]
    rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
    · exact hij rfl
    · exact h1 rfl
  simp only [hnot, ↓reduceIte]
  by_cases hsame : sameBlock (σ K) i j
  · simp [hsame]; ring
  · simp [hsame]

/-- A mutation event in population $i$ at locus $K$ leaves the genetic proximity between any two
unaffected populations $u, v \ne i$ unchanged. -/
theorem empiricalProximity_update_isolatePartition_of_ne {N L : ℕ} (σ : LocusPartitions N L)
    (K : Fin L) {i u v : Fin N} (hu : u ≠ i) (hv : v ≠ i) :
    empiricalProximity (Function.update σ K (isolatePartition (σ K) i)) u v =
      empiricalProximity σ u v := by
  rw [empiricalProximity_update]
  have hiff : sameBlock (isolatePartition (σ K) i) u v ↔ sameBlock (σ K) u v := by
    rw [sameBlock_isolatePartition_iff]
    simp [hu, hv]
  simp [hiff]

/-- **Single-event migration proximity jump**: after a migration event from population $i$ to
population $j$ at locus $K$, the genetic proximity between $i$ and $j$ increases by $1/L$ if $i$
and $j$ carried different alleles at locus $K$ prior to migration, and remains unchanged if they
already shared the same allele. -/
theorem empiricalProximity_update_migratePartition {N L : ℕ} (σ : LocusPartitions N L) (K : Fin L)
    (i j : Fin N) :
    empiricalProximity (Function.update σ K (migratePartition (σ K) i j)) i j =
      if sameBlock (σ K) i j then empiricalProximity σ i j
      else empiricalProximity σ i j + 1 / (L : ℝ) := by
  rw [empiricalProximity_update]
  have hmerged : sameBlock (migratePartition (σ K) i j) i j := by
    rw [sameBlock_migratePartition_iff]
    simp
  simp only [hmerged, ↓reduceIte]
  by_cases hsame : sameBlock (σ K) i j <;> simp [hsame]

/-- **Matrix-level mutation proximity jump**: mutating entry $(i, K)$ of $A$ to a fresh allele $c$
decreases the genetic proximity between $i$ and $j \ne i$ by $1/L$ if $A_{i, K} = A_{j, K}$, and
leaves it unchanged if $A_{i, K} \ne A_{j, K}$. -/
theorem empiricalProximity_mutateTypeMatrix {α : Type*} [DecidableEq α] {N L : ℕ}
    (A : Fin N → Fin L → α) {i j : Fin N} (hij : j ≠ i) (K : Fin L)
    {c : α} (hc : ∀ r : Fin N, c ≠ A r K) :
    empiricalProximity (locusPartitionsOfTypes (mutateTypeMatrix A i K c)) i j =
      if A i K = A j K then empiricalProximity (locusPartitionsOfTypes A) i j - 1 / (L : ℝ)
      else empiricalProximity (locusPartitionsOfTypes A) i j := by
  rw [locusPartitionsOfTypes_mutateTypeMatrix A i K hc,
    empiricalProximity_update_isolatePartition _ K hij]
  simp [locusPartitionsOfTypes_apply, sameBlock_allelicPartitionOfTypes_iff]

/-- **Matrix-level migration proximity jump**: migrating from population $i$ to population $j$ at
locus $K$ increases the genetic proximity between $i$ and $j$ by $1/L$ if $A_{i, K} \ne A_{j, K}$,
and leaves it unchanged if $A_{i, K} = A_{j, K}$. -/
theorem empiricalProximity_migrateTypeMatrix {α : Type*} [DecidableEq α] {N L : ℕ}
    (A : Fin N → Fin L → α) (i j : Fin N) (K : Fin L) :
    empiricalProximity (locusPartitionsOfTypes (migrateTypeMatrix A i j K)) i j =
      if A i K = A j K then empiricalProximity (locusPartitionsOfTypes A) i j
      else empiricalProximity (locusPartitionsOfTypes A) i j + 1 / (L : ℝ) := by
  rw [locusPartitionsOfTypes_migrateTypeMatrix A i j K,
    empiricalProximity_update_migratePartition _ K i j]
  simp [locusPartitionsOfTypes_apply, sameBlock_allelicPartitionOfTypes_iff]

end SingleEventJumps

end Papers.arxiv_2503_22784

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Raulet, Dmitriy Morozov, Aydin
   Buluc, Katherine Yelick, "Distributed-Memory Parallel Algorithms for Fixed-Radius Near
   Neighbor Graph Construction", arXiv:2510.14147, https://arxiv.org/abs/2510.14147. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2510_14147.Defs
public import Papers.arxiv_2510_14147.VertexSplit

import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Systolic Distributed-Memory Near-Neighbor Graph Construction (Algorithm 4)

Formalization of Section 4.3 and Algorithm 4 (`alg:systolic`, `main.tex:347-374, 461-468`) of
`arXiv:2510.14147`, under standard Lean axioms.

## Main definitions

- `IsProcessorPartition`: distribution of a finite point set `P` into pairwise disjoint local
  chunks `P^(0), …, P^(N-1)` across `N` processors.
- `IsValidLocalTree`, `queryLocalTree`, `buildLocalTree`: `Option (RadiusTree X)` wrapper
  supporting possibly empty local point sets seamlessly via Algorithms 2 and 3.
- `ringPrev`, `ringNext`, `ringChunkIdx`, `ringState`: systolic ring pipeline shift dynamics.
- `systolicStepEdges`, `systolicLocalEdges`, `symClosure`: per-step, per-processor, and
  symmetrized global edge sets of Algorithm 4.

## Main results

- `ringState_eq_chunk`: inductive proof that after `step` shifts around the ring, processor `j`
  holds chunk `P^((step + j) mod N)`.
- `systolicFullRing_local_exact`, `systolicFullRing_global_exact`: running all `N` steps
  (`0..N-1`) computes each processor's exact directed local edge set
  `E^(j) = {(p, q) ∈ P^(j) × P : d(p, q) ≤ ε}` and the exact global `ε`-graph.
- `systolicHalfRing_pair_coverage`, `systolicHalfRing_global_exact`: running the symmetry-reduced
  half-ring schedule (`0..⌊N/2⌋`, `main.tex:361, 467`) and taking the symmetric closure across all
  processors computes the exact global `ε`-graph.
- `systolicHalfRing_odd_no_duplicate_offdiag`: for odd `N`, every unordered pair of distinct
  chunks is queried exactly once across the half-ring schedule.
- `systolicHalfRing_local_strict_subset_witness`: concrete `N = 3` witness illustrating why the
  half-ring schedule relies on cross-processor symmetrization rather than computing the full
  directed set `E^(j)` locally on every processor.
-/

public section

namespace Papers.arxiv_2510_14147

section ProcessorPartitionAndRing

variable {X : Type*}

/-- Distribution of a finite point set `P` across `N` processors (`main.tex:356, 462`): pairwise
disjoint local chunks `chunks j = P^(j)` whose union is `P`. -/
structure IsProcessorPartition (P : Finset X) {N : ℕ} (chunks : Fin N → Finset X) : Prop where
  /-- Each local chunk is a subset of `P`. -/
  subset : ∀ j, chunks j ⊆ P
  /-- Distinct processors initially hold disjoint subsets of `P`. -/
  disjoint : Pairwise fun j k ↦ Disjoint (chunks j) (chunks k)
  /-- Every point in `P` resides on some processor. -/
  cover : ∀ p ∈ P, ∃ j : Fin N, p ∈ chunks j

/-- Ring send destination `(j - 1 + N) mod N` (`main.tex:363, 467`). -/
def ringPrev (N : ℕ) (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + N - 1) % N, Nat.mod_lt _ hN⟩

/-- Ring receive source `(j + 1) mod N` (`main.tex:364, 467`). -/
def ringNext (N : ℕ) (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Chunk index `(step + j) mod N` held by processor `j` at round `step` (`main.tex:363, 368`). -/
def ringChunkIdx (N : ℕ) (hN : 0 < N) (step : ℕ) (j : Fin N) : Fin N :=
  ⟨(step + j.val) % N, Nat.mod_lt _ hN⟩

/-- Receiving from `ringNext` is the left inverse of sending to `ringPrev`. -/
theorem ringPrev_ringNext (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ringPrev N hN (ringNext N hN j) = j := by
  ext
  simp only [ringPrev, ringNext]
  by_cases hj : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hj]
    have h1 : j.val + 1 + N - 1 = j.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · have hlast : j.val + 1 = N := by omega
    rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Sending to `ringPrev` is the left inverse of receiving from `ringNext`. -/
theorem ringNext_ringPrev (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ringNext N hN (ringPrev N hN j) = j := by
  ext
  simp only [ringPrev, ringNext, Nat.mod_add_mod]
  have h1 : j.val + N - 1 + 1 = j.val + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Ring offset `(b + N - a) % N` routes chunk `b` to processor `a`. -/
theorem ringChunkIdx_sub_add {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ringChunkIdx N hN ((b.val + N - a.val) % N) a = b := by
  ext
  simp only [ringChunkIdx, Nat.mod_add_mod]
  have h1 : b.val + N - a.val + a.val = b.val + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

/-- Buffer state of the systolic ring pipeline after `step` rounds: at round `0`, processor `j`
holds its initial chunk `chunks j`; on each shift, processor `j` receives the buffer held by
`ringNext N hN j` in the previous round (`main.tex:363-364`). -/
def ringState {N : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X) : ℕ → Fin N → Finset X
  | 0, j => chunks j
  | step + 1, j => ringState hN chunks step (ringNext N hN j)

/-- Ring-pipeline routing invariant (`main.tex:363-364, 467`): at round `step`, processor `j` holds
exactly chunk `P^((step + j) mod N)`. -/
theorem ringState_eq_chunk {N : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X) :
    ∀ (step : ℕ) (j : Fin N), ringState hN chunks step j = chunks (ringChunkIdx N hN step j)
  | 0, j => by
    rw [ringState]
    congr 1
    ext
    simp [ringChunkIdx, Nat.mod_eq_of_lt j.isLt]
  | step + 1, j => by
    rw [ringState, ringState_eq_chunk hN chunks step (ringNext N hN j)]
    congr 1
    ext
    simp only [ringChunkIdx, ringNext, Nat.add_mod_mod]
    congr 1
    omega

/-- Every pair of processor indices `(a, b)` is covered in at least one direction within the
half-ring schedule `0..⌊N/2⌋` (`main.tex:361, 467`). -/
theorem systolicHalfRing_pair_coverage {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    (∃ step < N / 2 + 1, ringChunkIdx N hN step a = b) ∨
    (∃ step < N / 2 + 1, ringChunkIdx N hN step b = a) := by
  let d₁ : ℕ := (b.val + N - a.val) % N
  let d₂ : ℕ := (a.val + N - b.val) % N
  have hd₁ : ringChunkIdx N hN d₁ a = b := ringChunkIdx_sub_add hN a b
  have hd₂ : ringChunkIdx N hN d₂ b = a := ringChunkIdx_sub_add hN b a
  by_cases h1 : d₁ < N / 2 + 1
  · exact Or.inl ⟨d₁, h1, hd₁⟩
  · refine Or.inr ⟨d₂, ?_, hd₂⟩
    by_cases hab : a.val = b.val
    · have hd1z : d₁ = 0 := by simp [d₁, hab]
      omega
    · have hsum : d₁ + d₂ = N := by
        by_cases hlt : a.val < b.val
        · have h1' : b.val + N - a.val = (b.val - a.val) + N := by omega
          have hd1v : d₁ = b.val - a.val := by
            dsimp only [d₁]
            rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hd2v : d₂ = a.val + N - b.val := by
            dsimp only [d₂]
            rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have hgt : b.val < a.val := by omega
          have h2' : a.val + N - b.val = (a.val - b.val) + N := by omega
          have hd1v : d₁ = b.val + N - a.val := by
            dsimp only [d₁]
            rw [Nat.mod_eq_of_lt (by omega)]
          have hd2v : d₂ = a.val - b.val := by
            dsimp only [d₂]
            rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      omega

/-- For odd `N`, distinct chunks `a ≠ b` are never queried in both directions during the half-ring
schedule `0..⌊N/2⌋` (zero redundant cross-chunk queries). -/
theorem systolicHalfRing_odd_no_duplicate_offdiag {N : ℕ} (hN : 0 < N) (hodd : Odd N)
    {a b : Fin N} (hab : a ≠ b) :
    ¬ ((∃ step₁ < N / 2 + 1, ringChunkIdx N hN step₁ a = b) ∧
       (∃ step₂ < N / 2 + 1, ringChunkIdx N hN step₂ b = a)) := by
  rintro ⟨⟨s₁, hs₁, hEq₁⟩, ⟨s₂, hs₂, hEq₂⟩⟩
  have h1 : (s₁ + a.val) % N = b.val := congrArg Fin.val hEq₁
  have h2 : (s₂ + b.val) % N = a.val := congrArg Fin.val hEq₂
  have hs1pos : 0 < s₁ := by
    by_contra h0
    have hs1z : s₁ = 0 := by omega
    subst hs1z
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt] at h1
    exact hab (Fin.ext h1)
  have hs2pos : 0 < s₂ := by
    by_contra h0
    have hs2z : s₂ = 0 := by omega
    subst hs2z
    rw [Nat.zero_add, Nat.mod_eq_of_lt b.isLt] at h2
    exact hab (Fin.ext h2.symm)
  obtain ⟨k, hk⟩ := hodd
  have hsumMod : (s₁ + s₂ + a.val) % N = a.val % N := by
    have ha1 : (s₁ + s₂ + a.val) % N = (s₂ + (s₁ + a.val)) % N := by congr 1; omega
    rw [ha1, ← Nat.add_mod_mod, h1, h2, Nat.mod_eq_of_lt a.isLt]
  have hdiv : N ∣ s₁ + s₂ := by
    have hme : s₁ + s₂ + a.val ≡ 0 + a.val [MOD N] := by
      simpa [Nat.ModEq] using hsumMod
    exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' a.val hme)
  have hposSum : 0 < s₁ + s₂ := by omega
  have hle : N ≤ s₁ + s₂ := Nat.le_of_dvd hposSum hdiv
  omega

/-- Symmetric closure of an edge set `E ⊆ X × X`: `{(p, q) | (p, q) ∈ E ∨ (q, p) ∈ E}`. -/
def symClosure (E : Set (X × X)) : Set (X × X) :=
  {pq | pq ∈ E ∨ (pq.2, pq.1) ∈ E}

/-- Membership characterization for `symClosure`. -/
lemma mem_symClosure_iff {E : Set (X × X)} {p q : X} :
    (p, q) ∈ symClosure E ↔ (p, q) ∈ E ∨ (q, p) ∈ E :=
  Iff.rfl

end ProcessorPartitionAndRing

section SystolicAlgorithm

variable {X : Type*} [MetricSpace X]

/-- Optional local cover tree handling empty and nonempty point sets uniformly. -/
def IsValidLocalTree (t : Option (RadiusTree X)) (S : Finset X) : Prop :=
  (S = ∅ ∧ t = none) ∨ ∃ tree : RadiusTree X, t = some tree ∧ tree.IsValid S

/-- Querying an optional local cover tree via Algorithm 3 (`stackQuery`), returning `∅` for an
empty point set. -/
noncomputable def queryLocalTree (t : Option (RadiusTree X)) (q : X) (ε : ℝ) : Finset X :=
  match t with
  | none => ∅
  | some tree => stackQuery tree q ε

/-- Exactness of `queryLocalTree` on any valid optional local cover tree. -/
theorem queryLocalTree_eq_ballIn {t : Option (RadiusTree X)} {S : Finset X}
    (ht : IsValidLocalTree t S) (q : X) (ε : ℝ) :
    queryLocalTree t q ε = ballIn S q ε := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨tree, rfl, hvalid⟩
  · ext x
    simp [queryLocalTree, mem_ballIn_iff]
  · exact stackQuery_eq_ballIn hvalid q ε

/-- Canonical builder for a valid optional local cover tree on any finite point set `S` via
Algorithm 2 (`buildRadiusTree`). -/
noncomputable def buildLocalTree (S : Finset X) (ζ : ℕ) (hζ : 1 ≤ ζ) : Option (RadiusTree X) := by
  classical
  exact if hS : S.Nonempty then
    some (buildRadiusTree S hS.choose hS.choose_spec ζ hζ)
  else
    none

/-- `buildLocalTree` unconditionally produces a valid local cover tree for every finite set `S`. -/
theorem buildLocalTree_isValid (S : Finset X) (ζ : ℕ) (hζ : 1 ≤ ζ) :
    IsValidLocalTree (buildLocalTree S ζ hζ) S := by
  classical
  unfold buildLocalTree
  split_ifs with hS
  · exact Or.inr ⟨buildRadiusTree S hS.choose hS.choose_spec ζ hζ, rfl,
      buildRadiusTree_isValid S hS.choose hS.choose_spec ζ hζ⟩
  · exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hS, rfl⟩

/-- Edges discovered by processor `j` during round `step` of Algorithm 4 (`alg:systolic`,
`main.tex:368-370`): queries every `q` in the current ring buffer `ringState hN chunks step j`
against processor `j`'s local cover tree `trees j`. -/
def systolicStepEdges {N : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X)
    (trees : Fin N → Option (RadiusTree X)) (ε : ℝ) (j : Fin N) (step : ℕ) : Set (X × X) :=
  {pq | pq.2 ∈ ringState hN chunks step j ∧ pq.1 ∈ queryLocalTree (trees j) pq.2 ε}

/-- Edges discovered locally by processor `j` over rounds `0, 1, …, R - 1` of Algorithm 4. -/
def systolicLocalEdges {N : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X)
    (trees : Fin N → Option (RadiusTree X)) (ε : ℝ) (R : ℕ) (j : Fin N) : Set (X × X) :=
  ⋃ step ∈ Finset.range R, systolicStepEdges hN chunks trees ε j step

/-- Full-ring per-processor exactness (`main.tex:358, 467`): running all `N` rounds (`0..N-1`)
computes processor `j`'s exact directed local edge set
`E^(j) = {(p, q) ∈ P^(j) × P : d(p, q) ≤ ε}`. -/
theorem systolicFullRing_local_exact {P : Finset X} {N : ℕ} (hN : 0 < N)
    {chunks : Fin N → Finset X} (hPart : IsProcessorPartition P chunks)
    {trees : Fin N → Option (RadiusTree X)}
    (hTrees : ∀ j, IsValidLocalTree (trees j) (chunks j)) (ε : ℝ) (j : Fin N) :
    systolicLocalEdges hN chunks trees ε N j =
      {pq | pq.1 ∈ chunks j ∧ pq.2 ∈ P ∧ dist pq.1 pq.2 ≤ ε} := by
  ext ⟨p, q⟩
  simp only [systolicLocalEdges, Set.mem_iUnion, Finset.mem_range, systolicStepEdges,
    Set.mem_ofPred_eq, queryLocalTree_eq_ballIn (hTrees j), mem_ballIn_iff,
    ringState_eq_chunk hN chunks]
  constructor
  · rintro ⟨step, _, hqChunk, hpJ, hdpq⟩
    exact ⟨hpJ, hPart.subset _ hqChunk, by simpa [dist_comm] using hdpq⟩
  · rintro ⟨hpJ, hqP, hdpq⟩
    obtain ⟨k, hqk⟩ := hPart.cover q hqP
    let step : ℕ := (k.val + N - j.val) % N
    have hstepLt : step < N := Nat.mod_lt _ hN
    have hidx : ringChunkIdx N hN step j = k := ringChunkIdx_sub_add hN j k
    refine ⟨step, hstepLt, by rwa [hidx], hpJ, by simpa [dist_comm] using hdpq⟩

/-- Full-ring global exactness: taking the union of `systolicLocalEdges` across all processors
over `N` rounds recovers the exact `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem systolicFullRing_global_exact {P : Finset X} {N : ℕ} (hN : 0 < N)
    {chunks : Fin N → Finset X} (hPart : IsProcessorPartition P chunks)
    {trees : Fin N → Option (RadiusTree X)}
    (hTrees : ∀ j, IsValidLocalTree (trees j) (chunks j)) (ε : ℝ) :
    (⋃ j : Fin N, systolicLocalEdges hN chunks trees ε N j) = epsilonEdgeSet P ε := by
  ext ⟨p, q⟩
  simp only [Set.mem_iUnion, systolicFullRing_local_exact hN hPart hTrees ε, Set.mem_ofPred_eq,
    mem_epsilonEdgeSet_iff]
  constructor
  · rintro ⟨j, hpj, hqP, hdpq⟩
    exact ⟨hPart.subset j hpj, hqP, hdpq⟩
  · rintro ⟨hpP, hqP, hdpq⟩
    obtain ⟨j, hpj⟩ := hPart.cover p hpP
    exact ⟨j, hpj, hqP, hdpq⟩

/-- Half-ring global exactness (Algorithm 4, `alg:systolic`, `main.tex:361, 467`): running only
`⌊N / 2⌋ + 1` rounds (`i = 0..⌊N/2⌋`) and taking the symmetric closure of the edges discovered
across all `N` processors recovers the exact full `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem systolicHalfRing_global_exact {P : Finset X} {N : ℕ} (hN : 0 < N)
    {chunks : Fin N → Finset X} (hPart : IsProcessorPartition P chunks)
    {trees : Fin N → Option (RadiusTree X)}
    (hTrees : ∀ j, IsValidLocalTree (trees j) (chunks j)) (ε : ℝ) :
    symClosure (⋃ j : Fin N, systolicLocalEdges hN chunks trees ε (N / 2 + 1) j) =
      epsilonEdgeSet P ε := by
  ext ⟨p, q⟩
  simp only [mem_symClosure_iff, Set.mem_iUnion, systolicLocalEdges, Finset.mem_range,
    systolicStepEdges, Set.mem_ofPred_eq, queryLocalTree_eq_ballIn (hTrees _), mem_ballIn_iff,
    ringState_eq_chunk hN chunks, mem_epsilonEdgeSet_iff]
  constructor
  · rintro (⟨j, step, _, hqChunk, hpJ, hdpq⟩ | ⟨j, step, _, hpChunk, hqJ, hdqp⟩)
    · exact ⟨hPart.subset j hpJ, hPart.subset _ hqChunk, by simpa [dist_comm] using hdpq⟩
    · exact ⟨hPart.subset _ hpChunk, hPart.subset j hqJ, hdqp⟩
  · rintro ⟨hpP, hqP, hdpq⟩
    obtain ⟨a, hpa⟩ := hPart.cover p hpP
    obtain ⟨b, hqb⟩ := hPart.cover q hqP
    rcases systolicHalfRing_pair_coverage hN a b with ⟨step, hstep, hab⟩ | ⟨step, hstep, hba⟩
    · exact Or.inl ⟨a, step, hstep, by rwa [hab], hpa, by simpa [dist_comm] using hdpq⟩
    · exact Or.inr ⟨b, step, hstep, by rwa [hba], hqb, hdpq⟩

/-- Concrete `N = 3` witness showing that without symmetrization, the half-ring schedule
`i = 0..⌊N/2⌋` (`main.tex:361`) does not place every edge of `P^(0) × P` locally on processor `0`
(the pair `(0, 2) ∈ P^(0) × P^(2)` is discovered as `(2, 0)` on processor `2` at `step = 1`, not
on processor `0`). -/
theorem systolicHalfRing_local_strict_subset_witness :
    let P : Finset ℝ := {0, 1, 2}
    let chunks : Fin 3 → Finset ℝ := ![{0}, {1}, {2}]
    let trees : Fin 3 → Option (RadiusTree ℝ) := fun j ↦ buildLocalTree (chunks j) 1 le_rfl
    IsProcessorPartition P chunks ∧
    ((0 : ℝ), (2 : ℝ)) ∈ epsilonEdgeSet P 2 ∧
    ((0 : ℝ), (2 : ℝ)) ∉ systolicLocalEdges (by decide : 0 < 3) chunks trees 2 (3 / 2 + 1) 0 ∧
    ((2 : ℝ), (0 : ℝ)) ∈ systolicLocalEdges (by decide : 0 < 3) chunks trees 2 (3 / 2 + 1) 2 := by
  intro P chunks trees
  have hPart : IsProcessorPartition P chunks := {
    subset := by
      intro j
      fin_cases j <;> simp [P, chunks, Finset.subset_iff]
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chunks] at hij ⊢
    cover := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
      · exact ⟨2, by simp [chunks]⟩
  }
  have hTrees : ∀ j, IsValidLocalTree (trees j) (chunks j) :=
    fun j ↦ buildLocalTree_isValid (chunks j) 1 le_rfl
  refine ⟨hPart, ?_, ?_, ?_⟩
  · refine mem_epsilonEdgeSet_iff.mpr ⟨by simp [P], by simp [P], ?_⟩
    norm_num [Real.dist_eq]
  · simp only [systolicLocalEdges, Set.mem_iUnion, Finset.mem_range, systolicStepEdges,
      Set.mem_ofPred_eq, ringState_eq_chunk, not_exists, not_and]
    intro step hstep h2mem
    have hstepCase : step = 0 ∨ step = 1 := by omega
    rcases hstepCase with rfl | rfl
    · have hidx : ringChunkIdx 3 (by decide) 0 0 = 0 := by decide
      rw [hidx] at h2mem
      simp [chunks] at h2mem
    · have hidx : ringChunkIdx 3 (by decide) 1 0 = 1 := by decide
      rw [hidx] at h2mem
      simp [chunks] at h2mem
  · simp only [systolicLocalEdges, Set.mem_iUnion, Finset.mem_range, systolicStepEdges,
      Set.mem_ofPred_eq, ringState_eq_chunk, queryLocalTree_eq_ballIn (hTrees 2), mem_ballIn_iff]
    refine ⟨1, by omega, ?_, ?_, ?_⟩
    · have hidx : ringChunkIdx 3 (by decide) 1 2 = 0 := by decide
      rw [hidx]
      simp [chunks]
    · simp [chunks]
    · norm_num [Real.dist_eq]

end SystolicAlgorithm

attribute [nolint defsWithUnderscore]
  IsValidLocalTree queryLocalTree buildLocalTree ringPrev ringNext ringChunkIdx ringState
  systolicStepEdges systolicLocalEdges symClosure

end Papers.arxiv_2510_14147

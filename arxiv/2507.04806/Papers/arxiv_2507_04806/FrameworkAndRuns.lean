module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Hypergraph Upper-Bound Framework, Hamming Distance, and Run Decomposition

This module formalizes Definition II.1 ($s$-deletion-$t$-transposition correcting codes and code
redundancy), Subsection II.A (the hypergraph matching and fractional linear-programming upper-bound
framework of Equations (1)–(3)), the foundational run-length and Hamming-distance definitions and
lemmas from Section III (Lemma III.1 and Lemma III.3), and Lemma IV.1 (run-count change under
deletions and transpositions) of Zuo Ye and Gennian Ge, "On the Maximum Size of Codes Under the
Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Deletion-transposition codes, code redundancy, and the hypergraph matching / fractional
  weight upper-bound framework**:
  `IsDelTransCode`, `codeRedundancy`, `IsHypergraphMatching`, `hypergraphMatchingNumber`,
  `hypergraphMatchingNumber_eq_max_indicator`, `IsChannelCode`,
  `isHypergraphMatching_image_of_isChannelCode`, `card_code_le_hypergraphMatchingNumber`,
  `card_code_mem_indicatorSet`, `bddAbove_indicatorSet`, `sSup_mem_indicatorSet`,
  `card_code_le_sSup_indicator`, `eq_spherepacking1`, `sSup_indicator_eq_hypergraphMatchingNumber`,
  `card_code_le_sum_weights`, `card_code_le_sInf_weights`.
- **Hamming distance, run decomposition, run deletions, and basic ball-size identities**:
  `wordHammingDist`, `wordHammingDist_self`, `wordHammingDist_comm`,
  `wordHammingDist_eq_zero_iff`, `wordHammingDist_triangle`, `wordHammingDist_append_add`,
  `wordHammingDist_transpose0_eq_two`, `runs`, `runCount`, `delRun`, `length_delRun`,
  `delBall_one_eq_image_delRun`, `wordHammingDist_delRun_eq_sub`, `delRun_injective`,
  `card_delBall_one_eq_runCount`, `card_transBall_one_eq_runCount`,
  `runCount_le_of_mem_delBall_one`, `runCount_le_of_mem_delBall`,
  `runCount_le_add_two_of_mem_transSphere1`, `runCount_le_add_two_mul_of_mem_transBall`,
  `runCount_le_add_two_mul_of_mem_delTransBall`.

## Source correspondence

- Section II (lines 163–168):
  - Definition II.1 and code redundancy: `IsDelTransCode`, `codeRedundancy`.
- Subsection II.A (`\label{sec_framework}`, lines 169–200):
  - Equation (1) (`\label{eq_framework}`, lines 175–177): `IsHypergraphMatching`,
    `hypergraphMatchingNumber`, `hypergraphMatchingNumber_eq_max_indicator`.
  - Channel-code hypergraph matching bridge (line 180): `IsChannelCode`,
    `isHypergraphMatching_image_of_isChannelCode`, `card_code_le_hypergraphMatchingNumber`.
  - Equation (2) (`\label{eq_spherepacking1}`, lines 191–192): `card_code_mem_indicatorSet`,
    `bddAbove_indicatorSet`, `sSup_mem_indicatorSet`, `card_code_le_sSup_indicator`,
    `eq_spherepacking1`, `sSup_indicator_eq_hypergraphMatchingNumber`.
  - Equation (3) (`\label{eq_spherepacking2}`, lines 195–197): `card_code_le_sum_weights`,
    `card_code_le_sInf_weights`.
- Subsection III.B run foundations (lines 294–320):
  - Runs $r(\mathbf{x})$ and run deletions $\mathbf{x}^{(i)}$: `runs`, `runCount`, `delRun`,
    `delBall_one_eq_image_delRun`, `card_delBall_one_eq_runCount`.
  - Lemma III.1 (`\label{lem_Hammingdistance}`, line 304): `wordHammingDist_delRun_eq_sub`.
  - Lemma III.3 (`\label{lem_transpositionballsize}`, line 317): `card_transBall_one_eq_runCount`.
- Section IV (`\label{sec_bounddeltrans}`, line 594):
  - Lemma IV.1 (`\label{lem_runchange}`): `runCount_le_add_two_mul_of_mem_delTransBall`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Codes, Redundancy, and Subsection II.A Hypergraph / LP Framework -/

/-- Definition II.1: A code $\mathcal{C} \subseteq \Sigma_q^n$ is an
$s$-deletion-$t$-transposition correcting code if the error balls $\mathcal{B}_{s,t}(\mathbf{x})$
and $\mathcal{B}_{s,t}(\mathbf{y})$ are disjoint for all distinct $\mathbf{x}, \mathbf{y} \in
\mathcal{C}$. -/
def IsDelTransCode {α : Type*} [DecidableEq α] (s t : ℕ) (C : Finset (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delTransBall s t x) (delTransBall s t y)

/-- Definitional unfolding of `IsDelTransCode`. -/
theorem isDelTransCode_def {α : Type*} [DecidableEq α] (s t : ℕ) (C : Finset (List α)) :
    IsDelTransCode s t C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (delTransBall s t x) (delTransBall s t y) := Iff.rfl

/-- The redundancy $\log_2(q^n / |\mathcal{C}|)$ of a $q$-ary code $\mathcal{C} \subseteq
\Sigma_q^n$. -/
noncomputable def codeRedundancy (q n : ℕ) (C : Finset (List (Fin q))) : ℝ :=
  Real.logb 2 ((q : ℝ) ^ n / (C.card : ℝ))

/-- Definitional unfolding of `codeRedundancy`. -/
theorem codeRedundancy_def (q n : ℕ) (C : Finset (List (Fin q))) :
    codeRedundancy q n C = Real.logb 2 ((q : ℝ) ^ n / (C.card : ℝ)) := rfl

/-- A collection of hyperedges $\mathcal{M}$ is a hypergraph matching if any two distinct
hyperedges $E, E' \in \mathcal{M}$ are disjoint. -/
def IsHypergraphMatching {V : Type*} (M : Finset (Finset V)) : Prop :=
  ∀ E ∈ M, ∀ E' ∈ M, E ≠ E' → Disjoint E E'

/-- Definitional unfolding of `IsHypergraphMatching`. -/
theorem isHypergraphMatching_def {V : Type*} (M : Finset (Finset V)) :
    IsHypergraphMatching M ↔ ∀ E ∈ M, ∀ E' ∈ M, E ≠ E' → Disjoint E E' := Iff.rfl

instance {V : Type*} [DecidableEq V] (M : Finset (Finset V)) :
    Decidable (IsHypergraphMatching M) :=
  inferInstanceAs (Decidable (∀ E ∈ M, ∀ E' ∈ M, E ≠ E' → Disjoint E E'))

/-- The matching number $\nu(\mathcal{H})$ of a finite hypergraph with hyperedge set
$\mathcal{E}$: the maximum number of pairwise disjoint hyperedges in $\mathcal{M} \subseteq
\mathcal{E}$. -/
def hypergraphMatchingNumber {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : ℕ :=
  ((E.powerset.filter IsHypergraphMatching).image Finset.card).max'
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset E, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
      Finset.card_empty⟩⟩

/-- Equation (1) (`\label{eq_framework}`): a $\{0,1\}$-assignment $z : \mathrm{Finset}\ V \to
\mathbb{N}$ on $\mathcal{E}$ satisfies the vertex packing constraints $\sum_{e \in \mathcal{E}}
a_{v,e} z_e \le 1$ for all $v \in \bigcup_{e \in \mathcal{E}} e$ if and only if its support
$\mathcal{M} = \{e \in \mathcal{E} : z_e = 1\}$ is a hypergraph matching, with total weight
$\sum_{e \in \mathcal{E}} z_e = |\mathcal{M}| \le \nu(\mathcal{H})$. -/
theorem hypergraphMatchingNumber_eq_max_indicator {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) :
    (∃ z : Finset V → ℕ,
      (∀ e ∈ E, z e = 0 ∨ z e = 1) ∧
      (∀ v ∈ E.biUnion id, ∑ e ∈ E, (if v ∈ e then 1 else 0) * z e ≤ 1) ∧
      ∑ e ∈ E, z e = hypergraphMatchingNumber E) ∧
    (∀ z : Finset V → ℕ,
      (∀ e ∈ E, z e = 0 ∨ z e = 1) →
      (∀ v ∈ E.biUnion id, ∑ e ∈ E, (if v ∈ e then 1 else 0) * z e ≤ 1) →
      ∑ e ∈ E, z e ≤ hypergraphMatchingNumber E) := by
  constructor
  · have hmem : hypergraphMatchingNumber E ∈
        (E.powerset.filter IsHypergraphMatching).image Finset.card :=
      Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨M, hM, hcard⟩
    rcases Finset.mem_filter.mp hM with ⟨hME, hMmatch⟩
    have hsub : M ⊆ E := Finset.mem_powerset.mp hME
    refine ⟨fun e ↦ if e ∈ M then 1 else 0, ?_, ?_, ?_⟩
    · intro e _
      by_cases heM : e ∈ M <;> simp [heM]
    · intro v _
      have hsum : ∑ e ∈ E, (if v ∈ e then 1 else 0) * (if e ∈ M then 1 else 0) =
          #(M.filter (fun e ↦ v ∈ e)) := by
        rw [Finset.card_filter, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun e he ↦ ?_
          simp [he]
        · intro e _ heM
          simp [heM]
      rw [hsum]
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp hgt with ⟨e₁, he₁, e₂, he₂, hne⟩
      rcases Finset.mem_filter.mp he₁ with ⟨he₁M, hve₁⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂M, hve₂⟩
      exact Finset.disjoint_left.mp (hMmatch e₁ he₁M e₂ he₂M hne) hve₁ hve₂
    · rw [← hcard, Finset.card_eq_sum_ones, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        simp [he]
      · intro e _ heM
        simp [heM]
  · intro z hz01 hzpack
    let M := E.filter (fun e ↦ z e = 1)
    have hMmatch : IsHypergraphMatching M := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_filter.mp he₁ with ⟨he₁E, hz1⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂E, hz2⟩
      rw [Finset.disjoint_left]
      intro v hve₁ hve₂
      have hv : v ∈ E.biUnion id := Finset.mem_biUnion.mpr ⟨e₁, he₁E, hve₁⟩
      have hle := hzpack v hv
      have hpair : ({e₁, e₂} : Finset (Finset V)) ⊆ E := by
        intro e he
        rcases Finset.mem_insert.mp he with (rfl | he')
        · exact he₁E
        · rw [Finset.mem_singleton.mp he']
          exact he₂E
      have hsum2 : 2 ≤ ∑ e ∈ E, (if v ∈ e then 1 else 0) * z e := by
        calc
          2 = ∑ e ∈ ({e₁, e₂} : Finset (Finset V)), (if v ∈ e then 1 else 0) * z e := by
            rw [Finset.sum_pair hne]
            simp [hve₁, hve₂, hz1, hz2]
          _ ≤ ∑ e ∈ E, (if v ∈ e then 1 else 0) * z e :=
            Finset.sum_le_sum_of_subset hpair
      omega
    have hsum_eq : ∑ e ∈ E, z e = M.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases hz01 e he with (hz0 | hz1)
      · simp [hz0]
      · simp [hz1]
    rw [hsum_eq]
    apply Finset.le_max'
    refine Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨?_, hMmatch⟩, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ E)

/-- A code $\mathcal{C} \subseteq X$ is an error-correcting code for a channel with output balls
$B : X \to \mathrm{Finset}\ Y$ if the balls $B(x)$ and $B(x')$ are disjoint for all distinct
$x, x' \in \mathcal{C}$. -/
def IsChannelCode {X Y : Type*} (B : X → Finset Y) (C : Finset X) : Prop :=
  ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → Disjoint (B x) (B x')

/-- Definitional unfolding of `IsChannelCode`. -/
theorem isChannelCode_def {X Y : Type*} (B : X → Finset Y) (C : Finset X) :
    IsChannelCode B C ↔ ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → Disjoint (B x) (B x') := Iff.rfl

theorem isDelTransCode_iff_isChannelCode {α : Type*} [DecidableEq α]
    (s t : ℕ) (C : Finset (List α)) :
    IsDelTransCode s t C ↔ IsChannelCode (delTransBall s t) C := Iff.rfl

/-- Channel-code hypergraph matching bridge (`\label{sec_framework}`): if $\mathcal{C}$ is an
error-correcting code for the channel with error balls $B$, then $\{B(x) : x \in \mathcal{C}\}$ is
a hypergraph matching. -/
theorem isHypergraphMatching_image_of_isChannelCode {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (C : Finset X) (hC : IsChannelCode B C) :
    IsHypergraphMatching (C.image B) := by
  intro E hE E' hE' hne
  rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hE' with ⟨x', hx', rfl⟩
  exact hC x hx x' hx' (fun h ↦ hne (congrArg B h))

/-- Hypergraph-matching upper bound (`\label{sec_framework}`): if $\mathcal{C} \subseteq
\Sigma_{\mathrm{amb}}$ is an error-correcting code whose error balls $B(x)$ are nonempty for all
$x \in \mathcal{C}$, then $|\mathcal{C}| \le \nu(\mathcal{H}_B)$ where $\mathcal{H}_B$ has
hyperedges $\{B(x) : x \in \Sigma_{\mathrm{amb}}\}$. -/
theorem card_code_le_hypergraphMatchingNumber {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient C : Finset X)
    (hsub : C ⊆ ambient) (hC : IsChannelCode B C) (hnonempty : ∀ x ∈ C, (B x).Nonempty) :
    C.card ≤ hypergraphMatchingNumber (ambient.image B) := by
  have hInj : Set.InjOn B (C : Set X) := by
    intro x hx x' hx' hBB
    have hxC : x ∈ C := Finset.mem_coe.mp hx
    have hx'C : x' ∈ C := Finset.mem_coe.mp hx'
    by_contra hne
    rcases hnonempty x hxC with ⟨y, hy⟩
    exact Finset.disjoint_left.mp (hC x hxC x' hx'C hne) hy (hBB ▸ hy)
  have hcard : (C.image B).card = C.card := Finset.card_image_of_injOn hInj
  have hmem : (C.image B).card ∈
      ((ambient.image B).powerset.filter IsHypergraphMatching).image Finset.card := by
    refine Finset.mem_image.mpr ⟨C.image B, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_powerset.mpr (Finset.image_subset_image hsub)
    · exact isHypergraphMatching_image_of_isChannelCode B C hC
  rw [← hcard]
  exact Finset.le_max' _ _ hmem

/-- Feasibility of the code indicator vector in Equation (2) (`\label{eq_spherepacking1}`): for a
channel code $\mathcal{C} \subseteq \Sigma_{\mathrm{amb}}$, the indicator $u_x = \mathbf{1}_{x
\in \mathcal{C}}$ witnesses $|\mathcal{C}| \in S$. -/
theorem card_code_mem_indicatorSet {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient C : Finset X) (U : Finset Y)
    (hsub : C ⊆ ambient) (hC : IsChannelCode B C) :
    C.card ∈ {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x} := by
  classical
  refine ⟨fun x ↦ if x ∈ C then 1 else 0, ?_, ?_, ?_⟩
  · intro x _
    by_cases hx : x ∈ C <;> simp [hx]
  · intro y _
    have hsum :
        ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * (if x ∈ C then 1 else 0) =
          #(C.filter (fun x ↦ y ∈ B x)) := by
      rw [Finset.card_filter, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [hx]
      · intro x _ hxC
        simp [hxC]
    rw [hsum, Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁C, hy₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx₂C, hy₂⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hC x₁ hx₁C x₂ hx₂C hne) hy₁ hy₂
  · rw [Finset.card_eq_sum_ones, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [hx]
    · intro x _ hxC
      simp [hxC]

/-- Boundedness of the packing set in Equation (2) (`\label{eq_spherepacking1}`): every feasible
$\{0,1\}$-packing total is bounded above by `ambient.card`, so the set is bounded above. -/
theorem bddAbove_indicatorSet {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient : Finset X) (U : Finset Y) :
    BddAbove {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x} := by
  refine ⟨ambient.card, ?_⟩
  rintro k ⟨u, hu01, -, rfl⟩
  calc
    ∑ x ∈ ambient, u x ≤ ∑ _x ∈ ambient, 1 := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rcases hu01 x hx with (h0 | h1) <;> omega
    _ = ambient.card := by simp

/-- Attainment of the maximum in Equation (2) (`\label{eq_spherepacking1}`): the supremum of
feasible $\{0,1\}$-packing totals belongs to the feasible set. -/
theorem sSup_mem_indicatorSet {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient : Finset X) (U : Finset Y) :
    sSup {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x} ∈
      {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
        (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
        k = ∑ x ∈ ambient, u x} := by
  refine Nat.sSup_mem ⟨0, ⟨fun _ ↦ 0, ?_, ?_, ?_⟩⟩ (bddAbove_indicatorSet B ambient U)
  · intro x _
    left
    rfl
  · intro y _
    simp
  · simp

/-- Equation (2) (`\label{eq_spherepacking1}`): for any channel code $\mathcal{C} \subseteq
\Sigma_{\mathrm{amb}}$ and any output alphabet $U$ (in particular when $B(x) \subseteq U$ for
all $x \in \Sigma_{\mathrm{amb}}$), $|\mathcal{C}|$ is bounded above by the maximum total
weight of a $\{0,1\}$-vector $u$ satisfying the packing constraints
$\sum_{x \in \Sigma_{\mathrm{amb}}} a_{y,x} u_x \le 1$ for all $y \in U$. -/
theorem card_code_le_sSup_indicator {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient C : Finset X) (U : Finset Y)
    (hsub : C ⊆ ambient) (hC : IsChannelCode B C) :
    C.card ≤ sSup {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x} :=
  le_csSup (bddAbove_indicatorSet B ambient U)
    (card_code_mem_indicatorSet B ambient C U hsub hC)

/-- Combined formulation of Equation (2) (`\label{eq_spherepacking1}`): the code size
$|\mathcal{C}|$ lies in the feasible $\{0,1\}$-packing set $S$, $S$ is bounded above, its maximum
`sSup S` is attained in $S$, and $|\mathcal{C}| \le \mathrm{sSup}\ S$. -/
theorem eq_spherepacking1 {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient C : Finset X) (U : Finset Y)
    (hsub : C ⊆ ambient) (hC : IsChannelCode B C) :
    let S := {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x}
    C.card ∈ S ∧ BddAbove S ∧ sSup S ∈ S ∧ C.card ≤ sSup S :=
  ⟨card_code_mem_indicatorSet B ambient C U hsub hC,
    bddAbove_indicatorSet B ambient U,
    sSup_mem_indicatorSet B ambient U,
    card_code_le_sSup_indicator B ambient C U hsub hC⟩

/-- Equivalence between Equations (1) and (2) (`\label{eq_framework}`,
`\label{eq_spherepacking1}`): when every word in $\Sigma_{\mathrm{amb}}$ has a nonempty error ball
contained in $U$, the maximum $\{0,1\}$-packing value equals the hypergraph matching number
$\nu(\mathcal{H}_B)$. -/
theorem sSup_indicator_eq_hypergraphMatchingNumber {X Y : Type*} [DecidableEq Y]
    (B : X → Finset Y) (ambient : Finset X) (U : Finset Y)
    (hnonempty : ∀ x ∈ ambient, (B x).Nonempty) (hBU : ∀ x ∈ ambient, B x ⊆ U) :
    sSup {k : ℕ | ∃ u : X → ℕ, (∀ x ∈ ambient, u x = 0 ∨ u x = 1) ∧
      (∀ y ∈ U, ∑ x ∈ ambient, (if y ∈ B x then 1 else 0) * u x ≤ 1) ∧
      k = ∑ x ∈ ambient, u x} =
      hypergraphMatchingNumber (ambient.image B) := by
  refine le_antisymm ?_ ?_
  · rcases sSup_mem_indicatorSet B ambient U with ⟨u, hu01, huPack, hsup⟩
    classical
    let A := ambient.filter (fun x ↦ u x = 1)
    have hAsub : A ⊆ ambient := Finset.filter_subset _ _
    have hAcard : A.card = ∑ x ∈ ambient, u x := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases hu01 x hx with (h0 | h1)
      · simp [h0]
      · simp [h1]
    have hAcode : IsChannelCode B A := by
      intro x hx x' hx' hne
      rcases Finset.mem_filter.mp hx with ⟨hxamb, hux⟩
      rcases Finset.mem_filter.mp hx' with ⟨hx'amb, hux'⟩
      rw [Finset.disjoint_left]
      intro y hyx hyx'
      have hle := huPack y (hBU x hxamb hyx)
      have hpair : ({x, x'} : Finset X) ⊆ ambient := by
        intro z hz
        rcases Finset.mem_insert.mp hz with (rfl | hz')
        · exact hxamb
        · rw [Finset.mem_singleton.mp hz']
          exact hx'amb
      have h2 : 2 ≤ ∑ z ∈ ambient, (if y ∈ B z then 1 else 0) * u z := by
        calc
          2 = ∑ z ∈ ({x, x'} : Finset X), (if y ∈ B z then 1 else 0) * u z := by
            rw [Finset.sum_pair hne]
            simp [hyx, hyx', hux, hux']
          _ ≤ ∑ z ∈ ambient, (if y ∈ B z then 1 else 0) * u z :=
            Finset.sum_le_sum_of_subset hpair
      omega
    have hAne : ∀ x ∈ A, (B x).Nonempty := fun x hx ↦ hnonempty x (hAsub hx)
    rw [hsup, ← hAcard]
    exact card_code_le_hypergraphMatchingNumber B ambient A hAsub hAcode hAne
  · have hmem : hypergraphMatchingNumber (ambient.image B) ∈
        ((ambient.image B).powerset.filter IsHypergraphMatching).image Finset.card :=
      Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨M, hM, hMcard⟩
    rcases Finset.mem_filter.mp hM with ⟨hMpow, hMmatch⟩
    have hMsub : M ⊆ ambient.image B := Finset.mem_powerset.mp hMpow
    classical
    let pick (p : {e : Finset Y // e ∈ M}) : X :=
      Classical.choose (Finset.mem_image.mp (hMsub p.2))
    have hpick_mem (p : {e : Finset Y // e ∈ M}) : pick p ∈ ambient :=
      (Classical.choose_spec (Finset.mem_image.mp (hMsub p.2))).1
    have hpick_ball (p : {e : Finset Y // e ∈ M}) : B (pick p) = p.1 :=
      (Classical.choose_spec (Finset.mem_image.mp (hMsub p.2))).2
    let C : Finset X := M.attach.image pick
    have hCsub : C ⊆ ambient := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, -, rfl⟩
      exact hpick_mem p
    have hInj : Set.InjOn pick (M.attach : Set {e : Finset Y // e ∈ M}) := by
      intro p₁ _ p₂ _ hp
      apply Subtype.ext
      rw [← hpick_ball p₁, ← hpick_ball p₂, hp]
    have hCcard : C.card = M.card := by
      rw [Finset.card_image_of_injOn hInj, Finset.card_attach]
    have hCcode : IsChannelCode B C := by
      intro x hx x' hx' hne
      rcases Finset.mem_image.mp hx with ⟨p₁, -, rfl⟩
      rcases Finset.mem_image.mp hx' with ⟨p₂, -, rfl⟩
      have hpne : p₁.1 ≠ p₂.1 := fun heq ↦ hne (congrArg pick (Subtype.ext heq))
      rw [hpick_ball p₁, hpick_ball p₂]
      exact hMmatch p₁.1 p₁.2 p₂.1 p₂.2 hpne
    rw [← hMcard, ← hCcard]
    exact le_csSup (bddAbove_indicatorSet B ambient U)
      (card_code_mem_indicatorSet B ambient C U hCsub hCcode)

/-- Equation (3) (`\label{eq_spherepacking2}`): for any code $\mathcal{C}$ with pairwise disjoint
error balls $B(x) \subseteq U$ and any non-negative weights $w : Y \to \mathbb{R}$ on $U$
satisfying $\sum_{y \in B(x)} w(y) \ge 1$ for all $x \in \mathcal{C}$, we have
$|\mathcal{C}| \le \sum_{y \in U} w(y)$. -/
theorem card_code_le_sum_weights {X Y : Type*}
    (B : X → Finset Y) (C : Finset X) (U : Finset Y) (w : Y → ℝ)
    (hC : IsChannelCode B C) (hBU : ∀ x ∈ C, B x ⊆ U)
    (hw0 : ∀ y ∈ U, 0 ≤ w y) (hw1 : ∀ x ∈ C, 1 ≤ ∑ y ∈ B x, w y) :
    (C.card : ℝ) ≤ ∑ y ∈ U, w y := by
  classical
  calc
    (C.card : ℝ) = ∑ _x ∈ C, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ C, ∑ y ∈ B x, w y := Finset.sum_le_sum hw1
    _ = ∑ y ∈ C.biUnion B, w y := (Finset.sum_biUnion hC).symm
    _ ≤ ∑ y ∈ U, w y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ ↦ hw0 y hy)
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
      exact hBU x hx hyx

/-- `sInf` formulation of Equation (3) (`\label{eq_spherepacking2}`): $|\mathcal{C}|$ is bounded
above by the infimum of $\sum_{y \in U} w(y)$ over all feasible fractional weight assignments
$w$. -/
theorem card_code_le_sInf_weights {X Y : Type*}
    (B : X → Finset Y) (ambient C : Finset X) (U : Finset Y)
    (hsub : C ⊆ ambient) (hC : IsChannelCode B C) (hBU : ∀ x ∈ ambient, B x ⊆ U)
    (hne : ({s : ℝ | ∃ w : Y → ℝ, (∀ y ∈ U, 0 ≤ w y) ∧
      (∀ x ∈ ambient, 1 ≤ ∑ y ∈ B x, w y) ∧ s = ∑ y ∈ U, w y}).Nonempty) :
    (C.card : ℝ) ≤ sInf {s : ℝ | ∃ w : Y → ℝ, (∀ y ∈ U, 0 ≤ w y) ∧
      (∀ x ∈ ambient, 1 ≤ ∑ y ∈ B x, w y) ∧ s = ∑ y ∈ U, w y} := by
  refine le_csInf hne ?_
  rintro s ⟨w, hw0, hw1, rfl⟩
  exact card_code_le_sum_weights B C U w hC (fun x hx ↦ hBU x (hsub hx)) hw0
    (fun x hx ↦ hw1 x (hsub hx))

/-! ### Section 2: Hamming distance, runs, Lemma III.1, Lemma III.3, and Lemma IV.1 -/

/-- The Hamming distance $d_H(\mathbf{x}, \mathbf{y})$ between two words $\mathbf{x}, \mathbf{y}$,
counting matching positions where corresponding entries differ. -/
def wordHammingDist {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  (List.zipWith (fun a b ↦ !decide (a = b)) x y).count true

/-- Definitional unfolding of `wordHammingDist`. -/
theorem wordHammingDist_def {α : Type*} [DecidableEq α] (x y : List α) :
    wordHammingDist x y = (List.zipWith (fun a b ↦ !decide (a = b)) x y).count true := rfl

@[simp, grind =]
theorem wordHammingDist_nil_left {α : Type*} [DecidableEq α] (y : List α) :
    wordHammingDist [] y = 0 := rfl

@[simp, grind =]
theorem wordHammingDist_nil_right {α : Type*} [DecidableEq α] (x : List α) :
    wordHammingDist x [] = 0 := by
  cases x <;> rfl

@[simp, grind =]
theorem wordHammingDist_cons_cons {α : Type*} [DecidableEq α] (a b : α) (x y : List α) :
    wordHammingDist (a :: x) (b :: y) = (if a = b then 0 else 1) + wordHammingDist x y := by
  unfold wordHammingDist
  by_cases h : a = b <;> simp [h, Nat.add_comm]

@[simp, grind =]
theorem wordHammingDist_self {α : Type*} [DecidableEq α] (x : List α) :
    wordHammingDist x x = 0 := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem wordHammingDist_comm {α : Type*} [DecidableEq α] (x y : List α) :
    wordHammingDist x y = wordHammingDist y x := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [wordHammingDist_cons_cons, ih ys]
      by_cases h : a = b
      · subst h
        rfl
      · have h' : b ≠ a := Ne.symm h
        simp [h, h']

theorem wordHammingDist_eq_zero_iff {α : Type*} [DecidableEq α] {x y : List α}
    (hlen : x.length = y.length) :
    wordHammingDist x y = 0 ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp at hlen ⊢
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [wordHammingDist_cons_cons]
      by_cases hab : a = b
      · subst hab
        simp [ih hlen]
      · simp [hab]

theorem wordHammingDist_triangle {α : Type*} [DecidableEq α] {x y z : List α}
    (hxy : x.length = y.length) (hyz : y.length = z.length) :
    wordHammingDist x z ≤ wordHammingDist x y + wordHammingDist y z := by
  induction x generalizing y z with
  | nil =>
    simp
  | cons a xs ih =>
    cases y with
    | nil => simp at hxy
    | cons b ys =>
      cases z with
      | nil => simp at hyz
      | cons c zs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy hyz
        simp only [wordHammingDist_cons_cons]
        have hrec := ih hxy hyz
        have hstep :
            (if a = c then 0 else 1) ≤ (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
          by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c
          · simp [hab, hbc]
          · exfalso
            exact hac (hab.trans hbc)
          · simp [hab, hbc]
          · simp [hab, hbc]
          · simp [hbc, hac]
          · simp [hbc, hac]
          · simp [hbc, hac]
          · simp [hab, hbc, hac]
        omega

theorem wordHammingDist_append_add {α : Type*} [DecidableEq α] {u₁ u₂ : List α}
    (hlen : u₁.length = u₂.length) (v₁ v₂ : List α) :
    wordHammingDist (u₁ ++ v₁) (u₂ ++ v₂) =
      wordHammingDist u₁ u₂ + wordHammingDist v₁ v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ <;> simp at hlen ⊢
  | cons a us₁ ih =>
    cases u₂ with
    | nil => simp at hlen
    | cons b us₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, wordHammingDist_cons_cons, ih hlen]
      omega

@[simp, grind =]
theorem wordHammingDist_transpose0_eq_two {α : Type*} [DecidableEq α] {x : List α} {i : ℕ}
    (h : CanTranspose0 x i) :
    wordHammingDist x (transpose0 x i) = 2 := by
  rcases h with ⟨hlt, hne⟩
  rcases transpose0_eq_split x hlt with ⟨hx, htx⟩
  have hstep := wordHammingDist_append_add (u₁ := x.take i) (u₂ := x.take i) rfl
    (x[i] :: x[i + 1] :: x.drop (i + 2)) (x[i + 1] :: x[i] :: x.drop (i + 2))
  rw [← hx, ← htx] at hstep
  rw [hstep]
  simp only [wordHammingDist_self, zero_add, wordHammingDist_cons_cons, hne, hne.symm, ↓reduceIte]

/-- Decomposition of a word $\mathbf{x}$ into its maximal nonempty contiguous constant runs
$a_1^{l_1}, \ldots, a_r^{l_r}$. -/
def runs {α : Type*} [DecidableEq α] : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: l =>
    if a = b then
      match runs (b :: l) with
      | [] => [[a]]
      | r :: rs => (a :: r) :: rs
    else
      [a] :: runs (b :: l)

/-- Definitional unfolding of `runs`. -/
theorem runs_def {α : Type*} [DecidableEq α] (x : List α) :
    runs x = match x with
      | [] => []
      | [a] => [[a]]
      | a :: b :: l =>
        if a = b then
          match runs (b :: l) with
          | [] => [[a]]
          | r :: rs => (a :: r) :: rs
        else
          [a] :: runs (b :: l) := by
  rcases x with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

@[simp, grind =]
theorem runs_nil {α : Type*} [DecidableEq α] : runs ([] : List α) = [] := rfl

@[simp, grind =]
theorem runs_singleton {α : Type*} [DecidableEq α] (a : α) : runs [a] = [[a]] := rfl

@[simp, grind =]
theorem runs_cons_cons {α : Type*} [DecidableEq α] (a b : α) (l : List α) :
    runs (a :: b :: l) =
      if a = b then
        match runs (b :: l) with
        | [] => [[a]]
        | r :: rs => (a :: r) :: rs
      else
        [a] :: runs (b :: l) := rfl

@[simp, grind =]
theorem runs_eq_nil_iff {α : Type*} [DecidableEq α] (x : List α) :
    runs x = [] ↔ x = [] := by
  rcases x with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp
  · rw [runs_cons_cons]
    split_ifs
    · cases runs (b :: l) <;> simp
    · simp

@[simp, grind =]
theorem flatten_runs {α : Type*} [DecidableEq α] (x : List α) :
    (runs x).flatten = x := by
  induction x using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b l _ ih =>
    have hbt := ih b
    have hne : runs (b :: l) ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨r, rs, hrs⟩
    rw [runs_cons_cons]
    split_ifs with hab
    · rw [hrs]
      simpa [hrs] using congrArg (List.cons a) hbt
    · simpa using congrArg (List.cons a) hbt

/-- The number of runs $r(\mathbf{x})$ in $\mathbf{x}$. -/
def runCount {α : Type*} [DecidableEq α] (x : List α) : ℕ :=
  (runs x).length

/-- Definitional unfolding of `runCount`. -/
theorem runCount_def {α : Type*} [DecidableEq α] (x : List α) :
    runCount x = (runs x).length := rfl

@[simp, grind =]
theorem runCount_nil {α : Type*} [DecidableEq α] : runCount ([] : List α) = 0 := rfl

@[simp, grind =]
theorem runCount_singleton {α : Type*} [DecidableEq α] (a : α) : runCount [a] = 1 := rfl

@[simp, grind =]
theorem runCount_eq_zero_iff {α : Type*} [DecidableEq α] (x : List α) :
    runCount x = 0 ↔ x = [] := by
  simp [runCount]

theorem runCount_pos_iff {α : Type*} [DecidableEq α] (x : List α) :
    0 < runCount x ↔ x ≠ [] :=
  Nat.pos_iff_ne_zero.trans (not_congr (runCount_eq_zero_iff x))

@[simp, grind =]
theorem runCount_cons_cons {α : Type*} [DecidableEq α] (a b : α) (l : List α) :
    runCount (a :: b :: l) = if a = b then runCount (b :: l) else runCount (b :: l) + 1 := by
  unfold runCount
  have hne : runs (b :: l) ≠ [] := by simp
  rcases List.exists_cons_of_ne_nil hne with ⟨r, rs, hrs⟩
  rw [runs_cons_cons]
  split_ifs <;> simp [hrs]

theorem runCount_cons {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    runCount (a :: l) = runCount l + if l.head? = some a then 0 else 1 := by
  cases l with
  | nil => simp
  | cons b t =>
    rw [runCount_cons_cons]
    split_ifs with h1 h2 h2
    · omega
    · simp [h1] at h2
    · simp at h2
      exact False.elim (h1 h2.symm)
    · omega

/-- The sequence $\mathbf{x}^{(i+1)}$ (0-indexed by $0 \le i < r(\mathbf{x})$) obtained by deleting
one symbol from the $i$-th run of $\mathbf{x}$. -/
def delRun {α : Type*} [DecidableEq α] (x : List α) (i : ℕ) : List α :=
  ((runs x).set i ((runs x).getD i []).tail).flatten

/-- Definitional unfolding of `delRun`. -/
theorem delRun_def {α : Type*} [DecidableEq α] (x : List α) (i : ℕ) :
    delRun x i = ((runs x).set i ((runs x).getD i []).tail).flatten := rfl

@[simp, grind =]
theorem delRun_nil {α : Type*} [DecidableEq α] (i : ℕ) :
    delRun ([] : List α) i = [] := rfl

@[simp, grind =]
theorem delRun_cons_zero {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    delRun (a :: l) 0 = l := by
  cases l with
  | nil => rfl
  | cons b t =>
    unfold delRun
    have hne : runs (b :: t) ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨r, rs, hrs⟩
    have hflat : (r :: rs).flatten = b :: t := by
      rw [← hrs, flatten_runs]
    rw [runs_cons_cons]
    split_ifs with hab
    · simp [hrs, hflat]
    · simp [hrs, hflat]

theorem delRun_cons_cons_same {α : Type*} [DecidableEq α] (a : α) (t : List α) (i : ℕ) :
    delRun (a :: a :: t) i = a :: delRun (a :: t) i := by
  cases i with
  | zero =>
    simp
  | succ i =>
    unfold delRun
    have hne : runs (a :: t) ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨r, rs, hrs⟩
    have hruns : runs (a :: a :: t) = (a :: r) :: rs := by
      simp [hrs]
    simp [hruns, hrs]

theorem delRun_cons_cons_of_eq {α : Type*} [DecidableEq α] {a b : α} (hab : a = b)
    (t : List α) (i : ℕ) :
    delRun (a :: b :: t) i = a :: delRun (b :: t) i := by
  subst hab
  exact delRun_cons_cons_same a t i

theorem delRun_cons_cons_succ_of_ne {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (t : List α) (i : ℕ) :
    delRun (a :: b :: t) (i + 1) = a :: delRun (b :: t) i := by
  unfold delRun
  have hruns : runs (a :: b :: t) = [a] :: runs (b :: t) := by
    simp [hab]
  simp [hruns]

theorem length_delRun {α : Type*} [DecidableEq α] (x : List α) {i : ℕ} (hi : i < runCount x) :
    (delRun x i).length + 1 = x.length := by
  induction x using List.twoStepInduction generalizing i with
  | nil =>
    simp at hi
  | singleton a =>
    simp only [runCount_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · have hi' : i < runCount (b :: t) := by
        simpa [hab] using hi
      have hrec := ih b hi'
      rw [delRun_cons_cons_of_eq hab]
      simp only [List.length_cons] at hrec ⊢
      omega
    · have hi' : i < runCount (b :: t) + 1 := by
        simpa [hab] using hi
      cases i with
      | zero =>
        simp
      | succ i =>
        have hrec := ih b (i := i) (by omega)
        rw [delRun_cons_cons_succ_of_ne hab]
        simp only [List.length_cons] at hrec ⊢
        omega

/-- The $1$-deletion ball $\mathcal{D}_1(\mathbf{x})$ is the set of run-deletions
$\{\mathbf{x}^{(1)}, \ldots, \mathbf{x}^{(r(\mathbf{x}))}\}$. -/
theorem delBall_one_eq_image_delRun {α : Type*} [DecidableEq α] (x : List α) :
    delBall 1 x = (Finset.range (runCount x)).image (delRun x) := by
  induction x using List.twoStepInduction with
  | nil =>
    simp
  | singleton a =>
    ext y
    rw [mem_delBall_one_cons_iff]
    simp
  | cons_cons a b t _ ih =>
    have hbt := ih b
    by_cases hab : a = b
    · subst hab
      ext y
      have hrc : runCount (a :: a :: t) = runCount (a :: t) := by simp
      rw [hrc, mem_delBall_one_cons_iff]
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨y', hy', rfl⟩)
        · refine ⟨0, by simp [runCount_pos_iff], ?_⟩
          exact delRun_cons_zero a (a :: t)
        · rw [hbt, Finset.mem_image] at hy'
          rcases hy' with ⟨i, hi, rfl⟩
          exact ⟨i, Finset.mem_range.mp hi, delRun_cons_cons_same a t i⟩
      · rintro ⟨i, hi, rfl⟩
        rw [delRun_cons_cons_same]
        refine Or.inr ⟨delRun (a :: t) i, ?_, rfl⟩
        rw [hbt]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · ext y
      have hrc : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
      rw [hrc, mem_delBall_one_cons_iff]
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨y', hy', rfl⟩)
        · exact ⟨0, by omega, delRun_cons_zero a (b :: t)⟩
        · rw [hbt, Finset.mem_image] at hy'
          rcases hy' with ⟨i, hi, rfl⟩
          exact ⟨i + 1, by linarith [Finset.mem_range.mp hi],
            delRun_cons_cons_succ_of_ne hab t i⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero =>
          exact Or.inl (delRun_cons_zero a (b :: t))
        | succ i =>
          rw [delRun_cons_cons_succ_of_ne hab]
          refine Or.inr ⟨delRun (b :: t) i, ?_, rfl⟩
          rw [hbt]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

/-- Lemma III.1 (`\label{lem_Hammingdistance}`): for $0 \le i \le j < r(\mathbf{x})$, the Hamming
distance between the $(i+1)$-st and $(j+1)$-st run deletions is
$d_H(\mathbf{x}^{(i+1)}, \mathbf{x}^{(j+1)}) = j - i$. -/
theorem wordHammingDist_delRun_eq_sub {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hij : i ≤ j) (hj : j < runCount x) :
    wordHammingDist (delRun x i) (delRun x j) = j - i := by
  induction x using List.twoStepInduction generalizing i j with
  | nil =>
    simp at hj
  | singleton a =>
    have hi0 : i = 0 := by
      simp only [runCount_singleton] at hj
      omega
    have hj0 : j = 0 := by
      simp only [runCount_singleton] at hj
      omega
    subst hi0 hj0
    simp
  | cons_cons a b t _ ih =>
    by_cases hab : a = b
    · have hj' : j < runCount (b :: t) := by
        simpa [hab] using hj
      rw [delRun_cons_cons_of_eq hab t i, delRun_cons_cons_of_eq hab t j,
        wordHammingDist_cons_cons]
      simpa using ih b hij hj'
    · have hj' : j < runCount (b :: t) + 1 := by
        simpa [hab] using hj
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp
        | succ j =>
          rw [delRun_cons_zero, delRun_cons_cons_succ_of_ne hab, wordHammingDist_cons_cons]
          have hba : b ≠ a := Ne.symm hab
          have hrec := ih b (i := 0) (j := j) (Nat.zero_le j) (by omega)
          rw [delRun_cons_zero] at hrec
          simp [hba, hrec]
          omega
      | succ i =>
        cases j with
        | zero =>
          omega
        | succ j =>
          rw [delRun_cons_cons_succ_of_ne hab, delRun_cons_cons_succ_of_ne hab,
            wordHammingDist_cons_cons]
          have hrec := ih b (i := i) (j := j) (by omega) (by omega)
          simp [hrec]

/-- Distinct run indices $i < j < r(\mathbf{x})$ produce distinct deleted words
$\mathbf{x}^{(i+1)} \ne \mathbf{x}^{(j+1)}$. -/
theorem delRun_injective {α : Type*} [DecidableEq α] (x : List α)
    {i j : ℕ} (hi : i < runCount x) (hj : j < runCount x)
    (hEq : delRun x i = delRun x j) : i = j := by
  rcases le_total i j with hij | hji
  · have hd := wordHammingDist_delRun_eq_sub x hij hj
    rw [hEq, wordHammingDist_self] at hd
    omega
  · have hd := wordHammingDist_delRun_eq_sub x hji hi
    rw [hEq, wordHammingDist_self] at hd
    omega

/-- The size of the $1$-deletion ball $\mathcal{D}_1(\mathbf{x})$ equals the number of runs
$r(\mathbf{x})$. -/
@[simp, grind =]
theorem card_delBall_one_eq_runCount {α : Type*} [DecidableEq α] (x : List α) :
    #(delBall 1 x) = runCount x := by
  rw [delBall_one_eq_image_delRun, Finset.card_image_of_injOn]
  · exact Finset.card_range (runCount x)
  · intro i hi j hj hEq
    exact delRun_injective x (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hEq

private theorem transpose0_lt_of_eq {α : Type*} (u : List α)
    {i j : ℕ} (hij : i < j) (hi : CanTranspose0 u i) (hj : CanTranspose0 u j) :
    transpose0 u i ≠ transpose0 u j := by
  rcases hi with ⟨hi_lt, hi_ne⟩
  rcases hj with ⟨hj_lt, _⟩
  intro hEq
  have hget : (transpose0 u i)[i]'(by simp; omega) = (transpose0 u j)[i]'(by simp; omega) := by
    simp [hEq]
  rw [getElem_transpose0_left u hi_lt,
    getElem_transpose0_of_ne u j (by omega) (by omega) (by omega)] at hget
  exact hi_ne hget.symm

/-- Distinct active adjacent transposition positions produce distinct words. -/
theorem transpose0_injOn_canTranspose0 {α : Type*} (u : List α)
    {i j : ℕ} (hi : CanTranspose0 u i) (hj : CanTranspose0 u j)
    (hEq : transpose0 u i = transpose0 u j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (transpose0_lt_of_eq u hlt hi hj hEq)
  · rfl
  · exact False.elim (transpose0_lt_of_eq u hgt hj hi hEq.symm)

private theorem range_succ_eq_insert_image (n : ℕ) :
    Finset.range (n + 1) = insert 0 ((Finset.range n).image (· + 1)) := by
  ext k
  cases k with
  | zero =>
    simp
  | succ k =>
    simp

/-- For any non-empty word $\mathbf{u}$, $|\mathcal{T}_1(\mathbf{u})| + 1 = r(\mathbf{u})$. -/
theorem card_transSphere1_add_one_eq_runCount {α : Type*} [DecidableEq α]
    {u : List α} (hu : u ≠ []) :
    #(transSphere1 u) + 1 = runCount u := by
  rw [transSphere1_def, Finset.card_image_of_injOn]
  · induction u using List.twoStepInduction with
    | nil =>
      exact False.elim (hu rfl)
    | singleton a =>
      simp
    | cons_cons a b t _ ih =>
      have hbt := ih b (List.cons_ne_nil b t)
      rw [runCount_cons_cons, ← hbt]
      have hlen : (a :: b :: t).length - 1 = (b :: t).length - 1 + 1 := by simp
      rw [hlen, range_succ_eq_insert_image, Finset.filter_insert]
      have h0 : CanTranspose0 (a :: b :: t) 0 ↔ a ≠ b := by
        simp [canTranspose0_def]
      have himg : ((Finset.range ((b :: t).length - 1)).image (· + 1)).filter
            (CanTranspose0 (a :: b :: t)) =
          ((Finset.range ((b :: t).length - 1)).filter (CanTranspose0 (b :: t))).image (· + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hval⟩
          refine ⟨i, ⟨hi, ?_⟩, rfl⟩
          rcases hval with ⟨hlt, hne⟩
          exact ⟨by simpa using hlt, by simpa using hne⟩
        · rintro ⟨i, ⟨hi, ⟨hlt, hne⟩⟩, rfl⟩
          exact ⟨⟨i, hi, rfl⟩, ⟨by simpa using hlt, by simpa using hne⟩⟩
      have hcard_img :
          #(((Finset.range ((b :: t).length - 1)).image (· + 1)).filter
              (CanTranspose0 (a :: b :: t))) =
            #((Finset.range ((b :: t).length - 1)).filter (CanTranspose0 (b :: t))) := by
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]
      by_cases hab : a = b
      · have hnot0 : ¬CanTranspose0 (a :: b :: t) 0 := fun h ↦ (h0.mp h) hab
        simp only [hnot0, ↓reduceIte, hcard_img]
        simp [hab]
      · have hyes0 : CanTranspose0 (a :: b :: t) 0 := h0.mpr hab
        have hnotMem :
            0 ∉ ((Finset.range ((b :: t).length - 1)).image (· + 1)).filter
              (CanTranspose0 (a :: b :: t)) := by
          simp
        simp only [hyes0, ↓reduceIte, Finset.card_insert_of_notMem hnotMem, hcard_img, hab]
  · intro i hi j hj hEq
    exact transpose0_injOn_canTranspose0 u (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 hEq

/-- Lemma III.3 (`\label{lem_transpositionballsize}`): for any non-empty sequence $\mathbf{u}$,
$|\mathcal{T}_{\le 1}(\mathbf{u})| = r(\mathbf{u})$. -/
@[simp, grind =]
theorem card_transBall_one_eq_runCount {α : Type*} [DecidableEq α]
    {u : List α} (hu : u ≠ []) :
    #(transBall 1 u) = runCount u := by
  rw [transBall_one_eq, Finset.card_insert_of_notMem (self_notMem_transSphere1 u),
    card_transSphere1_add_one_eq_runCount hu]

/-- Deleting one symbol from a word never increases its number of runs. -/
theorem runCount_le_of_mem_delBall_one {α : Type*} [DecidableEq α] {x y : List α}
    (h : y ∈ delBall 1 x) : runCount y ≤ runCount x := by
  induction x using List.twoStepInduction generalizing y with
  | nil =>
    simp at h
  | singleton a =>
    rw [mem_delBall_one_cons_iff] at h
    rcases h with (rfl | ⟨y', hy', _⟩)
    · simp
    · simp at hy'
  | cons_cons a b t _ ih =>
    rw [mem_delBall_one_cons_iff] at h
    rcases h with (rfl | ⟨y', hy', rfl⟩)
    · rw [runCount_cons_cons]
      split_ifs <;> omega
    · by_cases hab : a = b
      · subst hab
        have hrc : runCount (a :: a :: t) = runCount (a :: t) := by simp
        rw [hrc]
        rcases mem_delBall_one_cons_iff.mp hy' with (rfl | ⟨y'', _, rfl⟩)
        · exact le_rfl
        · have hrc' : runCount (a :: a :: y'') = runCount (a :: y'') := by simp
          rw [hrc']
          exact ih a hy'
      · have hrc : runCount (a :: b :: t) = runCount (b :: t) + 1 := by simp [hab]
        rw [hrc, runCount_cons a y']
        have hrec := ih b hy'
        split_ifs <;> omega

/-- Deleting $s$ symbols from a word never increases its number of runs:
for $\mathbf{y} \in \mathcal{D}_s(\mathbf{x})$, $r(\mathbf{y}) \le r(\mathbf{x})$. -/
theorem runCount_le_of_mem_delBall {α : Type*} [DecidableEq α] {s : ℕ} {x y : List α}
    (h : y ∈ delBall s x) : runCount y ≤ runCount x := by
  induction s generalizing y with
  | zero =>
    simp only [delBall_zero, Finset.mem_singleton] at h
    rw [h]
  | succ s ih =>
    rw [delBall_add] at h
    rcases Finset.mem_biUnion.mp h with ⟨z, hz, hyz⟩
    exact (runCount_le_of_mem_delBall_one hyz).trans (ih hz)

/-- A single adjacent transposition increases the number of runs by at most $2$. -/
theorem runCount_le_add_two_of_mem_transSphere1 {α : Type*} [DecidableEq α] {x y : List α}
    (h : y ∈ transSphere1 x) : runCount y ≤ runCount x + 2 := by
  rcases mem_transSphere1_iff_append.mp h with ⟨u, v, a, b, hne, rfl, rfl⟩
  induction u using List.twoStepInduction with
  | nil =>
    simp only [List.nil_append]
    have hba : b ≠ a := hne.symm
    rw [runCount_cons_cons b a v, runCount_cons_cons a b v,
      runCount_cons a v, runCount_cons b v]
    simp only [hne, hba, ↓reduceIte]
    split_ifs <;> omega
  | singleton c =>
    simp only [List.singleton_append]
    have hba : b ≠ a := hne.symm
    rw [runCount_cons c (b :: a :: v), runCount_cons c (a :: b :: v),
      runCount_cons_cons b a v, runCount_cons_cons a b v,
      runCount_cons a v, runCount_cons b v]
    simp only [hne, hba, ↓reduceIte]
    split_ifs <;> omega
  | cons_cons d c us _ ih =>
    have hmem_c : (c :: us) ++ b :: a :: v ∈ transSphere1 ((c :: us) ++ a :: b :: v) :=
      mem_transSphere1_iff_append.mpr ⟨c :: us, v, a, b, hne, rfl, rfl⟩
    have hc := ih c hmem_c
    simp only [List.cons_append] at hc ⊢
    rw [runCount_cons_cons d c (us ++ b :: a :: v), runCount_cons_cons d c (us ++ a :: b :: v)]
    by_cases hdc : d = c
    · simp only [hdc, ↓reduceIte] at hc ⊢
      exact hc
    · simp only [hdc, ↓reduceIte]
      omega

/-- At most $t$ adjacent transpositions increase the number of runs by at most $2t$. -/
theorem runCount_le_add_two_mul_of_mem_transBall {α : Type*} [DecidableEq α] {t : ℕ}
    {x y : List α} (h : y ∈ transBall t x) : runCount y ≤ runCount x + 2 * t := by
  rcases mem_transBall.mp h with ⟨i, hi, hy⟩
  have hrec : ∀ j : ℕ, ∀ z ∈ transSphere j x, runCount z ≤ runCount x + 2 * j := by
    intro j
    induction j with
    | zero =>
      intro z hz
      simp only [transSphere_zero, Finset.mem_singleton] at hz
      rw [hz]
      omega
    | succ j ih =>
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hzw⟩
      have h1 := runCount_le_add_two_of_mem_transSphere1 hzw
      have h2 := ih w hw
      omega
  exact (hrec i y hy).trans (by omega)

/-- Lemma IV.1 (`\label{lem_runchange}`): for any $\mathbf{y} \in \mathcal{B}_{s,t}(\mathbf{x})$,
$r(\mathbf{y}) \le r(\mathbf{x}) + 2t$. -/
theorem runCount_le_add_two_mul_of_mem_delTransBall {α : Type*} [DecidableEq α] {s t : ℕ}
    {x y : List α} (h : y ∈ delTransBall s t x) : runCount y ≤ runCount x + 2 * t := by
  rw [delTransBall_eq_transBallSet_delBall] at h
  rcases mem_transBallSet.mp h with ⟨w, hw, hyw⟩
  have h1 := runCount_le_add_two_mul_of_mem_transBall hyw
  have h2 := runCount_le_of_mem_delBall hw
  omega

end Papers.arxiv_2507_04806

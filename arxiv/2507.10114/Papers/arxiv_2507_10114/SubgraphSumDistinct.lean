module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Carla Groenland, "Note on
   extremal problems about connected subgraph sums", arXiv:2507.10114,
   https://arxiv.org/abs/2507.10114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2507_10114.Defs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Sort

/-!
# Subgraph-Sum-Distinct Assignments on Paths, Cycles, and Stars

This module formalizes Section 3 of Cambie and Groenland (`arXiv:2507.10114v1`), covering
connected induced subgraphs of paths, the repaired path–Sidon characterization of $M(P_n)$ with
refutations of its literal wording at $n = 2, 3$, and the comparison bounds between $m(K_n)$ and
$m(S_{n+1})$ and between $m(P_n)$ and $m(C_n)$. Optimal SSD constructions on $P_6$ and $C_4$ are
proved in `OptimalWeightings`.

## Main declarations

* `Papers.arxiv_2507_10114.connected_induce_pathGraph_iff`: connected induced subgraphs of
  `pathGraph n` are precisely nonempty intervals `Finset.Icc a b`.
* `Papers.arxiv_2507_10114.pathPrefixSum`,
  `Papers.arxiv_2507_10114.isAddSidon_range_pathPrefixSum`: prefix-sum map from `Fin (n + 1)` to
  `ℕ` and the Sidon property of its range for an SSD weighting of `pathGraph n`.
* `Papers.arxiv_2507_10114.minSSDTotal_pathGraph`,
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_add_one`: repaired characterization equating
  $M(P_n)$ with the least $N$ admitting an $(n + 1)$-element Sidon subset of $\{0, \dots, N\}$
  (equivalently, $M(P_n) + 1$ with $\{1, \dots, N\}$).
* `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_two`,
  `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_two`,
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_three`,
  `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_three`: exact values and
  counterexamples at $n = 2, 3$ disproving the literal $n$-element Sidon-subset claim in
  `{1, ..., N}`.
* `Papers.arxiv_2507_10114.minSSDMax_top_le_starGraph`,
  `Papers.arxiv_2507_10114.minSSDMax_starGraph_le_two_mul_top`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_le_cycleGraph`,
  `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_le_two_mul_pathGraph_pred`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_pred_le`,
  `Papers.arxiv_2507_10114.minSSDMax_starGraph_and_cycleGraph_bounds`: comparison bounds
  $m(K_n) \le m(S_{n+1}) \le 2 m(K_n)$ and $m(P_n) \le m(C_n) \le 2 m(P_{n-1}) \le 2 m(P_n)$.

## Source correspondence

Compiled Section 3 of `arXiv:2507.10114v1`:
* Section 3, Proposition 3.2 (repaired & refuted):
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph`,
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_add_one`,
  `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_two`,
  `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_three`
* Section 3, Proposition 3.3: `Papers.arxiv_2507_10114.minSSDMax_top_le_starGraph`,
  `Papers.arxiv_2507_10114.minSSDMax_starGraph_le_two_mul_top`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_le_cycleGraph`,
  `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_le_two_mul_pathGraph_pred`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_pred_le`,
  `Papers.arxiv_2507_10114.minSSDMax_starGraph_and_cycleGraph_bounds`

## Formalization notes

Proposition 3.2 (`main.tex`, lines 256–262) literally identifies $M(P_n)$ with the smallest $N$ such
that $\{1, \dots, N\}$ contains a Sidon set of size $n$. Because the prefix-sum construction also
requires the empty prefix $s_0 = 0$ so that initial prefix sums $s_k - s_0$ do not collide with
interior subpath sums $s_k - s_j$, an $(n + 1)$-element Sidon subset of $\{0, \dots, N\}$ (i.e. of
size $n + 1$ in $\{1, \dots, N + 1\}$) is required instead. Explicit refutations are provided at
$n = 2$ ($M(P_2) = 3$ vs $\{1, 2\} \subseteq \{1, 2\}$) and $n = 3$ ($M(P_3) = 6$ vs
$\{1, 2, 4\} \subseteq \{1, \dots, 4\}$).
-/

public section

namespace Papers.arxiv_2507_10114

open SimpleGraph

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  have : Subsingleton (({v} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  exact ⟨Preconnected.of_subsingleton⟩

section PathIntervals

private lemma reachable_Icc_pathGraph {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    ∀ d : ℕ, ∀ (hd : a.val + d < n) (hle : a.val + d ≤ b.val),
      ((pathGraph n).induce (Finset.Icc a b : Set (Fin n))).Reachable
        ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
        ⟨⟨a.val + d, hd⟩, Finset.mem_Icc.mpr
          ⟨Fin.mk_le_mk.mpr (Nat.le_add_right _ _), Fin.mk_le_mk.mpr hle⟩⟩ := by
  intro d
  induction d with
  | zero =>
    intro hd hle
    have hEq : (⟨⟨a.val + 0, hd⟩, Finset.mem_Icc.mpr
        ⟨Fin.mk_le_mk.mpr (Nat.le_add_right _ _), Fin.mk_le_mk.mpr hle⟩⟩ :
        (Finset.Icc a b : Set (Fin n))) = ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩ :=
      Subtype.ext (Fin.ext (Nat.add_zero a.val))
    rw [hEq]
  | succ d ih =>
    intro hd hle
    have hd' : a.val + d < n := by omega
    refine (ih hd' (by omega)).trans (Adj.reachable ?_)
    simp only [induce_adj, pathGraph_adj]
    left
    omega

/-- A nonempty finite vertex subset `U` induces a connected subgraph of `pathGraph n` if and only
if `U` is a closed interval `Finset.Icc a b` for some `a ≤ b` in `Fin n`. -/
theorem connected_induce_pathGraph_iff {n : ℕ} {U : Finset (Fin n)} :
    ((pathGraph n).induce (U : Set (Fin n))).Connected ↔
      ∃ a b : Fin n, a ≤ b ∧ U = Finset.Icc a b := by
  constructor
  · intro hU
    have hUne : U.Nonempty := by
      obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
      exact ⟨v, hv⟩
    let a := U.min' hUne
    let b := U.max' hUne
    have ha : a ∈ U := U.min'_mem hUne
    have hb : b ∈ U := U.max'_mem hUne
    refine ⟨a, b, U.min'_le b hb, ?_⟩
    ext x
    simp only [Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨U.min'_le x hx, U.le_max' x hx⟩
    · rintro ⟨hax, hxb⟩
      obtain ⟨w⟩ := hU.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let w' : (pathGraph n).Walk a b := w.map (Embedding.induce (U : Set (Fin n))).toHom
      have hxsupp : x ∈ (w.map (Embedding.induce (U : Set (Fin n))).toHom).support :=
        Walk.mem_support_hasse_of_ge_of_le (α := Fin n) w' hax hxb
      rw [Walk.support_map, List.mem_map] at hxsupp
      rcases hxsupp with ⟨⟨y, hy⟩, _, hyx⟩
      exact hyx ▸ hy
  · rintro ⟨a, b, hab, rfl⟩
    have ha : a ∈ (Finset.Icc a b : Set (Fin n)) := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have : Nonempty (Finset.Icc a b : Set (Fin n)) := ⟨⟨a, ha⟩⟩
    have hfromA : ∀ u : (Finset.Icc a b : Set (Fin n)),
        ((pathGraph n).induce (Finset.Icc a b : Set (Fin n))).Reachable ⟨a, ha⟩ u := by
      rintro ⟨u, hu⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hu
      have hle_au : a.val ≤ u.val := Fin.le_def.mp hu.1
      have hle_ub : u.val ≤ b.val := Fin.le_def.mp hu.2
      have hd : a.val + (u.val - a.val) = u.val := Nat.add_sub_cancel' hle_au
      have hlt_n : a.val + (u.val - a.val) < n := by omega
      have hle_b : a.val + (u.val - a.val) ≤ b.val := by omega
      have hreach := reachable_Icc_pathGraph hab (u.val - a.val) hlt_n hle_b
      convert hreach using 2
      exact Fin.ext hd.symm
    exact ⟨fun u v ↦ (hfromA u).symm.trans (hfromA v)⟩

end PathIntervals

section PathSidon

/-- Prefix sum `s_k = ∑_{i < k} c(i)` for a positive integer weighting `c : Fin n → ℕ+`. -/
def pathPrefixSum {n : ℕ} (c : Fin n → ℕ+) (k : Fin (n + 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val), (c i : ℕ)

/-- Definitional unfolding of `pathPrefixSum`. -/
theorem pathPrefixSum_def {n : ℕ} (c : Fin n → ℕ+) (k : Fin (n + 1)) :
    pathPrefixSum c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val), (c i : ℕ) := by
  rfl

/-- At `k = 0`, `pathPrefixSum c 0 = 0`. -/
@[simp]
theorem pathPrefixSum_zero {n : ℕ} (c : Fin n → ℕ+) : pathPrefixSum c 0 = 0 := by
  simp [pathPrefixSum]

/-- Recurrence step for `pathPrefixSum`: advancing from `k.castSucc` to `k.succ` adds `(c k : ℕ)`.
-/
@[simp]
theorem pathPrefixSum_succ {n : ℕ} (c : Fin n → ℕ+) (k : Fin n) :
    pathPrefixSum c k.succ = pathPrefixSum c k.castSucc + (c k : ℕ) := by
  let S₁ := Finset.univ.filter fun i : Fin n ↦ i.val < k.val
  let S₂ := Finset.univ.filter fun i : Fin n ↦ i.val < k.val + 1
  have hnot : k ∉ S₁ := by simp [S₁]
  have hins : S₂ = insert k S₁ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S₁, S₂,
      Fin.ext_iff]
    omega
  change ∑ i ∈ S₂, (c i : ℕ) = (∑ i ∈ S₁, (c i : ℕ)) + (c k : ℕ)
  rw [hins, Finset.sum_insert hnot, add_comm]

/-- Strict monotonicity of the prefix sums `pathPrefixSum c`. -/
theorem pathPrefixSum_strictMono {n : ℕ} (c : Fin n → ℕ+) :
    StrictMono (pathPrefixSum c) := by
  intro j k hjk
  let Sj := Finset.univ.filter fun i : Fin n ↦ i.val < j.val
  let Sk := Finset.univ.filter fun i : Fin n ↦ i.val < k.val
  have hsub : Sj ⊆ Sk := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sj, Sk] at hi ⊢
    omega
  have hmem : (⟨j.val, by omega⟩ : Fin n) ∈ Sk \ Sj := by
    simp [Sk, Sj, Fin.lt_def.mp hjk]
  have hsplit : ∑ i ∈ Sk, (c i : ℕ) = ∑ i ∈ Sj, (c i : ℕ) + ∑ i ∈ Sk \ Sj, (c i : ℕ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hpos : 0 < ∑ i ∈ Sk \ Sj, (c i : ℕ) := lt_of_lt_of_le (c ⟨j.val, by omega⟩).pos
    (Finset.single_le_sum (f := fun i ↦ (c i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem)
  change ∑ i ∈ Sj, (c i : ℕ) < ∑ i ∈ Sk, (c i : ℕ)
  omega

private lemma pathPrefixSum_add_sum_Icc {n : ℕ} (c : Fin n → ℕ+) {a b : Fin n} (hab : a ≤ b) :
    pathPrefixSum c a.castSucc + ∑ i ∈ Finset.Icc a b, (c i : ℕ) = pathPrefixSum c b.succ := by
  let Sa := Finset.univ.filter fun i : Fin n ↦ i.val < a.val
  let Sb := Finset.univ.filter fun i : Fin n ↦ i.val < b.val + 1
  have hdisj : Disjoint Sa (Finset.Icc a b) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa] at hi1
    rw [Finset.mem_Icc, Fin.le_def] at hi2
    omega
  have hunion : Sa ∪ Finset.Icc a b = Sb := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc, Fin.le_def, Sa, Sb]
    have hab' : a.val ≤ b.val := hab
    omega
  change ∑ i ∈ Sa, (c i : ℕ) + ∑ i ∈ Finset.Icc a b, (c i : ℕ) = ∑ i ∈ Sb, (c i : ℕ)
  rw [← Finset.sum_union hdisj, hunion]

/-- The range of prefix sums of an SSD weighting on `pathGraph n` is an additive Sidon set. -/
theorem isAddSidon_range_pathPrefixSum {n : ℕ} {c : Fin n → ℕ+}
    (hc : IsSSD (pathGraph n) c) : Set.IsAddSidon (Set.range (pathPrefixSum c)) := by
  have hsMono : StrictMono (pathPrefixSum c) := pathPrefixSum_strictMono c
  have hdisj : ∀ i₁ i₂ j₁ j₂ : Fin (n + 1), i₁ ≤ i₂ → j₁ ≤ j₂ → i₁ < j₁ →
      pathPrefixSum c i₁ + pathPrefixSum c i₂ = pathPrefixSum c j₁ + pathPrefixSum c j₂ →
      False := by
    intro i₁ i₂ j₁ j₂ hi hij hlt hsum
    have hsi : pathPrefixSum c i₁ < pathPrefixSum c j₁ := hsMono hlt
    have hsj : pathPrefixSum c j₁ ≤ pathPrefixSum c j₂ := hsMono.monotone hij
    have hj2i2 : j₂ < i₂ := by
      by_contra hnot
      have hle : i₂ ≤ j₂ := not_lt.mp hnot
      have hsi2 : pathPrefixSum c i₂ ≤ pathPrefixSum c j₂ := hsMono.monotone hle
      omega
    have hi_le : i₁.val ≤ i₂.val := hi
    have hij_le : j₁.val ≤ j₂.val := hij
    have hlt_val : i₁.val < j₁.val := hlt
    have hj2_val : j₂.val < i₂.val := hj2i2
    let a₁ : Fin n := ⟨i₁.val, by omega⟩
    let b₁ : Fin n := ⟨j₂.val - 1, by omega⟩
    let a₂ : Fin n := ⟨j₁.val, by omega⟩
    let b₂ : Fin n := ⟨i₂.val - 1, by omega⟩
    have ha₁b₁ : a₁ ≤ b₁ := Fin.mk_le_mk.mpr (by omega)
    have ha₂b₂ : a₂ ≤ b₂ := Fin.mk_le_mk.mpr (by omega)
    have ha₁eq : a₁.castSucc = i₁ := Fin.ext rfl
    have hb₁eq : b₁.succ = j₂ := Fin.ext (by simp [b₁]; omega)
    have ha₂eq : a₂.castSucc = j₁ := Fin.ext rfl
    have hb₂eq : b₂.succ = i₂ := Fin.ext (by simp [b₂]; omega)
    have h1 := pathPrefixSum_add_sum_Icc c ha₁b₁
    have h2 := pathPrefixSum_add_sum_Icc c ha₂b₂
    rw [ha₁eq, hb₁eq] at h1
    rw [ha₂eq, hb₂eq] at h2
    have hsumI : ∑ i ∈ Finset.Icc a₁ b₁, (c i : ℕ) = ∑ i ∈ Finset.Icc a₂ b₂, (c i : ℕ) := by
      omega
    have hconn1 : ((pathGraph n).induce (Finset.Icc a₁ b₁ : Set (Fin n))).Connected :=
      connected_induce_pathGraph_iff.mpr ⟨a₁, b₁, ha₁b₁, rfl⟩
    have hconn2 : ((pathGraph n).induce (Finset.Icc a₂ b₂ : Set (Fin n))).Connected :=
      connected_induce_pathGraph_iff.mpr ⟨a₂, b₂, ha₂b₂, rfl⟩
    have hIeq := isSSD_iff.mp hc hconn1 hconn2 hsumI
    have ha₁mem : a₁ ∈ Finset.Icc a₂ b₂ := by
      rw [← hIeq, Finset.mem_Icc]
      exact ⟨le_rfl, ha₁b₁⟩
    rw [Finset.mem_Icc, Fin.le_def] at ha₁mem
    have ha12 : a₁.val = i₁.val := rfl
    have ha22 : a₂.val = j₁.val := rfl
    omega
  have hord : ∀ i₁ i₂ j₁ j₂ : Fin (n + 1), i₁ ≤ i₂ → j₁ ≤ j₂ →
      pathPrefixSum c i₁ + pathPrefixSum c i₂ = pathPrefixSum c j₁ + pathPrefixSum c j₂ →
      (pathPrefixSum c i₁ = pathPrefixSum c j₁ ∧ pathPrefixSum c i₂ = pathPrefixSum c j₂) ∨
        (pathPrefixSum c i₁ = pathPrefixSum c j₂ ∧ pathPrefixSum c i₂ = pathPrefixSum c j₁) := by
    intro i₁ i₂ j₁ j₂ hi hij hsum
    rcases lt_trichotomy i₁ j₁ with hlt | rfl | hgt
    · exact False.elim (hdisj i₁ i₂ j₁ j₂ hi hij hlt hsum)
    · exact Or.inl ⟨rfl, by omega⟩
    · exact False.elim (hdisj j₁ j₂ i₁ i₂ hij hi hgt hsum.symm)
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hsum
  rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
  · exact hord i₁ i₂ j₁ j₂ hi hj hsum
  · exact (hord i₁ i₂ j₂ j₁ hi hj (by omega)).symm
  · rcases hord i₂ i₁ j₁ j₂ hi hj (by omega) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inr ⟨hB, hA⟩
    · exact Or.inl ⟨hB, hA⟩
  · rcases hord i₂ i₁ j₂ j₁ hi hj (by omega) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inl ⟨hB, hA⟩
    · exact Or.inr ⟨hB, hA⟩

private lemma isSSD_pathGraph_of_isAddSidon {n N : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ Finset.Icc 0 N) (hcard : S.card = n + 1) (hSid : Set.IsAddSidon (S : Set ℕ)) :
    ∃ c : Fin n → ℕ+, IsSSD (pathGraph n) c ∧ ∑ i : Fin n, (c i : ℕ) ≤ N := by
  let sOrd : Fin (n + 1) ≃o S := S.orderIsoOfFin hcard
  let s : Fin (n + 1) → ℕ := fun k ↦ (sOrd k).1
  have hsMono : StrictMono s := fun i j hij ↦ sOrd.strictMono hij
  let c : Fin n → ℕ+ := fun i ↦ ⟨s i.succ - s i.castSucc, by
    have hlt := hsMono (show i.castSucc < i.succ by simp [Fin.lt_def])
    omega⟩
  have hsumIcc : ∀ a b : Fin n, a ≤ b →
      s a.castSucc + ∑ i ∈ Finset.Icc a b, (c i : ℕ) = s b.succ := by
    intro a b hab
    have haux : ∀ d : ℕ, ∀ (hb : a.val + d < n),
        s a.castSucc + ∑ i ∈ Finset.Icc a ⟨a.val + d, hb⟩, (c i : ℕ) =
          s (⟨a.val + d, hb⟩ : Fin n).succ := by
      intro d
      induction d with
      | zero =>
        intro hb
        have haeq : (⟨a.val + 0, hb⟩ : Fin n) = a := Fin.ext (Nat.add_zero a.val)
        simp only [haeq, Finset.Icc_self, Finset.sum_singleton]
        have hlt := hsMono (show a.castSucc < a.succ by simp [Fin.lt_def])
        dsimp [c]
        omega
      | succ d ih =>
        intro hb
        let b' : Fin n := ⟨a.val + d, by omega⟩
        let b'' : Fin n := ⟨a.val + (d + 1), hb⟩
        have hsplit : Finset.Icc a b'' = insert b'' (Finset.Icc a b') := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, b', b'']
          omega
        have hnot : b'' ∉ Finset.Icc a b' := by
          simp only [Finset.mem_Icc, Fin.le_def, not_and, not_le, b', b'']
          intro _; omega
        have hb'succ : b'.succ = b''.castSucc := Fin.ext (by dsimp [b', b'']; omega)
        have hlt := hsMono (show b''.castSucc < b''.succ by simp [Fin.lt_def])
        rw [hsplit, Finset.sum_insert hnot]
        have ih' : s a.castSucc + ∑ i ∈ Finset.Icc a b', (c i : ℕ) = s b'.succ := ih (by omega)
        change s a.castSucc + ((c b'' : ℕ) + ∑ i ∈ Finset.Icc a b', (c i : ℕ)) = s b''.succ
        have hlt' : s b'.succ < s b''.succ := hb'succ ▸ hlt
        have hb''eq : (c b'' : ℕ) = s b''.succ - s b'.succ := by
          dsimp [c]
          rw [hb'succ]
        omega
    have hab' : a.val ≤ b.val := hab
    have hbd : a.val + (b.val - a.val) < n := by omega
    have heq : (⟨a.val + (b.val - a.val), hbd⟩ : Fin n) = b :=
      Fin.ext (Nat.add_sub_cancel' hab')
    simpa [heq] using haux (b.val - a.val) hbd
  have hcSSD : IsSSD (pathGraph n) c := by
    rw [isSSD_iff]
    intro U₁ U₂ h₁ h₂ hsum
    obtain ⟨a₁, b₁, hab₁, rfl⟩ := connected_induce_pathGraph_iff.mp h₁
    obtain ⟨a₂, b₂, hab₂, rfl⟩ := connected_induce_pathGraph_iff.mp h₂
    have he₁ := hsumIcc a₁ b₁ hab₁
    have he₂ := hsumIcc a₂ b₂ hab₂
    have hSid_eq : s b₁.succ + s a₂.castSucc = s b₂.succ + s a₁.castSucc := by omega
    rcases hSid (sOrd b₁.succ).2 (sOrd a₂.castSucc).2 (sOrd b₂.succ).2 (sOrd a₁.castSucc).2
        hSid_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hb : b₁ = b₂ := Fin.succ_injective _ (hsMono.injective hA)
      have ha : a₂ = a₁ := Fin.castSucc_injective _ (hsMono.injective hB)
      rw [ha, hb]
    · have hA' : s b₁.succ = s a₁.castSucc := hA
      have h1 : s a₁.castSucc < s b₁.succ := by
        refine hsMono ?_
        change a₁.val < b₁.val + 1
        have : a₁.val ≤ b₁.val := hab₁
        omega
      omega
  refine ⟨c, hcSSD, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let lastFin : Fin n := ⟨n - 1, by omega⟩
    have htot := hsumIcc ⟨0, hn⟩ lastFin (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hIccUniv : Finset.Icc (⟨0, hn⟩ : Fin n) lastFin = Finset.univ := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_univ, Fin.le_def, lastFin, iff_true]
      omega
    have hlast : lastFin.succ = Fin.last n := Fin.ext (by simp [lastFin]; omega)
    have hsLast : s (Fin.last n) ≤ N := (Finset.mem_Icc.mp (hSN (sOrd (Fin.last n)).2)).2
    rw [hIccUniv, hlast] at htot
    omega

/-- Total-weight minimum `M(P_n)` for an `n`-vertex path graph equals the least natural number `N`
such that `Finset.Icc 0 N` contains an additive Sidon set of cardinality `n + 1`. -/
theorem minSSDTotal_pathGraph (n : ℕ) :
    minSSDTotal (pathGraph n) =
      sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 N ∧ S.card = n + 1 ∧
        Set.IsAddSidon (S : Set ℕ)} := by
  let T : Set ℕ :=
    {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 N ∧ S.card = n + 1 ∧ Set.IsAddSidon (S : Set ℕ)}
  have hTne : T.Nonempty := by
    obtain ⟨c, hc⟩ := exists_isSSD (pathGraph n)
    let S : Finset ℕ := Finset.univ.image (pathPrefixSum c)
    have hSub : S ⊆ Finset.Icc 0 (∑ i : Fin n, (c i : ℕ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le _, ?_⟩
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hCard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (pathPrefixSum_strictMono c).injective,
        Finset.card_fin]
    have hRange : (S : Set ℕ) = Set.range (pathPrefixSum c) := by
      ext x
      simp [S]
    exact ⟨_, S, hSub, hCard, hRange ▸ isAddSidon_range_pathPrefixSum hc⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSub, hCard, hSid⟩ := Nat.sInf_mem hTne
    obtain ⟨c, hcSSD, hcle⟩ := isSSD_pathGraph_of_isAddSidon hSub hCard hSid
    exact hcSSD.minSSDTotal_le.trans hcle
  · refine le_minSSDTotal_of_forall fun c hc ↦ ?_
    let S : Finset ℕ := Finset.univ.image (pathPrefixSum c)
    have hSub : S ⊆ Finset.Icc 0 (∑ i : Fin n, (c i : ℕ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)⟩
    have hCard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (pathPrefixSum_strictMono c).injective,
        Finset.card_fin]
    have hRange : (S : Set ℕ) = Set.range (pathPrefixSum c) := by
      ext x
      simp [S]
    exact Nat.sInf_le ⟨S, hSub, hCard, hRange ▸ isAddSidon_range_pathPrefixSum hc⟩

/-- Positive-integer shifted form of the path Sidon characterization: `M(P_n) + 1` equals the
least natural number `N` such that `Finset.Icc 1 N` contains an additive Sidon set of
cardinality `n + 1`. -/
theorem minSSDTotal_pathGraph_add_one (n : ℕ) :
    minSSDTotal (pathGraph n) + 1 =
      sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = n + 1 ∧
        Set.IsAddSidon (S : Set ℕ)} := by
  rw [minSSDTotal_pathGraph]
  let A : Set ℕ :=
    {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 N ∧ S.card = n + 1 ∧ Set.IsAddSidon (S : Set ℕ)}
  let B : Set ℕ :=
    {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = n + 1 ∧ Set.IsAddSidon (S : Set ℕ)}
  have hAB : ∀ N, N ∈ A → N + 1 ∈ B := by
    rintro N ⟨S, hSub, hCard, hSid⟩
    refine ⟨S.image (· + 1), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_Icc.mp (hSub ha)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), hCard]
    · rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hsum
      dsimp only at hsum
      rcases hSid ha hb hc hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hBA : ∀ M, M ∈ B → 1 ≤ M ∧ M - 1 ∈ A := by
    rintro M ⟨S, hSub, hCard, hSid⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hSne
    have hM1 : 1 ≤ M := by
      have hx' := Finset.mem_Icc.mp (hSub hx₀)
      omega
    refine ⟨hM1, S.image (· - 1), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_Icc.mp (hSub ha)
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · rw [Finset.card_image_of_injOn ?_, hCard]
      intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp (hSub (Finset.mem_coe.mp ha))
      have hb' := Finset.mem_Icc.mp (hSub (Finset.mem_coe.mp hb))
      dsimp only at hab
      omega
    · rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hsum
      dsimp only at hsum
      have ha' := Finset.mem_Icc.mp (hSub ha)
      have hb' := Finset.mem_Icc.mp (hSub hb)
      have hc' := Finset.mem_Icc.mp (hSub hc)
      have hd' := Finset.mem_Icc.mp (hSub hd)
      rcases hSid ha hb hc hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hAne : A.Nonempty := by
    obtain ⟨c, hc⟩ := exists_isSSD (pathGraph n)
    refine ⟨∑ i : Fin n, (c i : ℕ), Finset.univ.image (pathPrefixSum c), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)⟩
    · rw [Finset.card_image_of_injective _ (pathPrefixSum_strictMono c).injective, Finset.card_fin]
    · have hr : (Finset.univ.image (pathPrefixSum c) : Set ℕ) = Set.range (pathPrefixSum c) := by
        ext x; simp
      rw [hr]
      exact isAddSidon_range_pathPrefixSum hc
  have hBne : B.Nonempty := ⟨sInf A + 1, hAB _ (Nat.sInf_mem hAne)⟩
  have hle : sInf B ≤ sInf A + 1 := Nat.sInf_le (hAB _ (Nat.sInf_mem hAne))
  obtain ⟨hM1, hmemA⟩ := hBA _ (Nat.sInf_mem hBne)
  have hge : sInf A ≤ sInf B - 1 := Nat.sInf_le hmemA
  change sInf A + 1 = sInf B
  omega

/-- Exact value `M(P_2) = 3`. -/
theorem minSSDTotal_pathGraph_two : minSSDTotal (pathGraph 2) = 3 := by
  have heq : pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := pathGraph_two_eq_top
  rw [heq, minSSDTotal_top (Fin 2)]
  decide

/-- Counterexample at `n = 2` refuting the literal claim that `M(P_n)` equals the smallest `N`
such that `{1, ..., N}` contains an `n`-element Sidon set (`M(P_2) = 3`, whereas `{1, 2}` has size
`2` in `{1, 2}`). -/
theorem not_minSSDTotal_pathGraph_eq_sInf_Icc_one_two :
    minSSDTotal (pathGraph 2) ≠
      sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = 2 ∧ Set.IsAddSidon (S : Set ℕ)} := by
  rw [minSSDTotal_pathGraph_two]
  have hSid : Set.IsAddSidon (({1, 2} : Finset ℕ) : Set ℕ) := by decide
  have hle : sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = 2 ∧
      Set.IsAddSidon (S : Set ℕ)} ≤ 2 :=
    Nat.sInf_le ⟨{1, 2}, by decide, by decide, hSid⟩
  omega

/-- Exact value `M(P_3) = 6`. -/
theorem minSSDTotal_pathGraph_three : minSSDTotal (pathGraph 3) = 6 := by
  refine le_antisymm ?_ ?_
  · let c : Fin 3 → ℕ+ := ![1, 3, 2]
    have hc : IsSSD (pathGraph 3) c := by
      rw [isSSD_iff]
      intro U₁ U₂ h₁ h₂ hsum
      obtain ⟨a₁, b₁, hab₁, rfl⟩ := connected_induce_pathGraph_iff.mp h₁
      obtain ⟨a₂, b₂, hab₂, rfl⟩ := connected_induce_pathGraph_iff.mp h₂
      let P : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
      let f : Fin 3 × Fin 3 → ℕ := fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, (c i : ℕ)
      have hinj : (P : Set (Fin 3 × Fin 3)).InjOn f :=
        Finset.card_image_iff.mp (by decide)
      have hp1 : (a₁, b₁) ∈ (P : Set (Fin 3 × Fin 3)) := by simpa [P] using hab₁
      have hp2 : (a₂, b₂) ∈ (P : Set (Fin 3 × Fin 3)) := by simpa [P] using hab₂
      have heq : (a₁, b₁) = (a₂, b₂) := hinj hp1 hp2 hsum
      have ha : a₁ = a₂ := congrArg Prod.fst heq
      have hb : b₁ = b₂ := congrArg Prod.snd heq
      rw [ha, hb]
    have h6 : ∑ i : Fin 3, (c i : ℕ) = 6 := by decide
    exact h6 ▸ hc.minSSDTotal_le
  · refine le_minSSDTotal_of_forall fun c hc ↦ ?_
    let P : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
    let f : Fin 3 × Fin 3 → ℕ := fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, (c i : ℕ)
    have hinj : (P : Set (Fin 3 × Fin 3)).InjOn f := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hsum
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at h1 h2
      have hU := isSSD_iff.mp hc (connected_induce_pathGraph_iff.mpr ⟨a₁, b₁, h1, rfl⟩)
        (connected_induce_pathGraph_iff.mpr ⟨a₂, b₂, h2, rfl⟩) hsum
      have ha₁ : a₁ ∈ Finset.Icc a₂ b₂ := hU ▸ Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
      have hb₁ : b₁ ∈ Finset.Icc a₂ b₂ := hU ▸ Finset.mem_Icc.mpr ⟨h1, le_rfl⟩
      have ha₂ : a₂ ∈ Finset.Icc a₁ b₁ := hU.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, h2⟩
      have hb₂ : b₂ ∈ Finset.Icc a₁ b₁ := hU.symm ▸ Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
      rw [Finset.mem_Icc] at ha₁ hb₁ ha₂ hb₂
      exact Prod.ext (le_antisymm ha₂.1 ha₁.1) (le_antisymm hb₁.2 hb₂.2)
    have himg : P.image f ⊆ Finset.Icc 1 (∑ i : Fin 3, (c i : ℕ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a ≤ b := (Finset.mem_filter.mp hab).2
      rw [Finset.mem_Icc]
      refine ⟨?_, Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)⟩
      exact lt_of_lt_of_le (c a).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hab'⟩))
    have hPcard : P.card = 6 := by decide
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, hPcard, Nat.card_Icc] at hle
    omega

/-- Counterexample at `n = 3` refuting the literal claim that `M(P_n)` equals the smallest `N`
such that `{1, ..., N}` contains an `n`-element Sidon set (`M(P_3) = 6`, whereas `{1, 2, 4}` has
size `3` in `{1, ..., 4}`). -/
theorem not_minSSDTotal_pathGraph_eq_sInf_Icc_one_three :
    minSSDTotal (pathGraph 3) ≠
      sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = 3 ∧ Set.IsAddSidon (S : Set ℕ)} := by
  rw [minSSDTotal_pathGraph_three]
  have hSid : Set.IsAddSidon (({1, 2, 4} : Finset ℕ) : Set ℕ) := by decide
  have hle : sInf {N | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = 3 ∧
      Set.IsAddSidon (S : Set ℕ)} ≤ 4 :=
    Nat.sInf_le ⟨{1, 2, 4}, by decide, by decide, hSid⟩
  omega

end PathSidon

section StarAndCycleBounds

/-- For every `n : ℕ`, `m(K_n) ≤ m(S_{n + 1})`. -/
theorem minSSDMax_top_le_starGraph (n : ℕ) :
    minSSDMax (⊤ : SimpleGraph (Fin n)) ≤ minSSDMax (starGraph (0 : Fin (n + 1))) := by
  obtain ⟨c, hcSSD, hcsup⟩ := exists_isSSD_sup_eq_minSSDMax (starGraph (0 : Fin (n + 1)))
  let c' : Fin n → ℕ+ := fun i ↦ c i.succ
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hc'SSD : IsSSD (⊤ : SimpleGraph (Fin n)) c' := by
    rw [isSSD_iff]
    intro U₁ U₂ h₁ h₂ hsum
    let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun U ↦ insert 0 (U.map emb)
    have h0not (U : Finset (Fin n)) : (0 : Fin (n + 1)) ∉ U.map emb := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and, emb]
      exact fun i _ h ↦ Fin.succ_ne_zero i h
    have hconn (U : Finset (Fin n)) :
        ((starGraph (0 : Fin (n + 1))).induce (lift U : Set (Fin (n + 1)))).Connected := by
      have h0 : (0 : Fin (n + 1)) ∈ lift U := Finset.mem_insert_self _ _
      refine Connected.of_isUniversal (v := ⟨0, h0⟩) fun ⟨v, _⟩ hne ↦ ?_
      have hne' : (0 : Fin (n + 1)) ≠ v := fun h ↦ hne (Subtype.ext h)
      simpa [induce_adj] using starGraph_center_adj hne'
    have hsumLift (U : Finset (Fin n)) :
        ∑ v ∈ lift U, (c v : ℕ) = (c 0 : ℕ) + ∑ i ∈ U, (c' i : ℕ) := by
      rw [Finset.sum_insert (h0not U), Finset.sum_map]
      rfl
    have heqLift := isSSD_iff.mp hcSSD (hconn U₁) (hconn U₂)
      (by rw [hsumLift U₁, hsumLift U₂, hsum])
    have heqMap : U₁.map emb = U₂.map emb := by
      have h1' := congrArg (fun S ↦ S.erase (0 : Fin (n + 1))) heqLift
      simpa [lift, Finset.erase_insert (h0not U₁), Finset.erase_insert (h0not U₂)] using h1'
    exact Finset.map_injective emb heqMap
  refine hc'SSD.minSSDMax_le_of_forall_le fun i ↦ ?_
  rw [← hcsup]
  exact Finset.le_sup (f := fun v ↦ (c v : ℕ)) (Finset.mem_univ i.succ)

/-- For `1 ≤ n`, `m(S_{n + 1}) ≤ 2 * m(K_n)`. -/
theorem minSSDMax_starGraph_le_two_mul_top {n : ℕ} (hn : 1 ≤ n) :
    minSSDMax (starGraph (0 : Fin (n + 1))) ≤ 2 * minSSDMax (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hcSSD, hcsup⟩ := exists_isSSD_sup_eq_minSSDMax (⊤ : SimpleGraph (Fin n))
  have hM1 : 1 ≤ minSSDMax (⊤ : SimpleGraph (Fin n)) := minSSDMax_pos (⊤ : SimpleGraph (Fin n))
  let d : Fin (n + 1) → ℕ+ := Fin.cases 1 (fun i ↦ ⟨2 * (c i : ℕ), by have := (c i).pos; omega⟩)
  have hd_zero : (d 0 : ℕ) = 1 := rfl
  have hd_succ : ∀ i : Fin n, (d i.succ : ℕ) = 2 * (c i : ℕ) := fun _ ↦ rfl
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hmap (U : Finset (Fin (n + 1))) :
      (U.preimage Fin.succ (Fin.succ_injective n).injOn).map emb = U.erase 0 := by
    ext v
    cases v using Fin.cases with
    | zero =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false, not_exists,
        not_and, emb]
      exact fun i _ h ↦ Fin.succ_ne_zero i h
    | succ j =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
        Finset.mem_erase, ne_eq, Fin.succ_ne_zero, not_false_eq_true, true_and, emb]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ Fin.succ_injective n hij ▸ hi, fun hj ↦ ⟨j, hj, rfl⟩⟩
  have hdSSD : IsSSD (starGraph (0 : Fin (n + 1))) d := by
    rw [isSSD_iff]
    intro U₁ U₂ h₁ h₂ hsum
    have hmod (U : Finset (Fin (n + 1))) :
        (∑ v ∈ U, (d v : ℕ)) % 2 = if (0 : Fin (n + 1)) ∈ U then 1 else 0 := by
      let U' : Finset (Fin n) := U.preimage Fin.succ (Fin.succ_injective n).injOn
      have hsplit : ∑ v ∈ U.erase 0, (d v : ℕ) = ∑ i ∈ U', 2 * (c i : ℕ) := by
        rw [← hmap U, Finset.sum_map]
        rfl
      by_cases h0 : (0 : Fin (n + 1)) ∈ U
      · have heq := Finset.add_sum_erase U (fun v ↦ (d v : ℕ)) h0
        rw [hd_zero, hsplit, ← Finset.mul_sum] at heq
        rw [← heq]
        simp only [h0, ↓reduceIte]
        omega
      · have heq : U.erase 0 = U := Finset.erase_eq_of_notMem h0
        rw [heq] at hsplit
        rw [hsplit, ← Finset.mul_sum]
        simp only [h0, ↓reduceIte]
        omega
    have h0iff : (0 : Fin (n + 1)) ∈ U₁ ↔ (0 : Fin (n + 1)) ∈ U₂ := by
      have hm := congrArg (· % 2) hsum
      rw [hmod U₁, hmod U₂] at hm
      by_cases h01 : (0 : Fin (n + 1)) ∈ U₁ <;> by_cases h02 : (0 : Fin (n + 1)) ∈ U₂ <;>
        simp_all
    by_cases h0 : (0 : Fin (n + 1)) ∈ U₁
    · have h0' : (0 : Fin (n + 1)) ∈ U₂ := h0iff.mp h0
      let U₁' : Finset (Fin n) := U₁.preimage Fin.succ (Fin.succ_injective n).injOn
      let U₂' : Finset (Fin n) := U₂.preimage Fin.succ (Fin.succ_injective n).injOn
      have hsum' : ∑ i ∈ U₁', (c i : ℕ) = ∑ i ∈ U₂', (c i : ℕ) := by
        have hsplit_sum (U : Finset (Fin (n + 1))) (h0U : (0 : Fin (n + 1)) ∈ U) :
            1 + 2 * ∑ i ∈ U.preimage Fin.succ (Fin.succ_injective n).injOn, (c i : ℕ) =
              ∑ v ∈ U, (d v : ℕ) := by
          have h := Finset.add_sum_erase U (fun v ↦ (d v : ℕ)) h0U
          rw [← hmap U, Finset.sum_map, hd_zero] at h
          have hmul : ∑ i ∈ U.preimage Fin.succ (Fin.succ_injective n).injOn, (d (emb i) : ℕ) =
              2 * ∑ i ∈ U.preimage Fin.succ (Fin.succ_injective n).injOn, (c i : ℕ) := by
            rw [Finset.mul_sum]; rfl
          simpa [hmul] using h
        have e1 : 1 + 2 * ∑ i ∈ U₁', (c i : ℕ) = ∑ v ∈ U₁, (d v : ℕ) := hsplit_sum U₁ h0
        have e2 : 1 + 2 * ∑ i ∈ U₂', (c i : ℕ) = ∑ v ∈ U₂, (d v : ℕ) := hsplit_sum U₂ h0'
        omega
      have hconn_top (U : Finset (Fin n)) (hU : U.Nonempty) :
          ((⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n))).Connected := by
        have : Nonempty (U : Set (Fin n)) := hU.coe_sort
        have htop : (⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n)) = ⊤ := by
          ext ⟨a, _⟩ ⟨b, _⟩; simp
        exact htop ▸ connected_top
      have hU'eq : U₁' = U₂' := by
        by_cases he1 : U₁'.Nonempty
        · have he2 : U₂'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp only [hemp, Finset.sum_empty] at hsum'
            obtain ⟨i₀, hi₀⟩ := he1
            have := le_trans (c i₀).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hi₀)
            omega
          exact isSSD_iff.mp hcSSD (hconn_top U₁' he1) (hconn_top U₂' he2) hsum'
        · rw [Finset.not_nonempty_iff_eq_empty] at he1
          have he2 : U₂' = ∅ := by
            by_contra hne2
            obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
            simp only [he1, Finset.sum_empty] at hsum'
            have := le_trans (c i₀).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hi₀)
            omega
          exact he1.trans he2.symm
      have he1 := congrArg (Finset.map emb) hU'eq
      rw [hmap U₁, hmap U₂] at he1
      rw [← Finset.insert_erase h0, ← Finset.insert_erase h0', he1]
    · have h0' : (0 : Fin (n + 1)) ∉ U₂ := fun h ↦ h0 (h0iff.mpr h)
      have hsing (U : Finset (Fin (n + 1)))
          (hU : ((starGraph (0 : Fin (n + 1))).induce (U : Set (Fin (n + 1)))).Connected)
          (h0U : (0 : Fin (n + 1)) ∉ U) : ∃ i : Fin n, U = {i.succ} := by
        obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
        have hv0 : v ≠ 0 := fun h ↦ h0U (h ▸ hv)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv0
        refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu ↦ ?_⟩⟩
        by_contra hne
        obtain ⟨w⟩ := hU.preconnected ⟨u, hu⟩ ⟨i.succ, hv⟩
        obtain ⟨⟨y, hy⟩, hadj, _⟩ := w.exists_eq_cons_of_ne (by simp [hne])
        simp only [induce_adj, starGraph_adj] at hadj
        rcases hadj.2 with h | h
        · exact h0U (h ▸ hu)
        · exact h0U (h ▸ hy)
      obtain ⟨i₁, rfl⟩ := hsing U₁ h₁ h0
      obtain ⟨i₂, rfl⟩ := hsing U₂ h₂ h0'
      have hc_eq : (c i₁ : ℕ) = (c i₂ : ℕ) := by
        simp only [Finset.sum_singleton, hd_succ] at hsum
        omega
      have hi_eq := Finset.singleton_injective (isSSD_iff.mp hcSSD
        (connected_induce_singleton _ i₁) (connected_induce_singleton _ i₂)
        (by simpa using hc_eq))
      rw [hi_eq]
  refine hdSSD.minSSDMax_le_of_forall_le fun v ↦ ?_
  cases v using Fin.cases with
  | zero =>
    change 1 ≤ 2 * minSSDMax (⊤ : SimpleGraph (Fin n))
    omega
  | succ i =>
    change 2 * (c i : ℕ) ≤ 2 * minSSDMax (⊤ : SimpleGraph (Fin n))
    have := Finset.le_sup (f := fun u ↦ (c u : ℕ)) (Finset.mem_univ i)
    omega

/-- For every `n : ℕ`, `m(P_n) ≤ m(C_n)`. -/
theorem minSSDMax_pathGraph_le_cycleGraph (n : ℕ) :
    minSSDMax (pathGraph n) ≤ minSSDMax (cycleGraph n) :=
  minSSDMax_mono pathGraph_le_cycleGraph

/-- For every `n : ℕ`, `m(P_{n - 1}) ≤ m(P_n)`. -/
theorem minSSDMax_pathGraph_pred_le (n : ℕ) :
    minSSDMax (pathGraph (n - 1)) ≤ minSSDMax (pathGraph n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let f : pathGraph (n - 1) ↪g pathGraph n :=
      { toFun := Fin.castLE (by omega)
        inj' := Fin.castLE_injective (by omega)
        map_rel_iff' := by
          intro a b
          simp [pathGraph_adj] }
    exact minSSDMax_le_of_copy f.toCopy

private lemma connected_complement_cycleGraph_of_last_mem {k : ℕ}
    {U : Finset (Fin (k + 1))}
    (hU : ((cycleGraph (k + 1)).induce (U : Set (Fin (k + 1)))).Connected)
    (hlast : Fin.last k ∈ U) {W' : Finset (Fin k)}
    (hW' : W' = (Finset.univ \ U).preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
    (hWne : W'.Nonempty) :
    ((pathGraph k).induce (W' : Set (Fin k))).Connected := by
  let a : Fin k := W'.min' hWne
  let b : Fin k := W'.max' hWne
  have ha : a ∈ W' := W'.min'_mem hWne
  have hb : b ∈ W' := W'.max'_mem hWne
  have hab : a ≤ b := W'.min'_le b hb
  have haU : a.castSucc ∉ U := by
    have : a.castSucc ∈ Finset.univ \ U := by simpa [hW'] using ha
    exact (Finset.mem_sdiff.mp this).2
  have hbU : b.castSucc ∉ U := by
    have : b.castSucc ∈ Finset.univ \ U := by simpa [hW'] using hb
    exact (Finset.mem_sdiff.mp this).2
  have hIcc : W' = Finset.Icc a b := by
    ext m
    simp only [Finset.mem_Icc]
    constructor
    · intro hm
      exact ⟨W'.min'_le m hm, W'.le_max' m hm⟩
    · rintro ⟨ham, hmb⟩
      by_contra hm
      have hmU : m.castSucc ∈ U := by
        by_contra hmU'
        rw [hW', Finset.mem_preimage, Finset.mem_sdiff] at hm
        exact hm ⟨Finset.mem_univ _, hmU'⟩
      have hm_gt : a < m := lt_of_le_of_ne ham (fun h ↦ hm (h ▸ ha))
      have hm_lt : m < b := lt_of_le_of_ne hmb (fun h ↦ hm (h.symm ▸ hb))
      obtain ⟨w⟩ := hU.preconnected ⟨m.castSucc, hmU⟩ ⟨Fin.last k, hlast⟩
      let w' : (cycleGraph (k + 1)).Walk m.castSucc (Fin.last k) :=
        w.map (Embedding.induce (U : Set (Fin (k + 1)))).toHom
      let S : Set (Fin (k + 1)) := {x | a.val < x.val ∧ x.val < b.val}
      have hmS : m.castSucc ∈ S := ⟨hm_gt, hm_lt⟩
      have hlastS : Fin.last k ∉ S := by
        simp only [S, Set.mem_ofPred_eq, Fin.val_last, not_and, not_lt]
        intro _; omega
      obtain ⟨d, hd, hda, hdb⟩ := w'.exists_boundary_dart S hmS hlastS
      have hd_U : d.snd ∈ U := by
        have hsupp : d.snd ∈ (w.map (Embedding.induce (U : Set (Fin (k + 1)))).toHom).support :=
          w'.dart_snd_mem_support_of_mem_darts hd
        rw [Walk.support_map, List.mem_map] at hsupp
        rcases hsupp with ⟨⟨y, hy⟩, _, hyx⟩
        exact hyx ▸ hy
      have hfst_gt : a.val < d.fst.val := hda.1
      have hfst_lt : d.fst.val < b.val := hda.2
      have h1k : 1 < k + 1 := by omega
      have h1val : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt h1k
      have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj d.adj with hstep | hstep
      · have hval : d.snd.val = d.fst.val + 1 := by
          have := congrArg Fin.val hstep
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at this
          exact this
        have hnot : ¬ (a.val < d.snd.val ∧ d.snd.val < b.val) := hdb
        have hbe : d.snd = b.castSucc := Fin.ext (by simp; omega)
        exact hbU (hbe ▸ hd_U)
      · have hval : d.snd.val + 1 = d.fst.val := by
          have := congrArg Fin.val hstep
          rw [Fin.val_add, h1val] at this
          rcases Nat.lt_or_ge (d.snd.val + 1) (k + 1) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at this
            exact this.symm
          · have hlast' : d.snd.val = k := by omega
            have h0 : (d.snd.val + 1) % (k + 1) = 0 := by rw [hlast', Nat.mod_self]
            rw [h0] at this
            omega
        have hnot : ¬ (a.val < d.snd.val ∧ d.snd.val < b.val) := hdb
        have hae : d.snd = a.castSucc := Fin.ext (by simp; omega)
        exact haU (hae ▸ hd_U)
  exact connected_induce_pathGraph_iff.mpr ⟨a, b, hab, hIcc⟩

private lemma connected_preimage_castSucc_cycleGraph {k : ℕ}
    {U : Finset (Fin (k + 1))}
    (hU : ((cycleGraph (k + 1)).induce (U : Set (Fin (k + 1)))).Connected)
    (hnot : Fin.last k ∉ U) :
    ((pathGraph k).induce
      ((U.preimage Fin.castSucc (Fin.castSucc_injective k).injOn : Finset (Fin k)) :
        Set (Fin k))).Connected := by
  let U' : Finset (Fin k) := U.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
  have hinj : ∀ a b : Fin k, (cycleGraph (k + 1)).Adj a.castSucc b.castSucc ↔
      (pathGraph k).Adj a b := by
    intro a b
    have halt : a.val < k := a.isLt
    have hblt : b.val < k := b.isLt
    have hk1 : 1 < k + 1 := by omega
    have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
    constructor
    · intro hadj
      have hne : a ≠ b := fun h ↦ hadj.ne (congrArg Fin.castSucc h)
      have h1val : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt hk1
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · have : b.val = a.val + 1 := by
          have hv := congrArg Fin.val h
          rw [Fin.val_castSucc, Fin.val_add, Fin.val_castSucc, h1val,
            Nat.mod_eq_of_lt (by omega)] at hv
          exact hv
        simp [pathGraph_adj, this]
      · have : a.val = b.val + 1 := by
          have hv := congrArg Fin.val h
          rw [Fin.val_castSucc, Fin.val_add, Fin.val_castSucc, h1val,
            Nat.mod_eq_of_lt (by omega)] at hv
          exact hv
        simp [pathGraph_adj, this]
    · intro hadj
      exact pathGraph_le_cycleGraph (by simpa [pathGraph_adj] using hadj)
  have eIso : (cycleGraph (k + 1)).induce (U : Set (Fin (k + 1))) ≃g
      (pathGraph k).induce (U' : Set (Fin k)) :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨v.val, by
          have hvne : v ≠ Fin.last k := fun h ↦ hnot (h ▸ hv)
          exact Nat.lt_of_le_of_ne (Fin.is_le v) (fun h ↦ hvne (Fin.ext h))⟩, by
          rw [Finset.mem_coe]
          dsimp [U']
          rw [Finset.mem_preimage]
          exact hv⟩
      invFun := fun ⟨i, hi⟩ ↦
        ⟨i.castSucc, (Finset.mem_preimage (f := Fin.castSucc)
          (hf := (Fin.castSucc_injective k).injOn)).mp (Finset.mem_coe.mp hi)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        have hune : u ≠ Fin.last k := fun h ↦ hnot (h ▸ hu)
        have hvne : v ≠ Fin.last k := fun h ↦ hnot (h ▸ hv)
        let u' : Fin k := ⟨u.val, Nat.lt_of_le_of_ne (Fin.is_le u) (fun h ↦ hune (Fin.ext h))⟩
        let v' : Fin k := ⟨v.val, Nat.lt_of_le_of_ne (Fin.is_le v) (fun h ↦ hvne (Fin.ext h))⟩
        change (pathGraph k).Adj u' v' ↔ (cycleGraph (k + 1)).Adj u v
        have hu' : u'.castSucc = u := Fin.ext rfl
        have hv' : v'.castSucc = v := Fin.ext rfl
        rw [← hinj u' v', hu', hv'] }
  exact (Iso.connected_iff eIso).mp hU

/-- For `2 ≤ n`, `m(C_n) ≤ 2 * m(P_{n - 1})`. -/
theorem minSSDMax_cycleGraph_le_two_mul_pathGraph_pred {n : ℕ} (hn : 2 ≤ n) :
    minSSDMax (cycleGraph n) ≤ 2 * minSSDMax (pathGraph (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  change minSSDMax (cycleGraph (k + 1)) ≤ 2 * minSSDMax (pathGraph k)
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  obtain ⟨c, hcSSD, hcsup⟩ := exists_isSSD_sup_eq_minSSDMax (pathGraph k)
  have hM1 : 1 ≤ minSSDMax (pathGraph k) := minSSDMax_pos (pathGraph k)
  let p : Fin k → ℕ+ := fun i ↦ ⟨2 * (c i : ℕ), by have := (c i).pos; omega⟩
  let d : Fin (k + 1) → ℕ+ := Fin.snoc p 1
  have hd_last : (d (Fin.last k) : ℕ) = 1 :=
    congrArg (fun x : ℕ+ ↦ (x : ℕ)) (@Fin.snoc_last k (fun _ ↦ ℕ+) 1 p)
  have hd_cast : ∀ i : Fin k, (d i.castSucc : ℕ) = 2 * (c i : ℕ) := fun i ↦
    congrArg (fun x : ℕ+ ↦ (x : ℕ)) (@Fin.snoc_castSucc k (fun _ ↦ ℕ+) 1 p i)
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hmap (U : Finset (Fin (k + 1))) :
      (U.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).map emb =
        U.erase (Fin.last k) := by
    ext v
    cases v using Fin.lastCases with
    | last =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false, not_exists,
        not_and, emb]
      exact fun i _ h ↦ (Fin.castSucc_lt_last i).ne h
    | cast j =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
        Finset.mem_erase, ne_eq, (Fin.castSucc_lt_last j).ne, not_false_eq_true, true_and, emb]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ Fin.castSucc_injective k hij ▸ hi, fun hj ↦ ⟨j, hj, rfl⟩⟩
  have hdSSD : IsSSD (cycleGraph (k + 1)) d := by
    rw [isSSD_iff]
    intro U₁ U₂ h₁ h₂ hsum
    have hmod (U : Finset (Fin (k + 1))) :
        (∑ v ∈ U, (d v : ℕ)) % 2 = if Fin.last k ∈ U then 1 else 0 := by
      let U' := U.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
      have hsplit : ∑ v ∈ U.erase (Fin.last k), (d v : ℕ) = ∑ i ∈ U', 2 * (c i : ℕ) := by
        rw [← hmap U, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ hd_cast i
      by_cases h0 : Fin.last k ∈ U
      · have heq := Finset.add_sum_erase U (fun v ↦ (d v : ℕ)) h0
        rw [hd_last, hsplit, ← Finset.mul_sum] at heq
        rw [← heq]
        simp only [h0, ↓reduceIte]
        omega
      · have heq : U.erase (Fin.last k) = U := Finset.erase_eq_of_notMem h0
        rw [heq] at hsplit
        rw [hsplit, ← Finset.mul_sum]
        simp only [h0, ↓reduceIte]
        omega
    have hlast_iff : Fin.last k ∈ U₁ ↔ Fin.last k ∈ U₂ := by
      have hm := congrArg (· % 2) hsum
      rw [hmod U₁, hmod U₂] at hm
      by_cases h01 : Fin.last k ∈ U₁ <;> by_cases h02 : Fin.last k ∈ U₂ <;> simp_all
    by_cases hlast : Fin.last k ∈ U₁
    · have hlast' : Fin.last k ∈ U₂ := hlast_iff.mp hlast
      let W₁ : Finset (Fin k) :=
        (Finset.univ \ U₁).preimage Fin.castSucc (Fin.castSucc_injective k).injOn
      let W₂ : Finset (Fin k) :=
        (Finset.univ \ U₂).preimage Fin.castSucc (Fin.castSucc_injective k).injOn
      have htot (U : Finset (Fin (k + 1))) (hlu : Fin.last k ∈ U) :
          ∑ v ∈ U, (d v : ℕ) +
            2 * ∑ i ∈ (Finset.univ \ U).preimage Fin.castSucc
              (Fin.castSucc_injective k).injOn, (c i : ℕ) =
            ∑ v : Fin (k + 1), (d v : ℕ) := by
        have hcomp : ∑ v ∈ Finset.univ \ U, (d v : ℕ) + ∑ v ∈ U, (d v : ℕ) =
            ∑ v : Fin (k + 1), (d v : ℕ) := Finset.sum_sdiff (Finset.subset_univ U)
        have heqW : (Finset.univ \ U).erase (Fin.last k) = Finset.univ \ U :=
          Finset.erase_eq_of_notMem (by simp [hlu])
        have hsW : ∑ v ∈ Finset.univ \ U, (d v : ℕ) =
            2 * ∑ i ∈ (Finset.univ \ U).preimage Fin.castSucc
              (Fin.castSucc_injective k).injOn, (c i : ℕ) := by
          conv_lhs => rw [← heqW, ← hmap (Finset.univ \ U), Finset.sum_map]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hd_cast i
        omega
      have hsumW : ∑ i ∈ W₁, (c i : ℕ) = ∑ i ∈ W₂, (c i : ℕ) := by
        have e1 : ∑ v ∈ U₁, (d v : ℕ) + 2 * ∑ i ∈ W₁, (c i : ℕ) =
            ∑ v : Fin (k + 1), (d v : ℕ) := htot U₁ hlast
        have e2 : ∑ v ∈ U₂, (d v : ℕ) + 2 * ∑ i ∈ W₂, (c i : ℕ) =
            ∑ v : Fin (k + 1), (d v : ℕ) := htot U₂ hlast'
        omega
      have hWeq : W₁ = W₂ := by
        by_cases hw1 : W₁.Nonempty
        · have hw2 : W₂.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp only [hemp, Finset.sum_empty] at hsumW
            obtain ⟨i₀, hi₀⟩ := hw1
            have := le_trans (c i₀).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hi₀)
            omega
          exact isSSD_iff.mp hcSSD (connected_complement_cycleGraph_of_last_mem h₁ hlast rfl hw1)
            (connected_complement_cycleGraph_of_last_mem h₂ hlast' rfl hw2) hsumW
        · rw [Finset.not_nonempty_iff_eq_empty] at hw1
          have hw2 : W₂ = ∅ := by
            by_contra hne2
            obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
            simp only [hw1, Finset.sum_empty] at hsumW
            have := le_trans (c i₀).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hi₀)
            omega
          exact hw1.trans hw2.symm
      have he1 := congrArg (Finset.map emb) hWeq
      rw [hmap (Finset.univ \ U₁), hmap (Finset.univ \ U₂),
        Finset.erase_eq_of_notMem (by simp [hlast]),
        Finset.erase_eq_of_notMem (by simp [hlast'])] at he1
      ext v
      have := congrArg (v ∈ ·) he1
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, eq_iff_iff, not_iff_not] at this
      exact this
    · have hlast' : Fin.last k ∉ U₂ := fun h ↦ hlast (hlast_iff.mpr h)
      let U₁' : Finset (Fin k) :=
        U₁.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
      let U₂' : Finset (Fin k) :=
        U₂.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
      have hsum' : ∑ i ∈ U₁', (c i : ℕ) = ∑ i ∈ U₂', (c i : ℕ) := by
        have e1 : ∑ v ∈ U₁, (d v : ℕ) = 2 * ∑ i ∈ U₁', (c i : ℕ) := by
          rw [← Finset.erase_eq_of_notMem hlast, ← hmap U₁, Finset.sum_map, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hd_cast i
        have e2 : ∑ v ∈ U₂, (d v : ℕ) = 2 * ∑ i ∈ U₂', (c i : ℕ) := by
          rw [← Finset.erase_eq_of_notMem hlast', ← hmap U₂, Finset.sum_map, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hd_cast i
        omega
      have hU'eq := isSSD_iff.mp hcSSD (connected_preimage_castSucc_cycleGraph h₁ hlast)
        (connected_preimage_castSucc_cycleGraph h₂ hlast') hsum'
      have he1 := congrArg (Finset.map emb) hU'eq
      rwa [hmap U₁, hmap U₂, Finset.erase_eq_of_notMem hlast,
        Finset.erase_eq_of_notMem hlast'] at he1
  refine hdSSD.minSSDMax_le_of_forall_le fun v ↦ ?_
  cases v using Fin.lastCases with
  | last =>
    rw [hd_last]
    omega
  | cast i =>
    rw [hd_cast i]
    have := Finset.le_sup (f := fun u ↦ (c u : ℕ)) (Finset.mem_univ i)
    omega

/-- Combined comparison bounds for `2 ≤ n`:
`m(K_n) ≤ m(S_{n + 1}) ≤ 2 * m(K_n)` and `m(P_n) ≤ m(C_n) ≤ 2 * m(P_{n - 1}) ≤ 2 * m(P_n)`. -/
theorem minSSDMax_starGraph_and_cycleGraph_bounds {n : ℕ} (hn : 2 ≤ n) :
    (minSSDMax (⊤ : SimpleGraph (Fin n)) ≤ minSSDMax (starGraph (0 : Fin (n + 1))) ∧
      minSSDMax (starGraph (0 : Fin (n + 1))) ≤ 2 * minSSDMax (⊤ : SimpleGraph (Fin n))) ∧
    (minSSDMax (pathGraph n) ≤ minSSDMax (cycleGraph n) ∧
      minSSDMax (cycleGraph n) ≤ 2 * minSSDMax (pathGraph (n - 1)) ∧
      2 * minSSDMax (pathGraph (n - 1)) ≤ 2 * minSSDMax (pathGraph n)) :=
  ⟨⟨minSSDMax_top_le_starGraph n, minSSDMax_starGraph_le_two_mul_top (by omega)⟩,
    ⟨minSSDMax_pathGraph_le_cycleGraph n,
      minSSDMax_cycleGraph_le_two_mul_pathGraph_pred hn,
      Nat.mul_le_mul_left 2 (minSSDMax_pathGraph_pred_le n)⟩⟩

end StarAndCycleBounds

end Papers.arxiv_2507_10114

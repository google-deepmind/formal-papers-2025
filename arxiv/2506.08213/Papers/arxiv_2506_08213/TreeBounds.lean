module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2506_08213.Indices
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.SimpleGraph.MultiStar
import Papers.arxiv_2506_08213.TotalSigmaBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Bounds for Albertson, Sigma, and Total Sigma Indices on Trees

Formalization of **Lemma 2.4** and **Lemma 2.5 (`\label{lem2}`, repaired)** in
Section 2 (`\section{Preliminaries}\label{sec2}`) of Hamoud and Kornosov (`arXiv:2506.08213v3`):

1. **Lemma 2.4**: Exact Albertson index $\mathrm{irr}(S_n) = (n - 2)(n - 1)$
   of the star graph, sharp tree upper bound $\mathrm{irr}(T) \le (n - 2)(n - 1)$, and unique
   extremality of $S_n$ among all trees of order $n \ge 3$ (in both `albertsonIndex` and canonical
   `SimpleGraph.albertsonIrregularity` forms).
2. **Lemma 2.5 (`\label{lem2}`, repaired)**: Exact $\sigma$-index
   $\sigma(S_n) = (n - 1)(n - 2)^2$ and total $\sigma$-index $\sigma_t(S_n) = (n - 1)(n - 2)^2$
   of the star graph, sharp tree upper bounds $\sigma(T), \sigma_t(T) \le (n - 1)(n - 2)^2$,
   unique extremality of $S_n$ for $\sigma$ on trees of order $n \ge 3$, exact vanishing
   $\sigma(T) = 0$ on $2$-vertex trees ($\sigma(P_2) = 0$), and sharp lower bound $\sigma(T) \ge 2$
   ($\sigma(P_n) = 2$) on trees of order $n \ge 3$ (in both `sigmaIndex` / `totalSigmaIndex` and
   canonical `SimpleGraph.sigmaIrregularity` / `SimpleGraph.sigmaTotalIrregularity` forms).

## Main declarations

- **Star and path evaluations**:
  `Papers.arxiv_2506_08213.albertsonIndex_starGraph`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_starGraph`,
  `Papers.arxiv_2506_08213.sigmaIndex_starGraph`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_starGraph`,
  `Papers.arxiv_2506_08213.totalSigmaIndex_starGraph`,
  `Papers.arxiv_2506_08213.sigmaTotalIrregularity_starGraph`,
  `Papers.arxiv_2506_08213.sigmaIndex_pathGraph_two`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_pathGraph_two`,
  `Papers.arxiv_2506_08213.sigmaIndex_pathGraph_of_three_le`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_pathGraph_of_three_le`.
- **Tree bounds and extremality**:
  `Papers.arxiv_2506_08213.IsTree.albertsonIndex_le`,
  `Papers.arxiv_2506_08213.IsTree.albertsonIrregularity_le`,
  `Papers.arxiv_2506_08213.IsTree.albertsonIndex_eq_iff_nonempty_iso_starGraph`,
  `Papers.arxiv_2506_08213.IsTree.albertsonIrregularity_eq_iff_nonempty_iso_starGraph`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIndex_le`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIrregularity_le`,
  `Papers.arxiv_2506_08213.IsTree.totalSigmaIndex_le`,
  `Papers.arxiv_2506_08213.IsTree.sigmaTotalIrregularity_le`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIndex_eq_zero_of_card_eq_two`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIrregularity_eq_zero_of_card_eq_two`,
  `Papers.arxiv_2506_08213.IsTree.two_le_sigmaIndex`,
  `Papers.arxiv_2506_08213.IsTree.two_le_sigmaIrregularity`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIndex_eq_iff_nonempty_iso_starGraph`,
  `Papers.arxiv_2506_08213.IsTree.sigmaIrregularity_eq_iff_nonempty_iso_starGraph`.

## Formalization notes

Lemma 2.5 writes $\sigma_{\max}(\mathcal{T}) = (n - 1)(n - 2)$ for $n \ge 3$
(and $\sigma_{\max}(T) = n - 2$ at `main.tex:151`), omitting the exponent $2$ on $(n - 2)$ (the
sharp maximum is $(n - 1)(n - 2)^2$). See `Papers/arxiv_2506_08213/README.md`
(`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_08213

/-! ### 1. Exact Irregularity Evaluations on Stars and Paths -/

section TreeExtremals

/-- Exact Albertson irregularity of the star graph $S_n$ (`starGraph r` on `Fin n`, $n \ge 1$):
$$\mathrm{irr}(S_n) = (n - 2)(n - 1).$$ -/
theorem albertsonIndex_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    albertsonIndex (starGraph r) = (n - 2) * (n - 1) := by
  have h2 := two_mul_albertsonIndex (starGraph r)
  have hsplit : ∑ u : Fin n, ∑ v ∈ (starGraph r).neighborFinset u,
      edgeImbalance (starGraph r) s(u, v) =
      (∑ v ∈ (starGraph r).neighborFinset r, edgeImbalance (starGraph r) s(r, v)) +
      ∑ u ∈ Finset.univ.erase r,
        ∑ v ∈ (starGraph r).neighborFinset u, edgeImbalance (starGraph r) s(u, v) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
  have hcenter : ∑ v ∈ (starGraph r).neighborFinset r, edgeImbalance (starGraph r) s(r, v) =
      (n - 1) * (n - 2) := by
    have hcard : ((starGraph r).neighborFinset r).card = n - 1 := by
      rw [card_neighborFinset_eq_degree, degree_starGraph_center, Fintype.card_fin]
    have hterm : ∀ v ∈ (starGraph r).neighborFinset r,
        edgeImbalance (starGraph r) s(r, v) = n - 2 := fun v hv ↦ by
      have hvr : v ≠ r := ((mem_neighborFinset _ _ _).mp hv).ne'
      rw [edgeImbalance_mk, degree_starGraph_center, degree_starGraph_of_ne_center hvr,
        Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, smul_eq_mul]
  have hleaves : ∑ u ∈ Finset.univ.erase r,
      ∑ v ∈ (starGraph r).neighborFinset u, edgeImbalance (starGraph r) s(u, v) =
      (n - 1) * (n - 2) := by
    have hterm : ∀ u ∈ Finset.univ.erase r,
        (∑ v ∈ (starGraph r).neighborFinset u, edgeImbalance (starGraph r) s(u, v)) = n - 2 := by
      intro u hu
      have hur : u ≠ r := Finset.ne_of_mem_erase hu
      have hnb : (starGraph r).neighborFinset u = {r} := by
        ext v
        simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_left hur, fun h ↦ ⟨fun heq ↦ hur (heq.trans h), Or.inr h⟩⟩
      rw [hnb, Finset.sum_singleton, edgeImbalance_mk, degree_starGraph_center,
        degree_starGraph_of_ne_center hur, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [edgeImbalance_mk] at hsplit hcenter hleaves
  have h2' : 2 * albertsonIndex (starGraph r) = (n - 1) * (n - 2) + (n - 1) * (n - 2) := by
    rw [h2, hsplit, hcenter, hleaves]
  have hcomm : (n - 1) * (n - 2) = (n - 2) * (n - 1) := Nat.mul_comm _ _
  omega

/-- Exact $\sigma$-index of the star graph $S_n$ (`starGraph r` on `Fin n`, $n \ge 1$):
$$\sigma(S_n) = (n - 1)(n - 2)^2.$$ -/
theorem sigmaIndex_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    sigmaIndex (starGraph r) = (n - 1) * (n - 2) ^ 2 := by
  have h2 := two_mul_sigmaIndex (starGraph r)
  have hsplit : ∑ u : Fin n, ∑ v ∈ (starGraph r).neighborFinset u,
      edgeSqImbalance (starGraph r) s(u, v) =
      (∑ v ∈ (starGraph r).neighborFinset r, edgeSqImbalance (starGraph r) s(r, v)) +
      ∑ u ∈ Finset.univ.erase r,
        ∑ v ∈ (starGraph r).neighborFinset u, edgeSqImbalance (starGraph r) s(u, v) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
  have hcenter : ∑ v ∈ (starGraph r).neighborFinset r, edgeSqImbalance (starGraph r) s(r, v) =
      (n - 1) * (n - 2) ^ 2 := by
    have hcard : ((starGraph r).neighborFinset r).card = n - 1 := by
      rw [card_neighborFinset_eq_degree, degree_starGraph_center, Fintype.card_fin]
    have hterm : ∀ v ∈ (starGraph r).neighborFinset r,
        edgeSqImbalance (starGraph r) s(r, v) = (n - 2) ^ 2 := fun v hv ↦ by
      have hvr : v ≠ r := ((mem_neighborFinset _ _ _).mp hv).ne'
      rw [edgeSqImbalance_mk, degree_starGraph_center, degree_starGraph_of_ne_center hvr,
        Fintype.card_fin]
      have : n - 1 - 1 + (1 - (n - 1)) = n - 2 := by omega
      rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, smul_eq_mul]
  have hleaves : ∑ u ∈ Finset.univ.erase r,
      ∑ v ∈ (starGraph r).neighborFinset u, edgeSqImbalance (starGraph r) s(u, v) =
      (n - 1) * (n - 2) ^ 2 := by
    have hterm : ∀ u ∈ Finset.univ.erase r,
        (∑ v ∈ (starGraph r).neighborFinset u, edgeSqImbalance (starGraph r) s(u, v)) =
          (n - 2) ^ 2 := by
      intro u hu
      have hur : u ≠ r := Finset.ne_of_mem_erase hu
      have hnb : (starGraph r).neighborFinset u = {r} := by
        ext v
        simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_left hur, fun h ↦ ⟨fun heq ↦ hur (heq.trans h), Or.inr h⟩⟩
      rw [hnb, Finset.sum_singleton, edgeSqImbalance_mk, degree_starGraph_center,
        degree_starGraph_of_ne_center hur, Fintype.card_fin]
      have : 1 - (n - 1) + (n - 1 - 1) = n - 2 := by omega
      rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [edgeSqImbalance_mk] at hsplit hcenter hleaves
  have h2' : 2 * sigmaIndex (starGraph r) = (n - 1) * (n - 2) ^ 2 + (n - 1) * (n - 2) ^ 2 := by
    rw [h2, hsplit, hcenter, hleaves]
  omega

/-- Exact total $\sigma$-index of the star graph $S_n$ (`starGraph r` on `Fin n`, $n \ge 1$):
$$\sigma_t(S_n) = (n - 1)(n - 2)^2.$$ -/
theorem totalSigmaIndex_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    totalSigmaIndex (starGraph r) = (n - 1) * (n - 2) ^ 2 := by
  have hvar := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub (starGraph r)
  rw [Fintype.card_fin] at hvar
  have hsum_deg : ∑ v : Fin n, ((starGraph r).degree v : ℤ) = 2 * ((n : ℤ) - 1) := by
    have h1 : ∑ v : Fin n, (starGraph r).degree v = 2 * (n - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), degree_starGraph_center,
        Fintype.card_fin]
      have hleaves : ∑ v ∈ Finset.univ.erase r, (starGraph r).degree v = n - 1 := by
        have hterm : ∀ v ∈ Finset.univ.erase r, (starGraph r).degree v = 1 := fun v hv ↦
          degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      rw [hleaves]
      ring
    zify [hn] at h1
    exact h1
  have hsum_sq : ∑ v : Fin n, ((starGraph r).degree v : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) := by
    have h1 : ∑ v : Fin n, (starGraph r).degree v ^ 2 = n * (n - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), degree_starGraph_center,
        Fintype.card_fin]
      have hleaves : ∑ v ∈ Finset.univ.erase r, (starGraph r).degree v ^ 2 = n - 1 := by
        have hterm : ∀ v ∈ Finset.univ.erase r, (starGraph r).degree v ^ 2 = 1 := fun v hv ↦ by
          rw [degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv)]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      rw [hleaves]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel]
      ring
    zify [hn] at h1
    exact h1
  rw [hsum_deg, hsum_sq] at hvar
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num at hvar
    have h0 : totalSigmaIndex (starGraph r) = 0 := by exact_mod_cast hvar
    rw [h0]
    norm_num
  · have hz : (totalSigmaIndex (starGraph r) : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 := by
      rw [hvar]
      ring
    have hcast : ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 = (((n - 1) * (n - 2) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hn, Nat.cast_sub (by omega : 2 ≤ n)]
      rfl
    rw [hcast] at hz
    exact_mod_cast hz

/-- Exact $\sigma$-index of the $2$-vertex path graph $P_2 \cong K_2$: $\sigma(P_2) = 0$. -/
theorem sigmaIndex_pathGraph_two : sigmaIndex (pathGraph 2) = 0 := by
  have h0 : (pathGraph 2).IsRegularOfDegree 1 := by
    intro v
    fin_cases v
    · have hnb : (pathGraph 2).neighborFinset 0 = {1} := by
        ext j; fin_cases j <;> simp [pathGraph_adj]
      rw [← card_neighborFinset_eq_degree]
      change ((pathGraph 2).neighborFinset 0).card = 1
      rw [hnb, Finset.card_singleton]
    · have hnb : (pathGraph 2).neighborFinset 1 = {0} := by
        ext j; fin_cases j <;> simp [pathGraph_adj]
      rw [← card_neighborFinset_eq_degree]
      change ((pathGraph 2).neighborFinset 1).card = 1
      rw [hnb, Finset.card_singleton]
  exact sigmaIndex_eq_zero_of_isRegularOfDegree h0

/-- Exact $\sigma$-index of the path graph $P_n$ on $n \ge 3$ vertices: $\sigma(P_n) = 2$,
attaining the sharp lower bound $\sigma_{\min}(\mathcal{T}_n) = 2$ of Lemma 2.5. -/
theorem sigmaIndex_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    sigmaIndex (pathGraph n) = 2 := by
  have h2 := two_mul_sigmaIndex (pathGraph n)
  have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
    have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
      ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdeglast : (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
    have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
      ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdegint : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → (pathGraph n).degree i = 2 := by
    intro i hi0 hir
    have hnb : (pathGraph n).neighborFinset i =
        {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
      ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
  have hsum_u : ∀ u : Fin n,
      (∑ v ∈ (pathGraph n).neighborFinset u, edgeSqImbalance (pathGraph n) s(u, v)) =
      if u.val = 0 ∨ u.val + 1 = n then 1
      else (if u.val = 1 then 1 else 0) + (if u.val + 2 = n then 1 else 0) := by
    intro u
    have hult : u.val < n := u.isLt
    by_cases hu0 : u.val = 0
    · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu_eq]
      have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
        ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
      rw [hnb, Finset.sum_singleton, edgeSqImbalance_mk, hdeg0,
        hdegint ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      simp only [Nat.reduceSubDiff, zero_add, pow_two, mul_one, ↓reduceIte, true_or]
    · by_cases hulast : u.val + 1 = n
      · have hu_eq : u = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
        rw [hu_eq]
        have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
          ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
        rw [hnb, Finset.sum_singleton, edgeSqImbalance_mk, hdeglast,
          hdegint ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        dsimp only
        simp only [Nat.reduceSubDiff, zero_add, one_pow]
        split_ifs with h1 <;> omega
      · have hnb : (pathGraph n).neighborFinset u =
            {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
          ext j; simp [pathGraph_adj, Fin.ext_iff]; omega
        rw [hnb, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h),
          edgeSqImbalance_mk, edgeSqImbalance_mk, hdegint u (by omega) (by omega)]
        by_cases hu1 : u.val = 1
        · by_cases hu2 : u.val + 2 = n
          · have hpred : (⟨u.val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hsucc : (⟨u.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hpred, hsucc, hdeg0, hdeglast]
            simp only [Nat.reduceSubDiff, add_zero, one_pow]
            split_ifs <;> omega
          · have hpred : (⟨u.val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hpred, hdeg0,
              hdegint ⟨u.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            simp only [Nat.reduceSubDiff, add_zero, one_pow]
            split_ifs <;> omega
        · by_cases hu2 : u.val + 2 = n
          · have hsucc : (⟨u.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hsucc, hdeglast,
              hdegint ⟨u.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            simp only [Nat.reduceSubDiff, add_zero, one_pow]
            split_ifs <;> omega
          · rw [hdegint ⟨u.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
              hdegint ⟨u.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            simp only [Nat.sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow]
            split_ifs <;> omega
  simp only [edgeSqImbalance_mk] at hsum_u
  rw [Finset.sum_congr rfl fun u _ ↦ hsum_u u] at h2
  by_cases hn3 : n = 3
  · subst hn3
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h2
    norm_num at h2
    omega
  · have hsum_split : ∑ u : Fin n,
        (if u.val = 0 ∨ u.val + 1 = n then 1
         else (if u.val = 1 then 1 else 0) + (if u.val + 2 = n then 1 else 0)) =
        (Finset.univ.filter (fun u : Fin n ↦
          u.val = 0 ∨ u.val + 1 = n ∨ u.val = 1 ∨ u.val + 2 = n)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hult : u.val < n := u.isLt
      split_ifs <;> omega
    have hset : Finset.univ.filter (fun u : Fin n ↦
        u.val = 0 ∨ u.val + 1 = n ∨ u.val = 1 ∨ u.val + 2 = n) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    have hcard4 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} :
        Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]; omega
    rw [hsum_split, hset, hcard4] at h2
    omega

/-! ### 2. General Tree Bounds and Star Extremality -/

private lemma IsTree.degree_add_degree_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    T.degree u + T.degree v ≤ Fintype.card V := by
  classical
  have hdisj : Disjoint (T.neighborFinset u) (T.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [mem_neighborFinset] at hwu hwv
    exact hT.isAcyclic.cliqueFree_three {u, v, w}
      (is3Clique_triple_iff.mpr ⟨huv, hwu, hwv⟩)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

private lemma IsTree.edgeImbalance_le_card_sub_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeFinset) :
    edgeImbalance T e ≤ Fintype.card V - 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := mem_edgeFinset.mp he
    have hsum := IsTree.degree_add_degree_le_card hT huv
    have hdu : 1 ≤ T.degree u :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr huv⟩
    have hdv : 1 ≤ T.degree v :=
      Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huv.symm⟩
    rw [edgeImbalance_mk]
    omega

/-- **Lemma 2.4 (`\label{lem1}`, upper bound)**: Every finite tree $T$ on $n \ge 1$ vertices
satisfies
$$\mathrm{irr}(T) \le (n - 2)(n - 1).$$ -/
theorem IsTree.albertsonIndex_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    albertsonIndex T ≤ (Fintype.card V - 2) * (Fintype.card V - 1) := by
  have hedges : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  rw [albertsonIndex_def]
  calc
    ∑ e ∈ T.edgeFinset, edgeImbalance T e
      ≤ ∑ _e ∈ T.edgeFinset, (Fintype.card V - 2) :=
          Finset.sum_le_sum fun e he ↦ IsTree.edgeImbalance_le_card_sub_two hT he
    _ = T.edgeFinset.card * (Fintype.card V - 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (Fintype.card V - 2) * (Fintype.card V - 1) := by rw [hedges]; ring

/-- **Lemma 2.4 (`\label{lem1}`, Nasiri — unique extremality of the star graph)**:
A finite tree $T$ on $n \ge 3$ vertices attains $\mathrm{irr}(T) = (n - 2)(n - 1)$ if and
only if $T$ is isomorphic to the star graph $S_n$. -/
theorem IsTree.albertsonIndex_eq_iff_nonempty_iso_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    albertsonIndex T = (Fintype.card V - 2) * (Fintype.card V - 1) ↔
      ∃ r : V, Nonempty (T ≃g starGraph r) := by
  classical
  have hedges : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  constructor
  · intro heq
    have hsum_eq : ∑ e ∈ T.edgeFinset, edgeImbalance T e =
        ∑ _e ∈ T.edgeFinset, (Fintype.card V - 2) := by
      rw [← albertsonIndex_def, heq, Finset.sum_const, hedges, smul_eq_mul, mul_comm]
    have hall_max : ∀ e ∈ T.edgeFinset, edgeImbalance T e = Fintype.card V - 2 :=
      (Finset.sum_eq_sum_iff_of_le fun e he ↦
        IsTree.edgeImbalance_le_card_sub_two hT he).mp hsum_eq
    have hedge_pos : 0 < T.edgeFinset.card := by rw [hedges]; omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hedge_pos
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := mem_edgeFinset.mp he₀
      have himb := hall_max s(u, v) he₀
      have hsum := IsTree.degree_add_degree_le_card hT huv
      have hdu : 1 ≤ T.degree u :=
        Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr huv⟩
      have hdv : 1 ≤ T.degree v :=
        Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huv.symm⟩
      rw [edgeImbalance_mk] at himb
      have hex_univ : ∃ r : V, T.degree r = Fintype.card V - 1 := by
        rcases le_total (T.degree u) (T.degree v) with h | h
        · exact ⟨v, by omega⟩
        · exact ⟨u, by omega⟩
      obtain ⟨r, hr_deg⟩ := hex_univ
      have hr_univ : T.IsUniversal r := by
        have hnb_eq : T.neighborFinset r = Finset.univ.erase r := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · have hrx : T.Adj r x := (mem_neighborFinset _ _ _).mp hx
            exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hrx).symm, Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
              card_neighborFinset_eq_degree, hr_deg]
        intro x hxr
        have hx_mem : x ∈ T.neighborFinset r := by
          rw [hnb_eq]
          exact Finset.mem_erase.mpr ⟨hxr.symm, Finset.mem_univ _⟩
        exact (mem_neighborFinset _ _ _).mp hx_mem
      have heq_star : T = starGraph r :=
        eq_starGraph_of_isUniversal_of_cliqueFree_three hr_univ hT.isAcyclic.cliqueFree_three
      exact ⟨r, ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := by rw [heq_star]; intro a b; rfl }⟩⟩
  · rintro ⟨r, ⟨e⟩⟩
    rw [Iso.albertsonIndex_eq e]
    let φ := Fintype.equivFin V
    have hiso_fin : starGraph r ≃g starGraph (φ r) :=
      { toEquiv := φ
        map_rel_iff' := by simp [starGraph_adj] }
    rw [Iso.albertsonIndex_eq hiso_fin, albertsonIndex_starGraph (by omega) (φ r)]

/-- **Lemma 2.5 (`\label{lem2}`, repaired sharp upper bound)**: Every finite tree $T$ on
$n \ge 1$ vertices satisfies
$$\sigma(T) \le (n - 1)(n - 2)^2.$$ -/
theorem IsTree.sigmaIndex_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    sigmaIndex T ≤ (Fintype.card V - 1) * (Fintype.card V - 2) ^ 2 := by
  have hedges : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  rw [sigmaIndex_def]
  have hterm : ∀ e ∈ T.edgeFinset, edgeSqImbalance T e ≤ (Fintype.card V - 2) ^ 2 := by
    intro e he
    have himb := IsTree.edgeImbalance_le_card_sub_two hT he
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeImbalance_mk] at himb
      rw [edgeSqImbalance_mk]
      exact Nat.pow_le_pow_left himb 2
  calc
    ∑ e ∈ T.edgeFinset, edgeSqImbalance T e
      ≤ ∑ _e ∈ T.edgeFinset, (Fintype.card V - 2) ^ 2 := Finset.sum_le_sum hterm
    _ = T.edgeFinset.card * (Fintype.card V - 2) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = (Fintype.card V - 1) * (Fintype.card V - 2) ^ 2 := by rw [hedges]

/-- **Lemma 2.5 (`\label{lem2}`, total $\sigma$-index upper bound for trees)**: Every finite
tree $T$ on $n \ge 1$ vertices satisfies
$$\sigma_t(T) \le (n - 1)(n - 2)^2.$$ -/
theorem IsTree.totalSigmaIndex_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    totalSigmaIndex T ≤ (Fintype.card V - 1) * (Fintype.card V - 2) ^ 2 := by
  classical
  set n := Fintype.card V
  have hne : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ n := Fintype.card_pos
  rcases eq_or_lt_of_le hn1 with hn_eq | hn2
  · have hdeg0 : ∀ v : V, T.degree v = 0 := fun v ↦ by
      have := T.degree_lt_card_verts v
      omega
    have hvar := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub T
    simp only [hdeg0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, sub_self] at hvar
    have h0 : totalSigmaIndex T = 0 := by exact_mod_cast hvar
    rw [h0]
    exact Nat.zero_le _
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    have hdeg_bounds : ∀ v : V, 1 ≤ T.degree v ∧ T.degree v ≤ n - 1 := fun v ↦ by
      refine ⟨?_, Nat.le_sub_one_of_lt (T.degree_lt_card_verts v)⟩
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ => exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hvu⟩
    have hedges : T.edgeFinset.card = n - 1 := by
      have := hT.card_edgeFinset
      omega
    have hsum_deg : (∑ v : V, (T.degree v : ℤ)) = 2 * ((n : ℤ) - 1) := by
      have hnat : ∑ v : V, T.degree v = 2 * (n - 1) := by
        rw [T.sum_degrees_eq_twice_card_edges, hedges]
      zify [hn1] at hnat
      exact hnat
    have hsum_sq : (∑ v : V, (T.degree v : ℤ) ^ 2) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
      have hpt : ∀ v : V,
          (T.degree v : ℤ) ^ 2 ≤ (n : ℤ) * (T.degree v : ℤ) - ((n : ℤ) - 1) := by
        intro v
        obtain ⟨h1, _⟩ := hdeg_bounds v
        have hz1 : (1 : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast h1
        have hz2 : (T.degree v : ℤ) + 1 ≤ (n : ℤ) := by
          exact_mod_cast (by omega : T.degree v + 1 ≤ n)
        nlinarith [mul_nonneg (sub_nonneg.mpr hz1)
          (by linarith : 0 ≤ (n : ℤ) - 1 - (T.degree v : ℤ))]
      calc ∑ v : V, (T.degree v : ℤ) ^ 2
          ≤ ∑ v : V, ((n : ℤ) * (T.degree v : ℤ) - ((n : ℤ) - 1)) :=
            Finset.sum_le_sum fun v _ ↦ hpt v
        _ = (n : ℤ) * (∑ v : V, (T.degree v : ℤ)) - (n : ℤ) * ((n : ℤ) - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
        _ = (n : ℤ) * ((n : ℤ) - 1) := by rw [hsum_deg]; ring
    have hvar := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub T
    have hz_le : (totalSigmaIndex T : ℤ) ≤ ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 := by
      have hmul : (n : ℤ) * ∑ v : V, (T.degree v : ℤ) ^ 2 ≤
          (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      rw [hvar, hsum_deg]
      nlinarith
    have hcast : ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 = (((n - 1) * (n - 2) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hn1, Nat.cast_sub (by omega : 2 ≤ n)]
      rfl
    rw [hcast] at hz_le
    exact_mod_cast hz_le

/-- **Lemma 2.5 (`\label{lem2}`, $n = 2$ case)**: Every finite tree $T$ on $n = 2$ vertices is
$1$-regular and therefore satisfies $\sigma(T) = 0$. -/
theorem IsTree.sigmaIndex_eq_zero_of_card_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : Fintype.card V = 2) :
    sigmaIndex T = 0 := by
  have hreg : T.IsRegularOfDegree 1 := by
    intro v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    have h1 : 1 ≤ T.degree v := by
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hvu⟩
    have hlt : T.degree v < Fintype.card V := T.degree_lt_card_verts v
    omega
  exact sigmaIndex_eq_zero_of_isRegularOfDegree hreg

/-- **Lemma 2.5 (`\label{lem2}`, sharp lower bound for $n \ge 3$)**: Every finite tree $T$ on
$n \ge 3$ vertices satisfies $\sigma(T) \ge 2$, with equality for the path graph $P_n$. -/
theorem IsTree.two_le_sigmaIndex {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 ≤ sigmaIndex T := by
  classical
  set n := Fintype.card V
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos_deg : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hvu _ =>
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hvu⟩
  obtain ⟨w₁, w₂, hw12, hdeg_w1, hdeg_w2⟩ := hT.exists_ne_and_degree_eq_one
  have hpos1 : 0 < (T.neighborFinset w₁).card := by simp [hdeg_w1]
  have hpos2 : 0 < (T.neighborFinset w₂).card := by simp [hdeg_w2]
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos1
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos2
  have hwu1 : T.Adj w₁ u₁ := (mem_neighborFinset _ _ _).mp hu₁
  have hwu2 : T.Adj w₂ u₂ := (mem_neighborFinset _ _ _).mp hu₂
  have hu_ge2 : ∀ {w u : V}, T.degree w = 1 → T.Adj w u → 2 ≤ T.degree u := by
    intro w u hdw hwu
    have hpu := hpos_deg u
    by_contra hlt2
    have hdu1 : T.degree u = 1 := by omega
    have hnb_w : T.neighborFinset w = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_neighborFinset _ _ _).mpr hwu, fun z hz ↦ by
        have hcard1 : (T.neighborFinset w).card = 1 := by simp [hdw]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
        rw [hc, Finset.mem_singleton] at hz
        have hmem := (mem_neighborFinset _ _ _).mpr hwu
        rw [hc, Finset.mem_singleton] at hmem
        exact hz.trans hmem.symm⟩
    have hnb_u : T.neighborFinset u = {w} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_neighborFinset _ _ _).mpr hwu.symm, fun z hz ↦ by
        have hcard1 : (T.neighborFinset u).card = 1 := by simp [hdu1]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
        rw [hc, Finset.mem_singleton] at hz
        have hmem := (mem_neighborFinset _ _ _).mpr hwu.symm
        rw [hc, Finset.mem_singleton] at hmem
        exact hz.trans hmem.symm⟩
    have hreach_aux : ∀ {y x : V} (p : T.Walk y x), (y = w ∨ y = u) → x = w ∨ x = u := by
      intro y x p
      induction p with
      | nil => exact id
      | @cons a b c hab q ih =>
        intro ha
        apply ih
        rcases ha with rfl | rfl
        · have hb : b ∈ T.neighborFinset a := (mem_neighborFinset T a b).mpr hab
          rw [hnb_w, Finset.mem_singleton] at hb
          exact Or.inr hb
        · have hb : b ∈ T.neighborFinset a := (mem_neighborFinset T a b).mpr hab
          rw [hnb_u, Finset.mem_singleton] at hb
          exact Or.inl hb
    have hsub3 : ∀ x : V, x ∈ ({w, u} : Finset V) := fun x ↦ by
      obtain ⟨p⟩ := hT.connected w x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hreach_aux p (Or.inl rfl)
    have hcard_le2 : n ≤ 2 := by
      calc
        n = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ ≤ ({w, u} : Finset V).card := Finset.card_le_card fun x _ ↦ hsub3 x
        _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    omega
  have hdu1_ge2 : 2 ≤ T.degree u₁ := hu_ge2 hdeg_w1 hwu1
  have hdu2_ge2 : 2 ≤ T.degree u₂ := hu_ge2 hdeg_w2 hwu2
  have he12 : s(w₁, u₁) ≠ s(w₂, u₂) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hw12 h1
    · subst h1
      omega
  have he1_mem : s(w₁, u₁) ∈ T.edgeFinset := mem_edgeFinset.mpr hwu1
  have he2_mem : s(w₂, u₂) ∈ T.edgeFinset := mem_edgeFinset.mpr hwu2
  have hsub_edges : ({s(w₁, u₁), s(w₂, u₂)} : Finset (Sym2 V)) ⊆ T.edgeFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he1_mem
    · exact he2_mem
  have h1 : 1 ≤ edgeSqImbalance T s(w₁, u₁) := by
    rw [edgeSqImbalance_mk, hdeg_w1]
    have : 1 ≤ (1 - T.degree u₁) + (T.degree u₁ - 1) := by omega
    exact Nat.one_le_pow 2 _ this
  have h2 : 1 ≤ edgeSqImbalance T s(w₂, u₂) := by
    rw [edgeSqImbalance_mk, hdeg_w2]
    have : 1 ≤ (1 - T.degree u₂) + (T.degree u₂ - 1) := by omega
    exact Nat.one_le_pow 2 _ this
  rw [sigmaIndex_def]
  calc
    2 ≤ edgeSqImbalance T s(w₁, u₁) + edgeSqImbalance T s(w₂, u₂) := by omega
    _ = ∑ e ∈ ({s(w₁, u₁), s(w₂, u₂)} : Finset (Sym2 V)), edgeSqImbalance T e := by
          rw [Finset.sum_pair he12]
    _ ≤ ∑ e ∈ T.edgeFinset, edgeSqImbalance T e :=
          Finset.sum_le_sum_of_subset hsub_edges

/-- **Lemma 2.5 (`\label{lem2}`, unique extremality of the star graph)**:
A finite tree $T$ on $n \ge 3$ vertices attains $\sigma(T) = (n - 1)(n - 2)^2$ if and only if
$T$ is isomorphic to the star graph $S_n$. -/
theorem IsTree.sigmaIndex_eq_iff_nonempty_iso_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    sigmaIndex T = (Fintype.card V - 1) * (Fintype.card V - 2) ^ 2 ↔
      ∃ r : V, Nonempty (T ≃g starGraph r) := by
  classical
  have hedges : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  constructor
  · intro heq
    have hsum_eq : ∑ e ∈ T.edgeFinset, edgeSqImbalance T e =
        ∑ _e ∈ T.edgeFinset, (Fintype.card V - 2) ^ 2 := by
      rw [← sigmaIndex_def, heq, Finset.sum_const, hedges, smul_eq_mul]
    have hsq_le : ∀ e ∈ T.edgeFinset, edgeSqImbalance T e ≤ (Fintype.card V - 2) ^ 2 := by
      intro e he
      have himb := IsTree.edgeImbalance_le_card_sub_two hT he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeImbalance_mk] at himb
        rw [edgeSqImbalance_mk]
        exact Nat.pow_le_pow_left himb 2
    have hall_sq : ∀ e ∈ T.edgeFinset, edgeSqImbalance T e = (Fintype.card V - 2) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le hsq_le).mp hsum_eq
    have hall_imb : ∀ e ∈ T.edgeFinset, edgeImbalance T e = Fintype.card V - 2 := by
      intro e he
      have himb_le := IsTree.edgeImbalance_le_card_sub_two hT he
      have himb_sq := hall_sq e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeSqImbalance_mk] at himb_sq
        rw [edgeImbalance_mk] at himb_le ⊢
        by_contra hne
        have hlt : ((T.degree u - T.degree v) + (T.degree v - T.degree u)) ^ 2 <
            (Fintype.card V - 2) ^ 2 :=
          Nat.pow_lt_pow_left (by omega) (by norm_num)
        omega
    have halb : albertsonIndex T = (Fintype.card V - 2) * (Fintype.card V - 1) := by
      rw [albertsonIndex_def, Finset.sum_congr rfl hall_imb, Finset.sum_const, hedges,
        smul_eq_mul, mul_comm]
    exact (IsTree.albertsonIndex_eq_iff_nonempty_iso_starGraph hT hn).mp halb
  · rintro ⟨r, ⟨e⟩⟩
    rw [Iso.sigmaIndex_eq e]
    let φ := Fintype.equivFin V
    have hiso_fin : starGraph r ≃g starGraph (φ r) :=
      { toEquiv := φ
        map_rel_iff' := by simp [starGraph_adj] }
    rw [Iso.sigmaIndex_eq hiso_fin, sigmaIndex_starGraph (by omega) (φ r)]

private lemma cast_sub_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (((n - 2) * (n - 1) : ℕ) : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub hn]
    rfl

private lemma cast_sub_one_mul_sub_two_sq {n : ℕ} (hn : 1 ≤ n) :
    (((n - 1) * (n - 2) ^ 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · push_cast [Nat.cast_sub hn, Nat.cast_sub (by omega : 2 ≤ n)]
    rfl

/-- Canonical real-valued Albertson irregularity of the star graph $S_n$ ($n \ge 1$). -/
theorem albertsonIrregularity_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (starGraph r).albertsonIrregularity = ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_starGraph hn r, cast_sub_two_mul_sub_one hn]

/-- Canonical real-valued Albertson upper bound for finite trees:
$\mathrm{irr}(T) \le (n - 2)(n - 1)$. -/
theorem IsTree.albertsonIrregularity_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.albertsonIrregularity ≤ ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 1) := by
  have hn : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  rw [← coe_albertsonIndex_eq, ← cast_sub_two_mul_sub_one hn]
  exact Nat.cast_le.mpr (IsTree.albertsonIndex_le hT)

/-- Canonical real-valued Albertson star-extremality characterization for finite trees of order
$n \ge 3$: $\mathrm{irr}(T) = (n - 2)(n - 1)$ if and only if $T \cong S_n$. -/
theorem IsTree.albertsonIrregularity_eq_iff_nonempty_iso_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    T.albertsonIrregularity = ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 1) ↔
      ∃ r : V, Nonempty (T ≃g starGraph r) := by
  rw [← coe_albertsonIndex_eq, ← cast_sub_two_mul_sub_one (by omega : 1 ≤ Fintype.card V),
    Nat.cast_inj]
  exact IsTree.albertsonIndex_eq_iff_nonempty_iso_starGraph hT hn

/-- Canonical real-valued $\sigma$-irregularity of the star graph $S_n$ ($n \ge 1$). -/
theorem sigmaIrregularity_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (starGraph r).sigmaIrregularity = ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_starGraph hn r, cast_sub_one_mul_sub_two_sq hn]

/-- Canonical real-valued total $\sigma$-irregularity of the star graph $S_n$ ($n \ge 1$). -/
theorem sigmaTotalIrregularity_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (starGraph r).sigmaTotalIrregularity = ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 := by
  rw [← coe_totalSigmaIndex_eq, totalSigmaIndex_starGraph hn r, cast_sub_one_mul_sub_two_sq hn]

/-- Canonical real-valued $\sigma$-irregularity of the $2$-vertex path graph $P_2 \cong K_2$:
$\sigma(P_2) = 0$. -/
theorem sigmaIrregularity_pathGraph_two : (pathGraph 2).sigmaIrregularity = 0 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_pathGraph_two, Nat.cast_zero]

/-- Canonical real-valued $\sigma$-irregularity of the path graph $P_n$ on $n \ge 3$ vertices:
$\sigma(P_n) = 2$. -/
theorem sigmaIrregularity_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).sigmaIrregularity = 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_pathGraph_of_three_le hn]
  norm_num

/-- Canonical real-valued $\sigma$-irregularity upper bound for finite trees:
$\sigma(T) \le (n - 1)(n - 2)^2$. -/
theorem IsTree.sigmaIrregularity_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaIrregularity ≤ ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 := by
  have hn : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  rw [← coe_sigmaIndex_eq, ← cast_sub_one_mul_sub_two_sq hn]
  exact Nat.cast_le.mpr (IsTree.sigmaIndex_le hT)

/-- Canonical real-valued total $\sigma$-irregularity upper bound for finite trees:
$\sigma_t(T) \le (n - 1)(n - 2)^2$. -/
theorem IsTree.sigmaTotalIrregularity_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaTotalIrregularity ≤ ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 := by
  have hn : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hT.connected.nonempty
  rw [← coe_totalSigmaIndex_eq, ← cast_sub_one_mul_sub_two_sq hn]
  exact Nat.cast_le.mpr (IsTree.totalSigmaIndex_le hT)

/-- Canonical real-valued $\sigma$-irregularity vanishing for finite trees on $n = 2$ vertices:
$\sigma(T) = 0$. -/
theorem IsTree.sigmaIrregularity_eq_zero_of_card_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : Fintype.card V = 2) :
    T.sigmaIrregularity = 0 := by
  rw [← coe_sigmaIndex_eq, IsTree.sigmaIndex_eq_zero_of_card_eq_two hT hn, Nat.cast_zero]

/-- Canonical real-valued $\sigma$-irregularity lower bound for finite trees on $n \ge 3$ vertices:
$\sigma(T) \ge 2$. -/
theorem IsTree.two_le_sigmaIrregularity {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 ≤ T.sigmaIrregularity := by
  rw [← coe_sigmaIndex_eq]
  exact_mod_cast IsTree.two_le_sigmaIndex hT hn

/-- Canonical real-valued $\sigma$-irregularity star-extremality characterization for finite trees
of order $n \ge 3$: $\sigma(T) = (n - 1)(n - 2)^2$ if and only if $T \cong S_n$. -/
theorem IsTree.sigmaIrregularity_eq_iff_nonempty_iso_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    T.sigmaIrregularity = ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 ↔
      ∃ r : V, Nonempty (T ≃g starGraph r) := by
  rw [← coe_sigmaIndex_eq, ← cast_sub_one_mul_sub_two_sq (by omega : 1 ≤ Fintype.card V),
    Nat.cast_inj]
  exact IsTree.sigmaIndex_eq_iff_nonempty_iso_starGraph hT hn

end TreeExtremals

end Papers.arxiv_2506_08213

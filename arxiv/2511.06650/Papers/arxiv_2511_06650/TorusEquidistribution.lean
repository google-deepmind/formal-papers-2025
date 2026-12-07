module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvari, Janos Pach, Thang Pham,
   "Polynomial extensions of Raimi's theorem", arXiv:2511.06650,
   https://arxiv.org/abs/2511.06650v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import PaperLib.NumberTheory.Equidistribution.Discrepancy
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.Torus.KroneckerClosure

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Torus Equidistribution, Annihilator Duality, and Weyl Polynomial Prerequisites

This module formalizes the harmonic-analysis and equidistribution prerequisites from Section 3 of
Hegyvári, Pach, and Pham (`arXiv:2511.06650v3`, "Polynomial extensions of Raimi's theorem")
under standard Lean axioms:

- The one-dimensional polynomial Weyl criterion (`Papers.arxiv_2511_06650.theorem_pro31`,
  corresponding to `\ref{pro31}`).
- The counterexample and repaired statement for the cited 1D Weyl lemma on finite unions of
  intervals in $(0, 1)$ (`weyl_poly_intervals_counterexample`, `weyl_poly_intervals_repaired`).
- The character annihilator `annihilator` of a subgroup $K \le \mathbb{T}^f$ and Pontryagin
  biduality characterization of closed subgroups (`annihilator_ker_eq_self`, corresponding to
  `\ref{lem:annihilator-ker}`).
- Normalized Haar probability measure `haarProbAddSubgroup` on closed subgroups
  $H \le \mathbb{T}^f$, equidistribution `IsEquidistributedOnSubgroup`, the subtorus Weyl
  criterion `isEquidistributedOnSubgroup_iff_weyl` (corresponding to `\eqref{WEC}`), and the
  positive lower asymptotic density hitting theorem
  `pos_lowerAsymptoticDensity_norm_lt_of_equidistributed`.

## Main declarations

- `Papers.arxiv_2511_06650.theorem_pro31`: 1D Weyl polynomial equidistribution theorem.
- `Papers.arxiv_2511_06650.weyl_poly_intervals_counterexample`,
  `Papers.arxiv_2511_06650.weyl_poly_intervals_repaired`: constant-polynomial counterexample and
  non-constant repair for Weyl's interval-union density lemma.
- `Papers.arxiv_2511_06650.annihilator`,
  `Papers.arxiv_2511_06650.annihilator_ker_eq_self`: integer annihilator lattice and Pontryagin
  biduality recovery of closed subgroups $K \le \mathbb{T}^f$.
- `Papers.arxiv_2511_06650.haarProbAddSubgroup`,
  `Papers.arxiv_2511_06650.IsEquidistributedOnSubgroup`,
  `Papers.arxiv_2511_06650.isEquidistributedOnSubgroup_iff_weyl`,
  `Papers.arxiv_2511_06650.pos_lowerAsymptoticDensity_norm_lt_of_equidistributed`: Haar
  probability measure, Weyl's criterion on closed subgroups $H \le \mathbb{T}^f$, and positive
  lower density of visits to an $\varepsilon$-neighborhood of $0 \in H$.

## Source correspondence (`arXiv:2511.06650v3`)

- Section 3, Lemma [Weyl] (lines 528--534): `weyl_poly_intervals_counterexample`,
  `weyl_poly_intervals_repaired`.
- Section 3.1, `\eqref{WEC}`: `IsEquidistributedOnSubgroup`,
  `isEquidistributedOnSubgroup_iff_weyl`.
- Section 3.1, proof of Theorem `\ref{lm2.2'}` (neighborhood hitting via Urysohn):
  `pos_lowerAsymptoticDensity_norm_lt_of_equidistributed`.
- Section 3.2, Theorem `\ref{pro31}`: `theorem_pro31`.
- Section 3.2, Proposition `\ref{lem:annihilator-ker}`: `annihilator`, `annihilator_ker_eq_self`.

## Formalization Notes

- Section 3, Lemma [Weyl] (lines 528--534 of `arXiv:2511.06650v3`): states that for
  $\beta \notin \mathbb{Q}$, $P \in \mathbb{Z}[x]$, and a finite union of intervals
  $J \subseteq (0, 1)$, the set $\{n \in \mathbb{N} : \{\beta P(n)\} \in J\}$ has asymptotic
  density equal to the Lebesgue measure $\mu(J)$, omitting the hypothesis that $P$ is non-constant
  ($\deg P \ge 1$). Witnessed by `weyl_poly_intervals_counterexample` ($P = 0$, $\beta = \sqrt{2}$,
  $J = (1/4, 3/4)$) and repaired under `0 < P.natDegree` in `weyl_poly_intervals_repaired`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_06650

/-! ### 1. One-Dimensional Polynomial Equidistribution and Interval Unions -/

/-- One-dimensional Weyl polynomial equidistribution theorem: if $Q \in \mathbb{R}[X]$ is
non-constant and has at least one irrational coefficient of degree $l \ge 1$, then
$N^{-1} \sum_{n=1}^N e(Q(n)) \to 0$ and the sequence $n \mapsto Q(n)$ is equidistributed
modulo $1$. -/
theorem theorem_pro31 (Q : Polynomial ℝ) (hQ : 0 < Q.natDegree)
    (hIrr : ∃ l : ℕ, 1 ≤ l ∧ Irrational (Q.coeff l)) :
    Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (Q.eval (n : ℝ)))
        Filter.atTop (nhds 0) ∧
      Real.IsEquidistributedModOne (fun n : ℕ ↦ Q.eval (n : ℝ)) := by
  have hdeg : (Q.natDegree - 1) + 1 = Q.natDegree := Nat.sub_add_cancel hQ
  have hIrr' : ∃ l ∈ Finset.Icc 1 (Q.natDegree - 1 + 1), Irrational (Q.coeff l) := by
    rw [hdeg]
    exact (Real.exists_pos_irrational_coeff_iff_mem_Icc_natDegree Q).mp hIrr
  have heval : (fun n : ℕ ↦ Q.eval (n : ℝ)) =
      fun n : ℕ ↦ ∑ l ∈ Finset.range (Q.natDegree - 1 + 1 + 1), Q.coeff l * (n : ℝ) ^ l := by
    ext n
    rw [hdeg, Polynomial.eval_eq_sum_range]
  have hEq : Real.IsEquidistributedModOne (fun n : ℕ ↦ Q.eval (n : ℝ)) := by
    rw [heval]
    exact (Real.isEquidistributedModOne_sum_pow_iff (Q.natDegree - 1 + 1) Q.coeff).mpr hIrr'
  have hExp := hEq.tendsto_stdExp (h := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hExp
  exact ⟨hExp, hEq⟩

/-- Counterexample showing that non-constancy of $P \in \mathbb{Z}[X]$ is required in Weyl's
polynomial interval-union density lemma: taking $\beta = \sqrt{2}$, $P = 0$, and
$J = (1/4, 3/4) \subseteq (0, 1)$, we have $\beta \notin \mathbb{Q}$, $P(0) = 0$, and $J$ is an
interval inside $(0, 1)$, yet $\{n \ge 1 : \{\beta P(n)\} \in J\} = \emptyset$ has asymptotic
density $0 \ne 1/2 = \mu(J)$. -/
theorem weyl_poly_intervals_counterexample :
    let β : ℝ := Real.sqrt 2
    let P : Polynomial ℤ := 0
    let J : Set ℝ := Set.Ioo (1 / 4) (3 / 4)
    Irrational β ∧ P.eval 0 = 0 ∧ (J ⊆ Set.Ioo 0 1 ∧ J.OrdConnected) ∧
      ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ J} 0 ∧
      (0 : ℝ) ≠ (MeasureTheory.volume J).toReal := by
  dsimp only
  refine ⟨irrational_sqrt_two, Polynomial.eval_zero,
    ⟨Set.Ioo_subset_Ioo (by norm_num) (by norm_num), Set.ordConnected_Ioo⟩, ?_, ?_⟩
  · have hEmpty :
        {n : ℕ | 1 ≤ n ∧ Int.fract (Real.sqrt 2 *
          (((0 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ)) ∈
          Set.Ioo (1 / 4 : ℝ) (3 / 4)} = ∅ := by
      ext n
      simp only [Polynomial.eval_zero, Int.cast_zero, mul_zero, Int.fract_zero, Set.mem_ofPred_eq,
        Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 _
      linarith
    rw [hEmpty]
    exact ProbabilityTheory.hasAsymptoticDensity_empty
  · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

private lemma hasAsymptoticDensity_Icc_filter_bridge {R : ℕ → Prop} [DecidablePred R] {d : ℝ}
    (h : Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter R).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds d)) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ R n} d := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
  refine h.congr fun N ↦ ?_
  have hSet : Set.Iic N ∩ {n : ℕ | 1 ≤ n ∧ R n} =
      ((Finset.Icc 1 N).filter R : Finset ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hSet, Set.ncard_coe_finset]

private lemma Ioo_sInf_sSup_subset_of_ordConnected {I : Set ℝ}
    (hI_sub : I ⊆ Set.Ioo 0 1) (hI_ord : I.OrdConnected) :
    Set.Ioo (sInf I) (sSup I) ⊆ I := by
  intro y hy
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp at hy
  have hbddLo : BddBelow I := ⟨0, fun _ hz ↦ (hI_sub hz).1.le⟩
  have hbddHi : BddAbove I := ⟨1, fun _ hz ↦ (hI_sub hz).2.le⟩
  obtain ⟨a, haI, hay⟩ := (csInf_lt_iff hbddLo hne).mp hy.1
  obtain ⟨b, hbI, hyb⟩ := (lt_csSup_iff hbddHi hne).mp hy.2
  exact hI_ord.out haI hbI ⟨hay.le, hyb.le⟩

private lemma sInf_mem_Icc_zero_one {I : Set ℝ} (hI_sub : I ⊆ Set.Ioo 0 1) :
    sInf I ∈ Set.Icc (0 : ℝ) 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx⟩ := hne
  exact ⟨le_csInf ⟨x, hx⟩ fun y hy ↦ (hI_sub hy).1.le,
    (csInf_le ⟨0, fun y hy ↦ (hI_sub hy).1.le⟩ hx).trans (hI_sub hx).2.le⟩

private lemma sSup_mem_Icc_zero_one {I : Set ℝ} (hI_sub : I ⊆ Set.Ioo 0 1) :
    sSup I ∈ Set.Icc (0 : ℝ) 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx⟩ := hne
  exact ⟨(hI_sub hx).1.le.trans (le_csSup ⟨1, fun y hy ↦ (hI_sub hy).2.le⟩ hx),
    csSup_le ⟨x, hx⟩ fun y hy ↦ (hI_sub hy).2.le⟩

/-- Repaired version of Weyl's polynomial interval-union density lemma: assuming `0 < P.natDegree`,
for any irrational $\beta$ and any finite union $J \subseteq (0, 1)$ of intervals, the set of
$n \ge 1$ with $\{\beta P(n)\} \in J$ has asymptotic natural density equal to the Lebesgue measure
$\mu(J)$. -/
theorem weyl_poly_intervals_repaired (β : ℝ) (hβ : Irrational β) (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (J : Set ℝ)
    (hJ : ∃ S : Finset (Set ℝ), (∀ I ∈ S, I ⊆ Set.Ioo 0 1 ∧ I.OrdConnected) ∧ J = ⋃ I ∈ S, I) :
    ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ J}
        (MeasureTheory.volume J).toReal := by
  classical
  obtain ⟨S, hS_int, rfl⟩ := hJ
  let Q : Polynomial ℝ := Polynomial.C β * P.map (Int.castRingHom ℝ)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hQ_irr : ∃ l : ℕ, 1 ≤ l ∧ Irrational (Q.coeff l) := by
    refine ⟨P.natDegree, hP, ?_⟩
    simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast]
    exact hβ.mul_intCast (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  have hQ_eq : ∀ n : ℕ, Q.eval (n : ℝ) = β * ((P.eval (n : ℤ) : ℤ) : ℝ) := fun n ↦ by
    simp [Q, eq_intCast]
  have hEqui :
      Real.IsEquidistributedModOne (fun n : ℕ ↦ β * ((P.eval (n : ℤ) : ℤ) : ℝ)) := by
    simpa only [hQ_eq] using (Real.isEquidistributedModOne_polynomial_eval_iff Q).mpr hQ_irr
  let E : Finset ℝ := {0, 1} ∪ S.biUnion fun I ↦ {sInf I, sSup I}
  have h0E : (0 : ℝ) ∈ E := by simp [E]
  have h1E : (1 : ℝ) ∈ E := by simp [E]
  have hE_Icc : ∀ x ∈ E, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion] at hx
    rcases hx with (rfl | rfl) | ⟨I, hIS, rfl | rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact sInf_mem_Icc_zero_one (hS_int I hIS).1
    · exact sSup_mem_Icc_zero_one (hS_int I hIS).1
  let t : List ℝ := E.sort (· ≤ ·)
  have ht_sorted : t.SortedLT := E.sortedLT_sort
  have hE_ne : E.Nonempty := ⟨0, h0E⟩
  have hm_ge2 : 2 ≤ t.length := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ E := Finset.subset_union_left
    have hcard : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    rw [Finset.length_sort]
    exact hcard ▸ Finset.card_le_card hsub
  have ht0 : t[0] = 0 := by
    have hmin : t[0] = E.min' hE_ne := Finset.sorted_zero_eq_min'
    rw [hmin]
    exact le_antisymm (E.min'_le 0 h0E) (hE_Icc _ (E.min'_mem hE_ne)).1
  have htLast : t[t.length - 1] = 1 := by
    have hmax : t[t.length - 1] = E.max' hE_ne := Finset.sorted_last_eq_max'
    rw [hmax]
    exact le_antisymm (hE_Icc _ (E.max'_mem hE_ne)).2 (E.le_max' 1 h1E)
  have ht_mem : ∀ {j : ℕ} (hj : j < t.length), t[j] ∈ E := fun hj ↦
    (E.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have ht_strict : ∀ {i j : ℕ} (hi : i < t.length) (hj : j < t.length), i < j → t[i] < t[j] :=
    fun hi hj hij ↦ ht_sorted.strictMono_get (show (⟨_, hi⟩ : Fin t.length) < ⟨_, hj⟩ from hij)
  have ht_Icc : ∀ {j : ℕ} (hj : j < t.length), t[j] ∈ Set.Icc (0 : ℝ) 1 := fun hj ↦
    hE_Icc _ (ht_mem hj)
  let ivl (k : ℕ) : Set ℝ := if hk : k + 1 < t.length then Set.Ioo t[k] t[k + 1] else ∅
  let len (k : ℕ) : ℝ := if hk : k + 1 < t.length then t[k + 1] - t[k] else 0
  let K : Finset ℕ := (Finset.range (t.length - 1)).filter fun k ↦ ivl k ⊆ ⋃ I ∈ S, I
  have hK_lt : ∀ k ∈ K, k + 1 < t.length := fun k hk ↦ by
    have := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_range] at this
    omega
  have hK_sub : ∀ {k : ℕ} (hk : k ∈ K), ivl k ⊆ ⋃ I ∈ S, I := fun hk ↦
    (Finset.mem_filter.mp hk).2
  have hDisj_Ioo : (K : Set ℕ).PairwiseDisjoint ivl := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hk₁' : k₁ + 1 < t.length := hK_lt k₁ hk₁
    have hk₂' : k₂ + 1 < t.length := hK_lt k₂ hk₂
    simp only [Function.onFun, ivl, hk₁', hk₂', ↓reduceDIte, Set.disjoint_left, Set.mem_Ioo]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : t[k₁ + 1] ≤ t[k₂] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with heq | hlt
        · subst heq; exact le_rfl
        · exact (ht_strict (by omega) (by omega) hlt).le
      linarith [hx₁.2, hx₂.1]
    · have hle : t[k₂ + 1] ≤ t[k₁] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h21) with heq | hlt
        · subst heq; exact le_rfl
        · exact (ht_strict (by omega) (by omega) hlt).le
      linarith [hx₁.1, hx₂.2]
  have hPart_diff : ((⋃ I ∈ S, I) \ (E : Set ℝ)) = ⋃ k ∈ K, ivl k := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨⟨I, hIS, hxI⟩, hxE⟩
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := (hS_int I hIS).1 hxI
      let idxSet : Finset ℕ := (Finset.range t.length).filter fun j ↦
        ∃ hj : j < t.length, t[j] < x
      have h0_mem : 0 ∈ idxSet := by
        simp only [idxSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, ?_⟩
        rw [ht0]; exact hx01.1
      let k := idxSet.max' ⟨0, h0_mem⟩
      have hk_mem : k ∈ idxSet := Finset.max'_mem idxSet ⟨0, h0_mem⟩
      have hk_lt_len : k < t.length := (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
      have htk_lt : t[k] < x := (Finset.mem_filter.mp hk_mem).2.2
      have hk1_lt_len : k + 1 < t.length := by
        by_contra hge
        have hkeq : k = t.length - 1 := by omega
        have hsome : (t[k]? : Option ℝ) = t[t.length - 1]? := by rw [hkeq]
        rw [List.getElem?_eq_getElem hk_lt_len, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hsome
        have h1lt : 1 < x := by rw [← htLast, ← hsome]; exact htk_lt
        linarith [hx01.2]
      have hx_lt_tk1 : x < t[k + 1] := by
        have hnot : k + 1 ∉ idxSet := fun hm ↦ by
          have := Finset.le_max' idxSet (k + 1) hm
          omega
        have hle : x ≤ t[k + 1] := by
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk1_lt_len, hk1_lt_len, lt_of_not_ge hlt⟩)
        have hne : x ≠ t[k + 1] := fun heq ↦ hxE (heq ▸ ht_mem hk1_lt_len)
        exact lt_of_le_of_ne hle hne
      have hsub : Set.Ioo t[k] t[k + 1] ⊆ ⋃ I' ∈ S, I' := by
        have hsInf_E : sInf I ∈ E := by
          simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton]
          exact Or.inr ⟨I, hIS, Or.inl rfl⟩
        have hsSup_E : sSup I ∈ E := by
          simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton]
          exact Or.inr ⟨I, hIS, Or.inr rfl⟩
        have hnot_E_Ioo : ∀ e ∈ E, ¬ (t[k] < e ∧ e < t[k + 1]) := fun e he ⟨hle, hge⟩ ↦ by
          obtain ⟨j, hj_lt, rfl⟩ :=
            List.mem_iff_getElem.mp ((E.mem_sort (· ≤ ·)).mpr he)
          have hkj : k < j := by
            by_contra hle'
            have hle_j : j ≤ k := by omega
            rcases eq_or_lt_of_le hle_j with rfl | hlt
            · exact lt_irrefl _ hle
            · exact absurd (ht_strict hj_lt hk_lt_len hlt) (not_lt_of_gt hle)
          have hk1j : j < k + 1 := by
            by_contra hge'
            have hle' : k + 1 ≤ j := by omega
            rcases eq_or_lt_of_le hle' with rfl | hlt
            · exact lt_irrefl _ hge
            · exact absurd (ht_strict hk1_lt_len hj_lt hlt) (not_lt_of_gt hge)
          omega
        have hsInf_le_x : sInf I ≤ x :=
          csInf_le ⟨0, fun _ hz ↦ (hS_int I hIS).1 hz |>.1.le⟩ hxI
        have hx_le_sSup : x ≤ sSup I :=
          le_csSup ⟨1, fun _ hz ↦ (hS_int I hIS).1 hz |>.2.le⟩ hxI
        have hsInf_le_tk : sInf I ≤ t[k] := by
          by_contra hlt
          exact hnot_E_Ioo (sInf I) hsInf_E
            ⟨lt_of_not_ge hlt, hsInf_le_x.trans_lt hx_lt_tk1⟩
        have htk1_le_sSup : t[k + 1] ≤ sSup I := by
          by_contra hlt
          exact hnot_E_Ioo (sSup I) hsSup_E
            ⟨htk_lt.trans_le hx_le_sSup, lt_of_not_ge hlt⟩
        intro y hy
        refine Set.mem_iUnion₂.mpr ⟨I, hIS, ?_⟩
        exact Ioo_sInf_sSup_subset_of_ordConnected (hS_int I hIS).1 (hS_int I hIS).2
          ⟨hsInf_le_tk.trans_lt hy.1, hy.2.trans_le htk1_le_sSup⟩
      have hivl_sub : ivl k ⊆ ⋃ I' ∈ S, I' := by
        simp only [ivl, hk1_lt_len, ↓reduceDIte]
        exact hsub
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hivl_sub⟩, ?_⟩
      simp only [ivl, hk1_lt_len, ↓reduceDIte]
      exact ⟨htk_lt, hx_lt_tk1⟩
    · rintro ⟨k, hk, hx_ivl⟩
      have hk1 : k + 1 < t.length := hK_lt k hk
      have hx_ivl' := hx_ivl
      simp only [ivl, hk1, ↓reduceDIte] at hx_ivl'
      rcases hx_ivl' with ⟨hx_lo, hx_hi⟩
      refine ⟨?_, fun hxE ↦ ?_⟩
      · obtain ⟨I, hIS, hxI⟩ := Set.mem_iUnion₂.mp (hK_sub hk hx_ivl)
        exact ⟨I, hIS, hxI⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((E.mem_sort (· ≤ ·)).mpr hxE)
        rcases le_or_gt j k with hjk | hjk
        · have : t[j] ≤ t[k] := by
            rcases eq_or_lt_of_le hjk with rfl | hlt
            · exact le_rfl
            · exact (ht_strict hj (by omega) hlt).le
          linarith
        · have : t[k + 1] ≤ t[j] := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hlt
            · exact le_rfl
            · exact (ht_strict hk1 hj hlt).le
          linarith
  let U_J : Set ℝ := ⋃ k ∈ K, ivl k
  have hvol_U : MeasureTheory.volume U_J =
      ∑ k ∈ K, ENNReal.ofReal (len k) := by
    rw [MeasureTheory.measure_biUnion_finset hDisj_Ioo]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 < t.length := hK_lt k hk
      simp [ivl, len, hk1, Real.volume_Ioo]
    · intro k _
      dsimp only [ivl]
      split_ifs
      · exact measurableSet_Ioo
      · exact MeasurableSet.empty
  have hvol_E : MeasureTheory.volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero _
  have hvol_J : (MeasureTheory.volume (⋃ I ∈ S, I)).toReal = ∑ k ∈ K, len k := by
    have hle1 : MeasureTheory.volume U_J ≤ MeasureTheory.volume (⋃ I ∈ S, I) :=
      MeasureTheory.measure_mono fun x hx ↦ by
        change x ∈ ⋃ k ∈ K, ivl k at hx
        rw [← hPart_diff] at hx
        exact hx.1
    have hle2 : MeasureTheory.volume (⋃ I ∈ S, I) ≤ MeasureTheory.volume U_J := by
      calc MeasureTheory.volume (⋃ I ∈ S, I)
          ≤ MeasureTheory.volume (U_J ∪ (E : Set ℝ)) :=
            MeasureTheory.measure_mono fun x hx ↦ by
              by_cases hxE : x ∈ (E : Set ℝ)
              · exact Or.inr hxE
              · refine Or.inl ?_
                change x ∈ ⋃ k ∈ K, ivl k
                rw [← hPart_diff]
                exact ⟨hx, hxE⟩
        _ ≤ MeasureTheory.volume U_J + MeasureTheory.volume (E : Set ℝ) :=
            MeasureTheory.measure_union_le _ _
        _ = MeasureTheory.volume U_J := by rw [hvol_E, add_zero]
    have hveq : MeasureTheory.volume (⋃ I ∈ S, I) =
        ∑ k ∈ K, ENNReal.ofReal (len k) :=
      (le_antisymm hle2 hle1).trans hvol_U
    rw [hveq, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k hk ↦ ENNReal.toReal_ofReal ?_
    have hk1 : k + 1 < t.length := hK_lt k hk
    simp only [len, hk1, ↓reduceDIte]
    exact sub_nonneg.mpr (ht_strict (by omega) hk1 (Nat.lt_succ_self k)).le
  let A : ℕ → Set ℕ := fun k ↦
    {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ ivl k}
  have hA_dens : ∀ k ∈ K, ProbabilityTheory.HasAsymptoticDensity (A k) (len k) := by
    intro k hk
    have hk1 : k + 1 < t.length := hK_lt k hk
    have ha0 : 0 ≤ t[k] := (ht_Icc (by omega)).1
    have hab : t[k] < t[k + 1] := ht_strict (by omega) hk1 (Nat.lt_succ_self k)
    have hb1 : t[k + 1] ≤ 1 := (ht_Icc hk1).2
    have hLim := (Real.isEquidistributedModOne_iff_Ioo _).mp hEqui t[k] t[k + 1] ha0 hab hb1
    have hA_eq : A k =
        {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ Set.Ioo t[k] t[k + 1]} := by
      ext n; simp [A, ivl, hk1]
    simp only [len, hk1, ↓reduceDIte, hA_eq]
    exact hasAsymptoticDensity_Icc_filter_bridge hLim
  have hA_disj : (K : Set ℕ).PairwiseDisjoint A := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro n hn₁ hn₂
    exact Set.disjoint_left.mp (hDisj_Ioo hk₁ hk₂ hne) hn₁.2 hn₂.2
  have hU_dens : ProbabilityTheory.HasAsymptoticDensity (⋃ k ∈ K, A k)
      (MeasureTheory.volume (⋃ I ∈ S, I)).toReal := by
    rw [hvol_J]
    exact ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint K hA_disj hA_dens
  let B : ℝ → Set ℕ := fun c ↦
    {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) = c}
  have hB_dens : ∀ c ∈ E, ProbabilityTheory.HasAsymptoticDensity (B c) 0 := fun c _ ↦
    hasAsymptoticDensity_Icc_filter_bridge (hEqui.tendsto_card_fract_eq_zero c)
  have hB_disj : (E : Set ℝ).PairwiseDisjoint B := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro n hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  have hUE_dens : ProbabilityTheory.HasAsymptoticDensity (⋃ c ∈ E, B c) 0 := by
    have hsum := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint E hB_disj hB_dens
    simpa using hsum
  let Uset : Set ℕ := ⋃ k ∈ K, A k
  let UEset : Set ℕ := ⋃ c ∈ E, B c
  let Hset : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ ⋃ I ∈ S, I}
  have hU_sub_H : Uset ⊆ Hset := fun n hn ↦ by
    obtain ⟨k, hk, hnA⟩ := Set.mem_iUnion₂.mp hn
    exact ⟨hnA.1, hK_sub hk hnA.2⟩
  have hH_sub_U : Hset ⊆ Uset ∪ UEset := fun n hn ↦ by
    by_cases hxE : Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ E
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, hxE, hn.1, rfl⟩)
    · have hx_diff :
          Int.fract (β * ((P.eval (n : ℤ) : ℤ) : ℝ)) ∈ (⋃ I ∈ S, I) \ (E : Set ℝ) :=
        ⟨hn.2, hxE⟩
      rw [hPart_diff] at hx_diff
      obtain ⟨k, hk, hxI⟩ := Set.mem_iUnion₂.mp hx_diff
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, hn.1, hxI⟩)
  have hDisj_UE : Disjoint Uset UEset := by
    rw [Set.disjoint_left]
    intro n hnU hnUE
    obtain ⟨k, hk, hnA⟩ := Set.mem_iUnion₂.mp hnU
    obtain ⟨c, hcE, hnB⟩ := Set.mem_iUnion₂.mp hnUE
    have hk1 : k + 1 < t.length := hK_lt k hk
    have hc_mem : c ∈ Set.Ioo t[k] t[k + 1] := by
      have hmem : c ∈ ivl k := hnB.2 ▸ hnA.2
      simpa [ivl, hk1] using hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((E.mem_sort (· ≤ ·)).mpr hcE)
    rcases le_or_gt j k with hjk | hjk
    · have : t[j] ≤ t[k] := by
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · exact (ht_strict hj (by omega) hlt).le
      linarith [hc_mem.1]
    · have : t[k + 1] ≤ t[j] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hlt
        · exact le_rfl
        · exact (ht_strict hk1 hj hlt).le
      linarith [hc_mem.2]
  have hUnion_dens : ProbabilityTheory.HasAsymptoticDensity (Uset ∪ UEset)
      ((MeasureTheory.volume (⋃ I ∈ S, I)).toReal + 0) :=
    hU_dens.union_disjoint hDisj_UE hUE_dens
  rw [add_zero] at hUnion_dens
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hU_dens hUnion_dens ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hU_dens hUnion_dens
    (ProbabilityTheory.natInitialDensity_mono_set hU_sub_H)
    (ProbabilityTheory.natInitialDensity_mono_set hH_sub_U)

/-! ### 2. Annihilator Lattice and Pontryagin Biduality on $\mathbb{T}^f$ -/

/-- Integer annihilator lattice $\mathrm{Ann}(K) \le \mathbb{Z}^f$ of a subgroup
$K \le \mathbb{T}^f$, consisting of all $\mathbf{m} \in \mathbb{Z}^f$ whose monomial character
$e^{2\pi i \mathbf{m}\cdot \mathbf{z}}$ equals $1$ on all of $K$. -/
@[expose] def annihilator (f : ℕ) (K : AddSubgroup (UnitAddTorus (Fin f))) :
    AddSubgroup (Fin f → ℤ) where
  carrier := {m : Fin f → ℤ | ∀ z ∈ K, UnitAddTorus.mFourier m z = 1}
  zero_mem' z _ := by simp [UnitAddTorus.mFourier_zero]
  add_mem' ha hb z hz := by
    rw [UnitAddTorus.mFourier_add, ha z hz, hb z hz, mul_one]
  neg_mem' ha z hz := by
    rw [UnitAddTorus.mFourier_neg, ha z hz, map_one]

/-- Definitional equality for `annihilator`. -/
theorem annihilator_def (f : ℕ) (K : AddSubgroup (UnitAddTorus (Fin f))) :
    (annihilator f K : Set (Fin f → ℤ)) =
      {m : Fin f → ℤ | ∀ z ∈ K, UnitAddTorus.mFourier m z = 1} := rfl

/-- Membership characterization for `annihilator`. -/
@[simp, grind =]
theorem mem_annihilator_iff {f : ℕ} {K : AddSubgroup (UnitAddTorus (Fin f))} {m : Fin f → ℤ} :
    m ∈ annihilator f K ↔ ∀ z ∈ K, UnitAddTorus.mFourier m z = 1 := Iff.rfl

private noncomputable def torusEquivPiCircle (f : ℕ) :
    Multiplicative (UnitAddTorus (Fin f)) ≃ₜ* (Fin f → Circle) :=
  let e₀ : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let toFun : Multiplicative (UnitAddTorus (Fin f)) → (Fin f → Circle) :=
    fun z j ↦ e₀ (Multiplicative.toAdd z j)
  let invFun : (Fin f → Circle) → Multiplicative (UnitAddTorus (Fin f)) :=
    fun w ↦ Multiplicative.ofAdd fun j ↦ e₀.symm (w j)
  { toFun := toFun
    invFun := invFun
    left_inv := fun z ↦ by
      apply Multiplicative.toAdd.injective
      ext j
      simp [toFun, invFun]
    right_inv := fun w ↦ by
      ext1 j
      simp [toFun, invFun]
    map_mul' := fun z₁ z₂ ↦ by
      ext1 j
      simp only [toFun, toAdd_mul, Pi.add_apply, Pi.mul_apply, e₀,
        AddCircle.homeomorphCircle_apply one_ne_zero]
      exact AddCircle.toCircle_add _ _
    continuous_toFun := continuous_pi fun j ↦
      e₀.continuous.comp ((continuous_apply j).comp continuous_toAdd)
    continuous_invFun := continuous_ofAdd.comp
      (continuous_pi fun j ↦ e₀.symm.continuous.comp (continuous_apply j)) }

private lemma piCircleMonomial_torusEquivPiCircle_coe (f : ℕ) (m : Fin f → ℤ)
    (z : UnitAddTorus (Fin f)) :
    (PontryaginDual.piCircleMonomial (Finsupp.equivFunOnFinite.symm m)
      (torusEquivPiCircle f (Multiplicative.ofAdd z)) : ℂ) =
      UnitAddTorus.mFourier m z := by
  rw [PontryaginDual.piCircleMonomial_apply, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
    _ (fun j _ ↦ zpow_zero _)]
  have hm_apply : ∀ j : Fin f, (Finsupp.equivFunOnFinite.symm m) j = m j := fun _ ↦ rfl
  simp_rw [hm_apply]
  have hprod :
      ((∏ j : Fin f, torusEquivPiCircle f (Multiplicative.ofAdd z) j ^ m j : Circle) : ℂ) =
        ∏ j : Fin f, ((torusEquivPiCircle f (Multiplicative.ofAdd z) j ^ m j : Circle) : ℂ) :=
    map_prod Circle.coeHom _ Finset.univ
  rw [hprod, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : torusEquivPiCircle f (Multiplicative.ofAdd z) j ^ m j =
      AddCircle.toCircle (m j • z j) := by
    rw [show torusEquivPiCircle f (Multiplicative.ofAdd z) j =
      AddCircle.toCircle (z j) from AddCircle.homeomorphCircle_apply one_ne_zero (z j),
      ← AddCircle.toCircle_zsmul]
  rw [hj, fourier_apply]

private lemma mem_comap_torusEquivPiCircle_iff {f : ℕ}
    (H : AddSubgroup (UnitAddTorus (Fin f))) (w : Fin f → Circle) :
    w ∈ Subgroup.comap (torusEquivPiCircle f).symm.toMonoidHom H.toSubgroup ↔
      Multiplicative.toAdd ((torusEquivPiCircle f).symm w) ∈ H := by
  rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup]
  rfl

/-- Pontryagin biduality characterization of closed subgroups of $\mathbb{T}^f$: every closed
subgroup $K \le \mathbb{T}^f$ coincides with the common kernel of the monomial characters indexed
by its integer annihilator $\mathrm{Ann}(K)$. -/
theorem annihilator_ker_eq_self (f : ℕ) (K : AddSubgroup (UnitAddTorus (Fin f)))
    (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) :
    (K : Set (UnitAddTorus (Fin f))) =
      {z : UnitAddTorus (Fin f) | ∀ m ∈ annihilator f K, UnitAddTorus.mFourier m z = 1} := by
  ext z
  refine ⟨fun hz m hm ↦ hm z hz, fun hz ↦ ?_⟩
  by_contra hzK
  let e := torusEquivPiCircle f
  let Ktilde : Subgroup (Fin f → Circle) := Subgroup.comap e.symm.toMonoidHom K.toSubgroup
  have hKtilde_closed : IsClosed (Ktilde : Set (Fin f → Circle)) :=
    hK.preimage (continuous_toAdd.comp e.symm.continuous)
  have hz_notMem : e (Multiplicative.ofAdd z) ∉ Ktilde := by
    dsimp only [Ktilde]
    rw [mem_comap_torusEquivPiCircle_iff, e.symm_apply_apply, toAdd_ofAdd]
    exact hzK
  let w₀ : (Fin f → Circle) ⧸ Ktilde := QuotientGroup.mk (e (Multiplicative.ofAdd z))
  have hw₀ : w₀ ≠ 1 := by
    intro h1
    exact hz_notMem ((QuotientGroup.eq_one_iff _).mp h1)
  have _ : IsClosed (Ktilde : Set (Fin f → Circle)) := hKtilde_closed
  obtain ⟨ψ, hψ⟩ := PontryaginDual.exists_apply_ne_one hw₀
  let qHom : (Fin f → Circle) →ₜ* ((Fin f → Circle) ⧸ Ktilde) :=
    { toFun := QuotientGroup.mk
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := QuotientGroup.continuous_mk }
  let χ : PontryaginDual (Fin f → Circle) := ψ.comp qHom
  obtain ⟨u, hu⟩ := PontryaginDual.surjective_piCircleMonomial χ
  let m : Fin f → ℤ := Finsupp.equivFunOnFinite u
  have hm_ann : m ∈ annihilator f K := by
    intro y hy
    have hy_tilde : e (Multiplicative.ofAdd y) ∈ Ktilde := by
      dsimp only [Ktilde]
      rw [mem_comap_torusEquivPiCircle_iff, e.symm_apply_apply, toAdd_ofAdd]
      exact hy
    have hq1 : qHom (e (Multiplicative.ofAdd y)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hy_tilde
    have hχ1 : χ (e (Multiplicative.ofAdd y)) = 1 := by
      change ψ (qHom (e (Multiplicative.ofAdd y))) = 1
      rw [hq1, map_one]
    have hmono : PontryaginDual.piCircleMonomial (Finsupp.equivFunOnFinite.symm m)
        (e (Multiplicative.ofAdd y)) = 1 := by
      simpa [m, hu] using hχ1
    rw [← piCircleMonomial_torusEquivPiCircle_coe f m y, hmono, Circle.coe_one]
  have hmz : UnitAddTorus.mFourier m z = 1 := hz m hm_ann
  have hmono_z : PontryaginDual.piCircleMonomial u (e (Multiplicative.ofAdd z)) = 1 := by
    apply Circle.coe_injective
    have hm_symm : Finsupp.equivFunOnFinite.symm m = u :=
      Finsupp.equivFunOnFinite.symm_apply_apply u
    rw [← hm_symm, piCircleMonomial_torusEquivPiCircle_coe, hmz, Circle.coe_one]
  have hψw₀ : ψ w₀ = 1 := by
    change χ (e (Multiplicative.ofAdd z)) = 1
    rw [← hu]
    exact hmono_z
  exact hψ hψw₀

/-! ### 3. Haar Measure, Equidistribution on Closed Subgroups, and Hitting Density -/

/-- Normalized Haar probability measure $m_K$ on a closed subgroup $K \le \mathbb{T}^f$, obtained
by transporting `TauCeti.haarProb (Multiplicative K)` along `Multiplicative.toAdd`. -/
@[expose] noncomputable def haarProbAddSubgroup {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f)))
    (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) : MeasureTheory.Measure K :=
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  MeasureTheory.Measure.map Multiplicative.toAdd (TauCeti.haarProb (Multiplicative K))

/-- Definitional equality for `haarProbAddSubgroup`. -/
theorem haarProbAddSubgroup_def {f : ℕ} (K : AddSubgroup (UnitAddTorus (Fin f)))
    (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) :
    haarProbAddSubgroup K hK =
      have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
      let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
      have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
      MeasureTheory.Measure.map Multiplicative.toAdd (TauCeti.haarProb (Multiplicative K)) := rfl

private theorem integral_haarProbAddSubgroup_eq_integral_mult {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f))) (hK : IsClosed (K : Set (UnitAddTorus (Fin f))))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : K → E) (hg : Continuous g) :
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
    have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
    ∫ z : K, g z ∂haarProbAddSubgroup K hK =
      ∫ x : Multiplicative K, g (Multiplicative.toAdd x) ∂TauCeti.haarProb (Multiplicative K) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  rw [haarProbAddSubgroup_def]
  dsimp only
  exact MeasureTheory.integral_map continuous_toAdd.aemeasurable
    hg.aestronglyMeasurable

/-- The normalized Haar measure `haarProbAddSubgroup K hK` is a probability measure. -/
instance isProbabilityMeasure_haarProbAddSubgroup {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f))) (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) :
    MeasureTheory.IsProbabilityMeasure (haarProbAddSubgroup K hK) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  rw [haarProbAddSubgroup_def]
  dsimp only
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    continuous_toAdd.aemeasurable).mpr inferInstance

/-- The normalized Haar measure `haarProbAddSubgroup K hK` is an additive Haar measure on $K$. -/
instance isAddHaarMeasure_haarProbAddSubgroup {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f))) (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) :
    (haarProbAddSubgroup K hK).IsAddHaarMeasure := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  have hProb := isProbabilityMeasure_haarProbAddSubgroup K hK
  refine
    { toIsAddLeftInvariant := ⟨fun k ↦ ?_⟩
      toIsOpenPosMeasure := ?_ }
  · rw [haarProbAddSubgroup_def]
    dsimp only
    rw [MeasureTheory.Measure.map_map (continuous_const_add k).measurable
      continuous_toAdd.measurable]
    have hcomp : ((fun x : K ↦ k + x) ∘ Multiplicative.toAdd) =
        Multiplicative.toAdd ∘ (fun g : Multiplicative K ↦ Multiplicative.ofAdd k * g) := by
      ext g; rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map continuous_toAdd.measurable
      (continuous_const_mul (Multiplicative.ofAdd k)).measurable,
      MeasureTheory.map_mul_left_eq_self]
  · rw [haarProbAddSubgroup_def]
    dsimp only
    exact continuous_toAdd.isOpenPosMeasure_map Multiplicative.toAdd.surjective

/-- The normalized Haar measure `haarProbAddSubgroup K hK` assigns positive measure to every
nonempty open subset of $K$. -/
theorem isOpenPosMeasure_haarProbAddSubgroup {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f))) (hK : IsClosed (K : Set (UnitAddTorus (Fin f)))) :
    (haarProbAddSubgroup K hK).IsOpenPosMeasure :=
  (isAddHaarMeasure_haarProbAddSubgroup K hK).toIsOpenPosMeasure

/-- Any nonnegative continuous real-valued function on $K$ that is nonzero at some point has
strictly positive integral against `haarProbAddSubgroup K hK`. -/
theorem integral_pos_haarProbAddSubgroup {f : ℕ}
    (K : AddSubgroup (UnitAddTorus (Fin f))) (hK : IsClosed (K : Set (UnitAddTorus (Fin f))))
    {g : C(K, ℝ)} (hg_nonneg : ∀ z : K, 0 ≤ g z) {z₀ : K} (hz₀ : g z₀ ≠ 0) :
    0 < ∫ z : K, g z ∂haarProbAddSubgroup K hK := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) hg_nonneg hz₀

/-- Equidistribution of a sequence $v : \mathbb{N} \to H$ on a closed subgroup $H \le \mathbb{T}^f$
with respect to the normalized Haar probability measure $m_H$. -/
@[expose] def IsEquidistributedOnSubgroup {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) (v : ℕ → H) : Prop :=
  ∀ F : C(H, ℂ), Filter.Tendsto
    (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n))
    Filter.atTop (nhds (∫ z : H, F z ∂haarProbAddSubgroup H hH))

/-- Definitional equality for `IsEquidistributedOnSubgroup`. -/
theorem isEquidistributedOnSubgroup_def {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) (v : ℕ → H) :
    IsEquidistributedOnSubgroup H hH v =
      (∀ F : C(H, ℂ), Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n))
        Filter.atTop (nhds (∫ z : H, F z ∂haarProbAddSubgroup H hH))) := rfl

/-- Unfolding equivalence for `IsEquidistributedOnSubgroup`. -/
@[simp, grind =]
theorem isEquidistributedOnSubgroup_iff {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) (v : ℕ → H) :
    IsEquidistributedOnSubgroup H hH v ↔
      ∀ F : C(H, ℂ), Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n))
        Filter.atTop (nhds (∫ z : H, F z ∂haarProbAddSubgroup H hH)) := Iff.rfl

private noncomputable def multSubgroupEquivTilde {f : ℕ}
    (H : AddSubgroup (UnitAddTorus (Fin f))) :
    Multiplicative H ≃ₜ*
      Subgroup.comap (torusEquivPiCircle f).symm.toMonoidHom H.toSubgroup :=
  let e := torusEquivPiCircle f
  let toFun : Multiplicative H →
      Subgroup.comap (torusEquivPiCircle f).symm.toMonoidHom H.toSubgroup := fun g ↦
    ⟨e (Multiplicative.ofAdd (Multiplicative.toAdd g).1),
      (mem_comap_torusEquivPiCircle_iff H _).mpr (by
        change Multiplicative.toAdd
          (e.symm (e (Multiplicative.ofAdd (Multiplicative.toAdd g).1))) ∈ H
        rw [e.symm_apply_apply, toAdd_ofAdd]
        exact (Multiplicative.toAdd g).2)⟩
  let invFun : Subgroup.comap (torusEquivPiCircle f).symm.toMonoidHom H.toSubgroup →
      Multiplicative H := fun w ↦
    Multiplicative.ofAdd ⟨Multiplicative.toAdd (e.symm w.1),
      (mem_comap_torusEquivPiCircle_iff H w.1).mp w.2⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun g ↦ by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      simp [toFun, invFun]
    right_inv := fun w ↦ by
      apply Subtype.ext
      simp [toFun, invFun]
    map_mul' := fun g₁ g₂ ↦ by
      apply Subtype.ext
      change e (Multiplicative.ofAdd
        ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1)) =
        e (Multiplicative.ofAdd (Multiplicative.toAdd g₁).1) *
          e (Multiplicative.ofAdd (Multiplicative.toAdd g₂).1)
      rw [ofAdd_add, map_mul]
    continuous_toFun := Continuous.subtype_mk
      (e.continuous.comp (continuous_ofAdd.comp
        (continuous_subtype_val.comp continuous_toAdd))) _
    continuous_invFun := continuous_ofAdd.comp
      (Continuous.subtype_mk (continuous_toAdd.comp
        (e.symm.continuous.comp continuous_subtype_val)) _) }

private noncomputable def monomialCharOnMult {f : ℕ}
    (H : AddSubgroup (UnitAddTorus (Fin f))) (m : Fin f → ℤ) :
    PontryaginDual (Multiplicative H) :=
  let e := torusEquivPiCircle f
  let emb : Multiplicative H →ₜ* (Fin f → Circle) :=
    { toFun := fun g ↦ e (Multiplicative.ofAdd (Multiplicative.toAdd g).1)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp
      continuous_toFun := e.continuous.comp
        (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)) }
  (PontryaginDual.piCircleMonomial (Finsupp.equivFunOnFinite.symm m)).comp emb

private lemma monomialCharOnMult_coe {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (m : Fin f → ℤ) (g : Multiplicative H) :
    (monomialCharOnMult H m g : ℂ) = UnitAddTorus.mFourier m (Multiplicative.toAdd g).1 :=
  piCircleMonomial_torusEquivPiCircle_coe f m (Multiplicative.toAdd g).1

private lemma monomialCharOnMult_eq_one_iff {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (m : Fin f → ℤ) :
    monomialCharOnMult H m = 1 ↔ m ∈ annihilator f H := by
  refine ⟨fun h1 z hz ↦ ?_, fun hm ↦ ?_⟩
  · have h := congrArg (fun χ : PontryaginDual (Multiplicative H) ↦
      (χ (Multiplicative.ofAdd ⟨z, hz⟩) : ℂ)) h1
    simpa [monomialCharOnMult_coe] using h
  · ext1 g
    apply Circle.coe_injective
    rw [monomialCharOnMult_coe, PontryaginDual.one_apply, Circle.coe_one]
    exact hm (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2

private lemma surjective_monomialCharOnMult {f : ℕ} (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) :
    Function.Surjective (monomialCharOnMult H) := by
  intro ψ
  let e := torusEquivPiCircle f
  let Htilde : Subgroup (Fin f → Circle) := Subgroup.comap e.symm.toMonoidHom H.toSubgroup
  have hHtilde_closed : IsClosed (Htilde : Set (Fin f → Circle)) :=
    hH.preimage (continuous_toAdd.comp e.symm.continuous)
  let eqv := multSubgroupEquivTilde H
  let eqvSymmHom : Htilde →ₜ* Multiplicative H := ⟨eqv.symm.toMonoidHom, eqv.symm.continuous⟩
  let ψtilde : PontryaginDual Htilde := ψ.comp eqvSymmHom
  obtain ⟨φ, hφ⟩ := PontryaginDual.surjective_map_subtype Htilde hHtilde_closed ψtilde
  obtain ⟨u, hu⟩ := PontryaginDual.surjective_piCircleMonomial φ
  refine ⟨Finsupp.equivFunOnFinite u, ?_⟩
  ext1 g
  have h1 : (PontryaginDual.map ⟨Htilde.subtype, continuous_subtype_val⟩ φ) (eqv g) =
      ψtilde (eqv g) :=
    congrArg (fun χ : PontryaginDual Htilde ↦ χ (eqv g)) hφ
  have h2 : ψtilde (eqv g) = ψ g := by
    change ψ (eqv.symm (eqv g)) = ψ g
    rw [eqv.symm_apply_apply]
  rw [← h2, ← h1]
  change (PontryaginDual.piCircleMonomial (Finsupp.equivFunOnFinite.symm
    (Finsupp.equivFunOnFinite u))) (e (Multiplicative.ofAdd (Multiplicative.toAdd g).1)) =
    φ (eqv g).1
  rw [Finsupp.equivFunOnFinite.symm_apply_apply u, hu]
  rfl

private lemma tendsto_cesaro_of_forall_pontryaginDual
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (w : ℕ → K)
    (hchar : ∀ ψ : PontryaginDual K, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ψ (w n) : ℂ))
      Filter.atTop (nhds (∫ x : K, (ψ x : ℂ) ∂TauCeti.haarProb K)))
    (F : C(K, ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n))
      Filter.atTop (nhds (∫ x : K, F x ∂TauCeti.haarProb K)) := by
  have hSpan : ∀ G ∈ Submodule.span ℂ
      (Set.range (PontryaginDual.toContinuousMap (G := K))),
      Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n))
        Filter.atTop (nhds (∫ x : K, G x ∂TauCeti.haarProb K)) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨ψ, rfl⟩
      simp_rw [PontryaginDual.toContinuousMap_apply]
      exact hchar ψ
    | zero =>
      simp
    | add G₁ G₂ _ _ h₁ h₂ =>
      have hi₁ : Integrable G₁ (TauCeti.haarProb K) :=
        G₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi₂ : Integrable G₂ (TauCeti.haarProb K) :=
        G₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hadd := h₁.add h₂
      change Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (G₁ (w n) + G₂ (w n)))
        Filter.atTop (nhds (∫ x : K, (G₁ x + G₂ x) ∂TauCeti.haarProb K))
      rw [MeasureTheory.integral_add hi₁ hi₂]
      refine hadd.congr fun N ↦ ?_
      simp only [Finset.sum_add_distrib, mul_add]
    | smul c G₁ _ h₁ =>
      have hsmul := h₁.const_mul c
      change Filter.Tendsto
        (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, c * G₁ (w n))
        Filter.atTop (nhds (∫ x : K, c * G₁ x ∂TauCeti.haarProb K))
      rw [MeasureTheory.integral_const_mul]
      refine hsmul.congr fun N ↦ ?_
      simp only [← Finset.mul_sum]
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : F ∈ closure (Submodule.span ℂ
      (Set.range (PontryaginDual.toContinuousMap (G := K))) :
      Set C(K, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact PontryaginDual.dense_span_toContinuousMap F
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hFG
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hSpan G hG) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN₀' := hN₀ N (le_of_max_le_left hN)
  rw [dist_eq_norm] at hN₀'
  have havg_bound :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n) -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n)‖ ≤ ‖F - G‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := le_of_max_le_right hN; omega)
    rw [inv_mul_le_iff₀ hNpos]
    calc ‖∑ n ∈ Finset.Icc 1 N, (F (w n) - G (w n))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(F - G) (w n)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 N, ‖F - G‖ :=
          Finset.sum_le_sum fun n _ ↦ (F - G).norm_coe_le_norm (w n)
      _ = (N : ℝ) * ‖F - G‖ := by simp
  have hint_bound :
      ‖∫ x : K, G x ∂TauCeti.haarProb K - ∫ x : K, F x ∂TauCeti.haarProb K‖ ≤ ‖F - G‖ := by
    have hiF : Integrable F (TauCeti.haarProb K) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable G (TauCeti.haarProb K) :=
      G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_sub hiG hiF]
    have hle : ∀ x : K, ‖G x - F x‖ ≤ ‖F - G‖ := fun x ↦ by
      rw [norm_sub_rev]
      exact (F - G).norm_coe_le_norm x
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := TauCeti.haarProb K) (Eventually.of_forall hle)
  rw [dist_eq_norm]
  have hsplit :
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n) - ∫ x : K, F x ∂TauCeti.haarProb K =
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n) -
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n)) +
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n) - ∫ x : K, G x ∂TauCeti.haarProb K) +
        (∫ x : K, G x ∂TauCeti.haarProb K - ∫ x : K, F x ∂TauCeti.haarProb K) := by ring
  have htri :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n) - ∫ x : K, F x ∂TauCeti.haarProb K‖ ≤
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (w n) -
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n)‖ +
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, G (w n) - ∫ x : K, G x ∂TauCeti.haarProb K‖ +
        ‖∫ x : K, G x ∂TauCeti.haarProb K - ∫ x : K, F x ∂TauCeti.haarProb K‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Subtorus Weyl criterion: a sequence $v : \mathbb{N} \to H$ in a closed subgroup
$H \le \mathbb{T}^f$ is equidistributed on $H$ with respect to Haar measure if and only if every
monomial character outside $\mathrm{Ann}(H)$ has vanishing Cesàro average along $v$. -/
theorem isEquidistributedOnSubgroup_iff_weyl {f : ℕ}
    (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) (v : ℕ → H) :
    IsEquidistributedOnSubgroup H hH v ↔
      ∀ m : Fin f → ℤ, m ∉ annihilator f H →
        Filter.Tendsto
          (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier m (v n).1)
          Filter.atTop (nhds 0) := by
  classical
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let _ : MeasurableSpace (Multiplicative H) := borel (Multiplicative H)
  have _ : BorelSpace (Multiplicative H) := ⟨rfl⟩
  refine ⟨fun hEq m hm ↦ ?_, fun hWeyl F ↦ ?_⟩
  · let F : C(H, ℂ) :=
      ⟨fun z ↦ UnitAddTorus.mFourier m z.1,
        (UnitAddTorus.mFourier m).continuous.comp continuous_subtype_val⟩
    have hF := hEq F
    have hint : (∫ z : H, F z ∂haarProbAddSubgroup H hH) = 0 := by
      rw [integral_haarProbAddSubgroup_eq_integral_mult H hH F F.continuous]
      have hchar : (fun x : Multiplicative H ↦ F (Multiplicative.toAdd x)) =
          fun x ↦ ((monomialCharOnMult H m x : Circle) : ℂ) := by
        ext x
        exact (monomialCharOnMult_coe H m x).symm
      rw [hchar, PontryaginDual.integral_eq_ite (monomialCharOnMult H m)]
      have hne : monomialCharOnMult H m ≠ 1 := (monomialCharOnMult_eq_one_iff H m).not.mpr hm
      simp [hne]
    rw [hint] at hF
    exact hF
  · let Fmult : C(Multiplicative H, ℂ) :=
      ⟨fun x ↦ F (Multiplicative.toAdd x), F.continuous.comp continuous_toAdd⟩
    have hint_eq : (∫ z : H, F z ∂haarProbAddSubgroup H hH) =
        ∫ x : Multiplicative H, Fmult x ∂TauCeti.haarProb (Multiplicative H) :=
      integral_haarProbAddSubgroup_eq_integral_mult H hH F F.continuous
    rw [hint_eq]
    have hv_eq : ∀ n : ℕ, F (v n) = Fmult (Multiplicative.ofAdd (v n)) := fun _ ↦ rfl
    simp_rw [hv_eq]
    let w : ℕ → Multiplicative H := fun n ↦ Multiplicative.ofAdd (v n)
    refine tendsto_cesaro_of_forall_pontryaginDual w (fun ψ ↦ ?_) Fmult
    rw [PontryaginDual.integral_eq_ite ψ]
    split_ifs with hψ1
    · subst hψ1
      have h1_const : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) Filter.atTop (nhds 1) :=
        tendsto_const_nhds
      refine h1_const.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [inv_mul_cancel₀ hN0]
    · obtain ⟨m, rfl⟩ := surjective_monomialCharOnMult H hH ψ
      have hm : m ∉ annihilator f H := fun hmem ↦
        hψ1 ((monomialCharOnMult_eq_one_iff H m).mpr hmem)
      refine (hWeyl m hm).congr fun N ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ (monomialCharOnMult_coe H m (w n)).symm

/-- Hitting theorem on closed subgroups $H \le \mathbb{T}^f$: if $v : \mathbb{N} \to H$ is
equidistributed on $H$ with respect to Haar measure, then for every $\varepsilon > 0$ the set of
$n \ge 1$ whose every torus coordinate lies within distance $\varepsilon$ of $0$ has strictly
positive lower asymptotic density. -/
theorem pos_lowerAsymptoticDensity_norm_lt_of_equidistributed {f : ℕ}
    (H : AddSubgroup (UnitAddTorus (Fin f)))
    (hH : IsClosed (H : Set (UnitAddTorus (Fin f)))) (v : ℕ → H)
    (hv : IsEquidistributedOnSubgroup H hH v) {ε : ℝ} (hε : 0 < ε) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ ∀ j : Fin f, ‖(v n).1 j‖ < ε} := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let s : Set H := {z : H | ∃ j : Fin f, ε ≤ ‖z.1 j‖}
  let t : Set H := {(0 : H)}
  have hs : IsClosed s := by
    have hs_eq : s = ⋃ j : Fin f, {z : H | ε ≤ ‖z.1 j‖} := by
      ext z
      simp [s]
    rw [hs_eq]
    refine isClosed_iUnion_of_finite fun j ↦ isClosed_le continuous_const ?_
    exact continuous_norm.comp ((continuous_apply j).comp continuous_subtype_val)
  have ht : IsClosed t := isClosed_singleton
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_right]
    rintro z rfl ⟨j, hj⟩
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, norm_zero] at hj
    linarith
  obtain ⟨F, hFs, hFt, hF_Icc⟩ := exists_continuous_zero_one_of_isClosed hs ht hdisj
  have hF_pos : 0 < ∫ z : H, F z ∂haarProbAddSubgroup H hH :=
    integral_pos_haarProbAddSubgroup H hH (fun z ↦ (hF_Icc z).1) (z₀ := 0) <| by
      rw [hFt (Set.mem_singleton (0 : H))]
      exact one_ne_zero
  let Fc : C(H, ℂ) := ⟨fun z ↦ (F z : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have hLimC := hv Fc
  have hLimR : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n))
      Filter.atTop (nhds (∫ z : H, F z ∂haarProbAddSubgroup H hH)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hLimC
    dsimp only [Function.comp_def] at hre
    have hL : (fun N : ℕ ↦ ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Fc (v n)).re) =
        fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n) := by
      ext N
      simp only [Fc, ContinuousMap.coe_mk, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR : (∫ z : H, Fc z ∂haarProbAddSubgroup H hH).re =
        ∫ z : H, F z ∂haarProbAddSubgroup H hH := by
      change (∫ z : H, (F z : ℂ) ∂haarProbAddSubgroup H hH).re = _
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rwa [hL, hR] at hre
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ j : Fin f, ‖(v n).1 j‖ < ε}
  let u : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (v n)
  let d : ℕ → ℝ := fun N ↦ ((Set.Iic N ∩ S).ncard : ℝ) / (N : ℝ)
  have hu_le_d : ∀ N : ℕ, u N ≤ d N := fun N ↦ by
    classical
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [u, d]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hSet : Set.Iic N ∩ S =
        ((Finset.Icc 1 N).filter (fun n ↦ ∀ j : Fin f, ‖(v n).1 j‖ < ε) : Finset ℕ) := by
      ext n
      simp only [S, Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_Icc]
      tauto
    dsimp only [u, d]
    rw [hSet, Set.ncard_coe_finset, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs with hn
    · exact (hF_Icc (v n)).2
    · push Not at hn
      have hmem : v n ∈ s := hn
      rw [hFs hmem, Pi.zero_apply]
  have hu_liminf : Filter.liminf u Filter.atTop = ∫ z : H, F z ∂haarProbAddSubgroup H hH :=
    hLimR.liminf_eq
  have hle_liminf : Filter.liminf u Filter.atTop ≤ Filter.liminf d Filter.atTop := by
    refine Filter.liminf_le_liminf (Eventually.of_forall hu_le_d)
      hLimR.isBoundedUnder_ge ?_
    refine Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := 1) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [d]
    · have hcard : (Set.Iic N ∩ S).ncard ≤ N := by
        classical
        have hsub : Set.Iic N ∩ S ⊆ (Finset.Icc 1 N : Finset ℕ) := fun n hn ↦ by
          simp only [S, Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_Icc] at hn ⊢
          exact ⟨hn.2.1, hn.1⟩
        calc (Set.Iic N ∩ S).ncard
            ≤ (Finset.Icc 1 N : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = (Finset.Icc 1 N).card := Set.ncard_coe_finset _
          _ = N := by simp
      dsimp only [d]
      rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact_mod_cast hcard
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div S]
  exact hF_pos.trans_le (hu_liminf ▸ hle_liminf)

end Papers.arxiv_2511_06650

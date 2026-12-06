module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Complex.MultivariateMeromorphic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2511_00889.BigDomProof

import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Meromorphic Extension and Singular Hyperplane Arrangement for Multiple Polylogarithms

Global meromorphic continuation of the multiple polylogarithm $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$
from $U_r$ and $U_r(\mathbf{z})$ to $\mathbb{C}^r$, characterization of its singular hyperplane
arrangement, uniqueness off the singular locus, and entireness vs. conditional-divergence phenomena
(`arXiv:2511.00889v1`), proved under standard Lean axioms.

## Main declarations

- `unitPrefixFinset`, `unitPrefixEnum`, `polesMalfSingularSet`, `unitPrefixRank`,
  `polesMalfUpperSet`: increasing enumeration of unit-product prefixes $z_{[1, i_j]} = 1$ and the
  singular hyperplane locus of $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ in $\mathbb{C}^r$.
- `polesMalfSingularSet_eq`, `polesMalfSingularSet_eq_empty_of_forall_ne_one`,
  `isClosed_polesMalfUpperSet`, `isClosed_polesMalfSingularSet`,
  `exists_countable_hyperplanes_polesMalfSingularSet`, `disjoint_domainUz_polesMalfSingularSet`,
  `disjoint_domainU_polesMalfSingularSet`: structural, topological, countable-hyperplane, and
  domain-disjointness properties of `polesMalfSingularSet`.
- `poles_malf`, `poles_malf_unique`: global meromorphic continuation of
  $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ to $\mathbb{C}^r$ for $|z_i| \le 1$, holomorphicity off
  `polesMalfSingularSet z` (and on all of $\mathbb{C}^r$ when every prefix product is $\ne 1$), and
  uniqueness off `polesMalfSingularSet z`.
- `entire_extension_neg_one_one_and_divergent_at_one_zero`: global entire continuation of
  $\mathrm{Li}_{(-1, 1)}(s_1, s_2)$ to $\mathbb{C}^2$ paired with divergence of the partial sums at
  $(1, 0)$.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1, Theorem `\label{poles-malf}` (lines 136–158): `unitPrefixFinset`, `unitPrefixEnum`,
  `polesMalfSingularSet`, `unitPrefixRank`, `polesMalfUpperSet`, `polesMalfSingularSet_eq`,
  `poles_malf`, `poles_malf_unique`.
- Section 1 (lines 171–173): `entire_extension_neg_one_one_and_divergent_at_one_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00889

open Filter Function Metric Set Topology

/-! ### Singular Hyperplane Arrangement -/

/-- Finite set of coordinates `i : Fin r` whose prefix product $z_{[1, i+1]}$ equals $1$. -/
noncomputable def unitPrefixFinset {r : ℕ} (z : Fin r → ℂ) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ subProd z 0 i.1 = 1

/-- Definitional unfolding of `unitPrefixFinset`. -/
theorem unitPrefixFinset_def {r : ℕ} (z : Fin r → ℂ) :
    unitPrefixFinset z = Finset.univ.filter fun i ↦ subProd z 0 i.1 = 1 := by rfl

@[simp, grind =] theorem mem_unitPrefixFinset_iff {r : ℕ} {z : Fin r → ℂ} {i : Fin r} :
    i ∈ unitPrefixFinset z ↔ subProd z 0 i.1 = 1 := by
  simp [unitPrefixFinset_def]

/-- Strictly increasing enumeration $i_1 < \cdots < i_m$ of `unitPrefixFinset z`. -/
noncomputable def unitPrefixEnum {r : ℕ} (z : Fin r → ℂ) :
    Fin (unitPrefixFinset z).card ↪o Fin r :=
  (unitPrefixFinset z).orderEmbOfFin rfl

/-- Definitional unfolding of `unitPrefixEnum`. -/
theorem unitPrefixEnum_def {r : ℕ} (z : Fin r → ℂ) :
    unitPrefixEnum z = (unitPrefixFinset z).orderEmbOfFin rfl := by rfl

/-- Candidate singular hyperplane locus of $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ in $\mathbb{C}^r$:
empty when no prefix product equals $1$; when $i_1 = 1$, the hyperplane $s_1 = 1$ together with
$s_1 + \cdots + s_{i_j} = n$ for $2 \le j \le m$ and $n \in \mathbb{Z}_{\le j}$; when $i_1 \ne 1$,
the hyperplanes $s_1 + \cdots + s_{i_j} = n$ for $1 \le j \le m$ and $n \in \mathbb{Z}_{\le j}$. -/
noncomputable def polesMalfSingularSet {r : ℕ} (z : Fin r → ℂ) : Set (Fin r → ℂ) :=
  if h : 0 < (unitPrefixFinset z).card then
    if (unitPrefixEnum z ⟨0, h⟩).1 = 0 then
      {s | s (unitPrefixEnum z ⟨0, h⟩) = 1} ∪
        ⋃ (j : Fin (unitPrefixFinset z).card) (_ : 1 ≤ j.1)
          (n : {n : ℤ // n ≤ (j.1 : ℤ) + 1}),
          {s | ∑ k ∈ Finset.Iic (unitPrefixEnum z j), s k = (n.1 : ℂ)}
    else
      ⋃ (j : Fin (unitPrefixFinset z).card) (n : {n : ℤ // n ≤ (j.1 : ℤ) + 1}),
        {s | ∑ k ∈ Finset.Iic (unitPrefixEnum z j), s k = (n.1 : ℂ)}
  else ∅

/-- Definitional unfolding of `polesMalfSingularSet`. -/
theorem polesMalfSingularSet_def {r : ℕ} (z : Fin r → ℂ) :
    polesMalfSingularSet z =
      if h : 0 < (unitPrefixFinset z).card then
        if (unitPrefixEnum z ⟨0, h⟩).1 = 0 then
          {s | s (unitPrefixEnum z ⟨0, h⟩) = 1} ∪
            ⋃ (j : Fin (unitPrefixFinset z).card) (_ : 1 ≤ j.1)
              (n : {n : ℤ // n ≤ (j.1 : ℤ) + 1}),
              {s | ∑ k ∈ Finset.Iic (unitPrefixEnum z j), s k = (n.1 : ℂ)}
        else
          ⋃ (j : Fin (unitPrefixFinset z).card) (n : {n : ℤ // n ≤ (j.1 : ℤ) + 1}),
            {s | ∑ k ∈ Finset.Iic (unitPrefixEnum z j), s k = (n.1 : ℂ)}
      else ∅ := by rfl

/-- Number of unit-product prefixes up to coordinate `i` inclusive. -/
noncomputable def unitPrefixRank {r : ℕ} (z : Fin r → ℂ) (i : Fin r) : ℕ :=
  ((Finset.Iic i).filter fun t ↦ subProd z 0 t.1 = 1).card

/-- Definitional unfolding of `unitPrefixRank`. -/
theorem unitPrefixRank_def {r : ℕ} (z : Fin r → ℂ) (i : Fin r) :
    unitPrefixRank z i = ((Finset.Iic i).filter fun t ↦ subProd z 0 t.1 = 1).card := by rfl

/-- Higher-index hyperplane union consisting of $\sum_{k \le i} s_k = n$ over all $i$ with
$0 < i$, $z_{[1, i+1]} = 1$, and $n \le \mathrm{unitPrefixRank}(z, i)$. -/
noncomputable def polesMalfUpperSet {r : ℕ} (z : Fin r → ℂ) : Set (Fin r → ℂ) :=
  {s | ∃ i : Fin r, 0 < i.1 ∧ subProd z 0 i.1 = 1 ∧
    ∃ n : ℤ, n ≤ (unitPrefixRank z i : ℤ) ∧ ∑ k ∈ Finset.Iic i, s k = (n : ℂ)}

/-- Definitional unfolding of `polesMalfUpperSet`. -/
theorem polesMalfUpperSet_def {r : ℕ} (z : Fin r → ℂ) :
    polesMalfUpperSet z =
      {s | ∃ i : Fin r, 0 < i.1 ∧ subProd z 0 i.1 = 1 ∧
        ∃ n : ℤ, n ≤ (unitPrefixRank z i : ℤ) ∧ ∑ k ∈ Finset.Iic i, s k = (n : ℂ)} := by rfl

@[simp, grind =] theorem mem_polesMalfUpperSet_iff {r : ℕ} {z s : Fin r → ℂ} :
    s ∈ polesMalfUpperSet z ↔
      ∃ i : Fin r, 0 < i.1 ∧ subProd z 0 i.1 = 1 ∧
        ∃ n : ℤ, n ≤ (unitPrefixRank z i : ℤ) ∧ ∑ k ∈ Finset.Iic i, s k = (n : ℂ) := by rfl

@[simp] theorem polesMalfSingularSet_eq_empty_of_forall_ne_one {r : ℕ} {z : Fin r → ℂ}
    (h : ∀ i : Fin r, subProd z 0 i.1 ≠ 1) : polesMalfSingularSet z = ∅ := by
  have hempty : unitPrefixFinset z = ∅ := by
    ext i; simp [h i]
  simp [polesMalfSingularSet_def, hempty]

private lemma unitPrefixRank_enum {r : ℕ} (z : Fin r → ℂ)
    (j : Fin (unitPrefixFinset z).card) :
    unitPrefixRank z (unitPrefixEnum z j) = j.1 + 1 := by
  have hset : ((Finset.Iic (unitPrefixEnum z j)).filter fun t ↦ subProd z 0 t.1 = 1) =
      (Finset.Iic j).map (unitPrefixEnum z).toEmbedding := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨ht_le, ht_prod⟩ ↦ ?_, ?_⟩
    · have ht_mem : t ∈ Set.range (unitPrefixEnum z) := by
        rw [unitPrefixEnum_def, Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (mem_unitPrefixFinset_iff.mpr ht_prod)
      rcases ht_mem with ⟨k, rfl⟩
      exact ⟨k, (unitPrefixEnum z).le_iff_le.mp ht_le, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(unitPrefixEnum z).le_iff_le.mpr hk, mem_unitPrefixFinset_iff.mp ?_⟩
      rw [unitPrefixEnum_def]
      exact Finset.orderEmbOfFin_mem _ rfl k
  rw [unitPrefixRank_def, hset, Finset.card_map, Fin.card_Iic]

private lemma exists_unitPrefixEnum_eq {r : ℕ} {z : Fin r → ℂ} {i : Fin r}
    (hi : subProd z 0 i.1 = 1) :
    ∃ j : Fin (unitPrefixFinset z).card, unitPrefixEnum z j = i := by
  have hmem : i ∈ Set.range (unitPrefixEnum z) := by
    rw [unitPrefixEnum_def, Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (mem_unitPrefixFinset_iff.mpr hi)
  exact hmem

private lemma unitPrefixEnum_mem {r : ℕ} (z : Fin r → ℂ)
    (j : Fin (unitPrefixFinset z).card) :
    subProd z 0 (unitPrefixEnum z j).1 = 1 := by
  rw [← mem_unitPrefixFinset_iff, unitPrefixEnum_def]
  exact Finset.orderEmbOfFin_mem _ rfl j

/-- Unified characterization of `polesMalfSingularSet z` for `1 ≤ r` as the optional coordinate
hyperplane `{s | s 0 = 1}` (present iff `z 0 = 1`) together with `polesMalfUpperSet z`. -/
theorem polesMalfSingularSet_eq {r : ℕ} (hr : 1 ≤ r) (z : Fin r → ℂ) :
    polesMalfSingularSet z =
      (if z ⟨0, hr⟩ = 1 then {s | s ⟨0, hr⟩ = 1} else ∅) ∪ polesMalfUpperSet z := by
  by_cases hz0 : z ⟨0, hr⟩ = 1
  · have h0_mem : (⟨0, hr⟩ : Fin r) ∈ unitPrefixFinset z := by
      rw [mem_unitPrefixFinset_iff, subProd_self z hr]; exact hz0
    have hcard : 0 < (unitPrefixFinset z).card := Finset.card_pos.mpr ⟨⟨0, hr⟩, h0_mem⟩
    obtain ⟨j₀, hj₀⟩ := exists_unitPrefixEnum_eq (i := ⟨0, hr⟩) (by rwa [subProd_self z hr])
    have he0_le : (unitPrefixEnum z ⟨0, hcard⟩).1 ≤ 0 := by
      have hle : unitPrefixEnum z ⟨0, hcard⟩ ≤ unitPrefixEnum z j₀ :=
        (unitPrefixEnum z).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [hj₀] using Fin.le_def.mp hle
    have he0_val : (unitPrefixEnum z ⟨0, hcard⟩).1 = 0 := Nat.eq_zero_of_le_zero he0_le
    have he0_eq : unitPrefixEnum z ⟨0, hcard⟩ = ⟨0, hr⟩ := Fin.ext he0_val
    rw [polesMalfSingularSet_def, dite_eq_left hcard, ite_eq_left he0_val, ite_eq_left hz0, he0_eq]
    congr 1; ext s
    simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, mem_polesMalfUpperSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj1, n, hn, hsum⟩
      have hj_pos : (⟨0, hcard⟩ : Fin (unitPrefixFinset z).card) < j :=
        Fin.mk_lt_mk.mpr hj1
      have hej_pos : 0 < (unitPrefixEnum z j).1 := by
        have hlt := (unitPrefixEnum z).lt_iff_lt.mpr hj_pos
        rwa [he0_eq, Fin.lt_def] at hlt
      refine ⟨unitPrefixEnum z j, hej_pos, unitPrefixEnum_mem z j, n, ?_, hsum⟩
      rw [unitPrefixRank_enum]; omega
    · rintro ⟨i, hi_pos, hi_prod, n, hn, hsum⟩
      obtain ⟨j, rfl⟩ := exists_unitPrefixEnum_eq hi_prod
      have hj1 : 1 ≤ j.1 := by
        by_contra hj0
        have hjeq : j = ⟨0, hcard⟩ := Fin.ext (by omega)
        rw [hjeq, he0_val] at hi_pos; exact lt_irrefl 0 hi_pos
      refine ⟨j, hj1, n, ?_, hsum⟩
      rw [unitPrefixRank_enum] at hn; omega
  · rw [ite_eq_right hz0, empty_union]
    by_cases hcard : 0 < (unitPrefixFinset z).card
    · have he0_ne : (unitPrefixEnum z ⟨0, hcard⟩).1 ≠ 0 := fun h0 ↦ by
        have hprod := unitPrefixEnum_mem z ⟨0, hcard⟩
        have heq : unitPrefixEnum z ⟨0, hcard⟩ = ⟨0, hr⟩ := Fin.ext h0
        rw [heq, subProd_self z hr] at hprod
        exact hz0 hprod
      rw [polesMalfSingularSet_def, dite_eq_left hcard, ite_eq_right he0_ne]
      ext s
      simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, mem_polesMalfUpperSet_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, n, hn, hsum⟩
        have hej_pos : 0 < (unitPrefixEnum z j).1 := by
          have hle : (unitPrefixEnum z ⟨0, hcard⟩).1 ≤ (unitPrefixEnum z j).1 :=
            Fin.le_def.mp ((unitPrefixEnum z).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          omega
        refine ⟨unitPrefixEnum z j, hej_pos, unitPrefixEnum_mem z j, n, ?_, hsum⟩
        rw [unitPrefixRank_enum]; omega
      · rintro ⟨i, _, hi_prod, n, hn, hsum⟩
        obtain ⟨j, rfl⟩ := exists_unitPrefixEnum_eq hi_prod
        refine ⟨j, n, ?_, hsum⟩
        rw [unitPrefixRank_enum] at hn; omega
    · rw [polesMalfSingularSet_def, dite_eq_right hcard]
      ext s
      simp only [mem_empty_iff_false, mem_polesMalfUpperSet_iff, false_iff, not_exists, not_and]
      intro i _ hi_prod
      exact False.elim (hcard (Finset.card_pos.mpr ⟨i, mem_unitPrefixFinset_iff.mpr hi_prod⟩))

/-! ### Locally Finite Hyperplane Representation, Closedness, and Domain Disjointness -/

private noncomputable def prefixSumCLM (r : ℕ) (i : Fin r) : (Fin r → ℂ) →L[ℂ] ℂ :=
  ∑ k ∈ Finset.Iic i, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) k

private lemma prefixSumCLM_apply {r : ℕ} (i : Fin r) (s : Fin r → ℂ) :
    prefixSumCLM r i s = ∑ k ∈ Finset.Iic i, s k := by
  simp [prefixSumCLM]

private lemma prefixSumCLM_ne_zero {r : ℕ} (i : Fin r) : prefixSumCLM r i ≠ 0 := by
  intro h0
  have heval := ContinuousLinearMap.ext_iff.mp h0 (Pi.single i (1 : ℂ))
  rw [prefixSumCLM_apply, zero_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ Pi.single_eq_of_ne hki 1)
      (fun hi ↦ absurd (Finset.mem_Iic.mpr le_rfl) hi),
    Pi.single_eq_same] at heval
  exact one_ne_zero heval

private abbrev UpperIndex {r : ℕ} (z : Fin r → ℂ) : Type :=
  {p : Fin r × ℤ // 0 < p.1.1 ∧ subProd z 0 p.1.1 = 1 ∧ p.2 ≤ (unitPrefixRank z p.1 : ℤ)}

private noncomputable def upperCLM {r : ℕ} (z : Fin r → ℂ) (idx : UpperIndex z) :
    (Fin r → ℂ) →L[ℂ] ℂ :=
  prefixSumCLM r idx.1.1

private def upperConst {r : ℕ} (z : Fin r → ℂ) (idx : UpperIndex z) : ℂ :=
  (idx.1.2 : ℂ)

private lemma polesMalfUpperSet_eq_iUnion {r : ℕ} (z : Fin r → ℂ) :
    polesMalfUpperSet z = ⋃ idx : UpperIndex z, {s | upperCLM z idx s = upperConst z idx} := by
  ext s
  simp only [mem_polesMalfUpperSet_iff, mem_iUnion, mem_ofPred_eq, Subtype.exists, Prod.exists,
    upperCLM, upperConst, prefixSumCLM_apply]
  exact ⟨fun ⟨i, hi, hp, n, hn, hs⟩ ↦ ⟨i, n, ⟨hi, hp, hn⟩, hs⟩,
    fun ⟨i, n, ⟨hi, hp, hn⟩, hs⟩ ↦ ⟨i, hi, hp, n, hn, hs⟩⟩

private lemma locallyFinite_upperHyperplanes {r : ℕ} (z : Fin r → ℂ) :
    LocallyFinite (fun idx : UpperIndex z ↦ {s | upperCLM z idx s = upperConst z idx}) := by
  intro p
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, ?_⟩
  let B : ℕ := ⌈(r : ℝ) * (‖p‖ + 1)⌉₊
  let S : Finset (Fin r × ℤ) := Finset.univ ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hsub : {idx : UpperIndex z |
      ({s | upperCLM z idx s = upperConst z idx} ∩ Metric.ball p 1).Nonempty} ⊆
      Subtype.val ⁻¹' (S : Set (Fin r × ℤ)) := by
    rintro ⟨⟨i, n⟩, _⟩ ⟨s, hsL, hsp⟩
    simp only [mem_preimage, Finset.mem_coe, S, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc]
    have hsnorm : ‖s‖ ≤ ‖p‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hsp
      calc ‖s‖ = ‖(s - p) + p‖ := by abel_nf
        _ ≤ ‖s - p‖ + ‖p‖ := norm_add_le _ _
        _ ≤ 1 + ‖p‖ := by linarith
        _ = ‖p‖ + 1 := add_comm _ _
    have hn_norm : |(n : ℝ)| ≤ (B : ℝ) := by
      have heq : ‖(n : ℂ)‖ = ‖∑ k ∈ Finset.Iic i, s k‖ := by
        simpa [upperCLM, upperConst, prefixSumCLM_apply] using congrArg norm hsL.symm
      rw [Complex.norm_intCast] at heq
      calc |(n : ℝ)| = ‖∑ k ∈ Finset.Iic i, s k‖ := heq
        _ ≤ ∑ k ∈ Finset.Iic i, ‖s k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin r, (‖p‖ + 1) :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans
              (Finset.sum_le_sum fun k _ ↦ (norm_le_pi_norm s k).trans hsnorm)
        _ = (r : ℝ) * (‖p‖ + 1) := by simp; ring
        _ ≤ (B : ℝ) := Nat.le_ceil _
    have habs := abs_le.mp hn_norm
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact (S.finite_toSet.preimage Subtype.coe_injective.injOn).subset hsub

private abbrev SingIndex {r : ℕ} (z : Fin r → ℂ) : Type :=
  {h : 1 ≤ r // z ⟨0, h⟩ = 1} ⊕ UpperIndex z

private noncomputable def singCLM {r : ℕ} (z : Fin r → ℂ) : SingIndex z → (Fin r → ℂ) →L[ℂ] ℂ
  | Sum.inl h => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) ⟨0, h.1⟩
  | Sum.inr idx => upperCLM z idx

private def singConst {r : ℕ} (z : Fin r → ℂ) : SingIndex z → ℂ
  | Sum.inl _ => 1
  | Sum.inr idx => upperConst z idx

private lemma singCLM_ne_zero {r : ℕ} (z : Fin r → ℂ) (idx : SingIndex z) :
    singCLM z idx ≠ 0 := by
  rcases idx with ⟨hr, _⟩ | idx
  · intro h0
    have heval := ContinuousLinearMap.ext_iff.mp h0 (fun _ ↦ (1 : ℂ))
    simp [singCLM] at heval
  · exact prefixSumCLM_ne_zero idx.1.1

private lemma polesMalfSingularSet_eq_iUnion {r : ℕ} (z : Fin r → ℂ) :
    polesMalfSingularSet z = ⋃ idx : SingIndex z, {s | singCLM z idx s = singConst z idx} := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hempty : polesMalfSingularSet z = ∅ :=
      polesMalfSingularSet_eq_empty_of_forall_ne_one fun i ↦ Fin.elim0 i
    have hidx : IsEmpty (SingIndex z) :=
      ⟨fun x ↦ x.elim (fun ⟨h, _⟩ ↦ by omega) (fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i)⟩
    rw [hempty, iUnion_of_empty]
  · rw [polesMalfSingularSet_eq hr z, iUnion_sum]
    dsimp only [singCLM, singConst]
    rw [← polesMalfUpperSet_eq_iUnion z]
    congr 1
    by_cases hz0 : z ⟨0, hr⟩ = 1
    · rw [ite_eq_left hz0]
      ext s
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, ContinuousLinearMap.proj_apply]
      exact ⟨fun hs ↦ ⟨hr, hz0, hs⟩, fun ⟨_, _, hs⟩ ↦ hs⟩
    · rw [ite_eq_right hz0]
      have hempty : IsEmpty {h : 1 ≤ r // z ⟨0, h⟩ = 1} := ⟨fun ⟨_, h⟩ ↦ hz0 h⟩
      rw [iUnion_of_empty]

private lemma locallyFinite_singHyperplanes {r : ℕ} (z : Fin r → ℂ) :
    LocallyFinite (fun idx : SingIndex z ↦ {s | singCLM z idx s = singConst z idx}) := by
  have hfin : Finite {h : 1 ≤ r // z ⟨0, h⟩ = 1} := Subtype.finite
  exact locallyFinite_sum.mpr ⟨locallyFinite_of_finite _, locallyFinite_upperHyperplanes z⟩

/-- `polesMalfUpperSet z` is closed in `Fin r → ℂ`. -/
theorem isClosed_polesMalfUpperSet {r : ℕ} (z : Fin r → ℂ) :
    IsClosed (polesMalfUpperSet z) := by
  rw [polesMalfUpperSet_eq_iUnion]
  exact (locallyFinite_upperHyperplanes z).isClosed_iUnion fun idx ↦
    isClosed_singleton.preimage (upperCLM z idx).continuous

/-- `polesMalfSingularSet z` is closed in `Fin r → ℂ`. -/
theorem isClosed_polesMalfSingularSet {r : ℕ} (z : Fin r → ℂ) :
    IsClosed (polesMalfSingularSet z) := by
  rw [polesMalfSingularSet_eq_iUnion]
  exact (locallyFinite_singHyperplanes z).isClosed_iUnion fun idx ↦
    isClosed_singleton.preimage (singCLM z idx).continuous

/-- `polesMalfSingularSet z` is covered by a countable family of affine hyperplanes defined by
nonzero continuous linear forms on `Fin r → ℂ`. -/
theorem exists_countable_hyperplanes_polesMalfSingularSet {r : ℕ} (z : Fin r → ℂ) :
    ∃ (ι : Type) (_ : Countable ι) (L : ι → (Fin r → ℂ) →L[ℂ] ℂ) (c : ι → ℂ),
      (∀ idx, L idx ≠ 0) ∧
        polesMalfSingularSet z ⊆ ⋃ idx, {s | L idx s = c idx} :=
  ⟨SingIndex z, inferInstance, singCLM z, singConst z, singCLM_ne_zero z,
    (polesMalfSingularSet_eq_iUnion z).subset⟩

/-- The translation-formula open domain `domainUz z` is disjoint from `polesMalfSingularSet z`. -/
theorem disjoint_domainUz_polesMalfSingularSet {r : ℕ} (z : Fin r → ℂ) :
    Disjoint (domainUz z) (polesMalfSingularSet z) := by
  rw [Set.disjoint_left]
  intro s hsU hsS
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [polesMalfSingularSet_eq_empty_of_forall_ne_one fun i ↦ Fin.elim0 i] at hsS
    exact hsS
  · rw [polesMalfSingularSet_eq hr z] at hsS
    rcases hsS with hs0 | ⟨i, _, _, n, hn, hsum⟩
    · split_ifs at hs0 with hz0
      · have hq1 : qIndex z ≠ 1 := by simp [qIndex_eq_one_iff hr z, hz0]
        have hqgt : 1 < qIndex z := by have := one_le_qIndex z; omega
        have hm0 := (mem_domainUz_iff.mp hsU) ⟨0, hr⟩
        rw [show Finset.Iic (⟨0, hr⟩ : Fin r) = {⟨0, hr⟩} by ext k; simp [Fin.ext_iff, Fin.le_def],
          Finset.sum_singleton] at hm0
        dsimp at hs0
        simp only [zero_add, hqgt, ↓reduceIte, Nat.cast_zero] at hm0
        rw [hs0, Complex.one_re] at hm0
        linarith
      · exact hs0
    · have hre : ∑ k ∈ Finset.Iic i, (s k).re = (n : ℝ) := by
        simpa [Complex.intCast_re] using congrArg Complex.re hsum
      have hmi := (mem_domainUz_iff.mp hsU) i
      rw [hre] at hmi
      have hn_le : (n : ℝ) ≤ (unitPrefixRank z i : ℝ) := by exact_mod_cast hn
      split_ifs at hmi with hq
      · have hrank_le : unitPrefixRank z i ≤ i.1 + 1 := by
          rw [unitPrefixRank_def]
          exact (Finset.card_filter_le _ _).trans (by simp [Fin.card_Iic])
        have hrank_real : (unitPrefixRank z i : ℝ) ≤ (i.1 + 1 : ℝ) := by exact_mod_cast hrank_le
        linarith
      · have hq_le : qIndex z ≤ i.1 + 1 := Nat.not_lt.mp hq
        have hq1 : 1 ≤ qIndex z := one_le_qIndex z
        let q₀ : Fin r := ⟨qIndex z - 1, by omega⟩
        have hq₀_le : q₀ ≤ i := Fin.mk_le_mk.mpr (by omega)
        have hq₀_ne : subProd z 0 q₀.1 ≠ 1 := subProd_qIndex_ne_one (by omega)
        have hsub : ((Finset.Iic i).filter fun t ↦ subProd z 0 t.1 = 1) ⊆
            (Finset.Iic i).erase q₀ := fun t ht ↦ by
          obtain ⟨ht_le, ht_eq⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_erase.mpr ⟨fun h ↦ hq₀_ne (h ▸ ht_eq), ht_le⟩
        have hrank_le : unitPrefixRank z i ≤ i.1 := by
          rw [unitPrefixRank_def]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr hq₀_le), Fin.card_Iic] at hcard
          omega
        have hrank_real : (unitPrefixRank z i : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hrank_le
        linarith

/-- The absolute convergence domain `domainU r` is disjoint from `polesMalfSingularSet z`. -/
theorem disjoint_domainU_polesMalfSingularSet {r : ℕ} (z : Fin r → ℂ) :
    Disjoint (domainU r) (polesMalfSingularSet z) :=
  (disjoint_domainUz_polesMalfSingularSet z).mono_left (domainU_subset_domainUz z)

private lemma disjoint_domainU_polesMalfUpperSet {r : ℕ} (z : Fin r → ℂ) :
    Disjoint (domainU r) (polesMalfUpperSet z) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Set.disjoint_left]; rintro _ _ ⟨i, _⟩; exact Fin.elim0 i
  · refine (disjoint_domainU_polesMalfSingularSet z).mono_right ?_
    rw [polesMalfSingularSet_eq hr z]; exact subset_union_right

/-! ### Exhaustion by Open Convex Half-Spaces and Meromorphic Gluing -/

private def halfSpaceU (r : ℕ) (M : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ m : Fin r, (m.1 + 1 : ℝ) - (M : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re}

private lemma halfSpaceU_zero (r : ℕ) : halfSpaceU r 0 = domainU r := by
  ext s; simp [halfSpaceU, domainU_def]

private lemma isOpen_halfSpaceU (r M : ℕ) : IsOpen (halfSpaceU r M) := by
  rw [show halfSpaceU r M =
      ⋂ m : Fin r, {s : Fin r → ℂ | (m.1 + 1 : ℝ) - (M : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re} by
    ext; simp [halfSpaceU]]
  exact isOpen_iInter_of_finite fun m ↦ isOpen_Ioi.preimage
    (continuous_finsetSum _ fun k _ ↦ Complex.continuous_re.comp (continuous_apply k))

private lemma convex_halfSpaceU (r M : ℕ) : Convex ℝ (halfSpaceU r M) := by
  let f : Fin r → (Fin r → ℂ) →ₗ[ℝ] ℝ := fun m ↦
    ∑ k ∈ Finset.Iic m, Complex.reLm.comp (LinearMap.proj k)
  rw [show halfSpaceU r M = ⋂ m : Fin r, f m ⁻¹' Set.Ioi ((m.1 + 1 : ℝ) - (M : ℝ)) by
    ext s; simp [halfSpaceU, f]]
  exact convex_iInter fun m ↦ (convex_Ioi _).linear_preimage (f m)

private lemma halfSpaceU_mono {r M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    halfSpaceU r M₁ ⊆ halfSpaceU r M₂ := fun _ hs m ↦ by
  have hm := hs m
  have hcast : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast h
  linarith

private lemma iUnion_halfSpaceU (r : ℕ) : (⋃ M : ℕ, halfSpaceU r M) = Set.univ := by
  ext s
  simp only [mem_iUnion, mem_univ, iff_true]
  let g : Fin r → ℝ := fun m ↦ |(m.1 + 1 : ℝ) - ∑ k ∈ Finset.Iic m, (s k).re|
  let B : ℝ := ∑ m : Fin r, g m
  obtain ⟨M, hM⟩ := exists_nat_gt B
  refine ⟨M, fun m ↦ ?_⟩
  have hm : (m.1 + 1 : ℝ) - ∑ k ∈ Finset.Iic m, (s k).re ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (f := g) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m))
  linarith

private lemma sum_Iic_cons_add {r : ℕ} (s : Fin (r + 1) → ℂ) (c : ℂ) (m : Fin (r + 1)) :
    ∑ k ∈ Finset.Iic m, ((Fin.cons (s 0 + c) (Fin.tail s) : Fin (r + 1) → ℂ) k).re =
      c.re + ∑ k ∈ Finset.Iic m, (s k).re := by
  have hset : (0 : Fin (r + 1)) ∈ Finset.Iic m := Finset.mem_Iic.mpr (Fin.zero_le m)
  rw [← Finset.add_sum_erase _ _ hset,
    ← Finset.add_sum_erase (Finset.Iic m) (fun k ↦ (s k).re) hset]
  have herase : ∑ k ∈ (Finset.Iic m).erase 0,
        ((Fin.cons (s 0 + c) (Fin.tail s) : Fin (r + 1) → ℂ) k).re =
      ∑ k ∈ (Finset.Iic m).erase 0, (s k).re :=
    Finset.sum_congr rfl fun k hk ↦ by
      cases k using Fin.cases with
      | zero => exact absurd rfl (Finset.mem_erase.mp hk).1
      | succ j => rfl
  simp only [Fin.cons_zero, Complex.add_re, herase]; ring

private lemma cons_add_mem_halfSpaceU {r M : ℕ} {s : Fin (r + 1) → ℂ} {c : ℂ}
    (hs : s ∈ halfSpaceU (r + 1) (M + 1)) (hc : 1 ≤ c.re) :
    Fin.cons (s 0 + c) (Fin.tail s) ∈ halfSpaceU (r + 1) M := fun m ↦ by
  rw [sum_Iic_cons_add]
  have hm := hs m
  push_cast at hm ⊢
  linarith

private lemma cons_add_nat_mem_domainU {r M : ℕ} {s : Fin (r + 1) → ℂ}
    (hs : s ∈ halfSpaceU (r + 1) M) :
    Fin.cons (s 0 + (M : ℂ)) (Fin.tail s) ∈ domainU (r + 1) := by
  rw [mem_domainU_iff]; intro m
  rw [sum_Iic_cons_add, Complex.natCast_re]
  linarith [hs m]

private lemma glue_meromorphic_halfSpaceU {r : ℕ} {ι : Type} [Countable ι]
    {S : Set (Fin r → ℂ)} {f₀ : (Fin r → ℂ) → ℂ}
    (L : ι → (Fin r → ℂ) →L[ℂ] ℂ) (c : ι → ℂ)
    (hS : S = ⋃ idx, {s | L idx s = c idx})
    (hLF : LocallyFinite (fun idx ↦ {s | L idx s = c idx}))
    (hdisj : Disjoint (domainU r) S)
    {F : ℕ → (Fin r → ℂ) → ℂ}
    (hMero : ∀ M, Complex.IsMeromorphicExtOn (F M) S (halfSpaceU r M))
    (hEq : ∀ M, Set.EqOn (F M) f₀ (domainU r)) :
    ∃ G : (Fin r → ℂ) → ℂ,
      Complex.IsMeromorphicExtOn G S Set.univ ∧ Set.EqOn G f₀ (domainU r) := by
  classical
  have hagree_le : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ →
      Set.EqOn (F M₁) (F M₂) (halfSpaceU r M₁ \ S) := fun {M₁ M₂} hle ↦ by
    rw [hS]
    exact Complex.eqOn_of_isMeromorphicExtOn_of_convex_diff_countable_hyperplanes
      (W := domainU r) (convex_halfSpaceU r M₁) (hMero M₁)
      ((hMero M₂).mono_domain (isOpen_halfSpaceU r M₁) (halfSpaceU_mono hle))
      hS.subset hS.subset (isOpen_domainU r)
      ⟨fun _ ↦ 3, mem_domainU_of_one_lt_re fun _ ↦ by norm_num⟩
      (subset_sdiff.mpr ⟨halfSpaceU_zero r ▸ halfSpaceU_mono (Nat.zero_le M₁),
        hS ▸ hdisj⟩)
      fun s hs ↦ (hEq M₁ hs).trans (hEq M₂ hs).symm
  have hex : ∀ s : Fin r → ℂ, ∃ M : ℕ, s ∈ halfSpaceU r M := fun s ↦
    mem_iUnion.mp (iUnion_halfSpaceU r ▸ mem_univ s)
  let G : (Fin r → ℂ) → ℂ := fun s ↦ F (Nat.find (hex s)) s
  have hG_eq : ∀ M : ℕ, Set.EqOn (F M) G (halfSpaceU r M \ S) := fun M s hs ↦ by
    dsimp only [G]
    let M' := Nat.find (hex s)
    have hsM' : s ∈ halfSpaceU r M' := Nat.find_spec (hex s)
    rcases le_total M M' with hle | hle
    · exact hagree_le hle hs
    · exact (hagree_le hle ⟨hsM', hs.2⟩).symm
  have hG_mero : ∀ M : ℕ, Complex.IsMeromorphicExtOn G S (halfSpaceU r M) := fun M ↦ by
    have hopen : IsOpen (halfSpaceU r M \ S) := by
      rw [hS]
      exact Complex.isOpen_diff_iUnion_hyperplanes_of_locallyFinite (isOpen_halfSpaceU r M) L c hLF
    exact (hMero M).congr_of_isOpen hopen (hG_eq M)
  refine ⟨G, iUnion_halfSpaceU r ▸ Complex.IsMeromorphicExtOn.iUnion hG_mero, fun s hs ↦ ?_⟩
  have hs0 : s ∈ halfSpaceU r 0 \ S :=
    ⟨halfSpaceU_zero r ▸ hs, Set.disjoint_left.mp hdisj hs⟩
  exact (hG_eq 0 hs0).symm.trans (hEq 0 hs)

/-! ### Analyticity of Shifted Tail Series via `tail_normal` -/

private noncomputable def mplSeriesGeTwo {r : ℕ} (z s : Fin (r + 1) → ℂ) : ℂ :=
  ∑' n : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0}, mplTerm z s n.1

private lemma mplSeriesGeTwo_finOne_eq {z s : Fin 1 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : s ∈ domainU 1) :
    mplSeriesGeTwo z s = mplSeries z s - z 0 := by
  classical
  let T := {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  let n₁ : T := ⟨![1], fun i ↦ by fin_cases i; exact zero_lt_one,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)⟩
  have hsum : Summable (fun n : T ↦ mplTerm z s n.1) :=
    (summable_norm_mplTerm_of_mem_domainU hz hs).of_norm
  rw [mplSeries_eq_tsum_of_mem_domainU hz hs, hsum.tsum_eq_add_tsum_ite n₁]
  have hn₁_val : mplTerm z s n₁.1 = z 0 := by
    rw [mplTerm_def, Fin.prod_univ_one]; simp [n₁]
  rw [hn₁_val, add_sub_cancel_left, mplSeriesGeTwo]
  let emb : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} → T :=
    fun n ↦ ⟨n.1, n.2.1, n.2.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ by injection h with h; exact Subtype.ext h
  rw [← Function.Injective.tsum_eq hemb (f := fun n : T ↦ if n = n₁ then 0 else mplTerm z s n.1)]
  · refine tsum_congr fun n ↦ ?_
    have hne : emb n ≠ n₁ := fun h ↦ by
      have h0 : n.1 0 = 1 := congrFun (congrArg Subtype.val h) 0
      linarith [n.2.2.2]
    simp [hne, emb]
  · intro m hm
    by_cases hmn₁ : m = n₁
    · simp [hmn₁] at hm
    · have hge2 : 2 ≤ m.1 0 := by
        have hpos := m.2.1 0
        by_contra hlt
        have heq1 : m.1 0 = 1 := by omega
        exact hmn₁ (Subtype.ext (by ext i; fin_cases i; exact heq1))
      exact ⟨⟨m.1, m.2.1, m.2.2, hge2⟩, Subtype.ext rfl⟩

private lemma mplSeriesGeTwo_succ_eq {r : ℕ} {z s : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : s ∈ domainU (r + 2)) :
    mplSeriesGeTwo z s = mplSeries z s := by
  let e : {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0} ≃
      {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} :=
    { toFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.1⟩
      invFun := fun n ↦ ⟨n.1, n.2.1, n.2.2, by
        have h1 := n.2.1 1
        have hlt := n.2.2 (show (0 : Fin (r + 2)) < 1 from Fin.mk_lt_mk.mpr zero_lt_one)
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [mplSeries_eq_tsum_of_mem_domainU hz hs, mplSeriesGeTwo, ← e.tsum_eq]
  rfl

private lemma differentiable_ascPochhammer_eval :
    ∀ m : ℕ, Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ m).eval w)
  | 0 => by simp
  | m + 1 => by
    simp_rw [ascPochhammer_succ_eval]
    exact (differentiable_ascPochhammer_eval m).mul (differentiable_id.add_const _)

private lemma differentiable_pochhammer_div {r : ℕ} (m : ℕ) (d : ℕ) (c : ℂ) :
    Differentiable ℂ (fun s : Fin (r + 1) → ℂ ↦
      (ascPochhammer ℂ m).eval (s 0 + c) / (d : ℂ)) := by
  have h1 : Differentiable ℂ (fun s : Fin (r + 1) → ℂ ↦ s 0 + c) :=
    (differentiable_apply 0).add_const c
  have h2 : Differentiable ℂ (fun s : Fin (r + 1) → ℂ ↦ (ascPochhammer ℂ m).eval (s 0 + c)) :=
    (differentiable_ascPochhammer_eval m).comp h1
  simpa only [div_eq_mul_inv] using h2.mul_const (d : ℂ)⁻¹

private lemma analyticOnNhd_pochhammer_div {r : ℕ} (m : ℕ) (d : ℕ) (c : ℂ)
    (U : Set (Fin (r + 1) → ℂ)) :
    AnalyticOnNhd ℂ (fun s : Fin (r + 1) → ℂ ↦
      (ascPochhammer ℂ m).eval (s 0 + c) / (d : ℂ)) U :=
  ((differentiable_pochhammer_div m d c).differentiableOn.analyticOnNhd_of_finiteDimensional
    isOpen_univ).mono (subset_univ U)

private lemma analyticOnNhd_tsum_shiftTerm {r : ℕ} {z : Fin (r + 1) → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) {U : Set (Fin (r + 1) → ℂ)} (hU : IsOpen U) (k₀ : ℕ)
    (hshift : ∀ b ∈ U, Fin.cons (b 0 + (k₀ : ℂ)) (Fin.tail b) ∈ domainU (r + 1)) :
    AnalyticOnNhd ℂ
      (fun s : Fin (r + 1) → ℂ ↦ ∑' k : {k : ℕ // k₀ ≤ k},
        ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s))) U := by
  let _ := hU
  intro b hb
  have hmin : minShiftDomainU b ≤ k₀ := minShiftDomainU_le (hshift b hb)
  obtain ⟨ρ, _, _, hρ, _, _, hN⟩ := tail_normal hz b
  let T₂ := {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n ∧ 2 ≤ n 0}
  let K₀ := {k : ℕ // k₀ ≤ k}
  let Kmin := {k : ℕ // minShiftDomainU b ≤ k}
  let gMin : (T₂ × Kmin) → (Fin (r + 1) → ℂ) → ℂ := fun q s ↦
    ((ascPochhammer ℂ (q.2.1 + 1)).eval (s 0 - 1) / ((q.2.1 + 1).factorial : ℂ)) *
      mplTerm z (Fin.cons (s 0 + (q.2.1 : ℂ)) (Fin.tail s)) q.1.1
  have hnorm_min : IsNormallySummableOn gMin (closedPolydisc b ρ) := (hN 2 le_rfl).1
  obtain ⟨hbdd_min, hsum_min⟩ := isNormallySummableOn_iff.mp hnorm_min
  let emb : T₂ × K₀ → T₂ × Kmin := fun p ↦ (p.1, ⟨p.2.1, hmin.trans p.2.2⟩)
  have hemb : Function.Injective emb := by
    rintro ⟨n₁, k₁, hk₁⟩ ⟨n₂, k₂, hk₂⟩ h
    injection h with hn hk
    injection hk with hk_val
    subst hn hk_val; rfl
  let g : (T₂ × K₀) → (Fin (r + 1) → ℂ) → ℂ := fun p ↦ gMin (emb p)
  have hg_diff : ∀ p : T₂ × K₀, Differentiable ℂ (g p) := fun p ↦ by
    have hpoch : Differentiable ℂ (fun s : Fin (r + 1) → ℂ ↦
        (ascPochhammer ℂ (p.2.1 + 1)).eval (s 0 - 1) / ((p.2.1 + 1).factorial : ℂ)) := by
      simpa only [sub_eq_add_neg] using
        differentiable_pochhammer_div (p.2.1 + 1) (p.2.1 + 1).factorial (-1)
    have hshift_diff : Differentiable ℂ
        (fun s : Fin (r + 1) → ℂ ↦ Fin.cons (s 0 + (p.2.1 : ℂ)) (Fin.tail s)) :=
      differentiable_pi.mpr fun i ↦ Fin.cases
        (by simpa using (differentiable_apply (0 : Fin (r + 1))).add_const (p.2.1 : ℂ))
        (fun j ↦ by simpa [Fin.tail] using differentiable_apply j.succ) i
    exact hpoch.mul ((differentiable_mplTerm z p.1.2.1).comp hshift_diff)
  have hsum_emb : Summable ((fun q ↦ supNorm (gMin q) (closedPolydisc b ρ)) ∘ emb) :=
    Summable.comp_injective hsum_min hemb
  have hnorm : IsNormallySummableOn g (closedPolydisc b ρ) :=
    isNormallySummableOn_iff.mpr ⟨fun p ↦ hbdd_min (emb p), hsum_emb⟩
  have hpoly_sub : polydisc b ρ ⊆ closedPolydisc b ρ := fun s hs ↦
    mem_closedPolydisc_iff.mpr fun i ↦ ((mem_polydisc_iff.mp hs) i).le
  have hdiff_double : DifferentiableOn ℂ (fun s ↦ ∑' p : T₂ × K₀, g p s) (polydisc b ρ) :=
    (hnorm.tendstoUniformlyOn_tsum.mono hpoly_sub).differentiableOn
      (Filter.Eventually.of_forall fun S ↦
        (Differentiable.fun_sum fun p _ ↦ hg_diff p).differentiableOn)
      (isOpen_polydisc b ρ)
  have hdiff_iter : DifferentiableOn ℂ
      (fun s : Fin (r + 1) → ℂ ↦ ∑' k : K₀,
        ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s)))
      (polydisc b ρ) := by
    refine hdiff_double.congr fun s hs ↦ ?_
    have hsum_s : Summable (fun p : T₂ × K₀ ↦ ‖g p s‖) := hnorm.summable_norm (hpoly_sub hs)
    have hswap_norm : Summable (fun q : K₀ × T₂ ↦ ‖g (Equiv.prodComm K₀ T₂ q) s‖) :=
      (Equiv.prodComm K₀ T₂).summable_iff.mpr hsum_s
    rw [← (Equiv.prodComm K₀ T₂).tsum_eq (fun p ↦ g p s),
      hswap_norm.of_norm.tsum_prod' fun k ↦ (hswap_norm.prod_factor k).of_norm]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g, gMin, emb, mplSeriesGeTwo, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [← tsum_mul_left]
  exact (hdiff_iter.analyticOnNhd_of_finiteDimensional (isOpen_polydisc b ρ)) b
    (mem_polydisc_iff.mpr fun i ↦ by simpa only [dist_self] using hρ i)

private lemma hasSum_eq_sum_range_add_tsum_ge {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) (k₀ : ℕ) :
    S = (∑ k ∈ Finset.range k₀, f k) + ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 := by
  have hshift : HasSum (fun j : ℕ ↦ f (j + k₀)) (S - ∑ k ∈ Finset.range k₀, f k) :=
    (hasSum_nat_add_iff' k₀).mpr hf
  let e : ℕ ≃ {k : ℕ // k₀ ≤ k} :=
    { toFun := fun j ↦ ⟨j + k₀, Nat.le_add_left k₀ j⟩
      invFun := fun k ↦ k.1 - k₀
      left_inv := fun j ↦ Nat.add_sub_cancel j k₀
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2) }
  have htsum : ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 = S - ∑ k ∈ Finset.range k₀, f k := by
    rw [← e.tsum_eq (fun k : {k : ℕ // k₀ ≤ k} ↦ f k.1)]
    exact hshift.tsum_eq
  rw [htsum]; ring

/-! ### Base Case `r = 1` -/

private lemma shiftHead_eq_add {r : ℕ} (s : Fin (r + 1) → ℂ) (c : ℂ) :
    Fin.cons (s 0 + c) (Fin.tail s) = s + Fin.cons c 0 := by
  ext i; cases i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.tail]

private lemma analyticOnNhd_shiftHead {r : ℕ} (c : ℂ) (U : Set (Fin (r + 1) → ℂ)) :
    AnalyticOnNhd ℂ (fun s : Fin (r + 1) → ℂ ↦ Fin.cons (s 0 + c) (Fin.tail s)) U := by
  have hd : Differentiable ℂ (fun s : Fin (r + 1) → ℂ ↦ Fin.cons (s 0 + c) (Fin.tail s)) :=
    differentiable_pi.mpr fun i ↦ Fin.cases
      (by simpa using (differentiable_apply (0 : Fin (r + 1))).add_const c)
      (fun j ↦ by simpa [Fin.tail] using differentiable_apply j.succ) i
  exact (hd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono (subset_univ U)

private lemma meromorphic_sum_range {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S U : Set V} (hU : IsOpen U) (f : ℕ → V → ℂ)
    (hf : ∀ k, Complex.IsMeromorphicExtOn (f k) S U) :
    ∀ m : ℕ, Complex.IsMeromorphicExtOn (fun s ↦ ∑ k ∈ Finset.range m, f k s) S U
  | 0 => ((Complex.isMeromorphicExtOn_const 0 hU).mono_singular (empty_subset S)).congr
      fun _ _ ↦ by simp
  | m + 1 => ((meromorphic_sum_range hU f hf m).add (hf m)).congr
      fun _ _ ↦ (Finset.sum_range_succ _ m).symm

private lemma poles_malf_finOne {z : Fin 1 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ F : (Fin 1 → ℂ) → ℂ,
      Complex.IsMeromorphicExtOn F (polesMalfSingularSet z) Set.univ ∧
      Set.EqOn F (mplSeries z) (domainU 1) := by
  by_cases hz0 : z 0 = 1
  · have hz_eq : z = ![1] := by ext i; fin_cases i; exact hz0
    have hupper : polesMalfUpperSet z = ∅ := by
      ext s; simp only [mem_polesMalfUpperSet_iff, mem_empty_iff_false, iff_false, not_exists]
      intro i; fin_cases i; simp
    have hsing : polesMalfSingularSet z = {s : Fin 1 → ℂ | s 0 = 1} := by
      rw [polesMalfSingularSet_eq (le_rfl : 1 ≤ 1) z,
        show (⟨0, (le_rfl : 1 ≤ 1)⟩ : Fin 1) = 0 from rfl,
        ite_eq_left hz0, hupper, union_empty]
    refine ⟨fun s ↦ riemannZeta (s 0), hsing ▸ Complex.isMeromorphicExtOn_riemannZeta,
      fun s hs ↦ ?_⟩
    have hs1 : 1 < (s 0).re := by
      simpa [show Finset.Iic (0 : Fin 1) = {0} by decide] using (mem_domainU_iff.mp hs) 0
    rw [hz_eq, mplSeries_finOne_one_eq_riemannZeta hs1]
  · have hz_sub : z 0 - 1 ≠ 0 := sub_ne_zero.mpr hz0
    have hsing : polesMalfSingularSet z = ∅ :=
      polesMalfSingularSet_eq_empty_of_forall_ne_one fun i ↦ by
        fin_cases i; simpa [subProd_self z zero_lt_one] using hz0
    let step : ((Fin 1 → ℂ) → ℂ) → ℕ → (Fin 1 → ℂ) → ℂ := fun G M s ↦
      (z 0 - 1)⁻¹ * (-z 0 +
        (∑ k ∈ Finset.range M,
          ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
            (G (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)) - z 0)) +
        ∑' k : {k : ℕ // M ≤ k},
          ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
            mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s)))
    let Fseq : ℕ → (Fin 1 → ℂ) → ℂ := fun M ↦ Nat.rec (mplSeries z) (fun m Gm ↦ step Gm m) M
    have hFseq : ∀ M : ℕ, AnalyticOnNhd ℂ (Fseq M) (halfSpaceU 1 M) ∧
        Set.EqOn (Fseq M) (mplSeries z) (domainU 1) := by
      intro M; induction M with
      | zero =>
        exact ⟨halfSpaceU_zero 1 ▸ analyticOnNhd_mplSeries_domainU hz, fun _ _ ↦ rfl⟩
      | succ M ih =>
        obtain ⟨hanM, heqM⟩ := ih
        have han_tail_M := analyticOnNhd_tsum_shiftTerm hz (isOpen_halfSpaceU 1 M) M
          fun b hb ↦ cons_add_nat_mem_domainU hb
        let shift1 : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun s ↦ Fin.cons (s 0 + 1) (Fin.tail s)
        have hshift1_an : AnalyticOnNhd ℂ shift1 (halfSpaceU 1 (M + 1)) :=
          analyticOnNhd_shiftHead 1 (halfSpaceU 1 (M + 1))
        have hshift1_maps : MapsTo shift1 (halfSpaceU 1 (M + 1)) (halfSpaceU 1 M) :=
          fun s hs ↦ cons_add_mem_halfSpaceU hs (by norm_num)
        have han_tail : AnalyticOnNhd ℂ
            (fun s : Fin 1 → ℂ ↦ ∑' k : {k : ℕ // M ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
                mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s)))
            (halfSpaceU 1 (M + 1)) := by
          refine (han_tail_M.comp hshift1_an hshift1_maps).congr (isOpen_halfSpaceU 1 (M + 1))
            fun s _ ↦ tsum_congr fun k ↦ ?_
          simp only [shift1, Fin.cons_zero, Fin.tail_cons, add_sub_cancel_right]
          congr 2; ext i; fin_cases i; simp; ring
        have han_fin : ∀ m : ℕ, AnalyticOnNhd ℂ
            (fun s : Fin 1 → ℂ ↦ ∑ k ∈ Finset.range m,
              ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
                (Fseq M (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)) - z 0))
            (halfSpaceU 1 (M + 1)) := by
          intro m; induction m with
          | zero => simpa using analyticOnNhd_const
          | succ m ihm =>
            have hkm_an : AnalyticOnNhd ℂ
                (fun s : Fin 1 → ℂ ↦ Fin.cons (s 0 + (m + 1 : ℕ)) (Fin.tail s))
                (halfSpaceU 1 (M + 1)) :=
              analyticOnNhd_shiftHead ((m + 1 : ℕ) : ℂ) (halfSpaceU 1 (M + 1))
            have hkm_maps : MapsTo (fun s : Fin 1 → ℂ ↦ Fin.cons (s 0 + (m + 1 : ℕ)) (Fin.tail s))
                (halfSpaceU 1 (M + 1)) (halfSpaceU 1 M) := fun s hs ↦
              cons_add_mem_halfSpaceU hs (by simp)
            have hp_an : AnalyticOnNhd ℂ
                (fun s : Fin 1 → ℂ ↦
                  (ascPochhammer ℂ (m + 1)).eval (s 0) / ((m + 1).factorial : ℂ))
                (halfSpaceU 1 (M + 1)) := by
              simpa only [add_zero] using
                analyticOnNhd_pochhammer_div (m + 1) (m + 1).factorial 0 (halfSpaceU 1 (M + 1))
            exact (ihm.add (hp_an.mul ((hanM.comp hkm_an hkm_maps).sub analyticOnNhd_const))).congr
              (isOpen_halfSpaceU 1 (M + 1)) fun s _ ↦ (Finset.sum_range_succ _ m).symm
        have han_succ : AnalyticOnNhd ℂ (Fseq (M + 1)) (halfSpaceU 1 (M + 1)) :=
          analyticOnNhd_const.mul ((analyticOnNhd_const.add (han_fin M)).add han_tail)
        refine ⟨han_succ, fun s hs ↦ ?_⟩
        have hs0_gt : 1 < (s 0).re := by
          simpa [show Finset.Iic (0 : Fin 1) = {0} by decide] using (mem_domainU_iff.mp hs) 0
        have hs' : ∀ i : Fin 1, 2 < (![s 0 + 1] i).re := fun i ↦ by
          fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re,
            Complex.one_re]; linarith
        have htrans := hasSum_eq_sum_range_add_tsum_ge (hasSum_whole_trans_finOne hz hs') M
        simp only [Matrix.cons_val_zero, add_sub_cancel_right] at htrans
        have hvec_s : ![s 0] = s := by ext i; fin_cases i; rfl
        have hvec_shift : ∀ k : ℕ, Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s) = ![s 0 + 1 + k] :=
          fun k ↦ by ext i; fin_cases i; simp; ring
        have hkU : ∀ k : ℕ, ![s 0 + 1 + k] ∈ domainU 1 := fun k ↦
          mem_domainU_of_one_lt_re fun i ↦ by
            fin_cases i
            simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re, Complex.one_re,
              Complex.natCast_re]
            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        rw [hvec_s] at htrans
        have hfin_eq : ∑ k ∈ Finset.range M,
              ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
                (Fseq M (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)) - z 0) =
            ∑ k ∈ Finset.range M,
              ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
                (mplSeries z ![s 0 + 1 + k] - z 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hvec_shift k, heqM (hkU k)]
        have htail_eq : (∑' k : {k : ℕ // M ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
                mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s))) =
            ∑' k : {k : ℕ // M ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
                (mplSeries z ![s 0 + 1 + k.1] - z 0) :=
          tsum_congr fun k ↦ by rw [hvec_shift k.1, mplSeriesGeTwo_finOne_eq hz (hkU k.1)]
        change step (Fseq M) M s = mplSeries z s
        dsimp only [step]
        rw [hfin_eq, htail_eq, add_assoc (-z 0), ← htrans]
        field_simp [hz_sub]; ring
    obtain ⟨G, hG_mero, hG_eq⟩ := glue_meromorphic_halfSpaceU (ι := Empty)
      Empty.elim Empty.elim (by simp) (locallyFinite_of_finite _) (disjoint_empty _)
      (fun M ↦ Complex.isMeromorphicExtOn_of_analyticOnNhd (hFseq M).1 (isOpen_halfSpaceU 1 M))
      (fun M ↦ (hFseq M).2)
    exact ⟨G, hsing ▸ hG_mero, hG_eq⟩

/-! ### Inductive Step `r + 2`: Merge and Shift Pullbacks on `polesMalfUpperSet` -/

private noncomputable def mergeCLM (r : ℕ) : (Fin (r + 2) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ Fin.cases
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 2) ↦ ℂ) 0 +
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 2) ↦ ℂ) 1)
    (fun l ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 2) ↦ ℂ) l.succ.succ) j

private lemma mergeCLM_apply {r : ℕ} (s : Fin (r + 2) → ℂ) :
    mergeCLM r s = Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s)) := by
  ext j; cases j using Fin.cases with
  | zero => simp [mergeCLM]
  | succ l => simp [mergeCLM, Fin.tail]

private lemma mergeCLM_surjective (r : ℕ) : Function.Surjective (mergeCLM r) := fun w ↦ by
  refine ⟨Fin.cons (w 0) (Fin.cons 0 (Fin.tail w)), ?_⟩
  ext j; cases j using Fin.cases with
  | zero => simp [mergeCLM]
  | succ l => simp [mergeCLM, Fin.tail]

private lemma sum_Iic_merge {r : ℕ} (s : Fin (r + 2) → ℂ) (c : ℂ) (m : Fin (r + 1)) :
    ∑ k ∈ Finset.Iic m,
        ((Fin.cons (s 0 + s 1 + c) (Fin.tail (Fin.tail s)) : Fin (r + 1) → ℂ) k) =
      c + ∑ k ∈ Finset.Iic m.succ, s k := by
  induction m using Fin.induction with
  | zero =>
    rw [show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp,
      show Finset.Iic ((0 : Fin (r + 1)).succ) = {0, 1} by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Fin.le_def,
          Fin.val_succ, Fin.val_zero, Fin.ext_iff, Fin.val_one]; omega,
      Finset.sum_singleton, Finset.sum_pair Fin.zero_ne_one]
    simp only [Fin.cons_zero]; ring
  | succ l ih =>
    have hstep1 : Finset.Iic l.succ = insert l.succ (Finset.Iic l.castSucc) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ,
        Fin.val_castSucc, Fin.ext_iff]; omega
    have hstep2 : Finset.Iic l.succ.succ = insert l.succ.succ (Finset.Iic l.castSucc.succ) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ,
        Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hstep1, hstep2, Finset.sum_insert (by simp [Fin.le_def]),
      Finset.sum_insert (by simp [Fin.le_def]), ih]
    simp only [Fin.cons_succ, Fin.tail]; ring

private lemma unitPrefixRank_merge_succ {r : ℕ} (z : Fin (r + 2) → ℂ) (m : Fin (r + 1)) :
    unitPrefixRank z m.succ =
      (if z 0 = 1 then 1 else 0) +
        unitPrefixRank (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))) m := by
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  have hIic : Finset.Iic m.succ =
      insert (0 : Fin (r + 2)) ((Finset.Iic m).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext k; cases k using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [unitPrefixRank_def, unitPrefixRank_def, hIic, Finset.filter_insert]
  have h0_eq : subProd z 0 (0 : Fin (r + 2)).1 = z 0 := subProd_self z (Nat.succ_pos _)
  rw [h0_eq]
  have hmap_filter : (((Finset.Iic m).map ⟨Fin.succ, Fin.succ_injective _⟩).filter
        fun t : Fin (r + 2) ↦ subProd z 0 t.1 = 1).card =
      ((Finset.Iic m).filter fun j : Fin (r + 1) ↦ subProd zMerge 0 j.1 = 1).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1; ext j
    simp [zMerge, subProd_merge_head]
  split_ifs with hz0
  · rw [Finset.card_insert_of_notMem (by simp), hmap_filter, add_comm]
  · rw [hmap_filter, zero_add]

private lemma sum_Iic_cons_add_complex {r : ℕ} (s : Fin (r + 1) → ℂ) (c : ℂ) (m : Fin (r + 1)) :
    ∑ k ∈ Finset.Iic m, ((Fin.cons (s 0 + c) (Fin.tail s) : Fin (r + 1) → ℂ) k) =
      c + ∑ k ∈ Finset.Iic m, s k := by
  have hset : (0 : Fin (r + 1)) ∈ Finset.Iic m := Finset.mem_Iic.mpr (Fin.zero_le m)
  rw [← Finset.add_sum_erase _ _ hset, ← Finset.add_sum_erase (Finset.Iic m) s hset]
  have herase : ∑ k ∈ (Finset.Iic m).erase 0,
        ((Fin.cons (s 0 + c) (Fin.tail s) : Fin (r + 1) → ℂ) k) =
      ∑ k ∈ (Finset.Iic m).erase 0, s k :=
    Finset.sum_congr rfl fun k hk ↦ by
      cases k using Fin.cases with
      | zero => exact absurd rfl (Finset.mem_erase.mp hk).1
      | succ j => rfl
  simp only [Fin.cons_zero, herase]; ring

private lemma mem_polesMalfUpperSet_of_shift {r : ℕ} {z s : Fin (r + 2) → ℂ} (k : ℕ)
    (hmem : Fin.cons (s 0 + (k : ℂ)) (Fin.tail s) ∈ polesMalfUpperSet z) :
    s ∈ polesMalfUpperSet z := by
  rcases hmem with ⟨i, hi_pos, hi_prod, n, hn, hsum⟩
  rw [sum_Iic_cons_add_complex] at hsum
  refine ⟨i, hi_pos, hi_prod, n - (k : ℤ), by omega, ?_⟩
  push_cast
  linear_combination hsum

private lemma mem_polesMalfUpperSet_of_merge_ne_one {r : ℕ} {z s : Fin (r + 2) → ℂ}
    (hz0 : z 0 ≠ 1)
    (hmem : mergeCLM r s ∈
      polesMalfSingularSet (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) :
    s ∈ polesMalfUpperSet z := by
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  rw [polesMalfSingularSet_eq (Nat.succ_pos r) zMerge, mergeCLM_apply] at hmem
  rcases hmem with hhead | ⟨m, _, hm_prod, n, hn, hsum⟩
  · split_ifs at hhead with hzM0
    · dsimp at hhead
      have hprod1 : subProd z 0 (1 : Fin (r + 2)).1 = 1 := by
        have hm : subProd zMerge 0 0 = subProd z 0 1 := subProd_merge_head z 0
        rw [Fin.val_one, ← hm, subProd_self zMerge (Nat.succ_pos r)]
        exact hzM0
      have hrank1 : unitPrefixRank z (1 : Fin (r + 2)) = 1 := by
        have hrk := unitPrefixRank_merge_succ z 0
        rw [ite_eq_right hz0, zero_add] at hrk
        have hrk0 : unitPrefixRank zMerge 0 = 1 := by
          rw [unitPrefixRank_def, show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp,
            Finset.filter_singleton,
            ite_eq_left (by simpa [subProd_self zMerge (Nat.succ_pos r)] using hzM0),
            Finset.card_singleton]
        exact hrk.trans hrk0
      refine ⟨1, zero_lt_one, hprod1, 1, by rw [hrank1]; norm_num, ?_⟩
      have hs1 := sum_Iic_merge s 0 0
      simp only [add_zero, zero_add, show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp,
        Finset.sum_singleton, Fin.cons_zero] at hs1
      have hhead' : s 0 + s 1 = 1 := hhead
      rw [show ((0 : Fin (r + 1)).succ) = (1 : Fin (r + 2)) from rfl] at hs1
      rw [← hs1, hhead']; norm_num
    · exact False.elim hhead
  · refine ⟨m.succ, Nat.succ_pos _, (subProd_merge_head z m.1).symm.trans hm_prod, n, ?_, ?_⟩
    · rw [unitPrefixRank_merge_succ z m, ite_eq_right hz0, zero_add]; exact hn
    · have hs_m := sum_Iic_merge s 0 m
      simp only [add_zero, zero_add] at hs_m
      exact hs_m.symm.trans hsum

private lemma mem_polesMalfUpperSet_of_merge_eq_one {r : ℕ} {z s : Fin (r + 2) → ℂ}
    (hz0 : z 0 = 1)
    (hmem : Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s)) ∈
      polesMalfSingularSet (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) :
    s ∈ polesMalfUpperSet z := by
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  rw [polesMalfSingularSet_eq (Nat.succ_pos r) zMerge] at hmem
  rcases hmem with hhead | ⟨m, _, hm_prod, n, hn, hsum⟩
  · split_ifs at hhead with hzM0
    · dsimp at hhead
      have hprod1 : subProd z 0 (1 : Fin (r + 2)).1 = 1 := by
        have hm : subProd zMerge 0 0 = subProd z 0 1 := subProd_merge_head z 0
        rw [Fin.val_one, ← hm, subProd_self zMerge (Nat.succ_pos r)]
        exact hzM0
      have hrank1 : unitPrefixRank z (1 : Fin (r + 2)) = 2 := by
        have hrk := unitPrefixRank_merge_succ z 0
        rw [ite_eq_left hz0] at hrk
        have hrk0 : unitPrefixRank zMerge 0 = 1 := by
          rw [unitPrefixRank_def, show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp,
            Finset.filter_singleton,
            ite_eq_left (by simpa [subProd_self zMerge (Nat.succ_pos r)] using hzM0),
            Finset.card_singleton]
        rw [show Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)) = zMerge from rfl, hrk0] at hrk
        exact hrk
      refine ⟨1, zero_lt_one, hprod1, 2, by rw [hrank1]; norm_num, ?_⟩
      have hs1 := sum_Iic_merge s (-1) 0
      simp only [show s 0 + s 1 + -1 = s 0 + s 1 - 1 by ring,
        show Finset.Iic (0 : Fin (r + 1)) = {0} by ext; simp,
        Finset.sum_singleton, Fin.cons_zero] at hs1
      have hhead' : s 0 + s 1 - 1 = 1 := hhead
      rw [show ((0 : Fin (r + 1)).succ) = (1 : Fin (r + 2)) from rfl] at hs1
      push_cast; linear_combination hhead' - hs1
    · exact False.elim hhead
  · refine ⟨m.succ, Nat.succ_pos _, (subProd_merge_head z m.1).symm.trans hm_prod, n + 1, ?_, ?_⟩
    · rw [unitPrefixRank_merge_succ z m, ite_eq_left hz0,
        show Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)) = zMerge from rfl]
      omega
    · have hs_m := sum_Iic_merge s (-1) m
      rw [show s 0 + s 1 + -1 = s 0 + s 1 - 1 by ring] at hs_m
      push_cast; linear_combination hsum - hs_m

/-! ### Inductive Step `r + 2`: Subcases `z 0 ≠ 1` and `z 0 = 1` -/

private lemma isOpen_re_gt_two (r : ℕ) :
    IsOpen {s : Fin r → ℂ | ∀ i : Fin r, 2 < (s i).re} := by
  rw [show {s : Fin r → ℂ | ∀ i : Fin r, 2 < (s i).re} =
      ⋂ i : Fin r, {s : Fin r → ℂ | 2 < (s i).re} by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage
    (Complex.continuous_re.comp (continuous_apply i))

private lemma poles_malf_succ_ne_one {r : ℕ} {z : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hz0 : z 0 ≠ 1)
    {G_merge : (Fin (r + 1) → ℂ) → ℂ}
    (hG_mero : Complex.IsMeromorphicExtOn G_merge
      (polesMalfSingularSet (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) Set.univ)
    (hG_eq : Set.EqOn G_merge
      (mplSeries (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) (domainU (r + 1))) :
    ∃ F : (Fin (r + 2) → ℂ) → ℂ,
      Complex.IsMeromorphicExtOn F (polesMalfSingularSet z) Set.univ ∧
      Set.EqOn F (mplSeries z) (domainU (r + 2)) := by
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  have hz_sub : z 0 - 1 ≠ 0 := sub_ne_zero.mpr hz0
  have hsing : polesMalfSingularSet z = polesMalfUpperSet z := by
    rw [polesMalfSingularSet_eq (Nat.succ_pos _) z,
      show (⟨0, Nat.succ_pos (r + 1)⟩ : Fin (r + 2)) = 0 from rfl, ite_eq_right hz0, empty_union]
  let step : ((Fin (r + 2) → ℂ) → ℂ) → ℕ → (Fin (r + 2) → ℂ) → ℂ := fun Fm M s ↦
    (z 0 - 1)⁻¹ * (-(z 0 * G_merge (Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s)))) +
      (∑ k ∈ Finset.range M,
        ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
          Fm (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s))) +
      ∑' k : {k : ℕ // M ≤ k},
        ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
          mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s)))
  let Fseq : ℕ → (Fin (r + 2) → ℂ) → ℂ := fun M ↦ Nat.rec (mplSeries z) (fun m Fm ↦ step Fm m) M
  have hFseq : ∀ M : ℕ,
      Complex.IsMeromorphicExtOn (Fseq M) (polesMalfUpperSet z) (halfSpaceU (r + 2) M) ∧
      Set.EqOn (Fseq M) (mplSeries z) (domainU (r + 2)) := by
    intro M; induction M with
    | zero =>
      exact ⟨(Complex.isMeromorphicExtOn_of_analyticOnNhd
        (halfSpaceU_zero (r + 2) ▸ analyticOnNhd_mplSeries_domainU hz)
        (isOpen_halfSpaceU (r + 2) 0)).mono_singular (empty_subset _), fun _ _ ↦ rfl⟩
    | succ M ih =>
      obtain ⟨hmeroM, heqM⟩ := ih
      let U₁ := halfSpaceU (r + 2) (M + 1)
      have hU₁ : IsOpen U₁ := isOpen_halfSpaceU (r + 2) (M + 1)
      have hmero_merge : Complex.IsMeromorphicExtOn
          (fun s ↦ -(z 0 * G_merge (Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s)))))
          (polesMalfUpperSet z) U₁ := by
        have hcomp := hG_mero.comp_affine hU₁ (mergeCLM r) 0 (mergeCLM_surjective r)
          (mapsTo_univ _ _) fun s hs ↦ ⟨trivial, fun hm ↦ hs.2
            (mem_polesMalfUpperSet_of_merge_ne_one hz0 (by simpa [add_zero] using hm))⟩
        exact ((hcomp.congr fun s _ ↦ by simp [mergeCLM_apply]).const_smul (z 0)).neg
      have hmero_sum : Complex.IsMeromorphicExtOn
          (fun s ↦ ∑ k ∈ Finset.range M,
            ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
              Fseq M (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)))
          (polesMalfUpperSet z) U₁ := by
        refine meromorphic_sum_range hU₁ _ (fun k ↦ ?_) M
        have hshift_mero : Complex.IsMeromorphicExtOn
            (fun s ↦ Fseq M (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)))
            (polesMalfUpperSet z) U₁ := by
          have hc := hmeroM.comp_add hU₁ (Fin.cons ((k + 1 : ℕ) : ℂ) 0)
            (fun s hs ↦ by
              dsimp only; rw [← shiftHead_eq_add]
              exact cons_add_mem_halfSpaceU hs (by simp))
            fun s hs ↦ by
              dsimp only; rw [← shiftHead_eq_add]
              exact ⟨cons_add_mem_halfSpaceU hs.1 (by simp),
                fun hm ↦ hs.2 (mem_polesMalfUpperSet_of_shift (k + 1) hm)⟩
          exact hc.congr fun s _ ↦ by dsimp only; rw [← shiftHead_eq_add]
        have hp_mero : Complex.IsMeromorphicExtOn
            (fun s : Fin (r + 2) → ℂ ↦
              (ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ))
            (polesMalfUpperSet z) U₁ :=
          (Complex.isMeromorphicExtOn_of_analyticOnNhd
            (by simpa only [add_zero] using
              analyticOnNhd_pochhammer_div (k + 1) (k + 1).factorial 0 U₁)
            hU₁).mono_singular (empty_subset _)
        exact hp_mero.mul hshift_mero
      have han_tail : AnalyticOnNhd ℂ
          (fun s : Fin (r + 2) → ℂ ↦ ∑' k : {k : ℕ // M ≤ k},
            ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
              mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s))) U₁ := by
        have han_M := analyticOnNhd_tsum_shiftTerm hz (isOpen_halfSpaceU (r + 2) M) M
          fun b hb ↦ cons_add_nat_mem_domainU hb
        let shift1 : (Fin (r + 2) → ℂ) → (Fin (r + 2) → ℂ) :=
          fun s ↦ Fin.cons (s 0 + 1) (Fin.tail s)
        have hshift1_an : AnalyticOnNhd ℂ shift1 U₁ := analyticOnNhd_shiftHead 1 U₁
        have hshift1_maps : MapsTo shift1 U₁ (halfSpaceU (r + 2) M) :=
          fun s hs ↦ cons_add_mem_halfSpaceU hs (by norm_num)
        refine (han_M.comp hshift1_an hshift1_maps).congr hU₁ fun s _ ↦ tsum_congr fun k ↦ ?_
        simp only [shift1, Fin.cons_zero, Fin.tail_cons, add_sub_cancel_right]
        congr 2; ext i; cases i using Fin.cases with
        | zero => simp; ring
        | succ j => rfl
      have hmero_succ : Complex.IsMeromorphicExtOn (Fseq (M + 1)) (polesMalfUpperSet z) U₁ :=
        ((hmero_merge.add hmero_sum).add
          ((Complex.isMeromorphicExtOn_of_analyticOnNhd han_tail hU₁).mono_singular
            (empty_subset _))).const_smul (z 0 - 1)⁻¹
      refine ⟨hmero_succ, ?_⟩
      have han_U : AnalyticOnNhd ℂ (Fseq (M + 1)) (domainU (r + 2)) :=
        hmero_succ.analyticOnNhd.mono (subset_sdiff.mpr
          ⟨halfSpaceU_zero (r + 2) ▸ halfSpaceU_mono (Nat.zero_le (M + 1)),
            disjoint_domainU_polesMalfUpperSet z⟩)
      let W : Set (Fin (r + 2) → ℂ) := {s | ∀ i, 2 < (s i).re}
      have hs₀ : (fun _ : Fin (r + 2) ↦ (3 : ℂ)) ∈ W := fun _ ↦ by norm_num
      have hW_sub : W ⊆ domainU (r + 2) := fun _ hs ↦
        mem_domainU_of_one_lt_re fun i ↦ (hs i).trans' (by norm_num)
      have heq_W : Set.EqOn (Fseq (M + 1)) (mplSeries z) W := fun s hsW ↦ by
        let s' : Fin (r + 2) → ℂ := Fin.cons (s 0 + 1) (Fin.tail s)
        have hs' : ∀ i, 2 < (s' i).re := fun i ↦ Fin.cases
          (by simp only [s', Fin.cons_zero, Complex.add_re, Complex.one_re]; linarith [hsW 0])
          (fun j ↦ by simp only [s', Fin.cons_succ, Fin.tail]; exact hsW j.succ) i
        have htrans := hasSum_eq_sum_range_add_tsum_ge
          (hasSum_whole_trans_succ hz (s := s') hs') M
        have hs'_dec : Fin.cons (s' 0 - 1) (Fin.tail s') = s := by
          simp only [s', Fin.cons_zero, Fin.tail_cons, add_sub_cancel_right]
          exact Fin.cons_self_tail s
        have hs'_merge : Fin.cons (s' 0 + s' 1 - 1) (Fin.tail (Fin.tail s')) =
            Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s)) := by
          change Fin.cons ((s 0 + 1) + s 1 - 1) (Fin.tail (Fin.tail s)) = _
          congr 1; ring
        have hs'_shift : ∀ k : ℕ, Fin.cons (s' 0 + (k : ℂ)) (Fin.tail s') =
            Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s) := fun k ↦ by
          simp only [s', Fin.cons_zero, Fin.tail_cons]
          congr 1; push_cast; ring
        have hmerge_U : Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s)) ∈ domainU (r + 1) :=
          mem_domainU_of_one_lt_re fun i ↦ Fin.cases
            (by simp only [Fin.cons_zero, Complex.add_re]; linarith [hsW 0, hsW 1])
            (fun j ↦ by simp only [Fin.cons_succ, Fin.tail]; linarith [hsW j.succ.succ]) i
        have hk_U : ∀ k : ℕ, Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s) ∈ domainU (r + 2) :=
          fun k ↦ mem_domainU_of_one_lt_re fun i ↦ Fin.cases
            (by simp only [Fin.cons_zero, Complex.add_re, Complex.natCast_re]
                linarith [hsW 0, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))])
            (fun j ↦ by simp only [Fin.cons_succ, Fin.tail]; linarith [hsW j.succ]) i
        rw [hs'_dec, hs'_merge, show s' 0 - 1 = s 0 by simp [s']] at htrans
        have hfin_eq : ∑ k ∈ Finset.range M,
              ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
                Fseq M (Fin.cons (s 0 + (k + 1 : ℕ)) (Fin.tail s)) =
            ∑ k ∈ Finset.range M,
              ((ascPochhammer ℂ (k + 1)).eval (s 0) / ((k + 1).factorial : ℂ)) *
                mplSeries z (Fin.cons (s' 0 + (k : ℂ)) (Fin.tail s')) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hs'_shift k, heqM (hk_U k)]
        have htail_eq : (∑' k : {k : ℕ // M ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
                mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 + 1 : ℕ)) (Fin.tail s))) =
            ∑' k : {k : ℕ // M ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0) / ((k.1 + 1).factorial : ℂ)) *
                mplSeries z (Fin.cons (s' 0 + (k.1 : ℂ)) (Fin.tail s')) :=
          tsum_congr fun k ↦ by rw [hs'_shift k.1, mplSeriesGeTwo_succ_eq hz (hk_U k.1)]
        change step (Fseq M) M s = mplSeries z s
        dsimp only [step]
        rw [hG_eq hmerge_U, hfin_eq, htail_eq,
          add_assoc (-(z 0 * mplSeries zMerge (Fin.cons (s 0 + s 1) (Fin.tail (Fin.tail s))))),
          ← htrans]
        field_simp [hz_sub]; ring
      exact han_U.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_mplSeries_domainU hz)
        (convex_domainU (r + 2)).isPreconnected (hW_sub hs₀)
        (Filter.eventually_of_mem ((isOpen_re_gt_two (r + 2)).mem_nhds hs₀) heq_W)
  obtain ⟨F, hF_mero, hF_eq⟩ := glue_meromorphic_halfSpaceU (upperCLM z) (upperConst z)
    (polesMalfUpperSet_eq_iUnion z) (locallyFinite_upperHyperplanes z)
    (disjoint_domainU_polesMalfUpperSet z) (fun M ↦ (hFseq M).1) (fun M ↦ (hFseq M).2)
  exact ⟨F, hsing ▸ hF_mero, hF_eq⟩

private lemma poles_malf_succ_eq_one {r : ℕ} {z : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hz0 : z 0 = 1)
    {G_merge : (Fin (r + 1) → ℂ) → ℂ}
    (hG_mero : Complex.IsMeromorphicExtOn G_merge
      (polesMalfSingularSet (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) Set.univ)
    (hG_eq : Set.EqOn G_merge
      (mplSeries (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))) (domainU (r + 1))) :
    ∃ F : (Fin (r + 2) → ℂ) → ℂ,
      Complex.IsMeromorphicExtOn F (polesMalfSingularSet z) Set.univ ∧
      Set.EqOn F (mplSeries z) (domainU (r + 2)) := by
  let hTarget : (Fin (r + 2) → ℂ) → ℂ := fun s ↦ (s 0 - 1) * mplSeries z s
  let step : ((Fin (r + 2) → ℂ) → ℂ) → ℕ → (Fin (r + 2) → ℂ) → ℂ := fun Hm M s ↦
    G_merge (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) -
      (∑ j ∈ Finset.range M,
        ((ascPochhammer ℂ (j + 1)).eval (s 0 - 1) / ((j + 2).factorial : ℂ)) *
          Hm (Fin.cons (s 0 + (j + 1 : ℕ)) (Fin.tail s))) -
      ∑' k : {k : ℕ // M + 1 ≤ k},
        ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
          mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s))
  let Hseq : ℕ → (Fin (r + 2) → ℂ) → ℂ := fun M ↦ Nat.rec hTarget (fun m Hm ↦ step Hm m) M
  have hhTarget_an : AnalyticOnNhd ℂ hTarget (domainU (r + 2)) := by
    have hproj : AnalyticOnNhd ℂ (fun s : Fin (r + 2) → ℂ ↦ s 0 - 1) (domainU (r + 2)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 2) ↦ ℂ) 0).analyticOnNhd
        (domainU (r + 2))).sub analyticOnNhd_const
    exact hproj.mul (analyticOnNhd_mplSeries_domainU hz)
  have hHseq : ∀ M : ℕ,
      Complex.IsMeromorphicExtOn (Hseq M) (polesMalfUpperSet z) (halfSpaceU (r + 2) M) ∧
      Set.EqOn (Hseq M) hTarget (domainU (r + 2)) := by
    intro M; induction M with
    | zero =>
      exact ⟨(Complex.isMeromorphicExtOn_of_analyticOnNhd
        (halfSpaceU_zero (r + 2) ▸ hhTarget_an)
        (isOpen_halfSpaceU (r + 2) 0)).mono_singular (empty_subset _), fun _ _ ↦ rfl⟩
    | succ M ih =>
      obtain ⟨hmeroM, heqM⟩ := ih
      let U₁ := halfSpaceU (r + 2) (M + 1)
      have hU₁ : IsOpen U₁ := isOpen_halfSpaceU (r + 2) (M + 1)
      have haff_eq : ∀ s : Fin (r + 2) → ℂ,
          mergeCLM r s + Fin.cons (-1 : ℂ) 0 = Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s)) :=
        fun s ↦ by
          ext j; cases j using Fin.cases with
          | zero => simp [mergeCLM_apply]; ring
          | succ l => simp [mergeCLM_apply]
      have hmero_merge : Complex.IsMeromorphicExtOn
          (fun s ↦ G_merge (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))))
          (polesMalfUpperSet z) U₁ := by
        have hcomp := hG_mero.comp_affine hU₁ (mergeCLM r) (Fin.cons (-1 : ℂ) 0)
          (mergeCLM_surjective r) (mapsTo_univ _ _) fun s hs ↦
            ⟨trivial, fun hm ↦ hs.2 (mem_polesMalfUpperSet_of_merge_eq_one hz0 (haff_eq s ▸ hm))⟩
        exact hcomp.congr fun s _ ↦ by dsimp only; rw [haff_eq s]
      have hmero_sum : Complex.IsMeromorphicExtOn
          (fun s ↦ ∑ j ∈ Finset.range M,
            ((ascPochhammer ℂ (j + 1)).eval (s 0 - 1) / ((j + 2).factorial : ℂ)) *
              Hseq M (Fin.cons (s 0 + (j + 1 : ℕ)) (Fin.tail s)))
          (polesMalfUpperSet z) U₁ := by
        refine meromorphic_sum_range hU₁ _ (fun j ↦ ?_) M
        have hshift_mero : Complex.IsMeromorphicExtOn
            (fun s ↦ Hseq M (Fin.cons (s 0 + (j + 1 : ℕ)) (Fin.tail s)))
            (polesMalfUpperSet z) U₁ := by
          have hc := hmeroM.comp_add hU₁ (Fin.cons ((j + 1 : ℕ) : ℂ) 0)
            (fun s hs ↦ by
              dsimp only; rw [← shiftHead_eq_add]
              exact cons_add_mem_halfSpaceU hs (by simp))
            fun s hs ↦ by
              dsimp only; rw [← shiftHead_eq_add]
              exact ⟨cons_add_mem_halfSpaceU hs.1 (by simp),
                fun hm ↦ hs.2 (mem_polesMalfUpperSet_of_shift (j + 1) hm)⟩
          exact hc.congr fun s _ ↦ by dsimp only; rw [← shiftHead_eq_add]
        have hp_mero : Complex.IsMeromorphicExtOn
            (fun s : Fin (r + 2) → ℂ ↦
              (ascPochhammer ℂ (j + 1)).eval (s 0 - 1) / ((j + 2).factorial : ℂ))
            (polesMalfUpperSet z) U₁ :=
          (Complex.isMeromorphicExtOn_of_analyticOnNhd
            (by simpa only [sub_eq_add_neg] using
              analyticOnNhd_pochhammer_div (j + 1) (j + 2).factorial (-1) U₁)
            hU₁).mono_singular (empty_subset _)
        exact hp_mero.mul hshift_mero
      have han_tail : AnalyticOnNhd ℂ
          (fun s : Fin (r + 2) → ℂ ↦ ∑' k : {k : ℕ // M + 1 ≤ k},
            ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
              mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s))) U₁ :=
        analyticOnNhd_tsum_shiftTerm hz hU₁ (M + 1) fun b hb ↦ cons_add_nat_mem_domainU hb
      have hmero_succ : Complex.IsMeromorphicExtOn (Hseq (M + 1)) (polesMalfUpperSet z) U₁ :=
        (hmero_merge.sub hmero_sum).sub
          ((Complex.isMeromorphicExtOn_of_analyticOnNhd han_tail hU₁).mono_singular
            (empty_subset _))
      refine ⟨hmero_succ, ?_⟩
      have han_U : AnalyticOnNhd ℂ (Hseq (M + 1)) (domainU (r + 2)) :=
        hmero_succ.analyticOnNhd.mono (subset_sdiff.mpr
          ⟨halfSpaceU_zero (r + 2) ▸ halfSpaceU_mono (Nat.zero_le (M + 1)),
            disjoint_domainU_polesMalfUpperSet z⟩)
      let W : Set (Fin (r + 2) → ℂ) := {s | ∀ i, 2 < (s i).re}
      have hs₀ : (fun _ : Fin (r + 2) ↦ (3 : ℂ)) ∈ W := fun _ ↦ by norm_num
      have hW_sub : W ⊆ domainU (r + 2) := fun _ hs ↦
        mem_domainU_of_one_lt_re fun i ↦ (hs i).trans' (by norm_num)
      have heq_W : Set.EqOn (Hseq (M + 1)) hTarget W := fun s hsW ↦ by
        have htrans := hasSum_eq_sum_range_add_tsum_ge (hasSum_whole_trans_succ hz hsW) (M + 1)
        rw [hz0, one_mul, sub_self, zero_mul, add_zero, Finset.sum_range_succ'] at htrans
        have hf0 : ((ascPochhammer ℂ 1).eval (s 0 - 1) / ((1 : ℕ).factorial : ℂ)) *
              mplSeries z (Fin.cons (s 0 + (0 : ℕ)) (Fin.tail s)) =
            hTarget s := by
          simp [hTarget, ascPochhammer_one, Fin.cons_self_tail]
        have hmerge_U : Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s)) ∈ domainU (r + 1) :=
          mem_domainU_of_one_lt_re fun i ↦ Fin.cases
            (by simp only [Fin.cons_zero, Complex.sub_re, Complex.add_re, Complex.one_re]
                linarith [hsW 0, hsW 1])
            (fun j ↦ by simp only [Fin.cons_succ, Fin.tail]; linarith [hsW j.succ.succ]) i
        have hk_U : ∀ k : ℕ, Fin.cons (s 0 + (k : ℂ)) (Fin.tail s) ∈ domainU (r + 2) :=
          fun k ↦ mem_domainU_of_one_lt_re fun i ↦ Fin.cases
            (by simp only [Fin.cons_zero, Complex.add_re, Complex.natCast_re]
                linarith [hsW 0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
            (fun j ↦ by simp only [Fin.cons_succ, Fin.tail]; linarith [hsW j.succ]) i
        have hfin_eq : ∑ j ∈ Finset.range M,
              ((ascPochhammer ℂ (j + 1)).eval (s 0 - 1) / ((j + 2).factorial : ℂ)) *
                Hseq M (Fin.cons (s 0 + (j + 1 : ℕ)) (Fin.tail s)) =
            ∑ j ∈ Finset.range M,
              ((ascPochhammer ℂ (j + 1 + 1)).eval (s 0 - 1) / ((j + 1 + 1).factorial : ℂ)) *
                mplSeries z (Fin.cons (s 0 + ((j + 1 : ℕ) : ℂ)) (Fin.tail s)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [heqM (hk_U (j + 1))]
          conv_rhs => rw [ascPochhammer_succ_eval]
          dsimp only [hTarget]
          simp only [Fin.cons_zero]
          push_cast; ring
        have htail_eq : (∑' k : {k : ℕ // M + 1 ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                mplSeriesGeTwo z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s))) =
            ∑' k : {k : ℕ // M + 1 ≤ k},
              ((ascPochhammer ℂ (k.1 + 1)).eval (s 0 - 1) / ((k.1 + 1).factorial : ℂ)) *
                mplSeries z (Fin.cons (s 0 + (k.1 : ℂ)) (Fin.tail s)) :=
          tsum_congr fun k ↦ by rw [mplSeriesGeTwo_succ_eq hz (hk_U k.1)]
        change step (Hseq M) M s = hTarget s
        dsimp only [step]
        rw [hG_eq hmerge_U, hz0, hfin_eq, htail_eq]
        rw [hf0] at htrans
        linear_combination htrans
      exact han_U.eqOn_of_preconnected_of_eventuallyEq hhTarget_an
        (convex_domainU (r + 2)).isPreconnected (hW_sub hs₀)
        (Filter.eventually_of_mem ((isOpen_re_gt_two (r + 2)).mem_nhds hs₀) heq_W)
  obtain ⟨Hglob, hH_mero, hH_eq⟩ := glue_meromorphic_halfSpaceU (upperCLM z) (upperConst z)
    (polesMalfUpperSet_eq_iUnion z) (locallyFinite_upperHyperplanes z)
    (disjoint_domainU_polesMalfUpperSet z) (fun M ↦ (hHseq M).1) (fun M ↦ (hHseq M).2)
  have hφ_an : AnalyticOnNhd ℂ (fun s : Fin (r + 2) → ℂ ↦ s 0 - 1) Set.univ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 2) ↦ ℂ) 0).analyticOnNhd
      Set.univ).sub analyticOnNhd_const
  have hdiv := hH_mero.div_of_analyticOnNhd_of_isPreconnected convex_univ.isPreconnected hφ_an
    ⟨0, trivial, by simp⟩
  have hsing_eq : polesMalfUpperSet z ∪ {s ∈ (Set.univ : Set (Fin (r + 2) → ℂ)) | s 0 - 1 = 0} =
      polesMalfSingularSet z := by
    rw [polesMalfSingularSet_eq (Nat.succ_pos _) z,
      show (⟨0, Nat.succ_pos (r + 1)⟩ : Fin (r + 2)) = 0 from rfl, ite_eq_left hz0, union_comm]
    congr 1; ext s; simp [sub_eq_zero]
  refine ⟨fun s ↦ Hglob s / (s 0 - 1), hsing_eq ▸ hdiv, fun s hs ↦ ?_⟩
  have hs0_ne : s 0 - 1 ≠ 0 := by
    have hm0 := (mem_domainU_iff.mp hs) 0
    rw [show Finset.Iic (0 : Fin (r + 2)) = {0} by ext; simp, Finset.sum_singleton] at hm0
    intro h0
    have hre : (s 0).re = 1 := by
      have := congrArg Complex.re (sub_eq_zero.mp h0)
      simpa using this
    simp [hre] at hm0
  dsimp only
  rw [hH_eq hs]
  dsimp only [hTarget]
  exact mul_div_cancel_left₀ _ hs0_ne

/-! ### Global Meromorphic Continuation, Uniqueness, and Depth-2 Example -/

private lemma poles_malf_aux :
    ∀ (m : ℕ) {z : Fin (m + 1) → ℂ}, (∀ i, ‖z i‖ ≤ 1) →
      ∃ F : (Fin (m + 1) → ℂ) → ℂ,
        Complex.IsMeromorphicExtOn F (polesMalfSingularSet z) Set.univ ∧
        Set.EqOn F (mplSeries z) (domainU (m + 1))
  | 0, z, hz => poles_malf_finOne hz
  | r + 1, z, hz => by
    let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
    have hzMerge : ∀ i, ‖zMerge i‖ ≤ 1 := fun i ↦ Fin.cases
      (by simpa only [zMerge, Fin.cons_zero, norm_mul, one_mul] using
        mul_le_mul (hz 0) (hz 1) (norm_nonneg _) zero_le_one)
      (fun j ↦ hz j.succ.succ) i
    obtain ⟨G_merge, hG_mero, hG_eq⟩ := poles_malf_aux r hzMerge
    by_cases hz0 : z 0 = 1
    · exact poles_malf_succ_eq_one hz hz0 hG_mero hG_eq
    · exact poles_malf_succ_ne_one hz hz0 hG_mero hG_eq

/-- Global meromorphic continuation of the multiple polylogarithm $\mathrm{Li}_{\mathbf{z}}$ from
$U_r$ and $U_r(\mathbf{z})$ to $\mathbb{C}^r$ for $r \ge 1$ and $|z_i| \le 1$, with singular locus
contained in `polesMalfSingularSet z` (and entire continuation when every prefix product
$z_{[1, i]} \ne 1$). -/
theorem poles_malf {r : ℕ} (hr : 1 ≤ r) {z : Fin r → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ F : (Fin r → ℂ) → ℂ,
      Set.EqOn F (mplSeries z) (domainUz z) ∧
      Set.EqOn F (mplSeries z) (domainU r) ∧
      Complex.IsMeromorphicExtOn F (polesMalfSingularSet z) Set.univ ∧
      AnalyticOnNhd ℂ F (Set.univ \ polesMalfSingularSet z) ∧
      ((∀ i : Fin r, subProd z 0 i.1 ≠ 1) →
        polesMalfSingularSet z = ∅ ∧ Differentiable ℂ F ∧ AnalyticOnNhd ℂ F Set.univ) := by
  rcases r with _ | m
  · exact absurd hr (by omega)
  · obtain ⟨F, hF_mero, hF_eqU⟩ := poles_malf_aux m hz
    have hF_an : AnalyticOnNhd ℂ F (Set.univ \ polesMalfSingularSet z) := hF_mero.analyticOnNhd
    have hUz_sub : domainUz z ⊆ Set.univ \ polesMalfSingularSet z :=
      subset_sdiff.mpr ⟨subset_univ _, disjoint_domainUz_polesMalfSingularSet z⟩
    have hs₀ : (fun _ : Fin (m + 1) ↦ (3 : ℂ)) ∈ domainU (m + 1) :=
      mem_domainU_of_one_lt_re fun _ ↦ by norm_num
    have hF_eqUz : Set.EqOn F (mplSeries z) (domainUz z) :=
      (hF_an.mono hUz_sub).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_mplSeries_domainUz hz) (convex_domainUz z).isPreconnected
        (domainU_subset_domainUz z hs₀)
        (Filter.eventually_of_mem ((isOpen_domainU (m + 1)).mem_nhds hs₀) hF_eqU)
    refine ⟨F, hF_eqUz, hF_eqU, hF_mero, hF_an, fun hne ↦ ?_⟩
    have hempty : polesMalfSingularSet z = ∅ :=
      polesMalfSingularSet_eq_empty_of_forall_ne_one hne
    have hF_univ : AnalyticOnNhd ℂ F Set.univ := by simpa [hempty] using hF_an
    exact ⟨hempty, fun s ↦ (hF_univ s trivial).differentiableAt, hF_univ⟩

/-- Uniqueness of the meromorphic continuation of $\mathrm{Li}_{\mathbf{z}}$ on
`Set.univ \ polesMalfSingularSet z`: any two analytic functions on
`Set.univ \ polesMalfSingularSet z` that agree on `domainU r` coincide everywhere off
`polesMalfSingularSet z`. -/
theorem poles_malf_unique {r : ℕ} {z : Fin r → ℂ} {F₁ F₂ : (Fin r → ℂ) → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ (Set.univ \ polesMalfSingularSet z))
    (hF₂ : AnalyticOnNhd ℂ F₂ (Set.univ \ polesMalfSingularSet z))
    (heq : Set.EqOn F₁ F₂ (domainU r)) :
    Set.EqOn F₁ F₂ (Set.univ \ polesMalfSingularSet z) := by
  rw [polesMalfSingularSet_eq_iUnion z] at hF₁ hF₂ ⊢
  exact Complex.eqOn_of_analyticOnNhd_of_convex_diff_countable_hyperplanes_of_open
    isOpen_univ convex_univ hF₁ hF₂ (isOpen_domainU r)
    ⟨fun _ ↦ 3, mem_domainU_of_one_lt_re fun _ ↦ by norm_num⟩
    (subset_sdiff.mpr ⟨subset_univ _,
      polesMalfSingularSet_eq_iUnion z ▸ disjoint_domainU_polesMalfSingularSet z⟩)
    heq

/-- Although $\mathrm{Li}_{(-1, 1)}(s_1, s_2)$ extends to an entire function on all of
$\mathbb{C}^2$ agreeing with `mplSeries ![-1, 1]` on $U_2(-1, 1)$, the defining partial sums
`mplPartialSum ![-1, 1] ![1, 0]` diverge at $(1, 0)$. -/
theorem entire_extension_neg_one_one_and_divergent_at_one_zero :
    (∃ F : (Fin 2 → ℂ) → ℂ,
      Differentiable ℂ F ∧ AnalyticOnNhd ℂ F Set.univ ∧
        Set.EqOn F (mplSeries ![-1, 1]) (domainUz ![-1, 1])) ∧
    ¬ ∃ L : ℂ, Tendsto (mplPartialSum ![-1, 1] ![1, 0]) atTop (𝓝 L) := by
  have hz : ∀ i : Fin 2, ‖(![(-1 : ℂ), 1] : Fin 2 → ℂ) i‖ ≤ 1 := fun i ↦ by
    fin_cases i <;> simp
  have hne : ∀ i : Fin 2, subProd ![(-1 : ℂ), 1] 0 i.1 ≠ 1 := fun i ↦ by
    fin_cases i
    · dsimp only; rw [subProd_self _ (by decide)]; norm_num
    · dsimp only; rw [subProd_succ_right _ (Nat.zero_le 1) (by decide),
        subProd_self _ (by decide)]; norm_num
  obtain ⟨F, hF_Uz, _, _, _, hentire⟩ := poles_malf (by decide : 1 ≤ 2) hz
  obtain ⟨_, hdiff, han⟩ := hentire hne
  exact ⟨⟨F, hdiff, han, hF_Uz⟩, not_convergent_mplPartialSum_neg_one_one_one_zero⟩

end Papers.arxiv_2511_00889

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Intersections of
   sumsets in additive number theory", arXiv:2512.23574 (v3), https://arxiv.org/abs/2512.23574,
   DOI: https://doi.org/10.1017/S0004972726101270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetIntersection

/-!
# Nonbases, Bounded-Below Integer Sets, and Maximal Nonbases

This module formalizes Section 2, Theorems 4–6 of M. B. Nathanson, *Intersections of sumsets*
(`arXiv:2512.23574v3`), under standard Lean axioms, establishing non-commutation and commutation
theorems for the `h`-fold sumset operator `Set.iterAdd h` with countable decreasing intersections
`⋂ q, A_q q`:

1. **Nonbases in Euclidean subgroups containing `ℤ^d`**: Disproof of the unguarded `h₀ = 1` case
   (`Papers.arxiv_2512_23574.erratum_thm4_part1_fails_at_one`), repaired non-commutation for
   order-`h₀` nonbases when `2 ≤ (h₀ : ℕ)`
   (`Papers.arxiv_2512_23574.thm4_part1_iterAdd_ne_of_nonbasis`), simultaneous non-commutation
   across all `h ≥ 2` for nonbases
   (`Papers.arxiv_2512_23574.thm4_part2_iterAdd_ne_of_nonbasis`), and a concrete witness on the
   half-integer lattice in `EuclideanSpace ℝ (Fin 2)`
   (`Papers.arxiv_2512_23574.thm4_witness_halfInt_plane`).
2. **Bounded-below subsets of `ℤ`**: Bounded-below subsets of `ℤ` are never sumset bases
   (`Papers.arxiv_2512_23574.not_isSumsetBasis_of_bddBelow_int`), yet whenever `r ∉ A` cofinally
   in `Filter.atTop`, adding upper ray tails `{r : ℤ | (q : ℤ) ≤ r}` yields an asymptotically
   strictly decreasing sequence commuting with `Set.iterAdd h` for all `h : ℕ+`
   (`Papers.arxiv_2512_23574.thm5_iterAdd_iInter_eq_of_bddBelow_int`,
   `Papers.arxiv_2512_23574.thm5_witness_even_nat`).
3. **Maximal nonbases**: For `h ≥ 2`, `{n : ℤ | (h : ℤ) ∣ n}` is a maximal sumset nonbasis of
   order `h` if and only if `h` is prime
   (`Papers.arxiv_2512_23574.isMaximalSumsetNonbasis_multiples_iff_prime`), any ambient carrier
   admitting an asymptotically strictly decreasing sequence is infinite
   (`Papers.arxiv_2512_23574.thm6_ambient_infinite`), and every maximal sumset nonbasis fails to
   commute with any asymptotically strictly decreasing intersection
   (`Papers.arxiv_2512_23574.thm6_iterAdd_ne_of_isMaximalSumsetNonbasis`,
   `Papers.arxiv_2512_23574.thm6_witness_three_multiples`).

## Main declarations

* `Papers.arxiv_2512_23574.erratum_thm4_part1_fails_at_one`
* `Papers.arxiv_2512_23574.thm4_part1_iterAdd_ne_of_nonbasis`
* `Papers.arxiv_2512_23574.thm4_part2_iterAdd_ne_of_nonbasis`
* `Papers.arxiv_2512_23574.thm4_witness_halfInt_plane`
* `Papers.arxiv_2512_23574.not_isSumsetBasis_of_bddBelow_int`
* `Papers.arxiv_2512_23574.thm5_iterAdd_iInter_eq_of_bddBelow_int`
* `Papers.arxiv_2512_23574.thm5_witness_even_nat`
* `Papers.arxiv_2512_23574.isMaximalSumsetNonbasis_multiples_iff_prime`
* `Papers.arxiv_2512_23574.thm6_ambient_infinite`
* `Papers.arxiv_2512_23574.thm6_iterAdd_ne_of_isMaximalSumsetNonbasis`
* `Papers.arxiv_2512_23574.thm6_witness_three_multiples`

## Source correspondence

* `Intersections_of_sumsets.tex` (Section 2, lines 412–560):
  - Theorem 4 `\label{intersect:theorem:Rd-nonbasis}` (lines 412–483):
    `Papers.arxiv_2512_23574.erratum_thm4_part1_fails_at_one`,
    `Papers.arxiv_2512_23574.thm4_part1_iterAdd_ne_of_nonbasis`,
    `Papers.arxiv_2512_23574.thm4_part2_iterAdd_ne_of_nonbasis`,
    `Papers.arxiv_2512_23574.thm4_witness_halfInt_plane`.
  - Theorem 5 `\label{intersect:theorem:Z-bounded below}` and line 496 remark (lines 488–528):
    `Papers.arxiv_2512_23574.not_isSumsetBasis_of_bddBelow_int`,
    `Papers.arxiv_2512_23574.thm5_iterAdd_iInter_eq_of_bddBelow_int`,
    `Papers.arxiv_2512_23574.thm5_witness_even_nat`.
  - Maximal nonbasis multiples characterization and Theorem 6 `\label{intersect:theorem:maximal}`
    (lines 533–560): `Papers.arxiv_2512_23574.isMaximalSumsetNonbasis_multiples_iff_prime`,
    `Papers.arxiv_2512_23574.thm6_ambient_infinite`,
    `Papers.arxiv_2512_23574.thm6_iterAdd_ne_of_isMaximalSumsetNonbasis`,
    `Papers.arxiv_2512_23574.thm6_witness_three_multiples`.

## Formalization Notes

* **Theorem 4 Part 1 (`\label{intersect:theorem:Rd-nonbasis}`, lines 415–420) fails at `h₀ = 1`**:
  For `h₀ = 1`, `Set.iterAdd 1 B = B` for every set `B`, so `Set.iterAdd 1 A = ⋂ q, Set.iterAdd 1
  (A_q q)` holds identically whenever `⋂ q, A_q q = A`, even when `A` is a nonbasis of order `1`
  (for example `G = ⊤` on `EuclideanSpace ℝ (Fin 1)` and `A = {0}`). The paper's proof (lines
  465 and 471) uses `h ≥ 2` to conclude `h A_{q,d}^♯ = G`, and Part 2 (line 427) states `h ≥ 2`,
  while Part 1 omitted `h₀ ≥ 2`. We prove the disproof
  `Papers.arxiv_2512_23574.erratum_thm4_part1_fails_at_one` at `h₀ = 1` and the sharp repaired
  theorem `Papers.arxiv_2512_23574.thm4_part1_iterAdd_ne_of_nonbasis` under `2 ≤ (h₀ : ℕ)`.
-/

public section

namespace Papers.arxiv_2512_23574

open scoped Pointwise

private lemma add_nsmul_pred_mem_iterAdd {M : Type*} [AddCommMonoid M] {B : Set M}
    {h : ℕ+} {y z : M} (hy : y ∈ B) (hz : z ∈ B) :
    y + ((h : ℕ) - 1) • z ∈ Set.iterAdd h B := by
  classical
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  let i₀ : Fin h := ⟨0, h.pos⟩
  let f : Fin h → M := fun i ↦ if i = i₀ then y else z
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · dsimp only [f]
    split_ifs
    · exact hy
    · exact hz
  · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
    have hi₀ : f i₀ = y := by simp only [f, ↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, f i = ((h : ℕ) - 1) • z := by
      have heq : ∑ i ∈ Finset.univ.erase i₀, f i = ∑ _i ∈ Finset.univ.erase i₀, z :=
        Finset.sum_congr rfl fun i hi ↦ by simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hi₀, hrest]

/-! ### 1. Nonbases in Subgroups of `ℝ^d` Containing `ℤ^d` (Source Erratum and Repair) -/

/-- Disproof at `h₀ = 1` of the unguarded statement for order-`h₀` nonbases in subgroups of `ℝ^d`
containing `ℤ^d`: for `G = ⊤` on `EuclideanSpace ℝ (Fin 1)` and `A = {0}`, `G` contains `ℤ^1` and
`A` is a nonbasis of order `1`, yet `Set.iterAdd 1 A = ⋂ q, Set.iterAdd 1 (A_q q)` holds for every
antitone sequence `A_q` with intersection `A`. -/
theorem erratum_thm4_part1_fails_at_one :
    let G : AddSubgroup (EuclideanSpace ℝ (Fin (1 : ℕ+))) := ⊤
    let A : Set G := {0}
    (∀ z : Fin (1 : ℕ+) → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G) ∧
      ¬ Set.IsSumsetBasisOfOrder 1 A ∧
      ∀ A_q : ℕ+ → Set G, Antitone A_q → (⋂ q, A_q q) = A →
        Set.iterAdd 1 A = ⋂ q, Set.iterAdd 1 (A_q q) := by
  intro G A
  refine ⟨fun _ ↦ trivial, ?_, fun A_q _ hinter ↦ by simp only [Set.iterAdd_one, hinter]⟩
  intro hbasis
  rw [Set.isSumsetBasisOfOrder_iff, Set.iterAdd_one] at hbasis
  let v : G := ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), trivial⟩
  have hv : v ∈ A := hbasis ▸ trivial
  rw [Set.mem_singleton_iff] at hv
  have hcoord : (v.1.ofLp ⟨0, Nat.zero_lt_one⟩ : ℝ) = (0 : G).1.ofLp ⟨0, Nat.zero_lt_one⟩ :=
    congrArg (fun u : G ↦ u.1.ofLp ⟨0, Nat.zero_lt_one⟩) hv
  exact one_ne_zero hcoord

private def euclidSharpSeq {d : ℕ+} (G : AddSubgroup (EuclideanSpace ℝ (Fin d))) (q : ℕ+) :
    Set G :=
  {x : G | ∃ i : Fin d, (q : ℝ) ≤ |x.1.ofLp i|}

private lemma antitone_euclidSharpSeq {d : ℕ+} (G : AddSubgroup (EuclideanSpace ℝ (Fin d))) :
    Antitone (euclidSharpSeq G) := by
  intro p q hpq x ⟨i, hi⟩
  have hpq' : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
  exact ⟨i, hpq'.trans hi⟩

private lemma iInter_union_euclidSharpSeq {d : ℕ+} {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    (A : Set G) : (⋂ q : ℕ+, A ∪ euclidSharpSeq G q) = A := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.subset_iInter fun _ ↦ Set.subset_union_left)
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x.1‖
  let q : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  rcases Set.mem_iInter.mp hx q with hxA | ⟨i, hi⟩
  · exact hxA
  · exfalso
    have hle : |x.1.ofLp i| ≤ ‖x.1‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 i
    have hq : (q : ℝ) = (n : ℝ) + 1 := by norm_cast
    linarith

private lemma isSumsetBasisOfOrder_euclidSharpSeq {d : ℕ+}
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    (hZG : ∀ z : Fin d → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G)
    (q : ℕ+) {h : ℕ+} (hh : 2 ≤ (h : ℕ)) :
    Set.IsSumsetBasisOfOrder h (euclidSharpSeq G q) := by
  classical
  rw [Set.isSumsetBasisOfOrder_iff]
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let i₀ : Fin d := ⟨0, d.pos⟩
  let zvec : Fin d → ℤ := fun i ↦ if i = i₀ then (q : ℤ) else 0
  let e₀ : G := ⟨WithLp.toLp 2 (fun i ↦ (zvec i : ℝ)), hZG zvec⟩
  have he₀_coord : e₀.1.ofLp i₀ = (q : ℝ) := by
    simp [e₀, zvec]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr q.pos
  have he₀_mem : e₀ ∈ euclidSharpSeq G q :=
    ⟨i₀, by rw [he₀_coord, abs_of_pos hq_pos]⟩
  have hne₀_mem : -e₀ ∈ euclidSharpSeq G q := by
    refine ⟨i₀, ?_⟩
    change (q : ℝ) ≤ |(-e₀.1).ofLp i₀|
    simp only [PiLp.neg_apply, he₀_coord, abs_neg, abs_of_pos hq_pos, le_refl]
  have h1 : (1 : ℝ) ≤ (((h : ℕ) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hh
  have hprod : (q : ℝ) ≤ (((h : ℕ) - 1 : ℕ) : ℝ) * (q : ℝ) := by nlinarith
  rcases le_total 0 (x.1.ofLp i₀) with hx0 | hx0
  · let y : G := x + ((h : ℕ) - 1) • e₀
    have hy_coord : y.1.ofLp i₀ = x.1.ofLp i₀ + (((h : ℕ) - 1 : ℕ) : ℝ) * (q : ℝ) := by
      change (x.1 + ((h : ℕ) - 1) • e₀.1).ofLp i₀ = _
      simp only [PiLp.add_apply, PiLp.smul_apply, he₀_coord, nsmul_eq_mul]
    have hy_mem : y ∈ euclidSharpSeq G q := by
      refine ⟨i₀, ?_⟩
      rw [hy_coord, abs_of_nonneg (by linarith)]
      linarith
    have hmem := add_nsmul_pred_mem_iterAdd (h := h) hy_mem hne₀_mem
    have heq : y + ((h : ℕ) - 1) • (-e₀) = x := by
      dsimp only [y]
      rw [smul_neg, add_neg_cancel_right]
    rwa [heq] at hmem
  · let y : G := x + ((h : ℕ) - 1) • (-e₀)
    have hy_coord : y.1.ofLp i₀ = x.1.ofLp i₀ - (((h : ℕ) - 1 : ℕ) : ℝ) * (q : ℝ) := by
      change (x.1 + ((h : ℕ) - 1) • (-e₀.1)).ofLp i₀ = _
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, he₀_coord, nsmul_eq_mul]
      ring
    have hy_mem : y ∈ euclidSharpSeq G q := by
      refine ⟨i₀, ?_⟩
      rw [hy_coord, abs_of_nonpos (by linarith)]
      linarith
    have hmem := add_nsmul_pred_mem_iterAdd (h := h) hy_mem he₀_mem
    have heq : y + ((h : ℕ) - 1) • e₀ = x := by
      dsimp only [y]
      rw [smul_neg, neg_add_cancel_right]
    rwa [heq] at hmem

private lemma isAsympStrictAnti_union_euclidSharpSeq {d : ℕ+}
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    (hZG : ∀ z : Fin d → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G)
    {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) {A : Set G} (hA : ¬ Set.IsSumsetBasisOfOrder h₀ A) :
    Filter.IsAsympStrictAnti (fun q ↦ A ∪ euclidSharpSeq G q) := by
  let A_q : ℕ+ → Set G := fun q ↦ A ∪ euclidSharpSeq G q
  have hanti : Antitone A_q := fun p q hpq ↦
    Set.union_subset_union_right A (antitone_euclidSharpSeq G hpq)
  rw [Filter.isAsympStrictAnti_iff_not_eventually_const]
  refine ⟨hanti, fun ⟨N, hN⟩ ↦ hA ?_⟩
  have hsub : A_q N ⊆ ⋂ q, A_q q := by
    refine Set.subset_iInter fun q ↦ ?_
    rcases le_total q N with hqN | hNq
    · exact hanti hqN
    · exact (hN q hNq).symm.subset
  rw [iInter_union_euclidSharpSeq] at hsub
  exact (isSumsetBasisOfOrder_euclidSharpSeq hZG N hh₀).mono_set
    (Set.subset_union_right.trans hsub)

/-- Repaired statement for order-`h₀` nonbases in subgroups `G ≤ ℝ^d` containing `ℤ^d`: whenever
`2 ≤ (h₀ : ℕ)` and `A ⊆ G` is not a sumset basis of order `h₀`, there exists an asymptotically
strictly decreasing sequence `A_q : ℕ+ → Set G` with intersection `A` such that
`Set.iterAdd h₀ A ≠ ⋂ q, Set.iterAdd h₀ (A_q q)`. -/
theorem thm4_part1_iterAdd_ne_of_nonbasis {d : ℕ+}
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    (hZG : ∀ z : Fin d → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G)
    {h₀ : ℕ+} (hh₀ : 2 ≤ (h₀ : ℕ)) {A : Set G} (hA : ¬ Set.IsSumsetBasisOfOrder h₀ A) :
    ∃ A_q : ℕ+ → Set G,
      Filter.IsAsympStrictAnti A_q ∧
      (⋂ q, A_q q) = A ∧
      Set.iterAdd h₀ A ≠ ⋂ q, Set.iterAdd h₀ (A_q q) := by
  let A_q : ℕ+ → Set G := fun q ↦ A ∪ euclidSharpSeq G q
  refine ⟨A_q, isAsympStrictAnti_union_euclidSharpSeq hZG hh₀ hA,
    iInter_union_euclidSharpSeq A, ?_⟩
  have h_univ : ∀ q : ℕ+, Set.iterAdd h₀ (A_q q) = Set.univ := fun q ↦
    Set.isSumsetBasisOfOrder_iff.mp
      ((isSumsetBasisOfOrder_euclidSharpSeq hZG q hh₀).mono_set Set.subset_union_right)
  simp only [h_univ, Set.iInter_univ]
  exact fun heq ↦ hA (Set.isSumsetBasisOfOrder_iff.mpr heq)

/-- If `G ≤ ℝ^d` contains `ℤ^d` and `A ⊆ G` is not a sumset basis for `G`, then there exists a
single asymptotically strictly decreasing sequence `A_q : ℕ+ → Set G` with intersection `A` such
that `Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q)` simultaneously for every `h ≥ 2`. -/
theorem thm4_part2_iterAdd_ne_of_nonbasis {d : ℕ+}
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    (hZG : ∀ z : Fin d → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G)
    {A : Set G} (hA : ¬ Set.IsSumsetBasis A) :
    ∃ A_q : ℕ+ → Set G,
      Filter.IsAsympStrictAnti A_q ∧
      (⋂ q, A_q q) = A ∧
      ∀ h : ℕ+, 2 ≤ (h : ℕ) → Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q) := by
  have hA2 : ¬ Set.IsSumsetBasisOfOrder 2 A := fun h2 ↦ hA (Set.isSumsetBasis_iff.mpr ⟨2, h2⟩)
  let A_q : ℕ+ → Set G := fun q ↦ A ∪ euclidSharpSeq G q
  refine ⟨A_q, isAsympStrictAnti_union_euclidSharpSeq hZG (le_refl 2) hA2,
    iInter_union_euclidSharpSeq A, fun h hh ↦ ?_⟩
  have h_univ : ∀ q : ℕ+, Set.iterAdd h (A_q q) = Set.univ := fun q ↦
    Set.isSumsetBasisOfOrder_iff.mp
      ((isSumsetBasisOfOrder_euclidSharpSeq hZG q hh).mono_set Set.subset_union_right)
  simp only [h_univ, Set.iInter_univ]
  exact fun heq ↦ hA (Set.isSumsetBasis_iff.mpr ⟨h, Set.isSumsetBasisOfOrder_iff.mpr heq⟩)

private def halfIntPlaneUpper : AddSubgroup (EuclideanSpace ℝ (Fin (2 : ℕ+))) where
  carrier := {x | ∀ i, ∃ m : ℤ, 2 * x.ofLp i = (m : ℝ)}
  zero_mem' := fun _ ↦ ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨mx, hmx⟩ := hx i
    obtain ⟨my, hmy⟩ := hy i
    refine ⟨mx + my, ?_⟩
    simp only [PiLp.add_apply, Int.cast_add]
    linarith
  neg_mem' := by
    intro x hx i
    obtain ⟨m, hm⟩ := hx i
    refine ⟨-m, ?_⟩
    simp only [PiLp.neg_apply, Int.cast_neg]
    linarith

private lemma abs_coord_le_of_mem_iterAdd_box {d : ℕ+}
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))} (h : ℕ+) {x : G}
    (hx : x ∈ Set.iterAdd h {u : G | ∀ i, |u.1.ofLp i| ≤ 1})
    (i : Fin d) :
    |x.1.ofLp i| ≤ (h : ℝ) := by
  induction h using PNat.recOn generalizing x with
  | one =>
    rw [Set.iterAdd_one] at hx
    simpa using hx i
  | succ k ih =>
    rw [Set.iterAdd_succ, Set.mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have hu' : |u.1.ofLp i| ≤ (k : ℝ) := ih hu
    have hv' : |v.1.ofLp i| ≤ 1 := hv i
    have hcast : ((k + 1 : ℕ+) : ℝ) = (k : ℝ) + 1 := by norm_cast
    rw [hcast]
    have hadd : (u + v).1.ofLp i = u.1.ofLp i + v.1.ofLp i := rfl
    rw [hadd]
    exact (abs_add_le _ _).trans (add_le_add hu' hv')

/-- Concrete intended-domain witness in dimension `2` on the proper intermediate subgroup
`G = AddSubgroup.closure ((1 / 2) ℤ²)` (`ℤ² < G < ℝ²`) and the bounded box
`A = {x ∈ G | ∀ i, |x_i| ≤ 1}`, satisfying all hypotheses of both nonbasis sumset-intersection
theorems simultaneously. -/
theorem thm4_witness_halfInt_plane :
    let G : AddSubgroup (EuclideanSpace ℝ (Fin (2 : ℕ+))) :=
      AddSubgroup.closure (Set.range fun z : Fin (2 : ℕ+) → ℤ ↦
        WithLp.toLp 2 (fun i ↦ (z i : ℝ) / 2))
    let A : Set G := {x | ∀ i, |x.1.ofLp i| ≤ 1}
    (∀ z : Fin (2 : ℕ+) → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G) ∧
      G ≠ ⊤ ∧ A.Nonempty ∧ ¬ Set.IsSumsetBasis A ∧
      ∃ A_q : ℕ+ → Set G,
        Filter.IsAsympStrictAnti A_q ∧ (⋂ q, A_q q) = A ∧
        ∀ h : ℕ+, 2 ≤ (h : ℕ) → Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q) := by
  intro G A
  have hZG : ∀ z : Fin (2 : ℕ+) → ℤ, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ G := by
    intro z
    refine AddSubgroup.subset_closure ⟨fun i ↦ 2 * z i, ?_⟩
    ext i
    push_cast
    ring
  have hG_ne_top : G ≠ ⊤ := by
    have hle : G ≤ halfIntPlaneUpper := by
      refine (AddSubgroup.closure_le halfIntPlaneUpper).mpr ?_
      rintro _ ⟨z, rfl⟩ i
      exact ⟨z i, by dsimp only; ring⟩
    intro htop
    let w : EuclideanSpace ℝ (Fin (2 : ℕ+)) := WithLp.toLp 2 (fun _ ↦ (1 / 3 : ℝ))
    have hw : w ∈ halfIntPlaneUpper := hle (htop ▸ trivial)
    obtain ⟨m, hm⟩ := hw ⟨0, by decide⟩
    have hm3 : (2 : ℝ) = 3 * (m : ℝ) := by
      dsimp only [w] at hm
      linarith
    have hm3_int : (2 : ℤ) = 3 * m := by exact_mod_cast hm3
    omega
  have hA_ne : A.Nonempty := ⟨0, fun _ ↦ by simp⟩
  have hA_nonbasis : ¬ Set.IsSumsetBasis A := by
    rw [Set.isSumsetBasis_iff]
    rintro ⟨h, hbasis⟩
    let z : Fin (2 : ℕ+) → ℤ := fun _ ↦ (h : ℤ) + 1
    let pt : G := ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), hZG z⟩
    have hpt : pt ∈ Set.iterAdd h A := by
      rw [Set.isSumsetBasisOfOrder_iff.mp hbasis]
      trivial
    have hle := abs_coord_le_of_mem_iterAdd_box h hpt ⟨0, by decide⟩
    have hpt0 : pt.1.ofLp ⟨0, by decide⟩ = (h : ℝ) + 1 := by
      dsimp only [pt, z]
      push_cast
      rfl
    rw [hpt0, abs_of_nonneg (by positivity)] at hle
    linarith
  exact ⟨hZG, hG_ne_top, hA_ne, hA_nonbasis, thm4_part2_iterAdd_ne_of_nonbasis hZG hA_nonbasis⟩

/-! ### 2. Bounded-Below Subsets of `ℤ` -/

private lemma nsmul_le_of_mem_iterAdd_int {A : Set ℤ} {m : ℤ} (hm : ∀ a ∈ A, m ≤ a)
    (h : ℕ+) {x : ℤ} (hx : x ∈ Set.iterAdd h A) :
    (h : ℕ) • m ≤ x := by
  induction h using PNat.recOn generalizing x with
  | one =>
    rw [Set.iterAdd_one] at hx
    simpa using hm x hx
  | succ k ih =>
    rw [Set.iterAdd_succ, Set.mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have hu' : (k : ℕ) • m ≤ u := ih hu
    have hv' : m ≤ v := hm v hv
    have hcast : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := rfl
    rw [hcast, add_nsmul, one_nsmul]
    exact add_le_add hu' hv'

/-- No bounded-below subset of `ℤ` is a sumset basis for `ℤ`. -/
theorem not_isSumsetBasis_of_bddBelow_int {A : Set ℤ} (hBdd : BddBelow A) :
    ¬ Set.IsSumsetBasis A := by
  obtain ⟨m, hm⟩ := hBdd
  rw [Set.isSumsetBasis_iff]
  rintro ⟨h, hbasis⟩
  have hmem : (h : ℕ) • m - 1 ∈ Set.iterAdd h A := by
    rw [Set.isSumsetBasisOfOrder_iff.mp hbasis]
    trivial
  have hle := nsmul_le_of_mem_iterAdd_int (fun _ ha ↦ hm ha) h hmem
  omega

/-- For any bounded-below subset `A ⊆ ℤ` that omits arbitrarily large positive integers, there
exists an asymptotically strictly decreasing sequence `A_q : ℕ+ → Set ℤ` with intersection `A`
such that `Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)` for every `h : ℕ+`. -/
theorem thm5_iterAdd_iInter_eq_of_bddBelow_int {A : Set ℤ} (hBdd : BddBelow A)
    (hnot : ∃ᶠ r : ℤ in Filter.atTop, r ∉ A) :
    ∃ A_q : ℕ+ → Set ℤ,
      Filter.IsAsympStrictAnti A_q ∧
      (⋂ q, A_q q) = A ∧
      ∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  classical
  obtain ⟨m, hm⟩ := hBdd
  let a₀ : ℤ := min m 0
  have ha₀_nonpos : a₀ ≤ 0 := min_le_right m 0
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := fun _ ha ↦ (min_le_left m 0).trans (hm ha)
  let A_q : ℕ+ → Set ℤ := fun q ↦ A ∪ {r : ℤ | (q : ℤ) ≤ r}
  have hanti : Antitone A_q := by
    intro p q hpq r hr
    rcases hr with hrA | hr_ge
    · exact Or.inl hrA
    · refine Or.inr ?_
      have hpq' : (p : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hpq
      exact hpq'.trans hr_ge
  have hasymp : Filter.IsAsympStrictAnti A_q := by
    rw [Filter.isAsympStrictAnti_iff_forall_exists_ge]
    refine ⟨hanti, fun N ↦ ?_⟩
    rw [Filter.frequently_atTop] at hnot
    obtain ⟨r, hrN, hr_not⟩ := hnot (N : ℤ)
    have hr_pos : 0 < r := lt_of_lt_of_le (Int.natCast_pos.mpr N.pos) hrN
    let q : ℕ+ := ⟨r.natAbs, Int.natAbs_pos.mpr hr_pos.ne'⟩
    have hqr : (q : ℤ) = r := Int.natAbs_of_nonneg hr_pos.le
    have hNq : N ≤ q := by
      rw [← PNat.coe_le_coe, ← Int.ofNat_le]
      exact hqr ▸ hrN
    refine ⟨q, hNq, fun heq ↦ ?_⟩
    have hq_in : r ∈ A_q q := Or.inr (by simp [hqr])
    have hq_succ : r ∈ A_q (q + 1) := heq ▸ hq_in
    rcases hq_succ with hrA | hr_ge
    · exact hr_not hrA
    · change ((q + 1 : ℕ+) : ℤ) ≤ r at hr_ge
      have hcast : ((q + 1 : ℕ+) : ℤ) = r + 1 := by
        rw [PNat.add_coe, PNat.one_coe]
        push_cast
        rw [hqr]
      omega
  have hinter : (⋂ q, A_q q) = A := by
    refine Set.Subset.antisymm (fun r hr ↦ ?_)
      (Set.subset_iInter fun _ ↦ Set.subset_union_left)
    let q : ℕ+ := ⟨r.natAbs + 1, Nat.succ_pos _⟩
    rcases Set.mem_iInter.mp hr q with hrA | hr_ge
    · exact hrA
    · exfalso
      change (q : ℤ) ≤ r at hr_ge
      have hq : (q : ℤ) = (r.natAbs : ℤ) + 1 := by norm_cast
      have habs : r ≤ (r.natAbs : ℤ) := Int.le_natAbs
      omega
  refine ⟨A_q, hasymp, hinter, fun h ↦ ?_⟩
  refine Set.Subset.antisymm
    (hinter ▸ Set.iterAdd_iInter_subset A_q h) (fun x hx ↦ ?_)
  by_contra hx_not
  have hbound : ∀ q : ℕ+, (q : ℤ) + ((h : ℕ) - 1) • a₀ ≤ x := by
    intro q
    obtain ⟨f, hf_mem, hsum⟩ := Set.mem_iterAdd_iff_exists_fin_sum.mp (Set.mem_iInter.mp hx q)
    have hex : ∃ i₀ : Fin h, f i₀ ∉ A := by
      by_contra hall
      push Not at hall
      exact hx_not (Set.mem_iterAdd_iff_exists_fin_sum.mpr ⟨f, hall, hsum⟩)
    obtain ⟨i₀, hi₀_not⟩ := hex
    have hfi₀_ge : (q : ℤ) ≤ f i₀ := by
      rcases hf_mem i₀ with hA_mem | hge
      · exact absurd hA_mem hi₀_not
      · exact hge
    have hall_a₀ : ∀ i : Fin h, a₀ ≤ f i := by
      intro i
      rcases hf_mem i with hA_mem | hge
      · exact ha₀_le (f i) hA_mem
      · change (q : ℤ) ≤ f i at hge
        have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
        linarith
    rw [← hsum, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
    have hrest : ((h : ℕ) - 1) • a₀ ≤ ∑ i ∈ Finset.univ.erase i₀, f i := by
      have hconst : ((h : ℕ) - 1) • a₀ = ∑ _i ∈ Finset.univ.erase i₀, a₀ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      exact Finset.sum_le_sum fun i _ ↦ hall_a₀ i
    exact add_le_add hfi₀_ge hrest
  let M : ℤ := x - ((h : ℕ) - 1) • a₀
  let q₀ : ℕ+ := ⟨M.natAbs + 1, Nat.succ_pos _⟩
  have hle := hbound q₀
  have hq₀ : (q₀ : ℤ) = (M.natAbs : ℤ) + 1 := by norm_cast
  have hM : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
  dsimp only [M] at hq₀ hM
  omega

/-- Joint non-vacuity witness on the infinite bounded-below set of nonnegative even integers
`A = {2 * (n : ℤ) | n : ℕ}`, satisfying `A.Infinite`, `BddBelow A`, and cofinal complement in
`Filter.atTop`, together with full sumset-intersection commutation across all `h : ℕ+`. -/
theorem thm5_witness_even_nat :
    let A : Set ℤ := {2 * (n : ℤ) | n : ℕ}
    A.Infinite ∧ BddBelow A ∧ (∃ᶠ r : ℤ in Filter.atTop, r ∉ A) ∧
      ∃ A_q : ℕ+ → Set ℤ,
        Filter.IsAsympStrictAnti A_q ∧ (⋂ q, A_q q) = A ∧
        ∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  intro A
  have hinf : A.Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * (n : ℤ)) := by
      intro a b hab
      dsimp only at hab
      omega
    exact Set.infinite_range_of_injective hinj
  have hbdd : BddBelow A := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hnot : ∃ᶠ r : ℤ in Filter.atTop, r ∉ A := by
    rw [Filter.frequently_atTop]
    intro b
    refine ⟨2 * (b.natAbs : ℤ) + 1, ?_, ?_⟩
    · have hb : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
      omega
    · rintro ⟨n, hn⟩
      omega
  exact ⟨hinf, hbdd, hnot, thm5_iterAdd_iInter_eq_of_bddBelow_int hbdd hnot⟩

/-! ### 3. Maximal Sumset Nonbases and Prime Multiples -/

private lemma iterAdd_multiples_eq (h : ℕ+) :
    Set.iterAdd h {n : ℤ | ((h : ℕ) : ℤ) ∣ n} = {n : ℤ | ((h : ℕ) : ℤ) ∣ n} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Set.mem_iterAdd_iff_exists_fin_sum.mp hx
    exact Finset.dvd_sum fun i _ ↦ hf i
  · intro x hx
    have h0 : (0 : ℤ) ∈ {n : ℤ | ((h : ℕ) : ℤ) ∣ n} := dvd_zero _
    simpa using add_nsmul_pred_mem_iterAdd (h := h) hx h0

private lemma sum_prefix_point_zero {h : ℕ+} {k : ℕ} (hk : k < (h : ℕ)) (b m : ℤ) :
    (∑ i : Fin h, if (i : ℕ) < k then b else if (i : ℕ) = k then m else 0) =
      (k : ℤ) * b + m := by
  classical
  let f : Fin h → ℤ := fun i ↦ if (i : ℕ) < k then b else if (i : ℕ) = k then m else 0
  let ik : Fin h := ⟨k, hk⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ik)]
  have hik : f ik = m := by simp [f, ik]
  let S_lt : Finset (Fin h) := (Finset.univ.erase ik).filter fun i ↦ (i : ℕ) < k
  have hsplit : ∑ i ∈ Finset.univ.erase ik, f i = ∑ i ∈ S_lt, b := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ik) (fun i : Fin h ↦ (i : ℕ) < k)]
    have h1 : ∑ i ∈ S_lt, f i = ∑ _i ∈ S_lt, b := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      simp [f, hlt]
    have h2 : ∑ i ∈ (Finset.univ.erase ik).filter (fun i : Fin h ↦ ¬ (i : ℕ) < k), f i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨hi_er, hnlt⟩ := Finset.mem_filter.mp hi
      have hne : (i : ℕ) ≠ k := fun heq ↦
        Finset.ne_of_mem_erase hi_er (Fin.ext heq)
      simp [f, hnlt, hne]
    rw [h1, h2, add_zero]
  have hcard : S_lt.card = k := by
    have hbij : S_lt.card = (Finset.range k).card := by
      refine Finset.card_bij (fun (i : Fin h) _ ↦ (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        let ij : Fin h := ⟨j, hj_lt.trans hk⟩
        refine ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hj_lt⟩,
          rfl⟩
        intro heq
        have hjk : j = k := congrArg Fin.val heq
        omega
    rw [hbij, Finset.card_range]
  rw [hik, hsplit, Finset.sum_const, hcard, nsmul_eq_mul, add_comm]

/-- For every integer `h ≥ 2`, the subgroup `{n : ℤ | (h : ℤ) ∣ n}` of multiples of `h` is a
maximal sumset nonbasis of order `h` for `ℤ` if and only if `h` is prime. -/
theorem isMaximalSumsetNonbasis_multiples_iff_prime {h : ℕ+} (hh : 2 ≤ (h : ℕ)) :
    Set.IsMaximalSumsetNonbasis h {n : ℤ | ((h : ℕ) : ℤ) ∣ n} ↔ Nat.Prime (h : ℕ) := by
  let M : Set ℤ := {n : ℤ | ((h : ℕ) : ℤ) ∣ n}
  have hnot_basis : ¬ Set.IsSumsetBasisOfOrder h M := by
    rw [Set.isSumsetBasisOfOrder_iff]
    dsimp only [M]
    rw [iterAdd_multiples_eq]
    intro huniv
    have h1 : (1 : ℤ) ∈ {n : ℤ | ((h : ℕ) : ℤ) ∣ n} := huniv ▸ trivial
    have hdvd : (h : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp h1
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  rw [Set.isMaximalSumsetNonbasis_iff_forall_insert]
  constructor
  · rintro ⟨_, hins⟩
    by_contra hnot_prime
    let d : ℕ := (h : ℕ).minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ (h : ℕ) := Nat.minFac_dvd (h : ℕ)
    have hd_lt : d < (h : ℕ) := lt_of_le_of_ne (Nat.le_of_dvd h.pos hd_dvd) fun heq ↦
      hnot_prime (heq ▸ hd_prime)
    have hd_not_mem : (d : ℤ) ∉ M := by
      intro hdM
      have hhd : (h : ℕ) ∣ d := Int.natCast_dvd_natCast.mp hdM
      have hle := Nat.le_of_dvd hd_prime.pos hhd
      omega
    have hbasis_d := hins (d : ℤ) hd_not_mem
    have h1_mem : (1 : ℤ) ∈ Set.iterAdd h (insert (d : ℤ) M) := by
      rw [Set.isSumsetBasisOfOrder_iff.mp hbasis_d]
      trivial
    obtain ⟨f, hf_mem, hsum⟩ := Set.mem_iterAdd_iff_exists_fin_sum.mp h1_mem
    have hd_dvd_sum : (d : ℤ) ∣ ∑ i : Fin h, f i := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      rcases hf_mem i with hfi_eq | hfiM
      · rw [hfi_eq]
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) hfiM
    rw [hsum] at hd_dvd_sum
    have hd1 : d ∣ 1 := Int.natCast_dvd_natCast.mp hd_dvd_sum
    exact hd_prime.not_dvd_one hd1
  · intro hprime
    refine ⟨hnot_basis, fun b hb ↦ ?_⟩
    rw [Set.isSumsetBasisOfOrder_iff]
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hgcd_dvd : b.gcd ((h : ℕ) : ℤ) ∣ (h : ℕ) := by
      have hd : (b.gcd ((h : ℕ) : ℤ) : ℤ) ∣ ((h : ℕ) : ℤ) := Int.gcd_dvd_right b ((h : ℕ) : ℤ)
      exact Int.natCast_dvd_natCast.mp hd
    have hgcd_eq_one : b.gcd ((h : ℕ) : ℤ) = 1 := by
      rcases hprime.eq_one_or_self_of_dvd _ hgcd_dvd with h1 | hh_eq
      · exact h1
      · exfalso
        have hd : (b.gcd ((h : ℕ) : ℤ) : ℤ) ∣ b := Int.gcd_dvd_left b ((h : ℕ) : ℤ)
        rw [hh_eq] at hd
        exact hb hd
    have hbezout := Int.gcd_eq_gcd_ab b ((h : ℕ) : ℤ)
    rw [hgcd_eq_one, Nat.cast_one] at hbezout
    have hh_pos : (0 : ℤ) < ((h : ℕ) : ℤ) := Int.natCast_pos.mpr h.pos
    let r : ℤ := (x * b.gcdA ((h : ℕ) : ℤ)) % ((h : ℕ) : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hh_pos.ne'
    have hr_lt : r < ((h : ℕ) : ℤ) := Int.emod_lt_of_pos _ hh_pos
    let k : ℕ := r.natAbs
    have hkr : (k : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
    have hk_lt : k < (h : ℕ) := by
      rw [← Int.ofNat_lt, hkr]
      exact hr_lt
    let m : ℤ := x - (k : ℤ) * b
    have hm_mem : m ∈ M := by
      let q_div : ℤ := (x * b.gcdA ((h : ℕ) : ℤ)) / ((h : ℕ) : ℤ)
      have hdiv : r = x * b.gcdA ((h : ℕ) : ℤ) - ((h : ℕ) : ℤ) * q_div := by
        dsimp only [r, q_div]
        linarith [Int.emod_add_mul_ediv (x * b.gcdA ((h : ℕ) : ℤ)) ((h : ℕ) : ℤ)]
      refine ⟨x * b.gcdB ((h : ℕ) : ℤ) + b * q_div, ?_⟩
      dsimp only [m]
      rw [hkr, hdiv]
      calc
        x - (x * b.gcdA ((h : ℕ) : ℤ) - ((h : ℕ) : ℤ) * q_div) * b
            = x * (1 - b * b.gcdA ((h : ℕ) : ℤ)) + ((h : ℕ) : ℤ) * (b * q_div) := by ring
        _ = x * (((h : ℕ) : ℤ) * b.gcdB ((h : ℕ) : ℤ)) + ((h : ℕ) : ℤ) * (b * q_div) := by
            have h1_sub : 1 - b * b.gcdA ((h : ℕ) : ℤ) = ((h : ℕ) : ℤ) * b.gcdB ((h : ℕ) : ℤ) := by
              linarith
            rw [h1_sub]
        _ = ((h : ℕ) : ℤ) * (x * b.gcdB ((h : ℕ) : ℤ) + b * q_div) := by ring
    rw [Set.mem_iterAdd_iff_exists_fin_sum]
    refine ⟨fun i : Fin h ↦ if (i : ℕ) < k then b else if (i : ℕ) = k then m else 0,
      fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hlt heq
      · exact Or.inl rfl
      · exact Or.inr hm_mem
      · exact Or.inr (dvd_zero _)
    · rw [sum_prefix_point_zero hk_lt b m]
      dsimp only [m]
      ring

/-- Any ambient carrier admitting an asymptotically strictly decreasing `ℕ+`-indexed sequence of
subsets is automatically infinite. -/
theorem thm6_ambient_infinite {S : Type*} {A_q : ℕ+ → Set S}
    (hanti : Filter.IsAsympStrictAnti A_q) :
    Infinite S :=
  hanti.infinite_ambient

/-- If `A` is a maximal sumset nonbasis of order `h` for an additive commutative semigroup `S`, and
`A_q : ℕ+ → Set S` is an asymptotically strictly decreasing sequence with intersection `A`, then
`Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q)`. -/
theorem thm6_iterAdd_ne_of_isMaximalSumsetNonbasis {S : Type*} [AddCommSemigroup S]
    {h : ℕ+} {A : Set S} (hA : Set.IsMaximalSumsetNonbasis h A)
    {A_q : ℕ+ → Set S} (hanti : Filter.IsAsympStrictAnti A_q)
    (hinter : ⋂ q, A_q q = A) :
    Set.iterAdd h A ≠ ⋂ q, Set.iterAdd h (A_q q) :=
  hA.iterAdd_ne_iInter_iterAdd hanti hinter

/-- Concrete odd-prime joint non-vacuity witness at `h = 3` in `ℤ`: `A = {n : ℤ | (3 : ℤ) ∣ n}` is
a maximal sumset nonbasis of order `3` with infinite complement, admitting a strictly decreasing
sequence `A_q` such that `Set.iterAdd 3 A ≠ ⋂ q, Set.iterAdd 3 (A_q q)`. -/
theorem thm6_witness_three_multiples :
    let A : Set ℤ := {n : ℤ | ((3 : ℕ+) : ℤ) ∣ n}
    Nat.Prime 3 ∧
      Set.IsMaximalSumsetNonbasis 3 A ∧
      ∃ A_q : ℕ+ → Set ℤ,
        StrictAnti A_q ∧
        (⋂ q, A_q q) = A ∧
        Infinite ℤ ∧
        Set.iterAdd 3 A ≠ ⋂ q, Set.iterAdd 3 (A_q q) := by
  intro A
  have hprime : Nat.Prime 3 := by decide
  have hmax : Set.IsMaximalSumsetNonbasis 3 A :=
    (isMaximalSumsetNonbasis_multiples_iff_prime (h := 3) (by decide)).mpr hprime
  have hinf : Aᶜ.Infinite := by
    have hinj : Function.Injective (fun k : ℕ ↦ (3 : ℤ) * k + 1) := by
      intro a b hab
      dsimp only at hab
      omega
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro y ⟨k, rfl⟩ hmem
      rcases hmem with ⟨t, ht⟩
      dsimp only at ht
      have h3 : ((3 : ℕ+) : ℤ) = 3 := rfl
      rw [h3] at ht
      omega)
  obtain ⟨A_q, hstrict, hinter⟩ := (Set.exists_strictAnti_iInter_eq_iff_infinite_compl A).mpr hinf
  exact ⟨hprime, hmax, A_q, hstrict, hinter,
    thm6_ambient_infinite hstrict.isAsympStrictAnti,
    thm6_iterAdd_ne_of_isMaximalSumsetNonbasis hmax hstrict.isAsympStrictAnti hinter⟩

end Papers.arxiv_2512_23574

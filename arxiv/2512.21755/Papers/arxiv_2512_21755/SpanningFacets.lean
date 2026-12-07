module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chandrakar, "On Shellability of
   3-Cut Complexes of Hexagonal Grid Graphs", arXiv:2512.21755 (v2),
   https://arxiv.org/abs/2512.21755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Papers.arxiv_2512_21755.CutComplexShelling

/-!
# Spanning Facets and Homotopy Type of $\Delta_3(H_{1 \times m \times n})$

This module characterizes the spanning facets of the shelling order `hexShellingOrder` on
$\Delta_3(H_{1 \times m \times n})$ (`arXiv:2512.21755v2`, $m, n \ge 1$) under standard Lean
axioms, counts them to obtain the closed-form sphere count
$$\psi_{m,n} = \binom{2m + 2n + 2mn - 1}{2} - (6mn + 2m + 2n - 4),$$
and deduces Theorem 1.2 / Theorem 4.1 via Kozlov's homotopy theorem: the geometric realization of
$\Delta_3(H_{1 \times m \times n})$ is homotopy equivalent to a wedge of $\psi_{m,n}$ spheres of
dimension $2m + 2n + 2mn - 4$.

## Main declarations

* `Papers.arxiv_2512_21755.not_isSpanningFacet_of_ge_firstBlock`,
  `Papers.arxiv_2512_21755.hexMaxVertex_notMem_of_isSpanningFacet`: Lemma 4.2 and the
  subsequent remark showing no relocated facet $T_i$ and no facet containing
  $z = 2m + 2n + 2mn$ is spanning.
* `Papers.arxiv_2512_21755.hexAllPairs`, `Papers.arxiv_2512_21755.hexNonSpanPairs`,
  `Papers.arxiv_2512_21755.card_hexNonSpanPairs`: structural decomposition and exact count
  $6mn + 2m + 2n - 4$ of non-spanning pairs in $[2m + 2n + 2mn - 1]$.
* `Papers.arxiv_2512_21755.hexPsi`,
  `Papers.arxiv_2512_21755.spanningFacetCount_hexShellingOrder`: Lemmas 4.3–4.4 and exact
  spanning-facet count $\psi_{m,n}$.
* `Papers.arxiv_2512_21755.hexThreeCutComplex_realizationHomotopyEquivSphereBouquet`:
  Theorem 1.2 / Theorem 4.1.
* `Papers.arxiv_2512_21755.printedItem8_pair_9_13_isSpanning_3_1`,
  `Papers.arxiv_2512_21755.trueTopRow_pair_9_12_not_isSpanning_3_1`,
  `Papers.arxiv_2512_21755.nonSpanPairs_card_1_1_ne_minus_six`: concrete counterexamples
  documenting the Section 4 source discrepancies.

## Source correspondence

* Section 4, Lemma 4.2 and the subsequent
  unnumbered Remark: `not_isSpanningFacet_of_ge_firstBlock`,
  `hexMaxVertex_notMem_of_isSpanningFacet`.
* Section 4, Lemma 4.3 and
  Lemma 4.4:
  `not_isSpanningFacet_of_mem_hexNonSpanPairs`,
  `exists_isSpanningFacet_of_mem_sdiff_hexNonSpanPairs`,
  `spanningFacetCount_hexShellingOrder`.
* Section 1 & Section 4, Theorem 1.2 / Theorem 4.1:
  `hexThreeCutComplex_realizationHomotopyEquivSphereBouquet`,
  `hNumber_top_hexThreeCutComplex`.

## Formalization Notes

* In Section 4 (`arXiv:2512.21755v2`, item 8 and Type 3(c)), for $m \ge 2$ the top-row indices
  $i \in [2n + 2mn + 1,\, m + 2n + 2mn - 1]$ have non-spanning pair $(i, i + m)$ rather than
  $(i, i + m + 1)$: at $i = m + 2n + 2mn - 1$, $i + m + 1 = z$, while for $(m, n) = (3, 1)$ at
  $i = 9$, the printed pair $(9, 13)$ yields a spanning facet
  (`printedItem8_pair_9_13_isSpanning_3_1`) whereas $(9, 12)$ is non-spanning
  (`trueTopRow_pair_9_12_not_isSpanning_3_1`).
* In Lemma 4.3, the total count of
  non-spanning pairs is printed as $6mn + 2m + 2n - 6$ instead of
  $(6m + 2)n + (2m - 4) = 6mn + 2m + 2n - 4$ (`card_hexNonSpanPairs`,
  `nonSpanPairs_card_1_1_ne_minus_six`); Theorem 1.2 / Theorem 4.1 already uses the right quantity
  $(6m + 2)n + (2m - 4)$.
-/

@[expose] public section

open scoped ContinuousMap
open PaperLib

namespace Papers.arxiv_2512_21755

/-! ### Section 1: Lemma 4.2 — Neither Relocated Facets nor Facets Containing $z$ Are Spanning -/

/-- None of the relocated facets $T_i$ placed in the tail block
`hexEta m n - hexBeta m n ≤ j.1` is a spanning facet of `hexShellingOrder m n hm hn`. -/
theorem not_isSpanningFacet_of_ge_firstBlock {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {j : Fin (hexEta m n)} (hj : hexEta m n - hexBeta m n ≤ j.1) :
    ¬ PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j := by
  intro hspan
  have hshell := isShellingOrder_hexShellingOrder hm hn
  rw [hshell.isSpanningFacet_iff_inter_eq_erase] at hspan
  let idx : Fin (hexBeta m n) := ⟨j.1 - (hexEta m n - hexBeta m n), by
    have := hexBeta_le_hexEta hm hn; have := j.2; omega⟩
  have hSj : hexShellingOrderComplements m n hm hn j = hexRelocatedCompl m n hm hn idx := by
    rw [hexShellingOrderComplements_def, dite_eq_right (by omega)]
  let c := hexRelocatedCenterEnum m n hm hn idx
  have hc_mem : c ∈ hexRelocatedCenters m n hm hn :=
    (hexRelocatedCenters m n hm hn).orderEmbOfFin_mem (card_hexRelocatedCenters hm hn) idx
  have hc1 : c ∈ hexV1 m n := (mem_hexRelocatedCenters_iff.mp hc_mem).1
  have hc_not_Sj : c ∉ hexShellingOrderComplements m n hm hn j := fun hcS ↦
    Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hc1
      (hexRelocatedCompl_subset_hexV2 idx (hSj ▸ hcS))
  have hc_Fj : c ∈ hexShellingOrder m n hm hn j := by
    rw [hexShellingOrder_def, Finset.mem_compl]; exact hc_not_Sj
  obtain ⟨r, _, hker⟩ := hspan c hc_Fj
  let Sr := hexShellingOrderComplements m n hm hn r
  have hSr_mem : Sr ∈ hexCutComplements m n := hexShellingOrderComplements_mem hm hn r
  obtain ⟨hSr3, hSr_np3⟩ := mem_hexCutComplements_iff.mp hSr_mem
  have hdiff_sub : Sr \ hexRelocatedCompl m n hm hn idx ⊆ {c} := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_r, hy_nT⟩
    have hy_nr : y ∉ hexShellingOrder m n hm hn r := by
      rw [hexShellingOrder_def, Finset.mem_compl, not_not]; exact hy_r
    have hy_Fj : y ∈ hexShellingOrder m n hm hn j := by
      rw [hexShellingOrder_def, Finset.mem_compl, hSj]; exact hy_nT
    have hy_ni : y ∉ hexShellingOrder m n hm hn r ∩ hexShellingOrder m n hm hn j :=
      fun h ↦ hy_nr (Finset.mem_inter.mp h).1
    rw [hker] at hy_ni
    rw [Finset.mem_singleton]
    by_contra hyc
    exact hy_ni (Finset.mem_erase.mpr ⟨hyc, hy_Fj⟩)
  have hc_in_Sr : c ∈ Sr := by
    by_contra hc_nSr
    have hsub : Sr ⊆ hexRelocatedCompl m n hm hn idx := by
      intro y hy; by_contra hy_nT
      have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hy_nT⟩)
      rw [Finset.mem_singleton] at this
      exact hc_nSr (this ▸ hy)
    have heq : Sr = hexRelocatedCompl m n hm hn idx :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [hSr3, (@card_hexRelocatedCompl m n hm hn idx).1])
    have heq_rj : r = j := hexShellingOrderComplements_injective hm hn (heq.trans hSj.symm)
    subst heq_rj
    have hc_in_inter : c ∈ hexShellingOrder m n hm hn r ∩ hexShellingOrder m n hm hn r :=
      Finset.mem_inter.mpr ⟨hc_Fj, hc_Fj⟩
    rw [hker] at hc_in_inter
    exact (Finset.mem_erase.mp hc_in_inter).1 rfl
  have hsub_ins : Sr ⊆ insert c (hexRelocatedCompl m n hm hn idx) := by
    intro y hy
    by_cases hyT : y ∈ hexRelocatedCompl m n hm hn idx
    · exact Finset.mem_insert_of_mem hyT
    · have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hyT⟩)
      rw [Finset.mem_singleton] at this
      exact this ▸ Finset.mem_insert_self _ _
  have hc_nT : c ∉ hexRelocatedCompl m n hm hn idx := hSj ▸ hc_not_Sj
  have hcard4 : (insert c (hexRelocatedCompl m n hm hn idx)).card = 4 := by
    rw [Finset.card_insert_of_notMem hc_nT, (@card_hexRelocatedCompl m n hm hn idx).1]
  have hssub : Sr ⊂ insert c (hexRelocatedCompl m n hm hn idx) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ins, fun h ↦ by rw [h, hcard4] at hSr3; omega⟩
  obtain ⟨alpha, ha_ins, ha_nSr⟩ := Finset.exists_of_ssubset hssub
  have ha_ne_c : alpha ≠ c := fun h ↦ ha_nSr (h ▸ hc_in_Sr)
  have ha_T : alpha ∈ hexRelocatedCompl m n hm hn idx :=
    (Finset.mem_insert.mp ha_ins).resolve_left ha_ne_c
  have hSr_eq : Sr = insert c ((hexRelocatedCompl m n hm hn idx).erase alpha) :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        rcases Finset.mem_insert.mp (hsub_ins hy) with rfl | hyT
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ha_nSr (h ▸ hy), hyT⟩))
      (by rw [Finset.card_insert_of_notMem (fun h ↦ hc_nT (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem ha_T, (@card_hexRelocatedCompl m n hm hn idx).1, hSr3])
  obtain ⟨u, w, huw, hT_er⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem ha_T, (@card_hexRelocatedCompl m n hm hn idx).1] :
      ((hexRelocatedCompl m n hm hn idx).erase alpha).card = 2)
  have hu_T : u ∈ hexRelocatedCompl m n hm hn idx :=
    Finset.mem_of_mem_erase (by rw [hT_er]; simp)
  have hw_T : w ∈ hexRelocatedCompl m n hm hn idx :=
    Finset.mem_of_mem_erase (by rw [hT_er]; simp)
  have hcu : (hexGridGraph m n).Adj c u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu_T
  have hcw : (hexGridGraph m n).Adj c w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw_T
  have hnot_uw : ¬ (hexGridGraph m n).Adj u w := fun hadj ↦
    isIndepSet_hexRelocatedCompl idx hu_T hw_T huw hadj
  rcases lt_or_gt_of_ne huw with hlt | hgt
  · have hset : Sr = {u, c, w} := by rw [hSr_eq, hT_er]; exact Finset.insert_comm c u {w}
    exact hSr_np3 (isHexInducedP3_iff_exists_endpoints.mpr
      ⟨u, c, w, hlt, hset, hcu.symm, hcw, hnot_uw⟩)
  · have hset : Sr = {w, c, u} := by
      rw [hSr_eq, hT_er, Finset.pair_comm u w]; exact Finset.insert_comm c w {u}
    exact hSr_np3 (isHexInducedP3_iff_exists_endpoints.mpr
      ⟨w, c, u, hgt, hset, hcw.symm, hcu, fun h ↦ hnot_uw h.symm⟩)

/-- No spanning facet of `hexShellingOrder m n hm hn` contains the maximum vertex
$z = 2m + 2n + 2mn$; equivalently, every spanning facet lies in the first block and contains $z$
in its complement. -/
theorem hexMaxVertex_notMem_of_isSpanningFacet {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {j : Fin (hexEta m n)}
    (hspan : PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j) :
    j.1 < hexEta m n - hexBeta m n ∧
      hexMaxVertex m n hm hn ∉ hexShellingOrder m n hm hn j := by
  have hj_lt : j.1 < hexEta m n - hexBeta m n := by
    by_contra hge
    exact not_isSpanningFacet_of_ge_firstBlock (not_lt.mp hge) hspan
  refine ⟨hj_lt, fun hz_Fj ↦ ?_⟩
  have hshell := isShellingOrder_hexShellingOrder hm hn
  rw [hshell.isSpanningFacet_iff_inter_eq_erase] at hspan
  obtain ⟨r, hr_lt, hker⟩ := hspan (hexMaxVertex m n hm hn) hz_Fj
  have hr_first : r.1 < hexEta m n - hexBeta m n := lt_trans hr_lt hj_lt
  have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
  let Sr := hexShellingOrderComplements m n hm hn r
  let Sj := hexShellingOrderComplements m n hm hn j
  have hSr3 : Sr.card = 3 :=
    (mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn r)).1
  have hSj3 : Sj.card = 3 :=
    (mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn j)).1
  have hz_nSj : hexMaxVertex m n hm hn ∉ Sj := by
    rw [hexShellingOrder_def, Finset.mem_compl] at hz_Fj; exact hz_Fj
  have hlex_rj : finsetLexLT Sr Sj := by
    change finsetLexLT (hexShellingOrderComplements m n hm hn r)
      (hexShellingOrderComplements m n hm hn j)
    simp only [hexShellingOrderComplements_def, dite_eq_left hr_first, dite_eq_left hj_lt]
    exact cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn)
      (Fin.mk_lt_mk.mpr hr_lt)
  have hdiff_sub : Sr \ Sj ⊆ {hexMaxVertex m n hm hn} := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_r, hy_nSj⟩
    have hy_nr : y ∉ hexShellingOrder m n hm hn r := by
      rw [hexShellingOrder_def, Finset.mem_compl, not_not]; exact hy_r
    have hy_Fj : y ∈ hexShellingOrder m n hm hn j := by
      rw [hexShellingOrder_def, Finset.mem_compl]; exact hy_nSj
    have hy_ni : y ∉ hexShellingOrder m n hm hn r ∩ hexShellingOrder m n hm hn j :=
      fun h ↦ hy_nr (Finset.mem_inter.mp h).1
    rw [hker] at hy_ni
    rw [Finset.mem_singleton]
    by_contra hyz
    exact hy_ni (Finset.mem_erase.mpr ⟨hyz, hy_Fj⟩)
  have hz_Sr : hexMaxVertex m n hm hn ∈ Sr := by
    by_contra hz_nSr
    have hsub : Sr ⊆ Sj := by
      intro y hy; by_contra hy_nSj
      have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hy_nSj⟩)
      rw [Finset.mem_singleton] at this
      exact hz_nSr (this ▸ hy)
    have heq : Sr = Sj := Finset.eq_of_subset_of_card_le hsub (by rw [hSr3, hSj3])
    exact hr_lt.ne (hexShellingOrderComplements_injective hm hn heq)
  have hsub_ins : Sr ⊆ insert (hexMaxVertex m n hm hn) Sj := by
    intro y hy
    by_cases hyj : y ∈ Sj
    · exact Finset.mem_insert_of_mem hyj
    · have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hyj⟩)
      rw [Finset.mem_singleton] at this
      exact this ▸ Finset.mem_insert_self _ _
  have hssub : Sr ⊂ insert (hexMaxVertex m n hm hn) Sj :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ins, fun h ↦ by
      rw [h, Finset.card_insert_of_notMem hz_nSj, hSj3] at hSr3; omega⟩
  obtain ⟨alpha, ha_ins, ha_nSr⟩ := Finset.exists_of_ssubset hssub
  have ha_ne_z : alpha ≠ hexMaxVertex m n hm hn := fun h ↦ ha_nSr (h ▸ hz_Sr)
  have ha_Sj : alpha ∈ Sj := (Finset.mem_insert.mp ha_ins).resolve_left ha_ne_z
  have hlt_az : alpha < hexMaxVertex m n hm hn :=
    lt_of_le_of_ne (val_le_hexVertexCount alpha) ha_ne_z
  have hlex_jr : finsetLexLT Sj Sr := by
    refine ⟨alpha, ha_Sj, ha_nSr, fun b hb_Sr hb_nSj ↦ ?_⟩
    have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hb_Sr, hb_nSj⟩)
    rw [Finset.mem_singleton] at this
    exact this ▸ hlt_az
  exact finsetLexLT_asymm hlex_rj hlex_jr

/-! ### Section 2: Exact Decomposition and Count of Non-Spanning Pairs -/

/-- All $2$-element subsets of $V(H_{1 \times m \times n}) \setminus \{z\}$, of cardinality
$\binom{2m + 2n + 2mn - 1}{2}$. -/
def hexAllPairs (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : Finset (Finset (HexVertex m n)) :=
  ((Finset.univ : Finset (HexVertex m n)).erase (hexMaxVertex m n hm hn)).powersetCard 2

/-- Cardinality of `hexAllPairs m n hm hn`. -/
@[simp, grind =]
theorem card_hexAllPairs {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexAllPairs m n hm hn).card = (hexVertexCount m n - 1).choose 2 := by
  rw [hexAllPairs, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_hexVertex]

/-- First family of non-spanning pairs: $2$-element subsets $\{x, y\} \subseteq V_1$ sharing a
common neighbor $w \in V_2$. -/
def hexNonSpanPairsV1 (m n : ℕ) : Finset (Finset (HexVertex m n)) :=
  (hexV2 m n).biUnion (fun w ↦ ((hexGridGraph m n).neighborFinset w).powersetCard 2)

/-- Second family of non-spanning pairs: $2$-element subsets $\{x, y\}$ with $x \in V_1$,
$y \in \mathcal{N}(x)$, and $y$ strictly smaller than the largest neighbor of $x$. -/
def hexNonSpanPairsCross (m n : ℕ) : Finset (Finset (HexVertex m n)) :=
  (hexV1 m n).biUnion (fun x ↦
    (((hexGridGraph m n).neighborFinset x).filter
      (fun y ↦ ∃ w ∈ (hexGridGraph m n).neighborFinset x, y < w)).image
      (fun y ↦ ({x, y} : Finset (HexVertex m n))))

/-- Third family of non-spanning pairs: for each $u \in V_1$ of degree $3$, the pair of the two
smallest vertices in $\mathcal{N}(u)$. -/
def hexNonSpanPairsV2 (m n : ℕ) : Finset (Finset (HexVertex m n)) :=
  ((hexV1 m n).filter (fun u ↦ (hexGridGraph m n).degree u = 3)).biUnion (fun u ↦
    (((hexGridGraph m n).neighborFinset u).powersetCard 2).filter
      (fun P ↦ ∀ x ∈ P, ∃ w ∈ (hexGridGraph m n).neighborFinset u, x < w))

/-- Complete set of non-spanning pairs in $[2m + 2n + 2mn - 1]$. -/
def hexNonSpanPairs (m n : ℕ) : Finset (Finset (HexVertex m n)) :=
  hexNonSpanPairsV1 m n ∪ hexNonSpanPairsCross m n ∪ hexNonSpanPairsV2 m n

private lemma mem_hexNonSpanPairsV1_subset_hexV1 {m n : ℕ} {P : Finset (HexVertex m n)}
    (hP : P ∈ hexNonSpanPairsV1 m n) :
    P.card = 2 ∧ P ⊆ hexV1 m n := by
  obtain ⟨w, hw2, hP2⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP2
  exact ⟨hcard, hsub.trans (neighborFinset_subset_hexV1 hw2)⟩

private lemma mem_hexNonSpanPairsCross_inter_card {m n : ℕ} {P : Finset (HexVertex m n)}
    (hP : P ∈ hexNonSpanPairsCross m n) :
    P.card = 2 ∧ (P ∩ hexV1 m n).card = 1 := by
  obtain ⟨x, hx1, hy_img⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨y, hy_filt, rfl⟩ := Finset.mem_image.mp hy_img
  have hy_N := (Finset.mem_filter.mp hy_filt).1
  have hy2 : y ∈ hexV2 m n := neighborFinset_subset_hexV2 hx1 hy_N
  have hy_not1 : y ∉ hexV1 m n :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) h hy2
  have hne : x ≠ y := fun h ↦ hy_not1 (h ▸ hx1)
  have hinter : ({x, y} : Finset (HexVertex m n)) ∩ hexV1 m n = {x} := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, hx1⟩⟩
    rintro ⟨rfl | rfl, hz⟩
    · rfl
    · exact False.elim (hy_not1 hz)
  exact ⟨Finset.card_pair hne, by rw [hinter, Finset.card_singleton]⟩

private lemma mem_hexNonSpanPairsV2_subset_hexV2 {m n : ℕ} {P : Finset (HexVertex m n)}
    (hP : P ∈ hexNonSpanPairsV2 m n) :
    P.card = 2 ∧ P ⊆ hexV2 m n := by
  obtain ⟨u, hu_f, hP_f⟩ := Finset.mem_biUnion.mp hP
  have hu1 := (Finset.mem_filter.mp hu_f).1
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP_f).1
  exact ⟨hcard, hsub.trans (neighborFinset_subset_hexV2 hu1)⟩

/-- Every pair in `hexNonSpanPairs m n` belongs to `hexAllPairs m n hm hn`. -/
theorem hexNonSpanPairs_subset_hexAllPairs {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    hexNonSpanPairs m n ⊆ hexAllPairs m n hm hn := by
  intro P hP
  rw [hexAllPairs, Finset.mem_powersetCard]
  have hz2 : hexMaxVertex m n hm hn ∈ hexV2 m n := hexMaxVertex_mem_hexV2 hm hn
  have hz_not1 : hexMaxVertex m n hm hn ∉ hexV1 m n :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) h hz2
  rcases Finset.mem_union.mp hP with hP12 | hP3
  · rcases Finset.mem_union.mp hP12 with hP1 | hP2
    · obtain ⟨hcard, hsub1⟩ := mem_hexNonSpanPairsV1_subset_hexV1 hP1
      refine ⟨fun v hv ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hz_not1 (heq ▸ hsub1 hv),
        Finset.mem_univ _⟩, hcard⟩
    · obtain ⟨x, hx1, hy_img⟩ := Finset.mem_biUnion.mp hP2
      obtain ⟨y, hy_filt, rfl⟩ := Finset.mem_image.mp hy_img
      rcases Finset.mem_filter.mp hy_filt with ⟨hy_N, w, _, hyw⟩
      have hy2 : y ∈ hexV2 m n := neighborFinset_subset_hexV2 hx1 hy_N
      have hxy : x ≠ y := fun h ↦
        Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1 (h ▸ hy2)
      have hy_ne_z : y ≠ hexMaxVertex m n hm hn := fun h ↦
        not_lt_of_ge (@le_hexMaxVertex m n hm hn w) (h ▸ hyw)
      refine ⟨fun v hv ↦ ?_, Finset.card_pair hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨fun h ↦ hz_not1 (h ▸ hx1), Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hy_ne_z, Finset.mem_univ _⟩
  · obtain ⟨u, _, hP_f⟩ := Finset.mem_biUnion.mp hP3
    rcases Finset.mem_filter.mp hP_f with ⟨hpow, hlt⟩
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hpow
    refine ⟨fun v hv ↦ ?_, hcard⟩
    obtain ⟨w, _, hvw⟩ := hlt v hv
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ not_lt_of_ge (@le_hexMaxVertex m n hm hn w) (h ▸ hvw), Finset.mem_univ _⟩

private lemma card_hexNonSpanPairsV1 {m n : ℕ} :
    (hexNonSpanPairsV1 m n).card =
      ∑ w ∈ hexV2 m n, ((hexGridGraph m n).degree w).choose 2 := by
  rw [hexNonSpanPairsV1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨hsub1, hcard⟩ := Finset.mem_powersetCard.mp hP1
    obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.mp hP2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hw1_in : w₁ ∈ (hexGridGraph m n).neighborFinset x ∩
        (hexGridGraph m n).neighborFinset y := Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
         ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub1 (by simp))).symm,
       (SimpleGraph.mem_neighborFinset _ _ _).mpr
         ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub1 (by simp))).symm⟩
    have hw2_in : w₂ ∈ (hexGridGraph m n).neighborFinset x ∩
        (hexGridGraph m n).neighborFinset y := Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
         ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub2 (by simp))).symm,
       (SimpleGraph.mem_neighborFinset _ _ _).mpr
         ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub2 (by simp))).symm⟩
    have hle := (Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨hw1_in, Finset.singleton_subset_iff.mpr hw2_in⟩)).trans (card_common_neighbors_le_one hxy)
    rw [Finset.card_pair hne] at hle
    omega

private lemma card_hexNonSpanPairsCross {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexNonSpanPairsCross m n).card =
      ∑ x ∈ hexV1 m n, ((hexGridGraph m n).degree x - 1) := by
  rw [hexNonSpanPairsCross, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x hx1 ↦ ?_
    let Nx := (hexGridGraph m n).neighborFinset x
    have hdeg_ge2 := two_le_degree_hexGridGraph hm hn x
    have hNx_ne : Nx.Nonempty := Finset.card_pos.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    let mx := Nx.max' hNx_ne
    have hfilt_eq : Nx.filter (fun y ↦ ∃ w ∈ Nx, y < w) = Nx.erase mx := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hy, w, hw, hyw⟩ ↦
        ⟨fun heq ↦ not_lt_of_ge (le_trans (Finset.le_max' Nx w hw) (le_of_eq heq.symm)) hyw,
        hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, mx, Finset.max'_mem Nx hNx_ne,
          lt_of_le_of_ne (Finset.le_max' Nx y hy) hne⟩⟩
    change ((Nx.filter (fun y ↦ ∃ w ∈ Nx, y < w)).image (fun y ↦ ({x, y} : Finset _))).card = _
    rw [hfilt_eq, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.max'_mem Nx hNx_ne),
      SimpleGraph.card_neighborFinset_eq_degree]
    intro y₁ hy₁ y₂ hy₂ heq
    have hy1_2 : y₁ ∈ hexV2 m n :=
      neighborFinset_subset_hexV2 hx1 (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy₁))
    have hne_xy1 : y₂ ≠ x := fun h ↦ Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1
      (neighborFinset_subset_hexV2 hx1 (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy₂)) |> (h ▸ ·))
    have hy2_mem : y₂ ∈ ({x, y₁} : Finset _) := by dsimp only at heq; rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy2_mem
    exact (hy2_mem.resolve_left hne_xy1).symm
  · intro x₁ hx1 x₂ hx2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨y₁, hy1_f, rfl⟩ := Finset.mem_image.mp hP1
    obtain ⟨y₂, hy2_f, heq⟩ := Finset.mem_image.mp hP2
    have hy1_2 : y₁ ∈ hexV2 m n :=
      neighborFinset_subset_hexV2 hx1 (Finset.mem_filter.mp hy1_f).1
    have hx2_in : x₂ ∈ ({x₁, y₁} : Finset _) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in
    rcases hx2_in with rfl | rfl
    · exact hne rfl
    · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx2 hy1_2

private lemma card_hexNonSpanPairsV2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexNonSpanPairsV2 m n).card =
      ∑ u ∈ hexV1 m n, ((hexGridGraph m n).degree u - 2) := by
  let S3 := (hexV1 m n).filter (fun u ↦ (hexGridGraph m n).degree u = 3)
  have hcard_one : ∀ u ∈ S3,
      ((((hexGridGraph m n).neighborFinset u).powersetCard 2).filter
        (fun P ↦ ∀ x ∈ P, ∃ w ∈ (hexGridGraph m n).neighborFinset u, x < w)).card = 1 := by
    intro u hu
    have hu_deg : (hexGridGraph m n).degree u = 3 := (Finset.mem_filter.mp hu).2
    let Nu := (hexGridGraph m n).neighborFinset u
    have hNu_card : Nu.card = 3 := by
      dsimp only [Nu]; rw [SimpleGraph.card_neighborFinset_eq_degree, hu_deg]
    have hNu_ne : Nu.Nonempty := Finset.card_pos.mp (by omega)
    let mu := Nu.max' hNu_ne
    have hset_eq : (Nu.powersetCard 2).filter (fun P ↦ ∀ x ∈ P, ∃ w ∈ Nu, x < w) =
        {Nu.erase mu} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hlt⟩
        have hmu_not : mu ∉ P := fun hm ↦ by
          obtain ⟨w, hw, hmw⟩ := hlt mu hm
          exact not_lt_of_ge (Finset.le_max' Nu w hw) hmw
        exact Finset.eq_of_subset_of_card_le
          (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hmu_not (h ▸ hx), hsub hx⟩)
          (by rw [Finset.card_erase_of_mem (Finset.max'_mem Nu hNu_ne), hNu_card, hcard])
      · rintro rfl
        refine ⟨⟨Finset.erase_subset _ _, ?_⟩, fun x hx ↦ ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.max'_mem Nu hNu_ne), hNu_card]
        · exact ⟨mu, Finset.max'_mem Nu hNu_ne,
            lt_of_le_of_ne (Finset.le_max' Nu x (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.mp hx).1⟩
    change ((Nu.powersetCard 2).filter (fun P ↦ ∀ x ∈ P, ∃ w ∈ Nu, x < w)).card = 1
    rw [hset_eq, Finset.card_singleton]
  rw [hexNonSpanPairsV2, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hcard_one, Finset.sum_const, smul_eq_mul, mul_one]
    have hsplit : ∑ u ∈ hexV1 m n, ((hexGridGraph m n).degree u - 2) = S3.card := by
      rw [← Finset.sum_filter_add_sum_filter_not (hexV1 m n)
        (fun u ↦ (hexGridGraph m n).degree u = 3)]
      have hs1 : ∑ u ∈ S3, ((hexGridGraph m n).degree u - 2) = S3.card := by
        rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
          Finset.sum_const, smul_eq_mul, Nat.mul_one]
      have hs0 : ∑ u ∈ (hexV1 m n).filter (fun u ↦ ¬ (hexGridGraph m n).degree u = 3),
          ((hexGridGraph m n).degree u - 2) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hd := degree_hexGridGraph_eq_two_or_three hm hn u
          have hn3 := (Finset.mem_filter.mp hu).2
          rcases hd with h2 | h3
          · rw [h2]; rfl
          · exact False.elim (hn3 h3)
      change (∑ u ∈ S3, ((hexGridGraph m n).degree u - 2)) + _ = S3.card
      rw [hs1, hs0, add_zero]
    exact hsplit.symm
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨hsub1, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP1).1
    obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP2).1
    have hsub_inter : P ⊆ (hexGridGraph m n).neighborFinset u₁ ∩
        (hexGridGraph m n).neighborFinset u₂ := Finset.subset_inter hsub1 hsub2
    have hle := (Finset.card_le_card hsub_inter).trans (card_common_neighbors_le_one hne)
    omega

/-- Exact count of `hexNonSpanPairs m n`: for $m, n \ge 1$, there are
$\delta_{m,n} = 6mn + 2m + 2n - 4$ non-spanning pairs in $[2m + 2n + 2mn - 1]$. -/
theorem card_hexNonSpanPairs {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexNonSpanPairs m n).card = hexDelta m n := by
  have hd12 : Disjoint (hexNonSpanPairsV1 m n) (hexNonSpanPairsCross m n) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨hc, hsub1⟩ := mem_hexNonSpanPairsV1_subset_hexV1 hP1
    obtain ⟨_, hinter⟩ := mem_hexNonSpanPairsCross_inter_card hP2
    rw [Finset.inter_eq_left.mpr hsub1, hc] at hinter
    omega
  have hd13 : Disjoint (hexNonSpanPairsV1 m n) (hexNonSpanPairsV2 m n) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP3
    obtain ⟨hc, hsub1⟩ := mem_hexNonSpanPairsV1_subset_hexV1 hP1
    obtain ⟨_, hsub2⟩ := mem_hexNonSpanPairsV2_subset_hexV2 hP3
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) (hsub1 hx) (hsub2 hx)
  have hd23 : Disjoint (hexNonSpanPairsCross m n) (hexNonSpanPairsV2 m n) := by
    rw [Finset.disjoint_left]
    intro P hP2 hP3
    obtain ⟨_, hinter⟩ := mem_hexNonSpanPairsCross_inter_card hP2
    obtain ⟨_, hsub2⟩ := mem_hexNonSpanPairsV2_subset_hexV2 hP3
    have hempty : P ∩ hexV1 m n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
        (Finset.mem_inter.mp hx).2 (hsub2 (Finset.mem_inter.mp hx).1)
    rw [hempty, Finset.card_empty] at hinter
    omega
  rw [hexNonSpanPairs, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, card_hexNonSpanPairsV1,
    card_hexNonSpanPairsCross hm hn, card_hexNonSpanPairsV2 hm hn, add_assoc,
    ← Finset.sum_add_distrib]
  have hsum_v1 : ∑ u ∈ hexV1 m n,
      (((hexGridGraph m n).degree u - 1) + ((hexGridGraph m n).degree u - 2)) =
      ∑ u ∈ hexV1 m n, ((hexGridGraph m n).degree u).choose 2 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rcases degree_hexGridGraph_eq_two_or_three hm hn u with h2 | h3
      · rw [h2]; rfl
      · rw [h3]; rfl
  rw [hsum_v1, add_comm, ← Finset.sum_union (disjoint_hexV1_hexV2 m n), hexV1_union_hexV2]
  have hp3 := card_inducedP3_hexGridGraph hm hn
  have hconv : ((Finset.univ.powersetCard 3).filter (IsHexInducedP3 m n)).card =
      ∑ v : HexVertex m n, ((hexGridGraph m n).degree v).choose 2 := by
    rw [← card_inducedP3_eq_sum_choose_two_degree (cliqueFree_three_hexGridGraph m n)]
    congr 1
  rw [← hconv, hp3]

/-! ### Section 3: Bijection Between Spanning Facets and Remaining Pairs (Lemmas 4.3–4.4) -/

/-- Every pair $P \in \mathrm{hexNonSpanPairs}\;m\;n$ fails to produce a spanning facet: if
$F_j^c = P \cup \{z\}$, then $F_j$ is not a spanning facet of `hexShellingOrder m n hm hn`. -/
theorem not_isSpanningFacet_of_mem_hexNonSpanPairs {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {P : Finset (HexVertex m n)} (hP : P ∈ hexNonSpanPairs m n)
    {j : Fin (hexEta m n)}
    (hj : hexShellingOrderComplements m n hm hn j = insert (hexMaxVertex m n hm hn) P) :
    ¬ PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j := by
  intro hspan
  let z := hexMaxVertex m n hm hn
  have hj_first := (hexMaxVertex_notMem_of_isSpanningFacet hspan).1
  have hshell := isShellingOrder_hexShellingOrder hm hn
  rw [hshell.isSpanningFacet_iff_inter_eq_erase] at hspan
  have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
  have hSj_mem := mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn j)
  have hSj3 : (insert z P).card = 3 := hj ▸ hSj_mem.1
  have hSj_np3 : ¬ IsHexInducedP3 m n (insert z P) := hj ▸ hSj_mem.2
  have hP_all := hexNonSpanPairs_subset_hexAllPairs hm hn hP
  obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP_all
  obtain ⟨x, y, hxy_ne, hP_eq⟩ := Finset.card_eq_two.mp hP_card
  have hx_lt_z : x < z := lt_of_le_of_ne (val_le_hexVertexCount x)
    (Finset.mem_erase.mp (hP_sub (hP_eq ▸ by simp))).1
  have hy_lt_z : y < z := lt_of_le_of_ne (val_le_hexVertexCount y)
    (Finset.mem_erase.mp (hP_sub (hP_eq ▸ by simp))).1
  have extract_swap : ∀ {lam : HexVertex m n}, lam ∉ insert z P →
      ∃ r : Fin (hexEta m n), r < j ∧ ∃ alpha ∈ insert z P,
        hexShellingOrderComplements m n hm hn r = insert lam ((insert z P).erase alpha) := by
    intro lam hlam_nS
    have hlam_Fj : lam ∈ hexShellingOrder m n hm hn j := by
      rw [hexShellingOrder_def, Finset.mem_compl, hj]; exact hlam_nS
    obtain ⟨r, hr_lt, hker⟩ := hspan lam hlam_Fj
    let Sr := hexShellingOrderComplements m n hm hn r
    have hSr3 : Sr.card = 3 :=
      (mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn r)).1
    have hdiff_sub : Sr \ insert z P ⊆ {lam} := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv_r, hv_nS⟩
      have hv_nr : v ∉ hexShellingOrder m n hm hn r := by
        rw [hexShellingOrder_def, Finset.mem_compl, not_not]; exact hv_r
      have hv_Fj : v ∈ hexShellingOrder m n hm hn j := by
        rw [hexShellingOrder_def, Finset.mem_compl, hj]; exact hv_nS
      have hv_ni : v ∉ hexShellingOrder m n hm hn r ∩ hexShellingOrder m n hm hn j :=
        fun h ↦ hv_nr (Finset.mem_inter.mp h).1
      rw [hker] at hv_ni
      rw [Finset.mem_singleton]
      by_contra hvl
      exact hv_ni (Finset.mem_erase.mpr ⟨hvl, hv_Fj⟩)
    have hlam_Sr : lam ∈ Sr := by
      by_contra hlam_nSr
      have hsub : Sr ⊆ insert z P := by
        intro v hv; by_contra hv_nS
        have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hv, hv_nS⟩)
        rw [Finset.mem_singleton] at this
        exact hlam_nSr (this ▸ hv)
      have heq : Sr = hexShellingOrderComplements m n hm hn j :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hSr3, hSj3])).trans hj.symm
      exact hr_lt.ne (hexShellingOrderComplements_injective hm hn heq)
    have hsub_ins : Sr ⊆ insert lam (insert z P) := by
      intro v hv
      by_cases hvS : v ∈ insert z P
      · exact Finset.mem_insert_of_mem hvS
      · have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
        rw [Finset.mem_singleton] at this
        exact this ▸ Finset.mem_insert_self _ _
    have hssub : Sr ⊂ insert lam (insert z P) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ins, fun h ↦ by
        rw [h, Finset.card_insert_of_notMem hlam_nS, hSj3] at hSr3; omega⟩
    obtain ⟨alpha, ha_ins, ha_nSr⟩ := Finset.exists_of_ssubset hssub
    have ha_ne_l : alpha ≠ lam := fun h ↦ ha_nSr (h ▸ hlam_Sr)
    have ha_S : alpha ∈ insert z P := (Finset.mem_insert.mp ha_ins).resolve_left ha_ne_l
    refine ⟨r, hr_lt, alpha, ha_S, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp (hsub_ins hv) with rfl | hvS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ha_nSr (h ▸ hv), hvS⟩)
    · rw [Finset.card_insert_of_notMem (fun h ↦ hlam_nS (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem ha_S, hSj3, hSr3]
  have reject_large_lam : ∀ {lam : HexVertex m n}, lam ∉ insert z P →
      (∀ v ∈ P, v < lam) →
      (IsHexInducedP3 m n (insert lam P) ∨ IsRelocatedCompl m n hm hn (insert lam P)) → False := by
    intro lam hlam_nS hgt hbad
    obtain ⟨r, hr_lt, alpha, ha_S, hSr_eq⟩ := extract_swap hlam_nS
    have hr_first : r.1 < hexEta m n - hexBeta m n := lt_trans hr_lt hj_first
    have hSr_mem := Finset.mem_filter.mp
      (cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
        (hk := card_hexFirstBlockComplements hm hn) ⟨r.1, hr_first⟩)
    have hSr_f : hexShellingOrderComplements m n hm hn r =
        cardThreeEnum (hexFirstBlockComplements m n hm hn)
          (hexEta m n - hexBeta m n) (card_hexFirstBlockComplements hm hn) ⟨r.1, hr_first⟩ := by
      rw [hexShellingOrderComplements_def, dite_eq_left hr_first, hexFirstBlockComplementsEnum_def]
    have hlex_rj : finsetLexLT (hexShellingOrderComplements m n hm hn r) (insert z P) := by
      rw [← hj]
      simp only [hexShellingOrderComplements_def, dite_eq_left hr_first, dite_eq_left hj_first]
      exact cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn)
        (Fin.mk_lt_mk.mpr hr_lt)
    rcases Finset.mem_insert.mp ha_S with rfl | ha_P
    · have her : (insert z P).erase z = P :=
        Finset.erase_insert (fun hzP ↦ (Finset.mem_erase.mp (hP_sub hzP)).1 rfl)
      rw [her] at hSr_eq
      rcases hbad with hp3 | hrel
      · exact (mem_hexCutComplements_iff.mp hSr_mem.1).2 (by rw [← hSr_f, hSr_eq]; exact hp3)
      · exact hSr_mem.2 (by rw [← hSr_f, hSr_eq]; exact hrel)
    · have hlt_al : alpha < lam := hgt alpha ha_P
      have ha_nSr : alpha ∉ insert lam ((insert z P).erase alpha) := by
        simp only [Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | ⟨hne, _⟩)
        · exact hlt_al.ne rfl
        · exact hne rfl
      have hlex_jr : finsetLexLT (insert z P) (hexShellingOrderComplements m n hm hn r) := by
        rw [hSr_eq]
        refine ⟨alpha, ha_S, ha_nSr, fun b hb_ins hb_nS ↦ ?_⟩
        rcases Finset.mem_insert.mp hb_ins with rfl | hb_er
        · exact hlt_al
        · exact False.elim (hb_nS (Finset.mem_of_mem_erase hb_er))
      exact finsetLexLT_asymm hlex_rj hlex_jr
  rcases Finset.mem_union.mp hP with hP12 | hP3
  · rcases Finset.mem_union.mp hP12 with hP1 | hP2
    · obtain ⟨w, hw2, hP2_w⟩ := Finset.mem_biUnion.mp hP1
      obtain ⟨hsub_w, _⟩ := Finset.mem_powersetCard.mp hP2_w
      have hx_N : x ∈ (hexGridGraph m n).neighborFinset w := hsub_w (hP_eq ▸ by simp)
      have hy_N : y ∈ (hexGridGraph m n).neighborFinset w := hsub_w (hP_eq ▸ by simp)
      have hx1 : x ∈ hexV1 m n := neighborFinset_subset_hexV1 hw2 hx_N
      have hy1 : y ∈ hexV1 m n := neighborFinset_subset_hexV1 hw2 hy_N
      have hx_adj_w : (hexGridGraph m n).Adj x w :=
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hx_N).symm
      have hy_adj_w : (hexGridGraph m n).Adj y w :=
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hy_N).symm
      have hnot_xy : ¬ (hexGridGraph m n).Adj x y := fun h ↦
        isIndepSet_hexV1 m n hx1 hy1 hxy_ne h
      have hp3_w : IsHexInducedP3 m n (insert w P) := by
        rw [hP_eq]
        rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
        · exact isHexInducedP3_iff_exists_endpoints.mpr
            ⟨x, w, y, hlt, Finset.insert_comm w x {y}, hx_adj_w, hy_adj_w.symm, hnot_xy⟩
        · exact isHexInducedP3_iff_exists_endpoints.mpr
            ⟨y, w, x, hgt, by rw [Finset.pair_comm x y]; exact Finset.insert_comm w y {x},
              hy_adj_w, hx_adj_w.symm, fun h ↦ hnot_xy h.symm⟩
      by_cases hwz : w = z
      · exact hSj_np3 (hwz ▸ hp3_w)
      · have hw_nS : w ∉ insert z P := by
          simp only [Finset.mem_insert]
          rintro (rfl | hwP)
          · exact hwz rfl
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
              ((mem_hexNonSpanPairsV1_subset_hexV1 hP1).2 hwP) hw2
        exact reject_large_lam hw_nS
          (fun v hv ↦ lt_of_mem_hexV1_of_mem_hexV2
            ((mem_hexNonSpanPairsV1_subset_hexV1 hP1).2 hv) hw2) (Or.inl hp3_w)
    · obtain ⟨x0, hx0_1, hy_img⟩ := Finset.mem_biUnion.mp hP2
      obtain ⟨y0, hy0_f, hP_xy0⟩ := Finset.mem_image.mp hy_img
      rcases Finset.mem_filter.mp hy0_f with ⟨hy0_N, w0, hw0_N, hy0_lt_w0⟩
      let Nx0 := (hexGridGraph m n).neighborFinset x0
      have hNx0_ne : Nx0.Nonempty := ⟨w0, hw0_N⟩
      let w := Nx0.max' hNx0_ne
      have hw_N : w ∈ Nx0 := Finset.max'_mem Nx0 hNx0_ne
      have hy0_lt_w : y0 < w := lt_of_lt_of_le hy0_lt_w0 (Finset.le_max' Nx0 w0 hw0_N)
      have hy0_2 : y0 ∈ hexV2 m n := neighborFinset_subset_hexV2 hx0_1 hy0_N
      have hw_2 : w ∈ hexV2 m n := neighborFinset_subset_hexV2 hx0_1 hw_N
      have hx0_lt_y0 : x0 < y0 := lt_of_mem_hexV1_of_mem_hexV2 hx0_1 hy0_2
      have hnot_y0w : ¬ (hexGridGraph m n).Adj y0 w := fun h ↦
        isIndepSet_hexV2 m n hy0_2 hw_2 hy0_lt_w.ne h
      have hp3_w : IsHexInducedP3 m n (insert w P) := by
        rw [← hP_xy0]
        exact isHexInducedP3_iff_exists_endpoints.mpr
          ⟨y0, x0, w, hy0_lt_w,
            by rw [Finset.insert_comm w x0 {y0}, Finset.pair_comm w y0,
                 Finset.insert_comm x0 y0 {w}],
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hy0_N).symm,
            (SimpleGraph.mem_neighborFinset _ _ _).mp hw_N, hnot_y0w⟩
      by_cases hwz : w = z
      · exact hSj_np3 (hwz ▸ hp3_w)
      · have hw_nS : w ∉ insert z P := by
          rw [← hP_xy0]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hw_eq | hw_eq | hw_eq)
          · exact hwz hw_eq
          · exact (hx0_lt_y0.trans hy0_lt_w).ne' hw_eq
          · exact hy0_lt_w.ne' hw_eq
        exact reject_large_lam hw_nS (by
          rw [← hP_xy0]; intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hx0_lt_y0.trans hy0_lt_w
          · exact hy0_lt_w) (Or.inl hp3_w)
  · obtain ⟨u, hu_f, hP_f⟩ := Finset.mem_biUnion.mp hP3
    rcases Finset.mem_filter.mp hu_f with ⟨hu1, hu_deg⟩
    rcases Finset.mem_filter.mp hP_f with ⟨hpow, hlt⟩
    obtain ⟨hsub_u, _⟩ := Finset.mem_powersetCard.mp hpow
    let Nu := (hexGridGraph m n).neighborFinset u
    have hNu_card : Nu.card = 3 := by
      dsimp only [Nu]; rw [SimpleGraph.card_neighborFinset_eq_degree, hu_deg]
    have hNu_ne : Nu.Nonempty := Finset.card_pos.mp (by omega)
    let w := Nu.max' hNu_ne
    have hw_Nu : w ∈ Nu := Finset.max'_mem Nu hNu_ne
    have hw_not_P : w ∉ P := fun hwP ↦ by
      obtain ⟨w', hw', hww'⟩ := hlt w hwP
      exact not_lt_of_ge (Finset.le_max' Nu w' hw') hww'
    have hNu_eq : Nu = insert w P := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hw_Nu, hsub_u⟩)
      (by rw [hNu_card, Finset.card_insert_of_notMem hw_not_P, hP_card])).symm
    by_cases hwz : w = z
    · have hu_nS : u ∉ insert z P := by
        rw [← hwz, ← hNu_eq]; exact SimpleGraph.notMem_neighborFinset_self _ u
      obtain ⟨r, _, alpha, ha_S, hSr_eq⟩ := extract_swap hu_nS
      have hSr_np3 : ¬ IsHexInducedP3 m n (hexShellingOrderComplements m n hm hn r) :=
        (mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn r)).2
      have hcard_er : ((insert z P).erase alpha).card = 2 := by
        rw [Finset.card_erase_of_mem ha_S, hSj3]
      obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hcard_er
      have ha_Nu : a ∈ Nu := by
        rw [hNu_eq, hwz]; exact Finset.mem_of_mem_erase (by rw [her_eq]; simp)
      have hb_Nu : b ∈ Nu := by
        rw [hNu_eq, hwz]; exact Finset.mem_of_mem_erase (by rw [her_eq]; simp)
      have hua : (hexGridGraph m n).Adj u a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha_Nu
      have hub : (hexGridGraph m n).Adj u b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb_Nu
      have hnot_ab : ¬ (hexGridGraph m n).Adj a b := fun hadj ↦
        isIndepSet_hexV2 m n (neighborFinset_subset_hexV2 hu1 ha_Nu)
          (neighborFinset_subset_hexV2 hu1 hb_Nu) hab hadj
      rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
      · exact hSr_np3 (isHexInducedP3_iff_exists_endpoints.mpr
          ⟨a, u, b, hlt_ab, by rw [hSr_eq, her_eq]; exact Finset.insert_comm u a {b},
            hua.symm, hub, hnot_ab⟩)
      · exact hSr_np3 (isHexInducedP3_iff_exists_endpoints.mpr
          ⟨b, u, a, hgt_ab,
            by rw [hSr_eq, her_eq, Finset.pair_comm a b]; exact Finset.insert_comm u b {a},
            hub.symm, hua, fun h ↦ hnot_ab h.symm⟩)
    · have hz_not_Nu : z ∉ Nu := fun hzN ↦
        hwz (le_antisymm (val_le_hexVertexCount w) (Finset.le_max' Nu z hzN))
      have hu_rel : u ∈ hexRelocatedCenters m n hm hn :=
        Finset.mem_filter.mpr ⟨hu1, hu_deg, hz_not_Nu⟩
      have hrel_w : IsRelocatedCompl m n hm hn (insert w P) := by
        rw [← hNu_eq]
        exact isRelocatedCompl_iff_exists_center.mpr ⟨u, hu_rel, rfl⟩
      have hw_nS : w ∉ insert z P := by
        simp only [Finset.mem_insert]
        rintro (hw_eq | hwP)
        · exact hwz hw_eq
        · exact hw_not_P hwP
      exact reject_large_lam hw_nS
        (fun v hv ↦ lt_of_le_of_ne (Finset.le_max' Nu v (hsub_u hv)) (fun h ↦ hw_not_P (h ▸ hv)))
        (Or.inr hrel_w)

/-- Every pair $P \in \mathrm{hexAllPairs}\;m\;n\;hm\;hn \setminus \mathrm{hexNonSpanPairs}\;m\;n$
yields a first-block cut complement $P \cup \{z\}$ whose corresponding facet in
`hexShellingOrder m n hm hn` is a spanning facet. -/
theorem exists_isSpanningFacet_of_mem_sdiff_hexNonSpanPairs {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {P : Finset (HexVertex m n)}
    (hP : P ∈ hexAllPairs m n hm hn \ hexNonSpanPairs m n) :
    insert (hexMaxVertex m n hm hn) P ∈ hexFirstBlockComplements m n hm hn ∧
      ∀ j : Fin (hexEta m n),
        hexShellingOrderComplements m n hm hn j = insert (hexMaxVertex m n hm hn) P →
        PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j := by
  let z := hexMaxVertex m n hm hn
  rcases Finset.mem_sdiff.mp hP with ⟨hP_all, hP_nnon⟩
  have hnot_V1 : P ∉ hexNonSpanPairsV1 m n :=
    fun h ↦ hP_nnon (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hnot_Cross : P ∉ hexNonSpanPairsCross m n :=
    fun h ↦ hP_nnon (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hnot_V2 : P ∉ hexNonSpanPairsV2 m n :=
    fun h ↦ hP_nnon (Finset.mem_union.mpr (Or.inr h))
  obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP_all
  have hz_not_P : z ∉ P := fun hzP ↦ (Finset.mem_erase.mp (hP_sub hzP)).1 rfl
  have hS3 : (insert z P).card = 3 := by rw [Finset.card_insert_of_notMem hz_not_P, hP_card]
  have hz2 : z ∈ hexV2 m n := hexMaxVertex_mem_hexV2 hm hn
  obtain ⟨x, y, hxy_ne, hP_eq⟩ := Finset.card_eq_two.mp hP_card
  wlog hxy_lt : x < y generalizing x y
  · exact this y x hxy_ne.symm (hP_eq.trans (Finset.pair_comm x y))
      (lt_of_le_of_ne (not_lt.mp hxy_lt) hxy_ne.symm)
  have hx_lt_z : x < z := lt_of_le_of_ne (val_le_hexVertexCount x)
    (Finset.mem_erase.mp (hP_sub (hP_eq ▸ by simp))).1
  have hy_lt_z : y < z := lt_of_le_of_ne (val_le_hexVertexCount y)
    (Finset.mem_erase.mp (hP_sub (hP_eq ▸ by simp))).1
  have hS_np3 : ¬ IsHexInducedP3 m n (insert z P) := by
    intro hp3
    rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, hab_lt, hseq, ham, hmb, _⟩
    rcases inducedP3_endpoints_bipartition hab_lt ham hmb with
        ⟨ha1, hb1, hm2, _, _⟩ | ⟨ha2, hb2, hm1, _, _⟩
    · have hm_z : mid = z := by
        have hm_in : mid ∈ insert z P := by rw [hseq]; simp
        have ha_in : a ∈ insert z P := by rw [hseq]; simp
        have hb_in : b ∈ insert z P := by rw [hseq]; simp
        rw [hP_eq] at hm_in ha_in hb_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in ha_in hb_in
        rcases hm_in with hmz | hmx | hmy
        · exact hmz
        · exfalso
          have hx2 : x ∈ hexV2 m n := hmx ▸ hm2
          have hy2 : y ∈ hexV2 m n := by
            rw [mem_hexV2_iff]; have := mem_hexV2_iff.mp hx2; have : x.1 < y.1 := hxy_lt; omega
          rcases ha_in with haz | hax | hay
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 (haz ▸ hz2)
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 (hax ▸ hx2)
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 (hay ▸ hy2)
        · exfalso
          have hy2 : y ∈ hexV2 m n := hmy ▸ hm2
          rcases ha_in with haz | hax | hay <;> rcases hb_in with hbz | hbx | hby <;>
            first | exact hab_lt.ne (haz.trans hbz.symm) | exact hab_lt.ne (hax.trans hbx.symm) |
              exact hab_lt.ne (hay.trans hby.symm) |
              exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 (haz ▸ hz2) |
              exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 (hay ▸ hy2) |
              exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb1 (hbz ▸ hz2) |
              exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb1 (hby ▸ hy2)
      have hP_sub_z : P ⊆ (hexGridGraph m n).neighborFinset z := by
        have hab_eq : P = {a, b} := by
          have h1 : insert z P = insert z {a, b} := by
            rw [hseq, ← hm_z, Finset.insert_comm mid a {b}]
          have hm_nab : z ∉ ({a, b} : Finset _) := by rw [← hm_z]; simp [ham.ne', hmb.ne]
          have her := congrArg (fun s : Finset (HexVertex m n) ↦ s.erase z) h1
          simpa [Finset.erase_insert hz_not_P, Finset.erase_insert hm_nab] using her
        rw [hab_eq]; intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_neighborFinset, ← hm_z]
        rcases hv with rfl | rfl
        · exact ham.symm
        · exact hmb
      exact hnot_V1 (Finset.mem_biUnion.mpr ⟨z, hz2, Finset.mem_powersetCard.mpr ⟨hP_sub_z,
        hP_card⟩⟩)
    · have hm_in : mid ∈ P := by
        have hm_S : mid ∈ insert z P := by rw [hseq]; simp
        exact (Finset.mem_insert.mp hm_S).resolve_left
          (fun h ↦ Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) (h ▸ hm1) hz2)
      have hm_adj_z : (hexGridGraph m n).Adj mid z := by
        have hz_S : z ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_S
        rcases hz_S with hza | hzm | hzb
        · exact hza ▸ ham.symm
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm1 (hzm ▸ hz2))
        · exact hzb ▸ hmb
      rw [hP_eq] at hm_in
      have hm_eq_x : mid = x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
        rcases hm_in with rfl | rfl
        · rfl
        · exfalso
          have hx1 : x ∈ hexV1 m n := by
            rw [mem_hexV1_iff]; have := mem_hexV1_iff.mp hm1; have : x.1 < mid.1 := hxy_lt; omega
          have hx_S : x ∈ ({a, mid, b} : Finset _) := by rw [← hseq, hP_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_S
          rcases hx_S with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1 ha2
          · exact hxy_lt.ne rfl
          · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1 hb2
      subst hm_eq_x
      have hy_ab : y ∈ ({a, b} : Finset _) := by
        have hy_S : y ∈ ({a, mid, b} : Finset _) := by rw [← hseq, hP_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_S
        rcases hy_S with rfl | rfl | rfl
        · simp
        · exact False.elim (hxy_lt.ne rfl)
        · simp
      have hm_adj_y : (hexGridGraph m n).Adj mid y := by
        rcases Finset.mem_insert.mp hy_ab with rfl | h
        · exact ham.symm
        · rw [Finset.mem_singleton.mp h]; exact hmb
      exact hnot_Cross (Finset.mem_biUnion.mpr ⟨mid, hm1, Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hm_adj_y,
          z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hm_adj_z, hy_lt_z⟩, hP_eq.symm⟩⟩)
  have hS_nrel : ¬ IsRelocatedCompl m n hm hn (insert z P) := fun ⟨i, hi⟩ ↦
    (@card_hexRelocatedCompl m n hm hn i).2 (hi ▸ Finset.mem_insert_self z P)
  have hS_first : insert z P ∈ hexFirstBlockComplements m n hm hn :=
    Finset.mem_filter.mpr ⟨mem_hexCutComplements_iff.mpr ⟨hS3, hS_np3⟩, hS_nrel⟩
  refine ⟨hS_first, fun j hj ↦ ?_⟩
  have hshell := isShellingOrder_hexShellingOrder hm hn
  rw [hshell.isSpanningFacet_iff_inter_eq_erase]
  have hj_first : j.1 < hexEta m n - hexBeta m n := by
    by_contra hge
    let idx : Fin (hexBeta m n) := ⟨j.1 - (hexEta m n - hexBeta m n), by
      have := hexBeta_le_hexEta hm hn; have := j.2; omega⟩
    have hSj : hexShellingOrderComplements m n hm hn j = hexRelocatedCompl m n hm hn idx := by
      rw [hexShellingOrderComplements_def, dite_eq_right hge]
    exact hS_nrel ⟨idx, hj.symm.trans hSj⟩
  have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
  intro lam hlam_Fj
  have hlam_nS : lam ∉ insert z P := by
    rw [hexShellingOrder_def, Finset.mem_compl, hj] at hlam_Fj; exact hlam_Fj
  have hlam_lt_z : lam < z := lt_of_le_of_ne (val_le_hexVertexCount lam)
    (fun h ↦ hlam_nS (h ▸ Finset.mem_insert_self z P))
  have mk_from_alpha : ∀ alpha ∈ insert z P, lam < alpha →
      ¬ IsHexInducedP3 m n (insert lam ((insert z P).erase alpha)) →
      ¬ IsRelocatedCompl m n hm hn (insert lam ((insert z P).erase alpha)) →
      ∃ r < j, hexShellingOrder m n hm hn r ∩ hexShellingOrder m n hm hn j =
        (hexShellingOrder m n hm hn j).erase lam := by
    intro alpha ha_S hlt_la hnp3 hnrel
    let Sr := insert lam ((insert z P).erase alpha)
    have hSr3 : Sr.card = 3 := by
      dsimp only [Sr]
      rw [Finset.card_insert_of_notMem (fun h ↦ hlam_nS (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha_S, hS3]
    have hSr_mem : Sr ∈ hexFirstBlockComplements m n hm hn :=
      Finset.mem_filter.mpr ⟨mem_hexCutComplements_iff.mpr ⟨hSr3, hnp3⟩, hnrel⟩
    obtain ⟨r0, hr0⟩ := exists_cardThreeEnum_eq (hk := card_hexFirstBlockComplements hm hn) hSr_mem
    let r : Fin (hexEta m n) := ⟨r0.1, lt_of_lt_of_le r0.2 (Nat.sub_le _ _)⟩
    have hr_comp : hexShellingOrderComplements m n hm hn r = Sr := by
      rw [hexShellingOrderComplements_def, dite_eq_left r0.2]; exact hr0
    have hr_lt_j : r < j := by
      change r0.1 < j.1
      have hlex : finsetLexLT (cardThreeEnum (hexFirstBlockComplements m n hm hn)
          (hexEta m n - hexBeta m n) (card_hexFirstBlockComplements hm hn) r0)
          (hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩) := by
        rw [hr0]
        have heq_j : hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩ = insert z P := by
          rw [← hj, hexShellingOrderComplements_def, dite_eq_left hj_first]
        rw [heq_j]
        refine ⟨lam, Finset.mem_insert_self _ _, hlam_nS, fun b hbS hb_not ↦ ?_⟩
        have hba : b = alpha := by
          by_contra hne
          exact hb_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hbS⟩))
        exact hba ▸ hlt_la
      exact Fin.mk_lt_mk.mp ((cardThreeEnum_lt_iff h3_first).mpr hlex)
    refine ⟨r, hr_lt_j, ?_⟩
    simp only [hexShellingOrder_def, hr_comp, hj]
    ext v
    simp only [Sr, Finset.mem_inter, Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.mem_erase.mpr ⟨fun hl ↦ h1 (hl ▸ Finset.mem_insert_self _ _),
        Finset.mem_compl.mpr h2⟩
    · intro hv
      rcases Finset.mem_erase.mp hv with ⟨hne, hv_c⟩
      have h2 : v ∉ insert z P := Finset.mem_compl.mp hv_c
      refine ⟨fun hSr ↦ ?_, h2⟩
      rcases Finset.mem_insert.mp hSr with rfl | h_er
      · exact hne rfl
      · exact h2 (Finset.mem_of_mem_erase h_er)
  have her_z : (insert z P).erase z = P := Finset.erase_insert hz_not_P
  have her_y : (insert z P).erase y = {z, x} := by
    rw [hP_eq]
    ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, hv | hv | hv⟩
      · exact Or.inl hv
      · exact Or.inr hv
      · exact (hne hv).elim
    · rintro (hv | hv)
      · exact ⟨hv ▸ hy_lt_z.ne', Or.inl hv⟩
      · exact ⟨hv ▸ hxy_lt.ne, Or.inr (Or.inl hv)⟩
  by_cases hadj_xy : (hexGridGraph m n).Adj x y
  · rcases adj_mem_hexV1_hexV2 hadj_xy with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
    · have hmax_y : ∀ w ∈ (hexGridGraph m n).neighborFinset x, w ≤ y := fun w hw ↦ by
        by_contra hgt
        exact hnot_Cross (Finset.mem_biUnion.mpr ⟨x, hx1, Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_xy,
            w, hw, not_le.mp hgt⟩, hP_eq.symm⟩⟩)
      have hnot_xz : ¬ (hexGridGraph m n).Adj x z := fun hxz ↦
        hy_lt_z.not_ge (hmax_y z ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxz))
      by_cases hadj_lam : (hexGridGraph m n).Adj x lam ∨ (hexGridGraph m n).Adj y lam
      · have hlam_lt_y : lam < y := by
          rcases hadj_lam with hxl | hyl
          · exact lt_of_le_of_ne
              (hmax_y lam ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxl))
              (fun h ↦ hlam_nS (by rw [h, hP_eq]; simp))
          · exact lt_of_mem_hexV1_of_mem_hexV2
              (neighborFinset_subset_hexV1 hy2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hyl)) hy2
        have hnp3_y : ¬ IsHexInducedP3 m n (insert lam ((insert z P).erase y)) := by
          rw [her_y]
          intro hp3
          rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, _, hseq, ham, hmb, _⟩
          rcases mem_hexV1_or_mem_hexV2 lam with hl1 | hl2
          · have hnot_xl : ¬ (hexGridGraph m n).Adj x lam := fun h ↦
              isIndepSet_hexV1 m n hx1 hl1 (fun heq ↦ hlam_nS (by rw [← heq, hP_eq]; simp)) h
            have hx_in : x ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            have hmid_in : mid ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmid_in
            rcases hx_in with rfl | rfl | rfl
            · rcases hmid_in with rfl | rfl | rfl
              · exact hnot_xl ham
              · exact hnot_xz ham
              · exact ham.ne rfl
            · have ha_in : a ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
              rcases ha_in with rfl | rfl | rfl
              · exact hnot_xl ham.symm
              · exact hnot_xz ham.symm
              · exact ham.ne rfl
            · rcases hmid_in with rfl | rfl | rfl
              · exact hnot_xl hmb.symm
              · exact hnot_xz hmb.symm
              · exact hmb.ne rfl
          · have hnot_lz : ¬ (hexGridGraph m n).Adj lam z := fun h ↦
              isIndepSet_hexV2 m n hl2 hz2 hlam_lt_z.ne h
            have hz_in : z ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
            have hmid_in : mid ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hmid_in
            rcases hz_in with hza | hzm | hzb
            · rw [← hza] at ham
              rcases hmid_in with hml | hmz | hmx
              · exact hnot_lz (hml ▸ ham).symm
              · exact ham.ne hmz.symm
              · exact hnot_xz (hmx ▸ ham).symm
            · have ha_in : a ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
              rw [← hzm] at ham
              rcases ha_in with hal | haz | hax
              · exact hnot_lz (hal ▸ ham)
              · exact ham.ne haz
              · exact hnot_xz (hax ▸ ham)
            · rw [← hzb] at hmb
              rcases hmid_in with hml | hmz | hmx
              · exact hnot_lz (hml ▸ hmb)
              · exact hmb.ne hmz
              · exact hnot_xz (hmx ▸ hmb)
        have hnrel_y : ¬ IsRelocatedCompl m n hm hn (insert lam ((insert z P).erase y)) := by
          rw [her_y]; rintro ⟨i, hi⟩
          exact (@card_hexRelocatedCompl m n hm hn i).2 (by rw [← hi]; simp [z])
        exact mk_from_alpha y (by rw [hP_eq]; simp) hlam_lt_y hnp3_y hnrel_y
      · push Not at hadj_lam
        have hnp3_z : ¬ IsHexInducedP3 m n (insert lam ((insert z P).erase z)) := by
          rw [her_z, hP_eq]
          intro hp3
          rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, _, hseq, ham, hmb, _⟩
          have hl_in : lam ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
          have hm_in : mid ∈ ({lam, x, y} : Finset _) := by rw [hseq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl_in hm_in
          rcases hl_in with rfl | rfl | rfl
          · rcases hm_in with rfl | rfl | rfl
            · exact ham.ne rfl
            · exact hadj_lam.1 ham.symm
            · exact hadj_lam.2 ham.symm
          · have ha_in : a ∈ ({lam, x, y} : Finset _) := by rw [hseq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
            rcases ha_in with rfl | rfl | rfl
            · exact ham.ne rfl
            · exact hadj_lam.1 ham
            · exact hadj_lam.2 ham
          · rcases hm_in with rfl | rfl | rfl
            · exact hmb.ne rfl
            · exact hadj_lam.1 hmb
            · exact hadj_lam.2 hmb
        have hnrel_z : ¬ IsRelocatedCompl m n hm hn (insert lam ((insert z P).erase z)) := by
          rw [her_z, hP_eq]; rintro ⟨i, hi⟩
          exact isIndepSet_hexRelocatedCompl i (by rw [← hi]; simp) (by rw [← hi]; simp)
            hxy_ne hadj_xy
        exact mk_from_alpha z (Finset.mem_insert_self z P) hlam_lt_z hnp3_z hnrel_z
    · exact False.elim (lt_asymm hxy_lt (lt_of_mem_hexV1_of_mem_hexV2 hy1 hx2))
  · by_cases hp3_lam : IsHexInducedP3 m n (insert lam P)
    · have hxy_v2 : x ∈ hexV2 m n ∧ y ∈ hexV2 m n ∧
          (hexGridGraph m n).Adj lam x ∧ (hexGridGraph m n).Adj lam y ∧ lam ∈ hexV1 m n := by
        rw [hP_eq] at hp3_lam
        rcases isHexInducedP3_iff_exists_endpoints.mp hp3_lam with
            ⟨a, mid, b, _, hseq, ham, hmb, _⟩
        have hm_lam : mid = lam := by
          have hm_in : mid ∈ ({lam, x, y} : Finset _) := by rw [hseq]; simp
          have ha_in : a ∈ ({lam, x, y} : Finset _) := by rw [hseq]; simp
          have hb_in : b ∈ ({lam, x, y} : Finset _) := by rw [hseq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in ha_in hb_in
          rcases hm_in with rfl | rfl | rfl
          · rfl
          · exfalso
            have hy_ab : y ∈ ({a, b} : Finset _) := by
              have : y ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · simp
              · exact False.elim (hxy_ne rfl)
              · simp
            rcases Finset.mem_insert.mp hy_ab with rfl | h
            · exact hadj_xy ham.symm
            · rw [Finset.mem_singleton.mp h] at hadj_xy; exact hadj_xy hmb
          · exfalso
            have hx_ab : x ∈ ({a, b} : Finset _) := by
              have : x ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · simp
              · exact False.elim (hxy_ne.symm rfl)
              · simp
            rcases Finset.mem_insert.mp hx_ab with rfl | h
            · exact hadj_xy ham
            · rw [Finset.mem_singleton.mp h] at hadj_xy; exact hadj_xy hmb.symm
        subst hm_lam
        have hx_ab : x ∈ ({a, b} : Finset _) := by
          have : x ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · simp
          · exact False.elim (hlam_nS (by rw [hP_eq]; simp))
          · simp
        have hy_ab : y ∈ ({a, b} : Finset _) := by
          have : y ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · simp
          · exact False.elim (hlam_nS (by rw [hP_eq]; simp))
          · simp
        have hlx : (hexGridGraph m n).Adj mid x := by
          rcases Finset.mem_insert.mp hx_ab with rfl | h
          · exact ham.symm
          · rw [Finset.mem_singleton.mp h]; exact hmb
        have hly : (hexGridGraph m n).Adj mid y := by
          rcases Finset.mem_insert.mp hy_ab with rfl | h
          · exact ham.symm
          · rw [Finset.mem_singleton.mp h]; exact hmb
        rcases mem_hexV1_or_mem_hexV2 mid with hl1 | hl2
        · exact ⟨neighborFinset_subset_hexV2 hl1 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hlx),
            neighborFinset_subset_hexV2 hl1 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hly),
            hlx, hly, hl1⟩
        · exfalso
          exact hnot_V1 (Finset.mem_biUnion.mpr ⟨mid, hl2, Finset.mem_powersetCard.mpr
            ⟨by rw [hP_eq]; intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rw [SimpleGraph.mem_neighborFinset]; rcases hv with rfl | rfl <;> assumption,
             hP_card⟩⟩)
      rcases hxy_v2 with ⟨hx2, hy2, hlx, hly, hl1⟩
      have hnot_lz : ¬ (hexGridGraph m n).Adj lam z := fun hlz ↦ by
        have hsub3 : ({x, y, z} : Finset _) ⊆ (hexGridGraph m n).neighborFinset lam := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rw [SimpleGraph.mem_neighborFinset]; rcases hv with rfl | rfl | rfl <;> assumption
        have h3c : ({x, y, z} : Finset _).card = 3 :=
          Finset.card_eq_three.mpr ⟨x, y, z, hxy_ne, hx_lt_z.ne, hy_lt_z.ne, rfl⟩
        have hdeg_le := degree_hexGridGraph_le_three lam
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_le
        have hN_eq : ({x, y, z} : Finset _) = (hexGridGraph m n).neighborFinset lam :=
          Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hdeg3 : (hexGridGraph m n).degree lam = 3 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hN_eq, h3c]
        exact hnot_V2 (Finset.mem_biUnion.mpr ⟨lam, Finset.mem_filter.mpr ⟨hl1, hdeg3⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
            rw [← hN_eq, hP_eq]; intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> simp, hP_card⟩,
            fun v hv ↦ ⟨z, by rw [← hN_eq]; simp, by
              rw [hP_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption⟩⟩⟩)
      have hnot_xz : ¬ (hexGridGraph m n).Adj x z := fun h ↦
        isIndepSet_hexV2 m n hx2 hz2 hx_lt_z.ne h
      have hnp3_y : ¬ IsHexInducedP3 m n (insert lam ((insert z P).erase y)) := by
        rw [her_y]
        intro hp3
        rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, _, hseq, ham, hmb, _⟩
        have hz_in : z ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
        have hm_in : mid ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hm_in
        rcases hz_in with hza | hzm | hzb
        · rw [← hza] at ham
          rcases hm_in with hml | hmz | hmx
          · exact hnot_lz (hml ▸ ham).symm
          · exact ham.ne hmz.symm
          · exact hnot_xz (hmx ▸ ham).symm
        · have ha_in : a ∈ ({lam, z, x} : Finset _) := by rw [hseq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rw [← hzm] at ham
          rcases ha_in with hal | haz | hax
          · exact hnot_lz (hal ▸ ham)
          · exact ham.ne haz
          · exact hnot_xz (hax ▸ ham)
        · rw [← hzb] at hmb
          rcases hm_in with hml | hmz | hmx
          · exact hnot_lz (hml ▸ hmb)
          · exact hmb.ne hmz
          · exact hnot_xz (hmx ▸ hmb)
      have hnrel_y : ¬ IsRelocatedCompl m n hm hn (insert lam ((insert z P).erase y)) := by
        rw [her_y]; rintro ⟨i, hi⟩
        exact (@card_hexRelocatedCompl m n hm hn i).2 (by rw [← hi]; simp [z])
      exact mk_from_alpha y (by rw [hP_eq]; simp) (lt_of_mem_hexV1_of_mem_hexV2 hl1 hy2)
        hnp3_y hnrel_y
    · by_cases hrel_lam : IsRelocatedCompl m n hm hn (insert lam P)
      · obtain ⟨i, hi⟩ := hrel_lam
        let c := hexRelocatedCenterEnum m n hm hn i
        have hc_mem : c ∈ hexRelocatedCenters m n hm hn :=
          (hexRelocatedCenters m n hm hn).orderEmbOfFin_mem (card_hexRelocatedCenters hm hn) i
        have hc1 : c ∈ hexV1 m n := (mem_hexRelocatedCenters_iff.mp hc_mem).1
        have hc_deg3 : (hexGridGraph m n).degree c = 3 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact (@card_hexRelocatedCompl m n hm hn i).1
        have hsub_v2 : insert lam P ⊆ hexV2 m n := hi ▸ hexRelocatedCompl_subset_hexV2 i
        have hl2 : lam ∈ hexV2 m n := hsub_v2 (by simp)
        have hx2 : x ∈ hexV2 m n := hsub_v2 (by rw [hP_eq]; simp)
        have hy2 : y ∈ hexV2 m n := hsub_v2 (by rw [hP_eq]; simp)
        have hlam_lt_y : lam < y := by
          by_contra hge
          have hy_lt_lam : y < lam := lt_of_le_of_ne (not_lt.mp hge)
            (fun h ↦ hlam_nS (by rw [← h, hP_eq]; simp))
          exact hnot_V2 (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc1, hc_deg3⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
              intro v hv; rw [← hexRelocatedCompl_def, ← hi]; exact Finset.mem_insert_of_mem hv,
              hP_card⟩, fun v hv ↦ ⟨lam, by rw [← hexRelocatedCompl_def, ← hi]; simp, by
                rw [hP_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact hxy_lt.trans hy_lt_lam
                · exact hy_lt_lam⟩⟩⟩)
        have hnp3_y : ¬ IsHexInducedP3 m n (insert lam ((insert z P).erase y)) := by
          rw [her_y]
          intro hp3
          rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, _, _, hseq, ham, _, _⟩
          have hsub : ({lam, z, x} : Finset _) ⊆ hexV2 m n := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
          exact isIndepSet_hexV2 m n (hsub (by rw [hseq]; simp)) (hsub (by rw [hseq]; simp))
            ham.ne ham
        have hnrel_y : ¬ IsRelocatedCompl m n hm hn (insert lam ((insert z P).erase y)) := by
          rw [her_y]; rintro ⟨i', hi'⟩
          exact (@card_hexRelocatedCompl m n hm hn i').2 (by rw [← hi']; simp [z])
        exact mk_from_alpha y (by rw [hP_eq]; simp) hlam_lt_y hnp3_y hnrel_y
      · exact mk_from_alpha z (Finset.mem_insert_self z P) hlam_lt_z
          (by rwa [her_z]) (by rwa [her_z])

/-! ### Section 4: Exact Count $\psi_{m,n}$ and Homotopy Type (Theorem 1.2 / Theorem 4.1) -/

/-- Closed-form number $\psi_{m,n} = \binom{2m + 2n + 2mn - 1}{2} - (6mn + 2m + 2n - 4)$ of
spanning facets of $\Delta_3(H_{1 \times m \times n})$ for $m, n \ge 1$. -/
def hexPsi (m n : ℕ) : ℕ :=
  (hexVertexCount m n - 1).choose 2 - hexDelta m n

/-- Explicit formula for `hexPsi`. -/
theorem hexPsi_def (m n : ℕ) :
    hexPsi m n = (hexVertexCount m n - 1).choose 2 - hexDelta m n :=
  rfl

/-- Exact integer identity matching the paper's expression
$\psi_{m,n} = \binom{2m + 2n + 2mn - 1}{2} - [(6m + 2)n + (2m - 4)]$ for $m, n \ge 1$. -/
theorem hexPsi_cast_int {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexPsi m n : ℤ) =
      (((hexVertexCount m n - 1).choose 2 : ℕ) : ℤ) -
        ((6 * (m : ℤ) + 2) * n + (2 * m - 4)) := by
  have hle : hexDelta m n ≤ (hexVertexCount m n - 1).choose 2 := by
    rw [← card_hexNonSpanPairs hm hn, ← card_hexAllPairs hm hn]
    exact Finset.card_le_card (hexNonSpanPairs_subset_hexAllPairs hm hn)
  rw [hexPsi_def, Nat.cast_sub hle, hexDelta_def]
  have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
  have h4le : 4 ≤ 6 * m * n + 2 * m + 2 * n := by
    rw [Nat.mul_assoc 6 m n]; omega
  rw [Nat.cast_sub h4le]
  push_cast
  ring

/-- The number of spanning facets of `hexShellingOrder m n hm hn` equals `hexPsi m n`. -/
theorem spanningFacetCount_hexShellingOrder {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PreAbstractSimplicialComplex.spanningFacetCount (hexShellingOrder m n hm hn) =
      hexPsi m n := by
  rw [PreAbstractSimplicialComplex.spanningFacetCount_def]
  let z := hexMaxVertex m n hm hn
  let goodPairs := hexAllPairs m n hm hn \ hexNonSpanPairs m n
  let toPair : Fin (hexEta m n) → Finset (HexVertex m n) :=
    fun j ↦ (hexShellingOrderComplements m n hm hn j).erase z
  have hbij : (PreAbstractSimplicialComplex.spanningFacets (hexShellingOrder m n hm hn)).image
      toPair = goodPairs := by
    ext P
    simp only [Finset.mem_image, PreAbstractSimplicialComplex.mem_spanningFacets_iff, goodPairs,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hspan, rfl⟩
      obtain ⟨_, hz_nFj⟩ := hexMaxVertex_notMem_of_isSpanningFacet hspan
      have hz_Sj : z ∈ hexShellingOrderComplements m n hm hn j := by
        rw [hexShellingOrder_def, Finset.mem_compl, not_not] at hz_nFj; exact hz_nFj
      have hSj3 : (hexShellingOrderComplements m n hm hn j).card = 3 :=
        (mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn j)).1
      have hins : insert z (toPair j) = hexShellingOrderComplements m n hm hn j :=
        Finset.insert_erase hz_Sj
      refine ⟨Finset.mem_powersetCard.mpr ⟨fun v hv ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ _⟩, ?_⟩, fun hnon ↦ ?_⟩
      · dsimp only [toPair]; rw [Finset.card_erase_of_mem hz_Sj, hSj3]
      · exact not_isSpanningFacet_of_mem_hexNonSpanPairs hnon hins.symm hspan
    · rintro ⟨hP_all, hP_nnon⟩
      have hP_sdiff : P ∈ goodPairs := Finset.mem_sdiff.mpr ⟨hP_all, hP_nnon⟩
      obtain ⟨hfirst, hspan_all⟩ := exists_isSpanningFacet_of_mem_sdiff_hexNonSpanPairs hP_sdiff
      obtain ⟨j, hj, _⟩ :=
        existsUnique_hexShellingOrderComplements_eq (Finset.mem_filter.mp hfirst).1
      have hz_not_P : z ∉ P := fun hzP ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP_all).1 hzP)).1 rfl
      refine ⟨j, hspan_all j hj, ?_⟩
      dsimp only [toPair]; rw [hj, Finset.erase_insert hz_not_P]
  have hinj : Set.InjOn toPair
      (PreAbstractSimplicialComplex.spanningFacets (hexShellingOrder m n hm hn) : Set _) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hz1 : z ∈ hexShellingOrderComplements m n hm hn j₁ := by
      have h := (hexMaxVertex_notMem_of_isSpanningFacet
        (PreAbstractSimplicialComplex.mem_spanningFacets_iff.mp (Finset.mem_coe.mp hj₁))).2
      rw [hexShellingOrder_def, Finset.mem_compl, not_not] at h; exact h
    have hz2_in : z ∈ hexShellingOrderComplements m n hm hn j₂ := by
      have h := (hexMaxVertex_notMem_of_isSpanningFacet
        (PreAbstractSimplicialComplex.mem_spanningFacets_iff.mp (Finset.mem_coe.mp hj₂))).2
      rw [hexShellingOrder_def, Finset.mem_compl, not_not] at h; exact h
    have hcomp_eq : hexShellingOrderComplements m n hm hn j₁ =
        hexShellingOrderComplements m n hm hn j₂ := by
      rw [← Finset.insert_erase hz1, ← Finset.insert_erase hz2_in]; exact congrArg (insert z) heq
    exact hexShellingOrderComplements_injective hm hn hcomp_eq
  rw [← Finset.card_image_of_injOn hinj, hbij,
    Finset.card_sdiff_of_subset (hexNonSpanPairs_subset_hexAllPairs hm hn),
    card_hexAllPairs hm hn, card_hexNonSpanPairs hm hn, hexPsi_def]

/-- For all $m, n \ge 1$, the geometric realization of $\Delta_3(H_{1 \times m \times n})$ is
homotopy
equivalent to the bouquet (wedge) of $\psi_{m,n}$ spheres of dimension $2m + 2n + 2mn - 4$. -/
noncomputable def hexThreeCutComplex_realizationHomotopyEquivSphereBouquet {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexThreeCutComplex m n hm hn).Realization ≃ₕ
      TopCat.sphereBouquet (hexPsi m n) (hexVertexCount m n - 4) :=
  (PaperLib.AbstractSimplicialComplex.realizationHomotopyEquivSphereBouquet
    (hexThreeCutComplex m n hm hn) (hexEta_pos hm hn)
    (isShellingOrder_hexShellingOrder hm hn)
    (toPreAbstractSimplicialComplex_hexThreeCutComplex_eq_ofFacets hm hn)).trans
    (TopCat.homeoOfIso (CategoryTheory.eqToIso
      (congrArg (fun k ↦ TopCat.sphereBouquet k (hexVertexCount m n - 4))
        (spanningFacetCount_hexShellingOrder hm hn)))).toHomotopyEquiv

/-- Top $h$-vector entry of $\Delta_3(H_{1 \times m \times n})$ equals $\psi_{m,n}$. -/
theorem hNumber_top_hexThreeCutComplex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexThreeCutComplex m n hm hn).toPreAbstractSimplicialComplex.hNumber
      (hexVertexCount m n - 3) (hexVertexCount m n - 3) = (hexPsi m n : ℤ) := by
  have h6 := six_le_hexVertexCount hm hn
  have hd : hexVertexCount m n - 3 = (hexVertexCount m n - 4) + 1 := by omega
  rw [hd, toPreAbstractSimplicialComplex_hexThreeCutComplex_eq_ofFacets hm hn,
    PaperLib.PreAbstractSimplicialComplex.IsShellingOrder.hNumber_top_eq_spanningFacetCount
      (hexEta_pos hm hn) (isShellingOrder_hexShellingOrder hm hn),
    spanningFacetCount_hexShellingOrder hm hn]

/-- Benchmark evaluation of $\psi_{1,1}$ for a single hexagon $H_{1 \times 1 \times 1}$:
$\Delta_3(H_{1 \times 1 \times 1}) = \Delta_3(C_6) \simeq \bigvee_{4} \mathbb{S}^2$. -/
theorem hexPsi_1_1 : hexPsi 1 1 = 4 := by
  decide

/-- Benchmark evaluation of $\psi_{4,6}$ for $H_{1 \times 4 \times 6}$ ($68$ vertices):
$\Delta_3(H_{1 \times 4 \times 6}) \simeq \bigvee_{2051} \mathbb{S}^{64}$. -/
theorem hexPsi_4_6 : hexPsi 4 6 = 2051 := by
  decide

/-! ### Section 5: Concrete Counterexamples for Section 4 Source Discrepancies -/

/-- Concrete evaluation at $(m, n) = (1, 1)$ showing that the number of non-spanning pairs is $6$
rather than $6(1)(1) + 2(1) + 2(1) - 6 = 4$. -/
theorem nonSpanPairs_card_1_1_ne_minus_six :
    (hexNonSpanPairs 1 1).card = 6 ∧ 6 * 1 * 1 + 2 * 1 + 2 * 1 - 6 = 4 ∧
      (hexNonSpanPairs 1 1).card ≠ 6 * 1 * 1 + 2 * 1 + 2 * 1 - 6 := by
  rw [card_hexNonSpanPairs le_rfl le_rfl, hexDelta_def]
  decide

/-- For $(m, n) = (3, 1)$ ($z = 14$), at $i = 9 \in [8, 10] \setminus \{8\}$ the pair
$(i, i + m + 1) = (9, 13)$ lies outside `hexNonSpanPairs 3 1` and yields a **spanning** facet in
`hexShellingOrder 3 1`. -/
theorem printedItem8_pair_9_13_isSpanning_3_1 :
    let v9 : HexVertex 3 1 := ⟨9, by decide⟩
    let v13 : HexVertex 3 1 := ⟨13, by decide⟩
    let P : Finset (HexVertex 3 1) := {v9, v13}
    P ∈ hexAllPairs 3 1 (by decide) le_rfl \ hexNonSpanPairs 3 1 ∧
      ∃ j : Fin (hexEta 3 1),
        hexShellingOrderComplements 3 1 (by decide) le_rfl j =
          insert (hexMaxVertex 3 1 (by decide) le_rfl) P ∧
        PreAbstractSimplicialComplex.IsSpanningFacet
          (hexShellingOrder 3 1 (by decide) le_rfl) j := by
  intro v9 v13 P
  have hv9_val : v9.1 = 9 := rfl
  have hv13_val : v13.1 = 13 := rfl
  have hv9_2 : v9 ∈ hexV2 3 1 := by decide
  have hv13_2 : v13 ∈ hexV2 3 1 := by decide
  have hP_sdiff : P ∈ hexAllPairs 3 1 (by decide) le_rfl \ hexNonSpanPairs 3 1 := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hexAllPairs, Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (by decide)⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
    · intro hnon
      rcases Finset.mem_union.mp hnon with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hv9_1 := (mem_hexNonSpanPairsV1_subset_hexV1 h1).2 (by simp [P] : v9 ∈ P)
          exact absurd hv9_1 (by decide)
        · obtain ⟨_, hinter⟩ := mem_hexNonSpanPairsCross_inter_card h2
          have hempty : P ∩ hexV1 3 1 = ∅ := by decide
          rw [hempty, Finset.card_empty] at hinter; omega
      · obtain ⟨u, hu_f, hP_f⟩ := Finset.mem_biUnion.mp h3
        rcases Finset.mem_filter.mp hP_f with ⟨hpow, hlt⟩
        obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hpow
        have hv9_N : v9 ∈ (hexGridGraph 3 1).neighborFinset u := hsub (by simp [P])
        have hv13_N : v13 ∈ (hexGridGraph 3 1).neighborFinset u := hsub (by simp [P])
        have hu1 := (Finset.mem_filter.mp hu_f).1
        have hadj9 := (adj_iff_hexDirAdj_of_mem hu1 hv9_2).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hv9_N)
        have hadj13 := (adj_iff_hexDirAdj_of_mem hu1 hv13_2).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hv13_N)
        have hu_eq5 : u.1 = 5 := by
          rcases hadj9 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
            rcases hadj13 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega
        obtain ⟨w, hw_N, h13_lt_w⟩ := hlt v13 (by simp [P])
        have hw2 := neighborFinset_subset_hexV2 hu1 hw_N
        have hadjw := (adj_iff_hexDirAdj_of_mem hu1 hw2).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hw_N)
        have hw_le : w.1 ≤ 13 := by
          rcases hadjw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨he4, _⟩
          · omega
          · omega
          · omega
          · exfalso; have := bounds_of_mem_hexE4Indices he4; omega
        have hlt_val : v13.1 < w.1 := h13_lt_w
        omega
  obtain ⟨hfirst, hspan_all⟩ := exists_isSpanningFacet_of_mem_sdiff_hexNonSpanPairs hP_sdiff
  obtain ⟨j, hj, _⟩ :=
    existsUnique_hexShellingOrderComplements_eq (Finset.mem_filter.mp hfirst).1
  exact ⟨hP_sdiff, j, hj, hspan_all j hj⟩

/-- Conversely, for $(m, n) = (3, 1)$ at $i = 9$, the true top-row pair $(i, i + m) = (9, 12)$
belongs to `hexNonSpanPairs 3 1` and realizes a facet in `hexShellingOrder 3 1` that is **not**
spanning. -/
theorem trueTopRow_pair_9_12_not_isSpanning_3_1 :
    let v9 : HexVertex 3 1 := ⟨9, by decide⟩
    let v12 : HexVertex 3 1 := ⟨12, by decide⟩
    let P : Finset (HexVertex 3 1) := {v9, v12}
    P ∈ hexNonSpanPairs 3 1 ∧
      (∃ j : Fin (hexEta 3 1),
        hexShellingOrderComplements 3 1 (by decide) le_rfl j =
          insert (hexMaxVertex 3 1 (by decide) le_rfl) P ∧
        ¬ PreAbstractSimplicialComplex.IsSpanningFacet
          (hexShellingOrder 3 1 (by decide) le_rfl) j) ∧
      ∀ j : Fin (hexEta 3 1),
        hexShellingOrderComplements 3 1 (by decide) le_rfl j =
          insert (hexMaxVertex 3 1 (by decide) le_rfl) P →
        ¬ PreAbstractSimplicialComplex.IsSpanningFacet
          (hexShellingOrder 3 1 (by decide) le_rfl) j := by
  intro v9 v12 P
  have hP_mem : P ∈ hexNonSpanPairs 3 1 := by
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ?_))
    let u5 : HexVertex 3 1 := ⟨5, by decide⟩
    let v13 : HexVertex 3 1 := ⟨13, by decide⟩
    have hu5_1 : u5 ∈ hexV1 3 1 := by decide
    have hu5_deg3 : (hexGridGraph 3 1).degree u5 = 3 := by
      rw [degree_eq_three_iff_of_mem_hexV1 le_rfl hu5_1]
      exact Or.inr ⟨by decide, by decide⟩
    have hv9_N : v9 ∈ (hexGridGraph 3 1).neighborFinset u5 := by
      rw [SimpleGraph.mem_neighborFinset, adj_iff_hexDirAdj_of_mem hu5_1 (by decide)]
      exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    have hv12_N : v12 ∈ (hexGridGraph 3 1).neighborFinset u5 := by
      rw [SimpleGraph.mem_neighborFinset, adj_iff_hexDirAdj_of_mem hu5_1 (by decide)]
      exact Or.inl ⟨by decide, rfl⟩
    have hv13_N : v13 ∈ (hexGridGraph 3 1).neighborFinset u5 := by
      rw [SimpleGraph.mem_neighborFinset, adj_iff_hexDirAdj_of_mem hu5_1 (by decide)]
      exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
    refine ⟨u5, Finset.mem_filter.mpr ⟨hu5_1, hu5_deg3⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (by decide)⟩, ?_⟩⟩
    · intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨v13, hv13_N, by decide⟩
  have hcut : insert (hexMaxVertex 3 1 (by decide) le_rfl) P ∈ hexCutComplements 3 1 := by
    refine mem_hexCutComplements_iff.mpr ⟨by decide, fun hp3 ↦ ?_⟩
    rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, _, _, hseq, ham, _, _⟩
    have hsub2 : insert (hexMaxVertex 3 1 (by decide) le_rfl) P ⊆ hexV2 3 1 := by decide
    exact isIndepSet_hexV2 3 1 (hsub2 (hseq ▸ by simp)) (hsub2 (hseq ▸ by simp)) ham.ne ham
  obtain ⟨j, hj, _⟩ := existsUnique_hexShellingOrderComplements_eq
    (hm := (by decide : 1 ≤ 3)) (hn := le_rfl) hcut
  exact ⟨hP_mem, ⟨j, hj, not_isSpanningFacet_of_mem_hexNonSpanPairs hP_mem hj⟩,
    fun j' hj' ↦ not_isSpanningFacet_of_mem_hexNonSpanPairs hP_mem hj'⟩

end Papers.arxiv_2512_21755

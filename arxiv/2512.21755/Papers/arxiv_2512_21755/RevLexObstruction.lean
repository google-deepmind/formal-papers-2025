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

public import Papers.arxiv_2512_21755.CutComplexOrder

/-!
# Reverse-Lexicographic Enumeration and Lemma 3.2

This module constructs the canonical reverse-lexicographic enumeration `hexRevLexFacets` of the
facets of $\Delta_3(H_{1 \times m \times n})$ (`arXiv:2512.21755v2`) via `cardThreeEnum` under
standard Lean axioms, and establishes Lemma 3.2: for every $i \in [\beta_{m,n}]$, keeping the
neighborhood facet $T_i$ at its original reverse-lexicographic position $t_i$ violates the
shelling condition `(*)` against an explicit earlier facet $F'_{i'} = (\{x_i, z - 1, z\})^c$;
consequently, whenever $\beta_{m,n} \ge 1$, the pure reverse-lexicographic facet order is not a
shelling order.

## Main declarations

* `Papers.arxiv_2512_21755.finsetCardLexLE`, `Papers.arxiv_2512_21755.cardThreeEnum`:
  reverse-lexicographic enumeration of equal-cardinality vertex subsets.
* `Papers.arxiv_2512_21755.hexRevLexComplements`,
  `Papers.arxiv_2512_21755.hexRevLexFacets`: pure reverse-lexicographic facet order.
* `Papers.arxiv_2512_21755.exists_lt_revLex_obstruction_of_eq_relocatedCompl`,
  `Papers.arxiv_2512_21755.not_isShellingOrder_revLex_of_one_le_hexBeta`: Lemma 3.2 and its
  global non-shellability corollary.

## Source correspondence

* Section 3.1–3.2, Lemma 3.2:
  `hexRevLexFacets`, `existsUnique_revLex_eq_relocatedCompl`,
  `exists_lt_revLex_obstruction_of_eq_relocatedCompl`,
  `not_isShellingOrder_revLex_of_one_le_hexBeta`.

## Formalization Notes

* In Lemma 3.2 (`arXiv:2512.21755v2`, Section 3.2), the proof prints "$T_i$ is the open
  neighborhood of a vertex $x_i$" in place of $T_i^c = \mathcal{N}(x_i)$, while the actual proof
  construction $F_{i'} := (\{x_i, z - 1, z\})^c$ uses $T_i^c = \mathcal{N}(x_i)$ and is verified
  in `exists_lt_revLex_obstruction_of_eq_relocatedCompl`.
-/

@[expose] public section

namespace Papers.arxiv_2512_21755

/-- Total order on finite sets extending `finsetLexLT` by cardinality, used with `Finset.sort`. -/
def finsetCardLexLE {α : Type*} [LinearOrder α] (S₁ S₂ : Finset α) : Prop :=
  S₁.card < S₂.card ∨ (S₁.card = S₂.card ∧ (finsetLexLT S₁ S₂ ∨ S₁ = S₂))

/-- Decidability of `finsetCardLexLE`. -/
instance instDecidableFinsetCardLexLE {α : Type*} [LinearOrder α] [DecidableEq α] :
    DecidableRel (finsetCardLexLE (α := α)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ < _ ∨ (_ = _ ∧ (finsetLexLT _ _ ∨ _ = _))))

/-- Transitivity of `finsetCardLexLE`. -/
instance instIsTransFinsetCardLexLE {α : Type*} [LinearOrder α] :
    IsTrans (Finset α) (finsetCardLexLE (α := α)) where
  trans S₁ S₂ S₃ h12 h23 := by
    rcases h12 with h12 | ⟨hc12, h12⟩
    · rcases h23 with h23 | ⟨hc23, _⟩
      · exact Or.inl (lt_trans h12 h23)
      · exact Or.inl (hc23 ▸ h12)
    · rcases h23 with h23 | ⟨hc23, h23⟩
      · exact Or.inl (hc12 ▸ h23)
      · refine Or.inr ⟨hc12.trans hc23, ?_⟩
        rcases h12 with h12 | rfl
        · rcases h23 with h23 | rfl
          · exact Or.inl (finsetLexLT_trans hc12 hc23 h12 h23)
          · exact Or.inl h12
        · exact h23

/-- Antisymmetry of `finsetCardLexLE`. -/
instance instAntisymmFinsetCardLexLE {α : Type*} [LinearOrder α] :
    Std.Antisymm (finsetCardLexLE (α := α)) where
  antisymm S₁ S₂ h12 h21 := by
    rcases h12 with h12 | ⟨hc12, h12⟩ <;> rcases h21 with h21 | ⟨hc21, h21⟩
    · exact False.elim (lt_asymm h12 h21)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · rcases h12 with h12 | rfl
      · rcases h21 with h21 | h21
        · exact False.elim (finsetLexLT_asymm h12 h21)
        · exact False.elim (finsetLexLT_irrefl _ (h21 ▸ h12))
      · rfl

/-- Totality of `finsetCardLexLE`. -/
instance instTotalFinsetCardLexLE {α : Type*} [LinearOrder α] :
    Std.Total (finsetCardLexLE (α := α)) where
  total S₁ S₂ := by
    rcases lt_trichotomy S₁.card S₂.card with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases finsetLexLT_trichotomous heq with h | rfl | h
      · exact Or.inl (Or.inr ⟨heq, Or.inl h⟩)
      · exact Or.inl (Or.inr ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inl h⟩)
    · exact Or.inr (Or.inl hgt)

/-- Order-preserving enumeration of any family of $3$-element vertex subsets by `finsetLexLT`. -/
def cardThreeEnum {m n : ℕ} (𝒜 : Finset (Finset (HexVertex m n)))
    (k : ℕ) (hk : 𝒜.card = k) (j : Fin k) : Finset (HexVertex m n) :=
  (𝒜.sort (finsetCardLexLE (α := HexVertex m n)))[j.1]'(by
    rw [Finset.length_sort, hk]; exact j.2)

/-- Every entry enumerated by `cardThreeEnum` belongs to the family `𝒜`. -/
lemma cardThreeEnum_mem {m n : ℕ} {𝒜 : Finset (Finset (HexVertex m n))}
    {k : ℕ} {hk : 𝒜.card = k} (j : Fin k) :
    cardThreeEnum 𝒜 k hk j ∈ 𝒜 := by
  rw [cardThreeEnum, ← Finset.mem_sort (finsetCardLexLE (α := HexVertex m n))]
  exact List.getElem_mem _

/-- Strict monotonicity of `cardThreeEnum` with respect to `finsetLexLT` on $3$-element families. -/
lemma cardThreeEnum_strictMono {m n : ℕ} {𝒜 : Finset (Finset (HexVertex m n))}
    (h3 : ∀ S ∈ 𝒜, S.card = 3) {k : ℕ} {hk : 𝒜.card = k} {i j : Fin k} (hij : i < j) :
    finsetLexLT (cardThreeEnum 𝒜 k hk i) (cardThreeEnum 𝒜 k hk j) := by
  have hpair := Finset.pairwise_sort 𝒜 (finsetCardLexLE (α := HexVertex m n))
  have hle : finsetCardLexLE (cardThreeEnum 𝒜 k hk i) (cardThreeEnum 𝒜 k hk j) :=
    List.pairwise_iff_getElem.mp hpair i.1 j.1 (by rw [Finset.length_sort, hk]; exact i.2)
      (by rw [Finset.length_sort, hk]; exact j.2) hij
  have hne : cardThreeEnum 𝒜 k hk i ≠ cardThreeEnum 𝒜 k hk j := by
    have hnodup := Finset.sort_nodup 𝒜 (finsetCardLexLE (α := HexVertex m n))
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.1, by rw [Finset.length_sort, hk]; exact i.2⟩)
      (a₂ := ⟨j.1, by rw [Finset.length_sort, hk]; exact j.2⟩) heq
    exact hij.ne (Fin.ext (by simpa using congrArg Fin.val hinj))
  have hc1 := h3 _ (cardThreeEnum_mem (hk := hk) i)
  have hc2 := h3 _ (cardThreeEnum_mem (hk := hk) j)
  rcases hle with hlt | ⟨_, hlex | heq⟩
  · exact False.elim (lt_irrefl 3 (hc1 ▸ hc2 ▸ hlt))
  · exact hlex
  · exact False.elim (hne heq)

/-- Order-embedding equivalence between index order and `finsetLexLT` under `cardThreeEnum`. -/
lemma cardThreeEnum_lt_iff {m n : ℕ} {𝒜 : Finset (Finset (HexVertex m n))}
    (h3 : ∀ S ∈ 𝒜, S.card = 3) {k : ℕ} {hk : 𝒜.card = k} {i j : Fin k} :
    i < j ↔ finsetLexLT (cardThreeEnum 𝒜 k hk i) (cardThreeEnum 𝒜 k hk j) := by
  constructor
  · exact cardThreeEnum_strictMono h3
  · intro hlex
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (finsetLexLT_irrefl _ hlex)
    · exact False.elim (finsetLexLT_asymm hlex (cardThreeEnum_strictMono h3 hgt))

/-- Every member of `𝒜` occurs at some index in `cardThreeEnum`. -/
lemma exists_cardThreeEnum_eq {m n : ℕ} {𝒜 : Finset (Finset (HexVertex m n))}
    {k : ℕ} {hk : 𝒜.card = k} {S : Finset (HexVertex m n)} (hS : S ∈ 𝒜) :
    ∃ j : Fin k, cardThreeEnum 𝒜 k hk j = S := by
  have hmem : S ∈ 𝒜.sort (finsetCardLexLE (α := HexVertex m n)) :=
    (Finset.mem_sort _).mpr hS
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨idx, by rw [Finset.length_sort, hk] at hidx; exact hidx⟩, hget⟩

/-- Pure reverse-lexicographic ordering of the complements $F'_j{}^c$ of
$\Delta_3(H_{1 \times m \times n})$. -/
def hexRevLexComplements (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fin (hexEta m n) → Finset (HexVertex m n) :=
  cardThreeEnum (hexCutComplements m n) (hexEta m n) (card_hexCutComplements hm hn)

/-- Pure reverse-lexicographic ordering $F'_0, \dots, F'_{\eta_{m,n}-1}$ of all facets of
$\Delta_3(H_{1 \times m \times n})$. -/
def hexRevLexFacets (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fin (hexEta m n) → Finset (HexVertex m n) :=
  fun j ↦ (hexRevLexComplements m n hm hn j)ᶜ

/-- Every relocated complement $T_i^c$ appears at a unique position $t_i$ in
`hexRevLexComplements`. -/
theorem existsUnique_revLex_eq_relocatedCompl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin (hexBeta m n)) :
    ∃! t : Fin (hexEta m n), hexRevLexComplements m n hm hn t = hexRelocatedCompl m n hm hn i := by
  have h3 : ∀ S ∈ hexCutComplements m n, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp hS).1
  obtain ⟨t, ht⟩ := exists_cardThreeEnum_eq (hk := card_hexCutComplements hm hn)
    (hexRelocatedCompl_mem_hexCutComplements i)
  refine ⟨t, ht, fun t' ht' ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exact False.elim (finsetLexLT_irrefl _ (ht' ▸ ht ▸ cardThreeEnum_strictMono h3 hlt))
  · rfl
  · exact False.elim (finsetLexLT_irrefl _ (ht' ▸ ht ▸ cardThreeEnum_strictMono h3 hgt))

/-- Explicit $3$-vertex cut complement $\{c_i, z - 1, z\}$ preceding $T_i^c$ in `finsetLexLT`. -/
private lemma revLex_obstruction_witness {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin (hexBeta m n)) :
    let c := hexRelocatedCenterEnum m n hm hn i
    let z := hexMaxVertex m n hm hn
    let zPred : HexVertex m n := mkHexVertex (hexVertexCount m n - 1)
      (by have := six_le_hexVertexCount hm hn; omega) (by omega)
    ({c, zPred, z} : Finset (HexVertex m n)) ∈ hexCutComplements m n ∧
      finsetLexLT ({c, zPred, z} : Finset (HexVertex m n))
        (hexRelocatedCompl m n hm hn i) := by
  intro c z zPred
  have hc_mem : c ∈ hexRelocatedCenters m n hm hn :=
    (hexRelocatedCenters m n hm hn).orderEmbOfFin_mem (card_hexRelocatedCenters hm hn) i
  have hc1 : c ∈ hexV1 m n := (mem_hexRelocatedCenters_iff.mp hc_mem).1
  have hV_half : 3 ≤ hexHalfCount m n := three_le_hexHalfCount hm hn
  have hZ : hexVertexCount m n = 2 * hexHalfCount m n := hexVertexCount_eq_two_mul_hexHalfCount m n
  have hc_lt_zPred : c < zPred := by
    change c.1 < hexVertexCount m n - 1
    have := mem_hexV1_iff.mp hc1
    omega
  have hzPred_lt_z : zPred < z := by
    change hexVertexCount m n - 1 < hexVertexCount m n
    have := six_le_hexVertexCount hm hn; omega
  have hzPred_v2 : zPred ∈ hexV2 m n := by
    rw [mem_hexV2_iff, val_mkHexVertex]; omega
  let S' : Finset (HexVertex m n) := {c, zPred, z}
  have hS'3 : S'.card = 3 := Finset.card_eq_three.mpr
    ⟨c, zPred, z, hc_lt_zPred.ne, (hc_lt_zPred.trans hzPred_lt_z).ne, hzPred_lt_z.ne, rfl⟩
  have hc_not_adj_z : ¬ (hexGridGraph m n).Adj c z := fun hadj ↦
    (@card_hexRelocatedCompl m n hm hn i).2 (by
      rw [hexRelocatedCompl_def]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
  have hzPred_not_adj_z : ¬ (hexGridGraph m n).Adj zPred z := fun hadj ↦
    isIndepSet_hexV2 m n hzPred_v2 (hexMaxVertex_mem_hexV2 hm hn) hzPred_lt_z.ne hadj
  have hS'_not_p3 : ¬ IsHexInducedP3 m n S' := by
    intro hp3
    rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, hab_lt, hseq, ham, hmb, _⟩
    have ha_mem : a ∈ S' := hseq ▸ by simp
    have hb_mem : b ∈ S' := hseq ▸ by simp
    have hmid_mem : mid ∈ S' := hseq ▸ by simp
    simp only [S', Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem hmid_mem
    rcases hmid_mem with hmc | hmzp | hmz
    · rw [hmc] at ham hmb
      have : a = z ∨ b = z := by
        rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hab_lt.ne rfl) |
                  exact False.elim (ham.ne rfl) | exact False.elim (hmb.ne' rfl)
      rcases this with rfl | rfl
      · exact hc_not_adj_z ham.symm
      · exact hc_not_adj_z hmb
    · rw [hmzp] at ham hmb
      rcases ha_mem with rfl | rfl | rfl
      · rcases hb_mem with rfl | rfl | rfl
        · exact hab_lt.ne rfl
        · exact hmb.ne' rfl
        · exact hzPred_not_adj_z hmb
      · exact ham.ne rfl
      · exact hzPred_not_adj_z ham.symm
    · rw [hmz] at ham hmb
      rcases ha_mem with rfl | rfl | rfl
      · exact hc_not_adj_z ham
      · exact hzPred_not_adj_z ham
      · exact False.elim (not_lt_of_ge (le_hexMaxVertex b) hab_lt)
  refine ⟨mem_hexCutComplements_iff.mpr ⟨hS'3, hS'_not_p3⟩, ?_⟩
  have hsub : hexRelocatedCompl m n hm hn i ⊆ hexV2 m n := hexRelocatedCompl_subset_hexV2 i
  refine ⟨c, by simp, fun hcT ↦ ?_, fun b hb _ ↦ ?_⟩
  · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hc1 (hsub hcT)
  · exact lt_of_mem_hexV1_of_mem_hexV2 hc1 (hsub hb)

/-- For every $i \in [\beta_{m,n}]$, at the unique position $t$ of $T_i$ in the pure
reverse-lexicographic facet order `hexRevLexFacets m n hm hn`, there exists $i' < t$ such that no
$r < t$ and $x \in F'_t \setminus F'_{i'}$ satisfy $F'_r \cap F'_t = F'_t \setminus \{x\}$. -/
theorem exists_lt_revLex_obstruction_of_eq_relocatedCompl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin (hexBeta m n)) {t : Fin (hexEta m n)}
    (ht : hexRevLexComplements m n hm hn t = hexRelocatedCompl m n hm hn i) :
    ∃ i' < t, ∀ r < t, ∀ x ∈ hexRevLexFacets m n hm hn t \ hexRevLexFacets m n hm hn i',
      hexRevLexFacets m n hm hn r ∩ hexRevLexFacets m n hm hn t ≠
        (hexRevLexFacets m n hm hn t).erase x := by
  have h3_cut : ∀ S ∈ hexCutComplements m n, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp hS).1
  let c := hexRelocatedCenterEnum m n hm hn i
  let z := hexMaxVertex m n hm hn
  let zPred : HexVertex m n := mkHexVertex (hexVertexCount m n - 1)
    (by have := six_le_hexVertexCount hm hn; omega) (by omega)
  let S' : Finset (HexVertex m n) := {c, zPred, z}
  obtain ⟨hS'_mem, hS'_lex⟩ := revLex_obstruction_witness hm hn i
  obtain ⟨i', hi'⟩ := exists_cardThreeEnum_eq (hk := card_hexCutComplements hm hn) hS'_mem
  have hi'_lt_t : i' < t := (cardThreeEnum_lt_iff h3_cut).mpr (by
    rw [hi']
    change finsetLexLT S' (hexRevLexComplements m n hm hn t)
    rw [ht]
    exact hS'_lex)
  change hexRevLexComplements m n hm hn i' = S' at hi'
  refine ⟨i', hi'_lt_t, fun r hr_lt x hx_diff hker ↦ ?_⟩
  have hcomp_eq : hexRevLexComplements m n hm hn t = (hexRevLexFacets m n hm hn t)ᶜ := by
    rw [hexRevLexFacets, compl_compl]
  have hcomp_r : hexRevLexComplements m n hm hn r = (hexRevLexFacets m n hm hn r)ᶜ := by
    rw [hexRevLexFacets, compl_compl]
  have hx_S' : x ∈ S' := by
    have hx2 : x ∉ hexRevLexFacets m n hm hn i' := (Finset.mem_sdiff.mp hx_diff).2
    dsimp only [hexRevLexFacets] at hx2
    rw [Finset.mem_compl, not_not, hi'] at hx2
    exact hx2
  have hx_not_T : x ∉ hexRelocatedCompl m n hm hn i := by
    rw [← ht, hcomp_eq, Finset.mem_compl, not_not]
    exact (Finset.mem_sdiff.mp hx_diff).1
  have hr_card : (hexRevLexComplements m n hm hn r).card = 3 :=
    h3_cut _ (cardThreeEnum_mem (hk := card_hexCutComplements hm hn) r)
  have hr_not_p3 : ¬ IsHexInducedP3 m n (hexRevLexComplements m n hm hn r) :=
    (mem_hexCutComplements_iff.mp (cardThreeEnum_mem (hk := card_hexCutComplements hm hn) r)).2
  have hdiff_sub : (hexRevLexComplements m n hm hn r) \ hexRelocatedCompl m n hm hn i ⊆ {x} := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_r, hy_not_T⟩
    rw [hcomp_r, Finset.mem_compl] at hy_r
    rw [← ht, hcomp_eq, Finset.mem_compl, not_not] at hy_not_T
    have hy_not_inter : y ∉ (hexRevLexFacets m n hm hn r) ∩ (hexRevLexFacets m n hm hn t) :=
      fun h ↦ hy_r (Finset.mem_inter.mp h).1
    rw [hker] at hy_not_inter
    rw [Finset.mem_singleton]
    by_contra hyx
    exact hy_not_inter (Finset.mem_erase.mpr ⟨hyx, hy_not_T⟩)
  have hx_in_r : x ∈ hexRevLexComplements m n hm hn r := by
    by_contra hx_nr
    have hsub_T : hexRevLexComplements m n hm hn r ⊆ hexRelocatedCompl m n hm hn i := by
      intro y hy; by_contra hy_nT
      have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hy_nT⟩)
      rw [Finset.mem_singleton] at this; exact hx_nr (this ▸ hy)
    have heq : hexRevLexComplements m n hm hn r = hexRelocatedCompl m n hm hn i :=
      Finset.eq_of_subset_of_card_le hsub_T
        (by rw [hr_card, (@card_hexRelocatedCompl m n hm hn i).1])
    have hlt := cardThreeEnum_strictMono (𝒜 := hexCutComplements m n) h3_cut
      (hk := card_hexCutComplements hm hn) hr_lt
    change finsetLexLT (hexRevLexComplements m n hm hn r) (hexRevLexComplements m n hm hn t) at hlt
    exact finsetLexLT_irrefl _ (heq.trans ht.symm ▸ hlt)
  have hsub_T_ins :
      hexRevLexComplements m n hm hn r ⊆ insert x (hexRelocatedCompl m n hm hn i) := fun y hy ↦ by
    by_cases hyT : y ∈ hexRelocatedCompl m n hm hn i
    · exact Finset.mem_insert_of_mem hyT
    · have := hdiff_sub (Finset.mem_sdiff.mpr ⟨hy, hyT⟩)
      rw [Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self _ _
  have hssub : (hexRevLexComplements m n hm hn r) ⊂ insert x (hexRelocatedCompl m n hm hn i) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub_T_ins, fun heq ↦ by
      rw [heq, Finset.card_insert_of_notMem hx_not_T,
        (@card_hexRelocatedCompl m n hm hn i).1] at hr_card; omega⟩
  obtain ⟨alpha, ha_ins, ha_nr⟩ := Finset.exists_of_ssubset hssub
  have ha_T : alpha ∈ hexRelocatedCompl m n hm hn i :=
    (Finset.mem_insert.mp ha_ins).resolve_left (fun h ↦ ha_nr (h ▸ hx_in_r))
  have hr_eq : hexRevLexComplements m n hm hn r =
      insert x ((hexRelocatedCompl m n hm hn i).erase alpha) :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        rcases Finset.mem_insert.mp (hsub_T_ins hy) with rfl | hyT
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ha_nr (h ▸ hy), hyT⟩))
      (by rw [Finset.card_insert_of_notMem (fun h ↦ hx_not_T (Finset.mem_erase.mp h).2),
            Finset.card_erase_of_mem ha_T, (@card_hexRelocatedCompl m n hm hn i).1, hr_card])
  simp only [S', Finset.mem_insert, Finset.mem_singleton] at hx_S'
  rcases hx_S' with rfl | rfl | rfl
  · obtain ⟨u, w, huw, hT_er⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem ha_T, (@card_hexRelocatedCompl m n hm hn i).1] :
        ((hexRelocatedCompl m n hm hn i).erase alpha).card = 2)
    have hu_T : u ∈ hexRelocatedCompl m n hm hn i := Finset.mem_of_mem_erase (by rw [hT_er]; simp)
    have hw_T : w ∈ hexRelocatedCompl m n hm hn i := Finset.mem_of_mem_erase (by rw [hT_er]; simp)
    have hcu : (hexGridGraph m n).Adj c u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu_T
    have hcw : (hexGridGraph m n).Adj c w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw_T
    have hnot_uw : ¬ (hexGridGraph m n).Adj u w := fun hadj ↦
      isIndepSet_hexRelocatedCompl i hu_T hw_T huw hadj
    rcases lt_or_gt_of_ne huw with hlt | hgt
    · exact hr_not_p3 (isHexInducedP3_iff_exists_endpoints.mpr
        ⟨u, c, w, hlt, by rw [hr_eq, hT_er]; exact Finset.insert_comm c u {w},
          hcu.symm, hcw, hnot_uw⟩)
    · exact hr_not_p3 (isHexInducedP3_iff_exists_endpoints.mpr
        ⟨w, c, u, hgt,
          by rw [hr_eq, hT_er, Finset.pair_comm u w]; exact Finset.insert_comm c w {u},
          hcw.symm, hcu, fun h ↦ hnot_uw h.symm⟩)
  · by_cases h_mem_eq : zPred = alpha
    · exact hx_not_T (h_mem_eq ▸ ha_T)
    · have hlt_alpha : alpha < zPred := by
        have hle_a : alpha.1 ≤ hexVertexCount m n := val_le_hexVertexCount alpha
        have hne_z : alpha ≠ z := fun h ↦ (@card_hexRelocatedCompl m n hm hn i).2
          (by rw [← show alpha = hexMaxVertex m n hm hn from h]; exact ha_T)
        have hne_val : alpha.1 ≠ hexVertexCount m n :=
          fun h ↦ hne_z (Subtype.ext (h.trans (val_hexMaxVertex hm hn).symm))
        have hne_zp : alpha.1 ≠ hexVertexCount m n - 1 :=
          fun h ↦ h_mem_eq (Subtype.ext h.symm)
        change alpha.1 < hexVertexCount m n - 1
        omega
      have hr_gt :
          finsetLexLT (hexRevLexComplements m n hm hn t) (hexRevLexComplements m n hm hn r) := by
        rw [ht, hr_eq]
        refine ⟨alpha, ha_T, ?_, fun b hb_ins hb_nT ↦ ?_⟩
        · intro hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact h_mem_eq h1.symm
          · exact (Finset.mem_erase.mp h2).1 rfl
        · rcases Finset.mem_insert.mp hb_ins with rfl | h2
          · exact hlt_alpha
          · exact False.elim (hb_nT (Finset.mem_of_mem_erase h2))
      exact finsetLexLT_asymm (cardThreeEnum_strictMono h3_cut hr_lt) hr_gt
  · have hlt_alpha : alpha < z := lt_of_le_of_ne (val_le_hexVertexCount alpha)
      (fun h ↦ (@card_hexRelocatedCompl m n hm hn i).2
        (by rw [← show alpha = hexMaxVertex m n hm hn from h]; exact ha_T))
    have hr_gt :
        finsetLexLT (hexRevLexComplements m n hm hn t) (hexRevLexComplements m n hm hn r) := by
      rw [ht, hr_eq]
      refine ⟨alpha, ha_T, ?_, fun b hb_ins hb_nT ↦ ?_⟩
      · intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hlt_alpha.ne h1
        · exact (Finset.mem_erase.mp h2).1 rfl
      · rcases Finset.mem_insert.mp hb_ins with rfl | h2
        · exact hlt_alpha
        · exact False.elim (hb_nT (Finset.mem_of_mem_erase h2))
    exact finsetLexLT_asymm (cardThreeEnum_strictMono h3_cut hr_lt) hr_gt

/-- Whenever $1 \le \beta_{m,n}$, the pure reverse-lexicographic facet order
`hexRevLexFacets m n hm hn` is not a shelling order. -/
theorem not_isShellingOrder_revLex_of_one_le_hexBeta {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hbeta : 1 ≤ hexBeta m n) :
    ¬ PreAbstractSimplicialComplex.IsShellingOrder (hexVertexCount m n - 4)
        (hexRevLexFacets m n hm hn) := by
  intro hshell
  let i0 : Fin (hexBeta m n) := ⟨0, hbeta⟩
  obtain ⟨t, ht, _⟩ := existsUnique_revLex_eq_relocatedCompl hm hn i0
  obtain ⟨i', hi'_lt, hobs⟩ := exists_lt_revLex_obstruction_of_eq_relocatedCompl hm hn i0 ht
  obtain ⟨r, hr_lt, x, hx_diff, hker⟩ :=
    (PaperLib.PreAbstractSimplicialComplex.isShellingOrder_iff_diff_singleton.mp hshell).2
      i' t hi'_lt
  exact hobs r hr_lt x hx_diff hker

end Papers.arxiv_2512_21755

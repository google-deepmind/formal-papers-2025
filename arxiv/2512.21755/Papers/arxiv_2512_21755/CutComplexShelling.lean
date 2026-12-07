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

public import Papers.arxiv_2512_21755.RevLexObstruction

/-!
# Shelling Order and Shellability of $\Delta_3(H_{1 \times m \times n})$

This module constructs the modified reverse-lexicographic facet order `hexShellingOrder` of
Definition 3.1 (`arXiv:2512.21755v2`)—placing all non-relocated facets in reverse-lexicographic
order followed by $T_1, \dots, T_{\beta_{m,n}}$—proves its piecewise index-shift correspondence
with the pure reverse-lexicographic order `hexRevLexFacets`, and proves Theorem 1.1 / Theorem 3.3
under standard Lean axioms: $\Delta_3(H_{1 \times m \times n})$ is shellable of dimension
$2m + 2n + 2mn - 4$ for all $m, n \ge 1$.

## Main declarations

* `Papers.arxiv_2512_21755.hexFirstBlockComplements`: non-relocated cut complements.
* `Papers.arxiv_2512_21755.hexShellingOrderComplements`,
  `Papers.arxiv_2512_21755.hexShellingOrder`: modified reverse-lexicographic shelling order.
* `Papers.arxiv_2512_21755.hexShellingOrder_eq_revLex_count`: exact index-shift correspondence
  with `hexRevLexFacets` (Definition 3.1).
* `Papers.arxiv_2512_21755.isShellingOrder_hexShellingOrder`,
  `Papers.arxiv_2512_21755.isShellable_hexThreeCutComplex`: Theorem 1.1 / Theorem 3.3.

## Source correspondence

* Section 3.2, Definition 3.1: `hexFirstBlockComplements`,
  `hexShellingOrder`, `hexShellingOrder_eq_revLex_count`, `hexShellingOrder_relocated_eq`.
* Section 1 & Section 3.3, Theorem 1.1 / Theorem 3.3:
  `isShellingOrder_hexShellingOrder`, `isShellable_hexThreeCutComplex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_21755

/-! ### Section 1: The Modified Reverse-Lexicographic Ordering (Definition 3.1) -/

/-- Set of non-relocated complements forming the first block $F_1^c, \dots, F_{\eta - \beta}^c$
of the modified reverse-lexicographic ordering. -/
def hexFirstBlockComplements (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Finset (Finset (HexVertex m n)) :=
  (hexCutComplements m n).filter (fun S ↦ ¬ IsRelocatedCompl m n hm hn S)

/-- The map $i \mapsto T_i^c$ is injective. -/
theorem hexRelocatedCompl_injective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Injective (hexRelocatedCompl m n hm hn) := by
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h := @hexRelocatedCompl_strictMono_finsetLexLT m n hm hn i₁ i₂ hlt
    rw [heq] at h
    exact False.elim (finsetLexLT_irrefl _ h)
  · rfl
  · have h := @hexRelocatedCompl_strictMono_finsetLexLT m n hm hn i₂ i₁ hgt
    rw [heq] at h
    exact False.elim (finsetLexLT_irrefl _ h)

/-- Every relocated complement lies in `hexCutComplements m n`, so $\beta_{m,n} \le \eta_{m,n}$.
-/
theorem hexBeta_le_hexEta {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : hexBeta m n ≤ hexEta m n := by
  let rel_set : Finset (Finset (HexVertex m n)) :=
    (Finset.univ : Finset (Fin (hexBeta m n))).image (hexRelocatedCompl m n hm hn)
  have hrel_sub : rel_set ⊆ hexCutComplements m n := fun S hS ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact hexRelocatedCompl_mem_hexCutComplements i
  have hrel_card : rel_set.card = hexBeta m n := by
    rw [Finset.card_image_of_injective _ (hexRelocatedCompl_injective hm hn), Finset.card_fin]
  rw [← hrel_card, ← card_hexCutComplements hm hn]
  exact Finset.card_le_card hrel_sub

/-- Cardinality of `hexFirstBlockComplements m n hm hn` equals $\eta_{m,n} - \beta_{m,n}$. -/
theorem card_hexFirstBlockComplements {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexFirstBlockComplements m n hm hn).card = hexEta m n - hexBeta m n := by
  let rel_set : Finset (Finset (HexVertex m n)) :=
    (Finset.univ : Finset (Fin (hexBeta m n))).image (hexRelocatedCompl m n hm hn)
  have hrel_sub : rel_set ⊆ hexCutComplements m n := fun S hS ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact hexRelocatedCompl_mem_hexCutComplements i
  have hrel_card : rel_set.card = hexBeta m n := by
    rw [Finset.card_image_of_injective _ (hexRelocatedCompl_injective hm hn), Finset.card_fin]
  have hfirst_eq : hexFirstBlockComplements m n hm hn = hexCutComplements m n \ rel_set := by
    ext S
    rw [hexFirstBlockComplements, Finset.mem_filter, Finset.mem_sdiff]
    simp only [rel_set, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hS, hnr⟩ ↦ ⟨hS, fun ⟨i, hi⟩ ↦ hnr ⟨i, hi.symm⟩⟩,
      fun ⟨hS, hnr⟩ ↦ ⟨hS, fun ⟨i, hi⟩ ↦ hnr ⟨i, hi.symm⟩⟩⟩
  rw [hfirst_eq, Finset.card_sdiff_of_subset hrel_sub, card_hexCutComplements hm hn, hrel_card]

/-- Reverse-lexicographic enumeration of the first-block complements
$F_1^c, \dots, F_{\eta - \beta}^c$. -/
def hexFirstBlockComplementsEnum (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fin (hexEta m n - hexBeta m n) → Finset (HexVertex m n) :=
  cardThreeEnum (hexFirstBlockComplements m n hm hn)
    (hexEta m n - hexBeta m n) (card_hexFirstBlockComplements hm hn)

/-- Complement sequence of the modified reverse-lexicographic shelling order: first
$F_1^c, \dots, F_{\eta - \beta}^c$ in `finsetLexLT`-increasing order, followed by
$T_1^c, \dots, T_{\beta}^c$. -/
def hexShellingOrderComplements (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin (hexEta m n)) : Finset (HexVertex m n) :=
  if hj : j.1 < hexEta m n - hexBeta m n then
    hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj⟩
  else
    hexRelocatedCompl m n hm hn ⟨j.1 - (hexEta m n - hexBeta m n), by
      have := hexBeta_le_hexEta hm hn; have := j.2; omega⟩

/-- Explicit shelling order $F_1, \dots, F_{\eta-\beta}, T_1, \dots, T_{\beta}$ on the facets of
$\Delta_3(H_{1 \times m \times n})$. -/
def hexShellingOrder (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin (hexEta m n)) : Finset (HexVertex m n) :=
  (hexShellingOrderComplements m n hm hn j)ᶜ

/-- Explicit formula for `hexFirstBlockComplementsEnum`. -/
theorem hexFirstBlockComplementsEnum_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    hexFirstBlockComplementsEnum m n hm hn =
      cardThreeEnum (hexFirstBlockComplements m n hm hn)
        (hexEta m n - hexBeta m n) (card_hexFirstBlockComplements hm hn) :=
  rfl

/-- Explicit formula for `hexShellingOrderComplements`. -/
theorem hexShellingOrderComplements_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin (hexEta m n)) :
    hexShellingOrderComplements m n hm hn j =
      if hj : j.1 < hexEta m n - hexBeta m n then
        hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj⟩
      else
        hexRelocatedCompl m n hm hn ⟨j.1 - (hexEta m n - hexBeta m n), by
          have := hexBeta_le_hexEta hm hn; have := j.2; omega⟩ :=
  rfl

/-- Explicit formula for `hexShellingOrder`. -/
theorem hexShellingOrder_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin (hexEta m n)) :
    hexShellingOrder m n hm hn j = (hexShellingOrderComplements m n hm hn j)ᶜ :=
  rfl

/-- Every complement in `hexShellingOrderComplements` lies in `hexCutComplements m n`. -/
theorem hexShellingOrderComplements_mem {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (j : Fin (hexEta m n)) :
    hexShellingOrderComplements m n hm hn j ∈ hexCutComplements m n := by
  dsimp only [hexShellingOrderComplements]
  split_ifs with hj
  · exact (Finset.mem_filter.mp
      (cardThreeEnum_mem (hk := card_hexFirstBlockComplements hm hn) ⟨j.1, hj⟩)).1
  · exact hexRelocatedCompl_mem_hexCutComplements _

/-- `hexShellingOrderComplements` is injective. -/
theorem hexShellingOrderComplements_injective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Injective (hexShellingOrderComplements m n hm hn) := by
  intro j₁ j₂ heq
  have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
  dsimp only [hexShellingOrderComplements] at heq
  split_ifs at heq with h1 h2 h2
  · change hexFirstBlockComplementsEnum m n hm hn ⟨j₁.1, h1⟩ =
      hexFirstBlockComplementsEnum m n hm hn ⟨j₂.1, h2⟩ at heq
    have hlex : j₁.1 = j₂.1 := by
      rcases lt_trichotomy (⟨j₁.1, h1⟩ : Fin _) ⟨j₂.1, h2⟩ with hlt | he | hgt
      · have h := cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn) hlt
        change finsetLexLT (hexFirstBlockComplementsEnum m n hm hn ⟨j₁.1, h1⟩)
          (hexFirstBlockComplementsEnum m n hm hn ⟨j₂.1, h2⟩) at h
        rw [heq] at h
        exact False.elim (finsetLexLT_irrefl _ h)
      · exact Fin.mk.inj he
      · have h := cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn) hgt
        change finsetLexLT (hexFirstBlockComplementsEnum m n hm hn ⟨j₂.1, h2⟩)
          (hexFirstBlockComplementsEnum m n hm hn ⟨j₁.1, h1⟩) at h
        rw [heq] at h
        exact False.elim (finsetLexLT_irrefl _ h)
    exact Fin.ext hlex
  · have hmem1 := Finset.mem_filter.mp
      (cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
        (hk := card_hexFirstBlockComplements hm hn) ⟨j₁.1, h1⟩)
    exact False.elim (hmem1.2 ⟨_, heq⟩)
  · have hmem2 := Finset.mem_filter.mp
      (cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
        (hk := card_hexFirstBlockComplements hm hn) ⟨j₂.1, h2⟩)
    exact False.elim (hmem2.2 ⟨_, heq.symm⟩)
  · have hidx := hexRelocatedCompl_injective hm hn heq
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Every `S ∈ hexCutComplements m n` appears uniquely in `hexShellingOrderComplements`. -/
theorem existsUnique_hexShellingOrderComplements_eq {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {S : Finset (HexVertex m n)} (hS : S ∈ hexCutComplements m n) :
    ∃! j : Fin (hexEta m n), hexShellingOrderComplements m n hm hn j = S := by
  have hfound : ∃ j : Fin (hexEta m n), hexShellingOrderComplements m n hm hn j = S := by
    by_cases hrel : IsRelocatedCompl m n hm hn S
    · obtain ⟨i, rfl⟩ := hrel
      refine ⟨⟨hexEta m n - hexBeta m n + i.1,
        by have := i.2; have := hexBeta_le_hexEta hm hn; omega⟩, ?_⟩
      dsimp only [hexShellingOrderComplements]
      rw [dite_eq_right (by omega)]
      congr 1; ext; dsimp only; omega
    · obtain ⟨j₀, hj₀⟩ := exists_cardThreeEnum_eq
        (hk := card_hexFirstBlockComplements hm hn) (Finset.mem_filter.mpr ⟨hS, hrel⟩)
      refine ⟨⟨j₀.1, by have := j₀.2; omega⟩, ?_⟩
      dsimp only [hexShellingOrderComplements]
      rw [dite_eq_left j₀.2]
      exact hj₀
  obtain ⟨j, hj⟩ := hfound
  exact ⟨j, hj, fun j' hj' ↦ hexShellingOrderComplements_injective hm hn (hj'.trans hj.symm)⟩

/-- In the tail block (`hexEta m n - hexBeta m n ≤ j`), `hexShellingOrder` places the relocated
facets $T_i$ in increasing order. -/
theorem hexShellingOrder_relocated_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin (hexBeta m n)) :
    hexShellingOrder m n hm hn ⟨hexEta m n - hexBeta m n + i.1,
      by have := i.2; have := hexBeta_le_hexEta hm hn; omega⟩ =
      hexRelocatedFacet m n hm hn i := by
  dsimp only [hexShellingOrder, hexShellingOrderComplements]
  rw [hexRelocatedFacet_def, dite_eq_right (by omega)]
  congr 2; ext; dsimp only; omega

/-- Relative-order preservation on the first block: for every non-relocated facet $F_a = F'_{p}$,
$F_b = F'_{q}$ in the first block, $a < b \iff p < q$, and the number of non-relocated facets
preceding $F'_p$ in `hexRevLexFacets` equals the new index $a$. -/
theorem hexShellingOrder_eq_revLex_count {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {j : Fin (hexEta m n)} (hj : j.1 < hexEta m n - hexBeta m n) :
    ∃ p : Fin (hexEta m n), hexShellingOrder m n hm hn j = hexRevLexFacets m n hm hn p ∧
      j.1 = ((Finset.univ.filter (fun q : Fin (hexEta m n) ↦
        q < p ∧ ¬ IsRelocatedCompl m n hm hn (hexRevLexComplements m n hm hn q))).card) := by
  have hmem := cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
    (hk := card_hexFirstBlockComplements hm hn) ⟨j.1, hj⟩
  have hcut : hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj⟩ ∈ hexCutComplements m n :=
    (Finset.mem_filter.mp hmem).1
  obtain ⟨p, hp⟩ := exists_cardThreeEnum_eq (hk := card_hexCutComplements hm hn) hcut
  change hexRevLexComplements m n hm hn p = _ at hp
  refine ⟨p, ?_, ?_⟩
  · change (hexShellingOrderComplements m n hm hn j)ᶜ = (hexRevLexComplements m n hm hn p)ᶜ
    dsimp only [hexShellingOrderComplements]
    rw [dite_eq_left hj, hp]
  · have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
      fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
    have h3_cut : ∀ S ∈ hexCutComplements m n, S.card = 3 :=
      fun _ hS ↦ (mem_hexCutComplements_iff.mp hS).1
    let g : Fin j.1 → Fin (hexEta m n) := fun a ↦
      (exists_cardThreeEnum_eq (hk := card_hexCutComplements hm hn)
        (Finset.mem_filter.mp (cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
          (hk := card_hexFirstBlockComplements hm hn) ⟨a.1, lt_trans a.2 hj⟩)).1).choose
    have hg_eq : ∀ a : Fin j.1, hexRevLexComplements m n hm hn (g a) =
        hexFirstBlockComplementsEnum m n hm hn ⟨a.1, lt_trans a.2 hj⟩ := fun a ↦
      (exists_cardThreeEnum_eq (hk := card_hexCutComplements hm hn)
        (Finset.mem_filter.mp (cardThreeEnum_mem (𝒜 := hexFirstBlockComplements m n hm hn)
          (hk := card_hexFirstBlockComplements hm hn) ⟨a.1, lt_trans a.2 hj⟩)).1).choose_spec
    have heq_set : Finset.univ.filter (fun q : Fin (hexEta m n) ↦
        q < p ∧ ¬ IsRelocatedCompl m n hm hn (hexRevLexComplements m n hm hn q)) =
        Finset.univ.image g := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hqp, hnq⟩
        have hq_mem : hexRevLexComplements m n hm hn q ∈ hexFirstBlockComplements m n hm hn :=
          Finset.mem_filter.mpr
            ⟨cardThreeEnum_mem (𝒜 := hexCutComplements m n) (hk := card_hexCutComplements hm hn) q,
              hnq⟩
        obtain ⟨a₀, ha₀⟩ := exists_cardThreeEnum_eq
          (hk := card_hexFirstBlockComplements hm hn) hq_mem
        have ha_lt : a₀.1 < j.1 := by
          have hlex : finsetLexLT (hexRevLexComplements m n hm hn q)
              (hexRevLexComplements m n hm hn p) :=
            cardThreeEnum_strictMono h3_cut (hk := card_hexCutComplements hm hn) hqp
          change finsetLexLT (hexRevLexComplements m n hm hn q)
            (hexRevLexComplements m n hm hn p) at hlex
          rw [hp] at hlex
          have hq' : hexRevLexComplements m n hm hn q =
              hexFirstBlockComplementsEnum m n hm hn a₀ := ha₀.symm
          rw [hq'] at hlex
          exact Fin.mk_lt_mk.mp ((cardThreeEnum_lt_iff h3_first).mpr hlex)
        refine ⟨⟨a₀.1, ha_lt⟩, ?_⟩
        have heq_c : hexRevLexComplements m n hm hn (g ⟨a₀.1, ha_lt⟩) =
            hexRevLexComplements m n hm hn q := (hg_eq ⟨a₀.1, ha_lt⟩).trans ha₀
        rcases lt_trichotomy (g ⟨a₀.1, ha_lt⟩) q with h1 | h2 | h3
        · have h := cardThreeEnum_strictMono h3_cut (hk := card_hexCutComplements hm hn) h1
          change finsetLexLT (hexRevLexComplements m n hm hn (g ⟨a₀.1, ha_lt⟩))
            (hexRevLexComplements m n hm hn q) at h
          rw [heq_c] at h; exact False.elim (finsetLexLT_irrefl _ h)
        · exact h2
        · have h := cardThreeEnum_strictMono h3_cut (hk := card_hexCutComplements hm hn) h3
          change finsetLexLT (hexRevLexComplements m n hm hn q)
            (hexRevLexComplements m n hm hn (g ⟨a₀.1, ha_lt⟩)) at h
          rw [heq_c] at h; exact False.elim (finsetLexLT_irrefl _ h)
      · rintro ⟨a, rfl⟩
        refine ⟨?_, ?_⟩
        · have hlex := cardThreeEnum_strictMono h3_first
            (hk := card_hexFirstBlockComplements hm hn)
            (i := ⟨a.1, lt_trans a.2 hj⟩) (j := ⟨j.1, hj⟩) (Fin.mk_lt_mk.mpr a.2)
          change finsetLexLT (hexFirstBlockComplementsEnum m n hm hn ⟨a.1, lt_trans a.2 hj⟩)
            (hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj⟩) at hlex
          rw [← hg_eq a, ← hp] at hlex
          exact (cardThreeEnum_lt_iff h3_cut (hk := card_hexCutComplements hm hn)).mpr hlex
        · rw [hg_eq a]
          exact (Finset.mem_filter.mp (cardThreeEnum_mem
            (hk := card_hexFirstBlockComplements hm hn) ⟨a.1, lt_trans a.2 hj⟩)).2
    rw [heq_set, Finset.card_image_of_injective, Finset.card_fin]
    intro a₁ a₂ hga
    have hcomp : hexFirstBlockComplementsEnum m n hm hn ⟨a₁.1, lt_trans a₁.2 hj⟩ =
        hexFirstBlockComplementsEnum m n hm hn ⟨a₂.1, lt_trans a₂.2 hj⟩ := by
      rw [← hg_eq a₁, ← hg_eq a₂, hga]
    rcases lt_trichotomy a₁.1 a₂.1 with h1 | h2 | h3
    · have h := cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn)
        (i := ⟨a₁.1, lt_trans a₁.2 hj⟩) (j := ⟨a₂.1, lt_trans a₂.2 hj⟩) (Fin.mk_lt_mk.mpr h1)
      change finsetLexLT (hexFirstBlockComplementsEnum m n hm hn ⟨a₁.1, lt_trans a₁.2 hj⟩)
        (hexFirstBlockComplementsEnum m n hm hn ⟨a₂.1, lt_trans a₂.2 hj⟩) at h
      rw [hcomp] at h; exact False.elim (finsetLexLT_irrefl _ h)
    · exact Fin.ext h2
    · have h := cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn)
        (i := ⟨a₂.1, lt_trans a₂.2 hj⟩) (j := ⟨a₁.1, lt_trans a₁.2 hj⟩) (Fin.mk_lt_mk.mpr h3)
      change finsetLexLT (hexFirstBlockComplementsEnum m n hm hn ⟨a₂.1, lt_trans a₂.2 hj⟩)
        (hexFirstBlockComplementsEnum m n hm hn ⟨a₁.1, lt_trans a₁.2 hj⟩) at h
      rw [hcomp] at h; exact False.elim (finsetLexLT_irrefl _ h)

/-- `ofFacets (hexShellingOrder m n hm hn)` equals the underlying precomplex of
`hexThreeCutComplex m n hm hn`. -/
theorem toPreAbstractSimplicialComplex_hexThreeCutComplex_eq_ofFacets {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexThreeCutComplex m n hm hn).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacets (hexShellingOrder m n hm hn) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_hexThreeCutComplex_iff,
    PreAbstractSimplicialComplex.mem_ofFacets_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨S, hS3, hnp3, hsub⟩
    obtain ⟨j, hj, _⟩ := existsUnique_hexShellingOrderComplements_eq
      (mem_hexCutComplements_iff.mpr ⟨hS3, hnp3⟩)
    exact ⟨j, by rw [hexShellingOrder, hj]; exact hsub⟩
  · rintro ⟨j, hsub⟩
    have hmem := mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn j)
    exact ⟨hexShellingOrderComplements m n hm hn j, hmem.1, hmem.2, hsub⟩

/-! ### Section 2: Proof of Theorem 1.1 / Theorem 3.7 (Shellability) -/

private lemma card_three_sorted {α : Type*} [LinearOrder α] [DecidableEq α] {S : Finset α}
    (hS : S.card = 3) :
    ∃ x₁ x₂ x₃ : α, x₁ < x₂ ∧ x₂ < x₃ ∧ S = {x₁, x₂, x₃} := by
  let e := S.orderEmbOfFin hS
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  rw [← Finset.image_orderEmbOfFin_univ S hS]
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, e], ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma insert_erase_eq_triple {α : Type*} [DecidableEq α] {x₁ x₂ x₃ lam : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    insert lam (({x₁, x₂, x₃} : Finset α).erase x₃) = {lam, x₁, x₂} ∧
      insert lam (({x₁, x₂, x₃} : Finset α).erase x₂) = {lam, x₁, x₃} := by
  constructor <;> ext y <;>
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] <;>
    constructor
  · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩) <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨h13, Or.inl rfl⟩
    · exact Or.inr ⟨h23, Or.inr (Or.inl rfl)⟩
  · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩) <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨h12, Or.inl rfl⟩
    · exact Or.inr ⟨h23.symm, Or.inr (Or.inr rfl)⟩

private lemma sdiff_nonempty_of_ne_of_card_eq {α : Type*} [DecidableEq α]
    {S₁ S₂ : Finset α} (hcard : S₁.card = S₂.card) (hne : S₁ ≠ S₂) :
    (S₁ \ S₂).Nonempty ∧ (S₂ \ S₁).Nonempty := by
  constructor
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hcard.symm))
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hcard)).symm

private lemma min_sdiff_lt_mid_of_not_card_inter_two {m n : ℕ}
    {Si Sj : Finset (HexVertex m n)} (hSi3 : Si.card = 3) (hSj3 : Sj.card = 3)
    {j₁ j₂ j₃ : HexVertex m n} (hj12 : j₁ < j₂) (hj23 : j₂ < j₃) (hSj_eq : Sj = {j₁, j₂, j₃})
    (hlex : finsetLexLT Si Sj) (hcard2 : (Si ∩ Sj).card ≠ 2) (hne : Si ≠ Sj) :
    ∃ hne_diff : (Si \ Sj).Nonempty, (Si \ Sj).min' hne_diff < j₂ := by
  have hne_diff : (Si \ Sj).Nonempty :=
    (sdiff_nonempty_of_ne_of_card_eq (hSi3.trans hSj3.symm) hne).1
  refine ⟨hne_diff, ?_⟩
  obtain ⟨a, ha1, ha2, hlt⟩ := hlex
  have hle_a : (Si \ Sj).min' hne_diff ≤ a := Finset.min'_le _ a (Finset.mem_sdiff.mpr ⟨ha1, ha2⟩)
  refine lt_of_le_of_lt hle_a ?_
  by_contra hge
  have hj2_le_a : j₂ ≤ a := not_lt.mp hge
  have hj1_lt_a : j₁ < a := hj12.trans_le hj2_le_a
  have hj1_not_Si : j₁ ∉ Si := fun h1 ↦ by
    by_cases hj2_in : j₂ ∈ Si
    · have hj3_not : j₃ ∉ Si := fun h3 ↦ hne (Finset.eq_of_subset_of_card_le (by
        rw [hSj_eq]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption) (by rw [hSi3, hSj3])).symm
      have ha_ne1 : a ≠ j₁ := hj1_lt_a.ne'
      have ha_ne2 : a ≠ j₂ := fun heq ↦ ha2 (heq ▸ hSj_eq ▸ by simp)
      have hSi_eq : Si = {j₁, j₂, a} := (Finset.eq_of_subset_of_card_le (by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_eq_three.mpr ⟨j₁, j₂, a, hj12.ne, ha_ne1.symm, ha_ne2.symm, rfl⟩,
          hSi3])).symm
      have hinter : Si ∩ Sj = {j₁, j₂} := by
        rw [hSi_eq, hSj_eq]; ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy1 | hy1 | hy1, hy2 | hy2 | hy2⟩
          · exact Or.inl hy1
          · exact Or.inl hy1
          · exact Or.inl hy1
          · exact Or.inr hy1
          · exact Or.inr hy1
          · exact Or.inr hy1
          · exact False.elim (ha_ne1 (hy1.symm.trans hy2))
          · exact False.elim (ha_ne2 (hy1.symm.trans hy2))
          · exact False.elim (ha2 (hSj_eq ▸ by rw [← hy1, hy2]; simp))
        · rintro (rfl | rfl) <;> simp
      exact hcard2 (by rw [hinter, Finset.card_pair hj12.ne])
    · exact not_lt_of_ge hj2_le_a (hlt j₂ (hSj_eq ▸ by simp) hj2_in)
  exact lt_asymm hj1_lt_a (hlt j₁ (hSj_eq ▸ by simp) hj1_not_Si)

private lemma finsetLexLT_insert_erase' {α : Type*} [LinearOrder α] [DecidableEq α]
    {S : Finset α} {lam alpha : α} (hlam : lam ∉ S) (hlt : lam < alpha) :
    finsetLexLT (insert lam (S.erase alpha)) S := by
  refine ⟨lam, Finset.mem_insert_self _ _, hlam, fun b hbS hb_not ↦ ?_⟩
  have hba : b = alpha := by
    by_contra hne
    exact hb_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hbS⟩))
  exact hba ▸ hlt

private lemma shelling_first_block_both_p3_v1 {m n : ℕ}
    {j₁ j₂ j₃ lam a3 m3 b3 : HexVertex m n} (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hlam1 : lam ≠ j₁) (hlam_lt_j2 : lam < j₂)
    (hp3_2 : IsHexInducedP3 m n {lam, j₁, j₃})
    (hseq3 : {lam, j₁, j₂} = ({a3, m3, b3} : Finset (HexVertex m n)))
    (ha3m : (hexGridGraph m n).Adj a3 m3) (hm3b : (hexGridGraph m n).Adj m3 b3)
    (ha3_v1 : a3 ∈ hexV1 m n) (hb3_v1 : b3 ∈ hexV1 m n) (hm3_v2 : m3 ∈ hexV2 m n) :
    False := by
  have h13 : j₁ < j₃ := h12.trans h23
  have hm3_eq : m3 = j₂ := by
    have hm_mem : m3 ∈ ({lam, j₁, j₂} : Finset _) := hseq3 ▸ by simp
    have hj2_in : j₂ ∈ ({a3, m3, b3} : Finset _) := by rw [← hseq3]; simp
    have hlt1 := lt_of_mem_hexV1_of_mem_hexV2 ha3_v1 hm3_v2
    have hlt2 := lt_of_mem_hexV1_of_mem_hexV2 hb3_v1 hm3_v2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem hj2_in
    rcases hm_mem with rfl | rfl | rfl
    · exfalso
      rcases hj2_in with h | h | h
      · exact lt_asymm hlam_lt_j2 (h ▸ hlt1)
      · exact hlam_lt_j2.ne h.symm
      · exact lt_asymm hlam_lt_j2 (h ▸ hlt2)
    · exfalso
      rcases hj2_in with h | h | h
      · exact lt_asymm h12 (h ▸ hlt1)
      · exact h12.ne h.symm
      · exact lt_asymm h12 (h ▸ hlt2)
    · rfl
  subst hm3_eq
  have hpair_eq : ({a3, b3} : Finset _) = {lam, j₁} := by
    have h1 : insert m3 ({a3, b3} : Finset _) = {lam, j₁, m3} := by
      rw [Finset.insert_comm m3 a3 {b3}, ← hseq3]
    have h2 : insert m3 ({lam, j₁} : Finset _) = {lam, j₁, m3} := by
      rw [Finset.insert_comm m3 lam {j₁}, Finset.pair_comm m3 j₁]
    have hm_na : m3 ∉ ({a3, b3} : Finset _) := by simp [ha3m.symm.ne, hm3b.ne]
    have hm_nl : m3 ∉ ({lam, j₁} : Finset _) := by simp [hlam_lt_j2.ne', h12.ne']
    have h_er := congrArg (fun s : Finset (HexVertex m n) ↦ s.erase m3) (h1.trans h2.symm)
    simpa [Finset.erase_insert hm_na, Finset.erase_insert hm_nl] using h_er
  have hlam_ab3 : lam ∈ ({a3, b3} : Finset _) := by rw [hpair_eq]; simp
  have hj1_ab3 : j₁ ∈ ({a3, b3} : Finset _) := by rw [hpair_eq]; simp
  have hlam_v1 : lam ∈ hexV1 m n := by
    rcases Finset.mem_insert.mp hlam_ab3 with rfl | h
    · exact ha3_v1
    · rw [Finset.mem_singleton.mp h]; exact hb3_v1
  have hj1_v1 : j₁ ∈ hexV1 m n := by
    rcases Finset.mem_insert.mp hj1_ab3 with rfl | h
    · exact ha3_v1
    · rw [Finset.mem_singleton.mp h]; exact hb3_v1
  have hadj_lam_m3 : (hexGridGraph m n).Adj lam m3 := by
    rcases Finset.mem_insert.mp hlam_ab3 with rfl | h
    · exact ha3m
    · rw [Finset.mem_singleton.mp h]; exact hm3b.symm
  have hadj_j1_m3 : (hexGridGraph m n).Adj j₁ m3 := by
    rcases Finset.mem_insert.mp hj1_ab3 with rfl | h
    · exact ha3m
    · rw [Finset.mem_singleton.mp h]; exact hm3b.symm
  rcases isHexInducedP3_iff_exists_endpoints.mp hp3_2 with
      ⟨a2, m2, b2, hab2_lt, hseq2, ha2m, hm2b, _⟩
  have hm2_eq : m2 = j₃ := by
    rcases inducedP3_endpoints_bipartition hab2_lt ha2m hm2b with
        ⟨_, _, hm2_v2, _, _⟩ | ⟨ha2_v2, hb2_v2, _, _, _⟩
    · have hm_mem : m2 ∈ ({lam, j₁, j₃} : Finset _) := hseq2 ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
      rcases hm_mem with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 hm2_v2)
      · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hj1_v1 hm2_v2)
      · rfl
    · have ha_mem : a2 ∈ ({lam, j₁, j₃} : Finset _) := hseq2 ▸ by simp
      have hb_mem : b2 ∈ ({lam, j₁, j₃} : Finset _) := hseq2 ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      have ha_eq : a2 = j₃ := by
        rcases ha_mem with rfl | rfl | rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 ha2_v2)
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hj1_v1 ha2_v2)
        · rfl
      have hb_eq : b2 = j₃ := by
        rcases hb_mem with rfl | rfl | rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 hb2_v2)
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hj1_v1 hb2_v2)
        · rfl
      exact False.elim (hab2_lt.ne (ha_eq.trans hb_eq.symm))
  subst hm2_eq
  have hpair2_eq : ({a2, b2} : Finset _) = {lam, j₁} := by
    have h1 : insert m2 ({a2, b2} : Finset _) = {lam, j₁, m2} := by
      rw [Finset.insert_comm m2 a2 {b2}, ← hseq2]
    have h2 : insert m2 ({lam, j₁} : Finset _) = {lam, j₁, m2} := by
      rw [Finset.insert_comm m2 lam {j₁}, Finset.pair_comm m2 j₁]
    have hm_na : m2 ∉ ({a2, b2} : Finset _) := by simp [ha2m.symm.ne, hm2b.ne]
    have hm_nl : m2 ∉ ({lam, j₁} : Finset _) := by
      simp [(hlam_lt_j2.trans h23).ne', h13.ne']
    have h_er := congrArg (fun s : Finset (HexVertex m n) ↦ s.erase m2) (h1.trans h2.symm)
    simpa [Finset.erase_insert hm_na, Finset.erase_insert hm_nl] using h_er
  have hlam_ab2 : lam ∈ ({a2, b2} : Finset _) := by rw [hpair2_eq]; simp
  have hj1_ab2 : j₁ ∈ ({a2, b2} : Finset _) := by rw [hpair2_eq]; simp
  have hadj_lam_m2 : (hexGridGraph m n).Adj lam m2 := by
    rcases Finset.mem_insert.mp hlam_ab2 with rfl | h
    · exact ha2m
    · rw [Finset.mem_singleton.mp h]; exact hm2b.symm
  have hadj_j1_m2 : (hexGridGraph m n).Adj j₁ m2 := by
    rcases Finset.mem_insert.mp hj1_ab2 with rfl | h
    · exact ha2m
    · rw [Finset.mem_singleton.mp h]; exact hm2b.symm
  have hc_le := card_common_neighbors_le_one hlam1
  have hm3_in : m3 ∈ (hexGridGraph m n).neighborFinset lam ∩
      (hexGridGraph m n).neighborFinset j₁ := Finset.mem_inter.mpr
    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_lam_m3,
     (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_j1_m3⟩
  have hm2_in : m2 ∈ (hexGridGraph m n).neighborFinset lam ∩
      (hexGridGraph m n).neighborFinset j₁ := Finset.mem_inter.mpr
    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_lam_m2,
     (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_j1_m2⟩
  have hpair_le := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨hm3_in, Finset.singleton_subset_iff.mpr hm2_in⟩)
  rw [Finset.card_pair h23.ne] at hpair_le
  omega

private lemma shelling_first_block_both_p3_v2 {m n : ℕ}
    {j₁ j₂ j₃ lam a3 m3 b3 : HexVertex m n} (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hSj_np3 : ¬ IsHexInducedP3 m n {j₁, j₂, j₃})
    (hlam1 : lam ≠ j₁) (hlam_lt_j2 : lam < j₂)
    (hneN : {j₁, j₂, j₃} ≠ (hexGridGraph m n).neighborFinset lam)
    (hp3_2 : IsHexInducedP3 m n {lam, j₁, j₃})
    (hseq3 : {lam, j₁, j₂} = ({a3, m3, b3} : Finset (HexVertex m n)))
    (ha3m : (hexGridGraph m n).Adj a3 m3) (hm3b : (hexGridGraph m n).Adj m3 b3)
    (ha3_v2 : a3 ∈ hexV2 m n) (hb3_v2 : b3 ∈ hexV2 m n) (hm3_v1 : m3 ∈ hexV1 m n) :
    False := by
  have h13 : j₁ < j₃ := h12.trans h23
  have hm3_not_j2 : m3 ≠ j₂ := fun heq ↦ by
    have hj2_v1 : j₂ ∈ hexV1 m n := heq ▸ hm3_v1
    have hsub1 : ({lam, j₁, j₂} : Finset _) ⊆ hexV1 m n := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_hexV1_iff] at hj2_v1 ⊢; rcases hy with hy_eq | hy_eq | hy_eq
      · rw [hy_eq]; have : lam.1 < j₂.1 := hlam_lt_j2; omega
      · rw [hy_eq]; have : j₁.1 < j₂.1 := h12; omega
      · rw [hy_eq]; exact hj2_v1
    exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) (hsub1 (by rw [hseq3]; simp)) ha3_v2
  have hj2_in_ab : j₂ ∈ ({a3, b3} : Finset _) := by
    have : j₂ ∈ ({lam, j₁, j₂} : Finset _) := by simp
    rw [hseq3] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · simp
    · exact False.elim (hm3_not_j2 rfl)
    · simp
  have hm3_adj_j2 : (hexGridGraph m n).Adj m3 j₂ := by
    rcases Finset.mem_insert.mp hj2_in_ab with rfl | h
    · exact ha3m.symm
    · rw [Finset.mem_singleton.mp h]; exact hm3b
  have hj2_v2 : j₂ ∈ hexV2 m n := by
    rcases Finset.mem_insert.mp hj2_in_ab with rfl | h
    · exact ha3_v2
    · rw [Finset.mem_singleton.mp h]; exact hb3_v2
  have hj3_v2 : j₃ ∈ hexV2 m n := by
    rw [mem_hexV2_iff]; have := mem_hexV2_iff.mp hj2_v2; have : j₂.1 < j₃.1 := h23; omega
  have hm3_cases : m3 = lam ∨ m3 = j₁ := by
    have hm_mem : m3 ∈ ({lam, j₁, j₂} : Finset _) := hseq3 ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hm3_not_j2 rfl)
  rcases isHexInducedP3_iff_exists_endpoints.mp hp3_2 with
      ⟨a2, m2, b2, hab2_lt, hseq2, ha2m, hm2b, _⟩
  rcases hm3_cases with rfl | rfl
  · have hj1_in_ab : j₁ ∈ ({a3, b3} : Finset _) := by
      have : j₁ ∈ ({m3, j₁, j₂} : Finset _) := by simp
      rw [hseq3] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp
      · exact False.elim (hlam1 rfl)
      · simp
    have hj1_v2 : j₁ ∈ hexV2 m n := by
      rcases Finset.mem_insert.mp hj1_in_ab with rfl | h
      · exact ha3_v2
      · rw [Finset.mem_singleton.mp h]; exact hb3_v2
    have hm3_adj_j1 : (hexGridGraph m n).Adj m3 j₁ := by
      rcases Finset.mem_insert.mp hj1_in_ab with rfl | h
      · exact ha3m.symm
      · rw [Finset.mem_singleton.mp h]; exact hm3b
    have hm2_eq : m2 = m3 := by
      rcases inducedP3_endpoints_bipartition hab2_lt ha2m hm2b with
          ⟨ha2_v1, hb2_v1, _, _, _⟩ | ⟨_, _, hm2_v1, _, _⟩
      · exfalso
        have ha_mem : a2 ∈ ({m3, j₁, j₃} : Finset _) := hseq2 ▸ by simp
        have hb_mem : b2 ∈ ({m3, j₁, j₃} : Finset _) := hseq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        have ha_eq : a2 = m3 := by
          rcases ha_mem with rfl | rfl | rfl
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha2_v1 hj1_v2)
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha2_v1 hj3_v2)
        have hb_eq : b2 = m3 := by
          rcases hb_mem with rfl | rfl | rfl
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb2_v1 hj1_v2)
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb2_v1 hj3_v2)
        exact hab2_lt.ne (ha_eq.trans hb_eq.symm)
      · have hm_mem : m2 ∈ ({m3, j₁, j₃} : Finset _) := hseq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
        rcases hm_mem with rfl | rfl | rfl
        · rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm2_v1 hj1_v2)
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm2_v1 hj3_v2)
    subst hm2_eq
    have hj3_in_ab2 : j₃ ∈ ({a2, b2} : Finset _) := by
      have : j₃ ∈ ({m2, j₁, j₃} : Finset _) := by simp
      rw [hseq2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp
      · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm3_v1 hj3_v2)
      · simp
    have hm2_adj_j3 : (hexGridGraph m n).Adj m2 j₃ := by
      rcases Finset.mem_insert.mp hj3_in_ab2 with rfl | h
      · exact ha2m.symm
      · rw [Finset.mem_singleton.mp h]; exact hm2b
    have hsubN : ({j₁, j₂, j₃} : Finset _) ⊆ (hexGridGraph m n).neighborFinset m2 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset]; rcases hy with rfl | rfl | rfl <;> assumption
    have hcardN := degree_hexGridGraph_le_three m2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hcardN
    have h3 : ({j₁, j₂, j₃} : Finset (HexVertex m n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨j₁, j₂, j₃, h12.ne, h13.ne, h23.ne, rfl⟩
    exact hneN (Finset.eq_of_subset_of_card_le hsubN (by omega))
  · have hlam_in_ab : lam ∈ ({a3, b3} : Finset _) := by
      have : lam ∈ ({lam, m3, j₂} : Finset _) := by simp
      rw [hseq3] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp
      · exact False.elim (hlam1 rfl)
      · simp
    have hlam_v2 : lam ∈ hexV2 m n := by
      rcases Finset.mem_insert.mp hlam_in_ab with rfl | h
      · exact ha3_v2
      · rw [Finset.mem_singleton.mp h]; exact hb3_v2
    have hm2_eq : m2 = m3 := by
      rcases inducedP3_endpoints_bipartition hab2_lt ha2m hm2b with
          ⟨ha2_v1, hb2_v1, _, _, _⟩ | ⟨_, _, hm2_v1, _, _⟩
      · exfalso
        have ha_mem : a2 ∈ ({lam, m3, j₃} : Finset _) := hseq2 ▸ by simp
        have hb_mem : b2 ∈ ({lam, m3, j₃} : Finset _) := hseq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        have ha_eq : a2 = m3 := by
          rcases ha_mem with rfl | rfl | rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha2_v1 hlam_v2)
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha2_v1 hj3_v2)
        have hb_eq : b2 = m3 := by
          rcases hb_mem with rfl | rfl | rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb2_v1 hlam_v2)
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb2_v1 hj3_v2)
        exact hab2_lt.ne (ha_eq.trans hb_eq.symm)
      · have hm_mem : m2 ∈ ({lam, m3, j₃} : Finset _) := hseq2 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
        rcases hm_mem with rfl | rfl | rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm2_v1 hlam_v2)
        · rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm2_v1 hj3_v2)
    subst hm2_eq
    have hj3_in_ab2 : j₃ ∈ ({a2, b2} : Finset _) := by
      have : j₃ ∈ ({lam, m2, j₃} : Finset _) := by simp
      rw [hseq2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp
      · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm3_v1 hj3_v2)
      · simp
    have hm2_adj_j3 : (hexGridGraph m n).Adj m2 j₃ := by
      rcases Finset.mem_insert.mp hj3_in_ab2 with rfl | h
      · exact ha2m.symm
      · rw [Finset.mem_singleton.mp h]; exact hm2b
    exact hSj_np3 (isHexInducedP3_iff_exists_endpoints.mpr
      ⟨j₂, m2, j₃, h23, by rw [Finset.insert_comm m2 j₂ {j₃}], hm3_adj_j2.symm, hm2_adj_j3,
        fun hadj ↦ isIndepSet_hexV2 m n hj2_v2 hj3_v2 h23.ne hadj⟩)

private lemma shelling_first_block_step {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {j₁ j₂ j₃ lam : HexVertex m n} (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hSj_np3 : ¬ IsHexInducedP3 m n {j₁, j₂, j₃})
    (hlam_not : lam ∉ ({j₁, j₂, j₃} : Finset (HexVertex m n)))
    (hlam_lt_j2 : lam < j₂) (hneN : {j₁, j₂, j₃} ≠ (hexGridGraph m n).neighborFinset lam) :
    ∃ alpha ∈ ({j₁, j₂, j₃} : Finset (HexVertex m n)),
      ¬ IsHexInducedP3 m n (insert lam (({j₁, j₂, j₃} : Finset _).erase alpha)) ∧
      ¬ IsRelocatedCompl m n hm hn (insert lam (({j₁, j₂, j₃} : Finset _).erase alpha)) ∧
      finsetLexLT (insert lam (({j₁, j₂, j₃} : Finset _).erase alpha)) {j₁, j₂, j₃} := by
  have h13 : j₁ < j₃ := h12.trans h23
  have hlam1 : lam ≠ j₁ := fun h ↦ hlam_not (by simp [h])
  obtain ⟨hr3_eq, hr2_eq⟩ := insert_erase_eq_triple (lam := lam) h12.ne h13.ne h23.ne
  by_cases hok3 : ¬ IsHexInducedP3 m n {lam, j₁, j₂} ∧
      ¬ IsRelocatedCompl m n hm hn {lam, j₁, j₂}
  · refine ⟨j₃, by simp, ?_, ?_, finsetLexLT_insert_erase' hlam_not (hlam_lt_j2.trans h23)⟩
    · rw [hr3_eq]; exact hok3.1
    · rw [hr3_eq]; exact hok3.2
  · have hnotRel2 : ¬ IsRelocatedCompl m n hm hn {lam, j₁, j₃} := by
      intro hrel
      rcases lt_or_gt_of_ne hlam1 with hlt | hgt
      · exact not_isRelocatedCompl_of_gap hlt h13
          (by have : j₁.1 < j₂.1 := h12; have : j₂.1 < j₃.1 := h23; omega) hrel
      · have hset : ({lam, j₁, j₃} : Finset (HexVertex m n)) = {j₁, lam, j₃} :=
          Finset.insert_comm _ _ _
        rw [hset] at hrel
        exact not_isRelocatedCompl_of_gap hgt (hlam_lt_j2.trans h23)
          (by have : lam.1 < j₂.1 := hlam_lt_j2; have : j₂.1 < j₃.1 := h23; omega) hrel
    have hok2 : ¬ IsHexInducedP3 m n {lam, j₁, j₃} := by
      intro hp3_2
      have hp3_3 : IsHexInducedP3 m n {lam, j₁, j₂} := by
        by_contra hnp3_3
        have hrel3 : IsRelocatedCompl m n hm hn {lam, j₁, j₂} := by
          by_contra hnr3; exact hok3 ⟨hnp3_3, hnr3⟩
        obtain ⟨i, hi⟩ := hrel3
        have hc_v2 : ({lam, j₁, j₂} : Finset (HexVertex m n)) ⊆ hexV2 m n :=
          hi ▸ hexRelocatedCompl_subset_hexV2 i
        have hj2_v2 : j₂ ∈ hexV2 m n := hc_v2 (by simp)
        have hj3_v2 : j₃ ∈ hexV2 m n := by
          rw [mem_hexV2_iff]; have := mem_hexV2_iff.mp hj2_v2; have : j₂.1 < j₃.1 := h23; omega
        rcases isHexInducedP3_iff_exists_endpoints.mp hp3_2 with ⟨a, mid, b, _, hseq, ham, _, _⟩
        have ha_v2 : a ∈ hexV2 m n := by
          have := hseq ▸ (by simp : a ∈ ({a, mid, b} : Finset _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact hc_v2 (by simp)
          · exact hc_v2 (by simp)
          · exact hj3_v2
        have hmid_v2 : mid ∈ hexV2 m n := by
          have := hseq ▸ (by simp : mid ∈ ({a, mid, b} : Finset _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact hc_v2 (by simp)
          · exact hc_v2 (by simp)
          · exact hj3_v2
        exact isIndepSet_hexV2 m n ha_v2 hmid_v2 ham.ne ham
      rcases isHexInducedP3_iff_exists_endpoints.mp hp3_3 with
          ⟨a3, m3, b3, hab3_lt, hseq3, ha3m, hm3b, _⟩
      rcases inducedP3_endpoints_bipartition hab3_lt ha3m hm3b with
          ⟨ha3_v1, hb3_v1, hm3_v2, _, _⟩ | ⟨ha3_v2, hb3_v2, hm3_v1, _, _⟩
      · exact shelling_first_block_both_p3_v1 h12 h23 hlam1 hlam_lt_j2 hp3_2 hseq3 ha3m hm3b
          ha3_v1 hb3_v1 hm3_v2
      · exact shelling_first_block_both_p3_v2 h12 h23 hSj_np3 hlam1 hlam_lt_j2 hneN hp3_2
          hseq3 ha3m hm3b ha3_v2 hb3_v2 hm3_v1
    refine ⟨j₂, by simp, ?_, ?_, finsetLexLT_insert_erase' hlam_not hlam_lt_j2⟩
    · rw [hr2_eq]; exact hok2
    · rw [hr2_eq]; exact hnotRel2

private lemma shelling_relocated_step {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {j₁ j₂ j₃ lam : HexVertex m n} (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hlam_not : lam ∉ ({j₁, j₂, j₃} : Finset (HexVertex m n)))
    {c : HexVertex m n} (hc : c ∈ hexRelocatedCenters m n hm hn)
    (hN : {j₁, j₂, j₃} = (hexGridGraph m n).neighborFinset c) (hlam_ne_c : lam ≠ c) :
    ∃ alpha ∈ ({j₁, j₂, j₃} : Finset (HexVertex m n)),
      ¬ IsHexInducedP3 m n (insert lam (({j₁, j₂, j₃} : Finset _).erase alpha)) ∧
      ¬ IsRelocatedCompl m n hm hn (insert lam (({j₁, j₂, j₃} : Finset _).erase alpha)) := by
  have h13 : j₁ < j₃ := h12.trans h23
  have hlam1 : lam ≠ j₁ := fun h ↦ hlam_not (by simp [h])
  have hlam2 : lam ≠ j₂ := fun h ↦ hlam_not (by simp [h])
  have hlam3 : lam ≠ j₃ := fun h ↦ hlam_not (by simp [h])
  obtain ⟨hr3_eq, hr2_eq⟩ := insert_erase_eq_triple (lam := lam) h12.ne h13.ne h23.ne
  have hconsec := consecutive_upper_of_neighborFinset_center hc h12 h23 hN.symm
  have hc1 : c ∈ hexV1 m n := (mem_hexRelocatedCenters_iff.mp hc).1
  have hsub_v2 : ({j₁, j₂, j₃} : Finset (HexVertex m n)) ⊆ hexV2 m n := by
    rw [hN]; exact neighborFinset_subset_hexV2 hc1
  have hj1_v2 : j₁ ∈ hexV2 m n := hsub_v2 (by simp)
  have hj2_v2 : j₂ ∈ hexV2 m n := hsub_v2 (by simp)
  have hj3_v2 : j₃ ∈ hexV2 m n := hsub_v2 (by simp)
  rcases mem_hexV1_or_mem_hexV2 lam with hlam_v1 | hlam_v2
  · refine ⟨j₃, by simp, ?_, ?_⟩
    · rw [hr3_eq]
      intro hp3
      rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, b, hab_lt, hseq, ham, hmb, _⟩
      have hmid_eq : mid = lam := by
        rcases inducedP3_endpoints_bipartition hab_lt ham hmb with
            ⟨ha1, hb1, hm2, _, _⟩ | ⟨_, _, hm1, _, _⟩
        · exfalso
          have ha_mem : a ∈ ({lam, j₁, j₂} : Finset _) := hseq ▸ by simp
          have hb_mem : b ∈ ({lam, j₁, j₂} : Finset _) := hseq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          have ha_eq : a = lam := by
            rcases ha_mem with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hj1_v2)
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hj2_v2)
          have hb_eq : b = lam := by
            rcases hb_mem with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb1 hj1_v2)
            · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb1 hj2_v2)
          exact hab_lt.ne (ha_eq.trans hb_eq.symm)
        · have hm_mem : mid ∈ ({lam, j₁, j₂} : Finset _) := hseq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
          rcases hm_mem with rfl | rfl | rfl
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm1 hj1_v2)
          · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hm1 hj2_v2)
      subst hmid_eq
      have hj1_in : j₁ ∈ ({a, b} : Finset _) := by
        have hmem : j₁ ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · simp
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 hj1_v2)
        · simp
      have hj2_in : j₂ ∈ ({a, b} : Finset _) := by
        have hmem : j₂ ∈ ({a, mid, b} : Finset _) := by rw [← hseq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · simp
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 hj2_v2)
        · simp
      have hlam_adj_j1 : (hexGridGraph m n).Adj mid j₁ := by
        rcases Finset.mem_insert.mp hj1_in with rfl | h
        · exact ham.symm
        · rw [Finset.mem_singleton.mp h]; exact hmb
      have hlam_adj_j2 : (hexGridGraph m n).Adj mid j₂ := by
        rcases Finset.mem_insert.mp hj2_in with rfl | h
        · exact ham.symm
        · rw [Finset.mem_singleton.mp h]; exact hmb
      have hc_adj_j1 : (hexGridGraph m n).Adj c j₁ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (hN ▸ by simp)
      have hc_adj_j2 : (hexGridGraph m n).Adj c j₂ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (hN ▸ by simp)
      have hle1 := card_common_neighbors_le_one hlam_ne_c
      have hj1_c : j₁ ∈ (hexGridGraph m n).neighborFinset mid ∩
          (hexGridGraph m n).neighborFinset c := Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hlam_adj_j1,
         (SimpleGraph.mem_neighborFinset _ _ _).mpr hc_adj_j1⟩
      have hj2_c : j₂ ∈ (hexGridGraph m n).neighborFinset mid ∩
          (hexGridGraph m n).neighborFinset c := Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hlam_adj_j2,
         (SimpleGraph.mem_neighborFinset _ _ _).mpr hc_adj_j2⟩
      have hp_le := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hj1_c, Finset.singleton_subset_iff.mpr hj2_c⟩)
      rw [Finset.card_pair h12.ne] at hp_le
      omega
    · rw [hr3_eq]
      intro hrel
      obtain ⟨i, hi⟩ := hrel
      have hlam_v2' : lam ∈ hexV2 m n := hexRelocatedCompl_subset_hexV2 i (by rw [← hi]; simp)
      exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hlam_v1 hlam_v2'
  · have indep_np3 : ∀ {S : Finset (HexVertex m n)}, S ⊆ hexV2 m n → ¬ IsHexInducedP3 m n S := by
      intro S hS hp3
      rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, _, _, hseq, ham, _, _⟩
      exact isIndepSet_hexV2 m n (hS (hseq ▸ by simp)) (hS (hseq ▸ by simp)) ham.ne ham
    rcases lt_or_gt_of_ne hlam3 with hlt3 | hgt3
    · have hsub2 : ({lam, j₁, j₃} : Finset _) ⊆ hexV2 m n := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      refine ⟨j₂, by simp, ?_, ?_⟩
      · rw [hr2_eq]; exact indep_np3 hsub2
      · rw [hr2_eq]
        have hlam_lt_j2 : lam < j₂ := lt_of_le_of_ne (by
          change lam.1 ≤ j₂.1; have : lam.1 < j₃.1 := hlt3; omega) hlam2
        rcases lt_or_gt_of_ne hlam1 with hlt1 | hgt1
        · exact not_isRelocatedCompl_of_gap hlt1 h13
            (by have : j₁.1 < j₂.1 := h12; have : j₂.1 < j₃.1 := h23; omega)
        · rw [Finset.insert_comm lam j₁ {j₃}]
          exact not_isRelocatedCompl_of_gap hgt1 (hlam_lt_j2.trans h23)
            (by have : lam.1 < j₂.1 := hlam_lt_j2; have : j₂.1 < j₃.1 := h23; omega)
    · have hr3'_eq : insert lam (({j₁, j₂, j₃} : Finset _).erase j₃) = {j₁, j₂, lam} := by
        rw [hr3_eq, Finset.insert_comm lam j₁ {j₂}, Finset.pair_comm lam j₂]
      have hsub3 : ({j₁, j₂, lam} : Finset _) ⊆ hexV2 m n := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      refine ⟨j₃, by simp, ?_, ?_⟩
      · rw [hr3'_eq]; exact indep_np3 hsub3
      · rw [hr3'_eq]
        exact not_isRelocatedCompl_of_gap h12 (h23.trans hgt3)
          (by have : j₃.1 < lam.1 := hgt3; omega)

/-- For all $m, n \ge 1$, `hexShellingOrder m n hm hn` is a shelling order of dimension
$2m + 2n + 2mn - 4$ for $\Delta_3(H_{1 \times m \times n})$. -/
theorem isShellingOrder_hexShellingOrder {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PreAbstractSimplicialComplex.IsShellingOrder (hexVertexCount m n - 4)
      (hexShellingOrder m n hm hn) := by
  rw [PaperLib.PreAbstractSimplicialComplex.isShellingOrder_iff_diff_singleton]
  have h3_first : ∀ S ∈ hexFirstBlockComplements m n hm hn, S.card = 3 :=
    fun _ hS ↦ (mem_hexCutComplements_iff.mp (Finset.mem_filter.mp hS).1).1
  constructor
  · intro j
    have hmem := mem_hexCutComplements_iff.mp (hexShellingOrderComplements_mem hm hn j)
    have h6 := six_le_hexVertexCount hm hn
    rw [hexShellingOrder, card_compl_of_card_three hmem.1]
    omega
  · intro i j hij
    let Si := hexShellingOrderComplements m n hm hn i
    let Sj := hexShellingOrderComplements m n hm hn j
    have hSi_mem : Si ∈ hexCutComplements m n := hexShellingOrderComplements_mem hm hn i
    have hSj_mem : Sj ∈ hexCutComplements m n := hexShellingOrderComplements_mem hm hn j
    obtain ⟨hSi3, hSi_np3⟩ := mem_hexCutComplements_iff.mp hSi_mem
    obtain ⟨hSj3, hSj_np3⟩ := mem_hexCutComplements_iff.mp hSj_mem
    have hSi_ne_Sj : Si ≠ Sj := fun h ↦ hij.ne (hexShellingOrderComplements_injective hm hn h)
    obtain ⟨j₁, j₂, j₃, hj12, hj23, hSj_eq⟩ := card_three_sorted hSj3
    have hmk_witness : ∀ {lam alpha : HexVertex m n}, lam ∈ Si \ Sj → alpha ∈ Sj →
        ∀ {r : Fin (hexEta m n)}, r < j →
        hexShellingOrderComplements m n hm hn r = insert lam (Sj.erase alpha) →
        ∃ k < j, ∃ x ∈ hexShellingOrder m n hm hn j \ hexShellingOrder m n hm hn i,
          hexShellingOrder m n hm hn k ∩ hexShellingOrder m n hm hn j =
            (hexShellingOrder m n hm hn j).erase x := by
      intro lam alpha hlam _ r hr hSr
      refine ⟨r, hr, lam, Finset.mem_sdiff.mpr ?_, ?_⟩
      · simp only [hexShellingOrder, Finset.mem_compl]
        exact ⟨(Finset.mem_sdiff.mp hlam).2, not_not.mpr (Finset.mem_sdiff.mp hlam).1⟩
      · simp only [hexShellingOrder]
        rw [hSr]
        ext y
        simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        have hlam_nS : lam ∉ Sj := (Finset.mem_sdiff.mp hlam).2
        tauto
    have card2_step : (Si ∩ Sj).card = 2 →
        ∃ k < j, ∃ x ∈ hexShellingOrder m n hm hn j \ hexShellingOrder m n hm hn i,
          hexShellingOrder m n hm hn k ∩ hexShellingOrder m n hm hn j =
            (hexShellingOrder m n hm hn j).erase x := by
      intro hcard2
      have hSdiff_card : (Si \ Sj).card = 1 ∧ (Sj \ Si).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_inter Si Sj
        have h2 := Finset.card_sdiff_add_card_inter Sj Si
        rw [Finset.inter_comm] at h2
        omega
      obtain ⟨lam, hlam_eq⟩ := Finset.card_eq_one.mp hSdiff_card.1
      obtain ⟨alpha, halpha_eq⟩ := Finset.card_eq_one.mp hSdiff_card.2
      have hlam_mem : lam ∈ Si \ Sj := hlam_eq ▸ Finset.mem_singleton_self lam
      have halpha_mem : alpha ∈ Sj \ Si := halpha_eq ▸ Finset.mem_singleton_self alpha
      have hSi_eq : Si = insert lam (Sj.erase alpha) := by
        ext y
        by_cases hy : y ∈ Si ∩ Sj
        · have hy1 := (Finset.mem_inter.mp hy).1
          have hy2 := (Finset.mem_inter.mp hy).2
          have hy_na : y ≠ alpha := fun h ↦ (Finset.mem_sdiff.mp halpha_mem).2 (h ▸ hy1)
          simp [hy1, hy2, hy_na]
        · constructor
          · intro hyi
            have : y ∈ Si \ Sj :=
              Finset.mem_sdiff.mpr ⟨hyi, fun hyj ↦ hy (Finset.mem_inter.mpr ⟨hyi, hyj⟩)⟩
            rw [hlam_eq, Finset.mem_singleton] at this
            simp [this]
          · intro h
            rcases Finset.mem_insert.mp h with rfl | h2
            · exact (Finset.mem_sdiff.mp hlam_mem).1
            · have hyj := Finset.mem_of_mem_erase h2
              exact False.elim (by
                by_cases hyi : y ∈ Si
                · exact hy (Finset.mem_inter.mpr ⟨hyi, hyj⟩)
                · have : y ∈ Sj \ Si := Finset.mem_sdiff.mpr ⟨hyj, hyi⟩
                  rw [halpha_eq, Finset.mem_singleton] at this
                  exact (Finset.mem_erase.mp h2).1 this)
      exact hmk_witness hlam_mem (Finset.mem_sdiff.mp halpha_mem).1 hij hSi_eq
    by_cases hj_first : j.1 < hexEta m n - hexBeta m n
    · have hi_first : i.1 < hexEta m n - hexBeta m n := lt_trans hij hj_first
      have hi_lex : finsetLexLT Si Sj := by
        change finsetLexLT (hexShellingOrderComplements m n hm hn i)
          (hexShellingOrderComplements m n hm hn j)
        simp only [hexShellingOrderComplements, dite_eq_left hi_first, dite_eq_left hj_first]
        exact cardThreeEnum_strictMono h3_first (hk := card_hexFirstBlockComplements hm hn)
          (Fin.mk_lt_mk.mpr hij)
      have hSj_nrel : ¬ IsRelocatedCompl m n hm hn {j₁, j₂, j₃} := by
        rw [← hSj_eq]
        have h := (Finset.mem_filter.mp (cardThreeEnum_mem
          (𝒜 := hexFirstBlockComplements m n hm hn)
          (hk := card_hexFirstBlockComplements hm hn) ⟨j.1, hj_first⟩)).2
        have hSj_f : Sj = hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩ := by
          dsimp only [Sj, hexShellingOrderComplements]; rw [dite_eq_left hj_first]
        rw [hSj_f]
        exact h
      by_cases hcard2 : (Si ∩ Sj).card = 2
      · exact card2_step hcard2
      · have hdiff_ge2 : 2 ≤ (Si \ Sj).card := by
          have := Finset.card_sdiff_add_card_inter Si Sj
          have hle : (Si ∩ Sj).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq hSi3
          have hne3 : (Si ∩ Sj).card ≠ 3 := fun h3 ↦ hSi_ne_Sj (
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
          omega
        obtain ⟨hSdiff_ne, hlam0_lt_j2⟩ := min_sdiff_lt_mid_of_not_card_inter_two
          hSi3 hSj3 hj12 hj23 hSj_eq hi_lex hcard2 hSi_ne_Sj
        let lam0 := (Si \ Sj).min' hSdiff_ne
        have hlam0_mem : lam0 ∈ Si \ Sj := Finset.min'_mem (Si \ Sj) hSdiff_ne
        have choose_good : ∀ lam ∈ Si \ Sj, lam < j₂ →
            {j₁, j₂, j₃} ≠ (hexGridGraph m n).neighborFinset lam →
            ∃ k < j, ∃ x ∈ hexShellingOrder m n hm hn j \ hexShellingOrder m n hm hn i,
              hexShellingOrder m n hm hn k ∩ hexShellingOrder m n hm hn j =
                (hexShellingOrder m n hm hn j).erase x := by
          intro lam hlam_diff hlam_lt hneN
          have hlam_nSj : lam ∉ ({j₁, j₂, j₃} : Finset _) :=
            hSj_eq ▸ (Finset.mem_sdiff.mp hlam_diff).2
          obtain ⟨alpha, halpha_mem, hnp3, hnrel, hlex⟩ :=
            @shelling_first_block_step m n hm hn j₁ j₂ j₃ lam hj12 hj23
              (hSj_eq ▸ hSj_np3) hlam_nSj hlam_lt hneN
          have halpha_Sj : alpha ∈ Sj := hSj_eq ▸ halpha_mem
          have hSr_card : (insert lam (Sj.erase alpha)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp hlam_diff).2
              (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem halpha_Sj, hSj3]
          have hSr_mem : insert lam (Sj.erase alpha) ∈ hexFirstBlockComplements m n hm hn :=
            Finset.mem_filter.mpr
              ⟨mem_hexCutComplements_iff.mpr ⟨hSr_card, by rw [hSj_eq]; exact hnp3⟩,
               by rw [hSj_eq]; exact hnrel⟩
          obtain ⟨r0, hr0⟩ := exists_cardThreeEnum_eq
            (hk := card_hexFirstBlockComplements hm hn) hSr_mem
          let r : Fin (hexEta m n) := ⟨r0.1, lt_of_lt_of_le r0.2 (Nat.sub_le _ _)⟩
          have hr_comp : hexShellingOrderComplements m n hm hn r =
              insert lam (Sj.erase alpha) := by
            dsimp only [hexShellingOrderComplements]; rw [dite_eq_left r0.2]; exact hr0
          have hr_lt_j : r < j := by
            change r0.1 < j.1
            have hlex' : finsetLexLT (hexFirstBlockComplementsEnum m n hm hn r0)
                (hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩) := by
              change finsetLexLT (cardThreeEnum (hexFirstBlockComplements m n hm hn)
                  (hexEta m n - hexBeta m n) (card_hexFirstBlockComplements hm hn) r0)
                (hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩)
              rw [hr0]
              have heq_j : hexFirstBlockComplementsEnum m n hm hn ⟨j.1, hj_first⟩ = Sj := by
                dsimp only [Sj, hexShellingOrderComplements]; rw [dite_eq_left hj_first]
              rw [heq_j, hSj_eq]
              exact hSj_eq ▸ hlex
            exact Fin.mk_lt_mk.mp ((cardThreeEnum_lt_iff h3_first).mpr hlex')
          exact hmk_witness hlam_diff halpha_Sj hr_lt_j hr_comp
        by_cases hN0 : ({j₁, j₂, j₃} : Finset _) = (hexGridGraph m n).neighborFinset lam0
        · obtain ⟨lam1, hlam1_mem⟩ := Finset.exists_mem_ne hdiff_ge2 lam0
          have hlam1_diff := hlam1_mem.1
          have hlam1_ne : lam1 ≠ lam0 := hlam1_mem.2
          have hlam0_v1 : lam0 ∈ hexV1 m n := by
            by_contra hlam0_v2
            rw [not_mem_hexV1_iff_mem_hexV2] at hlam0_v2
            have hj2_v1 : j₂ ∈ hexV1 m n := neighborFinset_subset_hexV1 hlam0_v2 (hN0 ▸ by simp)
            exact lt_asymm hlam0_lt_j2 (lt_of_mem_hexV1_of_mem_hexV2 hj2_v1 hlam0_v2)
          have hdeg3 : (hexGridGraph m n).degree lam0 = 3 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hN0]
            exact Finset.card_eq_three.mpr
              ⟨j₁, j₂, j₃, hj12.ne, (hj12.trans hj23).ne, hj23.ne, rfl⟩
          have h_z_mem : j₃ = hexMaxVertex m n hm hn := by
            by_contra hne_z
            have hz_not_N : hexMaxVertex m n hm hn ∉ (hexGridGraph m n).neighborFinset lam0 := by
              rw [← hN0]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h1 | h2 | h3)
              · exact hne_z (le_antisymm (val_le_hexVertexCount j₃)
                  (by rw [← h1] at hj12; exact (hj12.trans hj23).le))
              · exact hne_z (le_antisymm (val_le_hexVertexCount j₃)
                  (by rw [← h2] at hj23; exact hj23.le))
              · exact hne_z h3.symm
            exact hSj_nrel (isRelocatedCompl_iff_exists_center.mpr
              ⟨lam0, Finset.mem_filter.mpr ⟨hlam0_v1, hdeg3, hz_not_N⟩, hN0⟩)
          have hj2_eq : j₂ = mkHexVertex (hexVertexCount m n - 1)
              (by have := six_le_hexVertexCount hm hn; omega) (by omega) := by
            have hmem3 := (degree_eq_three_iff_of_mem_hexV1 hn hlam0_v1).mp hdeg3
            have hz_in : hexMaxVertex m n hm hn ∈ (hexGridGraph m n).neighborFinset lam0 := by
              rw [← hN0, h_z_mem]; simp
            rw [SimpleGraph.mem_neighborFinset,
              adj_iff_hexDirAdj_of_mem hlam0_v1 (hexMaxVertex_mem_hexV2 hm hn),
              val_hexMaxVertex] at hz_in
            have hnm : n * m = m * n := Nat.mul_comm n m
            have h2mn : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
            have hZ : hexVertexCount m n = 2 * m + 2 * n + 2 * (m * n) := by
              rw [hexVertexCount_def, h2mn]
            have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
            have hlam0_eq : lam0.1 = m + n + m * n - 1 := by
              rcases hmem3 with he4 | ⟨hlo, hhi⟩
              · exfalso
                have hb4 := bounds_of_mem_hexE4Indices he4
                rcases hz_in with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              · rw [hnm] at hlo hhi
                rcases hz_in with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨he4', h⟩
                · omega
                · omega
                · omega
                · exfalso; have hb4 := bounds_of_mem_hexE4Indices he4'; omega
            have hm2 : 2 ≤ m := by
              rcases hmem3 with he4 | ⟨hlo, hhi⟩
              · exfalso
                have hb4 := bounds_of_mem_hexE4Indices he4
                omega
              · omega
            have himg : ((hexGridGraph m n).neighborFinset lam0).image Subtype.val =
                {lam0.1 + (n + n * m), lam0.1 + (m + n + m * n),
                  lam0.1 + (m + n + m * n + 1)} := by
              rw [image_val_neighborFinset_of_mem_hexV1' hlam0_v1]
              ext y
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
                Finset.mem_singleton]
              have hlam0_lo : 1 ≤ lam0.1 := one_le_val lam0
              constructor
              · rintro ⟨_, hd⟩
                rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨he4, _⟩
                · right; left; rfl
                · left; rfl
                · right; right; rfl
                · exfalso; have := bounds_of_mem_hexE4Indices he4; omega
              · rintro (rfl | rfl | rfl)
                · refine ⟨⟨by omega, le_trans (by omega) hZ.ge⟩,
                    Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)⟩
                · refine ⟨⟨by omega, le_trans (by omega) hZ.ge⟩,
                    Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), rfl⟩⟩
                · refine ⟨⟨by omega, le_trans (by omega) hZ.ge⟩,
                    Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨hlam0_lo, by omega⟩, rfl⟩))⟩
            rw [← hN0, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at himg
            have hj2_mem_img : j₂.1 ∈ ({lam0.1 + (n + n * m), lam0.1 + (m + n + m * n),
                lam0.1 + (m + n + m * n + 1)} : Finset ℕ) := himg ▸ by simp
            have hj1_mem_img : j₁.1 ∈ ({lam0.1 + (n + n * m), lam0.1 + (m + n + m * n),
                lam0.1 + (m + n + m * n + 1)} : Finset ℕ) := himg ▸ by simp
            have hj1_lt_j2 : j₁.1 < j₂.1 := hj12
            have hj2_lt_j3 : j₂.1 < j₃.1 := hj23
            have hj3_val : j₃.1 = hexVertexCount m n := h_z_mem ▸ rfl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj2_mem_img hj1_mem_img
            apply Subtype.ext
            rw [val_mkHexVertex]
            omega
          have hlam1_lt_j2 : lam1 < j₂ := by
            have hlam1_lt_j3 : lam1 < j₃ := h_z_mem ▸ lt_of_le_of_ne (le_hexMaxVertex lam1)
              (fun h ↦ (Finset.mem_sdiff.mp hlam1_diff).2 (hSj_eq ▸ by simp [h, h_z_mem]))
            have hlam1_ne_j2 : lam1 ≠ j₂ := fun h ↦ (Finset.mem_sdiff.mp hlam1_diff).2
              (hSj_eq ▸ by simp [h])
            change lam1.1 < j₂.1
            have : lam1.1 < j₃.1 := hlam1_lt_j3
            have : j₂.1 = hexVertexCount m n - 1 := congrArg Subtype.val hj2_eq
            have : j₃.1 = hexVertexCount m n := h_z_mem ▸ rfl
            have : lam1.1 ≠ j₂.1 := fun h ↦ hlam1_ne_j2 (Subtype.ext h)
            omega
          have hneN1 : {j₁, j₂, j₃} ≠ (hexGridGraph m n).neighborFinset lam1 := fun h ↦ by
            have hsubN : ({j₁, j₂} : Finset _) ⊆ (hexGridGraph m n).neighborFinset lam0 ∩
                (hexGridGraph m n).neighborFinset lam1 := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rw [Finset.mem_inter, ← hN0, ← h]
              rcases hy with rfl | rfl <;> simp
            have hle :=
              (Finset.card_le_card hsubN).trans (card_common_neighbors_le_one hlam1_ne.symm)
            rw [Finset.card_pair hj12.ne] at hle
            omega
          exact choose_good lam1 hlam1_diff hlam1_lt_j2 hneN1
        · exact choose_good lam0 hlam0_mem hlam0_lt_j2 hN0
    · have hj_rel : ¬ j.1 < hexEta m n - hexBeta m n := hj_first
      let kj : Fin (hexBeta m n) := ⟨j.1 - (hexEta m n - hexBeta m n), by
        have := hexBeta_le_hexEta hm hn; have := j.2; omega⟩
      have hSj_rel : Sj = hexRelocatedCompl m n hm hn kj := by
        dsimp only [Sj, hexShellingOrderComplements]; rw [dite_eq_right hj_rel]
      let c := hexRelocatedCenterEnum m n hm hn kj
      have hc_mem : c ∈ hexRelocatedCenters m n hm hn :=
        (hexRelocatedCenters m n hm hn).orderEmbOfFin_mem (card_hexRelocatedCenters hm hn) kj
      have hSj_eq_N : {j₁, j₂, j₃} = (hexGridGraph m n).neighborFinset c :=
        hSj_eq.symm.trans (hSj_rel.trans (hexRelocatedCompl_def hm hn kj))
      by_cases hi_first : i.1 < hexEta m n - hexBeta m n
      · have hSdiff_ne : (Si \ Sj).Nonempty :=
          (sdiff_nonempty_of_ne_of_card_eq (hSi3.trans hSj3.symm) hSi_ne_Sj).1
        have hlam_ex : ∃ lam ∈ Si \ Sj, lam ≠ c := by
          by_contra hnone
          push Not at hnone
          have hcard_diff : (Si \ Sj).card = 1 := le_antisymm
            ((Finset.card_le_card (fun y hy ↦ Finset.mem_singleton.mpr (hnone y hy))).trans
              (by simp)) (Finset.card_pos.mpr hSdiff_ne)
          have hmem_c : c ∈ Si := by
            obtain ⟨y, hy⟩ := hSdiff_ne
            exact (hnone y hy) ▸ (Finset.mem_sdiff.mp hy).1
          have hinter_card : (Si ∩ Sj).card = 2 := by
            have := Finset.card_sdiff_add_card_inter Si Sj; omega
          obtain ⟨u, w, huw, hinter_eq⟩ := Finset.card_eq_two.mp hinter_card
          have hu_in : u ∈ Si ∩ Sj := by rw [hinter_eq]; simp
          have hw_in : w ∈ Si ∩ Sj := by rw [hinter_eq]; simp
          have hcu : (hexGridGraph m n).Adj c u := (SimpleGraph.mem_neighborFinset _ _ _).mp
            (hSj_eq_N ▸ hSj_eq ▸ (Finset.mem_inter.mp hu_in).2)
          have hcw : (hexGridGraph m n).Adj c w := (SimpleGraph.mem_neighborFinset _ _ _).mp
            (hSj_eq_N ▸ hSj_eq ▸ (Finset.mem_inter.mp hw_in).2)
          have hnot_uw : ¬ (hexGridGraph m n).Adj u w := fun hadj ↦
            (hSj_rel ▸ isIndepSet_hexRelocatedCompl kj)
              (Finset.mem_inter.mp hu_in).2 (Finset.mem_inter.mp hw_in).2 huw hadj
          have hSi_eq : Si = {u, c, w} := (Finset.eq_of_subset_of_card_le (by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact (Finset.mem_inter.mp hu_in).1
            · exact hmem_c
            · exact (Finset.mem_inter.mp hw_in).1) (by
            rw [Finset.card_eq_three.mpr ⟨u, c, w, hcu.symm.ne, huw, hcw.ne, rfl⟩, hSi3])).symm
          rcases lt_or_gt_of_ne huw with hlt | hgt
          · exact hSi_np3 (isHexInducedP3_iff_exists_endpoints.mpr
              ⟨u, c, w, hlt, hSi_eq, hcu.symm, hcw, hnot_uw⟩)
          · exact hSi_np3 (isHexInducedP3_iff_exists_endpoints.mpr
              ⟨w, c, u, hgt, by
                ext y; simp only [hSi_eq, Finset.mem_insert, Finset.mem_singleton]; tauto,
                hcw.symm, hcu, fun h ↦ hnot_uw h.symm⟩)
        obtain ⟨lam, hlam_diff, hlam_ne_c⟩ := hlam_ex
        have hlam_nSj : lam ∉ ({j₁, j₂, j₃} : Finset _) :=
          hSj_eq ▸ (Finset.mem_sdiff.mp hlam_diff).2
        obtain ⟨alpha, halpha_mem, hnp3, hnrel⟩ :=
          shelling_relocated_step hj12 hj23 hlam_nSj hc_mem hSj_eq_N hlam_ne_c
        have halpha_Sj : alpha ∈ Sj := hSj_eq ▸ halpha_mem
        have hSr_card : (insert lam (Sj.erase alpha)).card = 3 := by
          rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp hlam_diff).2
            (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem halpha_Sj, hSj3]
        have hSr_mem : insert lam (Sj.erase alpha) ∈ hexFirstBlockComplements m n hm hn :=
          Finset.mem_filter.mpr
            ⟨mem_hexCutComplements_iff.mpr ⟨hSr_card, by rw [hSj_eq]; exact hnp3⟩,
             by rw [hSj_eq]; exact hnrel⟩
        obtain ⟨r0, hr0⟩ := exists_cardThreeEnum_eq
          (hk := card_hexFirstBlockComplements hm hn) hSr_mem
        let r : Fin (hexEta m n) := ⟨r0.1, lt_of_lt_of_le r0.2 (Nat.sub_le _ _)⟩
        have hr_comp : hexShellingOrderComplements m n hm hn r = insert lam (Sj.erase alpha) := by
          dsimp only [hexShellingOrderComplements]; rw [dite_eq_left r0.2]; exact hr0
        exact hmk_witness hlam_diff halpha_Sj
          (Fin.mk_lt_mk.mpr (lt_of_lt_of_le r0.2 (not_lt.mp hj_rel))) hr_comp
      · let ki : Fin (hexBeta m n) := ⟨i.1 - (hexEta m n - hexBeta m n), by
          have := hexBeta_le_hexEta hm hn; have := i.2; omega⟩
        have hki_lt_kj : ki < kj := Fin.mk_lt_mk.mpr (by omega)
        have hSi_rel : Si = hexRelocatedCompl m n hm hn ki := by
          dsimp only [Si, hexShellingOrderComplements]; rw [dite_eq_right hi_first]
        have hlex : finsetLexLT Si Sj := by
          rw [hSi_rel, hSj_rel]
          exact hexRelocatedCompl_strictMono_finsetLexLT hki_lt_kj
        by_cases hcard2 : (Si ∩ Sj).card = 2
        · exact card2_step hcard2
        · obtain ⟨hSdiff_ne, hlam_lt_j2⟩ := min_sdiff_lt_mid_of_not_card_inter_two
            hSi3 hSj3 hj12 hj23 hSj_eq hlex hcard2 hSi_ne_Sj
          let lam := (Si \ Sj).min' hSdiff_ne
          have hlam_diff : lam ∈ Si \ Sj := Finset.min'_mem (Si \ Sj) hSdiff_ne
          have hlam_v2 : lam ∈ hexV2 m n :=
            (hSi_rel ▸ hexRelocatedCompl_subset_hexV2 ki) (Finset.mem_sdiff.mp hlam_diff).1
          have hlam_ne_c : lam ≠ c := fun h ↦ Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
            (mem_hexRelocatedCenters_iff.mp hc_mem).1 (h ▸ hlam_v2)
          have hsub_v2 : Sj ⊆ hexV2 m n := hSj_rel ▸ hexRelocatedCompl_subset_hexV2 kj
          have hj1_v2 : j₁ ∈ hexV2 m n := hsub_v2 (hSj_eq ▸ by simp)
          have hj2_v2 : j₂ ∈ hexV2 m n := hsub_v2 (hSj_eq ▸ by simp)
          have hj3_v2 : j₃ ∈ hexV2 m n := hsub_v2 (hSj_eq ▸ by simp)
          have hj2_Sj : j₂ ∈ Sj := hSj_eq ▸ by simp
          have hlam_nSj : lam ∉ Sj := (Finset.mem_sdiff.mp hlam_diff).2
          have hSr_eq : insert lam (Sj.erase j₂) = {lam, j₁, j₃} := by
            rw [hSj_eq]
            exact (insert_erase_eq_triple (lam := lam) hj12.ne (hj12.trans hj23).ne hj23.ne).2
          have hSr_sub_v2 : insert lam (Sj.erase j₂) ⊆ hexV2 m n := by
            rw [hSr_eq]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have hSr_np3 : ¬ IsHexInducedP3 m n (insert lam (Sj.erase j₂)) := fun hp3 ↦ by
            rcases isHexInducedP3_iff_exists_endpoints.mp hp3 with ⟨a, mid, _, _, hseq, ham, _, _⟩
            exact isIndepSet_hexV2 m n (hSr_sub_v2 (hseq ▸ by simp))
              (hSr_sub_v2 (hseq ▸ by simp)) ham.ne ham
          have hSr_nrel : ¬ IsRelocatedCompl m n hm hn (insert lam (Sj.erase j₂)) := by
            rw [hSr_eq]
            have hlam_ne1 : lam ≠ j₁ := fun h ↦ hlam_nSj (hSj_eq ▸ by simp [h])
            rcases lt_or_gt_of_ne hlam_ne1 with hlt1 | hgt1
            · exact not_isRelocatedCompl_of_gap hlt1 (hj12.trans hj23)
                (by have : j₁.1 < j₂.1 := hj12; have : j₂.1 < j₃.1 := hj23; omega)
            · rw [Finset.insert_comm lam j₁ {j₃}]
              exact not_isRelocatedCompl_of_gap hgt1 (hlam_lt_j2.trans hj23)
                (by have : lam.1 < j₂.1 := hlam_lt_j2; have : j₂.1 < j₃.1 := hj23; omega)
          have hSr_card : (insert lam (Sj.erase j₂)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hlam_nSj (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hj2_Sj, hSj3]
          have hSr_mem : insert lam (Sj.erase j₂) ∈ hexFirstBlockComplements m n hm hn :=
            Finset.mem_filter.mpr ⟨mem_hexCutComplements_iff.mpr ⟨hSr_card, hSr_np3⟩, hSr_nrel⟩
          obtain ⟨r0, hr0⟩ := exists_cardThreeEnum_eq
            (hk := card_hexFirstBlockComplements hm hn) hSr_mem
          let r : Fin (hexEta m n) := ⟨r0.1, lt_of_lt_of_le r0.2 (Nat.sub_le _ _)⟩
          have hr_comp : hexShellingOrderComplements m n hm hn r = insert lam (Sj.erase j₂) := by
            dsimp only [hexShellingOrderComplements]; rw [dite_eq_left r0.2]; exact hr0
          exact hmk_witness hlam_diff hj2_Sj
            (Fin.mk_lt_mk.mpr (lt_of_lt_of_le r0.2 (not_lt.mp hj_rel))) hr_comp

/-- For all $m, n \ge 1$, the $3$-cut complex $\Delta_3(H_{1 \times m \times n})$ is shellable of
dimension $2m + 2n + 2mn - 4$. -/
theorem isShellable_hexThreeCutComplex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexThreeCutComplex m n hm hn).IsShellable (hexVertexCount m n - 4) :=
  AbstractSimplicialComplex.isShellable_iff.mpr
    ⟨hexEta m n, hexShellingOrder m n hm hn, isShellingOrder_hexShellingOrder hm hn,
      toPreAbstractSimplicialComplex_hexThreeCutComplex_eq_ofFacets hm hn⟩

end Papers.arxiv_2512_21755

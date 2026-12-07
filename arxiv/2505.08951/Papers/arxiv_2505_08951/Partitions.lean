module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Asensio, Yuval Filmus, Ignacio
   García-Marco, Kolja Knauer, "Sensitivity and Hamming graphs", arXiv:2505.08951v1,
   https://arxiv.org/abs/2505.08951v1, DOI: https://doi.org/10.1002/jgt.70034. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08951.Defs

/-!
# Imbalanced Low-Degree Partitions and Sensitivity of Hamming Graphs

This module formalizes Sections 1–2 of Asensio, Filmus, García-Marco, and Knauer, *Sensitivity and
Hamming graphs* (`arXiv:2505.08951v1`): exact sensitivity of $H(n, m)$, the degree-$1$ balanced/odd
partition construction (`prop_firstConstruction`), Figure 1 $H(3, 4)$ verification, complete-graph
partitions (`lm_complete`), the partition lifting lemma (`lm_lifting`), the main imbalanced
partition theorem (`thm_imbalancedPartitions`), and counterexamples to the unrounded printed
$d \ge n$ branch.

## Main declarations

- **Degree-$1$ construction & $\sigma(H(n, m))$**: `Papers.arxiv_2505_08951.supportCoords`,
  `Papers.arxiv_2505_08951.firstConstructionColor`,
  `Papers.arxiv_2505_08951.firstConstructionPartition`,
  `Papers.arxiv_2505_08951.prop_firstConstruction`,
  `Papers.arxiv_2505_08951.graphSensitivity_uniformHammingGraph`,
  `Papers.arxiv_2505_08951.firstConstruction_three_four_witness`.
- **Complete-graph & lifted partitions**: `Papers.arxiv_2505_08951.completePartition`,
  `Papers.arxiv_2505_08951.lm_complete`, `Papers.arxiv_2505_08951.lm_complete_top`,
  `Papers.arxiv_2505_08951.lm_lifting`.
- **Main theorem & $d \ge n$ counterexamples**:
  `Papers.arxiv_2505_08951.thm_imbalancedPartitions`,
  `Papers.arxiv_2505_08951.thm_imbalancedPartitions_even`,
  `Papers.arxiv_2505_08951.thm_imbalancedPartitions_odd`,
  `Papers.arxiv_2505_08951.thm_imbalancedPartitions_of_ge`,
  `Papers.arxiv_2505_08951.thm_imbalancedPartitions_of_ge_exact`,
  `Papers.arxiv_2505_08951.not_exists_hammingPartition_printed_ge_three_one_one`,
  `Papers.arxiv_2505_08951.not_exists_hammingPartition_printed_ge_three_one_three`.

## Source correspondence

Sections 1–2 of `main2.tex`: `main2.tex:72-76` ($\sigma(H(n, m))$),
`main2.tex:86-90, 348-354`, `main2.tex:127-186`, `main2.tex:304-314`, `main2.tex:320-333`. See
`README.md` (`## Formalization Notes`) for the integer-rounding and $d \ge m n$ ceiling note on
the $d \ge n$ branch of Theorem 1.1.
-/

public section

namespace Papers.arxiv_2505_08951

open _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Imbalanced Partitions of Maximum Degree $1$ and Hamming Graph Sensitivity -/

/-- Nonzero coordinate support `{j : Fin n | (x j).1 ≠ 0}` of a word `x : Fin n → Fin m`. -/
def supportCoords {n m : ℕ} (x : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (x j).1 ≠ 0

/-- Vertex coloring underlying the degree-$1$ imbalanced partition of $H(n, m)$ (`1 ≤ m`):
the zero word `0^n` receives color `0`, and any nonzero word `x` with last nonzero coordinate `p`
receives color `((∑_{j < p} x_j) + ⌊(x_p + 1) / 2⌋) mod m`. -/
def firstConstructionColor (n m : ℕ) (hm : 1 ≤ m) (x : Fin n → Fin m) : Fin m :=
  if h : (supportCoords x).Nonempty then
    let p := (supportCoords x).max' h
    ⟨((∑ j ∈ Finset.univ.filter (· < p), (x j).1) + ((x p).1 + 1) / 2) % m, Nat.mod_lt _ hm⟩
  else ⟨0, hm⟩

private lemma firstConstructionColor_val_pos {n m : ℕ} (hm : 1 ≤ m)
    {x : Fin n → Fin m} (hx : (supportCoords x).Nonempty) :
    (firstConstructionColor n m hm x).1 =
      ((∑ j ∈ Finset.univ.filter (· < (supportCoords x).max' hx), (x j).1) +
        ((x ((supportCoords x).max' hx)).1 + 1) / 2) % m := by
  rw [firstConstructionColor, dite_eq_left_of_eq_true (eq_true hx)]

private lemma firstConstructionColor_eq_fin_sum {n m : ℕ} (hm : 1 ≤ m) [NeZero m]
    {x : Fin n → Fin m} (hx : (supportCoords x).Nonempty) :
    firstConstructionColor n m hm x =
      (∑ j ∈ Finset.univ.filter (· < (supportCoords x).max' hx), x j) +
        ⟨(((x ((supportCoords x).max' hx)).1 + 1) / 2) % m, Nat.mod_lt _ hm⟩ := by
  apply Fin.ext; rw [firstConstructionColor_val_pos hm hx, Fin.val_add, fin_val_sum_mod,
    Nat.add_mod_mod, Nat.mod_add_mod]

private lemma firstConstructionColor_neg {n m : ℕ} (hm : 1 ≤ m)
    {x : Fin n → Fin m} (hx : ¬ (supportCoords x).Nonempty) :
    firstConstructionColor n m hm x = ⟨0, hm⟩ := by
  rw [firstConstructionColor, dite_eq_right_of_eq_false (eq_false hx)]

/-- The degree-$1$ $m$-part partition of $H(n, m)$ (`1 ≤ m`) from `firstConstructionColor`. -/
def firstConstructionPartition (n m : ℕ) (hm : 1 ≤ m) : HammingPartition n m :=
  HammingPartition.ofColoring (firstConstructionColor n m hm)

/-- Definitional expansion of `firstConstructionPartition`. -/
theorem firstConstructionPartition_def (n m : ℕ) (hm : 1 ≤ m) :
    firstConstructionPartition n m hm =
      HammingPartition.ofColoring (firstConstructionColor n m hm) := by
  rfl

private lemma supportCoords_empty_iff {n m : ℕ} {hm : 1 ≤ m} {x : Fin n → Fin m} :
    ¬ (supportCoords x).Nonempty ↔ x = fun _ ↦ ⟨0, hm⟩ := by
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
  simp only [supportCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun h ↦ funext fun j ↦ Fin.ext (h j), fun h j ↦ by rw [h]⟩

private lemma firstConstructionColor_ne_zero_of_adj_zero {n m : ℕ} (hm : 2 ≤ m)
    {y : Fin n → Fin m} (hadj : (uniformHammingGraph n m).Adj (fun _ ↦ ⟨0, by omega⟩) y) :
    firstConstructionColor n m (by omega) y ≠ ⟨0, by omega⟩ := by
  obtain ⟨q, hne, heq⟩ := uniformHammingGraph_adj.mp hadj
  have hq_nz : (y q).1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0.symm)
  have hq_pos : 1 ≤ (y q).1 := Nat.pos_of_ne_zero hq_nz
  have hsupp : supportCoords y = {q} := by
    ext j; simp only [supportCoords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hjq ↦ hj (congrArg Fin.val (heq j hjq).symm),
      fun hj ↦ hj ▸ hq_nz⟩
  have hne_supp : (supportCoords y).Nonempty := ⟨q, by simp [hsupp]⟩
  have hp : (supportCoords y).max' hne_supp = q := by simp [hsupp]
  have hsum0 : ∑ j ∈ Finset.univ.filter (· < q), (y j).1 = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      congrArg Fin.val (heq j (ne_of_lt (Finset.mem_filter.mp hj).2)).symm
  intro hcol; have hval : (firstConstructionColor n m (by omega) y).1 = 0 := congrArg Fin.val hcol
  rw [firstConstructionColor_val_pos (by omega) hne_supp, hp, hsum0, zero_add,
    Nat.mod_eq_of_lt (by have := (y q).2; omega)] at hval
  have := (y q).2; omega

private lemma not_lt_max_support_of_adj_same_color {n m : ℕ} (hm : 2 ≤ m)
    {x y : Fin n → Fin m} (hx : (supportCoords x).Nonempty) (hy : (supportCoords y).Nonempty)
    (hadj : (uniformHammingGraph n m).Adj x y)
    (hcol : firstConstructionColor n m (by omega) x = firstConstructionColor n m (by omega) y) :
    ¬ ((supportCoords x).max' hx < (supportCoords y).max' hy) := by
  let _ : NeZero m := ⟨by omega⟩; intro hlt
  set px := (supportCoords x).max' hx; set py := (supportCoords y).max' hy
  obtain ⟨q, _, heq_q⟩ := uniformHammingGraph_adj.mp hadj
  have hx_py : (x py).1 = 0 := by_contra fun hnz ↦ not_le_of_gt hlt
    (Finset.le_max' _ py (Finset.mem_filter.mpr ⟨Finset.mem_univ py, hnz⟩))
  have hy_py : (y py).1 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hy)).2
  have hq_eq : q = py := by_contra fun hq_ne ↦ hy_py (by rw [← heq_q py (Ne.symm hq_ne), hx_py])
  have hsum_y : ∑ j ∈ Finset.univ.filter (· < py), y j =
      (∑ j ∈ Finset.univ.filter (· < px), x j) + x px := by
    have hxy : ∑ j ∈ Finset.univ.filter (· < py), y j = ∑ j ∈ Finset.univ.filter (· < py), x j :=
      Finset.sum_congr rfl fun j hj ↦ (heq_q j (hq_eq ▸ ne_of_lt (Finset.mem_filter.mp hj).2)).symm
    rw [hxy, ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ px, hlt⟩)]
    have hsplit : ((Finset.univ.filter (· < py)).erase px) =
        (Finset.univ.filter (· < px)) ∪ (Finset.univ.filter fun j ↦ px < j ∧ j < py) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.univ.filter (· < px))
        (Finset.univ.filter fun j : Fin n ↦ px < j ∧ j < py) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
    have hzero_mid : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ px < j ∧ j < py), x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Fin.ext <| by_contra fun hnz ↦
        not_le_of_gt (Finset.mem_filter.mp hj).2.1
          (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
    rw [hsplit, Finset.sum_union hdisj, hzero_mid, add_zero, add_comm]
  have hfeq := (firstConstructionColor_eq_fin_sum (by omega) hx).symm.trans
    (hcol.trans (firstConstructionColor_eq_fin_sum (by omega) hy))
  change (∑ j ∈ Finset.univ.filter (· < px), x j) + ⟨(((x px).1 + 1) / 2) % m, _⟩ =
    (∑ j ∈ Finset.univ.filter (· < py), y j) + ⟨(((y py).1 + 1) / 2) % m, _⟩ at hfeq
  rw [hsum_y, add_assoc] at hfeq
  have hrem := congrArg Fin.val (add_left_cancel hfeq)
  simp only [Fin.val_add, Nat.add_mod_mod] at hrem
  have hb_nz : (x px).1 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hx)).2
  have hb_lt := (x px).2; have hc_lt := (y py).2
  set δ := (x px).1 - ((x px).1 + 1) / 2
  have hmod0 : (δ + ((y py).1 + 1) / 2) % m = 0 := by
    have hz := (ZMod.natCast_eq_natCast_iff' (((x px).1 + 1) / 2)
      ((x px).1 + ((y py).1 + 1) / 2) m).mpr hrem
    rw [show (x px).1 + ((y py).1 + 1) / 2 =
      (((x px).1 + 1) / 2) + (δ + ((y py).1 + 1) / 2) by omega, Nat.cast_add] at hz
    have h0 : ((0 : ℕ) : ZMod m) = ((δ + ((y py).1 + 1) / 2 : ℕ) : ZMod m) :=
      add_left_cancel (a := ((((x px).1 + 1) / 2 : ℕ) : ZMod m)) (by simpa using hz)
    simpa using ((ZMod.natCast_eq_natCast_iff' 0 (δ + ((y py).1 + 1) / 2) m).mp h0).symm
  rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega

/-- For all `1 ≤ m`, `firstConstructionPartition n m hm` has maximum degree at most `1`. -/
theorem firstConstructionPartition_maxDegree_le_one {n m : ℕ} (hm : 1 ≤ m) :
    (firstConstructionPartition n m hm).maxDegree ≤ 1 := by
  rw [firstConstructionPartition_def, HammingPartition.maxDegree_ofColoring_le_iff]; intro x
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [uniformHammingGraph_eq_bot_iff.mpr (Or.inr le_rfl)]
  · let _ : NeZero m := ⟨by omega⟩
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨hadj₁, hcol₁⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hadj₂, hcol₂⟩ := Finset.mem_filter.mp hy₂
    rw [mem_neighborFinset] at hadj₁ hadj₂
    by_cases hx : (supportCoords x).Nonempty
    · have hy_ne : ∀ {y : Fin n → Fin m}, (uniformHammingGraph n m).Adj x y →
          firstConstructionColor n m hm y = firstConstructionColor n m hm x →
          (supportCoords y).Nonempty := fun {y} hadj hcol ↦ by_contra fun hy_0 ↦
        firstConstructionColor_ne_zero_of_adj_zero hm2
          (supportCoords_empty_iff (hm := hm).mp hy_0 ▸ hadj.symm)
          (hcol.symm.trans (firstConstructionColor_neg hm hy_0))
      set p := (supportCoords x).max' hx
      have hcoord_eq : ∀ y : Fin n → Fin m, (hy : (supportCoords y).Nonempty) →
          (uniformHammingGraph n m).Adj x y →
          firstConstructionColor n m hm y = firstConstructionColor n m hm x →
          (∀ j ≠ p, y j = x j) ∧ ((y p).1 + 1) / 2 = ((x p).1 + 1) / 2 := by
        intro y hy hadj hcol
        have hpy : (supportCoords y).max' hy = p := le_antisymm
          (not_lt.mp (not_lt_max_support_of_adj_same_color hm2 hx hy hadj hcol.symm))
          (not_lt.mp (not_lt_max_support_of_adj_same_color hm2 hy hx hadj.symm hcol))
        obtain ⟨q, hne_q, heq_q⟩ := uniformHammingGraph_adj.mp hadj
        have hfeq := (firstConstructionColor_eq_fin_sum hm hy).symm.trans
          (hcol.trans (firstConstructionColor_eq_fin_sum hm hx))
        rw [hpy] at hfeq
        obtain rfl : q = p := by
          rcases lt_trichotomy q p with hlt | hqp | hgt
          · exfalso; rw [(heq_q p (ne_of_gt hlt)).symm] at hfeq
            have hsum_eq := add_right_cancel hfeq
            have hq_mem : q ∈ Finset.univ.filter (· < p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩
            rw [← Finset.add_sum_erase _ _ hq_mem, ← Finset.add_sum_erase _ (fun j ↦ x j) hq_mem,
              Finset.sum_congr rfl fun j hj ↦ (heq_q j (Finset.ne_of_mem_erase hj)).symm] at hsum_eq
            exact hne_q (add_right_cancel hsum_eq).symm
          · exact hqp
          · exfalso
            have hx_q : (x q).1 = 0 := by_contra fun hnz ↦ not_le_of_gt hgt
              (Finset.le_max' _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnz⟩))
            have hy_q : (y q).1 = 0 := by_contra fun hnz ↦ not_le_of_gt hgt
              (hpy ▸ Finset.le_max' _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnz⟩))
            exact hne_q (Fin.ext (hx_q.trans hy_q.symm))
        have hall : ∀ j ≠ p, y j = x j := fun j hj ↦ (heq_q j hj).symm
        refine ⟨hall, ?_⟩
        rw [Finset.sum_congr rfl fun j hj ↦ hall j (ne_of_lt (Finset.mem_filter.mp hj).2)] at hfeq
        have hdiv := congrArg Fin.val (add_left_cancel hfeq); dsimp only at hdiv
        rwa [Nat.mod_eq_of_lt (by have := (y p).2; omega),
          Nat.mod_eq_of_lt (by have := (x p).2; omega)] at hdiv
      obtain ⟨hall₁, hdiv₁⟩ := hcoord_eq y₁ (hy_ne hadj₁ hcol₁) hadj₁ hcol₁
      obtain ⟨hall₂, hdiv₂⟩ := hcoord_eq y₂ (hy_ne hadj₂ hcol₂) hadj₂ hcol₂
      have hval₁_ne : (y₁ p).1 ≠ (x p).1 := fun h ↦
        (uniformHammingGraph n m).ne_of_adj hadj₁ (funext fun j ↦
          if hjp : j = p then hjp ▸ Fin.ext h.symm else (hall₁ j hjp).symm)
      have hval₂_ne : (y₂ p).1 ≠ (x p).1 := fun h ↦
        (uniformHammingGraph n m).ne_of_adj hadj₂ (funext fun j ↦
          if hjp : j = p then hjp ▸ Fin.ext h.symm else (hall₂ j hjp).symm)
      have hyp_eq : y₁ p = y₂ p := Fin.ext (by omega)
      funext j; exact if hjp : j = p then hjp ▸ hyp_eq else (hall₁ j hjp).trans (hall₂ j hjp).symm
    · exact False.elim (firstConstructionColor_ne_zero_of_adj_zero hm2
        (supportCoords_empty_iff (hm := hm).mp hx ▸ hadj₁)
        (hcol₁.trans (firstConstructionColor_neg hm hx)))

/-- Maximum degree at most `1` of the subgraph induced on part `1` of
`firstConstructionPartition n m` (`3 ≤ m`), exported for Section 3. -/
theorem maxDegree_induce_firstConstructionPartition_part_one_le_one {n m : ℕ} (hm : 3 ≤ m) :
    ((uniformHammingGraph n m).induce
      (((firstConstructionPartition n m (by omega)).parts ⟨1, by omega⟩) :
        Set (Fin n → Fin m))).maxDegree ≤ 1 :=
  HammingPartition.maxDegree_le_iff.mp
    (firstConstructionPartition_maxDegree_le_one (by omega)) ⟨1, by omega⟩

private lemma card_posTail_firstConstructionColor {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (i : Fin m) :
    ((Finset.univ : Finset (Fin n → Fin m)).filter fun x ↦
      (∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0) ∧
        firstConstructionColor n m (by omega) x = i).card = m ^ (n - 1) - 1 := by
  let _ : NeZero m := ⟨by omega⟩; set j₀ : Fin n := ⟨0, hn⟩
  set T := (Finset.univ : Finset (Fin n → Fin m)).filter fun x ↦ ∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0
  have hT_card : T.card = m * (m ^ (n - 1) - 1) := by
    have himg : Tᶜ = (Finset.univ : Finset (Fin m)).image
        (fun a : Fin m ↦ Function.update (0 : Fin n → Fin m) j₀ a) := by
      ext x; simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_not, Finset.mem_image]
      refine ⟨fun hall ↦ ⟨x j₀, funext fun j ↦ ?_⟩, fun ⟨a, hxa⟩ j hj1 ↦ ?_⟩
      · by_cases hj : j = j₀
        · subst hj; simp
        · have hj1 : 1 ≤ j.1 := by have hne : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega
          rw [Function.update_of_ne hj]; exact (Fin.ext (hall j hj1)).symm
      · rw [← hxa, Function.update_of_ne (fun h ↦ by simp [h, j₀] at hj1)]; rfl
    have htot := Finset.card_add_card_compl T
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      himg, Finset.card_image_of_injective _ (Function.update_injective _ j₀), Finset.card_univ,
      Fintype.card_fin] at htot
    have hpow : m ^ n = m * m ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hge1 : 1 ≤ m ^ (n - 1) := Nat.one_le_pow (n - 1) m (by omega)
    rw [hpow] at htot; rw [Nat.mul_sub_left_distrib, mul_one]; omega
  let shift (c : Fin m) (x : Fin n → Fin m) : Fin n → Fin m := Function.update x j₀ (x j₀ + c)
  have hshift_mem : ∀ (c : Fin m) {x : Fin n → Fin m}, x ∈ T → shift c x ∈ T := fun c {x} hx ↦ by
    obtain ⟨j, hj1, hjnz⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj1, ?_⟩
    dsimp [shift]; rwa [Function.update_of_ne (fun h ↦ by simp [h, j₀] at hj1)]
  have hshift_col : ∀ (c : Fin m) {x : Fin n → Fin m}, x ∈ T →
      firstConstructionColor n m (by omega) (shift c x) =
        firstConstructionColor n m (by omega) x + c := fun c {x} hx ↦ by
    obtain ⟨j₁, hj₁_pos, hj₁_nz⟩ := (Finset.mem_filter.mp hx).2
    have hne_x : (supportCoords x).Nonempty :=
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_nz⟩⟩
    have hne_s : (supportCoords (shift c x)).Nonempty := by
      obtain ⟨j₂, _, hj₂_nz⟩ := (Finset.mem_filter.mp (hshift_mem c hx)).2
      exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂_nz⟩⟩
    set p := (supportCoords x).max' hne_x
    have hp_ge1 : 1 ≤ p.1 := hj₁_pos.trans (Finset.le_max' _ j₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_nz⟩))
    have hp_ne0 : p ≠ j₀ := fun h ↦ by simp [h, j₀] at hp_ge1
    have hmax_s : (supportCoords (shift c x)).max' hne_s = p := by
      refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) ?_
      · by_cases hj0 : j = j₀
        · subst hj0; exact Nat.zero_le _
        · have hnz := (Finset.mem_filter.mp hj).2; dsimp [shift] at hnz
          rw [Function.update_of_ne hj0] at hnz
          exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
      · have hnz := (Finset.mem_filter.mp (Finset.max'_mem _ hne_x)).2
        refine Finset.le_max' _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩)
        dsimp [shift]; rwa [Function.update_of_ne hp_ne0]
    have hj₀_lt : j₀ ∈ Finset.univ.filter (· < p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hp_ge1⟩
    rw [firstConstructionColor_eq_fin_sum (by omega) hne_s,
      firstConstructionColor_eq_fin_sum (by omega) hne_x, hmax_s,
      show shift c x p = x p from Function.update_of_ne hp_ne0 _ _,
      ← Finset.add_sum_erase _ _ hj₀_lt, ← Finset.add_sum_erase _ (fun j ↦ x j) hj₀_lt]
    have herase : (∑ j ∈ (Finset.univ.filter (· < p)).erase j₀, shift c x j) =
        ∑ j ∈ (Finset.univ.filter (· < p)).erase j₀, x j :=
      Finset.sum_congr rfl fun j hj ↦ by dsimp [shift]; simp [Finset.ne_of_mem_erase hj]
    rw [herase]; dsimp [shift]; rw [Function.update_self]; abel
  have hcard_eq : ∀ k : Fin m,
      (T.filter fun x ↦ firstConstructionColor n m (by omega) x = k).card =
      (T.filter fun x ↦ firstConstructionColor n m (by omega) x = i).card := fun k ↦ by
    refine Finset.card_bij (fun x _ ↦ shift (i - k) x) ?_ ?_ ?_
    · intro x hx; obtain ⟨hxT, hcol⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hshift_mem (i - k) hxT, by
        rw [hshift_col (i - k) hxT, hcol, add_sub_cancel]⟩
    · intro x₁ _ x₂ _ h
      have hx0 : x₁ j₀ = x₂ j₀ := by simpa [shift] using congrFun h j₀
      funext j
      by_cases hj : j = j₀
      · exact hj ▸ hx0
      · simpa [shift, hj] using congrFun h j
    · intro y hy; obtain ⟨hyT, hcol⟩ := Finset.mem_filter.mp hy
      refine ⟨shift (k - i) y, Finset.mem_filter.mpr ⟨hshift_mem (k - i) hyT, by
        rw [hshift_col (k - i) hyT, hcol, add_sub_cancel]⟩, funext fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj; simp only [shift, Function.update_self]; abel
      · simp [shift, hj]
  have hbi : T = Finset.univ.biUnion
      (fun k : Fin m ↦ T.filter fun x ↦ firstConstructionColor n m (by omega) x = k) := by
    ext x; simp
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun k : Fin m ↦ T.filter fun x ↦ firstConstructionColor n m (by omega) x = k) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  set Fi := T.filter fun x ↦ firstConstructionColor n m (by omega) x = i
  have hmul : m * Fi.card = m * (m ^ (n - 1) - 1) := by
    calc m * Fi.card = ∑ _k : Fin m, Fi.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ k : Fin m, (T.filter fun x ↦ firstConstructionColor n m (by omega) x = k).card :=
          Finset.sum_congr rfl fun k _ ↦ (hcard_eq k).symm
      _ = m * (m ^ (n - 1) - 1) :=
          (Finset.card_biUnion hdisj).symm.trans ((congrArg Finset.card hbi.symm).trans hT_card)
  simpa [Fi, T, Finset.filter_filter] using Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul

private lemma card_filter_half_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun b : Fin m ↦
      (if b.1 = 0 then 0 else (b.1 + 1) / 2) = i.1).card =
      if i.1 = 0 ∨ 2 * i.1 = m then 1 else if 2 * i.1 < m then 2 else 0 := by
  set S := (Finset.univ : Finset (Fin m)).filter fun b : Fin m ↦
    (if b.1 = 0 then 0 else (b.1 + 1) / 2) = i.1
  by_cases hi0 : i.1 = 0
  · rw [show S = {⟨0, by omega⟩} by
      ext b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, hi0]; split_ifs <;> omega]; simp [hi0]
  · by_cases heq : 2 * i.1 = m
    · rw [show S = {⟨m - 1, by omega⟩} by
        ext b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; have := b.2; split_ifs <;> omega]; simp [hi0, heq]
    · by_cases hlt : 2 * i.1 < m
      · let b₁ : Fin m := ⟨2 * i.1 - 1, by omega⟩; let b₂ : Fin m := ⟨2 * i.1, hlt⟩
        have hset : S = {b₁, b₂} := by
          ext b; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]; refine ⟨fun h ↦ ?_, fun hor ↦ ?_⟩
          · split_ifs at h with hb0
            · omega
            · exact (show b.1 = 2 * i.1 - 1 ∨ b.1 = 2 * i.1 by omega).imp Fin.ext Fin.ext
          · rcases hor with rfl | rfl <;> dsimp [b₁, b₂] <;> split_ifs <;> omega
        rw [hset, Finset.card_pair (fun h ↦ by
          have := congrArg Fin.val h; dsimp [b₁, b₂] at this; omega)]; simp [hi0, heq, hlt]
      · rw [show S = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          have hc := (Finset.mem_filter.mp hb).2; have := b.2; split_ifs at hc <;> omega]
        simp [hi0, heq, hlt]

/-- Exact cardinality of every part of `firstConstructionPartition n m` for `2 ≤ m` and `1 ≤ n`. -/
theorem card_firstConstructionPartition_parts {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    ((firstConstructionPartition n m (by omega)).parts i).card =
      if i.1 = 0 ∨ 2 * i.1 = m then m ^ (n - 1)
      else if 2 * i.1 < m then m ^ (n - 1) + 1 else m ^ (n - 1) - 1 := by
  have hm1 : 1 ≤ m := by omega
  set Part := (firstConstructionPartition n m hm1).parts i
  set PosTail := Part.filter fun x ↦ ∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0
  set HeadOnly := Part.filter fun x ↦ ¬ (∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0)
  have hpos_eq : PosTail.card = m ^ (n - 1) - 1 := by
    rw [show PosTail = (Finset.univ : Finset (Fin n → Fin m)).filter fun x ↦
      (∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0) ∧ firstConstructionColor n m hm1 x = i by
        ext x; simp [PosTail, Part, firstConstructionPartition_def, and_comm],
      card_posTail_firstConstructionColor hm hn i]
  set p₀ : Fin n := ⟨0, hn⟩
  have hhead_col : ∀ b : Fin m,
      (firstConstructionColor n m hm1 (fun j ↦ if j = p₀ then b else ⟨0, hm1⟩)).1 =
        if b.1 = 0 then 0 else (b.1 + 1) / 2 := fun b ↦ by
    let x : Fin n → Fin m := fun j ↦ if j = p₀ then b else ⟨0, hm1⟩
    split_ifs with hb0
    · exact congrArg Fin.val <| firstConstructionColor_neg hm1 <|
        (supportCoords_empty_iff (hm := hm1)).mpr <| funext fun j ↦ by
          by_cases hj : j = p₀ <;> simp [hj, Fin.ext_iff, hb0]
    · have hsupp : supportCoords x = {p₀} := by
        ext j; by_cases hj : j = p₀ <;> simp [supportCoords, x, hj, hb0]
      have hne : (supportCoords x).Nonempty := ⟨p₀, by simp [hsupp]⟩
      have hsum0 : ∑ j ∈ Finset.univ.filter (· < p₀), (x j).1 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (Nat.not_lt_zero _)
      rw [firstConstructionColor_val_pos hm1 hne, show (supportCoords x).max' hne = p₀ by
        simp [hsupp], hsum0, zero_add, show (x p₀).1 = b.1 by simp [x],
        Nat.mod_eq_of_lt (by have := b.2; omega)]
  have hhead_eq : HeadOnly.card = ((Finset.univ : Finset (Fin m)).filter fun b : Fin m ↦
      (if b.1 = 0 then 0 else (b.1 + 1) / 2) = i.1).card := by
    refine Finset.card_bij (fun x _ ↦ x p₀) ?_ ?_ ?_
    · intro x hx; obtain ⟨hxP, hno⟩ := Finset.mem_filter.mp hx
      simp only [not_exists, not_and, not_not] at hno
      have hx_eq : x = fun j ↦ if j = p₀ then x p₀ else ⟨0, hm1⟩ := funext fun j ↦ by
        by_cases hj : j = p₀
        · simp [hj]
        · have hj1 : 1 ≤ j.1 := by have hne : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega
          simp [hj, Fin.ext_iff, hno j hj1]
      have hcol : firstConstructionColor n m hm1 x = i := by
        simpa [Part, firstConstructionPartition_def] using hxP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hhead_col (x p₀), ← hx_eq, hcol]⟩
    · intro x₁ hx₁ x₂ hx₂ h0
      have hno₁ := (Finset.mem_filter.mp hx₁).2; have hno₂ := (Finset.mem_filter.mp hx₂).2
      simp only [not_exists, not_and, not_not] at hno₁ hno₂; funext j
      by_cases hj : j = p₀
      · exact hj ▸ h0
      · have hj1 : 1 ≤ j.1 := by have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); omega
        exact Fin.ext ((hno₁ j hj1).trans (hno₂ j hj1).symm)
    · intro b hb; let x : Fin n → Fin m := fun j ↦ if j = p₀ then b else ⟨0, hm1⟩
      have hno : ¬ (∃ j : Fin n, 1 ≤ j.1 ∧ (x j).1 ≠ 0) := by
        rintro ⟨j, hj1, hjnz⟩; simp [x, show j ≠ p₀ from fun h ↦ by simp [h, p₀] at hj1] at hjnz
      refine ⟨x, Finset.mem_filter.mpr ⟨?_, hno⟩, by simp [x]⟩
      simpa [Part, firstConstructionPartition_def] using
        Fin.ext ((hhead_col b).trans (Finset.mem_filter.mp hb).2)
  have hsplit : Part.card = PosTail.card + HeadOnly.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit, hpos_eq, hhead_eq, card_filter_half_eq hm i]
  have := Nat.one_le_pow (n - 1) m hm1; split_ifs <;> omega

/-- For `3 ≤ m` and `1 ≤ n`, part `1` of `firstConstructionPartition n m` has size `m^(n-1) + 1`. -/
theorem card_firstConstructionPartition_part_one {n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ((firstConstructionPartition n m (by omega)).parts ⟨1, by omega⟩).card = m ^ (n - 1) + 1 := by
  rw [card_firstConstructionPartition_parts (by omega) hn ⟨1, by omega⟩]
  simp [show 2 ≠ m by omega, show 2 < m by omega]

private lemma natAbs_card_firstConstruction_sub {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    Int.natAbs
      ((((firstConstructionPartition n m (by omega)).parts i).card : ℤ) - (m : ℤ) ^ (n - 1)) =
      if i.1 = 0 ∨ 2 * i.1 = m then 0 else 1 := by
  rw [card_firstConstructionPartition_parts hm hn i]
  have hpow_pos : 1 ≤ m ^ (n - 1) := Nat.one_le_pow (n - 1) m (by omega)
  split_ifs
  · rw [Nat.cast_pow, sub_self, Int.natAbs_zero]
  · rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_sub_cancel_left]; rfl
  · rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_one,
      show ((m : ℤ) ^ (n - 1) - 1) - (m : ℤ) ^ (n - 1) = -1 by ring]; rfl

/-- Exact imbalance `m - 2` of `firstConstructionPartition n m` when `m ≥ 2` is even, `n ≥ 1`. -/
theorem firstConstructionPartition_imbalance_even {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (heven : Even m) : (firstConstructionPartition n m (by omega)).imbalance = m - 2 := by
  rw [HammingPartition.imbalance_def]; simp_rw [natAbs_card_firstConstruction_sub hm hn]
  obtain ⟨k, rfl⟩ := heven
  let i₀ : Fin (k + k) := ⟨0, by omega⟩; let ik : Fin (k + k) := ⟨k, by omega⟩
  have hne_ik : i₀ ≠ ik := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, ik] at this; omega
  have hfilter : ((Finset.univ : Finset (Fin (k + k))).filter
      (fun i : Fin (k + k) ↦ ¬ (i.1 = 0 ∨ 2 * i.1 = k + k))) =
      ((Finset.univ : Finset (Fin (k + k))).erase i₀).erase ik := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h ↦ ⟨fun hik ↦ h (Or.inr (by rw [hik]; dsimp [ik]; omega)),
        fun hi0 ↦ h (Or.inl (by rw [hi0]))⟩,
      fun ⟨hik, hi0⟩ hor ↦ hor.elim (fun h0 ↦ hi0 (Fin.ext h0))
        (fun h2 ↦ hik (Fin.ext (by dsimp [ik]; omega)))⟩
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one, hfilter, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ik.symm,
    Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Exact imbalance `m - 1` of `firstConstructionPartition n m` when `m ≥ 1` is odd, `n ≥ 1`. -/
theorem firstConstructionPartition_imbalance_odd {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hodd : Odd m) : (firstConstructionPartition n m hm).imbalance = m - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [HammingPartition.imbalance_def, Fin.sum_univ_one,
      show ((firstConstructionPartition n 1 hm).parts 0).card = 1 by
        simpa using (firstConstructionPartition n 1 hm).sum_card_parts]; simp
  · rw [HammingPartition.imbalance_def]; simp_rw [natAbs_card_firstConstruction_sub hm2 hn]
    obtain ⟨k, hk⟩ := hodd
    have hcongr : ∀ i : Fin m,
        (if i.1 = 0 ∨ 2 * i.1 = m then 0 else 1) = if i.1 = 0 then 0 else 1 := fun i ↦ by
      simp [show 2 * i.1 ≠ m by omega]
    simp_rw [hcongr]
    have hfilt : ((Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦ ¬ (i.1 = 0)) =
        (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩ := by ext i; simp [Fin.ext_iff]
    simp [Finset.sum_ite, hfilt]

/-- **Imbalanced partitions of degree $1$**: for all `m ≥ 1`
and `n ≥ 2`, $H(n, m)$ admits an $m$-part partition `P` with `P.maxDegree ≤ 1` and imbalance at
least `m - 2` if `m` is even and `m - 1` if `m` is odd. -/
theorem prop_firstConstruction {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ P : HammingPartition n m,
      P.maxDegree ≤ 1 ∧ (if Even m then m - 2 else m - 1) ≤ P.imbalance := by
  refine ⟨firstConstructionPartition n m hm, firstConstructionPartition_maxDegree_le_one hm, ?_⟩
  split_ifs with heven
  · have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := heven; omega
    exact (firstConstructionPartition_imbalance_even hm2 (by omega) heven).ge
  · exact (firstConstructionPartition_imbalance_odd hm (by omega)
      (Nat.not_even_iff_odd.mp heven)).ge

/-- Even-alphabet specialization of `prop_firstConstruction`. -/
theorem prop_firstConstruction_even {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (heven : Even m) :
    ∃ P : HammingPartition n m, P.maxDegree ≤ 1 ∧ m - 2 ≤ P.imbalance := by
  obtain ⟨P, hdeg, himb⟩ := prop_firstConstruction hm hn
  exact ⟨P, hdeg, by simpa [heven] using himb⟩

/-- Odd-alphabet specialization of `prop_firstConstruction`. -/
theorem prop_firstConstruction_odd {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hodd : Odd m) :
    ∃ P : HammingPartition n m, P.maxDegree ≤ 1 ∧ m - 1 ≤ P.imbalance := by
  obtain ⟨P, hdeg, himb⟩ := prop_firstConstruction hm hn
  exact ⟨P, hdeg, by simpa [Nat.not_even_iff_odd.mpr hodd] using himb⟩

/-- Exact sensitivity of the uniform Hamming graph $H(n, m)$ (`main2.tex:72-76`): for `1 ≤ n` and
`2 ≤ m`, `graphSensitivity (uniformHammingGraph n m)` equals `⌈√n⌉` when `m = 2` and `1` when
`m ≥ 3`. -/
theorem graphSensitivity_uniformHammingGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    graphSensitivity (uniformHammingGraph n m) =
      if m = 2 then Nat.ceil (Real.sqrt (n : ℝ)) else 1 := by
  split_ifs with hm2
  · subst hm2
    rw [graphSensitivity_congr (uniformHammingGraphTwoIsoHypercubeGraph n),
      graphSensitivity_hypercubeGraph hn]
  · have hm3 : 3 ≤ m := by omega
    refine le_antisymm ?_ ?_
    · have hind : (uniformHammingGraph n m).indepNum <
          ((firstConstructionPartition n m (by omega)).parts ⟨1, by omega⟩).card := by
        rw [indepNum_uniformHammingGraph hn (by omega),
          card_firstConstructionPartition_part_one hm3 hn]; omega
      exact (graphSensitivity_le_of_indepNum_lt hind).trans
        (maxDegree_induce_firstConstructionPartition_part_one_le_one hm3)
    · have hne_bot : uniformHammingGraph n m ≠ ⊥ := fun hbot ↦ by
        have := uniformHammingGraph_eq_bot_iff.mp hbot; omega
      refine le_graphSensitivity_of_forall (exists_indepNum_lt_card_of_ne_bot hne_bot) fun S hS ↦ ?_
      have hnot_indep : ¬ (uniformHammingGraph n m).IsIndepSet (S : Set (Fin n → Fin m)) :=
        fun hind ↦ hS.not_ge hind.card_le_indepNum
      simp only [IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hnot_indep
      obtain ⟨u, hu, v, hv, _, hadj⟩ := hnot_indep
      have hv_mem : v ∈ (uniformHammingGraph n m).neighborFinset u ∩ S :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj, hv⟩
      exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨v, hv_mem⟩)).trans
        (card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph n m) hu)

/-- Concrete verification of Figure 1 (`main2.tex:182-186`, $H(3, 4)$):
`firstConstructionPartition 3 4` has part sizes `16, 17, 16, 15`, degree `1`, and imbalance `2`. -/
theorem firstConstruction_three_four_witness :
    let P := firstConstructionPartition 3 4 (by decide)
    (P.parts 0).card = 16 ∧ (P.parts 1).card = 17 ∧ (P.parts 2).card = 16 ∧
    (P.parts 3).card = 15 ∧ P.maxDegree = 1 ∧ P.imbalance = 2 := by
  dsimp only
  have hc (i : Fin 4) := card_firstConstructionPartition_parts (n := 3) (m := 4)
    (by decide) (by decide) i
  have himb : (firstConstructionPartition 3 4 (by decide)).imbalance = 2 :=
    firstConstructionPartition_imbalance_even (n := 3) (m := 4) (by decide) (by decide) ⟨2, rfl⟩
  have hle := firstConstructionPartition_maxDegree_le_one (n := 3) (m := 4) (by decide)
  have hge : 1 ≤ (firstConstructionPartition 3 4 (by decide)).maxDegree := by
    have hsens := HammingPartition.graphSensitivity_le_maxDegree_of_imbalance_pos
      (by decide) (by decide) (firstConstructionPartition 3 4 (by decide)) (by omega)
    rwa [graphSensitivity_uniformHammingGraph (by decide) (by decide)] at hsens
  exact ⟨by have := hc 0; norm_num at this; exact this,
    by have := hc 1; norm_num at this; exact this,
    by have := hc 2; norm_num at this; exact this,
    by have := hc 3; norm_num at this; exact this, le_antisymm hle hge, himb⟩

/-! ### 2. Complete-Graph Partitions ($n = 1$) and Coordinate Lifting Lemma -/

/-- Contiguous-block $m$-part partition of $H(1, m) \cong K_m$ via `x ↦ ⌊x_0 / (d + 1)⌋`. -/
def completePartition (m d : ℕ) : HammingPartition 1 m :=
  HammingPartition.ofColoring fun x ↦
    ⟨(x 0).1 / (d + 1), Nat.div_lt_of_lt_mul (by have := (x 0).2; nlinarith)⟩

/-- Definitional expansion of `completePartition`. -/
theorem completePartition_def (m d : ℕ) :
    completePartition m d = HammingPartition.ofColoring fun x ↦
      ⟨(x 0).1 / (d + 1), Nat.div_lt_of_lt_mul (by have := (x 0).2; nlinarith)⟩ := by
  rfl

/-- Every part of `completePartition m d` induces a subgraph of maximum degree at most `d`. -/
theorem completePartition_maxDegree_le (m d : ℕ) : (completePartition m d).maxDegree ≤ d := by
  rw [completePartition_def, HammingPartition.maxDegree_ofColoring_le_iff]; intro x
  have heq_fin : ∀ {u v : Fin 1 → Fin m}, (u 0).1 / (d + 1) = (v 0).1 / (d + 1) →
      (u 0).1 % (d + 1) = (v 0).1 % (d + 1) → u = v := fun {u v} hq hr ↦ by
    funext i; rw [Subsingleton.elim i 0]
    exact Fin.ext (by rw [← Nat.div_add_mod (u 0).1 (d + 1), ← Nat.div_add_mod (v 0).1 (d + 1),
      hq, hr])
  set r₀ : Fin (d + 1) := ⟨(x 0).1 % (d + 1), Nat.mod_lt _ (by omega)⟩
  set N := ((uniformHammingGraph 1 m).neighborFinset x).filter fun y : Fin 1 → Fin m ↦
    (⟨(y 0).1 / (d + 1), Nat.div_lt_of_lt_mul (by have := (y 0).2; nlinarith)⟩ : Fin m) =
    ⟨(x 0).1 / (d + 1), Nat.div_lt_of_lt_mul (by have := (x 0).2; nlinarith)⟩
  let remMap : {y : Fin 1 → Fin m // y ∈ N} →
      {r : Fin (d + 1) // r ∈ (Finset.univ : Finset (Fin (d + 1))).erase r₀} := fun y ↦
    ⟨⟨(y.1 0).1 % (d + 1), Nat.mod_lt _ (by omega)⟩, Finset.mem_erase.mpr
      ⟨fun hrem ↦ ((uniformHammingGraph 1 m).ne_of_adj ((mem_neighborFinset _ _ _).mp
        (Finset.mem_filter.mp y.2).1)).symm (heq_fin
          (congrArg Fin.val (Finset.mem_filter.mp y.2).2) (congrArg Fin.val hrem)),
        Finset.mem_univ _⟩⟩
  have hrem_inj : Function.Injective remMap := fun y₁ y₂ h ↦ Subtype.ext <| heq_fin
    ((congrArg Fin.val (Finset.mem_filter.mp y₁.2).2).trans
      (congrArg Fin.val (Finset.mem_filter.mp y₂.2).2).symm) (congrArg (fun u ↦ u.1.1) h)
  rw [← Fintype.card_coe]
  exact (Fintype.card_le_of_injective remMap hrem_inj).trans_eq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel])

/-- For `1 ≤ m`, part `0` of `completePartition m d` has exact cardinality `min m (d + 1)`
(exported for Section 3). -/
theorem card_completePartition_part_zero {m : ℕ} (d : ℕ) (hm : 1 ≤ m) :
    ((completePartition m d).parts ⟨0, hm⟩).card = min m (d + 1) := by
  rw [completePartition_def, HammingPartition.ofColoring_parts]
  refine (Finset.card_bij (fun x _ ↦ (x 0).1) ?_ ?_ ?_).trans (Finset.card_range _)
  · intro x hx; have hq : (x 0).1 / (d + 1) = 0 := congrArg Fin.val (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mpr (lt_min (x 0).2 (Nat.lt_of_div_eq_zero (by omega) hq))
  · intro x₁ _ x₂ _ h; funext i; rw [Subsingleton.elim i 0]; exact Fin.ext h
  · intro k hk; have hk_lt := Finset.mem_range.mp hk
    let x : Fin 1 → Fin m := fun _ ↦ ⟨k, lt_of_lt_of_le hk_lt (min_le_left _ _)⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      Fin.ext (Nat.div_eq_of_lt (lt_of_lt_of_le hk_lt (min_le_right _ _)))⟩, rfl⟩

private lemma add_div_succ_le {m d : ℕ} (hdm : d ≤ m) : (m + d) / (d + 1) ≤ m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact Nat.div_le_of_le_mul (by nlinarith)

private lemma sub_ceil_div_succ_eq_mul_div {m d : ℕ} (hdm : d ≤ m) :
    m - (m + d) / (d + 1) = (d * m) / (d + 1) := by
  set q := (m + d) / (d + 1); set r := (m + d) % (d + 1)
  have hdiv : (d + 1) * q + r = m + d := Nat.div_add_mod (m + d) (d + 1)
  have hr_lt : r < d + 1 := Nat.mod_lt _ (by omega)
  have hq_le_m : q ≤ m := add_div_succ_le hdm
  have hrew : d * m = (d - r) + (m - q) * (d + 1) := by
    have hcast : ((d * m : ℕ) : ℤ) = (((d - r) + (m - q) * (d + 1) : ℕ) : ℤ) := by
      have hdiv_z : (((d + 1) * q + r : ℕ) : ℤ) = ((m + d : ℕ) : ℤ) := by exact_mod_cast hdiv
      push_cast [Nat.cast_sub (show r ≤ d by omega), Nat.cast_sub hq_le_m] at hdiv_z ⊢; linarith
    exact_mod_cast hcast
  rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

/-- Exact imbalance `2 * ((d * m) / (d + 1))` of `completePartition m d`. -/
theorem completePartition_imbalance {m d : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m) :
    (completePartition m d).imbalance = 2 * ((d * m) / (d + 1)) := by
  have himb_int := HammingPartition.imbalance_eq_two_mul_sum_under (le_rfl : 1 ≤ 1)
    (completePartition m d)
  simp only [Nat.sub_self, pow_zero] at himb_int
  set Neg := (Finset.univ : Finset (Fin m)).filter fun i ↦
    ¬ ((1 : ℤ) ≤ (((completePartition m d).parts i).card : ℤ))
  have hNeg_eq : Neg = (Finset.univ : Finset (Fin m)).filter
      (fun i : Fin m ↦ (m + d) / (d + 1) ≤ i.1) := by
    ext i; simp only [Neg, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hcard_zero_iff : (((completePartition m d).parts i).card : ℤ) < 1 ↔
        (completePartition m d).parts i = ∅ := by rw [← Finset.card_eq_zero]; omega
    rw [hcard_zero_iff, Finset.eq_empty_iff_forall_notMem]
    simp only [completePartition_def, HammingPartition.mem_ofColoring_parts_iff, Fin.ext_iff]
    refine ⟨fun hall ↦ ?_, fun hge x hdiv ↦ ?_⟩
    · by_contra hlt; have hi_lt : i.1 < (m + d) / (d + 1) := not_le.mp hlt
      have hmul_le : (i.1 + 1) * (d + 1) ≤ m + d := by
        have := Nat.div_mul_le_self (m + d) (d + 1); nlinarith
      exact hall (fun _ ↦ ⟨i.1 * (d + 1), by nlinarith⟩)
        (by dsimp; rw [mul_comm, Nat.mul_div_right _ (by omega)])
    · have hle : (x 0).1 / (d + 1) < (m + d) / (d + 1) := by
        have := (x 0).2
        rw [show m + d = (m - 1) + (d + 1) by omega, Nat.add_div_right _ (by omega)]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      omega
  have hsum_neg : ∑ i ∈ Neg, ((1 : ℤ) - (((completePartition m d).parts i).card : ℤ)) =
      (Neg.card : ℤ) := by
    have hterm : ∀ i ∈ Neg, ((1 : ℤ) - (((completePartition m d).parts i).card : ℤ)) = 1 :=
      fun i hi ↦ by
        have hlt := not_le.mp (Finset.mem_filter.mp hi).2
        simp [show ((completePartition m d).parts i).card = 0 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNeg_card : Neg.card = m - (m + d) / (d + 1) := by
    rw [hNeg_eq]
    refine (Finset.card_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans
      (Nat.card_Ico _ _)
    · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  have heq_nat : (completePartition m d).imbalance = 2 * Neg.card := by
    have hcast : ((completePartition m d).imbalance : ℤ) = ((2 * Neg.card : ℕ) : ℤ) := by
      rw [himb_int]
      change 2 * ∑ i ∈ Neg, ((1 : ℤ) - (((completePartition m d).parts i).card : ℤ)) = _
      rw [hsum_neg]; push_cast; ring
    exact_mod_cast hcast
  rw [heq_nat, hNeg_card, sub_ceil_div_succ_eq_mul_div hdm]

/-- **Complete-graph partition lemma** on `HammingPartition 1 m`. -/
theorem lm_complete {m d : ℕ} (hdm : d ≤ m) :
    ∃ P : HammingPartition 1 m, P.maxDegree ≤ d ∧
      2 * Nat.floor (((d * m : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ P.imbalance ∧
      2 * ((d * m) / (d + 1)) ≤ P.imbalance := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hdm
    exact ⟨completePartition 0 0, completePartition_maxDegree_le 0 0, by simp, by simp⟩
  · refine ⟨completePartition m d, completePartition_maxDegree_le m d, ?_,
      (completePartition_imbalance hm hdm).ge⟩
    rw [floor_natCast_div_eq_div (d * m) (by omega)]; exact (completePartition_imbalance hm hdm).ge

/-- **Complete-graph partition lemma** on `(⊤ : SimpleGraph (Fin m))`. -/
theorem lm_complete_top {m d : ℕ} (hdm : d ≤ m) :
    ∃ V : Fin m → Finset (Fin m), (Pairwise fun i j ↦ Disjoint (V i) (V j)) ∧
      Finset.univ.biUnion V = Finset.univ ∧
      (∀ i : Fin m, ((⊤ : SimpleGraph (Fin m)).induce (V i : Set (Fin m))).maxDegree ≤ d) ∧
      2 * Nat.floor (((d * m : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        ∑ i : Fin m, Int.natAbs (((V i).card : ℤ) - 1) := by
  obtain ⟨P, hdeg, himb, -⟩ := lm_complete hdm
  let iso : uniformHammingGraph 1 m ≃g (⊤ : SimpleGraph (Fin m)) :=
    hammingGraphUniqueIsoTop (Fin 1) (Fin m)
  refine ⟨fun i ↦ (P.parts i).map iso.toEquiv.toEmbedding,
    fun _ _ hij ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_,
    Finset.eq_univ_iff_forall.mpr fun a ↦ ?_, fun i ↦ ?_, by
      simpa [HammingPartition.imbalance_def] using himb⟩
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp ha₁; obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp ha₂
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hij) hx₁ (iso.toEquiv.injective heq ▸ hx₂)
  · obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp (P.biUnion_parts ▸ Finset.mem_univ (iso.symm a))
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_map.mpr ⟨iso.symm a, hmem, iso.apply_symm_apply a⟩⟩
  · rw [maxDegree_induce_map_iso iso (P.parts i)]; exact HammingPartition.maxDegree_le_iff.mp hdeg i

/-- **Partition lifting lemma**: lifting a degree-`d'` partition of
$H(\lceil n / \lfloor d / d' \rfloor \rceil, m)$ to a degree-`d` partition of $H(n, m)$. -/
theorem lm_lifting {m n d d' i' : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hd' : 1 ≤ d') (hdd' : d' ≤ d) :
    let n' := Nat.ceil ((n : ℝ) / (Nat.floor ((d : ℝ) / (d' : ℝ)) : ℝ))
    (∃ P' : HammingPartition n' m, P'.maxDegree ≤ d' ∧ i' ≤ P'.imbalance) →
    ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧ m ^ (n - n') * i' ≤ P.imbalance := by
  intro n' ⟨P', hdeg', himb'⟩
  have hn1 : 1 ≤ n := hd.trans hdn; set k := Nat.floor ((d : ℝ) / (d' : ℝ))
  have hn'_def : n' = Nat.ceil ((n : ℝ) / (k : ℝ)) := rfl
  have hk_eq : k = d / d' := floor_natCast_div_eq_div d hd'
  have hk1 : 1 ≤ k := hk_eq ▸ Nat.div_pos hdd' hd'
  have hkd : k * d' ≤ d := hk_eq ▸ Nat.div_mul_le_self d d'
  have hk_le_n : k ≤ n := (hk_eq ▸ Nat.div_le_self d d').trans hdn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn'1 : 1 ≤ n' := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hk_le_n)
    rw [hn'_def]; exact_mod_cast h1.trans (Nat.le_ceil _)
  have hn'_le_n : n' ≤ n := by
    rw [hn'_def]; exact Nat.ceil_le.mpr <| (div_le_iff₀ hk_pos).mpr (by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith)
  have hceil_le_k : Nat.ceil ((n : ℝ) / (n' : ℝ)) ≤ k := by
    refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < n')).mpr ?_)
    have hle := (div_le_iff₀ hk_pos).mp (hn'_def ▸ Nat.le_ceil ((n : ℝ) / (k : ℝ))); linarith
  refine ⟨liftPartition n (by omega) P', HammingPartition.maxDegree_le_iff.mpr fun j ↦ ?_,
    by rw [imbalance_liftPartition (by omega) hn'1 hn'_le_n]; exact Nat.mul_le_mul_left _ himb'⟩
  rw [liftPartition_parts]
  exact (maxDegree_induce_liftSubgraph_le (by omega) hn'1 (P'.parts j)).trans
    ((Nat.mul_le_mul hceil_le_k (HammingPartition.maxDegree_le_iff.mp hdeg' j)).trans hkd)

/-! ### 3. Main Imbalanced Partition Theorem and $d \ge n$ Rounding Counterexamples -/

/-- Unified **Imbalanced Partitions Theorem**: for all
`m, d, n ≥ 1`, some degree-`d` partition `P` of $H(n, m)$ simultaneously satisfies the parity
bound and, when `n ≤ d`, the sharp complete-graph lifting bound. -/
theorem thm_imbalancedPartitions {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧
      (if Even m then m - 2 else m - 1) * m ^ ((n * (d - 1)) / d) ≤ P.imbalance ∧
      (n ≤ d → 2 * m ^ (n - 1) * ((min (m - 1) (d / n) * m) / (min (m - 1) (d / n) + 1)) ≤
        P.imbalance) := by
  by_cases hnd : n ≤ d
  · set k := min (m - 1) (d / n)
    have hkm : k ≤ m := (min_le_left _ _).trans (Nat.sub_le m 1)
    have hnk_le_d : n * k ≤ d := (Nat.mul_le_mul_left n (min_le_right _ _)).trans
      (by rw [mul_comm]; exact Nat.div_mul_le_self d n)
    refine ⟨liftPartition n hm (completePartition m k),
      HammingPartition.maxDegree_le_iff.mpr fun i ↦ ?_, ?_, fun _ ↦ by
        rw [imbalance_liftPartition hm le_rfl hn, completePartition_imbalance hm hkm]; ring_nf; rfl⟩
    · rw [liftPartition_parts]
      have hle := maxDegree_induce_liftSubgraph_le_div (n := n) hm le_rfl
        ((completePartition m k).parts i)
      rw [Nat.add_sub_cancel, Nat.div_one] at hle
      exact hle.trans ((Nat.mul_le_mul_left n
        (HammingPartition.maxDegree_le_iff.mp (completePartition_maxDegree_le m k) i)).trans
        hnk_le_d)
    · rw [imbalance_liftPartition hm le_rfl hn, completePartition_imbalance hm hkm]
      have hdiv_eq : (n * (d - 1)) / d = n - 1 := by
        have hz : ((n * (d - 1) : ℕ) : ℤ) = (((d - n) + (n - 1) * d : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hd, Nat.cast_sub hnd, Nat.cast_sub hn]; ring
        rw [show n * (d - 1) = (d - n) + (n - 1) * d by exact_mod_cast hz,
          Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_eq, mul_comm]; refine Nat.mul_le_mul_left (m ^ (n - 1)) ?_
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · have hk1 : 1 ≤ k := le_min (by omega) (Nat.div_pos hnd hn)
        have hhalf_le : m / 2 ≤ (k * m) / (k + 1) := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have := Nat.mul_div_le m 2; nlinarith
        split_ifs with heven
        · obtain ⟨r, rfl⟩ := heven; omega
        · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp heven; omega
  · have hdn : d < n := not_le.mp hnd; set n' := Nat.ceil ((n : ℝ) / (d : ℝ))
    have hn'2 : 2 ≤ n' := by
      have : 1 < n' := by
        exact_mod_cast ((one_lt_div (by positivity : (0 : ℝ) < d)).mpr
          (by exact_mod_cast hdn)).trans_le (Nat.le_ceil _)
      omega
    have hn'_le_n : n' ≤ n := Nat.ceil_le.mpr <| (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mpr
      (by have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith [show (0 : ℝ) ≤ n by positivity])
    have hceil_le_d : Nat.ceil ((n : ℝ) / (n' : ℝ)) ≤ d := by
      refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < n')).mpr ?_)
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < d)).mp (Nat.le_ceil ((n : ℝ) / (d : ℝ)))]
    obtain ⟨P', hdeg', himb'⟩ := prop_firstConstruction hm hn'2
    refine ⟨liftPartition n hm P', HammingPartition.maxDegree_le_iff.mpr fun i ↦ ?_, ?_,
      fun h ↦ absurd h hnd⟩
    · rw [liftPartition_parts]
      exact (maxDegree_induce_liftSubgraph_le hm (by omega) (P'.parts i)).trans
        ((Nat.mul_le_mul hceil_le_d (HammingPartition.maxDegree_le_iff.mp hdeg' i)).trans
          (Nat.mul_one d).le)
    · rw [imbalance_liftPartition hm (by omega) hn'_le_n,
        show n - n' = (n * (d - 1)) / d from (sub_ceil_div_eq_floor_mul_pred_div n hd).1.trans
          (sub_ceil_div_eq_floor_mul_pred_div n hd).2, mul_comm]
      exact Nat.mul_le_mul_left _ himb'

/-- Even-alphabet branch of Theorem 1.1 (`ℝ`-floor and `ℕ`-division forms). -/
theorem thm_imbalancedPartitions_even {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (heven : Even m) : ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧
      ((m - 2 : ℕ) : ℝ) * (m : ℝ) ^ Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) ≤
        (P.imbalance : ℝ) ∧ (m - 2) * m ^ ((n * (d - 1)) / d) ≤ P.imbalance := by
  obtain ⟨P, hdeg, himb, -⟩ := thm_imbalancedPartitions hm hd hn
  simp only [heven, ↓reduceIte] at himb; refine ⟨P, hdeg, ?_, himb⟩
  rw [(sub_ceil_div_eq_floor_mul_pred_div n hd).2]; exact_mod_cast himb

/-- Odd-alphabet branch of Theorem 1.1 (`ℝ`-floor and `ℕ`-division forms). -/
theorem thm_imbalancedPartitions_odd {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hodd : Odd m) : ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧
      ((m - 1 : ℕ) : ℝ) * (m : ℝ) ^ Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) ≤
        (P.imbalance : ℝ) ∧ (m - 1) * m ^ ((n * (d - 1)) / d) ≤ P.imbalance := by
  obtain ⟨P, hdeg, himb, -⟩ := thm_imbalancedPartitions hm hd hn
  simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte] at himb; refine ⟨P, hdeg, ?_, himb⟩
  rw [(sub_ceil_div_eq_floor_mul_pred_div n hd).2]; exact_mod_cast himb

/-- Repaired sharp `n ≤ d` branch of Theorem 1.1 (retaining the integer floor
from Lemma 2.2 and clamping `⌊d / n⌋` at `m - 1`). -/
theorem thm_imbalancedPartitions_of_ge {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnd : n ≤ d) : ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧
      2 * m ^ (n - 1) * ((min (m - 1) (d / n) * m) / (min (m - 1) (d / n) + 1)) ≤ P.imbalance := by
  obtain ⟨P, hdeg, -, hge⟩ := thm_imbalancedPartitions hm hd hn; exact ⟨P, hdeg, hge hnd⟩

/-- Exact divisibility regime (`(d / n + 1) ∣ m` and `d < m * n`) in which the literal printed
third branch of Theorem 1.1 holds without rounding loss. -/
theorem thm_imbalancedPartitions_of_ge_exact {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnd : n ≤ d) (hdvd : (d / n + 1) ∣ m) (hlt : d < m * n) :
    ∃ P : HammingPartition n m, P.maxDegree ≤ d ∧
      2 * (m : ℝ) ^ n * (Nat.floor ((d : ℝ) / (n : ℝ)) : ℝ) /
        ((Nat.floor ((d : ℝ) / (n : ℝ)) : ℝ) + 1) ≤ (P.imbalance : ℝ) := by
  obtain ⟨P, hdeg, himb⟩ := thm_imbalancedPartitions_of_ge hm hd hn hnd; refine ⟨P, hdeg, ?_⟩
  have hdn_le : d / n ≤ m - 1 := Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr hlt)
  rw [min_eq_right hdn_le] at himb; obtain ⟨q, hmq⟩ := hdvd
  have hdiv_exact : ((d / n) * m) / (d / n + 1) = (d / n) * q := by
    rw [hmq, show (d / n) * ((d / n + 1) * q) = ((d / n) * q) * (d / n + 1) by ring,
      Nat.mul_div_cancel _ (Nat.succ_pos _)]
  rw [hdiv_exact] at himb; rw [floor_natCast_div_eq_div d hn]
  have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hm_div : (m : ℝ) / (((d / n : ℕ) : ℝ) + 1) = (q : ℝ) := by
    have hm_cast : (m : ℝ) = (((d / n : ℕ) : ℝ) + 1) * (q : ℝ) := by
      conv_lhs => rw [hmq]
      push_cast; ring
    rw [hm_cast, mul_div_cancel_left₀ _ (by positivity)]
  have hlhs : 2 * (m : ℝ) ^ n * ((d / n : ℕ) : ℝ) / (((d / n : ℕ) : ℝ) + 1) =
      ((2 * m ^ (n - 1) * ((d / n) * q) : ℕ) : ℝ) := by
    rw [hpow, show 2 * ((m : ℝ) ^ (n - 1) * (m : ℝ)) * ((d / n : ℕ) : ℝ) /
        (((d / n : ℕ) : ℝ) + 1) =
      2 * (m : ℝ) ^ (n - 1) * (((d / n : ℕ) : ℝ) * ((m : ℝ) / (((d / n : ℕ) : ℝ) + 1))) by ring,
      hm_div]; push_cast; ring
  rw [hlhs]; exact_mod_cast himb

/-- Counterexample (`(m, n, d) = (3, 1, 1)`, inside $n \le d < (m - 1) n$) to the unrounded
printed third branch of Theorem 1.1 (`main2.tex:86-90, 348-354`):
no $3$-part partition `P` of $H(1, 3)$ with `P.maxDegree ≤ 1` achieves
`2 * 3^1 * ⌊1/1⌋ / (⌊1/1⌋ + 1) = 3 ≤ P.imbalance`. -/
theorem not_exists_hammingPartition_printed_ge_three_one_one :
    ¬ ∃ P : HammingPartition 1 3, P.maxDegree ≤ 1 ∧
      2 * (3 : ℝ) ^ 1 * (Nat.floor ((1 : ℝ) / (1 : ℝ)) : ℝ) /
        ((Nat.floor ((1 : ℝ) / (1 : ℝ)) : ℝ) + 1) ≤ (P.imbalance : ℝ) := by
  rintro ⟨P, hdeg, himb⟩
  rw [show Nat.floor ((1 : ℝ) / (1 : ℝ)) = 1 by norm_num] at himb
  have himb3 : 3 ≤ P.imbalance := by norm_num at himb; exact himb
  have hcard_le2 : ∀ i : Fin 3, (P.parts i).card ≤ 2 := fun i ↦ by_contra fun hgt ↦ by
    have hcard_univ : (Finset.univ : Finset (Fin 1 → Fin 3)).card = 3 := by simp
    have hle_u := (P.parts i).card_le_univ.trans_eq hcard_univ
    have huniv : P.parts i = Finset.univ :=
      Finset.eq_univ_of_card _ ((show (P.parts i).card = 3 by omega).trans hcard_univ.symm)
    have hdeg_i := HammingPartition.maxDegree_le_iff.mp hdeg i
    rw [huniv] at hdeg_i; revert hdeg_i; decide
  have hsum := P.sum_card_parts; rw [Fin.sum_univ_three] at hsum
  rw [HammingPartition.imbalance_def, Fin.sum_univ_three] at himb3
  have := hcard_le2 0; have := hcard_le2 1; have := hcard_le2 2; omega

/-- Counterexample (`(m, n, d) = (3, 1, 3)`, inside $d \ge m n$) to the unclamped printed third
branch of Theorem 1.1 (`main2.tex:86-90, 348-354`):
no $3$-part partition `P` of $H(1, 3)$ achieves `2 * 3^1 * ⌊3/1⌋ / (⌊3/1⌋ + 1) ≤ P.imbalance`. -/
theorem not_exists_hammingPartition_printed_ge_three_one_three :
    ¬ ∃ P : HammingPartition 1 3,
      2 * (3 : ℝ) ^ 1 * (Nat.floor ((3 : ℝ) / (1 : ℝ)) : ℝ) /
        ((Nat.floor ((3 : ℝ) / (1 : ℝ)) : ℝ) + 1) ≤ (P.imbalance : ℝ) := by
  rintro ⟨P, himb⟩; rw [show Nat.floor ((3 : ℝ) / (1 : ℝ)) = 3 by norm_num] at himb
  have hle := P.imbalance_le_two_mul_pred_mul_pow (by decide) (by decide)
  norm_num at hle; linarith [show (P.imbalance : ℝ) ≤ 4 by exact_mod_cast hle]

end Papers.arxiv_2505_08951

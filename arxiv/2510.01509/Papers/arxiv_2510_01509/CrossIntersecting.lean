module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2510_01509.CrossIntersectingError

import PaperLib.Combinatorics.SetFamily.PairwiseIntersectionUnion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2510_01509.PermutationBlocks

/-!
# Cross-Intersecting Matching Bound (`arXiv:2510.01509v1`, Section 2.2)

Proves Lemma 2.1 (`\label{cross-int}`, `\label{eq221}`) of Füredi, Imolay, and Schweitzer
(`arXiv:2510.01509v1`) via the Bonferroni / random-ordering method, together with the inline sharp
conjecture `γ = 0` (`CrossIntersectingSharpBoundConjecture`), its unconditional `k = 2` case, and
the `1`-factorization equality witness on `Fin 4`, under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- `sum_card_mul_pred_le_of_isCrossIntersectingMatching`: quantitative bound
  `∑ i : Fin t, |𝒜 i| * (|𝒜 i| - 1) ≤ (1 + crossIntersectingError k) * C(2k, k)`.
- `exists_exponential_bound_crossIntersectingMatching`: existential formulation matching Lemma 2.1
  (`\label{cross-int}`, `\label{eq221}`) with exponential decay and convergence `γ(k) → 0`.
- `CrossIntersectingSharpBoundConjecture`, `crossIntersectingSharpBoundConjecture_def`,
  `crossIntersectingSharpBoundConjecture_iff`, `sum_card_mul_pred_le_of_two`: inline conjecture
  that `∑ i, |𝒜 i| * (|𝒜 i| - 1) ≤ C(2k, k)` for all `k ≥ 2`, proved unconditionally for `k = 2`.
- `isCrossIntersectingMatching_witness_fin_four`: `1`-factorization of `K_4` on `Fin 4` attaining
  exact equality `6 = (1 + crossIntersectingError 2) * C(4, 2)`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`
(Section 2.2, `\label{ss_cross}`, `\label{cross-int}`, `\label{eq221}`).
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function

section MainTheorem

private lemma card_inter_eq_div {α : Type*} [DecidableEq α] {A : Finset α} {N : ℕ}
    (E : Finset α × Finset α → Finset (↥A ≃ Fin N))
    (hE : ∀ p π, π ∈ E p ↔ pairOrd (N := N) (A := A) p.1 p.2 π)
    {p q : Finset α × Finset α} {M : ℕ} (hM : 0 < M) (Q : (↥A ≃ Fin N) → Prop) [DecidablePred Q]
    (hPQ : ∀ π, (pairOrd p.1 p.2 π ∧ pairOrd q.1 q.2 π) ↔ Q π)
    (hcard : (univ.filter Q).card * M = N.factorial) :
    ((E p ∩ E q).card : ℝ) = (N.factorial : ℝ) / (M : ℝ) := by
  have hcongr : E p ∩ E q = univ.filter Q := by
    rw [Finset.ext_iff]; intro π; rw [mem_inter, mem_filter]
    simp only [mem_univ, true_and, hE]; exact hPQ π
  exact (eq_div_iff (by exact_mod_cast hM.ne')).mpr (by rw [hcongr]; exact_mod_cast hcard)

private lemma sum_erase_offDiag_pairOrd {α : Type*} [DecidableEq α] {A : Finset α} {N t k : ℕ}
    (hA : A.card = N) {𝒜 : Fin t → Finset (Finset α)} (h𝒜 : IsCrossIntersectingMatching k 𝒜)
    (hsubA : ∀ i, ∀ X ∈ 𝒜 i, X ⊆ A) (E : Finset α × Finset α → Finset (↥A ≃ Fin N))
    (hE : ∀ p π, π ∈ E p ↔ pairOrd (N := N) (A := A) p.1 p.2 π)
    (i : Fin t) {p : Finset α × Finset α} (hp : p ∈ (𝒜 i).offDiag) :
    ∑ q ∈ (𝒜 i).offDiag.erase p, ((E p ∩ E q).card : ℝ) =
      (((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) *
          ((N.factorial : ℝ) / ((2 * k).choose k : ℝ) ^ 2) +
        2 * (((𝒜 i).card : ℝ) - 2) *
          ((N.factorial : ℝ) / (((3 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ))) +
        2 * (((𝒜 i).card : ℝ) - 2) * ((N.factorial : ℝ) / ((3 * k).choose k : ℝ)) := by
  classical
  rcases mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
  obtain ⟨_, hk2, hcard2, hcardk, hdisj, _⟩ := (isCrossIntersectingMatching_iff.mp h𝒜)
  have hk_pos : 0 < k := by omega
  let X₁ := p.1; let Y₁ := p.2; let T := ((𝒜 i).erase X₁).erase Y₁
  have hT_card_nat : T.card = (𝒜 i).card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpne.symm, hp2⟩), card_erase_of_mem hp1]; omega
  have hT_card_real : (T.card : ℝ) = ((𝒜 i).card : ℝ) - 2 := by
    rw [hT_card_nat, Nat.cast_sub (hcard2 i)]; push_cast; rfl
  have hToff_card_real : (T.offDiag.card : ℝ) =
      (((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) := by
    rw [offDiag_card, hT_card_nat]
    rcases (show (𝒜 i).card = 2 ∨ 3 ≤ (𝒜 i).card by have := hcard2 i; omega) with hd2 | hd3
    · simp [hd2]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd3
      rw [hm, show 3 + m - 2 = m + 1 by omega, show (m + 1) * (m + 1) - (m + 1) = (m + 1) * m by
        rw [show (m + 1) * (m + 1) = (m + 1) * m + (m + 1) by ring, Nat.add_sub_cancel]]
      push_cast; ring
  let s1 : Finset (Finset α × Finset α) := {(Y₁, X₁)}
  let s2 := T.offDiag
  let s3 := T.image (fun Y₂ ↦ (Y₁, Y₂)); let s4 := T.image (fun X₂ ↦ (X₂, X₁))
  let s5 := T.image (fun X₂ ↦ (X₂, Y₁)); let s6 := T.image (fun Y₂ ↦ (X₁, Y₂))
  have hT_info : ∀ Z ∈ T, Z ∈ 𝒜 i ∧ Z ≠ X₁ ∧ Z ≠ Y₁ := fun Z hZ ↦ by
    have h := mem_erase.mp hZ; have h' := mem_erase.mp h.2; exact ⟨h'.2, h'.1, h.1⟩
  have hunion : (𝒜 i).offDiag.erase p = s1 ∪ (s2 ∪ (s3 ∪ (s4 ∪ (s5 ∪ s6)))) := by
    ext ⟨a, b⟩
    simp only [mem_erase, mem_offDiag, mem_union, mem_singleton, mem_image, Prod.ext_iff, s1, s2,
      s3, s4, s5, s6, T]
    constructor
    · rintro ⟨hne, ha, hb, hab⟩
      by_cases ha1 : a = X₁
      · by_cases hb2 : b = Y₁
        · exact absurd (Prod.ext ha1 hb2) hne
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨b, ⟨hb2, ha1 ▸ hab.symm, hb⟩, ha1.symm, rfl⟩))))
      · by_cases ha2 : a = Y₁
        · by_cases hb1 : b = X₁
          · exact Or.inl ⟨ha2, hb1⟩
          · exact Or.inr (Or.inr (Or.inl ⟨b, ⟨ha2 ▸ hab.symm, hb1, hb⟩, ha2.symm, rfl⟩))
        · by_cases hb1 : b = X₁
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ⟨ha2, ha1, ha⟩, rfl, hb1.symm⟩)))
          · by_cases hb2 : b = Y₁
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ⟨ha2, ha1, ha⟩, rfl, hb2.symm⟩))))
            · exact Or.inr (Or.inl ⟨⟨ha2, ha1, ha⟩, ⟨hb2, hb1, hb⟩, hab⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩ | ⟨y, hy, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ |
        ⟨x, hx, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
      · exact ⟨fun h ↦ hpne (congrArg Prod.fst h).symm, hp2, hp1, hpne.symm⟩
      · exact ⟨fun h ↦ ha.2.1 (congrArg Prod.fst h), ha.2.2, hb.2.2, hab⟩
      · exact ⟨fun h ↦ hpne (congrArg Prod.fst h).symm, hp2, hy.2.2, hy.1.symm⟩
      · exact ⟨fun h ↦ hx.2.1 (congrArg Prod.fst h), hx.2.2, hp1, hx.2.1⟩
      · exact ⟨fun h ↦ hx.2.1 (congrArg Prod.fst h), hx.2.2, hp2, hx.1⟩
      · exact ⟨fun h ↦ hy.1 (congrArg Prod.snd h), hp1, hy.2.2, hy.2.1.symm⟩
  have hd56 : Disjoint s5 s6 := by
    rw [disjoint_left]; rintro ⟨_, _⟩ h1 h2; simp only [s5, s6, mem_image, Prod.ext_iff] at h1 h2
    rcases h1 with ⟨x, hx, rfl, rfl⟩; rcases h2 with ⟨_, -, hax, -⟩
    exact (hT_info x hx).2.1 hax.symm
  have hd456 : Disjoint s4 (s5 ∪ s6) := by
    rw [disjoint_left]; rintro ⟨_, _⟩ h1 h2
    simp only [s4, s5, s6, mem_union, mem_image, Prod.ext_iff] at h1 h2
    rcases h1 with ⟨x, hx, rfl, rfl⟩
    rcases h2 with ⟨_, -, -, hbx⟩ | ⟨_, -, hax, -⟩
    exacts [hpne hbx.symm, (hT_info x hx).2.1 hax.symm]
  have hd3456 : Disjoint s3 (s4 ∪ (s5 ∪ s6)) := by
    rw [disjoint_left]; rintro ⟨_, _⟩ h1 h2
    simp only [s3, s4, s5, s6, mem_union, mem_image, Prod.ext_iff] at h1 h2
    rcases h1 with ⟨_, _, rfl, rfl⟩
    rcases h2 with ⟨x, hx, hax, -⟩ | ⟨x, hx, hax, -⟩ | ⟨_, -, hax, -⟩
    exacts [(hT_info x hx).2.2 hax, (hT_info x hx).2.2 hax, hpne hax]
  have hd23456 : Disjoint s2 (s3 ∪ (s4 ∪ (s5 ∪ s6))) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [s2, s3, s4, s5, s6, mem_union, mem_offDiag, mem_image, Prod.ext_iff] at h1 h2
    rcases h1 with ⟨ha, hb, -⟩
    rcases h2 with ⟨_, -, hax, -⟩ | ⟨_, -, -, hbx⟩ | ⟨_, -, -, hbx⟩ | ⟨_, -, hax, -⟩
    exacts [(hT_info a ha).2.2 hax.symm, (hT_info b hb).2.1 hbx.symm,
      (hT_info b hb).2.2 hbx.symm, (hT_info a ha).2.1 hax.symm]
  have hd123456 : Disjoint s1 (s2 ∪ (s3 ∪ (s4 ∪ (s5 ∪ s6)))) := by
    rw [disjoint_left]; rintro ⟨_, _⟩ h1 h2
    simp only [s1, s2, s3, s4, s5, s6, mem_union, mem_singleton, mem_offDiag, mem_image,
      Prod.ext_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨ha, -, -⟩ | ⟨y, hy, -, hbx⟩ | ⟨x, hx, hax, -⟩ | ⟨x, hx, hax, -⟩ |
      ⟨_, -, hax, -⟩
    exacts [(hT_info Y₁ ha).2.2 rfl, (hT_info y hy).2.1 hbx, (hT_info x hx).2.2 hax,
      (hT_info x hx).2.2 hax, hpne hax]
  rw [hunion, sum_union hd123456, sum_union hd23456, sum_union hd3456,
    sum_union hd456, sum_union hd56]
  have hs1 : ∑ q ∈ s1, ((E p ∩ E q).card : ℝ) = 0 := by
    rw [sum_singleton]
    have hempty : E p ∩ E (Y₁, X₁) = ∅ := by
      ext π; simp only [mem_inter, hE, pairOrd_iff, notMem_empty, iff_false]; rintro ⟨h12, h21⟩
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcardk i X₁ hp1]; exact hk_pos)
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [hcardk i Y₁ hp2]; exact hk_pos)
      exact lt_asymm (h12 ⟨x, hsubA i X₁ hp1 hx⟩ hx ⟨y, hsubA i Y₁ hp2 hy⟩ hy)
        (h21 ⟨y, hsubA i Y₁ hp2 hy⟩ hy ⟨x, hsubA i X₁ hp1 hx⟩ hx)
    simp [hempty]
  have hs2 : ∑ q ∈ s2, ((E p ∩ E q).card : ℝ) = (((𝒜 i).card : ℝ) - 2) *
      (((𝒜 i).card : ℝ) - 3) * ((N.factorial : ℝ) / ((2 * k).choose k : ℝ) ^ 2) := by
    have hterm : ∀ q ∈ s2,
        ((E p ∩ E q).card : ℝ) = (N.factorial : ℝ) / ((2 * k).choose k : ℝ) ^ 2 := by
      rintro ⟨X₂, Y₂⟩ hq; rcases mem_offDiag.mp hq with ⟨hX₂T, hY₂T, hne₂⟩
      rcases hT_info X₂ hX₂T with ⟨hX₂, hX₂1, hX₂2⟩; rcases hT_info Y₂ hY₂T with ⟨hY₂, hY₂1, hY₂2⟩
      simpa using card_inter_eq_div E hE (pow_pos (Nat.choose_pos (by omega : k ≤ 2 * k)) 2)
        (fun π ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₂ Y₂ π) (fun _ ↦ Iff.rfl)
        (card_pairOrd_disj4 hA (hsubA i X₁ hp1) (hsubA i Y₁ hp2) (hsubA i X₂ hX₂) (hsubA i Y₂ hY₂)
          (hdisj i hp1 hp2 hpne) (hdisj i hp1 hX₂ hX₂1.symm) (hdisj i hp1 hY₂ hY₂1.symm)
          (hdisj i hp2 hX₂ hX₂2.symm) (hdisj i hp2 hY₂ hY₂2.symm) (hdisj i hX₂ hY₂ hne₂)
          (hcardk i X₁ hp1) (hcardk i Y₁ hp2) (hcardk i X₂ hX₂) (hcardk i Y₂ hY₂))
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hToff_card_real]
  have hsum_img : ∀ (f : Finset α → Finset α × Finset α) (hinj : Function.Injective f) (c : ℝ),
      (∀ Z ∈ T, ((E p ∩ E (f Z)).card : ℝ) = c) →
      ∑ q ∈ T.image f, ((E p ∩ E q).card : ℝ) = (((𝒜 i).card : ℝ) - 2) * c := by
    intro f hinj c hc
    calc ∑ q ∈ T.image f, ((E p ∩ E q).card : ℝ) = ∑ _q ∈ T.image f, c :=
          sum_congr rfl fun q hq ↦ by rcases mem_image.mp hq with ⟨Z, hZ, rfl⟩; exact hc Z hZ
      _ = (((𝒜 i).card : ℝ) - 2) * c := by
          rw [sum_const, nsmul_eq_mul, card_image_of_injective _ hinj, hT_card_real]
  have hpos_c32 : 0 < (3 * k).choose (2 * k) * (2 * k).choose k :=
    Nat.mul_pos (Nat.choose_pos (by omega : 2 * k ≤ 3 * k))
      (Nat.choose_pos (by omega : k ≤ 2 * k))
  have hs3 : ∑ q ∈ s3, ((E p ∩ E q).card : ℝ) = (((𝒜 i).card : ℝ) - 2) *
      ((N.factorial : ℝ) / (((3 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ))) := by
    refine hsum_img (fun Y₂ ↦ (Y₁, Y₂)) (fun _ _ h ↦ congrArg Prod.snd h) _ fun Y₂ hY₂T ↦ ?_
    rcases hT_info Y₂ hY₂T with ⟨hY₂, hY₂1, hY₂2⟩
    simpa using card_inter_eq_div E hE hpos_c32
      (fun π ↦ pairOrd X₁ Y₁ π ∧ pairOrd Y₁ Y₂ π) (fun _ ↦ Iff.rfl)
      (card_pairOrd_chain3 hA (hsubA i X₁ hp1) (hsubA i Y₁ hp2) (hsubA i Y₂ hY₂)
        (hdisj i hp1 hp2 hpne) (hdisj i hp1 hY₂ hY₂1.symm) (hdisj i hp2 hY₂ hY₂2.symm)
        (hcardk i X₁ hp1) (hcardk i Y₁ hp2) (hcardk i Y₂ hY₂) hk_pos)
  have hs4 : ∑ q ∈ s4, ((E p ∩ E q).card : ℝ) = (((𝒜 i).card : ℝ) - 2) *
      ((N.factorial : ℝ) / (((3 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ))) := by
    refine hsum_img (fun X₂ ↦ (X₂, X₁)) (fun _ _ h ↦ congrArg Prod.fst h) _ fun X₂ hX₂T ↦ ?_
    rcases hT_info X₂ hX₂T with ⟨hX₂, hX₂1, hX₂2⟩
    simpa using card_inter_eq_div E hE hpos_c32
      (fun π ↦ pairOrd X₂ X₁ π ∧ pairOrd X₁ Y₁ π) (fun _ ↦ and_comm)
      (card_pairOrd_chain3 hA (hsubA i X₂ hX₂) (hsubA i X₁ hp1) (hsubA i Y₁ hp2)
        (hdisj i hX₂ hp1 hX₂1) (hdisj i hX₂ hp2 hX₂2) (hdisj i hp1 hp2 hpne)
        (hcardk i X₂ hX₂) (hcardk i X₁ hp1) (hcardk i Y₁ hp2) hk_pos)
  have hs5 : ∑ q ∈ s5, ((E p ∩ E q).card : ℝ) =
      (((𝒜 i).card : ℝ) - 2) * ((N.factorial : ℝ) / ((3 * k).choose k : ℝ)) := by
    refine hsum_img (fun X₂ ↦ (X₂, Y₁)) (fun _ _ h ↦ congrArg Prod.fst h) _ fun X₂ hX₂T ↦ ?_
    rcases hT_info X₂ hX₂T with ⟨hX₂, hX₂1, hX₂2⟩
    simpa using card_inter_eq_div E hE (Nat.choose_pos (by omega : k ≤ 3 * k))
      (fun π ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₂ Y₁ π) (fun _ ↦ Iff.rfl)
      (card_pairOrd_join3 hA (hsubA i X₁ hp1) (hsubA i X₂ hX₂) (hsubA i Y₁ hp2)
        (hdisj i hp1 hX₂ hX₂1.symm) (hdisj i hp1 hp2 hpne) (hdisj i hX₂ hp2 hX₂2)
        (hcardk i X₁ hp1) (hcardk i X₂ hX₂) (hcardk i Y₁ hp2))
  have hs6 : ∑ q ∈ s6, ((E p ∩ E q).card : ℝ) =
      (((𝒜 i).card : ℝ) - 2) * ((N.factorial : ℝ) / ((3 * k).choose k : ℝ)) := by
    refine hsum_img (fun Y₂ ↦ (X₁, Y₂)) (fun _ _ h ↦ congrArg Prod.snd h) _ fun Y₂ hY₂T ↦ ?_
    rcases hT_info Y₂ hY₂T with ⟨hY₂, hY₂1, hY₂2⟩
    simpa using card_inter_eq_div E hE (Nat.choose_pos (by omega : k ≤ 3 * k))
      (fun π ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₁ Y₂ π) (fun _ ↦ Iff.rfl)
      (card_pairOrd_fork3 hA (hsubA i X₁ hp1) (hsubA i Y₁ hp2) (hsubA i Y₂ hY₂)
        (hdisj i hp1 hp2 hpne) (hdisj i hp1 hY₂ hY₂1.symm) (hdisj i hp2 hY₂ hY₂2.symm)
        (hcardk i X₁ hp1) (hcardk i Y₁ hp2) (hcardk i Y₂ hY₂))
  rw [hs1, hs2, hs3, hs4, hs5, hs6]; ring

/-- Constructive quantitative cross-intersecting matching bound:
`∑ i : Fin t, |𝒜 i| * (|𝒜 i| - 1) ≤ (1 + crossIntersectingError k) * C(2k, k)`. -/
theorem sum_card_mul_pred_le_of_isCrossIntersectingMatching {α : Type*}
    {t k : ℕ} {𝒜 : Fin t → Finset (Finset α)} (h𝒜 : IsCrossIntersectingMatching k 𝒜) :
    ∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) ≤
      (1 + crossIntersectingError k) * ((2 * k).choose k : ℝ) := by
  classical
  have h𝒜_copy := h𝒜
  obtain ⟨_, hk2, hcard2, hcardk, hdisj, hcross⟩ := isCrossIntersectingMatching_iff.mp h𝒜
  let A : Finset α := univ.biUnion fun i ↦ (𝒜 i).biUnion id
  let N : ℕ := A.card
  have hsubA : ∀ i, ∀ X ∈ 𝒜 i, X ⊆ A := fun i X hX x hx ↦
    mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨X, hX, hx⟩⟩
  let E : Finset α × Finset α → Finset (↥A ≃ Fin N) :=
    fun p ↦ univ.filter (pairOrd (N := N) (A := A) p.1 p.2)
  have hE : ∀ p π, π ∈ E p ↔ pairOrd (N := N) (A := A) p.1 p.2 π := fun p π ↦ by simp [E]
  let E_i : Fin t → Finset (↥A ≃ Fin N) := fun i ↦ (𝒜 i).offDiag.biUnion E
  have hdisj_i : ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint E_i := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [disjoint_left]; intro π hπi hπj
    rcases mem_biUnion.mp hπi with ⟨p, hp, hπp⟩; rcases mem_biUnion.mp hπj with ⟨q, hq, hπq⟩
    rcases mem_offDiag.mp hp with ⟨hp1, hp2, _⟩; rcases mem_offDiag.mp hq with ⟨hq1, hq2, _⟩
    have hnd1 := hcross i j hij p.1 hp1 q.2 hq2; have hnd2 := hcross i j hij p.2 hp2 q.1 hq1
    rw [not_disjoint_iff] at hnd1 hnd2
    rcases hnd1 with ⟨u, hu1, hu2⟩; rcases hnd2 with ⟨v, hv1, hv2⟩
    have hp_ord := pairOrd_iff.mp ((hE p π).mp hπp)
    have hq_ord := pairOrd_iff.mp ((hE q π).mp hπq)
    exact lt_asymm (hp_ord ⟨u, hsubA i p.1 hp1 hu1⟩ hu1 ⟨v, hsubA i p.2 hp2 hv1⟩ hv1)
      (hq_ord ⟨v, hsubA j q.1 hq1 hv2⟩ hv2 ⟨u, hsubA j q.2 hq2 hu2⟩ hu2)
  have hsum_le_Nfac : ∑ i : Fin t, ((E_i i).card : ℝ) ≤ (N.factorial : ℝ) := by
    have hle_nat : ∑ i : Fin t, (E_i i).card ≤ Fintype.card (↥A ≃ Fin N) := by
      rw [← card_biUnion hdisj_i]; exact card_le_univ _
    exact_mod_cast hle_nat.trans_eq (card_equiv_fin (by simp [N]))
  have hpos_Nfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hpos_2k : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hpos_3k : (0 : ℝ) < ((3 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k)
  have hpos_3k2 : (0 : ℝ) < ((3 * k).choose (2 * k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ 3 * k)
  have hmain_pos : (0 : ℝ) < crossIntersectingMainTerm k := by
    linarith [half_lt_crossIntersectingMainTerm hk2]
  have hlow_i : ∀ i : Fin t,
      ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) / ((2 * k).choose k : ℝ) *
          crossIntersectingMainTerm k ≤ ((E_i i).card : ℝ) := by
    intro i
    have hbonf := Finset.sum_card_sub_half_sum_inter_erase_le_card_biUnion (𝒜 i).offDiag E
    have hcard_off : (((𝒜 i).offDiag.card : ℕ) : ℝ) =
        ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) := by
      rw [offDiag_card]
      have hd1 : 1 ≤ (𝒜 i).card := by have := hcard2 i; omega
      have hnat : (𝒜 i).card * (𝒜 i).card - (𝒜 i).card =
          (𝒜 i).card * ((𝒜 i).card - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd1
        rw [hm, show 1 + m - 1 = m by omega, show (1 + m) * (1 + m) - (1 + m) = (1 + m) * m by
          rw [show (1 + m) * (1 + m) = (1 + m) * m + (1 + m) by ring, Nat.add_sub_cancel]]
      rw [hnat, Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]
    have hsingle : ∑ p ∈ (𝒜 i).offDiag, ((E p).card : ℝ) =
        ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) *
          ((N.factorial : ℝ) / ((2 * k).choose k : ℝ)) := by
      have hterm : ∀ p ∈ (𝒜 i).offDiag,
          ((E p).card : ℝ) = (N.factorial : ℝ) / ((2 * k).choose k : ℝ) := by
        intro p hp; rcases mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
        have hcongr : E p = univ.filter (pairOrd (N := N) (A := A) p.1 p.2) := by
          ext π; simp [hE]
        have hnat := card_pairOrd_general rfl (hsubA i p.1 hp1) (hsubA i p.2 hp2)
          (hdisj i hp1 hp2 hpne) (hcardk i p.1 hp1) (hcardk i p.2 hp2)
        have hreal : ((E p).card : ℝ) * ((2 * k).choose k : ℝ) = (N.factorial : ℝ) := by
          rw [hcongr]; exact_mod_cast (by simpa [two_mul] using hnat :
            (univ.filter (pairOrd (N := N) (A := A) p.1 p.2)).card * (2 * k).choose k =
              N.factorial)
        exact (eq_div_iff hpos_2k.ne').mpr hreal
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hcard_off]
    have hdouble :
        ∑ p ∈ (𝒜 i).offDiag, ∑ q ∈ (𝒜 i).offDiag.erase p, ((E p ∩ E q).card : ℝ) =
          ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) *
            ((((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) *
                ((N.factorial : ℝ) / ((2 * k).choose k : ℝ) ^ 2) +
              2 * (((𝒜 i).card : ℝ) - 2) *
                ((N.factorial : ℝ) / (((3 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ))) +
              2 * (((𝒜 i).card : ℝ) - 2) * ((N.factorial : ℝ) / ((3 * k).choose k : ℝ))) := by
      rw [sum_congr rfl (fun p hp ↦ sum_erase_offDiag_pairOrd rfl h𝒜_copy hsubA E hE i hp),
        sum_const, nsmul_eq_mul, hcard_off]
    have hd_ge : (2 : ℝ) ≤ (𝒜 i).card := by exact_mod_cast hcard2 i
    have hd_le : ((𝒜 i).card : ℝ) ≤ k := by
      exact_mod_cast card_le_of_isCrossIntersectingMatching h𝒜_copy i
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hpoly_le : (((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) ≤
        ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      rcases (show (𝒜 i).card = 2 ∨ 3 ≤ (𝒜 i).card by have := hcard2 i; omega) with hd2 | hd3
      · rw [hd2]; norm_num
        rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
        · norm_num
        · have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          nlinarith
      · have hd3R : (3 : ℝ) ≤ (𝒜 i).card := by exact_mod_cast hd3
        nlinarith
    have hcoef_nn : 0 ≤ ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) /
        ((2 * k).choose k : ℝ) := by
      have : (0 : ℝ) ≤ ((𝒜 i).card : ℝ) - 1 := by linarith
      positivity
    have hmain_d : crossIntersectingMainTerm k ≤
          1 - (((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) -
            (((𝒜 i).card : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) -
            (((𝒜 i).card : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) := by
      rw [crossIntersectingMainTerm_def]; gcongr
    have halg : ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) /
          ((2 * k).choose k : ℝ) *
          (1 - (((𝒜 i).card : ℝ) - 2) * (((𝒜 i).card : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) -
            (((𝒜 i).card : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) -
            (((𝒜 i).card : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ)) =
        ∑ p ∈ (𝒜 i).offDiag, ((E p).card : ℝ) - (1 / 2 : ℝ) *
          ∑ p ∈ (𝒜 i).offDiag, ∑ q ∈ (𝒜 i).offDiag.erase p, ((E p ∩ E q).card : ℝ) := by
      rw [hsingle, hdouble]; field_simp [hpos_2k.ne', hpos_3k.ne', hpos_3k2.ne']; ring
    calc ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) / ((2 * k).choose k : ℝ) *
          crossIntersectingMainTerm k
          ≤ ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) / ((2 * k).choose k : ℝ) *
              _ := mul_le_mul_of_nonneg_left hmain_d hcoef_nn
      _ = ∑ p ∈ (𝒜 i).offDiag, ((E p).card : ℝ) - (1 / 2 : ℝ) *
            ∑ p ∈ (𝒜 i).offDiag, ∑ q ∈ (𝒜 i).offDiag.erase p, ((E p ∩ E q).card : ℝ) := halg
      _ ≤ ((E_i i).card : ℝ) := hbonf
  have hsum_low : (∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1)) *
      ((N.factorial : ℝ) * crossIntersectingMainTerm k / ((2 * k).choose k : ℝ)) ≤
      (N.factorial : ℝ) := calc
    (∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1)) *
        ((N.factorial : ℝ) * crossIntersectingMainTerm k / ((2 * k).choose k : ℝ))
        = ∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) * (N.factorial : ℝ) /
            ((2 * k).choose k : ℝ) * crossIntersectingMainTerm k := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ ∑ i : Fin t, ((E_i i).card : ℝ) := sum_le_sum fun i _ ↦ hlow_i i
    _ ≤ (N.factorial : ℝ) := hsum_le_Nfac
  have herr : 1 + crossIntersectingError k = 1 / crossIntersectingMainTerm k := by
    rw [crossIntersectingError_of_le hk2]; ring
  rw [herr]
  have hdiv : ∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) ≤
      (N.factorial : ℝ) /
        ((N.factorial : ℝ) * crossIntersectingMainTerm k / ((2 * k).choose k : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr hsum_low
  refine hdiv.trans_eq ?_; field_simp [hpos_Nfac.ne', hmain_pos.ne', hpos_2k.ne']

/-- Existential bound for `k`-uniform cross-intersecting matchings: there exists a sequence
`γ : ℕ → ℝ` converging exponentially to `0` such that every `k`-uniform cross-intersecting
matching `𝒜` of size `t` satisfies `∑ i : Fin t, |𝒜 i| * (|𝒜 i| - 1) ≤ (1 + γ k) * C(2k, k)`. -/
theorem exists_exponential_bound_crossIntersectingMatching.{u} :
    ∃ γ : ℕ → ℝ,
      (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 2, |γ k| ≤ C * r ^ k) ∧
      Filter.Tendsto γ Filter.atTop (nhds 0) ∧
      ∀ {α : Type u} {t k : ℕ} {𝒜 : Fin t → Finset (Finset α)},
        IsCrossIntersectingMatching k 𝒜 →
        ∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) ≤
          (1 + γ k) * ((2 * k).choose k : ℝ) :=
  ⟨crossIntersectingError, crossIntersectingError_le_exponential, tendsto_crossIntersectingError,
    fun h𝒜 ↦ sum_card_mul_pred_le_of_isCrossIntersectingMatching h𝒜⟩

/-- Sharp bound conjecture on `k`-uniform cross-intersecting matchings (`γ(k) = 0` for all `k`):
for every `k`-uniform cross-intersecting matching `𝒜` of size `t`,
`∑ i : Fin t, |𝒜 i| * (|𝒜 i| - 1) ≤ C(2k, k)`. -/
def CrossIntersectingSharpBoundConjecture.{u} : Prop :=
  ∀ {α : Type u} {t k : ℕ} {𝒜 : Fin t → Finset (Finset α)},
    IsCrossIntersectingMatching k 𝒜 →
    ∑ i : Fin t, (𝒜 i).card * ((𝒜 i).card - 1) ≤ (2 * k).choose k

/-- Definitional unfolding of `CrossIntersectingSharpBoundConjecture`. -/
theorem crossIntersectingSharpBoundConjecture_def.{u} :
    CrossIntersectingSharpBoundConjecture.{u} =
      (∀ {α : Type u} {t k : ℕ} {𝒜 : Fin t → Finset (Finset α)},
        IsCrossIntersectingMatching k 𝒜 →
        ∑ i : Fin t, (𝒜 i).card * ((𝒜 i).card - 1) ≤ (2 * k).choose k) := by
  rfl

@[simp, grind =]
theorem crossIntersectingSharpBoundConjecture_iff.{u} :
    CrossIntersectingSharpBoundConjecture.{u} ↔
      ∀ {α : Type u} {t k : ℕ} {𝒜 : Fin t → Finset (Finset α)},
        IsCrossIntersectingMatching k 𝒜 →
        ∑ i : Fin t, (𝒜 i).card * ((𝒜 i).card - 1) ≤ (2 * k).choose k := by
  rfl

/-- Unconditional sharp `γ(2) = 0` bound: every `2`-uniform cross-intersecting matching `𝒜`
satisfies `∑ i : Fin t, |𝒜 i| * (|𝒜 i| - 1) ≤ C(4, 2) = 6`. -/
theorem sum_card_mul_pred_le_of_two {α : Type*} {t : ℕ} {𝒜 : Fin t → Finset (Finset α)}
    (h𝒜 : IsCrossIntersectingMatching 2 𝒜) :
    ∑ i : Fin t, (𝒜 i).card * ((𝒜 i).card - 1) ≤ (2 * 2).choose 2 := by
  have hreal := sum_card_mul_pred_le_of_isCrossIntersectingMatching h𝒜
  rw [crossIntersectingError_two, add_zero, one_mul] at hreal
  have hcast : (((∑ i : Fin t, (𝒜 i).card * ((𝒜 i).card - 1)) : ℕ) : ℝ) =
      ∑ i : Fin t, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) := by
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    have hd1 : 1 ≤ (𝒜 i).card := by
      have := (isCrossIntersectingMatching_iff.mp h𝒜).2.2.1 i; omega
    rw [Nat.cast_sub hd1, Nat.cast_one]
  exact_mod_cast hcast.trans_le hreal

/-- Non-vacuity and sharpness witness on `Fin 4`: the `1`-factorization of `K_4` with `t = 3`,
`k = 2`, `𝒜 0 = {{0, 1}, {2, 3}}`, `𝒜 1 = {{0, 2}, {1, 3}}`, `𝒜 2 = {{0, 3}, {1, 2}}` forms a
`2`-uniform cross-intersecting matching attaining exact equality `6 = (1 + γ(2)) * C(4, 2)`. -/
theorem isCrossIntersectingMatching_witness_fin_four :
    let 𝒜 : Fin 3 → Finset (Finset (Fin 4)) := fun
      | 0 => {{0, 1}, {2, 3}}
      | 1 => {{0, 2}, {1, 3}}
      | 2 => {{0, 3}, {1, 2}}
    IsCrossIntersectingMatching 2 𝒜 ∧ (∀ i, (𝒜 i).card = 2) ∧
      ∑ i : Fin 3, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1) =
        (1 + crossIntersectingError 2) * ((2 * 2).choose 2 : ℝ) := by
  intro 𝒜
  have hcard : ∀ i, (𝒜 i).card = 2 := by decide
  have hmem : ∀ i, ∀ X ∈ 𝒜 i, X.card = 2 := by decide
  have hdisj_dec : ∀ i, ∀ X ∈ 𝒜 i, ∀ Y ∈ 𝒜 i, X ≠ Y → Disjoint X Y := by decide
  have hcross : ∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ Y ∈ 𝒜 j, ¬ Disjoint X Y := by decide
  refine ⟨isCrossIntersectingMatching_iff.mpr ⟨by decide, by decide, fun i ↦ (hcard i).ge, hmem,
    fun i X hX Y hY hne ↦ hdisj_dec i X hX Y hY hne, hcross⟩, hcard, ?_⟩
  have hsum : (∑ i : Fin 3, ((𝒜 i).card : ℝ) * ((𝒜 i).card - 1)) = 6 := by
    simp only [hcard]; norm_num
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hsum, crossIntersectingError_two, show 2 * 2 = 4 by rfl, hc42]; norm_num

end MainTheorem

end Papers.arxiv_2510_01509

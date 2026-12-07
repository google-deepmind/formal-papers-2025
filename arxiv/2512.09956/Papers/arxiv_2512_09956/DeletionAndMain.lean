module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09956.ConvergentBlocks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Note Deletion and Main Classification Theorem

This module formalizes Sections 3 and 4 of Clader and Jelmyer (`2StepProperty.tex`):

- `Papers.arxiv_2512_09956.deletion_step_values`: for $i \ge 2$ and $1 \le k \le k_i - 1$,
  deleting the $k b_{i-1}$ notes with $3$-exponent $\ge b_i - k b_{i-1}$ from $P_{b_i}$ merges
  each run of $k$ deleted notes into a single step $I_i^k J_i$ (Type A) or
  $J_i^{-1} I_i^{-k}$ (Type B), leaving only $\{I_i, I_i^k J_i\}$ or
  $\{I_i^{-1}, J_i^{-1} I_i^{-k}\}$.
- `Papers.arxiv_2512_09956.deletion_hasTwoStepProperty`: `Proposition \ref{prop:deletion}`
  for all $i \ge 2$ and $0 \le k \le k_i - 1$.
- `Papers.arxiv_2512_09956.intermediate_not_hasTwoStepProperty`: for intermediate scale sizes
  $b_i - k b_{i-1} < n < b_i - (k - 1) b_{i-1}$ with $b_{i-1} < n$, partial block deletion
  yields three distinct step sizes ($I_i$, $I_i^{k-1} J_i$, $I_i^k J_i$ in Type A;
  $I_i^{-1}$, $J_i^{-1} I_i^{-(k-1)}$, $J_i^{-1} I_i^{-k}$ in Type B), violating the $2$-step
  property.
- `Papers.arxiv_2512_09956.twoStepProperty_iff_isSemiconvergentDen`: `Theorem \ref{thm:main}` —
  for every integer $n \ge 2$, the $n$-note Pythagorean scale has the $2$-step property if and
  only if $n$ is the denominator of a semi-convergent of $\log_2(3)$.

## Source correspondence

- `2StepProperty.tex` (Section 1.2, Theorem `\ref{thm:main}`,
  lines 87–91; Section 3, Proposition `\ref{prop:deletion}`, lines 483–517; Section 4, proof of
  Theorem `\ref{thm:main}`, lines 520–674).

## Formalization notes

- Proposition `\ref{prop:deletion}` in `2StepProperty.tex` (line 485) is stated for all $i \ge 1$
  and $0 \leq k \leq k_i - 1$. At $i = 1$, $k_1 = 1$ forces $k = 0$ and $b_1 = 1$, where
  $P_1 = \{1, 2\}$ has $1$ distinct step ratio (`not_hasTwoStepProperty_one`), while for all
  $i \ge 2$ the proposition holds unconditionally (`deletion_hasTwoStepProperty`). See
  `Papers/arxiv_2512_09956/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-! ### Adjacency in sorted lists and orbit-gap step ratios -/

private lemma getElem_div_mem_stepRatios {L : List ℚ} {idx : ℕ} (hidx : idx + 1 < L.length) :
    L[idx + 1] / L[idx] ∈ stepRatios L := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a L ih =>
    cases L with
    | nil => simp at hidx
    | cons b L' =>
      cases idx with
      | zero => simp
      | succ idx =>
        simp only [stepRatios_cons_cons, List.mem_cons, List.getElem_cons_succ]
        exact Or.inr (ih (by simpa using hidx))

private lemma getElem_stepRatios {L : List ℚ} {idx : ℕ} (hidx : idx < (stepRatios L).length) :
    (stepRatios L)[idx] =
      L[idx + 1]'(by rw [length_stepRatios] at hidx; omega) /
      L[idx]'(by rw [length_stepRatios] at hidx; omega) := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a L ih =>
    cases L with
    | nil => simp at hidx
    | cons b L' =>
      cases idx with
      | zero => rfl
      | succ idx =>
        simp only [stepRatios_cons_cons, List.getElem_cons_succ]
        exact ih (by simpa using hidx)

private lemma div_mem_stepRatios_of_adjacent {L : List ℚ} (hpair : L.Pairwise (· < ·))
    {x y : ℚ} (hx : x ∈ L) (hy : y ∈ L) (hxy : x < y)
    (hnobetween : ∀ z ∈ L, z ≤ x ∨ y ≤ z) :
    y / x ∈ stepRatios L := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨idx', hidx', rfl⟩ := List.mem_iff_getElem.mp hy
  have hlt_idx : idx < idx' := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hgt
    · subst heq; exact lt_irrefl _ hxy
    · exact lt_asymm hxy (hpair.rel_get_of_lt hgt)
  have hsucc_lt : idx + 1 < L.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_idx) hidx'
  have hlt1 : L[idx] < L[idx + 1] := hpair.rel_get_of_lt (Nat.lt_succ_self idx)
  have hle2 : L[idx + 1] ≤ L[idx'] := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt_idx) with heq | hgt
    · subst heq; exact le_rfl
    · exact (hpair.rel_get_of_lt hgt).le
  have heq_next : L[idx + 1] = L[idx'] := by
    rcases hnobetween L[idx + 1] (List.getElem_mem _) with hle | hge
    · exact absurd hle (not_le_of_gt hlt1)
    · exact le_antisymm hle2 hge
  rw [← heq_next]
  exact getElem_div_mem_stepRatios hsucc_lt

private lemma mem_pythagoreanScale_iff_exp {n : ℕ} (hn : 1 ≤ n) (q : ℚ) :
    q ∈ pythagoreanScale n ↔ q = 2 ∨ ∃ b < n, q = scaleNoteOfExp b := by
  rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
  constructor
  · rintro ⟨b, a, hb, h1, h2, rfl⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · rcases (pythagoreanNote_zero_mem_Icc_iff a).mp ⟨h1, h2⟩ with rfl | rfl
      · exact Or.inr ⟨0, hn, by simp [scaleNoteOfExp_zero]⟩
      · exact Or.inl pythagoreanNote_zero_neg_one
    · have ha := (pythagoreanNote_mem_Icc_iff hb_pos a).mp ⟨h1, h2⟩
      exact Or.inr ⟨b, hb, by rw [scaleNoteOfExp_def, ha]⟩
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨0, -1, hn, by simp⟩
    · rw [← mem_pythagoreanScaleFinset_iff]
      exact scaleNoteOfExp_mem_finset hb

private lemma exists_orbitExp_eq {i : ℕ} (hi : 1 ≤ i) {b : ℕ} (hb : b < convDen i) :
    ∃ t < convDen i, orbitExp i t = b := by
  have himg_sub : (Finset.range (convDen i)).image (orbitExp i) ⊆ Finset.range (convDen i) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact Finset.mem_range.mpr (orbitExp_lt t)
  have himg_card : ((Finset.range (convDen i)).image (orbitExp i)).card =
      (Finset.range (convDen i)).card :=
    Finset.card_image_of_injOn (orbitExp_injOn hi)
  have himg_eq : (Finset.range (convDen i)).image (orbitExp i) = Finset.range (convDen i) :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hb_mem : b ∈ (Finset.range (convDen i)).image (orbitExp i) := by
    rw [himg_eq]; exact Finset.mem_range.mpr hb
  rcases Finset.mem_image.mp hb_mem with ⟨t, ht, htb⟩
  exact ⟨t, Finset.mem_range.mp ht, htb⟩

private lemma convDen_getElem_div_eq_prod {i : ℕ} (hi : 1 ≤ i) (t m : ℕ)
    (htm : t + m ≤ convDen i) :
    ((pythagoreanScale (convDen i))[t + m]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) /
    ((pythagoreanScale (convDen i))[t]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
      ∏ s ∈ Finset.range m, orbitStep i (t + s) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.prod_empty]
    have hpos : 0 < ((pythagoreanScale (convDen i))[t]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega)) := by
      have hmem : ((pythagoreanScale (convDen i))[t]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) ∈
          pythagoreanScaleFinset (convDen i) := by
        rw [← mem_pythagoreanScale]; exact List.getElem_mem _
      obtain ⟨_, _, _, h1, _, _⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hmem
      linarith
    exact div_self hpos.ne'
  | succ m ih =>
    have hprev := ih (by omega)
    have hstep :
        ((pythagoreanScale (convDen i))[t + m + 1]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
        ((pythagoreanScale (convDen i))[t + m]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) * orbitStep i (t + m) := by
      have htk : t + m < (convergentStepList i).length := by
        rw [convergentStepList_def, List.length_map, List.length_range]; omega
      simp only [pythagoreanScale_convDen_eq hi]
      rw [notesFromSteps_getElem_succ 1 (convergentStepList i) (t + m) htk]
      simp [convergentStepList_def]
    have hidx_eq :
        ((pythagoreanScale (convDen i))[t + (m + 1)]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
        ((pythagoreanScale (convDen i))[t + m + 1]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) := rfl
    have hpos : ((pythagoreanScale (convDen i))[t]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega)) ≠ 0 := by
      have hmem : ((pythagoreanScale (convDen i))[t]'(by
          rw [length_pythagoreanScale (convDen_pos i)]; omega)) ∈
          pythagoreanScaleFinset (convDen i) := by
        rw [← mem_pythagoreanScale]; exact List.getElem_mem _
      obtain ⟨_, _, _, h1, _, _⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hmem
      linarith
    rw [hidx_eq, hstep, mul_div_right_comm, hprev, Finset.prod_range_succ]

private lemma step_of_orbit_gap (i n t m : ℕ) (hi : 1 ≤ i) (hn1 : 1 ≤ n) (hni : n ≤ convDen i)
    (hm : 1 ≤ m) (htm : t + m ≤ convDen i)
    (hkept₁ : orbitExp i t < n)
    (hkept₂ : t + m < convDen i → orbitExp i (t + m) < n)
    (hdel : ∀ s : ℕ, 1 ≤ s → s < m → n ≤ orbitExp i (t + s)) :
    ∏ s ∈ Finset.range m, orbitStep i (t + s) ∈ stepRatios (pythagoreanScale n) := by
  have hlen_bi := length_pythagoreanScale (convDen_pos i)
  set x := (pythagoreanScale (convDen i))[t]'(by omega)
  set y := (pythagoreanScale (convDen i))[t + m]'(by omega)
  have hx_eq : x = scaleNoteOfExp (orbitExp i t) :=
    pythagoreanScale_convDen_getElem_lt hi (by omega)
  have hx_mem : x ∈ pythagoreanScale n :=
    (mem_pythagoreanScale_iff_exp hn1 x).mpr (Or.inr ⟨orbitExp i t, hkept₁, hx_eq⟩)
  have hy_mem : y ∈ pythagoreanScale n := by
    rcases eq_or_lt_of_le htm with heq | hlt
    · have hy2 : y = 2 := by
        simp only [y, heq]
        exact pythagoreanScale_convDen_getElem_eq hi
      exact (mem_pythagoreanScale_iff_exp hn1 y).mpr (Or.inl hy2)
    · have hy_eq : y = scaleNoteOfExp (orbitExp i (t + m)) :=
        pythagoreanScale_convDen_getElem_lt hi hlt
      exact (mem_pythagoreanScale_iff_exp hn1 y).mpr
        (Or.inr ⟨orbitExp i (t + m), hkept₂ hlt, hy_eq⟩)
  have hxy : x < y :=
    (pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt (Fin.mk_lt_mk.mpr (by omega))
  have hnobetween : ∀ z ∈ pythagoreanScale n, z ≤ x ∨ y ≤ z := by
    intro z hz
    have hz_bi : z ∈ pythagoreanScale (convDen i) := by
      rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff] at hz ⊢
      obtain ⟨b, a, hb, h1, h2, rfl⟩ := hz
      exact ⟨b, a, lt_of_lt_of_le hb hni, h1, h2, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz_bi
    by_cases hu_le : u ≤ t
    · rcases eq_or_lt_of_le hu_le with rfl | hlt
      · exact Or.inl le_rfl
      · exact Or.inl ((pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hlt).le
    · by_cases hu_ge : t + m ≤ u
      · rcases eq_or_lt_of_le hu_ge with heq | hgt
        · simp [y, heq]
        · exact Or.inr ((pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hgt).le
      · exfalso
        have hu_lt : u < convDen i := by omega
        have hz_note : (pythagoreanScale (convDen i))[u] = scaleNoteOfExp (orbitExp i u) :=
          pythagoreanScale_convDen_getElem_lt hi hu_lt
        have hdel_u : n ≤ orbitExp i u := by
          have h := hdel (u - t) (by omega) (by omega)
          rwa [Nat.add_sub_of_le (by omega)] at h
        rcases (mem_pythagoreanScale_iff_exp hn1 _).mp hz with hz2 | ⟨b, hb, hzb⟩
        · have hlt2 : (pythagoreanScale (convDen i))[u] <
              (pythagoreanScale (convDen i))[convDen i]'(by omega) :=
            (pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hu_lt
          rw [hz2, pythagoreanScale_convDen_getElem_eq hi] at hlt2
          exact lt_irrefl _ hlt2
        · have hb_eq : orbitExp i u = b := scaleNoteOfExp_injective (hz_note.symm.trans hzb)
          omega
  rw [← convDen_getElem_div_eq_prod hi t m htm]
  exact div_mem_stepRatios_of_adjacent (pairwise_lt_pythagoreanScale n) hx_mem hy_mem hxy
    hnobetween

private lemma adj_div_eq_prod_of_orbit_gap (i n idx t₁ m : ℕ) (hi : 1 ≤ i) (hn1 : 1 ≤ n)
    (hni : n ≤ convDen i) (hidx_lt : idx + 1 < (pythagoreanScale n).length)
    (hm : 1 ≤ m) (htm : t₁ + m ≤ convDen i)
    (ht₁_eq : (pythagoreanScale n)[idx]'(by omega) =
      (pythagoreanScale (convDen i))[t₁]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega))
    (hkept₂ : t₁ + m < convDen i → orbitExp i (t₁ + m) < n)
    (hdel : ∀ s : ℕ, 1 ≤ s → s < m → n ≤ orbitExp i (t₁ + s)) :
    (pythagoreanScale n)[idx + 1]'hidx_lt / (pythagoreanScale n)[idx]'(by omega) =
      ∏ s ∈ Finset.range m, orbitStep i (t₁ + s) := by
  have hprod_eq := convDen_getElem_div_eq_prod hi t₁ m htm
  rw [← ht₁_eq] at hprod_eq
  set y := (pythagoreanScale (convDen i))[t₁ + m]'(by
    rw [length_pythagoreanScale (convDen_pos i)]; omega)
  have hy_mem_n : y ∈ pythagoreanScale n := by
    rcases eq_or_lt_of_le htm with heq | hlt
    · have hy2 : y = 2 := by simp only [y, heq]; exact pythagoreanScale_convDen_getElem_eq hi
      exact (mem_pythagoreanScale_iff_exp hn1 y).mpr (Or.inl hy2)
    · have hy_eq : y = scaleNoteOfExp (orbitExp i (t₁ + m)) :=
        pythagoreanScale_convDen_getElem_lt hi hlt
      exact (mem_pythagoreanScale_iff_exp hn1 y).mpr
        (Or.inr ⟨orbitExp i (t₁ + m), hkept₂ hlt, hy_eq⟩)
  have hlt_xy : (pythagoreanScale n)[idx]'(by omega) < y := by
    rw [ht₁_eq]
    exact (pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨idx', hidx', hy_idx'⟩ := List.mem_iff_getElem.mp hy_mem_n
  have hidx_lt' : idx < idx' := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hgt
    · exact lt_irrefl _ (hy_idx' ▸ hlt_xy)
    · exact lt_asymm (hy_idx' ▸ hlt_xy) ((pairwise_lt_pythagoreanScale n).rel_get_of_lt hgt)
  have heq_idx' : idx' = idx + 1 := by
    by_contra hne
    have hgt : idx + 1 < idx' := by omega
    have hmid_lt : (pythagoreanScale n)[idx + 1]'hidx_lt < y := by
      rw [← hy_idx']
      exact (pairwise_lt_pythagoreanScale n).rel_get_of_lt hgt
    have hmid_mem : (pythagoreanScale n)[idx + 1]'hidx_lt ∈ pythagoreanScale (convDen i) := by
      rw [mem_pythagoreanScale, mem_pythagoreanScaleFinset_iff]
      obtain ⟨b, a, hb, h1, h2, hnote⟩ := (mem_pythagoreanScaleFinset_iff n _).mp
        (mem_pythagoreanScale.mp (List.getElem_mem _))
      exact ⟨b, a, by omega, h1, h2, hnote⟩
    obtain ⟨u, hu, hu_eq⟩ := List.mem_iff_getElem.mp hmid_mem
    have hu_gt : t₁ < u := by
      by_contra hle
      have hle_q :
          (pythagoreanScale n)[idx + 1]'hidx_lt ≤ (pythagoreanScale n)[idx]'(by omega) := by
        rw [← hu_eq, ht₁_eq]
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hlt
        · exact le_rfl
        · exact ((pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hlt).le
      exact not_le_of_gt ((pairwise_lt_pythagoreanScale n).rel_get_of_lt (Nat.lt_succ_self idx))
        hle_q
    have hu_lt : u < t₁ + m := by
      by_contra hle
      have hge_q : y ≤ (pythagoreanScale n)[idx + 1]'hidx_lt := by
        rw [← hu_eq]
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hgt
        · simp [y, heq]
        · exact ((pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hgt).le
      exact not_le_of_gt hmid_lt hge_q
    have hu_lt_bi : u < convDen i := by omega
    have hdel_u : n ≤ orbitExp i u := by
      have h := hdel (u - t₁) (by omega) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at h
    have hu_note : (pythagoreanScale n)[idx + 1]'hidx_lt = scaleNoteOfExp (orbitExp i u) :=
      hu_eq.symm.trans (pythagoreanScale_convDen_getElem_lt hi hu_lt_bi)
    rcases (mem_pythagoreanScale_iff_exp hn1 ((pythagoreanScale n)[idx + 1]'hidx_lt)).mp
      (List.getElem_mem _) with h2 | ⟨b, hb, hzb⟩
    · have hlt2 : (pythagoreanScale (convDen i))[u] <
          (pythagoreanScale (convDen i))[convDen i]'(by
            rw [length_pythagoreanScale (convDen_pos i)]; omega) :=
        (pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt hu_lt_bi
      rw [hu_eq, h2, pythagoreanScale_convDen_getElem_eq hi] at hlt2
      exact lt_irrefl _ hlt2
    · have hb_eq := scaleNoteOfExp_injective (hu_note.symm.trans hzb)
      omega
  have hidx_eq : (pythagoreanScale n)[idx + 1]'hidx_lt = (pythagoreanScale n)[idx']'hidx' := by
    congr 1; exact heq_idx'.symm
  rw [hidx_eq, hy_idx', hprod_eq]

/-! ### Orbit arithmetic for Type A and Type B blocks -/

private lemma convDen_rec_sub {i : ℕ} (hi : 2 ≤ i) :
    convDen i = cfDigit i * convDen (i - 1) + convDen (i - 2) := by
  have hrec := convDen_add_two (i - 2)
  have h1 : i - 2 + 2 = i := by omega
  have h2 : i - 2 + 1 = i - 1 := by omega
  rw [h1, h2] at hrec
  exact hrec

private lemma convDen_pred_lt_self {i : ℕ} (hi : 2 ≤ i) : convDen (i - 1) < convDen i := by
  have h := convDen_lt_succ (i := i - 1) (by omega)
  have h1 : i - 1 + 1 = i := by omega
  rwa [h1] at h

private lemma orbitExp_A_eq {i : ℕ} (hodd : Odd i) (t : ℕ) :
    orbitExp i t = (t * convDen (i - 1)) % convDen i := by
  simp [orbitExp_def, hodd]

private lemma orbitExp_B_eq {i : ℕ} (heven : Even i) (t : ℕ) :
    orbitExp i t = (t * (convDen i - convDen (i - 1))) % convDen i := by
  have hnot : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  simp [orbitExp_def, hnot]

private lemma orbitExp_A_add_steps {i : ℕ} (hodd : Odd i) (t m : ℕ)
    (hm : orbitExp i t + m * convDen (i - 1) < convDen i) :
    orbitExp i (t + m) = orbitExp i t + m * convDen (i - 1) ∧
    (∀ s < m, orbitStep i (t + s) = stepI i) := by
  rw [orbitExp_A_eq hodd] at hm
  constructor
  · rw [orbitExp_A_eq hodd, orbitExp_A_eq hodd, Nat.add_mul, Nat.add_mod,
      Nat.mod_eq_of_lt (by omega : m * convDen (i - 1) < convDen i)]
    exact Nat.mod_eq_of_lt hm
  · intro s hs
    have hs1_mul : s * convDen (i - 1) + convDen (i - 1) ≤ m * convDen (i - 1) := by
      have h := Nat.mul_le_mul_right (convDen (i - 1)) (by omega : s + 1 ≤ m)
      linarith
    have hs_lt : orbitExp i (t + s) < convDen i - convDen (i - 1) := by
      rw [orbitExp_A_eq hodd, Nat.add_mul, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : s * convDen (i - 1) < convDen i),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp [orbitStep_def, hodd, hs_lt]

private lemma orbitExp_A_jump {i : ℕ} (hi : 2 ≤ i) (hodd : Odd i) (u : ℕ)
    (hge : convDen i - convDen (i - 1) ≤ orbitExp i u) :
    orbitExp i (u + 1) = orbitExp i u + convDen (i - 1) - convDen i ∧
    orbitStep i u = stepJ i := by
  have hlt_bi := orbitExp_lt (i := i) u
  have hb_lt := convDen_pred_lt_self hi
  have hnot_lt : ¬orbitExp i u < convDen i - convDen (i - 1) := by omega
  refine ⟨?_, by simp [orbitStep_def, hodd, hnot_lt]⟩
  rw [orbitExp_A_eq hodd] at hge hlt_bi
  rw [orbitExp_A_eq hodd, orbitExp_A_eq hodd, Nat.add_mul, one_mul, Nat.add_mod,
    Nat.mod_eq_of_lt hb_lt]
  have hge' : convDen i ≤ (u * convDen (i - 1)) % convDen i + convDen (i - 1) := by omega
  rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]

private lemma orbitExp_B_jump {i : ℕ} (heven : Even i) (t : ℕ)
    (hlt : orbitExp i t < convDen (i - 1)) :
    orbitExp i (t + 1) = orbitExp i t + (convDen i - convDen (i - 1)) ∧
    orbitStep i t = (stepJ i)⁻¹ := by
  have hnot : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  have hb1_pos := convDen_pos (i - 1)
  have hdiff_lt : convDen i - convDen (i - 1) < convDen i :=
    Nat.sub_lt (convDen_pos i) hb1_pos
  have hb_le : convDen (i - 1) ≤ convDen i := by
    cases i with
    | zero => exact le_rfl
    | succ m =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Nat.add_sub_cancel, convNum_convDen_zero_one.2.1, convNum_convDen_zero_one.2.2.2]
      · exact (convDen_lt_succ hm).le
  have hmod : (t * (convDen i - convDen (i - 1))) % convDen i < convDen i :=
    Nat.mod_lt _ (convDen_pos i)
  refine ⟨?_, by simp [orbitStep_def, hnot, hlt]⟩
  rw [orbitExp_B_eq heven] at hlt
  rw [orbitExp_B_eq heven, orbitExp_B_eq heven, Nat.add_mul, one_mul, Nat.add_mod,
    Nat.mod_eq_of_lt hdiff_lt]
  exact Nat.mod_eq_of_lt (by omega)

private lemma orbitExp_B_sub_steps {i : ℕ} (heven : Even i) (u m : ℕ)
    (hm : m * convDen (i - 1) ≤ orbitExp i u) :
    orbitExp i (u + m) = orbitExp i u - m * convDen (i - 1) ∧
    (∀ s < m, orbitStep i (u + s) = (stepI i)⁻¹) := by
  have hnot : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨heq_m, hsteps_m⟩ := ih (by nlinarith)
    have hsucc_mul : (m + 1) * convDen (i - 1) = m * convDen (i - 1) + convDen (i - 1) := by ring
    have hge_pred : convDen (i - 1) ≤ orbitExp i (u + m) := by omega
    have hnot_lt : ¬orbitExp i (u + m) < convDen (i - 1) := by omega
    have hdiff_lt : convDen i - convDen (i - 1) < convDen i :=
      Nat.sub_lt (convDen_pos i) (convDen_pos (i - 1))
    have hstep_succ : orbitExp i (u + m + 1) = orbitExp i (u + m) - convDen (i - 1) := by
      rw [orbitExp_B_eq heven, orbitExp_B_eq heven, Nat.add_mul, one_mul, Nat.add_mod,
        Nat.mod_eq_of_lt hdiff_lt]
      have hmod_lt : ((u + m) * (convDen i - convDen (i - 1))) % convDen i < convDen i :=
        Nat.mod_lt _ (convDen_pos i)
      have hge_bi :
          convDen i ≤
            ((u + m) * (convDen i - convDen (i - 1))) % convDen i +
              (convDen i - convDen (i - 1)) := by
        rw [orbitExp_B_eq heven] at hge_pred heq_m; omega
      rw [Nat.mod_eq_sub_mod hge_bi]
      have hsub :
          ((u + m) * (convDen i - convDen (i - 1))) % convDen i +
            (convDen i - convDen (i - 1)) - convDen i =
          ((u + m) * (convDen i - convDen (i - 1))) % convDen i - convDen (i - 1) := by
        rw [orbitExp_B_eq heven] at hge_pred heq_m; omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, hstep_succ, heq_m, Nat.succ_mul, Nat.sub_sub]
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
      · exact hsteps_m s hs'
      · simp [orbitStep_def, hnot, hnot_lt]

private lemma add_le_convDen_of_pos_orbitExp {i t m : ℕ} (ht : t < convDen i)
    (hpos : ∀ s : ℕ, 1 ≤ s → s < m → 0 < orbitExp i (t + s)) :
    t + m ≤ convDen i := by
  by_contra hgt
  have hs1 : 1 ≤ convDen i - t := by omega
  have hs2 : convDen i - t < m := by omega
  have h0 := hpos (convDen i - t) hs1 hs2
  rw [Nat.add_sub_of_le ht.le, orbitExp_convDen] at h0
  exact lt_irrefl 0 h0

private lemma A_full_block_run {i t k : ℕ} (hi : 2 ≤ i) (hodd : Odd i)
    (ht : t < convDen i)
    (hbound : orbitExp i t + k * convDen (i - 1) < convDen i)
    (hjump : convDen i - convDen (i - 1) ≤ orbitExp i t + k * convDen (i - 1)) :
    t + (k + 1) ≤ convDen i ∧
    orbitExp i (t + (k + 1)) =
      orbitExp i t + k * convDen (i - 1) + convDen (i - 1) - convDen i ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ k → orbitExp i (t + s) = orbitExp i t + s * convDen (i - 1)) ∧
    ∏ s ∈ Finset.range (k + 1), orbitStep i (t + s) = stepI i ^ k * stepJ i := by
  have hb_lt := convDen_pred_lt_self hi
  obtain ⟨heq_k, hst_k⟩ := orbitExp_A_add_steps hodd t k hbound
  obtain ⟨heq_j, hst_j⟩ := orbitExp_A_jump hi hodd (t + k) (by omega)
  have hend : orbitExp i (t + (k + 1)) =
      orbitExp i t + k * convDen (i - 1) + convDen (i - 1) - convDen i := by
    rw [← Nat.add_assoc, heq_j, heq_k]
  have hmid : ∀ s : ℕ, 1 ≤ s → s ≤ k →
      orbitExp i (t + s) = orbitExp i t + s * convDen (i - 1) := by
    intro s hs1 hs2
    have hmul : s * convDen (i - 1) ≤ k * convDen (i - 1) := Nat.mul_le_mul_right _ hs2
    obtain ⟨heq_s, _⟩ := orbitExp_A_add_steps hodd t s (by omega)
    exact heq_s
  have htm : t + (k + 1) ≤ convDen i := by
    refine add_le_convDen_of_pos_orbitExp ht (fun s hs1 hs2 ↦ ?_)
    have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
    rw [hmid s hs1 (by omega)]
    have := convDen_pos (i - 1)
    omega
  refine ⟨htm, hend, hmid, ?_⟩
  rw [Finset.prod_range_succ, hst_j,
    Finset.prod_congr rfl (fun s hs ↦ hst_k s (Finset.mem_range.mp hs)),
    Finset.prod_const, Finset.card_range]

private lemma B_full_block_run {i t k : ℕ} (hi : 2 ≤ i) (heven : Even i) (hk1 : 1 ≤ k)
    (ht : t < convDen i)
    (hsmall : orbitExp i t < convDen (i - 1))
    (hbound : k * convDen (i - 1) ≤ orbitExp i t + (convDen i - convDen (i - 1))) :
    t + (k + 1) ≤ convDen i ∧
    orbitExp i (t + (k + 1)) =
      orbitExp i t + (convDen i - convDen (i - 1)) - k * convDen (i - 1) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ k →
      orbitExp i (t + s) =
        orbitExp i t + (convDen i - convDen (i - 1)) - (s - 1) * convDen (i - 1)) ∧
    ∏ s ∈ Finset.range (k + 1), orbitStep i (t + s) = (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k := by
  have hb_lt := convDen_pred_lt_self hi
  obtain ⟨heq1, hst1⟩ := orbitExp_B_jump heven t hsmall
  obtain ⟨heq_k, hst_k⟩ := orbitExp_B_sub_steps heven (t + 1) k (by omega)
  have hend : orbitExp i (t + (k + 1)) =
      orbitExp i t + (convDen i - convDen (i - 1)) - k * convDen (i - 1) := by
    have hidx : t + (k + 1) = t + 1 + k := by omega
    rw [hidx, heq_k, heq1]
  have hmid : ∀ s : ℕ, 1 ≤ s → s ≤ k →
      orbitExp i (t + s) =
        orbitExp i t + (convDen i - convDen (i - 1)) - (s - 1) * convDen (i - 1) := by
    intro s hs1 hs2
    have hmul : (s - 1) * convDen (i - 1) ≤ k * convDen (i - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨heq_sm, _⟩ := orbitExp_B_sub_steps heven (t + 1) (s - 1) (by omega)
    have hidx : t + s = t + 1 + (s - 1) := by omega
    rw [hidx, heq_sm, heq1]
  have htm : t + (k + 1) ≤ convDen i := by
    refine add_le_convDen_of_pos_orbitExp ht (fun s hs1 hs2 ↦ ?_)
    have hmul : (s - 1) * convDen (i - 1) ≤ (k - 1) * convDen (i - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hkmul : k * convDen (i - 1) = (k - 1) * convDen (i - 1) + convDen (i - 1) := by
      cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
    rw [hmid s hs1 (by omega)]
    have := convDen_pos (i - 1)
    omega
  refine ⟨htm, hend, hmid, ?_⟩
  rw [Finset.prod_range_succ', Nat.add_zero, hst1, mul_comm]
  congr 1
  have hshift : ∀ s ∈ Finset.range k, orbitStep i (t + (s + 1)) = (stepI i)⁻¹ := by
    intro s hs
    have h := hst_k s (Finset.mem_range.mp hs)
    have hidx : t + (s + 1) = t + 1 + s := by omega
    rw [hidx]; exact h
  rw [Finset.prod_congr rfl hshift, Finset.prod_const, Finset.card_range]

/-! ### Proposition 3.1: Note deletion on convergent Pythagorean scales -/

/-- **Step ratios of deleted convergent scales (`Proposition \ref{prop:deletion}`, detail)**:
For every $i \ge 2$ and $1 \le k \le k_i - 1$, the step ratios of the
$(b_i - k b_{i-1})$-note Pythagorean scale belong to $\{I_i, I_i^k J_i\}$ when $i$ is odd
(Type A) or $\{I_i^{-1}, J_i^{-1} I_i^{-k}\}$ when $i$ is even (Type B). -/
theorem deletion_step_values {i k n : ℕ} (hi : 2 ≤ i) (hk1 : 1 ≤ k) (hk2 : k ≤ cfDigit i - 1)
    (hn : n = convDen i - k * convDen (i - 1)) :
    ∀ r ∈ stepRatios (pythagoreanScale n),
      if Odd i then r = stepI i ∨ r = stepI i ^ k * stepJ i
      else r = (stepI i)⁻¹ ∨ r = (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k := by
  have hi1 : 1 ≤ i := by omega
  have hrec := convDen_rec_sub hi
  have hb_lt := convDen_pred_lt_self hi
  have hb_prev_pos := convDen_pos (i - 2)
  have hn_gt : convDen (i - 1) < n := by
    have h1 : k + 1 ≤ cfDigit i := by omega
    have hmul : (k + 1) * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
      Nat.mul_le_mul_right _ h1
    have hadd : (k + 1) * convDen (i - 1) = k * convDen (i - 1) + convDen (i - 1) := by ring
    omega
  intro r hr
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [length_stepRatios, length_pythagoreanScale (by omega)] at hidx
  have hidx_lt : idx + 1 < (pythagoreanScale n).length := by
    rw [length_pythagoreanScale (by omega)]; omega
  have hmem_x : (pythagoreanScale n)[idx] ∈ pythagoreanScaleFinset (convDen i) := by
    have hx := (mem_pythagoreanScale_iff_exp (by omega) ((pythagoreanScale n)[idx])).mp
      (List.getElem_mem _)
    rcases hx with hx2 | ⟨b, hb, hxb⟩
    · exfalso
      have hlt : (pythagoreanScale n)[idx]'(by omega) < (pythagoreanScale n)[idx + 1]'hidx_lt :=
        (pairwise_lt_pythagoreanScale n).rel_get_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx))
      have hy := (mem_pythagoreanScale_iff_exp (by omega) ((pythagoreanScale n)[idx + 1])).mp
        (List.getElem_mem _)
      rw [hx2] at hlt
      rcases hy with hy2 | ⟨_, _, hyb'⟩
      · rw [hy2] at hlt; exact lt_irrefl _ hlt
      · obtain ⟨_, _, _, _, h2, _⟩ := (mem_pythagoreanScaleFinset_iff n _).mp
          (scaleNoteOfExp_mem_finset (by omega))
        linarith
    · rw [hxb]
      exact scaleNoteOfExp_mem_finset (by omega)
  have hmem_x_list : (pythagoreanScale n)[idx] ∈ pythagoreanScale (convDen i) :=
    mem_pythagoreanScale.mpr hmem_x
  obtain ⟨t₁, ht₁_len, ht₁_eq⟩ := List.mem_iff_getElem.mp hmem_x_list
  rw [length_pythagoreanScale (convDen_pos i)] at ht₁_len
  have ht₁_lt : t₁ < convDen i := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht₁_len) with rfl | hlt
    · exfalso
      have h2eq : (pythagoreanScale n)[idx] = 2 :=
        ht₁_eq.symm.trans (pythagoreanScale_convDen_getElem_eq hi1)
      have hlt : (pythagoreanScale n)[idx]'(by omega) < (pythagoreanScale n)[idx + 1]'hidx_lt :=
        (pairwise_lt_pythagoreanScale n).rel_get_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx))
      rw [h2eq] at hlt
      have hy_mem : (pythagoreanScale n)[idx + 1] ∈ pythagoreanScaleFinset (convDen i) := by
        rw [← mem_pythagoreanScale]
        have hy := (mem_pythagoreanScale_iff_exp (by omega) ((pythagoreanScale n)[idx + 1])).mp
          (List.getElem_mem _)
        rcases hy with hy2 | ⟨b', hb', hyb'⟩
        · rw [hy2, ← pythagoreanScale_convDen_getElem_eq hi1]; exact List.getElem_mem _
        · rw [mem_pythagoreanScale, hyb']; exact scaleNoteOfExp_mem_finset (by omega)
      obtain ⟨_, _, _, _, h2, _⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hy_mem
      linarith
    · exact hlt
  have ht₁_exp : orbitExp i t₁ < n := by
    have ht₁_note : scaleNoteOfExp (orbitExp i t₁) = (pythagoreanScale n)[idx] :=
      (pythagoreanScale_convDen_getElem_lt hi1 ht₁_lt).symm.trans ht₁_eq
    rcases (mem_pythagoreanScale_iff_exp (by omega) ((pythagoreanScale n)[idx])).mp
      (List.getElem_mem _) with hx2 | ⟨b, hb, hxb⟩
    · exfalso
      have hlt : (pythagoreanScale n)[idx]'(by omega) < (pythagoreanScale n)[idx + 1]'hidx_lt :=
        (pairwise_lt_pythagoreanScale n).rel_get_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx))
      rw [hx2] at hlt
      have hy_mem : (pythagoreanScale n)[idx + 1] ∈ pythagoreanScaleFinset n := by
        rw [← mem_pythagoreanScale]; exact List.getElem_mem _
      obtain ⟨_, _, _, _, h2, _⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hy_mem
      linarith
    · rw [scaleNoteOfExp_injective (ht₁_note.trans hxb)]; exact hb
  have hk_mul : k * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [getElem_stepRatios]
  by_cases hodd : Odd i
  · simp only [hodd, ↓reduceIte]
    by_cases hsmall : orbitExp i t₁ < n - convDen (i - 1)
    · left
      obtain ⟨_, hst1⟩ := orbitExp_A_add_steps hodd t₁ 1 (by omega)
      rw [adj_div_eq_prod_of_orbit_gap i n idx t₁ 1 hi1 (by omega) (by omega) hidx_lt le_rfl
        (by omega) ht₁_eq.symm (fun _ ↦ by omega) (fun _ _ h ↦ by omega),
        Finset.prod_range_one]
      exact hst1 0 zero_lt_one
    · right
      have hbound : orbitExp i t₁ + k * convDen (i - 1) < convDen i := by omega
      have hjump : convDen i - convDen (i - 1) ≤ orbitExp i t₁ + k * convDen (i - 1) := by omega
      obtain ⟨htm, hend, hmid, hprod⟩ := A_full_block_run hi hodd ht₁_lt hbound hjump
      rw [adj_div_eq_prod_of_orbit_gap i n idx t₁ (k + 1) hi1 (by omega) (by omega) hidx_lt
        (by omega) htm ht₁_eq.symm (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) :=
            Nat.mul_le_mul_right _ hs1
          rw [hmid s hs1 (by omega)]; omega)]
      exact hprod
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte]
    by_cases hsmall : orbitExp i t₁ < convDen (i - 1)
    · right
      have hbound : k * convDen (i - 1) ≤ orbitExp i t₁ + (convDen i - convDen (i - 1)) := by omega
      obtain ⟨htm, hend, hmid, hprod⟩ := B_full_block_run hi heven hk1 ht₁_lt hsmall hbound
      rw [adj_div_eq_prod_of_orbit_gap i n idx t₁ (k + 1) hi1 (by omega) (by omega) hidx_lt
        (by omega) htm ht₁_eq.symm (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ (k - 1) * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hkmul : k * convDen (i - 1) = (k - 1) * convDen (i - 1) + convDen (i - 1) := by
            cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          rw [hmid s hs1 (by omega)]; omega)]
      exact hprod
    · left
      obtain ⟨_, hst1⟩ := orbitExp_B_sub_steps heven t₁ 1 (by omega)
      rw [adj_div_eq_prod_of_orbit_gap i n idx t₁ 1 hi1 (by omega) (by omega) hidx_lt le_rfl
        (by omega) ht₁_eq.symm (fun _ ↦ by omega) (fun _ _ h ↦ by omega),
        Finset.prod_range_one]
      exact hst1 0 zero_lt_one

/-- **Proposition 3.1 (`Proposition \ref{prop:deletion}` in `2StepProperty.tex`)**:
For any integers $i \ge 2$ and $0 \le k \le k_i - 1$, the $(b_i - k b_{i-1})$-note
Pythagorean scale has the $2$-step property. -/
theorem deletion_hasTwoStepProperty {i k : ℕ} (hi : 2 ≤ i) (hk : k ≤ cfDigit i - 1) :
    HasTwoStepProperty (convDen i - k * convDen (i - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simpa using convergent_hasTwoStepProperty hi
  have hi1 : 1 ≤ i := by omega
  have hrec := convDen_rec_sub hi
  have hb_lt := convDen_pred_lt_self hi
  have hb_prev_pos := convDen_pos (i - 2)
  have hb1_pos := convDen_pos (i - 1)
  have hk_mul : k * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h1 : k + 1 ≤ cfDigit i := by omega
  have hmul_k1 : (k + 1) * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
    Nat.mul_le_mul_right _ h1
  have hadd_k1 : (k + 1) * convDen (i - 1) = k * convDen (i - 1) + convDen (i - 1) := by ring
  set n := convDen i - k * convDen (i - 1)
  have hn_def : n = convDen i - k * convDen (i - 1) := rfl
  have hn_gt : convDen (i - 1) < n := by omega
  have hn_le : n ≤ convDen i := by omega
  have hvals := deletion_step_values hi hk1 hk hn_def
  rw [hasTwoStepProperty_iff, stepCount_def]
  by_cases hodd : Odd i
  · have hmemI : stepI i ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨heq1, hst1⟩ := orbitExp_A_add_steps hodd 0 1
        (by simp only [orbitExp_zero, zero_add, one_mul]; exact hb_lt)
      have hgap := step_of_orbit_gap i n 0 1 hi1 (by omega) hn_le le_rfl (by omega)
        (by rw [orbitExp_zero]; omega)
        (fun _ ↦ by rw [heq1, orbitExp_zero]; omega) (fun _ _ h ↦ by omega)
      rw [Finset.prod_range_one, hst1 0 zero_lt_one] at hgap
      exact hgap
    have hmemJ : stepI i ^ k * stepJ i ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ :=
        exists_orbitExp_eq hi1 (by omega : n - convDen (i - 1) < convDen i)
      obtain ⟨htm, hend, hmid, hprod⟩ :=
        A_full_block_run (k := k) hi hodd ht₁ (by omega) (by omega)
      have hgap := step_of_orbit_gap i n t₁ (k + 1) hi1 (by omega) hn_le (by omega) htm
        (by omega) (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) :=
            Nat.mul_le_mul_right _ hs1
          rw [hmid s hs1 (by omega)]; omega)
      rwa [hprod] at hgap
    have hne : stepI i ≠ stepI i ^ k * stepJ i := by
      intro heq
      have hlog : Real.logb 2 (stepI i : ℝ) =
          Real.logb 2 (((stepI i ^ k * stepJ i : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
          (by exact_mod_cast (stepJ_pos i).ne'),
        Real.logb_pow] at hlog
      obtain ⟨hI_gt, hJ_gt⟩ := (step_gt_one_of_parity hi1).1 hodd
      have hI_log : 0 < Real.logb 2 (stepI i : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hI_gt)
      have hJ_log : 0 < Real.logb 2 (stepJ i : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hJ_gt)
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hperm : (stepRatios (pythagoreanScale n)).dedup.Perm [stepI i, stepI i ^ k * stepJ i] := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        (List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩)]
      intro r
      simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hr ↦ by simpa [hodd] using hvals r hr,
        fun hr ↦ hr.elim (fun h ↦ h ▸ hmemI) (fun h ↦ h ▸ hmemJ)⟩
    rw [hperm.length_eq]; rfl
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    have hmemI : (stepI i)⁻¹ ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ := exists_orbitExp_eq hi1 (by omega : convDen (i - 1) < convDen i)
      obtain ⟨_, hst1⟩ := orbitExp_B_sub_steps heven t₁ 1 (by omega)
      have hgap := step_of_orbit_gap i n t₁ 1 hi1 (by omega) hn_le le_rfl (by omega)
        (by omega) (fun _ ↦ by omega) (fun _ _ h ↦ by omega)
      rw [Finset.prod_range_one, hst1 0 zero_lt_one] at hgap
      exact hgap
    have hmemJ : (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨htm, hend, hmid, hprod⟩ :=
        B_full_block_run hi heven hk1 (convDen_pos i)
          (by rw [orbitExp_zero]; exact convDen_pos _)
          (by rw [orbitExp_zero]; omega)
      have hgap := step_of_orbit_gap i n 0 (k + 1) hi1 (by omega) hn_le (by omega) htm
        (by rw [orbitExp_zero]; omega) (fun _ ↦ by rw [hend, orbitExp_zero]; omega)
        (fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ (k - 1) * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hkmul : k * convDen (i - 1) = (k - 1) * convDen (i - 1) + convDen (i - 1) := by
            cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
          rw [hmid s hs1 (by omega)]; omega)
      rwa [hprod] at hgap
    have hne : (stepI i)⁻¹ ≠ (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k := by
      intro heq
      have hlog : Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) =
          Real.logb 2 ((((stepJ i)⁻¹ * (stepI i)⁻¹ ^ k : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (by exact_mod_cast (inv_pos.mpr (stepJ_pos i)).ne')
          (pow_ne_zero _ (by exact_mod_cast (inv_pos.mpr (stepI_pos i)).ne')),
        Real.logb_pow] at hlog
      obtain ⟨hI_gt, hJ_gt⟩ := (step_gt_one_of_parity hi1).2 heven
      have hI_log : 0 < Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hI_gt)
      have hJ_log : 0 < Real.logb 2 (((stepJ i)⁻¹ : ℚ) : ℝ) := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hJ_gt)
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hperm :
        (stepRatios (pythagoreanScale n)).dedup.Perm
          [(stepI i)⁻¹, (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k] := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        (List.nodup_cons.mpr
          ⟨by simp only [List.mem_singleton]; exact hne, List.nodup_singleton _⟩)]
      intro r
      simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hr ↦ by simpa [hodd] using hvals r hr,
        fun hr ↦ hr.elim (fun h ↦ h ▸ hmemI) (fun h ↦ h ▸ hmemJ)⟩
    rw [hperm.length_eq]; rfl

/-! ### Converse: intermediate scale sizes fail the 2-step property -/

/-- **Intermediate scale sizes (`Section 4` in `2StepProperty.tex`)**:
For every $i \ge 2$, $1 \le k \le k_i$, and integer $n$ satisfying $b_{i-1} < n$ and
$b_i - k b_{i-1} < n < b_i - (k - 1) b_{i-1}$, partial deletion across the $b_{i-1}$ blocks
produces at least three distinct step ratios, so $P_n$ does not have the $2$-step property. -/
theorem intermediate_not_hasTwoStepProperty {i k n : ℕ} (hi : 2 ≤ i)
    (hk1 : 1 ≤ k) (hk2 : k ≤ cfDigit i)
    (hprev : convDen (i - 1) < n)
    (hlow : convDen i - k * convDen (i - 1) < n)
    (hhigh : n < convDen i - (k - 1) * convDen (i - 1)) :
    ¬HasTwoStepProperty n := by
  have hi1 : 1 ≤ i := by omega
  have hrec := convDen_rec_sub hi
  have hb_lt := convDen_pred_lt_self hi
  have hb_prev_pos := convDen_pos (i - 2)
  have hb1_pos := convDen_pos (i - 1)
  have hk_pos : 1 ≤ k * convDen (i - 1) := Nat.mul_pos hk1 hb1_pos
  have hkmul : k * convDen (i - 1) = (k - 1) * convDen (i - 1) + convDen (i - 1) := by
    cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
  have hk_mul : k * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
    Nat.mul_le_mul_right _ hk2
  have hkm1_mul : (k - 1) * convDen (i - 1) ≤ cfDigit i * convDen (i - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hni : n < convDen i := by
    have : 0 ≤ (k - 1) * convDen (i - 1) := Nat.zero_le _
    omega
  rw [hasTwoStepProperty_iff, stepCount_def]
  by_cases hodd : Odd i
  · have hmem1 : stepI i ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨heq1, hst1⟩ := orbitExp_A_add_steps hodd 0 1
        (by simp only [orbitExp_zero, zero_add, one_mul]; exact hb_lt)
      have hgap := step_of_orbit_gap i n 0 1 hi1 (by omega) hni.le le_rfl (by omega)
        (by rw [orbitExp_zero]; omega)
        (fun _ ↦ by rw [heq1, orbitExp_zero]; omega) (fun _ _ h ↦ by omega)
      rw [Finset.prod_range_one, hst1 0 zero_lt_one] at hgap
      exact hgap
    have hmem2 : stepI i ^ (k - 1) * stepJ i ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ :=
        exists_orbitExp_eq hi1 (by omega : convDen i - k * convDen (i - 1) < convDen i)
      obtain ⟨heq_k1, hst_k1⟩ := orbitExp_A_add_steps hodd t₁ (k - 1) (by omega)
      obtain ⟨heq_j, hst_j⟩ := orbitExp_A_jump hi hodd (t₁ + (k - 1)) (by omega)
      have hzero : orbitExp i (t₁ + k) = 0 := by
        have hk_eq : t₁ + k = t₁ + (k - 1) + 1 := by omega
        rw [hk_eq, heq_j, heq_k1]; omega
      have hrun_s : ∀ s : ℕ, 1 ≤ s → s < k →
          orbitExp i (t₁ + s) = orbitExp i t₁ + s * convDen (i - 1) := by
        intro s hs1 hs2
        have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
        have hslt : s * convDen (i - 1) ≤ (k - 1) * convDen (i - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact (orbitExp_A_add_steps hodd t₁ s (by omega)).1
      have htk_le : t₁ + k ≤ convDen i :=
        add_le_convDen_of_pos_orbitExp ht₁ (fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
          rw [hrun_s s hs1 hs2]; omega)
      have hgap := step_of_orbit_gap i n t₁ k hi1 (by omega) hni.le hk1 htk_le (by omega)
        (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
          rw [hrun_s s hs1 hs2]; omega)
      have hk_sub : k = (k - 1) + 1 := by omega
      rw [hk_sub, Finset.prod_range_succ, hst_j,
        Finset.prod_congr rfl (fun s hs ↦ hst_k1 s (Finset.mem_range.mp hs)),
        Finset.prod_const, Finset.card_range] at hgap
      exact hgap
    have hmem3 : stepI i ^ k * stepJ i ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ :=
        exists_orbitExp_eq hi1 (by omega : convDen i - k * convDen (i - 1) - 1 < convDen i)
      obtain ⟨htm, hend, hmid, hprod⟩ :=
        A_full_block_run (k := k) hi hodd ht₁ (by omega) (by omega)
      have hgap := step_of_orbit_gap i n t₁ (k + 1) hi1 (by omega) hni.le (by omega) htm
        (by omega) (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : 1 * convDen (i - 1) ≤ s * convDen (i - 1) := Nat.mul_le_mul_right _ hs1
          rw [hmid s hs1 (by omega)]; omega)
      rwa [hprod] at hgap
    obtain ⟨hI_gt, hJ_gt⟩ := (step_gt_one_of_parity hi1).1 hodd
    have hI_log : 0 < Real.logb 2 (stepI i : ℝ) := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hI_gt)
    have hJ_log : 0 < Real.logb 2 (stepJ i : ℝ) := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hJ_gt)
    have hne12 : stepI i ≠ stepI i ^ (k - 1) * stepJ i := by
      intro heq
      rcases eq_or_lt_of_le hk1 with rfl | hk_gt
      · simp only [Nat.sub_self, pow_zero, one_mul] at heq
        exact stepI_ne_stepJ i heq
      · have hlog : Real.logb 2 (stepI i : ℝ) =
            Real.logb 2 (((stepI i ^ (k - 1) * stepJ i : ℚ) : ℝ)) := by
          exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
        rw [Rat.cast_mul, Rat.cast_pow,
          Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
            (by exact_mod_cast (stepJ_pos i).ne'),
          Real.logb_pow] at hlog
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        rw [hk1_cast] at hlog; nlinarith
    have hne23 : stepI i ^ (k - 1) * stepJ i ≠ stepI i ^ k * stepJ i := by
      intro heq
      have hlog : Real.logb 2 (((stepI i ^ (k - 1) * stepJ i : ℚ) : ℝ)) =
          Real.logb 2 (((stepI i ^ k * stepJ i : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
          (by exact_mod_cast (stepJ_pos i).ne'),
        Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
          (by exact_mod_cast (stepJ_pos i).ne'),
        Real.logb_pow, Real.logb_pow] at hlog
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hk1_cast] at hlog; linarith
    have hne13 : stepI i ≠ stepI i ^ k * stepJ i := by
      intro heq
      have hlog : Real.logb 2 (stepI i : ℝ) =
          Real.logb 2 (((stepI i ^ k * stepJ i : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
          (by exact_mod_cast (stepJ_pos i).ne'),
        Real.logb_pow] at hlog
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hsub_fin : ({stepI i, stepI i ^ (k - 1) * stepJ i, stepI i ^ k * stepJ i} : Finset ℚ) ⊆
        (stepRatios (pythagoreanScale n)).toFinset := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [List.mem_toFinset]
      rcases hr with rfl | rfl | rfl
      · exact hmem1
      · exact hmem2
      · exact hmem3
    have hcard3 :
        ({stepI i, stepI i ^ (k - 1) * stepJ i, stepI i ^ k * stepJ i} : Finset ℚ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
    have hlen_ge : 3 ≤ (stepRatios (pythagoreanScale n)).dedup.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hto : (stepRatios (pythagoreanScale n)).dedup.toFinset =
          (stepRatios (pythagoreanScale n)).toFinset := by
        ext x; simp
      rw [hto, ← hcard3]
      exact Finset.card_le_card hsub_fin
    omega
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    have hmem1 : (stepI i)⁻¹ ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ := exists_orbitExp_eq hi1 (by omega : convDen (i - 1) < convDen i)
      obtain ⟨_, hst1⟩ := orbitExp_B_sub_steps heven t₁ 1 (by omega)
      have hgap := step_of_orbit_gap i n t₁ 1 hi1 (by omega) hni.le le_rfl (by omega)
        (by omega) (fun _ ↦ by omega) (fun _ _ h ↦ by omega)
      rw [Finset.prod_range_one, hst1 0 zero_lt_one] at hgap
      exact hgap
    have hmem2 : (stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1) ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨heq1, hst1⟩ :=
        orbitExp_B_jump heven 0 (by rw [orbitExp_zero]; exact convDen_pos _)
      have hk1_le : (k - 1) * convDen (i - 1) ≤ orbitExp i (0 + 1) := by
        rw [heq1, orbitExp_zero]; omega
      obtain ⟨heq_k1, hst_k1⟩ := orbitExp_B_sub_steps heven (0 + 1) (k - 1) hk1_le
      have hk_le_bi : 0 + k ≤ convDen i := by
        have : k ≤ k * convDen (i - 1) := Nat.le_mul_of_pos_right _ (convDen_pos (i - 1))
        omega
      have hgap := step_of_orbit_gap i n 0 k hi1 (by omega) hni.le hk1 hk_le_bi
        (by rw [orbitExp_zero]; omega)
        (fun _ ↦ by
          have hk_eq : 0 + k = 0 + 1 + (k - 1) := by omega
          rw [hk_eq, heq_k1, heq1, orbitExp_zero]; omega)
        (fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ (k - 2) * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hk2_eq : (k - 1) * convDen (i - 1) =
              (k - 2) * convDen (i - 1) + convDen (i - 1) := by
            cases k with
            | zero => omega
            | succ k' =>
              cases k' with
              | zero => omega
              | succ k'' => simp [Nat.succ_mul]
          obtain ⟨heq_sm, _⟩ := orbitExp_B_sub_steps heven (0 + 1) (s - 1) (by omega)
          have hidx_s : 0 + s = 0 + 1 + (s - 1) := by omega
          rw [hidx_s, heq_sm, heq1, orbitExp_zero]; omega)
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, Finset.prod_range_succ', Nat.add_zero, hst1, mul_comm] at hgap
      have hshift : ∀ s ∈ Finset.range (k - 1), orbitStep i (0 + (s + 1)) = (stepI i)⁻¹ := by
        intro s hs
        have h := hst_k1 s (Finset.mem_range.mp hs)
        have hidx : 0 + (s + 1) = 0 + 1 + s := by omega
        rw [hidx]; exact h
      rw [Finset.prod_congr rfl hshift, Finset.prod_const, Finset.card_range] at hgap
      exact hgap
    have hmem3 : (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k ∈ stepRatios (pythagoreanScale n) := by
      obtain ⟨t₁, ht₁, hbt₁⟩ :=
        exists_orbitExp_eq hi1 (by omega : convDen (i - 1) - 1 < convDen i)
      obtain ⟨htm, hend, hmid, hprod⟩ :=
        B_full_block_run hi heven hk1 ht₁ (by omega) (by omega)
      have hgap := step_of_orbit_gap i n t₁ (k + 1) hi1 (by omega) hni.le (by omega) htm
        (by omega) (fun _ ↦ by omega)
        (fun s hs1 hs2 ↦ by
          have hmul : (s - 1) * convDen (i - 1) ≤ (k - 1) * convDen (i - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hmid s hs1 (by omega)]; omega)
      rwa [hprod] at hgap
    obtain ⟨hI_gt, hJ_gt⟩ := (step_gt_one_of_parity hi1).2 heven
    have hI_log : 0 < Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hI_gt)
    have hJ_log : 0 < Real.logb 2 (((stepJ i)⁻¹ : ℚ) : ℝ) := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) zero_lt_one (by exact_mod_cast hJ_gt)
    have hne12 : (stepI i)⁻¹ ≠ (stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1) := by
      intro heq
      rcases eq_or_lt_of_le hk1 with rfl | hk_gt
      · simp only [Nat.sub_self, pow_zero, mul_one] at heq
        exact stepI_ne_stepJ i (inv_injective heq)
      · have hlog : Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) =
            Real.logb 2 ((((stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1) : ℚ) : ℝ)) := by
          exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
        rw [Rat.cast_mul, Rat.cast_pow,
          Real.logb_mul (by exact_mod_cast (inv_pos.mpr (stepJ_pos i)).ne')
            (pow_ne_zero _ (by exact_mod_cast (inv_pos.mpr (stepI_pos i)).ne')),
          Real.logb_pow] at hlog
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        rw [hk1_cast] at hlog; nlinarith
    have hne23 : (stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1) ≠ (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k := by
      intro heq
      have hlog : Real.logb 2 ((((stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1) : ℚ) : ℝ)) =
          Real.logb 2 ((((stepJ i)⁻¹ * (stepI i)⁻¹ ^ k : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (by exact_mod_cast (inv_pos.mpr (stepJ_pos i)).ne')
          (pow_ne_zero _ (by exact_mod_cast (inv_pos.mpr (stepI_pos i)).ne')),
        Real.logb_mul (by exact_mod_cast (inv_pos.mpr (stepJ_pos i)).ne')
          (pow_ne_zero _ (by exact_mod_cast (inv_pos.mpr (stepI_pos i)).ne')),
        Real.logb_pow, Real.logb_pow] at hlog
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hk1_cast] at hlog; linarith
    have hne13 : (stepI i)⁻¹ ≠ (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k := by
      intro heq
      have hlog : Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) =
          Real.logb 2 ((((stepJ i)⁻¹ * (stepI i)⁻¹ ^ k : ℚ) : ℝ)) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
      rw [Rat.cast_mul, Rat.cast_pow,
        Real.logb_mul (by exact_mod_cast (inv_pos.mpr (stepJ_pos i)).ne')
          (pow_ne_zero _ (by exact_mod_cast (inv_pos.mpr (stepI_pos i)).ne')),
        Real.logb_pow] at hlog
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hsub_fin :
        ({(stepI i)⁻¹, (stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1),
          (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k} : Finset ℚ) ⊆
        (stepRatios (pythagoreanScale n)).toFinset := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [List.mem_toFinset]
      rcases hr with rfl | rfl | rfl
      · exact hmem1
      · exact hmem2
      · exact hmem3
    have hcard3 :
        ({(stepI i)⁻¹, (stepJ i)⁻¹ * (stepI i)⁻¹ ^ (k - 1),
          (stepJ i)⁻¹ * (stepI i)⁻¹ ^ k} : Finset ℚ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
    have hlen_ge : 3 ≤ (stepRatios (pythagoreanScale n)).dedup.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hto : (stepRatios (pythagoreanScale n)).dedup.toFinset =
          (stepRatios (pythagoreanScale n)).toFinset := by
        ext x; simp
      rw [hto, ← hcard3]
      exact Finset.card_le_card hsub_fin
    omega

/-! ### Main Theorem (`Theorem \ref{thm:main}`) -/

/-- **Main Theorem (`Theorem \ref{thm:main}` in `2StepProperty.tex`)**:
For any integer $n \ge 2$, the $n$-note Pythagorean scale $P_n$ has the $2$-step property if and
only if $n$ is the denominator of a semi-convergent of $\log_2(3)$. -/
theorem twoStepProperty_iff_isSemiconvergentDen {n : ℕ} (hn : 2 ≤ n) :
    HasTwoStepProperty n ↔ log2Three.IsSemiconvergentDen n := by
  constructor
  · intro h2
    obtain ⟨i, hi, hlo, hhi⟩ := exists_convDen_interval hn
    rcases eq_or_lt_of_le hlo with rfl | hprev
    · have h2_le : 2 ≤ i - 1 := by
        by_contra hlt
        have hle1 : i - 1 ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [h0, convNum_convDen_zero_one.2.1] at hn; omega
        · rw [h1, convNum_convDen_zero_one.2.2.2] at hn; omega
      refine ⟨i - 1, 0, Nat.zero_le _, ?_⟩
      rw [Real.semiconvergent_zero]
      rfl
    · have hrec := convDen_rec_sub hi
      have hb_pos := convDen_pos (i - 1)
      have hb_prev_pos := convDen_pos (i - 2)
      have hlow_bound : convDen i - cfDigit i * convDen (i - 1) < n := by
        have hle : convDen (i - 2) ≤ convDen (i - 1) := by
          rcases eq_or_lt_of_le hi with rfl | hgt
          · simp [convNum_convDen_zero_one.2.1, convNum_convDen_zero_one.2.2.2]
          · have hlt := convDen_lt_succ (i := i - 2) (by omega)
            have hidx : i - 2 + 1 = i - 1 := by omega
            rw [hidx] at hlt; exact hlt.le
        omega
      have hex_k : ∃ k : ℕ, 1 ≤ k ∧ k ≤ cfDigit i ∧
          convDen i - k * convDen (i - 1) ≤ n ∧
          n < convDen i - (k - 1) * convDen (i - 1) := by
        set d := convDen i - n
        have hd_def : d = convDen i - n := rfl
        set q := d / convDen (i - 1)
        have hmod : q * convDen (i - 1) + d % convDen (i - 1) = d := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod d (convDen (i - 1))
        have hd_lt : d < cfDigit i * convDen (i - 1) := by omega
        have hq_lt : q < cfDigit i := (Nat.div_lt_iff_lt_mul hb_pos).mpr hd_lt
        by_cases hrem0 : d % convDen (i - 1) = 0
        · have hqd : q * convDen (i - 1) = d := by omega
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
            · rw [hq0, Nat.zero_mul] at hqd; omega
            · exact hq_pos
          have hkmul : q * convDen (i - 1) = (q - 1) * convDen (i - 1) + convDen (i - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1]
            rw [Nat.succ_mul]
          have hq_ge1 : convDen (i - 1) ≤ q * convDen (i - 1) := by
            simpa using Nat.mul_le_mul_right (convDen (i - 1)) hq1
          refine ⟨q, hq1, hq_lt.le, ?_, ?_⟩
          · rw [hqd, hd_def]; omega
          · rw [hkmul] at hqd; rw [hd_def] at hqd; omega
        · have hrem := Nat.mod_lt d hb_pos
          have hmul : (q + 1) * convDen (i - 1) =
              q * convDen (i - 1) + convDen (i - 1) := by ring
          have hq_lt_d : q * convDen (i - 1) < convDen i - n := by omega
          refine ⟨q + 1, Nat.succ_pos _, by omega, by omega, ?_⟩
          have hsub1 : q + 1 - 1 = q := Nat.add_sub_cancel q 1
          rw [hsub1]
          omega
      obtain ⟨k, hk1, hk2, hle_k, hlt_k1⟩ := hex_k
      rcases eq_or_lt_of_le hle_k with heq_k | hlt_k
      · have hk_le_sub : k ≤ cfDigit i - 1 := by
          by_contra hnot
          have hk_eq : k = cfDigit i := by omega
          rw [hk_eq] at heq_k
          omega
        have h1 : i - 2 + 1 = i - 1 := by omega
        have h2_idx : i - 2 + 2 = i := by omega
        have hk_le_pq : k ≤ log2Three.partialQuotient (i - 2 + 1) := by
          have hk2' : k ≤ cfDigit (i - 2 + 2) := by rwa [h2_idx]
          exact hk2'
        have hsub := Real.den_convergent_sub_mul_eq_den_semiconvergent
          (ξ := log2Three) (i := i - 2) (k' := k)
          (not_terminatedAt_log2Three _) hk_le_pq
        rw [h1, h2_idx] at hsub
        change convDen i - k * convDen (i - 1) = _ at hsub
        refine ⟨i - 2, log2Three.partialQuotient (i - 2 + 1) - k, Nat.sub_le _ _, ?_⟩
        rw [h1]; exact heq_k.symm.trans hsub
      · exact False.elim (intermediate_not_hasTwoStepProperty hi hk1 hk2 hprev hlt_k hlt_k1 h2)
  · rintro ⟨m, j, hj, hden⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [Real.semiconvergent_zero] at hden
      have h2_le : 2 ≤ m := by
        by_contra hlt
        have hle1 : m ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [h0] at hden; change n = convDen 0 at hden
          rw [convNum_convDen_zero_one.2.1] at hden; omega
        · rw [h1] at hden; change n = convDen 1 at hden
          rw [convNum_convDen_zero_one.2.2.2] at hden; omega
      have hdel := deletion_hasTwoStepProperty (i := m) (k := 0) h2_le (Nat.zero_le _)
      simp only [Nat.zero_mul, Nat.sub_zero] at hdel
      rwa [hden]
    · have hk_le : log2Three.partialQuotient (m + 1) - j ≤ cfDigit (m + 2) - 1 := by
        change cfDigit (m + 2) - j ≤ cfDigit (m + 2) - 1; omega
      have hsub := Real.den_convergent_sub_mul_eq_den_semiconvergent
        (ξ := log2Three) (i := m) (k' := log2Three.partialQuotient (m + 1) - j)
        (not_terminatedAt_log2Three _) (Nat.sub_le _ _)
      have hjj : log2Three.partialQuotient (m + 1) -
          (log2Three.partialQuotient (m + 1) - j) = j := Nat.sub_sub_self hj
      rw [hjj] at hsub
      rw [hden, ← hsub]
      exact deletion_hasTwoStepProperty (by omega) hk_le

end Papers.arxiv_2512_09956

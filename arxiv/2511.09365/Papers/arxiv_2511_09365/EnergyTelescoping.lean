module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.Positivity
public import Papers.arxiv_2511_09365.Projections

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Energy Telescoping and Monochromatic Extraction

This module formalizes Section 7.3 (up to the large-projection positivity inequality and the
extraction from `\label{desired-result}`, lines 878–934) and Section 1.1 (infinite monochromatic
pairs from a finite colouring bound, line 213) of Green and Sawhney (`arXiv:2511.09365v2`) under
standard Lean axioms.

## Main declarations

* `scaleQ`: projection progression step $Q_j = V^{4^{e(j)} - 2 \cdot 4^{e(j')} + 1}$ with
  divisibility and size bounds.
* `nextInFinset`: successor $i_+$ in a finite set $I \subset \mathbb{N}$, with injectivity and
  image identities on $I_* = I \setminus \{\max I\}$.
* `projSmall`, `projLarge`: small and large averaging projections $\Pi^{\mathrm{sml}}_{i,j}$ and
  $\Pi^{\mathrm{lrg}}_{i,j}$.
* `large_proj_positivity`: positivity with large projections $\Pi^{\mathrm{lrg}}_{i,j}$ via
  maximal averaging, almost-periodicity, and
  approximate Pythagoras telescoping.
* `exists_monochromatic_of_desired_result`: extraction of a monochromatic pair $\{x + y, xy\}$
  with $x > y > 2$ from `\label{desired-result}` (lines 900–906).
* `infinite_monochromatic_of_finite_bound`: deduction of infinitely many monochromatic pairs
  $\{x + y, xy\}$ with $x > y > 2$ for every finite colouring from a finite-bound theorem
  (Section 1.1, line 213).

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 1.1 (line 213): `infinite_monochromatic_of_finite_bound`.
* Section 7.3 (`\label{pi-pm}`, lines 878–934): `scaleQ`, `nextInFinset`, `projSmall`, `projLarge`,
  `large_proj_positivity`, `exists_monochromatic_of_desired_result`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Projection Scales, Finset Successors, and Projection Operators -/

/-- Projection progression step $Q_j = V^{4^{e(j)} - 2 \cdot 4^{e(j')} + 1}$
(Section 7.3, line 878). -/
noncomputable def scaleQ (C_inv r : ℕ) (e : ℕ → ℕ) (j' j : ℕ) : ℕ :=
  (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j') + 1)

/-- Definitional equality for `scaleQ`. -/
theorem scaleQ_def (C_inv r : ℕ) (e : ℕ → ℕ) (j' j : ℕ) :
    scaleQ C_inv r e j' j = (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j') + 1) := by rfl

/-- `scaleQ` is always at least `1`. -/
theorem scaleQ_pos (C_inv r : ℕ) (e : ℕ → ℕ) (j' j : ℕ) : 1 ≤ scaleQ C_inv r e j' j := by
  rw [scaleQ_def]; exact Nat.one_le_pow _ _ (paramV_pos C_inv r)

/-- `scaleQ` is bounded above by `V ^ (4 ^ (e j))`. -/
theorem scaleQ_le_paramV_pow (C_inv r : ℕ) (e : ℕ → ℕ) (j' j : ℕ) :
    scaleQ C_inv r e j' j ≤ (paramV C_inv r) ^ (4 ^ (e j)) := by
  rw [scaleQ_def]
  have h1 : 1 ≤ 4 ^ (e j') := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 4 ^ (e j) := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.pow_le_pow_right (paramV_pos C_inv r) (by omega)

/-- `scaleQ` is bounded above by `V ^ (4 ^ (paramT C₀ r))` whenever `e j ≤ paramT C₀ r`. -/
theorem scaleQ_le_top (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (j' j : ℕ) (hj : e j ≤ paramT C₀ r) :
    scaleQ C_inv r e j' j ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
  (scaleQ_le_paramV_pow C_inv r e j' j).trans
    (Nat.pow_le_pow_right (paramV_pos C_inv r) (Nat.pow_le_pow_right (by norm_num) hj))

/-- Divisibility `Q_{j-1} ∣ b_j / b_{j'}^2` when `e j' < e (j - 1) < e j`
(Section 7.3, line 891). -/
theorem scaleQ_dvd_ratio (C_inv r : ℕ) (e : ℕ → ℕ) {j' j : ℕ}
    (h1 : e j' < e (j - 1)) (h2 : e (j - 1) < e j) :
    scaleQ C_inv r e j' (j - 1) ∣ (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) := by
  rw [scaleQ_def]
  have ha : 4 * 4 ^ (e j') ≤ 4 ^ (e (j - 1)) :=
    (pow_succ' 4 (e j')) ▸ Nat.pow_le_pow_right (by norm_num) h1
  have hb : 4 * 4 ^ (e (j - 1)) ≤ 4 ^ (e j) :=
    (pow_succ' 4 (e (j - 1))) ▸ Nat.pow_le_pow_right (by norm_num) h2
  have hc : 1 ≤ 4 ^ (e (j - 1)) := Nat.one_le_pow _ _ (by norm_num)
  exact pow_dvd_pow _ (by omega)

/-- Divisibility `Q_{j₁} ∣ Q_{j₂}` whenever `e j₁ ≤ e j₂`. -/
theorem scaleQ_dvd_scaleQ (C_inv r : ℕ) (e : ℕ → ℕ) {j' j₁ j₂ : ℕ} (hle : e j₁ ≤ e j₂) :
    scaleQ C_inv r e j' j₁ ∣ scaleQ C_inv r e j' j₂ := by
  rw [scaleQ_def, scaleQ_def]
  have hpow : 4 ^ (e j₁) ≤ 4 ^ (e j₂) := Nat.pow_le_pow_right (by norm_num) hle
  exact pow_dvd_pow _ (by omega)

/-- Next largest element `i_+` after `i` in a finset `I ⊂ ℕ` (Section 7.3, line 882). -/
def nextInFinset (I : Finset ℕ) (i : ℕ) : ℕ :=
  if h : (I.filter (fun k ↦ i < k)).Nonempty then (I.filter (fun k ↦ i < k)).min' h else i

/-- Definitional equality for `nextInFinset`. -/
theorem nextInFinset_def (I : Finset ℕ) (i : ℕ) :
    nextInFinset I i =
      if h : (I.filter (fun k ↦ i < k)).Nonempty then (I.filter (fun k ↦ i < k)).min' h else i :=
  by rfl

private lemma filter_gt_nonempty_of_mem_erase {I : Finset ℕ} (hI : I.Nonempty) {i : ℕ}
    (hi : i ∈ I.erase (I.max' hI)) : (I.filter (fun k ↦ i < k)).Nonempty := by
  rw [Finset.mem_erase] at hi
  exact ⟨I.max' hI, Finset.mem_filter.mpr
    ⟨Finset.max'_mem I hI, lt_of_le_of_ne (Finset.le_max' I i hi.2) hi.1⟩⟩

/-- Strict increase `i < nextInFinset I i` for `i ∈ I \ {max I}`. -/
theorem lt_nextInFinset {I : Finset ℕ} (hI : I.Nonempty) {i : ℕ}
    (hi : i ∈ I.erase (I.max' hI)) : i < nextInFinset I i := by
  have hne := filter_gt_nonempty_of_mem_erase hI hi
  simp only [nextInFinset_def, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Membership `nextInFinset I i ∈ I` for `i ∈ I \ {max I}`. -/
theorem nextInFinset_mem {I : Finset ℕ} (hI : I.Nonempty) {i : ℕ}
    (hi : i ∈ I.erase (I.max' hI)) : nextInFinset I i ∈ I := by
  have hne := filter_gt_nonempty_of_mem_erase hI hi
  simp only [nextInFinset_def, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- Minimality: `nextInFinset I i ≤ k` for every `k ∈ I` with `i < k`. -/
theorem nextInFinset_le_of_mem_gt {I : Finset ℕ} {i k : ℕ} (hk : k ∈ I) (hik : i < k) :
    nextInFinset I i ≤ k := by
  have hmem : k ∈ I.filter (fun x ↦ i < x) := Finset.mem_filter.mpr ⟨hk, hik⟩
  have hne : (I.filter (fun x ↦ i < x)).Nonempty := ⟨k, hmem⟩
  simp only [nextInFinset_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ k hmem

/-- Injectivity of `nextInFinset I` on `I \ {max I}`. -/
theorem nextInFinset_injOn {I : Finset ℕ} (hI : I.Nonempty) :
    Set.InjOn (nextInFinset I) (I.erase (I.max' hI) : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := nextInFinset_le_of_mem_gt (Finset.erase_subset _ _ hi₂) hlt
    have := lt_nextInFinset hI hi₂; omega
  · rfl
  · have := nextInFinset_le_of_mem_gt (Finset.erase_subset _ _ hi₁) hgt
    have := lt_nextInFinset hI hi₁; omega

/-- Image of `I \ {max I}` under `nextInFinset I` equals `I \ {min I}`. -/
theorem nextInFinset_image {I : Finset ℕ} (hI : I.Nonempty) :
    (I.erase (I.max' hI)).image (nextInFinset I) = I.erase (I.min' hI) := by
  ext k; rw [Finset.mem_image]; constructor
  · rintro ⟨i, hi, rfl⟩
    have := Finset.min'_le I i (Finset.erase_subset _ _ hi)
    have := lt_nextInFinset hI hi
    exact Finset.mem_erase.mpr ⟨by omega, nextInFinset_mem hI hi⟩
  · intro hk
    rw [Finset.mem_erase] at hk
    let S : Finset ℕ := I.filter (fun x ↦ x < k)
    have hS : S.Nonempty := ⟨I.min' hI, Finset.mem_filter.mpr
      ⟨Finset.min'_mem I hI, lt_of_le_of_ne (Finset.min'_le I k hk.2) hk.1.symm⟩⟩
    let i : ℕ := S.max' hS
    have hi_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hk_le : k ≤ I.max' hI := Finset.le_max' I k hk.2
    have hi_erase : i ∈ I.erase (I.max' hI) := Finset.mem_erase.mpr ⟨by omega, hi_mem.1⟩
    refine ⟨i, hi_erase, ?_⟩
    have hle := nextInFinset_le_of_mem_gt hk.2 hi_mem.2
    by_contra hne
    have hle_i : nextInFinset I i ≤ i := Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨nextInFinset_mem hI hi_erase, lt_of_le_of_ne hle hne⟩)
    have := lt_nextInFinset hI hi_erase; omega

/-- Small averaging projection $\Pi^{\mathrm{sml}}_{i,j} = \Pi_{Q_{j-1}, H_{i_+, 0}}$. -/
noncomputable def projSmall (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (I : Finset ℕ) (j' i j : ℕ)
    (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  proj (scaleQ C_inv r e j' (j - 1)) (scaleH C₀ r (nextInFinset I i) 0) f n

/-- Unapplied definitional equality for `projSmall`. -/
theorem projSmall_def (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (I : Finset ℕ) (j' i j : ℕ) (f : ℤ → ℂ) :
    projSmall C_inv C₀ r e I j' i j f =
      proj (scaleQ C_inv r e j' (j - 1)) (scaleH C₀ r (nextInFinset I i) 0) f := by rfl

/-- Pointwise evaluation of `projSmall`. -/
@[simp, grind =]
theorem projSmall_apply (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (I : Finset ℕ) (j' i j : ℕ) (f : ℤ → ℂ)
    (n : ℤ) :
    projSmall C_inv C₀ r e I j' i j f n =
      proj (scaleQ C_inv r e j' (j - 1)) (scaleH C₀ r (nextInFinset I i) 0) f n := by rfl

/-- Large averaging projection $\Pi^{\mathrm{lrg}}_{i,j} = \Pi_{Q_j, H_{i, 0}}$. -/
noncomputable def projLarge (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (j' i j : ℕ)
    (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  proj (scaleQ C_inv r e j' j) (scaleH C₀ r i 0) f n

/-- Unapplied definitional equality for `projLarge`. -/
theorem projLarge_def (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (j' i j : ℕ) (f : ℤ → ℂ) :
    projLarge C_inv C₀ r e j' i j f =
      proj (scaleQ C_inv r e j' j) (scaleH C₀ r i 0) f := by rfl

/-- Pointwise evaluation of `projLarge`. -/
@[simp, grind =]
theorem projLarge_apply (C_inv C₀ r : ℕ) (e : ℕ → ℕ) (j' i j : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    projLarge C_inv C₀ r e j' i j f n =
      proj (scaleQ C_inv r e j' j) (scaleH C₀ r i 0) f n := by rfl

/-! ### 2. Infinite Monochromatic Pairs from a Finite Bound (Section 1.1) -/

/-- Infinitely many pairwise-disjoint monochromatic pairs $\{x + y, xy\}$ with $x > y > 2$
for every finite colouring of $\mathbb{N}$, given a finite bound (Section 1.1, line 213). -/
theorem infinite_monochromatic_pairs_of_finite_bound (r₀ : ℕ) (B : ℕ → ℕ)
    (hbound : ∀ r ≥ r₀, ∀ c : ℕ → Fin r,
      ∃ x y : ℕ, 2 < y ∧ y < x ∧ x + y ∈ intervalIcc (B r) ∧ x * y ∈ intervalIcc (B r) ∧
        c (x + y) = c (x * y)) :
    ∀ r ≥ 1, ∀ c : ℕ → Fin r,
      ({S : Finset ℕ | ∃ x y : ℕ, 2 < y ∧ y < x ∧ c (x + y) = c (x * y) ∧
        S = ({x + y, x * y} : Finset ℕ)}).Infinite := by
  intro r hr c; by_contra hfin; rw [Set.not_infinite] at hfin
  let F : Finset ℕ := hfin.toFinset.biUnion id
  let r' : ℕ := max r₀ (r + F.card)
  have hidx_lt : ∀ {n : ℕ}, n ∈ F → (F.filter (· < n)).card < F.card := fun {n} hn ↦
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
      have := (Finset.mem_filter.mp (hsub hn)).2; omega⟩
  have hidx_strictMono : ∀ {a b : ℕ}, a ∈ F → a < b →
      (F.filter (· < a)).card < (F.filter (· < b)).card := fun {a b} ha hab ↦
    Finset.card_lt_card
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hab⟩,
      fun hsub ↦ by
        have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ha, hab⟩))).2; omega⟩
  let c' : ℕ → Fin r' := fun n ↦
    if hn : n ∈ F then ⟨r + (F.filter (· < n)).card, by have := hidx_lt hn; omega⟩
    else ⟨(c n).1, by omega⟩
  obtain ⟨x, y, hy, hyx, _, _, hceq⟩ := hbound r' (le_max_left _ _) c'
  have hsum_lt_mul : x + y < x * y := by nlinarith
  have hnot_sum : x + y ∉ F := fun hmem ↦ by
    have hcard := congrArg Fin.val hceq; dsimp [c'] at hcard
    by_cases hmul : x * y ∈ F
    · simp only [hmem, hmul, ↓reduceDIte] at hcard
      have := hidx_strictMono hmem hsum_lt_mul; omega
    · simp only [hmem, hmul, ↓reduceDIte] at hcard
      have := (c (x * y)).2; omega
  have hnot_mul : x * y ∉ F := fun hmem ↦ by
    have hcard := congrArg Fin.val hceq; dsimp [c'] at hcard
    simp only [hnot_sum, hmem, ↓reduceDIte] at hcard
    have := (c (x + y)).2; omega
  have hceq_c : c (x + y) = c (x * y) := by
    ext; have hcard := congrArg Fin.val hceq
    dsimp [c'] at hcard; simpa only [hnot_sum, hnot_mul, ↓reduceDIte] using hcard
  have hS_mem : ({x + y, x * y} : Finset ℕ) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨x, y, hy, hyx, hceq_c, rfl⟩
  exact hnot_sum (Finset.mem_biUnion.mpr ⟨_, hS_mem, by simp⟩)

/-- Infinitely many monochromatic pairs $(x, y) \in \mathbb{N}^2$ with $x > y > 2$
for every finite colouring of $\mathbb{N}$, given a finite bound (Section 1.1, line 213). -/
theorem infinite_monochromatic_of_finite_bound (r₀ : ℕ) (B : ℕ → ℕ)
    (hbound : ∀ r ≥ r₀, ∀ c : ℕ → Fin r,
      ∃ x y : ℕ, 2 < y ∧ y < x ∧ x + y ∈ intervalIcc (B r) ∧ x * y ∈ intervalIcc (B r) ∧
        c (x + y) = c (x * y)) :
    ∀ r ≥ 1, ∀ c : ℕ → Fin r,
      ({p : ℕ × ℕ | 2 < p.2 ∧ p.2 < p.1 ∧ c (p.1 + p.2) = c (p.1 * p.2)}).Infinite := by
  intro r hr c; by_contra hfin; rw [Set.not_infinite] at hfin
  have hsub : {S : Finset ℕ | ∃ x y : ℕ, 2 < y ∧ y < x ∧ c (x + y) = c (x * y) ∧
      S = ({x + y, x * y} : Finset ℕ)} ⊆
      (fun p : ℕ × ℕ ↦ ({p.1 + p.2, p.1 * p.2} : Finset ℕ)) ''
        {p : ℕ × ℕ | 2 < p.2 ∧ p.2 < p.1 ∧ c (p.1 + p.2) = c (p.1 * p.2)} := by
    rintro S ⟨x, y, hy, hyx, hceq, rfl⟩; exact ⟨(x, y), ⟨hy, hyx, hceq⟩, rfl⟩
  exact infinite_monochromatic_pairs_of_finite_bound r₀ B hbound r hr c
    ((hfin.image _).subset hsub)

/-! ### 3. Real-Part Average Helpers and Monochromatic Extraction -/

private lemma IsNonnegOneBounded.comp_mul {f : ℤ → ℂ} (hf : IsNonnegOneBounded f) (b : ℤ) :
    IsNonnegOneBounded (fun n ↦ f (b * n)) := fun n ↦ hf (b * n)

private lemma IsNonnegOneBounded.shift {f : ℤ → ℂ} (hf : IsNonnegOneBounded f) (a : ℤ) :
    IsNonnegOneBounded (fun n ↦ f (n + a)) := fun n ↦ hf (n + a)

private lemma IsNonnegOneBounded.mul {f g : ℤ → ℂ} (hf : IsNonnegOneBounded f)
    (hg : IsNonnegOneBounded g) : IsNonnegOneBounded (fun n ↦ f n * g n) := fun n ↦ by
  obtain ⟨hf_im, hf_lo, hf_hi⟩ := isNonnegOneBounded_iff.mp hf n
  obtain ⟨hg_im, hg_lo, hg_hi⟩ := isNonnegOneBounded_iff.mp hg n
  refine ⟨by simp only [Complex.mul_im, hf_im, hg_im, mul_zero, zero_mul, add_zero], ?_, ?_⟩ <;>
    (simp only [Complex.mul_re, hf_im, hg_im, mul_zero, sub_zero]; nlinarith)

private lemma logAvg_eq_ofReal_re {S : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ n ∈ S, (f n).im = 0) :
    logAvg S f = logAvg S (fun n ↦ ((f n).re : ℂ)) := by
  rw [logAvg_def, logAvg_def]; congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  congr 1; exact Complex.ext rfl (by simp [hf n hn])

private lemma logAvg_im_zero {S : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ n ∈ S, (f n).im = 0) :
    (logAvg S f).im = 0 := by
  rw [logAvg_eq_ofReal_re hf, logAvg_ofReal, Complex.ofReal_im]

private lemma logAvg_sub_const_re {S : Finset ℕ} (hS : S.Nonempty) (hSpos : ∀ n ∈ S, 1 ≤ n)
    (f : ℕ → ℂ) (c : ℝ) :
    (logAvg S f).re - c = (logAvg S (fun n ↦ f n - (c : ℂ))).re := by
  conv_lhs => rw [← Complex.ofReal_re c, ← logAvg_const hS hSpos (c : ℂ)]
  rw [← Complex.sub_re, ← logAvg_sub]

private lemma logAvg_re_mono (S : Finset ℕ) {f g : ℕ → ℂ}
    (hfg : ∀ n ∈ S, (f n).im = 0 ∧ (g n).im = 0 ∧ (f n).re ≤ (g n).re) :
    (logAvg S f).re ≤ (logAvg S g).re := by
  have hdiff : (logAvg S g).re - (logAvg S f).re =
      (logAvg S (fun n ↦ (((g n).re - (f n).re : ℝ) : ℂ))).re := by
    rw [← Complex.sub_re, ← logAvg_sub,
      logAvg_eq_ofReal_re fun n hn ↦ by simp [(hfg n hn).1, (hfg n hn).2.1]]
    simp only [Complex.sub_re]
  linarith [logAvg_ofReal_re_nonneg S (fun n ↦ (g n).re - (f n).re)
    fun n hn ↦ sub_nonneg.mpr (hfg n hn).2.2]

private lemma logAvg_re_le_of_le {S : Finset ℕ} (hS : S.Nonempty) (hSpos : ∀ n ∈ S, 1 ≤ n)
    {f : ℕ → ℂ} {B : ℝ} (hf : ∀ n ∈ S, (f n).im = 0 ∧ (f n).re ≤ B) :
    (logAvg S f).re ≤ B :=
  (logAvg_re_mono S (g := fun _ ↦ (B : ℂ)) fun n hn ↦ ⟨(hf n hn).1, Complex.ofReal_im B,
    by simpa only [Complex.ofReal_re] using (hf n hn).2⟩).trans_eq
    (by simp only [logAvg_const hS hSpos (B : ℂ), Complex.ofReal_re])

private lemma iterLogAvg_sub_const_re {m : ℕ} {mcP : Fin m → Finset ℕ}
    (hne : ∀ u, (mcP u).Nonempty) (hpos : ∀ u, ∀ p ∈ mcP u, 1 ≤ p)
    (f : (Fin m → ℕ) → ℂ) (c : ℝ) :
    (iterLogAvg mcP f).re - c = (iterLogAvg mcP (fun ps ↦ f ps - (c : ℂ))).re := by
  conv_lhs => rw [← Complex.ofReal_re c, ← iterLogAvg_const hne hpos (c : ℂ)]
  rw [← Complex.sub_re, ← iterLogAvg_sub]

private lemma iterLogAvg_re_mono {m : ℕ} {mcP : Fin m → Finset ℕ}
    {F G : (Fin m → ℕ) → ℂ}
    (hFG : ∀ ps, (∀ u, ps u ∈ mcP u) → (F ps).im = 0 ∧ (G ps).im = 0 ∧ (F ps).re ≤ (G ps).re) :
    (iterLogAvg mcP F).re ≤ (iterLogAvg mcP G).re := by
  have hdiff : (iterLogAvg mcP G).re - (iterLogAvg mcP F).re =
      (iterLogAvg mcP (fun ps ↦ (((G ps).re - (F ps).re : ℝ) : ℂ))).re := by
    rw [← Complex.sub_re, ← iterLogAvg_sub]
    exact congrArg Complex.re (iterLogAvg_congr fun ps hps ↦ by
      have h := hFG ps hps; apply Complex.ext <;> simp [h.1, h.2.1])
  linarith [iterLogAvg_ofReal_re_nonneg mcP (fun ps ↦ (G ps).re - (F ps).re)
    fun ps hps ↦ sub_nonneg.mpr (hFG ps hps).2.2]

private lemma iterLogAvg_re_le_of_le {m : ℕ} {mcP : Fin m → Finset ℕ}
    (hne : ∀ u, (mcP u).Nonempty) (hpos : ∀ u, ∀ p ∈ mcP u, 1 ≤ p)
    {F : (Fin m → ℕ) → ℂ} {B : ℝ}
    (hF : ∀ ps, (∀ u, ps u ∈ mcP u) → (F ps).im = 0 ∧ (F ps).re ≤ B) :
    (iterLogAvg mcP F).re ≤ B :=
  (iterLogAvg_re_mono (mcP := mcP) (G := fun _ ↦ (B : ℂ)) fun ps hps ↦
    ⟨(hF ps hps).1, Complex.ofReal_im B,
      by simpa only [Complex.ofReal_re] using (hF ps hps).2⟩).trans_eq
    (by simp only [iterLogAvg_const hne hpos (B : ℂ), Complex.ofReal_re])

/-- Extraction of a monochromatic pair $\{x + y, xy\}$ with $x > y > 2$ in $[N_0(r)]$ from
`\label{desired-result}` (Section 7.3, lines 900–906). -/
theorem exists_monochromatic_of_desired_result (C_inv C₀ : ℕ) (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (c_pos : ℝ) (hc_pos : 0 < c_pos) :
    ∃ r₀ ≥ 3, ∀ r ≥ r₀, ∀ (c : ℕ → Fin r) (ℓ : Fin r) (e : ℕ → ℕ),
      (∀ u v, 1 ≤ u → u < v → v ≤ paramK C₀ r → e u < e v) →
      (∀ u, 1 ≤ u → u ≤ paramK C₀ r → 1 ≤ e u ∧ e u ≤ paramT C₀ r) →
      ∀ (j' : ℕ), 1 ≤ j' ∧ j' + 2 ≤ paramK C₀ r →
      ∀ (I : Finset ℕ), I ⊆ intervalIcc (paramT C₀ r) → paramK C₀ r ≤ I.card →
      ∀ (hIne : I.Nonempty),
        let K : ℕ := paramK C₀ r
        let N : ℕ := paramN0 r
        let indA : ℤ → ℂ := posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
        let I_star : Finset ℕ := I.erase (I.max' hIne)
        let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
        let f : ℤ → ℂ := fun n ↦ indA ((b j' : ℤ) * n)
        let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
        c_pos * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
          ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
            (iterLogAvg (mcP i) (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
                indA ((b j : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re →
        ∃ x y : ℕ, 2 < y ∧ y < x ∧ x + y ∈ intervalIcc N ∧ x * y ∈ intervalIcc N ∧
          c (x + y) = c (x * y) := by
  classical
  refine ⟨max 3 (⌈3 / c_pos⌉₊ + 1), le_max_left _ _, ?_⟩
  intro r hr c ℓ e he_mono _ j' hj' I hI_sub _ hIne K N indA I_star b f mcP hpos_sum
  have hr3 : 3 ≤ r := (le_max_left _ _).trans hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hN2 : 2 ≤ N := two_le_paramN0 (by omega)
  have hlogN_gt : (r : ℝ) ^ 50 < Real.log (N : ℝ) := by
    linarith [Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 50 ≠ 0),
      exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (by positivity) hlogN_gt
  have h3_log_lt : 3 / Real.log (N : ℝ) < c_pos / (r : ℝ) ^ 4 := by
    have hr_gt : 3 / c_pos < (r : ℝ) := by
      linarith [Nat.le_ceil (3 / c_pos),
        (by exact_mod_cast (le_max_right _ _).trans hr : (⌈3 / c_pos⌉₊ : ℝ) + 1 ≤ r)]
    have h3_lt_c46 : 3 < c_pos * (r : ℝ) ^ 46 :=
      ((div_lt_iff₀ hc_pos).mp hr_gt |>.trans_eq (mul_comm _ _)).trans_le
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by norm_num)) hc_pos.le)
    refine (div_lt_div_iff₀ hlogN_pos (by positivity)).mpr ?_
    calc 3 * (r : ℝ) ^ 4 < (c_pos * (r : ℝ) ^ 46) * (r : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_right h3_lt_c46 (by positivity)
      _ = c_pos * (r : ℝ) ^ 50 := by ring
      _ < c_pos * Real.log (N : ℝ) := mul_lt_mul_of_pos_left hlogN_gt hc_pos
  let prodNat : ℕ → (Fin K → ℕ) → ℕ := fun j ps ↦
    ∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u
  let lam : ℕ → ℕ := fun j ↦ (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j'))
  let val : ℕ → (Fin K → ℕ) → ℕ → ℂ := fun j ps n ↦
    f ((n : ℤ) + (lam j : ℤ) * (prodNat j ps : ℤ)) *
      indA ((b j : ℤ) * (prodNat j ps : ℤ) * (n : ℤ))
  have hind_nn : IsNonnegOneBounded indA := isNonnegOneBounded_posIndicator _
  have hval_nn : ∀ j ps n, (val j ps n).im = 0 ∧ 0 ≤ (val j ps n).re ∧ (val j ps n).re ≤ 1 :=
    fun j ps n ↦ by
      simpa only [val, f, mul_assoc] using isNonnegOneBounded_iff.mp
        (((hind_nn.comp_mul (b j' : ℤ)).shift ((lam j : ℤ) * (prodNat j ps : ℤ))).mul
          (hind_nn.comp_mul ((b j : ℤ) * (prodNat j ps : ℤ)))) (n : ℤ)
  let badTerm : ℕ → (Fin K → ℕ) → ℕ → ℂ := fun j ps n ↦
    if 3 ≤ n ∧ n ≠ lam j * prodNat j ps then 0 else val j ps n
  let goodTerm : ℕ → (Fin K → ℕ) → ℕ → ℂ := fun j ps n ↦
    if 3 ≤ n ∧ n ≠ lam j * prodNat j ps then val j ps n else 0
  let badSum : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
    (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (badTerm j ps))).re
  let goodSum : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
    (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (goodTerm j ps))).re
  have hsum_split : (∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
      (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (val j ps))).re) =
      badSum + goodSum := by
    dsimp [badSum, goodSum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.add_re, ← iterLogAvg_add]; congr 2; ext ps; rw [← logAvg_add]; congr 1; ext n
    dsimp [badTerm, goodTerm]; split_ifs <;> ring
  have hbad_le : badSum ≤ ((I.card : ℝ) * (K : ℝ)) * (3 / Real.log (N : ℝ)) := by
    have hH_ge : Real.log (N : ℝ) ≤ harmonicSum (N : ℝ) :=
      log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
    have hH_pos : 0 < harmonicSum (N : ℝ) := lt_of_lt_of_le hlogN_pos hH_ge
    have hbad_per_i : ∀ i ∈ I_star, ∀ j ∈ Finset.Icc (j' + 2) K,
        (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (badTerm j ps))).re ≤
          3 / Real.log (N : ℝ) := by
      intro i hi j _
      have hi_icc := mem_intervalIcc.mp (hI_sub (Finset.erase_subset _ _ hi))
      refine iterLogAvg_re_le_of_le (fun u ↦ primeSetP_nonempty hC₀ hr3 hi_icc.1 (by omega))
        (fun u p hp ↦ (mem_primeSetP.mp hp).2.pos) fun ps _ ↦ ?_
      have hbad_im : ∀ n ∈ intervalIcc N, (badTerm j ps n).im = 0 := fun n _ ↦ by
        dsimp [badTerm]; split_ifs; exacts [rfl, (hval_nn j ps n).1]
      refine ⟨logAvg_im_zero hbad_im, ?_⟩
      rw [logAvg_eq_ofReal_re hbad_im, logAvg_ofReal, Complex.ofReal_re,
        show ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) = harmonicSum (N : ℝ) by
          rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]]
      let Bset : Finset ℕ := {1, 2, lam j * prodNat j ps}
      have hbad_sub : ∑ n ∈ intervalIcc N, (badTerm j ps n).re / (n : ℝ) ≤
          ∑ _n ∈ Bset, (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (intervalIcc N)
          (fun n ↦ 3 ≤ n ∧ n ≠ lam j * prodNat j ps),
          Finset.sum_eq_zero (fun n hn ↦ by simp [badTerm, (Finset.mem_filter.mp hn).2]),
          zero_add]
        refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
            rw [Finset.mem_filter, mem_intervalIcc] at hn
            simp only [Bset, Finset.mem_insert, Finset.mem_singleton]; omega)
            fun _ _ _ ↦ zero_le_one)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast (mem_intervalIcc.mp (Finset.filter_subset _ _ hn)).1
        have hre_le : (badTerm j ps n).re ≤ 1 := by
          dsimp [badTerm]; split_ifs; exacts [by norm_num, (hval_nn j ps n).2.2]
        exact (div_le_one (by linarith)).mpr (hre_le.trans hn1)
      have hB_le : ∑ _n ∈ Bset, (1 : ℝ) ≤ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      exact (div_le_div_of_nonneg_right (hbad_sub.trans hB_le) hH_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hlogN_pos hH_ge)
    have hI_le : (I_star.card : ℝ) ≤ (I.card : ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hK_le : ((Finset.Icc (j' + 2) K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (j' + 2) ≤ K)
    calc badSum ≤ ∑ _i ∈ I_star, ∑ _j ∈ Finset.Icc (j' + 2) K, (3 / Real.log (N : ℝ)) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hbad_per_i i hi j hj
      _ = ((I_star.card : ℝ) * ((Finset.Icc (j' + 2) K).card : ℝ)) * (3 / Real.log (N : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((I.card : ℝ) * (K : ℝ)) * (3 / Real.log (N : ℝ)) := by gcongr
  have hK_pos : 1 ≤ K := by dsimp [K]; rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have hI_pos : 1 ≤ I.card := hIne.card_pos
  have hbad_lt : badSum < c_pos * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 :=
    (hbad_le.trans_lt (mul_lt_mul_of_pos_left h3_log_lt (by positivity))).trans_eq (by ring)
  have hpos_sum' : c_pos * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
      ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
        (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (val j ps))).re :=
    hpos_sum.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      congr 2; ext ps; congr 1; ext n; dsimp [val, lam, prodNat]; rw [Nat.cast_prod])
  have hgood_pos : 0 < goodSum := by linarith [hpos_sum', hsum_split, hbad_lt]
  have hex : ∃ i ∈ I_star, ∃ j ∈ Finset.Icc (j' + 2) K,
      ∃ ps : Fin K → ℕ, (∀ u, ps u ∈ mcP i u) ∧
      ∃ n ∈ intervalIcc N, (3 ≤ n ∧ n ≠ lam j * prodNat j ps) ∧ 0 < (val j ps n).re := by
    by_contra hnone; push Not at hnone
    have hgood_le : goodSum ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ ?_
      have hi_icc := mem_intervalIcc.mp (hI_sub (Finset.erase_subset _ _ hi))
      refine iterLogAvg_re_le_of_le (fun u ↦ primeSetP_nonempty hC₀ hr3 hi_icc.1 (by omega))
        (fun u p hp ↦ (mem_primeSetP.mp hp).2.pos) fun ps hps ↦ ?_
      have hgood_im : ∀ n ∈ intervalIcc N, (goodTerm j ps n).im = 0 := fun n _ ↦ by
        dsimp [goodTerm]; split_ifs; exacts [(hval_nn j ps n).1, rfl]
      refine ⟨logAvg_im_zero hgood_im, logAvg_re_le_of_le
        (intervalIcc_nonempty_iff.mpr (by omega)) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        fun n hn ↦ ⟨hgood_im n hn, ?_⟩⟩
      dsimp [goodTerm]; split_ifs with hcond
      exacts [hnone i hi j hj ps hps n hn hcond, le_rfl]
    linarith
  obtain ⟨i, _, j, hj_icc, ps, hps, n, _, ⟨hn3, hn_ne⟩, hval_pos⟩ := hex
  have hj_mem := Finset.mem_Icc.mp hj_icc
  have hlam_pos : 1 ≤ lam j := Nat.one_le_pow _ _ (paramV_pos C_inv r)
  have hb_j' : 1 ≤ b j' := Nat.one_le_pow _ _ (paramV_pos C_inv r)
  have hb_j : 1 ≤ b j := Nat.one_le_pow _ _ (paramV_pos C_inv r)
  have hprod_pos : 1 ≤ prodNat j ps :=
    Finset.one_le_prod fun u _ ↦ (mem_primeSetP.mp (hps u)).2.pos
  have hsum_mem : b j' * (n + lam j * prodNat j ps) ∈ intervalIcc N ∧
      c (b j' * (n + lam j * prodNat j ps)) = ℓ := by
    by_contra hc
    have hind0 : indA ((b j' : ℤ) * ((n : ℤ) + (lam j : ℤ) * (prodNat j ps : ℤ))) = 0 := by
      dsimp [indA]; rw [show ((b j' : ℤ) * ((n : ℤ) + (lam j : ℤ) * (prodNat j ps : ℤ))) =
          ((b j' * (n + lam j * prodNat j ps) : ℕ) : ℤ) by push_cast; ring,
        posIndicator_natCast (Nat.mul_pos hb_j' (by omega)), ite_eq_right_iff.mpr (absurd · hc)]
    have hv0 : val j ps n = 0 := by dsimp [val, f]; rw [hind0, zero_mul]
    rw [hv0, Complex.zero_re] at hval_pos; linarith
  have hmul_mem : b j * prodNat j ps * n ∈ intervalIcc N ∧
      c (b j * prodNat j ps * n) = ℓ := by
    by_contra hc
    have hind0 : indA ((b j : ℤ) * (prodNat j ps : ℤ) * (n : ℤ)) = 0 := by
      dsimp [indA]; rw [show ((b j : ℤ) * (prodNat j ps : ℤ) * (n : ℤ)) =
          ((b j * prodNat j ps * n : ℕ) : ℤ) by push_cast; ring,
        posIndicator_natCast (Nat.mul_pos (Nat.mul_pos hb_j hprod_pos) (by omega)),
        ite_eq_right_iff.mpr (absurd · hc)]
    have hv0 : val j ps n = 0 := by dsimp [val]; rw [hind0, mul_zero]
    rw [hv0, Complex.zero_re] at hval_pos; linarith
  have he_lt : e j' < e j := he_mono j' j hj'.1 (by omega) hj_mem.2
  have hpow4 : 4 * 4 ^ (e j') ≤ 4 ^ (e j) :=
    (pow_succ' 4 (e j')) ▸ Nat.pow_le_pow_right (by norm_num) he_lt
  have h1_4 : 1 ≤ 4 ^ (e j') := Nat.one_le_pow _ _ (by norm_num)
  let x₀ : ℕ := b j' * n
  let y₀ : ℕ := (paramV C_inv r) ^ (4 ^ (e j) - 4 ^ (e j')) * prodNat j ps
  have hblam : b j' * lam j = (paramV C_inv r) ^ (4 ^ (e j) - 4 ^ (e j')) := by
    dsimp [b, lam]; rw [← pow_add]; congr 1; omega
  have hbj_eq : b j' * (paramV C_inv r) ^ (4 ^ (e j) - 4 ^ (e j')) = b j := by
    dsimp [b]; rw [← pow_add]; congr 1; omega
  have hsum_eq : x₀ + y₀ = b j' * (n + lam j * prodNat j ps) := by
    dsimp [x₀, y₀]; rw [← hblam]; ring
  have hmul_eq : x₀ * y₀ = b j * prodNat j ps * n := by
    dsimp [x₀, y₀]; rw [mul_assoc, mul_left_comm n, ← mul_assoc (b j'), hbj_eq]; ring
  have hx₀_gt2 : 2 < x₀ := by have := Nat.le_mul_of_pos_left n hb_j'; dsimp [x₀]; omega
  have hy₀_gt2 : 2 < y₀ := by
    have hpow_ge : 4 ≤ (paramV C_inv r) ^ (4 ^ (e j) - 4 ^ (e j')) :=
      (four_le_paramV hC_inv (by omega)).trans (Nat.le_self_pow (by omega) _)
    have := Nat.le_mul_of_pos_right ((paramV C_inv r) ^ (4 ^ (e j) - 4 ^ (e j'))) hprod_pos
    dsimp [y₀]; omega
  have hx₀_ne_y₀ : x₀ ≠ y₀ := fun heq ↦ hn_ne (Nat.eq_of_mul_eq_mul_left hb_j' (by
    dsimp [x₀, y₀] at heq; rw [← hblam] at heq; linarith))
  exact ⟨max x₀ y₀, min x₀ y₀, lt_min hx₀_gt2 hy₀_gt2, min_lt_max.mpr hx₀_ne_y₀,
    by rw [max_add_min, hsum_eq]; exact hsum_mem.1,
    by rw [max_mul_min, hmul_eq]; exact hmul_mem.1,
    by rw [max_add_min, max_mul_min, hsum_eq, hmul_eq, hsum_mem.2, hmul_mem.2]⟩

/-! ### 4. Energy Telescoping and Large-Projection Positivity (Section 7.3) -/

private lemma log_paramN0_pos {r : ℕ} (hr : 2 ≤ r) : 0 < Real.log (paramN0 r : ℝ) := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  linarith [one_lt_pow₀ hr1 (by norm_num : 50 ≠ 0),
    exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r),
    Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 50 ≠ 0)]

private lemma inv_log_paramN0_rpow_le {r : ℕ} (hr : 100 ≤ r) :
    (Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) ≤ (r : ℝ) ^ (-15 : ℤ) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr50 : (r : ℝ) ^ 20 ≤ Real.exp ((r : ℝ) ^ 50) := by
    linarith [Real.add_one_le_exp ((r : ℝ) ^ 50), pow_le_pow_right₀ hr1 (by norm_num : 20 ≤ 50)]
  have h18 : (r : ℝ) ^ 18 ≤ (Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (hr50.trans (exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)))
      (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have h2 : ((r : ℝ) ^ 20) ^ (9 / 10 : ℝ) = (r : ℝ) ^ 18 := by
      rw [← Real.rpow_natCast (r : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg r)]; norm_num
    linarith
  have h15 : (r : ℝ) ^ 15 ≤ (Real.log (paramN0 r : ℝ)) ^ (9 / 10 : ℝ) :=
    (pow_le_pow_right₀ hr1 (by norm_num : 15 ≤ 18)).trans h18
  rw [Real.rpow_neg (log_paramN0_pos (by omega)).le, zpow_neg]
  exact inv_anti₀ (by positivity) h15

private lemma scaleH_pos (C₀ r i j : ℕ) : 1 ≤ scaleH C₀ r i j := by
  rw [scaleH_def]; exact Nat.floor_pos.mpr (Real.one_le_exp (Real.exp_pos _).le)

private lemma scaleH_mono_left {C₀ r i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    scaleH C₀ r i₁ j ≤ scaleH C₀ r i₂ j := by
  rw [scaleH_def, scaleH_def]
  refine Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
  have : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hi
  gcongr

private lemma prod_scaleH_lt_sq {C₀ r i m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    ∏ u ∈ Finset.Icc 1 m, scaleH C₀ r i (2 * u) < (scaleH C₀ r i (2 * m)) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.prod_singleton]
      have h1 := scaleH_pos C₀ r i 0
      have h2 := scaleH_strictMono_right (C₀ := C₀) (i := i) hr (by omega : 0 < 2 * 1)
      nlinarith
  | succ k hk ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
      have hsq := scaleH_sq_lt_succ (C₀ := C₀) (i := i) (m := 2 * k) hr
      have hmono := scaleH_strictMono_right (C₀ := C₀) (i := i) hr
        (by omega : 2 * k + 1 < 2 * (k + 1))
      have hpos : 0 < scaleH C₀ r i (2 * (k + 1)) := scaleH_pos C₀ r i _
      nlinarith [ih.trans (hsq.trans hmono)]

private lemma prod_filter_le_scaleH_sq {C₀ r i K j' j : ℕ} (hK : 1 ≤ K) (hr : 3 ≤ r)
    {ps : Fin K → ℕ} (hps : ∀ u, ps u ∈ primeSetP C₀ r i (u.1 + 1)) :
    (∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u) ≤
      (scaleH C₀ r i (2 * K)) ^ 2 := by
  have h1 : (∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j),
      ps u) ≤ ∏ u : Fin K, ps u :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      fun u _ _ ↦ (mem_primeSetP.mp (hps u)).2.pos
  have h2 : ∏ u : Fin K, ps u ≤ ∏ u : Fin K, scaleH C₀ r i (2 * (u.1 + 1)) :=
    Finset.prod_le_prod fun u _ ↦ (mem_primeSetP.mp (hps u)).1.2
  have h3 : ∏ u : Fin K, scaleH C₀ r i (2 * (u.1 + 1)) =
      ∏ m ∈ Finset.Icc 1 K, scaleH C₀ r i (2 * m) :=
    Finset.prod_bij (fun (u : Fin K) _ ↦ u.1 + 1)
      (fun u _ ↦ Finset.mem_Icc.mpr ⟨by omega, u.2⟩) (fun _ _ _ _ h12 ↦ Fin.ext (by omega))
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  exact h1.trans (h2.trans (h3 ▸ (prod_scaleH_lt_sq hr hK).le))

private lemma paramV_pow_le_scaleH_top {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) :
    (paramV C_inv r) ^ (4 ^ paramT C₀ r) ≤ scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) := by
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hK_pos : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have ht_pos : 1 ≤ paramT C₀ r := by rw [paramT_def]; exact Nat.one_le_pow 2 _ hK_pos
  exact ((paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr).le.trans
    (scaleH_mono_left (j := 0) ht_pos)).trans (scaleH_strictMono_right (C₀ := C₀) (r := r)
      (i := paramT C₀ r) (by omega) (by omega : 0 < 2 * paramK C₀ r)).le

private lemma log_scaleH_mul_div_log_paramN0_le {C_inv C₀ r i q : ℕ} (hC_inv : 1 ≤ C_inv)
    (hC₀ : 1 ≤ C₀) (hr : scaleThreshold C_inv C₀ ≤ r) (hi : i ∈ intervalIcc (paramT C₀ r))
    (hq1 : 1 ≤ q) (hq_top : q ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r)) :
    Real.log ((scaleH C₀ r i 0 * q : ℕ) : ℝ) / Real.log (paramN0 r : ℝ) ≤
      2 * (r : ℝ) ^ (-15 : ℤ) := by
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hK_pos : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have hH_le_top : scaleH C₀ r i 0 ≤ scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) :=
    (scaleH_mono_left (mem_intervalIcc.mp hi).2).trans
      (scaleH_strictMono_right (C₀ := C₀) (r := r) (i := paramT C₀ r) (by omega)
        (by omega : 0 < 2 * paramK C₀ r)).le
  have hHq_le : ((scaleH C₀ r i 0 * q : ℕ) : ℝ) ≤
      (scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul hH_le_top
      (hq_top.trans (paramV_pow_le_scaleH_top hC_inv hC₀ hr))).trans_eq (sq _).symm
  have hlogN_pos : 0 < Real.log (paramN0 r : ℝ) := log_paramN0_pos (by omega)
  have hlog_sq : Real.log ((scaleH C₀ r i 0 * q : ℕ) : ℝ) ≤
      2 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast Nat.mul_pos (scaleH_pos C₀ r i 0) hq1) hHq_le
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have h2 := (Real.log_lt_log
      (by exact_mod_cast scaleH_pos C₀ r (paramT C₀ r) (2 * paramK C₀ r))
      (scaleH_top_lt_exp_log_rpow hC₀ hr)).le
    rw [Real.log_exp] at h2; linarith
  have h_alg : (2 * (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)) / Real.log (paramN0 r : ℝ) =
      2 * (Real.log (paramN0 r : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hlogN_pos]; norm_num
  exact (div_le_div_of_nonneg_right hlog_sq hlogN_pos.le).trans
    (h_alg ▸ mul_le_mul_of_nonneg_left (inv_log_paramN0_rpow_le hr100) (by norm_num))

private lemma sum_projLarge_sub_projSmall_le (C_inv C₀ r N K j' : ℕ) (hN : 1 ≤ N)
    (e : ℕ → ℕ) (I : Finset ℕ) (hIne : I.Nonempty) (hj' : 1 ≤ j' ∧ j' + 2 ≤ K)
    {f : ℤ → ℂ} (hf : IsOneBounded f) :
    let I_star : Finset ℕ := I.erase (I.max' hIne)
    let L : ℕ → ℕ → ℝ := fun i j ↦
      (logAvg (intervalIcc N) (fun n ↦ ((‖projLarge C_inv C₀ r e j' i j f n‖ ^ 2 : ℝ) : ℂ))).re
    let S : ℕ → ℕ → ℝ := fun i j ↦
      (logAvg (intervalIcc N) (fun n ↦
        ((‖projSmall C_inv C₀ r e I j' i j f n‖ ^ 2 : ℝ) : ℂ))).re
    ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (L i j - S i j) ≤ (I.card : ℝ) + (K : ℝ) := by
  intro I_star L S
  have hL_nn : ∀ i j, 0 ≤ L i j := fun _ _ ↦
    logAvg_ofReal_re_nonneg (intervalIcc N) _ fun _ _ ↦ sq_nonneg _
  have hL_le : ∀ i j, L i j ≤ 1 := fun i j ↦
    logAvg_re_le_of_le (intervalIcc_nonempty_iff.mpr hN) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
      fun n _ ↦ ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]
        exact pow_le_one₀ (norm_nonneg _)
          (isOneBounded_iff.mp (hf.proj (scaleQ C_inv r e j' j) (scaleH C₀ r i 0)) _)⟩
  simp_rw [show ∀ i j, S i j = L (nextInFinset I i) (j - 1) from fun i j ↦ by
    dsimp [S, L]; simp only [projSmall_apply, projLarge_apply], Finset.sum_sub_distrib]
  let P : Finset (ℕ × ℕ) := I_star ×ˢ Finset.Icc (j' + 2) K
  let Q : Finset (ℕ × ℕ) := (I.erase (I.min' hIne)) ×ˢ Finset.Icc (j' + 1) (K - 1)
  have hP_eq : ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, L i j = ∑ p ∈ P, L p.1 p.2 :=
    (Finset.sum_product' I_star (Finset.Icc (j' + 2) K) L).symm
  have hQ_eq : ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, L (nextInFinset I i) (j - 1) =
      ∑ p ∈ Q, L p.1 p.2 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j, ∑ i ∈ I_star, L (nextInFinset I i) (j - 1) =
        ∑ i' ∈ I.erase (I.min' hIne), L i' (j - 1) from fun j ↦ by
      rw [← nextInFinset_image hIne, Finset.sum_image]
      exact fun i₁ hi₁ i₂ hi₂ heq ↦ nextInFinset_injOn hIne hi₁ hi₂ heq]
    have hj_eq : (∑ j ∈ Finset.Icc (j' + 2) K, ∑ i' ∈ I.erase (I.min' hIne), L i' (j - 1)) =
        ∑ j ∈ Finset.Icc (j' + 1) (K - 1), ∑ i' ∈ I.erase (I.min' hIne), L i' j :=
      Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h12 ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    rw [hj_eq, Finset.sum_comm]
    exact (Finset.sum_product' (I.erase (I.min' hIne)) (Finset.Icc (j' + 1) (K - 1)) L).symm
  rw [hP_eq, hQ_eq]
  have hsplitP : ∑ p ∈ P, L p.1 p.2 = ∑ p ∈ P \ Q, L p.1 p.2 + ∑ p ∈ P ∩ Q, L p.1 p.2 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := P) (s₂ := Q)),
      show P \ (P ∩ Q) = P \ Q by ext p; simp]
  have hsplitQ : ∑ p ∈ Q, L p.1 p.2 = ∑ p ∈ Q \ P, L p.1 p.2 + ∑ p ∈ P ∩ Q, L p.1 p.2 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := P) (s₂ := Q)),
      show Q \ (P ∩ Q) = Q \ P by ext p; simp]
  have hQ_nn : 0 ≤ ∑ p ∈ Q \ P, L p.1 p.2 := Finset.sum_nonneg fun p _ ↦ hL_nn p.1 p.2
  have hP_le : ∑ p ∈ P \ Q, L p.1 p.2 ≤ ((P \ Q).card : ℝ) :=
    (Finset.sum_le_sum fun p _ ↦ hL_le p.1 p.2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hPQ_sub : P \ Q ⊆ ({I.min' hIne} ×ˢ Finset.Icc (j' + 2) K) ∪ (I_star ×ˢ {K}) := by
    intro ⟨i, j⟩ hp; rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product] at hp
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_singleton]
    have hj_icc := Finset.mem_Icc.mp hp.1.2
    by_cases hmin : i = I.min' hIne
    · left; exact ⟨hmin, hp.1.2⟩
    · right; refine ⟨hp.1.1, ?_⟩
      have hj_not : ¬ (j ∈ Finset.Icc (j' + 1) (K - 1)) :=
        fun h ↦ hp.2 ⟨Finset.mem_erase.mpr ⟨hmin, Finset.erase_subset _ _ hp.1.1⟩, h⟩
      rw [Finset.mem_Icc] at hj_not; omega
  have hcard_le : (P \ Q).card ≤ I.card + K := by
    have h1 : (Finset.Icc (j' + 2) K).card ≤ K := by rw [Nat.card_Icc]; omega
    have h2 : I_star.card ≤ I.card := Finset.card_le_card (Finset.erase_subset _ _)
    have h3 := (Finset.card_le_card hPQ_sub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one] at h3; omega
  have : ((P \ Q).card : ℝ) ≤ (I.card : ℝ) + (K : ℝ) := by exact_mod_cast hcard_le
  linarith

private lemma projSmall_ramsey_44 {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr_st : scaleThreshold C_inv C₀ ≤ r) {c_max : ℝ} (hc_max : 0 < c_max)
    (havg_max : ∀ {N q H : ℕ} {η : ℝ}, 2 ≤ N → 1 ≤ q → 1 ≤ H → 0 < η →
      Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) < c_max * η ^ 2 →
      ∀ {f g : ℤ → ℂ}, IsNonnegOneBounded f → IsNonnegOneBounded g →
        (η / 8) * (logAvg (intervalIcc N) (fun n ↦ f n * g n)).re - η ^ 2 / 8 ≤
          (logAvg (intervalIcc N) (fun n ↦ proj q H f n * g n)).re)
    (hr_cmax : ⌈(2 ^ 21 : ℝ) / c_max⌉₊ + 1 ≤ r) (e : ℕ → ℕ)
    (he_mono : ∀ u v, 1 ≤ u → u < v → v ≤ paramK C₀ r → e u < e v)
    (he_mem : ∀ u, 1 ≤ u → u ≤ paramK C₀ r → 1 ≤ e u ∧ e u ≤ paramT C₀ r)
    {j' : ℕ} (hj' : 1 ≤ j' ∧ j' + 2 ≤ paramK C₀ r) {I : Finset ℕ}
    (hI_sub : I ⊆ intervalIcc (paramT C₀ r)) (hI_card : paramK C₀ r ≤ I.card)
    (hIne : I.Nonempty) {f : ℤ → ℂ} (hf_nn : IsNonnegOneBounded f)
    (gFun : ℕ → (Fin (paramK C₀ r) → ℕ) → ℤ → ℂ)
    (hg_nn : ∀ j ps, IsNonnegOneBounded (gFun j ps))
    (hramsey_bd : ∀ i ∈ I,
      (2 : ℝ) ^ (-9 : ℤ) * (paramK C₀ r : ℝ) / (r : ℝ) ^ 2 ≤
        (iterLogAvg (fun u : Fin (paramK C₀ r) ↦ primeSetP C₀ r i (u.1 + 1)) (fun ps ↦
          logAvg (intervalIcc (paramN0 r)) (fun n ↦
            ∑ j ∈ Finset.Icc (j' + 2) (paramK C₀ r), f (n : ℤ) * gFun j ps (n : ℤ)))).re) :
    (2 : ℝ) ^ (-24 : ℤ) * ((paramK C₀ r : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
      ∑ i ∈ I.erase (I.max' hIne), ∑ j ∈ Finset.Icc (j' + 2) (paramK C₀ r),
        (iterLogAvg (fun u : Fin (paramK C₀ r) ↦ primeSetP C₀ r i (u.1 + 1)) (fun ps ↦
          logAvg (intervalIcc (paramN0 r)) (fun n ↦
            projSmall C_inv C₀ r e I j' i j f
              ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
              gFun j ps (n : ℤ)))).re := by
  let K : ℕ := paramK C₀ r; let N : ℕ := paramN0 r
  let I_star : Finset ℕ := I.erase (I.max' hIne)
  let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
  let lam : ℕ → ℕ := fun j ↦ (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j'))
  let prodNat : ℕ → (Fin K → ℕ) → ℕ := fun j ps ↦
    ∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u
  let prodZ : ℕ → (Fin K → ℕ) → ℤ := fun j ps ↦ (prodNat j ps : ℤ)
  have hprod_eq : ∀ j (ps : Fin (paramK C₀ r) → ℕ),
      (∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) =
      ((∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u : ℕ) : ℤ) :=
    fun j ps ↦ (Nat.cast_prod _ _).symm
  simp_rw [hprod_eq]
  change (2 : ℝ) ^ (-24 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
    ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
      logAvg (intervalIcc N) (fun n ↦
        projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) *
          gFun j ps (n : ℤ)))).re
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hK4 : 4 ≤ K := by
    dsimp [K]; rw [paramK_def]
    exact (by norm_num : 4 ≤ 1 * 100 ^ 8).trans (Nat.mul_le_mul hC₀ (Nat.pow_le_pow_left hr100 8))
  have hIstar_ge34 : (3 / 4 : ℝ) * (I.card : ℝ) ≤ (I_star.card : ℝ) := by
    have hI4 : 4 ≤ I.card := hK4.trans hI_card
    have hcard : I_star.card = I.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem I hIne)
    have h2 : (3 : ℝ) * (I.card : ℝ) ≤ 4 * (I_star.card : ℝ) :=
      by exact_mod_cast (by omega : 3 * I.card ≤ 4 * I_star.card)
    linarith
  have hN2 : 2 ≤ N := two_le_paramN0 (by omega)
  have hN_ne : (intervalIcc N).Nonempty := intervalIcc_nonempty_iff.mpr (by omega)
  have hN_pos : ∀ n ∈ intervalIcc N, 1 ≤ n := fun _ hn ↦ (mem_intervalIcc.mp hn).1
  let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
  have hproj_sml : ∀ i ∈ I_star, (3 * (2 : ℝ) ^ (-25 : ℤ)) * (K : ℝ) / (r : ℝ) ^ 4 ≤
      ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
        logAvg (intervalIcc N) (fun n ↦
          projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) *
            gFun j ps (n : ℤ)))).re := by
    intro i hi
    have hi_I : i ∈ I := Finset.erase_subset _ _ hi
    have hi_icc := hI_sub hi_I; have hi_pos_icc := hI_sub (nextInFinset_mem hIne hi)
    have hne_i : ∀ u : Fin K, (mcP i u).Nonempty := fun u ↦
      primeSetP_nonempty hC₀ (by omega) (mem_intervalIcc.mp hi_icc).1 (by omega)
    have hpos_i : ∀ u : Fin K, ∀ p ∈ mcP i u, 1 ≤ p := fun u p hp ↦ (mem_primeSetP.mp hp).2.pos
    let η : ℝ := (2 : ℝ) ^ (-10 : ℤ) * (r : ℝ) ^ (-2 : ℤ)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hram_sum : (2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) * gFun j ps (n : ℤ)))).re := by
      rw [← Complex.re_sum, ← iterLogAvg_sum]
      simp_rw [← logAvg_sum]; exact hramsey_bd i hi_I
    have hcard_le : ((Finset.Icc (j' + 2) K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (j' + 2) ≤ K)
    have hmax_step : (2 : ℝ) ^ (-23 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 ≤
        ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ projSmall C_inv C₀ r e I j' i j f (n : ℤ) *
            gFun j ps (n : ℤ)))).re := by
      have hper_j : ∀ j ∈ Finset.Icc (j' + 2) K,
          (η / 8) * (iterLogAvg (mcP i) (fun ps ↦
            logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) * gFun j ps (n : ℤ)))).re - η ^ 2 / 8 ≤
            (iterLogAvg (mcP i) (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                projSmall C_inv C₀ r e I j' i j f (n : ℤ) * gFun j ps (n : ℤ)))).re := by
        intro j hj; have hj_mem := Finset.mem_Icc.mp hj
        have hq_pos : 1 ≤ Q (j - 1) := scaleQ_pos C_inv r e j' (j - 1)
        have hq_top : Q (j - 1) ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
          scaleQ_le_top C_inv C₀ r e j' (j - 1) (he_mem (j - 1) (by omega) (by omega)).2
        have hH_pos : 1 ≤ scaleH C₀ r (nextInFinset I i) 0 := scaleH_pos C₀ r _ 0
        have hlog_lt_η : Real.log ((scaleH C₀ r (nextInFinset I i) 0 * Q (j - 1) : ℕ) : ℝ) /
            Real.log (N : ℝ) < c_max * η ^ 2 := by
          have hr_gt : (2 ^ 21 : ℝ) / c_max < (r : ℝ) := by
            linarith [Nat.le_ceil ((2 ^ 21 : ℝ) / c_max),
              (by exact_mod_cast hr_cmax : (⌈(2 ^ 21 : ℝ) / c_max⌉₊ : ℝ) + 1 ≤ r)]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          have h21_r11 : (2 ^ 21 : ℝ) < c_max * (r : ℝ) ^ 11 :=
            ((div_lt_iff₀ hc_max).mp hr_gt |>.trans_eq (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by norm_num)) hc_max.le)
          have hmul_r : 2 * (r : ℝ) ^ (-15 : ℤ) < c_max * η ^ 2 := by
            dsimp [η]; have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
            calc 2 * (r : ℝ) ^ (-15 : ℤ) = (2 ^ 21 : ℝ) / (2 ^ 20 * (r : ℝ) ^ 15) := by
                  rw [zpow_neg]; field_simp
              _ < (c_max * (r : ℝ) ^ 11) / (2 ^ 20 * (r : ℝ) ^ 15) :=
                  div_lt_div_of_pos_right h21_r11 (by positivity)
              _ = c_max * ((2 : ℝ) ^ (-10 : ℤ) * (r : ℝ) ^ (-2 : ℤ)) ^ 2 := by
                  simp only [mul_pow, zpow_neg]; field_simp
          exact (log_scaleH_mul_div_log_paramN0_le hC_inv hC₀ hr_st hi_pos_icc
            hq_pos hq_top).trans_lt hmul_r
        rw [← Complex.re_ofReal_mul, ← iterLogAvg_const_mul, iterLogAvg_sub_const_re hne_i hpos_i]
        refine iterLogAvg_re_mono fun ps _ ↦ ?_
        have h_fg_im : ∀ n : ℕ, (f (n : ℤ) * gFun j ps (n : ℤ)).im = 0 := fun n ↦
          (isNonnegOneBounded_iff.mp (hf_nn.mul (hg_nn j ps)) (n : ℤ)).1
        have h_pg_im : ∀ n : ℕ,
            (projSmall C_inv C₀ r e I j' i j f (n : ℤ) * gFun j ps (n : ℤ)).im = 0 := fun n ↦
          (isNonnegOneBounded_iff.mp
            ((hf_nn.proj (Q (j - 1)) (scaleH C₀ r (nextInFinset I i) 0)).mul (hg_nn j ps))
            (n : ℤ)).1
        refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul,
          logAvg_im_zero (fun n _ ↦ h_fg_im n), mul_zero],
          logAvg_im_zero (fun n _ ↦ h_pg_im n), ?_⟩
        rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        simpa only [projSmall_apply] using
          havg_max (N := N) hN2 hq_pos hH_pos hη_pos hlog_lt_η hf_nn (hg_nn j ps)
      have hsum_max := Finset.sum_le_sum hper_j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_max
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have h_alg : (η / 8) * ((2 : ℝ) ^ (-9 : ℤ) * (K : ℝ) / (r : ℝ) ^ 2) -
          (K : ℝ) * (η ^ 2 / 8) = (2 : ℝ) ^ (-23 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 := by
        dsimp [η]; norm_num [zpow_neg]; ring
      nlinarith [hsum_max, hram_sum, hcard_le, hη_pos, h_alg]
    have hshift_step : ∀ j ∈ Finset.Icc (j' + 2) K,
        (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦
            projSmall C_inv C₀ r e I j' i j f (n : ℤ) * gFun j ps (n : ℤ)))).re -
          (2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4 ≤
        (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦
            projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) *
              gFun j ps (n : ℤ)))).re := by
      intro j hj; have hj_mem := Finset.mem_Icc.mp hj
      obtain ⟨m, hm_eq⟩ := scaleQ_dvd_ratio C_inv r e
        (he_mono j' (j - 1) hj'.1 (by omega) (by omega))
        (he_mono (j - 1) j (by omega) (by omega) hj_mem.2)
      have hm_le_V : m ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
        ((Nat.le_mul_of_pos_left m (scaleQ_pos _ _ _ _ _)).trans_eq hm_eq.symm).trans
          ((Nat.pow_le_pow_right (paramV_pos C_inv r) (Nat.sub_le _ _)).trans
            (Nat.pow_le_pow_right (paramV_pos C_inv r)
              (Nat.pow_le_pow_right (by norm_num) (he_mem j (by omega) hj_mem.2).2)))
      have h_mono : scaleH C₀ r 1 0 ≤ scaleH C₀ r i (2 * K) :=
        (scaleH_mono_left (mem_intervalIcc.mp hi_icc).1).trans
          (scaleH_strictMono_right (by omega) (by omega)).le
      have hV_lt : (paramV C_inv r) ^ (4 ^ paramT C₀ r) < scaleH C₀ r i (2 * K) :=
        (paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr_st).trans_le h_mono
      rw [iterLogAvg_sub_const_re hne_i hpos_i]
      refine iterLogAvg_re_mono fun ps hps ↦ ?_
      have hpg1 : ∀ n : ℕ,
          (projSmall C_inv C₀ r e I j' i j f (n : ℤ) * gFun j ps (n : ℤ)).im = 0 := fun n ↦
        (isNonnegOneBounded_iff.mp
          ((hf_nn.proj (Q (j - 1)) (scaleH C₀ r (nextInFinset I i) 0)).mul (hg_nn j ps))
          (n : ℤ)).1
      have hpg2 : ∀ n : ℕ, (projSmall C_inv C₀ r e I j' i j f
          ((n : ℤ) + (lam j : ℤ) * prodZ j ps) * gFun j ps (n : ℤ)).im = 0 := fun n ↦
        (isNonnegOneBounded_iff.mp
          (((hf_nn.proj (Q (j - 1)) (scaleH C₀ r (nextInFinset I i) 0)).shift _).mul
            (hg_nn j ps)) (n : ℤ)).1
      refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero,
        logAvg_im_zero (fun n _ ↦ hpg1 n)], logAvg_im_zero (fun n _ ↦ hpg2 n), ?_⟩
      rw [Complex.sub_re, Complex.ofReal_re, logAvg_sub_const_re hN_ne hN_pos]
      refine logAvg_re_mono (intervalIcc N) fun n _ ↦
        ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero, hpg1 n], hpg2 n, ?_⟩
      rw [Complex.sub_re, Complex.ofReal_re]
      have hm_prod_bd : r ^ 20 * (m * prodNat j ps) < scaleH C₀ r (nextInFinset I i) 0 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
          rw [hm0, mul_zero] at hm_eq
          have := Nat.one_le_pow (4 ^ e j - 2 * 4 ^ e j') (paramV C_inv r) (paramV_pos C_inv r)
          omega
        have hr20_lt : r ^ 20 < scaleH C₀ r i (2 * K) :=
          ((Nat.le_mul_of_pos_right (r ^ 20) (Nat.mul_pos
            (Nat.one_le_pow _ _ (paramV_pos C_inv r)) (scaleH_pos C₀ r 0 0))).trans_eq
              (mul_assoc _ _ _).symm |>.trans_lt
            (mul_paramV_pow_mul_scaleH_lt_succ_zero (C_inv := C_inv) (C₀ := C₀) (r := r)
              (i := 0) hC_inv hC₀ hr_st)).trans_le h_mono
        have hprod_pos : 0 < prodNat j ps := Finset.prod_pos fun u _ ↦ hpos_i u (ps u) (hps u)
        have hmul : r ^ 20 * (m * prodNat j ps) < (scaleH C₀ r i (2 * K)) ^ 4 := by
          calc r ^ 20 * (m * prodNat j ps)
              < scaleH C₀ r i (2 * K) * (m * prodNat j ps) :=
                Nat.mul_lt_mul_of_pos_right hr20_lt (Nat.mul_pos hm_pos hprod_pos)
            _ ≤ scaleH C₀ r i (2 * K) *
                  (scaleH C₀ r i (2 * K) * (scaleH C₀ r i (2 * K)) ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (hm_le_V.trans hV_lt.le)
                  (prod_filter_le_scaleH_sq (by omega : 1 ≤ K) (by omega) hps))
            _ = (scaleH C₀ r i (2 * K)) ^ 4 := by ring
        exact hmul.trans ((scaleH_top_pow_four_lt_succ_zero hC₀ (by omega)).trans_le
          (scaleH_mono_left (lt_nextInFinset hIne hi)))
      have hshift_eq : (n : ℤ) + (lam j : ℤ) * prodZ j ps =
          (n : ℤ) + (Q (j - 1) : ℤ) * ((m : ℤ) * prodZ j ps) := by
        have hl : (lam j : ℤ) = (Q (j - 1) : ℤ) * (m : ℤ) := by exact_mod_cast hm_eq
        rw [hl]; ring
      have hper := almost_per_proj (q := Q (j - 1)) (scaleH_pos C₀ r (nextInFinset I i) 0)
        hf_nn.isOneBounded (n : ℤ) ((m : ℤ) * prodZ j ps)
      rw [← projSmall_apply, ← projSmall_apply, ← hshift_eq] at hper
      rw [show ((m : ℤ) * prodZ j ps).natAbs = m * prodNat j ps by
        dsimp [prodZ]; rw [← Nat.cast_mul, Int.natAbs_natCast]] at hper
      have herr_le : 2 * ((m * prodNat j ps : ℕ) : ℝ) /
          (scaleH C₀ r (nextInFinset I i) 0 : ℝ) ≤ (2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4 := by
        have hH_pos : (0 : ℝ) < scaleH C₀ r (nextInFinset I i) 0 :=
          by exact_mod_cast scaleH_pos C₀ r (nextInFinset I i) 0
        have hr16 : (2 : ℝ) ^ 26 ≤ (r : ℝ) ^ 16 :=
          (by norm_num : (2 : ℝ) ^ 26 ≤ (100 : ℝ) ^ 16).trans
            (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr100) 16)
        have hm_r : (r : ℝ) ^ 20 * ((m * prodNat j ps : ℕ) : ℝ) ≤
            (scaleH C₀ r (nextInFinset I i) 0 : ℝ) := by exact_mod_cast hm_prod_bd.le
        have hpow : (2 : ℝ) ^ 26 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 20 := by
          calc (2 : ℝ) ^ 26 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 16 * (r : ℝ) ^ 4 := by gcongr
            _ = (r : ℝ) ^ 20 := by ring
        rw [div_le_div_iff₀ hH_pos (by positivity)]
        calc 2 * ((m * prodNat j ps : ℕ) : ℝ) * (r : ℝ) ^ 4
            = (2 : ℝ) ^ (-25 : ℤ) * (((2 : ℝ) ^ 26 * (r : ℝ) ^ 4) *
                ((m * prodNat j ps : ℕ) : ℝ)) := by norm_num [zpow_neg]; ring
          _ ≤ (2 : ℝ) ^ (-25 : ℤ) * ((r : ℝ) ^ 20 * ((m * prodNat j ps : ℕ) : ℝ)) := by gcongr
          _ ≤ (2 : ℝ) ^ (-25 : ℤ) * (scaleH C₀ r (nextInFinset I i) 0 : ℝ) := by gcongr
      have hproj_diff : (projSmall C_inv C₀ r e I j' i j f (n : ℤ)).re -
          (projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps)).re ≤
          (2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4 := by
        rw [← Complex.sub_re]
        exact (Complex.re_le_norm _).trans (by rw [norm_sub_rev]; exact hper.trans herr_le)
      obtain ⟨hg_im, hg_lo, hg_hi⟩ := isNonnegOneBounded_iff.mp (hg_nn j ps) (n : ℤ)
      have hp1_im : (projSmall C_inv C₀ r e I j' i j f (n : ℤ)).im = 0 :=
        (isNonnegOneBounded_iff.mp
          (hf_nn.proj (Q (j - 1)) (scaleH C₀ r (nextInFinset I i) 0)) (n : ℤ)).1
      have hp2_im : (projSmall C_inv C₀ r e I j' i j f
          ((n : ℤ) + (lam j : ℤ) * prodZ j ps)).im = 0 :=
        (isNonnegOneBounded_iff.mp
          (hf_nn.proj (Q (j - 1)) (scaleH C₀ r (nextInFinset I i) 0))
          ((n : ℤ) + (lam j : ℤ) * prodZ j ps)).1
      have hd0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4 := by positivity
      have h_a : (projSmall C_inv C₀ r e I j' i j f (n : ℤ)).re * (gFun j ps (n : ℤ)).re -
          (projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps)).re *
            (gFun j ps (n : ℤ)).re ≤
          (2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4 * (gFun j ps (n : ℤ)).re := by
        rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hproj_diff hg_lo
      have h_b := (mul_le_mul_of_nonneg_left hg_hi hd0).trans_eq (mul_one _)
      simp only [Complex.mul_re, hp1_im, hp2_im, hg_im, mul_zero, sub_zero]
      exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp (h_a.trans h_b)).trans_eq (add_comm _ _))
    have hsum_shift := Finset.sum_le_sum hshift_step
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_shift
    have hloss : ((Finset.Icc (j' + 2) K).card : ℝ) * ((2 : ℝ) ^ (-25 : ℤ) / (r : ℝ) ^ 4) ≤
        (2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring)
    linarith [hmax_step, hsum_shift, hloss, (show (2 : ℝ) ^ (-23 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 -
        (2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 =
        3 * (2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 by norm_num [zpow_neg]; ring)]
  have h1 := Finset.sum_le_sum hproj_sml; rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hK25 : 0 ≤ (2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4 := by positivity
  calc (2 : ℝ) ^ (-24 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4
      = (2 * (I.card : ℝ)) * ((2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4) := by
          norm_num [zpow_neg]; ring
    _ ≤ (3 * (I_star.card : ℝ)) * ((2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by linarith [hIstar_ge34]) hK25
    _ = (I_star.card : ℝ) * (3 * (2 : ℝ) ^ (-25 : ℤ) * (K : ℝ) / (r : ℝ) ^ 4) := by ring
    _ ≤ ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦ projSmall C_inv C₀ r e I j' i j f
            ((n : ℤ) + (lam j : ℤ) * prodZ j ps) * gFun j ps (n : ℤ)))).re := h1

private lemma projSmall_sub_projLarge_shift_bound {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv)
    (hC₀ : 1 ≤ C₀) (hr_st : scaleThreshold C_inv C₀ ≤ r) {C_shift : ℝ} (hC_shift : 0 < C_shift)
    (hlog_shift : ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C_shift * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ))
    (e : ℕ → ℕ) (he_mem : ∀ u, 1 ≤ u → u ≤ paramK C₀ r → 1 ≤ e u ∧ e u ≤ paramT C₀ r)
    (j' : ℕ) (I : Finset ℕ) (hI_sub : I ⊆ intervalIcc (paramT C₀ r)) (hIne : I.Nonempty)
    {f : ℤ → ℂ} (hf_bd : IsOneBounded f)
    (gFun : ℕ → (Fin (paramK C₀ r) → ℕ) → ℤ → ℂ)
    (hg_bd : ∀ j ps, IsOneBounded (gFun j ps)) :
    ∀ i ∈ I.erase (I.max' hIne), ∀ j ∈ Finset.Icc (j' + 2) (paramK C₀ r),
      |(iterLogAvg (fun u : Fin (paramK C₀ r) ↦ primeSetP C₀ r i (u.1 + 1)) (fun ps ↦
        logAvg (intervalIcc (paramN0 r)) (fun n ↦
          (projSmall C_inv C₀ r e I j' i j f
              ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
            projLarge C_inv C₀ r e j' i j f
              ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
            gFun j ps (n : ℤ)))).re| ≤
        Real.sqrt ((logAvg (intervalIcc (paramN0 r)) (fun n ↦
          ((‖projLarge C_inv C₀ r e j' i j f (n : ℤ) -
              projSmall C_inv C₀ r e I j' i j f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re) +
          8 * C_shift * (r : ℝ) ^ (-15 : ℤ) := by
  let K : ℕ := paramK C₀ r; let N : ℕ := paramN0 r
  let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
  let lam : ℕ → ℕ := fun j ↦ (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j'))
  let prodNat : ℕ → (Fin K → ℕ) → ℕ := fun j ps ↦
    ∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u
  let prodZ : ℕ → (Fin K → ℕ) → ℤ := fun j ps ↦ (prodNat j ps : ℤ)
  have hprod_eq : ∀ j (ps : Fin (paramK C₀ r) → ℕ),
      (∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) =
      ((∏ u ∈ (Finset.univ : Finset (Fin (paramK C₀ r))).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), ps u : ℕ) : ℤ) :=
    fun j ps ↦ (Nat.cast_prod _ _).symm
  simp_rw [hprod_eq]
  change ∀ i ∈ I.erase (I.max' hIne), ∀ j ∈ Finset.Icc (j' + 2) K,
    |(iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
      (projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) -
        projLarge C_inv C₀ r e j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps)) *
        gFun j ps (n : ℤ)))).re| ≤
      Real.sqrt ((logAvg (intervalIcc N) (fun n ↦
        ((‖projLarge C_inv C₀ r e j' i j f (n : ℤ) -
            projSmall C_inv C₀ r e I j' i j f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re) +
        8 * C_shift * (r : ℝ) ^ (-15 : ℤ)
  intro i hi j hj
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hK_pos : 1 ≤ K := by dsimp [K]; rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have hN2 : 2 ≤ N := two_le_paramN0 (by omega)
  have hN_ne : (intervalIcc N).Nonempty := intervalIcc_nonempty_iff.mpr (by omega)
  have hN_pos : ∀ n ∈ intervalIcc N, 1 ≤ n := fun _ hn ↦ (mem_intervalIcc.mp hn).1
  have hi_icc := hI_sub (Finset.erase_subset _ _ hi); have hj_mem := Finset.mem_Icc.mp hj
  have hpos_i : ∀ u : Fin K, ∀ p ∈ mcP i u, 1 ≤ p := fun u p hp ↦ (mem_primeSetP.mp hp).2.pos
  have hlogN_pos : 0 < Real.log (N : ℝ) := log_paramN0_pos (by omega)
  have htop_pos : (0 : ℝ) < (scaleH C₀ r (paramT C₀ r) (2 * K) : ℝ) :=
    by exact_mod_cast scaleH_pos C₀ r (paramT C₀ r) (2 * K)
  let D_ij : ℝ := (logAvg (intervalIcc N) (fun n ↦
    ((‖projLarge C_inv C₀ r e j' i j f (n : ℤ) -
        projSmall C_inv C₀ r e I j' i j f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re
  have hD_nn : 0 ≤ D_ij := logAvg_ofReal_re_nonneg (intervalIcc N) _ fun _ _ ↦ sq_nonneg _
  refine (Complex.abs_re_le_norm _).trans
    (norm_iterLogAvg_le (mcP i) hpos_i _ (by positivity) fun ps hps ↦ ?_)
  let s : ℤ := (lam j : ℤ) * prodZ j ps
  let Δf : ℤ → ℂ := fun x ↦
    projSmall C_inv C₀ r e I j' i j f x - projLarge C_inv C₀ r e j' i j f x
  let ψ : ℤ → ℂ := fun x ↦ gFun j ps (x - s)
  let G : ℤ → ℂ := fun x ↦ (1 / 2 : ℂ) * (Δf x * ψ x)
  have hψ_bd : IsOneBounded ψ := fun x ↦ isOneBounded_iff.mp (hg_bd j ps) (x - s)
  have hG_bd : IsOneBounded G := fun x ↦ by
    have hΔ1 := isOneBounded_iff.mp
      (hf_bd.proj (scaleQ C_inv r e j' (j - 1)) (scaleH C₀ r (nextInFinset I i) 0)) x
    have hΔ2 := isOneBounded_iff.mp (hf_bd.proj (scaleQ C_inv r e j' j) (scaleH C₀ r i 0)) x
    rw [← projSmall_apply] at hΔ1; rw [← projLarge_apply] at hΔ2
    have hΔ : ‖Δf x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hψ := hψ_bd x
    dsimp [G]; rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    nlinarith [norm_nonneg (Δf x), norm_nonneg (ψ x)]
  have hsnat : s.natAbs = lam j * prodNat j ps := by
    dsimp [s, prodZ]; rw [← Nat.cast_mul, Int.natAbs_natCast]
  have hs_pos : 1 ≤ s.natAbs := by
    rw [hsnat]; exact Nat.mul_pos (Nat.one_le_pow _ _ (paramV_pos C_inv r))
      (Finset.one_le_prod fun u _ ↦ hpos_i u (ps u) (hps u))
  have hs_le_top : (s.natAbs : ℝ) ≤ (scaleH C₀ r (paramT C₀ r) (2 * K) : ℝ) ^ 3 := by
    have hlam_le : lam j ≤ scaleH C₀ r (paramT C₀ r) (2 * K) :=
      ((Nat.pow_le_pow_right (paramV_pos C_inv r) (Nat.sub_le _ _)).trans
        (Nat.pow_le_pow_right (paramV_pos C_inv r)
          (Nat.pow_le_pow_right (by norm_num) (he_mem j (by omega) hj_mem.2).2))).trans
        (paramV_pow_le_scaleH_top hC_inv hC₀ hr_st)
    have hprod_le : prodNat j ps ≤ (scaleH C₀ r (paramT C₀ r) (2 * K)) ^ 2 :=
      (prod_filter_le_scaleH_sq hK_pos (by omega) hps).trans
        (Nat.pow_le_pow_left (scaleH_mono_left (mem_intervalIcc.mp hi_icc).2) 2)
    rw [hsnat]; exact_mod_cast (Nat.mul_le_mul hlam_le hprod_le).trans_eq (by ring)
  have hlog_s : 1 + Real.log (s.natAbs : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) := by
    have ha := Real.log_le_log (Nat.cast_pos.mpr hs_pos) hs_le_top
    rw [Real.log_pow, Nat.cast_ofNat] at ha
    have hb := (Real.log_lt_log htop_pos (scaleH_top_lt_exp_log_rpow hC₀ hr_st)).le
    rw [Real.log_exp] at hb
    have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) := Real.one_le_rpow (by
      have : (1 : ℝ) ≤ (r : ℝ) ^ 50 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
      linarith [exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r),
        Real.add_one_le_exp ((r : ℝ) ^ 50)]) (by norm_num)
    linarith
  have hshift_norm : ‖logAvg (intervalIcc N) (fun n ↦ Δf ((n : ℤ) + s) * gFun j ps (n : ℤ)) -
      logAvg (intervalIcc N) (fun n ↦ Δf (n : ℤ) * ψ (n : ℤ))‖ ≤
      8 * C_shift * (r : ℝ) ^ (-15 : ℤ) := by
    have hshift_raw := hlog_shift (N := N) hN2 hG_bd (Int.natAbs_pos.mp hs_pos)
    rw [show (fun n : ℕ ↦ G (n : ℤ)) =
          fun n : ℕ ↦ (1 / 2 : ℂ) * (Δf (n : ℤ) * ψ (n : ℤ)) from rfl,
      show (fun n : ℕ ↦ G ((n : ℤ) + s)) =
          fun n : ℕ ↦ (1 / 2 : ℂ) * (Δf ((n : ℤ) + s) * gFun j ps (n : ℤ)) from
          funext fun n ↦ by dsimp [G, ψ]; rw [add_sub_cancel_right],
      logAvg_const_mul, logAvg_const_mul, ← mul_sub, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_sub_rev] at hshift_raw
    calc ‖logAvg (intervalIcc N) (fun n ↦ Δf ((n : ℤ) + s) * gFun j ps (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ Δf (n : ℤ) * ψ (n : ℤ))‖
        ≤ 2 * (C_shift * (1 + Real.log (s.natAbs : ℝ)) / Real.log (N : ℝ)) := by linarith
      _ ≤ 2 * (C_shift * (4 * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) / Real.log (N : ℝ)) := by gcongr
      _ = 8 * C_shift * ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ) * (Real.log (N : ℝ)) ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = 8 * C_shift * (Real.log (N : ℝ)) ^ (-(9 / 10 : ℝ)) := by
          rw [← Real.rpow_add hlogN_pos]; norm_num
      _ ≤ 8 * C_shift * (r : ℝ) ^ (-15 : ℤ) := by gcongr; exact inv_log_paramN0_rpow_le hr100
  have hcs_norm : ‖logAvg (intervalIcc N) (fun n ↦ Δf (n : ℤ) * ψ (n : ℤ))‖ ≤ Real.sqrt D_ij := by
    have hcs := norm_logAvg_mul_sq_le (intervalIcc N) hN_pos
      (fun n ↦ Δf (n : ℤ)) (fun n ↦ ψ (n : ℤ))
    have hD_eq : (logAvg (intervalIcc N) (fun n ↦ ((‖Δf (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re = D_ij := by
      dsimp [D_ij, Δf]; congr 2; ext n; congr 2; rw [norm_sub_rev]
    have hψ_sq : (logAvg (intervalIcc N) (fun n ↦ ((‖ψ (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re ≤ 1 :=
      logAvg_re_le_of_le hN_ne hN_pos fun n _ ↦ ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]; exact pow_le_one₀ (norm_nonneg _) (hψ_bd (n : ℤ))⟩
    rw [hD_eq] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right hD_nn hψ_sq))
  linarith [norm_sub_norm_le
    (logAvg (intervalIcc N) (fun n ↦ Δf ((n : ℤ) + s) * gFun j ps (n : ℤ)))
    (logAvg (intervalIcc N) (fun n ↦ Δf (n : ℤ) * ψ (n : ℤ))), hshift_norm, hcs_norm]

private lemma projDiff_sq_tel_bound {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr_st : scaleThreshold C_inv C₀ ≤ r) {C_tel : ℝ} (hC_tel : 0 < C_tel)
    (htel_help : ∀ {N q q' H H' : ℕ}, 2 ≤ N → 1 ≤ q → 1 ≤ q' → 1 ≤ H' → H' ≤ H →
      q ∣ q' → ∀ {f : ℤ → ℂ}, IsOneBounded f →
        (logAvg (intervalIcc N) (fun n ↦ ((‖proj q' H' f n - proj q H f n‖ ^ 2 : ℝ) : ℂ))).re ≤
          (logAvg (intervalIcc N) (fun n ↦ ((‖proj q' H' f n‖ ^ 2 : ℝ) : ℂ))).re -
            (logAvg (intervalIcc N) (fun n ↦ ((‖proj q H f n‖ ^ 2 : ℝ) : ℂ))).re +
            C_tel * (Real.log ((q' * H : ℕ) : ℝ) / Real.log (N : ℝ) +
              ((q' * H' : ℕ) : ℝ) / ((q * H : ℕ) : ℝ)))
    (e : ℕ → ℕ) (he_mono : ∀ u v, 1 ≤ u → u < v → v ≤ paramK C₀ r → e u < e v)
    (he_mem : ∀ u, 1 ≤ u → u ≤ paramK C₀ r → 1 ≤ e u ∧ e u ≤ paramT C₀ r)
    (j' : ℕ) (hj' : 1 ≤ j' ∧ j' + 2 ≤ paramK C₀ r) (I : Finset ℕ)
    (hI_sub : I ⊆ intervalIcc (paramT C₀ r)) (hIne : I.Nonempty)
    {f : ℤ → ℂ} (hf_bd : IsOneBounded f) :
    ∀ i ∈ I.erase (I.max' hIne), ∀ j ∈ Finset.Icc (j' + 2) (paramK C₀ r),
      (logAvg (intervalIcc (paramN0 r)) (fun n ↦
        ((‖projLarge C_inv C₀ r e j' i j f (n : ℤ) -
            projSmall C_inv C₀ r e I j' i j f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re ≤
        (logAvg (intervalIcc (paramN0 r)) (fun n ↦
          ((‖projLarge C_inv C₀ r e j' i j f n‖ ^ 2 : ℝ) : ℂ))).re -
          (logAvg (intervalIcc (paramN0 r)) (fun n ↦
            ((‖projSmall C_inv C₀ r e I j' i j f n‖ ^ 2 : ℝ) : ℂ))).re +
          3 * C_tel * (r : ℝ) ^ (-15 : ℤ) := by
  intro i hi j hj
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hj_mem := Finset.mem_Icc.mp hj
  let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
  have hq_pos : 1 ≤ Q (j - 1) := scaleQ_pos C_inv r e j' (j - 1)
  have hq'_pos : 1 ≤ Q j := scaleQ_pos C_inv r e j' j
  have hH_pos : 1 ≤ scaleH C₀ r (nextInFinset I i) 0 := scaleH_pos C₀ r _ 0
  have htel := htel_help (N := paramN0 r) (two_le_paramN0 (by omega)) hq_pos hq'_pos
    (scaleH_pos C₀ r i 0) (scaleH_mono_left (lt_nextInFinset hIne hi).le)
    (scaleQ_dvd_scaleQ C_inv r e (he_mono (j - 1) j (by omega) (by omega) hj_mem.2).le) hf_bd
  have hlog_err : Real.log ((Q j * scaleH C₀ r (nextInFinset I i) 0 : ℕ) : ℝ) /
      Real.log (paramN0 r : ℝ) ≤ 2 * (r : ℝ) ^ (-15 : ℤ) := by
    rw [mul_comm (Q j)]
    exact log_scaleH_mul_div_log_paramN0_le hC_inv hC₀ hr_st (hI_sub (nextInFinset_mem hIne hi))
      hq'_pos (scaleQ_le_top C_inv C₀ r e j' j (he_mem j (by omega) hj_mem.2).2)
  have hrat_err : ((Q j * scaleH C₀ r i 0 : ℕ) : ℝ) /
      ((Q (j - 1) * scaleH C₀ r (nextInFinset I i) 0 : ℕ) : ℝ) ≤ (r : ℝ) ^ (-15 : ℤ) := by
    have h0 := mul_paramV_pow_mul_scaleH_lt_succ_zero (C_inv := C_inv) (C₀ := C₀) (r := r)
      (i := i) hC_inv hC₀ hr_st
    have hq'_top := scaleQ_le_top C_inv C₀ r e j' j (he_mem j (by omega) hj_mem.2).2
    have hmul_le : r ^ 20 * (Q j * scaleH C₀ r i 0) ≤
        Q (j - 1) * scaleH C₀ r (nextInFinset I i) 0 := by
      have h1 : r ^ 20 * (Q j * scaleH C₀ r i 0) ≤
          r ^ 20 * (paramV C_inv r) ^ (4 ^ paramT C₀ r) * scaleH C₀ r i 0 := by
        rw [← mul_assoc]; gcongr
      exact (h1.trans_lt (h0.trans_le (scaleH_mono_left (lt_nextInFinset hIne hi)))).le.trans
        (Nat.le_mul_of_pos_left _ hq_pos)
    have hmul_r : (r : ℝ) ^ 15 * ((Q j * scaleH C₀ r i 0 : ℕ) : ℝ) ≤
        ((Q (j - 1) * scaleH C₀ r (nextInFinset I i) 0 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num : 15 ≤ 20))
        (Nat.cast_nonneg _)).trans (by exact_mod_cast hmul_le)
    rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hq_pos hH_pos),
      zpow_neg, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact hmul_r
  have herr_tot := mul_le_mul_of_nonneg_left (add_le_add hlog_err hrat_err) hC_tel.le
  simp only [projLarge_apply, projSmall_apply]; linarith [htel, herr_tot]

private lemma telescope_error_total_bound {r K I_card : ℕ} {C_shift C_tel : ℝ}
    (hr1 : 1 ≤ r) (hK_eq : K = 2 ^ 54 * r ^ 8) (hKI : K ≤ I_card)
    (hC_shift : 0 < C_shift) (hC_tel : 0 < C_tel)
    (hr_shift : (2 ^ 29 : ℝ) * C_shift < (r : ℝ)) (hr_tel : (2 ^ 55 : ℝ) * C_tel < (r : ℝ))
    {I_star J : Finset ℕ} (hI_le : I_star.card ≤ I_card) (hJ_le : J.card ≤ K)
    {D errTerm : ℕ → ℕ → ℝ} (hD_nn : ∀ i ∈ I_star, ∀ j ∈ J, 0 ≤ D i j)
    (hD_sum_le : ∑ i ∈ I_star, ∑ j ∈ J, D i j ≤
      ((I_card : ℝ) + (K : ℝ)) + 3 * C_tel * (r : ℝ) ^ (-15 : ℤ) * ((I_card : ℝ) * (K : ℝ)))
    (herr_le : ∀ i ∈ I_star, ∀ j ∈ J,
      errTerm i j ≤ Real.sqrt (D i j) + 8 * C_shift * (r : ℝ) ^ (-15 : ℤ)) :
    ∑ i ∈ I_star, ∑ j ∈ J, errTerm i j ≤
      (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hI_r : (I_star.card : ℝ) ≤ (I_card : ℝ) := by exact_mod_cast hI_le
  have hJ_r : (J.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hJ_le
  have hsqrt_sum_le : ∑ i ∈ I_star, ∑ j ∈ J, Real.sqrt (D i j) ≤
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 := by
    let P : Finset (ℕ × ℕ) := I_star ×ˢ J
    rw [← Finset.sum_product' I_star J (fun i j ↦ Real.sqrt (D i j))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℝ)) (fun p ↦ Real.sqrt (D p.1 p.2))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_D : ∑ p ∈ P, (Real.sqrt (D p.1 p.2)) ^ 2 = ∑ i ∈ I_star, ∑ j ∈ J, D i j := by
      dsimp [P]
      rw [Finset.sum_product' I_star J (fun i j ↦ (Real.sqrt (D i j)) ^ 2)]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        Real.sq_sqrt (hD_nn i hi j hj)
    have hP_card : (P.card : ℝ) ≤ (I_card : ℝ) * (K : ℝ) := by
      dsimp [P]; rw [Finset.card_product, Nat.cast_mul]; exact_mod_cast Nat.mul_le_mul hI_le hJ_le
    have hIK_bd : (I_card : ℝ) + (K : ℝ) ≤
        (2 : ℝ) ^ (-53 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8 := by
      have hK_r : (K : ℝ) = (2 : ℝ) ^ 54 * (r : ℝ) ^ 8 := by exact_mod_cast hK_eq
      linarith [(by exact_mod_cast hKI : (K : ℝ) ≤ (I_card : ℝ)),
        (show 2 * (I_card : ℝ) = (2 : ℝ) ^ (-53 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8 by
          rw [hK_r]; norm_num [zpow_neg]; field_simp; ring)]
    have htel_err_bd : 3 * C_tel * (r : ℝ) ^ (-15 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) / (r : ℝ) ^ 8 := by
      have h7 : (2 ^ 55 : ℝ) * C_tel ≤ (r : ℝ) ^ 7 :=
        hr_tel.le.trans (le_self_pow₀ hr_r (by norm_num))
      rw [zpow_neg (r : ℝ) 15, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 3 * C_tel * (r : ℝ) ^ 8 ≤ (4 * C_tel) * (r : ℝ) ^ 8 := by gcongr; linarith
        _ = (2 : ℝ) ^ (-53 : ℤ) * ((2 ^ 55 : ℝ) * C_tel * (r : ℝ) ^ 8) := by
            norm_num [zpow_neg]; ring
        _ ≤ (2 : ℝ) ^ (-53 : ℤ) * ((r : ℝ) ^ 7 * (r : ℝ) ^ 8) := by gcongr
        _ = (2 : ℝ) ^ (-53 : ℤ) * (r : ℝ) ^ 15 := by ring
    have hsum_tot : ∑ i ∈ I_star, ∑ j ∈ J, D i j ≤
        (2 : ℝ) ^ (-52 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8 := by
      have h1 := mul_le_mul_of_nonneg_right htel_err_bd
        (by positivity : 0 ≤ (I_card : ℝ) * (K : ℝ))
      rw [div_mul_eq_mul_div] at h1
      linarith [hD_sum_le, hIK_bd, h1, (show (2 : ℝ) ^ (-53 : ℤ) * ((I_card : ℝ) * (K : ℝ)) /
          (r : ℝ) ^ 8 + (2 : ℝ) ^ (-53 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8 =
          (2 : ℝ) ^ (-52 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8 by
        norm_num [zpow_neg]; ring)]
    have hsq_final : (∑ p ∈ P, Real.sqrt (D p.1 p.2)) ^ 2 ≤
        ((2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4) ^ 2 := by
      have hsum_nn := Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hD_nn i hi j hj
      calc (∑ p ∈ P, Real.sqrt (D p.1 p.2)) ^ 2
          ≤ (P.card : ℝ) * ∑ i ∈ I_star, ∑ j ∈ J, D i j := hsq_D ▸ hcs
        _ ≤ ((I_card : ℝ) * (K : ℝ)) *
            ((2 : ℝ) ^ (-52 : ℤ) * ((I_card : ℝ) * (K : ℝ)) / (r : ℝ) ^ 8) :=
            mul_le_mul hP_card hsum_tot hsum_nn (by positivity)
        _ = ((2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4) ^ 2 := by
            norm_num [zpow_neg, div_pow, mul_pow]; ring
    exact le_of_sq_le_sq hsq_final (by positivity)
  have hshift_sum_le : ∑ _i ∈ I_star, ∑ _j ∈ J, (8 * C_shift * (r : ℝ) ^ (-15 : ℤ)) ≤
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 := by
    rw [Finset.sum_const, nsmul_eq_mul]; simp_rw [Finset.sum_const, nsmul_eq_mul]
    have h11 : (2 ^ 29 : ℝ) * C_shift ≤ (r : ℝ) ^ 11 :=
      hr_shift.le.trans (le_self_pow₀ hr_r (by norm_num))
    have h8C : 8 * C_shift * (r : ℝ) ^ (-15 : ℤ) ≤ (2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4 := by
      rw [zpow_neg (r : ℝ) 15, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 8 * C_shift * (r : ℝ) ^ 4
          = (2 : ℝ) ^ (-26 : ℤ) * ((2 ^ 29 : ℝ) * C_shift * (r : ℝ) ^ 4) := by
            norm_num [zpow_neg]; ring
        _ ≤ (2 : ℝ) ^ (-26 : ℤ) * ((r : ℝ) ^ 11 * (r : ℝ) ^ 4) := by gcongr
        _ = (2 : ℝ) ^ (-26 : ℤ) * (r : ℝ) ^ 15 := by ring
    calc (I_star.card : ℝ) * ((J.card : ℝ) * (8 * C_shift * (r : ℝ) ^ (-15 : ℤ)))
        ≤ (I_card : ℝ) * ((K : ℝ) * ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4)) := by gcongr
      _ = (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 := by ring
  have hsum_le : ∑ i ∈ I_star, ∑ j ∈ J, errTerm i j ≤
      (∑ i ∈ I_star, ∑ j ∈ J, Real.sqrt (D i j)) +
        ∑ _i ∈ I_star, ∑ _j ∈ J, (8 * C_shift * (r : ℝ) ^ (-15 : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j hj ↦ herr_le i hi j hj
  linarith [hsum_le, hsqrt_sum_le, hshift_sum_le,
    (show (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 +
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 =
      (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I_card : ℝ)) / (r : ℝ) ^ 4 by
      norm_num [zpow_neg]; ring)]

/-- Large-projection positivity inequality (Section 7.3, lines 878–934):
combining `\label{main-ramsey-statement}`, maximal averaging,
almost-periodicity, and approximate Pythagoras telescoping replaces the small projections
$\Pi^{\mathrm{sml}}_{i,j}$
in `\label{proj-ramsey-44}` by the large projections $\Pi^{\mathrm{lrg}}_{i,j}$ at a constant
factor loss. -/
theorem large_proj_positivity (C_inv : ℕ) (hC_inv : 1 ≤ C_inv) :
    ∃ C₀ ≥ 1, ∃ r₀ ≥ 3, ∀ r ≥ r₀, ∀ c : ℕ → Fin r,
      let K : ℕ := paramK C₀ r
      let t : ℕ := paramT C₀ r
      let N : ℕ := paramN0 r
      let indA : Fin r → ℤ → ℂ := fun ℓ ↦ posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
      ∃ (ℓ : Fin r) (e : ℕ → ℕ)
        (_ : ∀ u v, 1 ≤ u → u < v → v ≤ K → e u < e v)
        (_ : ∀ u, 1 ≤ u → u ≤ K → 1 ≤ e u ∧ e u ≤ t)
        (j' : ℕ) (_ : 1 ≤ j' ∧ j' + 2 ≤ K)
        (I : Finset ℕ) (_ : I ⊆ intervalIcc t) (_ : K ≤ I.card) (hIne : I.Nonempty),
        let I_star : Finset ℕ := I.erase (I.max' hIne)
        I.card - 1 = I_star.card ∧ K / 2 ≤ I_star.card ∧
        let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
        let f : ℤ → ℂ := fun n ↦ indA ℓ ((b j' : ℤ) * n)
        let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
        let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
        (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
          ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
            (iterLogAvg (mcP i) (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                proj (Q j) (scaleH C₀ r i 0) f
                  ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                    (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                      (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
                indA ℓ ((b j : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re := by
  classical
  let C₀ : ℕ := 2 ^ 54; have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; norm_num
  obtain ⟨c_max, hc_max, havg_max⟩ := avg_max
  obtain ⟨C_shift, hC_shift, hlog_shift⟩ := log_avg_shift
  obtain ⟨C_tel, hC_tel, htel_help⟩ := tel_help
  obtain ⟨r₀_ramsey, _, hramsey⟩ := main_ramsey_statement C_inv C₀ hC_inv hC₀
  let r₀ : ℕ := max (max r₀_ramsey (scaleThreshold C_inv C₀))
    (max (⌈(2 ^ 21 : ℝ) / c_max⌉₊ + 1)
      (max (⌈(2 ^ 29 : ℝ) * C_shift⌉₊ + 1) (⌈(2 ^ 55 : ℝ) * C_tel⌉₊ + 1)))
  refine ⟨C₀, hC₀, r₀, (by norm_num : 3 ≤ 100).trans ((hundred_le_scaleThreshold C_inv C₀).trans
    ((le_max_right _ _).trans (le_max_left _ _))), ?_⟩
  intro r hr c K t N indA
  have hr' := hr; dsimp [r₀] at hr'; simp only [max_le_iff] at hr'
  have hr_st : scaleThreshold C_inv C₀ ≤ r := hr'.1.2
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  obtain ⟨ℓ, e, he_mono, he_mem, j', hj', I, hI_sub, hI_card, hramsey_bd⟩ := hramsey r hr'.1.1 c
  have hK4 : 4 ≤ K := by
    dsimp [K]; rw [paramK_def]
    exact (by norm_num : 4 ≤ 1 * 100 ^ 8).trans (Nat.mul_le_mul hC₀ (Nat.pow_le_pow_left hr100 8))
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let I_star : Finset ℕ := I.erase (I.max' hIne)
  have hIstar_card : I.card - 1 = I_star.card :=
    (Finset.card_erase_of_mem (Finset.max'_mem I hIne)).symm
  have hK2_Istar : K / 2 ≤ I_star.card := by omega
  let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
  let f : ℤ → ℂ := fun n ↦ indA ℓ ((b j' : ℤ) * n)
  let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
  let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
  refine ⟨ℓ, e, he_mono, he_mem, j', hj', I, hI_sub, hI_card, hIne, hIstar_card, hK2_Istar, ?_⟩
  change (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤ _
  have hind_nn : IsNonnegOneBounded (indA ℓ) := isNonnegOneBounded_posIndicator _
  have hf_nn : IsNonnegOneBounded f := hind_nn.comp_mul (b j' : ℤ)
  have hf_bd : IsOneBounded f := hf_nn.isOneBounded
  let prodZ : ℕ → (Fin K → ℕ) → ℤ := fun j ps ↦
    ∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)
  let lam : ℕ → ℕ := fun j ↦ (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j'))
  let gFun : ℕ → (Fin K → ℕ) → ℤ → ℂ := fun j ps x ↦ indA ℓ ((b j : ℤ) * prodZ j ps * x)
  have hg_nn : ∀ j ps, IsNonnegOneBounded (gFun j ps) := fun j ps ↦
    hind_nn.comp_mul ((b j : ℤ) * prodZ j ps)
  have hproj_ramsey_44 := projSmall_ramsey_44 hC_inv hC₀ hr_st hc_max havg_max hr'.2.1 e
    he_mono he_mem hj' hI_sub hI_card hIne hf_nn gFun hg_nn hramsey_bd
  have hshift_err_per := projSmall_sub_projLarge_shift_bound hC_inv hC₀ hr_st hC_shift
    hlog_shift e he_mem j' I hI_sub hIne hf_bd gFun (fun j ps ↦ (hg_nn j ps).isOneBounded)
  have hD_tel := projDiff_sq_tel_bound hC_inv hC₀ hr_st hC_tel htel_help e he_mono he_mem j' hj'
    I hI_sub hIne hf_bd
  have hN1 : 1 ≤ N := by have := two_le_paramN0 (by omega : 1 ≤ r); omega
  have htel_sum := sum_projLarge_sub_projSmall_le C_inv C₀ r N K j' hN1 e I hIne hj' hf_bd
  let D : ℕ → ℕ → ℝ := fun i j ↦
    (logAvg (intervalIcc N) (fun n ↦
      ((‖projLarge C_inv C₀ r e j' i j f (n : ℤ) -
          projSmall C_inv C₀ r e I j' i j f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re
  let errTerm : ℕ → ℕ → ℝ := fun i j ↦
    (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
      (projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) -
        projLarge C_inv C₀ r e j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps)) *
        gFun j ps (n : ℤ)))).re
  have hI_le : I_star.card ≤ I.card := Finset.card_le_card (Finset.erase_subset _ _)
  have hJ_le : (Finset.Icc (j' + 2) K).card ≤ K := by rw [Nat.card_Icc]; omega
  have hD_sum_le : ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, D i j ≤
      ((I.card : ℝ) + (K : ℝ)) + 3 * C_tel * (r : ℝ) ^ (-15 : ℤ) * ((I.card : ℝ) * (K : ℝ)) := by
    have h1 := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hD_tel i hi j hj
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hI_r : (I_star.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_le
    have hJ_r : ((Finset.Icc (j' + 2) K).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hJ_le
    have h_const_bd : (I_star.card : ℝ) * (((Finset.Icc (j' + 2) K).card : ℝ) *
        (3 * C_tel * (r : ℝ) ^ (-15 : ℤ))) ≤
        3 * C_tel * (r : ℝ) ^ (-15 : ℤ) * ((I.card : ℝ) * (K : ℝ)) := by
      calc _ ≤ (I.card : ℝ) * ((K : ℝ) * (3 * C_tel * (r : ℝ) ^ (-15 : ℤ))) := by gcongr
        _ = 3 * C_tel * (r : ℝ) ^ (-15 : ℤ) * ((I.card : ℝ) * (K : ℝ)) := by ring
    linarith [h1, htel_sum, h_const_bd]
  have hdiff_bd := telescope_error_total_bound (by omega) (paramK_def C₀ r) hI_card hC_shift
    hC_tel (by linarith [Nat.le_ceil ((2 ^ 29 : ℝ) * C_shift),
      (by exact_mod_cast hr'.2.2.1 : (⌈(2 ^ 29 : ℝ) * C_shift⌉₊ : ℝ) + 1 ≤ r)])
    (by linarith [Nat.le_ceil ((2 ^ 55 : ℝ) * C_tel),
      (by exact_mod_cast hr'.2.2.2 : (⌈(2 ^ 55 : ℝ) * C_tel⌉₊ : ℝ) + 1 ≤ r)])
    hI_le hJ_le (fun _ _ _ _ ↦ logAvg_ofReal_re_nonneg (intervalIcc N) _ fun _ _ ↦ sq_nonneg _)
    hD_sum_le (fun i hi j hj ↦ (le_abs_self _).trans (hshift_err_per i hi j hj))
  let smlSum : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
    logAvg (intervalIcc N) (fun n ↦
      projSmall C_inv C₀ r e I j' i j f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) *
        gFun j ps (n : ℤ)))).re
  let lrgSum : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (iterLogAvg (mcP i) (fun ps ↦
    logAvg (intervalIcc N) (fun n ↦
      proj (Q j) (scaleH C₀ r i 0) f ((n : ℤ) + (lam j : ℤ) * prodZ j ps) *
        gFun j ps (n : ℤ)))).re
  change (2 : ℝ) ^ (-24 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
    smlSum at hproj_ramsey_44
  change ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, errTerm i j ≤
    (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 at hdiff_bd
  have hrew : smlSum - lrgSum = ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, errTerm i j := by
    dsimp [smlSum, lrgSum, errTerm]; simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.sub_re, ← iterLogAvg_sub]; congr 2; ext ps; rw [← logAvg_sub]
    congr 1; ext n; rw [projLarge_apply, sub_mul]
  change (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤ lrgSum
  linarith [hproj_ramsey_44, hdiff_bd, hrew,
    (show (2 : ℝ) ^ (-24 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 -
      (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 =
      (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 by norm_num [zpow_neg]; ring)]

end Papers.arxiv_2511_09365

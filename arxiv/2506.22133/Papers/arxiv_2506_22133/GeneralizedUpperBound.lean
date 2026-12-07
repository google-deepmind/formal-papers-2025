module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2506_22133.Defs
public import Papers.arxiv_2506_22133.DeltaBounds
public import Papers.arxiv_2506_22133.ScaledLindahlRounding

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Generalized Upper Bound for $(t, \alpha)$-Undominated Committees

This module combines the analytic threshold bounds from `DeltaBounds.lean` with the repeated-
sampling and iterative scaled-Lindahl rounding constructions from `ScaledLindahlRounding.lean` to
establish Theorem `thm:generalized-cond` of Song, Nguyen, and Lin, *A few good choices*
(`arXiv:2506.22133v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».exists_eps_floor_div_one_sub_eq`: right-continuity of
  $\varepsilon \mapsto \lfloor (\alpha / (1 - \varepsilon)) n \rfloor$ at $\varepsilon = 0$,
  allowing the $(t, \alpha / (1 - \varepsilon))$-undominance guarantee to tighten to
  $(t, \alpha)$-undominance for sufficiently small $\varepsilon \in (0, 1)$.
- `Papers.«arxiv-2506.22133».exists_tAlpha_undominated_generalized`: for every $t \ge 2$,
  $\alpha \in (0, 1]$, and election with $|A| \ge t$, there exists a $(t, \alpha)$-undominated
  committee of cardinality at most $\lfloor \delta(t) \cdot (t / \alpha) \rfloor$.
- `Papers.«arxiv-2506.22133».exists_tAlpha_undominated_generalized_card_eq`: exact-cardinality
  version yielding $|C| = \lfloor \delta(t) \cdot (t / \alpha) \rfloor$ whenever
  $\lfloor \delta(t) \cdot (t / \alpha) \rfloor \le |A|$.
- `Papers.«arxiv-2506.22133».theorem_generalized_condorcet`: bundled headline theorem combining
  $1 < \delta(t) \le 4.75$, $\delta(t) \to 1$ as $t \to \infty$, and universal existence of
  $(t, \alpha)$-undominated committees of size $\lfloor \delta(t) \cdot (t / \alpha) \rfloor$.

## Source correspondence

- `intro.tex:81-83` (`thm:generalized-cond`)
- `generalized.tex:405-440` (proof of `thm:generalized-cond`, combining
  `clm:algorithm-correctness` and `thm:repeated-sampling` with $\varepsilon \to 0$)
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

/-! ### Floor right-continuity and branch helpers -/

section Helpers

/-- For any $\alpha > 0$ and $n \in \mathbb{N}$, there exists $\varepsilon \in (0, 1)$ such that
$\lfloor (\alpha / (1 - \varepsilon)) n \rfloor = \lfloor \alpha n \rfloor$. -/
theorem exists_eps_floor_div_one_sub_eq {α : ℝ} (hα0 : 0 < α) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ⌊(α / (1 - ε)) * (n : ℝ)⌋ = ⌊α * (n : ℝ)⌋ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    simp
  · set x : ℝ := α * (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hx_pos : 0 < x := mul_pos hα0 hn_pos
    have hlt_succ : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hsucc_pos : 0 < (⌊x⌋ : ℝ) + 1 := hx_pos.trans hlt_succ
    set gap : ℝ := ((⌊x⌋ : ℝ) + 1) - x
    have hgap_pos : 0 < gap := sub_pos.mpr hlt_succ
    set ε : ℝ := gap / (2 * ((⌊x⌋ : ℝ) + 1))
    have hε0 : 0 < ε := div_pos hgap_pos (by positivity)
    have hε1 : ε < 1 := by
      rw [div_lt_one (by positivity)]
      dsimp [gap]
      linarith
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have h1ε_le : 1 - ε ≤ 1 := by linarith
    have hrew : (α / (1 - ε)) * (n : ℝ) = x / (1 - ε) := by
      dsimp [x]
      ring
    have hx_le : x ≤ x / (1 - ε) := by
      rw [le_div_iff₀ h1ε_pos]
      nlinarith
    have hmul_ε : ε * ((⌊x⌋ : ℝ) + 1) = gap / 2 := by
      dsimp [ε]
      field_simp [hsucc_pos.ne']
    have hx_lt : x / (1 - ε) < (⌊x⌋ : ℝ) + 1 := by
      rw [div_lt_iff₀ h1ε_pos]
      have hprod : ((⌊x⌋ : ℝ) + 1) * (1 - ε) = ((⌊x⌋ : ℝ) + 1) - gap / 2 := by
        linarith [show ((⌊x⌋ : ℝ) + 1) * (1 - ε) =
            ((⌊x⌋ : ℝ) + 1) - ε * ((⌊x⌋ : ℝ) + 1) by ring]
      dsimp [gap] at hprod
      linarith
    refine ⟨ε, hε0, hε1, ?_⟩
    rw [hrew, Int.floor_eq_iff]
    exact ⟨(Int.floor_le x).trans hx_le, hx_lt⟩

private lemma isTAlphaUndominated_of_floor_eq {V A : Type*} [Fintype V]
    {pref : V → LinearOrder A} {t : ℕ} {α ε : ℝ} {C : Finset A}
    (hfloor : ⌊(α / (1 - ε)) * (Fintype.card V : ℝ)⌋ = ⌊α * (Fintype.card V : ℝ)⌋)
    (hC : IsTAlphaUndominated pref t (α / (1 - ε)) C) :
    IsTAlphaUndominated pref t α C := by
  rw [isTAlphaUndominated_def] at hC ⊢
  rw [← hfloor]
  exact hC

private lemma initialBudget_le_f1Bound {α γ τ : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hfeas : IsS1Feasible t γ τ) :
    initialBudget α γ τ t ≤ f1Bound α t γ τ := by
  rcases isS1Feasible_iff.mp hfeas with ⟨hγ, hτ1, -, hτω⟩
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hom_pos : 0 < omega γ t := omega_pos hγ ht
  have hωτ : omega γ t * τ < 1 := by linarith
  have hden_pos : 0 < 1 - omega γ t * τ := sub_pos.mpr hωτ
  have hden_lt : 1 - omega γ t * τ < 1 := by nlinarith
  have hτ_sub_pos : 0 < τ - 1 := sub_pos.mpr hτ1
  have hγ_le : γ ≤ γ * τ / (τ - 1) := by
    rw [le_div_iff₀ hτ_sub_pos]
    nlinarith
  have hfac_nn : 0 ≤ (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) := by positivity
  have hmain : initialBudget α γ τ t ≤
      (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) := by
    rw [initialBudget_def, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hγ_le hfac_nn
  have hprod_pos : 0 < (1 - omega γ t * τ) * α := by positivity
  have hprod_le : (1 - omega γ t * τ) * α ≤ 1 := by nlinarith
  have hlog_nn : 0 ≤ Real.logb τ (1 / ((1 - omega γ t * τ) * α)) :=
    Real.logb_nonneg hτ1 ((one_le_div hprod_pos).mpr hprod_le)
  rw [f1Bound_def]
  linarith

private lemma le_floor_delta_mul {t : ℕ} {α : ℝ}
    (ht : 2 ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    t ≤ Nat.floor (delta t * ((t : ℝ) / α)) := by
  have hδ : 1 < delta t := one_lt_delta ht
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hdiv : (t : ℝ) ≤ (t : ℝ) / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  have hmul : (t : ℝ) ≤ delta t * ((t : ℝ) / α) :=
    hdiv.trans (le_mul_of_one_le_left (ht_nn.trans hdiv) hδ.le)
  exact Nat.le_floor hmul

private lemma exists_tAlpha_undominated_of_s1_le {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {t : ℕ} {α ε : ℝ}
    (ht : 2 ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hltA : Nat.floor (delta t * ((t : ℝ) / α)) < Fintype.card A)
    (hs : s1 α t ≤ s2 α t)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfloor : ⌊(α / (1 - ε)) * (Fintype.card V : ℝ)⌋ = ⌊α * (Fintype.card V : ℝ)⌋) :
    ∃ C : Finset A,
      C.card ≤ Nat.floor (delta t * ((t : ℝ) / α)) ∧
      IsTAlphaUndominated pref t α C := by
  have hs1_le : s1 α t ≤ delta t * ((t : ℝ) / α) := by
    have hmin := min_s1_s2_le_delta_mul hα0 hα1 ht
    rwa [min_eq_left hs] at hmin
  have hfloor_le : Nat.floor (s1 α t) ≤ Nat.floor (delta t * ((t : ℝ) / α)) :=
    Nat.floor_mono hs1_le
  obtain ⟨γ, τ, hfeas, hf1_lt⟩ := exists_s1_feasible_lt_floor_add_one hα0 hα1 ht
  have hB0_le_f1 : initialBudget α γ τ t ≤ f1Bound α t γ τ :=
    initialBudget_le_f1Bound hα0 hα1 ht hfeas
  have hfloor_succ_le : (Nat.floor (s1 α t) : ℝ) + 1 ≤ (Fintype.card A : ℝ) := by
    have hnat : Nat.floor (s1 α t) + 1 ≤ Fintype.card A :=
      Nat.succ_le_of_lt (lt_of_le_of_lt hfloor_le hltA)
    exact_mod_cast hnat
  have hBA : initialBudget α γ τ t ≤ (Fintype.card A : ℝ) :=
    hB0_le_f1.trans (hf1_lt.le.trans hfloor_succ_le)
  rcases isS1Feasible_iff.mp hfeas with ⟨hγ, hτ1, hτ2, hτω⟩
  have hωτ : omega γ t * τ < 1 := by linarith
  obtain ⟨C, hund_eps, hcard_le⟩ :=
    exists_tAlpha_undominated_of_iterative pref hα0 hα1 ht hγ hτ1 hτ2 hωτ hε0 hε1 hBA
  rw [← f1Bound_def] at hcard_le
  have hcard_lt_real : (C.card : ℝ) < ((Nat.floor (s1 α t) + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt hcard_le hf1_lt
  have hcard_le_floor : C.card ≤ Nat.floor (s1 α t) :=
    Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcard_lt_real)
  exact ⟨C, hcard_le_floor.trans hfloor_le, isTAlphaUndominated_of_floor_eq hfloor hund_eps⟩

private lemma exists_tAlpha_undominated_of_s2_lt {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {t : ℕ} {α ε : ℝ}
    (ht : 2 ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hltA : Nat.floor (delta t * ((t : ℝ) / α)) < Fintype.card A)
    (hs : s2 α t < s1 α t)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfloor : ⌊(α / (1 - ε)) * (Fintype.card V : ℝ)⌋ = ⌊α * (Fintype.card V : ℝ)⌋) :
    ∃ C : Finset A,
      C.card ≤ Nat.floor (delta t * ((t : ℝ) / α)) ∧
      IsTAlphaUndominated pref t α C := by
  have hs2_le : s2 α t ≤ delta t * ((t : ℝ) / α) := by
    have hmin := min_s1_s2_le_delta_mul hα0 hα1 ht
    rwa [min_eq_right hs.le] at hmin
  obtain ⟨γ, B, hfeas, hB_eq⟩ := exists_s2_feasible_eq hα0 ht
  have hB_le_floor : B ≤ Nat.floor (delta t * ((t : ℝ) / α)) :=
    Nat.le_floor (hB_eq.le.trans hs2_le)
  have hBA : B ≤ Fintype.card A := hB_le_floor.trans hltA.le
  rcases isS2Feasible_iff.mp hfeas with ⟨hγ, hB_ge, hcond⟩
  obtain ⟨C, hCB, hund_eps⟩ :=
    exists_tAlpha_undominated_of_repeated_sampling pref ht hε0 hε1 hγ hB_ge hBA hcond
  exact ⟨C, hCB.trans hB_le_floor, isTAlphaUndominated_of_floor_eq hfloor hund_eps⟩

end Helpers

/-! ### Generalized upper bound theorems -/

section MainTheorems

/-- For every integer $t \ge 2$, $\alpha \in (0, 1]$, and finite election with $|A| \ge t$, there
exists a $(t, \alpha)$-undominated committee of size at most
$\lfloor \delta(t) \cdot (t / \alpha) \rfloor$. -/
theorem exists_tAlpha_undominated_generalized {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {t : ℕ} {α : ℝ}
    (ht : 2 ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1) (htA : t ≤ Fintype.card A) :
    ∃ C : Finset A,
      C.card ≤ Nat.floor (delta t * ((t : ℝ) / α)) ∧
      IsTAlphaUndominated pref t α C := by
  by_cases hcard : Fintype.card A ≤ Nat.floor (delta t * ((t : ℝ) / α))
  · refine ⟨Finset.univ, by simpa only [Finset.card_univ] using hcard, ?_⟩
    rw [isTAlphaUndominated_def, Finset.card_univ]
    exact ⟨htA, fun a ha ↦ False.elim (ha (Finset.mem_univ a))⟩
  · have hltA : Nat.floor (delta t * ((t : ℝ) / α)) < Fintype.card A :=
      Nat.lt_of_not_ge hcard
    obtain ⟨ε, hε0, hε1, hfloor⟩ := exists_eps_floor_div_one_sub_eq hα0 (Fintype.card V)
    by_cases hs : s1 α t ≤ s2 α t
    · exact exists_tAlpha_undominated_of_s1_le pref ht hα0 hα1 hltA hs hε0 hε1 hfloor
    · exact exists_tAlpha_undominated_of_s2_lt pref ht hα0 hα1 hltA
        (lt_of_not_ge hs) hε0 hε1 hfloor

/-- Exact-cardinality version of `exists_tAlpha_undominated_generalized`: whenever
$\lfloor \delta(t) \cdot (t / \alpha) \rfloor \le |A|$, there exists a $(t, \alpha)$-undominated
committee of exact size $\lfloor \delta(t) \cdot (t / \alpha) \rfloor$. -/
theorem exists_tAlpha_undominated_generalized_card_eq {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {t : ℕ} {α : ℝ}
    (ht : 2 ≤ t) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hkA : Nat.floor (delta t * ((t : ℝ) / α)) ≤ Fintype.card A) :
    ∃ C : Finset A,
      C.card = Nat.floor (delta t * ((t : ℝ) / α)) ∧
      IsTAlphaUndominated pref t α C := by
  have htA : t ≤ Fintype.card A := (le_floor_delta_mul ht hα0 hα1).trans hkA
  obtain ⟨C₀, hcard, hund⟩ := exists_tAlpha_undominated_generalized pref ht hα0 hα1 htA
  obtain ⟨C, hsub, hC_card⟩ := exists_superset_card_eq hcard hkA
  exact ⟨C, hC_card, hund.mono hsub⟩

/-- Universal existence and asymptotic sharpness of the committee-size bound for
$(t, \alpha)$-undominated sets: there exists a universal function $\delta : \mathbb{N} \to
\mathbb{R}$ satisfying $1 < \delta(t) \le 4.75$ for all $t \ge 2$ and $\delta(t) \to 1$ as
$t \to \infty$, such that for every finite election and $\alpha \in (0, 1]$, a
$(t, \alpha)$-undominated committee of size at most
$\lfloor \delta(t) \cdot (t / \alpha) \rfloor$ exists (whenever $|A| \ge t$), and of exact size
$\lfloor \delta(t) \cdot (t / \alpha) \rfloor$ whenever
$\lfloor \delta(t) \cdot (t / \alpha) \rfloor \le |A|$. -/
theorem theorem_generalized_condorcet.{u, v} :
    ∃ δ : ℕ → ℝ,
      (∀ t : ℕ, 2 ≤ t → 1 < δ t ∧ δ t ≤ 4.75) ∧
      Filter.Tendsto δ Filter.atTop (nhds 1) ∧
      (∀ (V : Type u) (A : Type v) [Fintype V] [Fintype A]
          (pref : V → LinearOrder A) (t : ℕ) (α : ℝ),
        2 ≤ t → 0 < α → α ≤ 1 → t ≤ Fintype.card A →
          ∃ C : Finset A,
            C.card ≤ Nat.floor (δ t * ((t : ℝ) / α)) ∧
            IsTAlphaUndominated pref t α C) ∧
      (∀ (V : Type u) (A : Type v) [Fintype V] [Fintype A]
          (pref : V → LinearOrder A) (t : ℕ) (α : ℝ),
        2 ≤ t → 0 < α → α ≤ 1 → Nat.floor (δ t * ((t : ℝ) / α)) ≤ Fintype.card A →
          ∃ C : Finset A,
            C.card = Nat.floor (δ t * ((t : ℝ) / α)) ∧
            IsTAlphaUndominated pref t α C) := by
  refine ⟨delta, fun t ht ↦ ⟨one_lt_delta ht, delta_le_475 ht⟩, tendsto_delta_one, ?_, ?_⟩
  · intro V A _ _ pref t α ht hα0 hα1 htA
    exact exists_tAlpha_undominated_generalized pref ht hα0 hα1 htA
  · intro V A _ _ pref t α ht hα0 hα1 hkA
    exact exists_tAlpha_undominated_generalized_card_eq pref ht hα0 hα1 hkA

end MainTheorems

end Papers.arxiv_2506_22133

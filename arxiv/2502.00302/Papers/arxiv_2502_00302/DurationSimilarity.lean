module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Aaron Sandel, David Wipf, Mihai
   Cucuringu, John Mitani, Gesine Reinert, "Learning to Fuse Temporal Proximity Networks: A Case
   Study in Chimpanzee Social Interactions", arXiv:2502.00302 (v3),
   https://arxiv.org/abs/2502.00302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Duration Similarity and Longest Consecutive Successes

This module formalizes the deterministic and probabilistic theory of duration similarity for
sequences of independent Bernoulli trials with time-varying success probabilities, under standard
Lean axioms.

## Main declarations

* `trailingRunSeq`, `longestRunSeq`, `le_longestRunSeq_iff`: deterministic trailing and longest
  consecutive `1`s in `[0, t)` and characterization via contiguous blocks `[a, a + L) ⊆ [0, t)`.
* `longestRun`, `longestRun_le`, `indepFun_longestRun_finset`, `indepFun_longestRun_eval`: the
  random variable `D_t ∈ {0, ..., t}` and its independence from future trials `B_s` (`s ≥ t`).
* `longestRun_prob_eq_zero_of_lt`, `longestRun_prob_self`, `longestRun_prob_zero`,
  `longestRun_prob_sub_one`, `longestRun_prob_one`, `longestRun_prob_recurrence`, and
  `sum_longestRun_prob_eq_one`: boundary equations, recurrences, and total probability `1`.
* `durationSimilarity_nonvacuity_example`: explicit four-trial product-Bernoulli verification.

## Source correspondence

* Duration similarity (`D_t`) and `p`-value recurrence: Section 6.1 and Appendix B.2 of
  `main_arxiv.tex`.
* Independence of `D_t` from future trials: `\label{prop:independence_M_B}`.
* Exact boundary probabilities and recurrence for `ℙ(D_t = L)`:
  `\label{thm:longest_consecutive_successes_distribution}`.
-/

@[expose] public section

namespace Papers.arxiv_2502_00302

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal ProbabilityTheory unitInterval

/-! ### Deterministic Longest Consecutive Successes -/

/-- The length of the trailing run of consecutive `1`s immediately preceding index `t` in a
sequence `x : ℕ → ℕ`. -/
def trailingRunSeq (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if x t = 1 then trailingRunSeq x t + 1 else 0

/-- The maximum length of a contiguous run of `1`s within the first `t` entries
`x 0, ..., x (t - 1)` of a sequence `x : ℕ → ℕ`. -/
def longestRunSeq (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => max (longestRunSeq x t) (trailingRunSeq x (t + 1))

@[simp]
theorem trailingRunSeq_zero (x : ℕ → ℕ) : trailingRunSeq x 0 = 0 := rfl

@[simp]
theorem trailingRunSeq_succ (x : ℕ → ℕ) (t : ℕ) :
    trailingRunSeq x (t + 1) = if x t = 1 then trailingRunSeq x t + 1 else 0 := rfl

@[simp]
theorem longestRunSeq_zero (x : ℕ → ℕ) : longestRunSeq x 0 = 0 := rfl

@[simp]
theorem longestRunSeq_succ (x : ℕ → ℕ) (t : ℕ) :
    longestRunSeq x (t + 1) = max (longestRunSeq x t) (trailingRunSeq x (t + 1)) := rfl

/-- The trailing run of `1`s before time `t` cannot exceed `t`. -/
theorem trailingRunSeq_le (x : ℕ → ℕ) (t : ℕ) : trailingRunSeq x t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih => simp only [trailingRunSeq_succ]; split_ifs <;> omega

/-- The longest consecutive run of `1`s in the first `t` steps cannot exceed `t`. -/
theorem longestRunSeq_le (x : ℕ → ℕ) (t : ℕ) : longestRunSeq x t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih => exact max_le (Nat.le_succ_of_le ih) (trailingRunSeq_le x (t + 1))

private theorem trailingRunSeq_congr {x y : ℕ → ℕ} {t : ℕ} (h : ∀ s < t, x s = y s) :
    trailingRunSeq x t = trailingRunSeq y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trailingRunSeq_succ]
    rw [h t (Nat.lt_succ_self t), ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))]

/-- `longestRunSeq x t` depends only on the values `x s` for `s < t`. -/
theorem longestRunSeq_congr {x y : ℕ → ℕ} {t : ℕ} (h : ∀ s < t, x s = y s) :
    longestRunSeq x t = longestRunSeq y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [longestRunSeq_succ]
    rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), trailingRunSeq_congr h]

private theorem le_trailingRunSeq_iff {x : ℕ → ℕ} {t L : ℕ} :
    L ≤ trailingRunSeq x t ↔ L ≤ t ∧ ∀ s ∈ Finset.Ico (t - L) t, x s = 1 := by
  induction t generalizing L with
  | zero => cases L <;> simp
  | succ t ih =>
    cases L with
    | zero => simp
    | succ L =>
      simp only [trailingRunSeq_succ]
      split_ifs with hxt
      · rw [Nat.succ_le_succ_iff, ih]
        refine ⟨fun ⟨hLt, hrun⟩ ↦ ⟨Nat.succ_le_succ hLt, fun s hs ↦ ?_⟩,
          fun ⟨hLt, hrun⟩ ↦ ⟨Nat.le_of_succ_le_succ hLt, fun s hs ↦ ?_⟩⟩
        · simp only [Finset.mem_Ico, Nat.succ_sub_succ_eq_sub] at hs
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs.2) with rfl | hst
          · exact hxt
          · exact hrun s (Finset.mem_Ico.mpr ⟨hs.1, hst⟩)
        · simp only [Finset.mem_Ico] at hs
          exact hrun s (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_lt hs.2⟩)
      · refine ⟨fun h ↦ by omega, fun ⟨hLt, hrun⟩ ↦ ?_⟩
        exact absurd (hrun t (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self t⟩)) hxt

/-- For `1 ≤ L`, `longestRunSeq x t` is at least `L` if and only if `[0, t)` contains a
contiguous block `[a, a + L)` on which `x` takes the value `1`. -/
theorem le_longestRunSeq_iff {x : ℕ → ℕ} {t L : ℕ} (hL : 1 ≤ L) :
    L ≤ longestRunSeq x t ↔ ∃ a, a + L ≤ t ∧ ∀ s ∈ Finset.Ico a (a + L), x s = 1 := by
  induction t with
  | zero => simp only [longestRunSeq_zero]; omega
  | succ t ih =>
    simp only [longestRunSeq_succ, le_max_iff, ih, le_trailingRunSeq_iff]
    constructor
    · rintro (⟨a, hat, hrun⟩ | ⟨hLt, hrun⟩)
      · exact ⟨a, Nat.le_succ_of_le hat, hrun⟩
      · refine ⟨t + 1 - L, by omega, fun s hs ↦ ?_⟩
        rw [Nat.sub_add_cancel hLt] at hs; exact hrun s hs
    · rintro ⟨a, hat, hrun⟩
      rcases Nat.eq_or_lt_of_le hat with hEq | hLt
      · exact Or.inr ⟨by omega, fun s hs ↦ hrun s (by simp only [Finset.mem_Ico] at hs ⊢; omega)⟩
      · exact Or.inl ⟨a, Nat.lt_succ_iff.mp hLt, hrun⟩

/-- `longestRunSeq x t = t` (for `1 ≤ t`) if and only if every entry in `[0, t)` equals `1`. -/
theorem longestRunSeq_eq_self_iff {x : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) :
    longestRunSeq x t = t ↔ ∀ s < t, x s = 1 := by
  rw [Nat.le_antisymm_iff, and_iff_right (longestRunSeq_le x t), le_longestRunSeq_iff ht]
  constructor
  · rintro ⟨a, hat, hrun⟩ s hs
    have ha : a = 0 := by omega
    subst ha; exact hrun s (Finset.mem_Ico.mpr ⟨Nat.zero_le s, by omega⟩)
  · exact fun h ↦ ⟨0, by omega, fun s hs ↦ h s (by have := (Finset.mem_Ico.mp hs).2; omega)⟩

/-- On a `{0, 1}`-valued prefix, `longestRunSeq x t = 0` if and only if every entry in `[0, t)`
equals `0`. -/
theorem longestRunSeq_eq_zero_iff {x : ℕ → ℕ} {t : ℕ}
    (hx : ∀ s < t, x s ∈ ({0, 1} : Set ℕ)) :
    longestRunSeq x t = 0 ↔ ∀ s < t, x s = 0 := by
  have h0 : longestRunSeq x t = 0 ↔ ¬ 1 ≤ longestRunSeq x t := by omega
  rw [h0, le_longestRunSeq_iff le_rfl]; push Not
  constructor
  · intro h s hst
    obtain ⟨k, hk, hxk⟩ := h s (by omega)
    have hks : k = s := by simp only [Finset.mem_Ico] at hk; omega
    subst hks
    rcases hx k hst with h0' | h1'
    · exact h0'
    · exact absurd h1' hxk
  · intro h a hat
    refine ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have := h a (by omega); omega

/-- On a `{0, 1}`-valued prefix of length `t ≥ 2`, `longestRunSeq x t = t - 1` if and only if
the prefix has a single `0` at either the last index `t - 1` or the first index `0`. -/
theorem longestRunSeq_eq_sub_one_iff {x : ℕ → ℕ} {t : ℕ} (ht : 2 ≤ t)
    (hx : ∀ s < t, x s ∈ ({0, 1} : Set ℕ)) :
    longestRunSeq x t = t - 1 ↔
      ((∀ s < t - 1, x s = 1) ∧ x (t - 1) = 0) ∨
        (x 0 = 0 ∧ ∀ s ∈ Finset.Ico 1 t, x s = 1) := by
  have hle := longestRunSeq_le x t
  have hself := longestRunSeq_eq_self_iff (x := x) (by omega : 1 ≤ t)
  have heq : longestRunSeq x t = t - 1 ↔
      t - 1 ≤ longestRunSeq x t ∧ ¬ ∀ s < t, x s = 1 := by rw [← hself]; omega
  rw [heq, le_longestRunSeq_iff (by omega)]
  constructor
  · rintro ⟨⟨a, hat, hrun⟩, hnot⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · left
      have h1 : ∀ s < t - 1, x s = 1 :=
        fun s hs ↦ hrun s (Finset.mem_Ico.mpr ⟨Nat.zero_le s, by omega⟩)
      refine ⟨h1, ?_⟩
      rcases hx (t - 1) (by omega) with h0 | h1'
      · exact h0
      · exact absurd (fun s hs ↦ if hst : s = t - 1 then hst ▸ h1' else h1 s (by omega)) hnot
    · right
      have h1 : ∀ s ∈ Finset.Ico 1 t, x s = 1 :=
        fun s hs ↦ hrun s (by simp only [Finset.mem_Ico] at hs ⊢; omega)
      refine ⟨?_, h1⟩
      rcases hx 0 (by omega) with h0 | h1'
      · exact h0
      · exact absurd (fun s hs ↦ if hs0 : s = 0 then hs0 ▸ h1'
          else h1 s (Finset.mem_Ico.mpr ⟨by omega, hs⟩)) hnot
  · rintro (⟨hrun, hlast⟩ | ⟨hfirst, hrun⟩)
    · exact ⟨⟨0, by omega, fun s hs ↦ hrun s (by simp only [Finset.mem_Ico] at hs; omega)⟩,
        fun hall ↦ by have := hall (t - 1) (by omega); omega⟩
    · exact ⟨⟨1, by omega, fun s hs ↦ hrun s (by simp only [Finset.mem_Ico] at hs ⊢; omega)⟩,
        fun hall ↦ by have := hall 0 (by omega); omega⟩

/-- If the last entry `x (t - 1)` is `0`, then `longestRunSeq x t = longestRunSeq x (t - 1)`. -/
theorem longestRunSeq_eq_of_eq_zero {x : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) (hx : x (t - 1) = 0) :
    longestRunSeq x t = longestRunSeq x (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_sub_one] at hx ⊢
  simp [longestRunSeq_succ, trailingRunSeq_succ, hx]

/-- If `x (t - L - 1) = 0` and the last `L` entries `x (t - L), ..., x (t - 1)` all equal `1`,
then `longestRunSeq x t = max (longestRunSeq x (t - L - 1)) L`. -/
theorem longestRunSeq_eq_of_last_zero {x : ℕ → ℕ} {t L : ℕ} (ht : L + 1 ≤ t)
    (hx0 : x (t - L - 1) = 0) (hx1 : ∀ s ∈ Finset.Ico (t - L) t, x s = 1) :
    longestRunSeq x t = max (longestRunSeq x (t - L - 1)) L := by
  have htr : ∀ k ≤ L, trailingRunSeq x (t - L + k) = k := by
    intro k hk
    induction k with
    | zero =>
      have hm : t - L = (t - L - 1) + 1 := by omega
      rw [Nat.add_zero, hm, trailingRunSeq_succ, hx0]; simp
    | succ k ih =>
      have hm : t - L + (k + 1) = (t - L + k) + 1 := by omega
      rw [hm, trailingRunSeq_succ, ih (by omega),
        hx1 (t - L + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]; simp
  have hlr : ∀ k ≤ L, longestRunSeq x (t - L + k) = max (longestRunSeq x (t - L - 1)) k := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.add_zero]
      have htr0 : trailingRunSeq x (t - L) = 0 := by simpa using htr 0 (Nat.zero_le L)
      have hm : t - L = (t - L - 1) + 1 := by omega
      conv_lhs => rw [hm, longestRunSeq_succ, ← hm, htr0]
    | succ k ih =>
      have hm : t - L + (k + 1) = (t - L + k) + 1 := by omega
      rw [hm, longestRunSeq_succ, ih (by omega), ← hm, htr (k + 1) hk]; omega
  have hsub : t - L + L = t := by omega
  simpa [hsub] using hlr L le_rfl

private theorem exists_last_zero_of_longestRunSeq_eq {x : ℕ → ℕ} {t L : ℕ}
    (ht : L + 2 ≤ t) (hx : ∀ s < t, x s ∈ ({0, 1} : Set ℕ))
    (hrun : longestRunSeq x t = L) :
    ∃ s ∈ Finset.Ico (t - L) (t + 1), x (s - 1) = 0 ∧ ∀ k ∈ Finset.Ico s t, x k = 1 := by
  by_contra hnone; push Not at hnone
  have hall : ∀ d ≤ L + 1, ∀ k ∈ Finset.Ico (t - d) t, x k = 1 := by
    intro d hd
    induction d with
    | zero => intro k hk; simp only [Nat.sub_zero, Finset.mem_Ico] at hk; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h0 : x (t - d - 1) ≠ 0 := by
        intro h0'
        obtain ⟨k, hk, hxk⟩ := hnone (t - d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0'
        exact absurd (h1 k hk) hxk
      have h1' : x (t - d - 1) = 1 := by
        rcases hx (t - d - 1) (by omega) with h | h
        · exact absurd h h0
        · exact h
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rcases Nat.eq_or_lt_of_le hk.1 with hEq | hLt
      · have : k = t - d - 1 := by omega
        subst this; exact h1'
      · exact h1 k (Finset.mem_Ico.mpr ⟨by omega, hk.2⟩)
  have hge : L + 1 ≤ longestRunSeq x t := by
    rw [le_longestRunSeq_iff (by omega)]
    exact ⟨t - (L + 1), by omega, fun k hk ↦
      hall (L + 1) le_rfl k (by simp only [Finset.mem_Ico] at hk ⊢; omega)⟩
  omega

private theorem longestRunSeq_eq_iff_decomp {x : ℕ → ℕ} {t L : ℕ}
    (ht : L + 2 ≤ t) (hx : ∀ s < t, x s ∈ ({0, 1} : Set ℕ)) :
    longestRunSeq x t = L ↔
      (longestRunSeq x (t - L - 1) ≤ L ∧ x (t - L - 1) = 0 ∧
        ∀ k ∈ Finset.Ico (t - L) t, x k = 1) ∨
      (∃ s ∈ Finset.Ico (t - L + 1) t,
        x (s - 1) = 0 ∧ (∀ k ∈ Finset.Ico s t, x k = 1) ∧ longestRunSeq x (s - 1) = L) ∨
      (x (t - 1) = 0 ∧ longestRunSeq x (t - 1) = L) := by
  constructor
  · intro hrun
    obtain ⟨s, hs, hs0, hs1⟩ := exists_last_zero_of_longestRunSeq_eq ht hx hrun
    simp only [Finset.mem_Ico] at hs
    rcases Nat.eq_or_lt_of_le hs.1 with rfl | hgt
    · have hmax := longestRunSeq_eq_of_last_zero (by omega) hs0 hs1
      exact Or.inl ⟨by omega, hs0, hs1⟩
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs.2) with rfl | hlt
      · have heq := longestRunSeq_eq_of_eq_zero (by omega) hs0
        exact Or.inr (Or.inr ⟨hs0, by omega⟩)
      · refine Or.inr (Or.inl ⟨s, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hs0, hs1, ?_⟩)
        have hsub1 : t - (t - s) - 1 = s - 1 := by omega
        have hsub0 : t - (t - s) = s := by omega
        have hts : t - s + 1 ≤ t := by omega
        have hmax := longestRunSeq_eq_of_last_zero (x := x) (t := t) (L := t - s) hts
          (by rwa [hsub1]) (by rwa [hsub0])
        rw [hsub1] at hmax; omega
  · rintro (⟨hle, hx0, hx1⟩ | ⟨s, hs, hx0, hx1, hrun⟩ | ⟨hx0, hrun⟩)
    · rw [longestRunSeq_eq_of_last_zero (by omega) hx0 hx1]; omega
    · simp only [Finset.mem_Ico] at hs
      have hsub1 : t - (t - s) - 1 = s - 1 := by omega
      have hsub0 : t - (t - s) = s := by omega
      rw [longestRunSeq_eq_of_last_zero (L := t - s) (by omega) (by rwa [hsub1]) (by rwa [hsub0]),
        hsub1, hrun]; omega
    · rw [longestRunSeq_eq_of_eq_zero (by omega) hx0, hrun]

/-! ### Longest Consecutive Successes Random Variable and Independence -/

/-- The longest consecutive run of successes `D_t` within the first `t` trials of a sequence
`B : Fin T → Ω → ℕ` (with `0`-based trial indices `0, ..., t - 1`). -/
def longestRun {T : ℕ} {Ω : Type*} (B : Fin T → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ :=
  longestRunSeq (fun s ↦ if h : s < T then B ⟨s, h⟩ ω else 0) t

/-- `longestRun B t ω` always lies in `{0, ..., t}`. -/
theorem longestRun_le {T : ℕ} {Ω : Type*} (B : Fin T → Ω → ℕ) (t : ℕ) (ω : Ω) :
    longestRun B t ω ≤ t :=
  longestRunSeq_le _ t

private def prefixIdx (T t : ℕ) : Finset (Fin T) :=
  Finset.univ.filter (fun i : Fin T ↦ (i : ℕ) < t)

private def longestRunOfPrefix {T t : ℕ} (v : prefixIdx T t → ℕ) : ℕ :=
  longestRunSeq
    (fun s ↦
      if h : s < t then
        if hT : s < T then v ⟨⟨s, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
      else 0)
    t

private lemma longestRun_eq_comp_prefix {T : ℕ} {Ω : Type*} (B : Fin T → Ω → ℕ) (t : ℕ) :
    longestRun B t = longestRunOfPrefix ∘ (fun ω (i : prefixIdx T t) ↦ B i ω) := by
  ext ω
  simp only [longestRun, longestRunOfPrefix, Function.comp_apply]
  exact longestRunSeq_congr fun s hs ↦ by simp [hs]

private lemma measurable_longestRunOfPrefix (T t : ℕ) : Measurable (@longestRunOfPrefix T t) :=
  measurable_of_countable _

/-- `longestRun B t` is independent of the tuple of future trials `(B k)_{k ∈ S}` whenever every
`k ∈ S` satisfies `t ≤ (k : ℕ)`. -/
theorem indepFun_longestRun_finset {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ}
    (hindep : iIndepFun B P) (hB : ∀ i, AEMeasurable (B i) P)
    (t : ℕ) (S : Finset (Fin T)) (hS : ∀ k ∈ S, t ≤ (k : ℕ)) :
    IndepFun (longestRun B t) (fun ω (k : S) ↦ B k ω) P := by
  have hdisj : Disjoint (prefixIdx T t) S := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    Nat.not_le_of_lt (Finset.mem_filter.mp hk1).2 (hS k hk2)
  rw [longestRun_eq_comp_prefix]
  simpa [Function.comp_def] using
    (hindep.indepFun_finset₀ (prefixIdx T t) S hdisj hB).comp
      (measurable_longestRunOfPrefix T t) measurable_id

/-- `longestRun B t` is independent of `B s` whenever `t ≤ (s : ℕ)` (corresponding to `s > t` in
`1`-based indexing). -/
theorem indepFun_longestRun_eval {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ}
    (hindep : iIndepFun B P) (hB : ∀ i, AEMeasurable (B i) P)
    {t : ℕ} {s : Fin T} (hts : t ≤ (s : ℕ)) :
    IndepFun (longestRun B t) (B s) P := by
  have hfin := indepFun_longestRun_finset hindep hB t {s} (by simpa using hts)
  exact hfin.comp measurable_id (measurable_pi_apply ⟨s, Finset.mem_singleton_self s⟩)

/-! ### Probability Distribution and Recurrence for `D_t` -/

private lemma bernoulli_ae_mem_zero_one {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P) :
    ∀ᵐ ω ∂P, ∀ s : Fin T, B s ω ∈ ({0, 1} : Set ℕ) := by
  rw [ae_all_iff]
  intro s
  have hm : MeasurableSet ({0, 1} : Set ℕ)ᶜ := MeasurableSet.compl (by simp)
  exact ((hB s).measure_eq hm).trans
    (bernoulliMeasure_apply_of_notMem_of_notMem (p s) hm (by simp) (by simp))

private lemma prob_eq_one {Ω : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {q : I} (hX : HasLaw X Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω = 1} = (q : ℝ) := by
  simpa using hX.measureReal_eq (measurableSet_singleton (1 : ℕ))

private lemma prob_eq_zero {Ω : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {q : I} (hX : HasLaw X Ber((1 : ℕ), 0, q) P) :
    P.real {ω | X ω = 0} = 1 - (q : ℝ) := by
  simpa using hX.measureReal_eq (measurableSet_singleton (0 : ℕ))

private lemma prob_biInter_eq_prod {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ}
    (hindep : iIndepFun B P) (S : Finset (Fin T)) (v : Fin T → ℕ) :
    P.real (⋂ s ∈ S, {ω | B s ω = v s}) = ∏ s ∈ S, P.real {ω | B s ω = v s} := by
  have := hindep.isProbabilityMeasure
  have h := hindep.measure_inter_preimage_eq_mul S (sets := fun s ↦ {v s})
    (fun s _ ↦ measurableSet_singleton (v s))
  simpa [measureReal_def, Set.preimage, ENNReal.toReal_prod] using congrArg ENNReal.toReal h

private lemma prob_inter_longestRun_eq_mul {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ}
    (hindep : iIndepFun B P) (hB : ∀ i, AEMeasurable (B i) P)
    (t : ℕ) (A : Set ℕ) (S : Finset (Fin T)) (hS : ∀ k ∈ S, t ≤ (k : ℕ)) (v : Fin T → ℕ) :
    P.real ({ω | longestRun B t ω ∈ A} ∩ ⋂ k ∈ S, {ω | B k ω = v k}) =
      P.real {ω | longestRun B t ω ∈ A} * ∏ k ∈ S, P.real {ω | B k ω = v k} := by
  have := hindep.isProbabilityMeasure
  let E₂ : Set (S → ℕ) := Set.univ.pi (fun k : S ↦ {v k})
  have hpre : (fun ω (k : S) ↦ B k ω) ⁻¹' E₂ = ⋂ k ∈ S, {ω | B k ω = v k} := by
    ext ω; simp [E₂]
  have hinter := (indepFun_longestRun_finset hindep hB t S hS).measure_inter_preimage_eq_mul
    A E₂ trivial (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _)
  rw [hpre] at hinter
  have hinterReal :
      P.real ({ω | longestRun B t ω ∈ A} ∩ ⋂ k ∈ S, {ω | B k ω = v k}) =
        P.real {ω | longestRun B t ω ∈ A} * P.real (⋂ k ∈ S, {ω | B k ω = v k}) := by
    simpa [measureReal_def, Set.preimage, ENNReal.toReal_mul] using congrArg ENNReal.toReal hinter
  rw [hinterReal, prob_biInter_eq_prod hindep S v]

private lemma measurableSet_longestRun_in {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} (hB : ∀ i, AEMeasurable (B i) P)
    (t : ℕ) (A : Set ℕ) : NullMeasurableSet {ω | longestRun B t ω ∈ A} P := by
  have hae : AEMeasurable (longestRun B t) P := by
    rw [longestRun_eq_comp_prefix]
    exact (measurable_longestRunOfPrefix T t).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hB i.1)
  exact hae.nullMeasurable trivial

private lemma prod_filter_Ico_eq_prod_attach {T a b : ℕ} (hb : b ≤ T) (f : Fin T → ℝ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin T ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b), f i) =
      ∏ k ∈ (Finset.Ico a b).attach, f ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ := by
  let g : ℕ → ℝ := fun n ↦ if h : n < T then f ⟨n, h⟩ else 0
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin T ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b), f i) =
      ∏ n ∈ Finset.Ico a b, g n := by
    refine Finset.prod_nbij (fun i ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ hij ↦ Fin.ext hij) ?_ (fun i _ ↦ by simp [g, i.2])
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_Ico, Set.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hn ⊢
    exact ⟨⟨n, by omega⟩, hn, rfl⟩
  have h2 : (∏ k ∈ (Finset.Ico a b).attach,
      f ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩) =
      ∏ k ∈ (Finset.Ico a b).attach, g k.1 :=
    Finset.prod_congr rfl fun k _ ↦ by
      have := Finset.mem_Ico.mp k.2; simp [g, show k.1 < T by omega]
  rw [h1, h2, Finset.prod_attach (Finset.Ico a b) g]

private lemma prod_filter_Ico_with_first_zero {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T) :
    P.real (⋂ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) < b),
      {ω | B s ω = if (s : ℕ) = a then 0 else 1}) =
    (1 - (p ⟨a, by omega⟩ : ℝ)) *
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ a + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b), (p s : ℝ) := by
  let S := Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) < b)
  let S' := Finset.univ.filter (fun s : Fin T ↦ a + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b)
  rw [prob_biInter_eq_prod hindep S]
  have hsplit : S = insert ⟨a, by omega⟩ S' := by
    ext s; simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hnotMem : (⟨a, by omega⟩ : Fin T) ∉ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hsplit, Finset.prod_insert hnotMem]
  simp only [↓reduceIte, prob_eq_zero (hB ⟨a, by omega⟩)]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  simp only [show (s : ℕ) ≠ a by omega, ↓reduceIte, prob_eq_one (hB s)]

/-- For `L ≥ t + 1`, the probability that `D_t = L` is `0`. -/
theorem longestRun_prob_eq_zero_of_lt {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {t L : ℕ} (hL : t + 1 ≤ L) :
    P.real {ω | longestRun B t ω = L} = 0 := by
  have hemp : {ω | longestRun B t ω = L} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := longestRun_le B t ω; omega
  simp [hemp]

/-- The probability that `D_t = t` equals `∏_{s < t} p_s`. -/
theorem longestRun_prob_self {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ T) :
    P.real {ω | longestRun B t ω = t} =
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), (p s : ℝ) := by
  let S := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)
  have hset : {ω | longestRun B t ω = t} = ⋂ s ∈ S, {ω | B s ω = 1} := by
    ext ω
    simp only [longestRun, longestRunSeq_eq_self_iff ht1, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun h s hs ↦ by simpa [s.2] using h (s : ℕ) hs,
      fun h k hk ↦ by simpa [show k < T by omega] using h ⟨k, by omega⟩ hk⟩
  rw [hset, prob_biInter_eq_prod hindep S (fun _ ↦ 1)]
  exact Finset.prod_congr rfl fun s _ ↦ prob_eq_one (hB s)

/-- The probability that `D_t = 0` equals `∏_{s < t} (1 - p_s)`. -/
theorem longestRun_prob_zero {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht : t ≤ T) :
    P.real {ω | longestRun B t ω = 0} =
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t), (1 - (p s : ℝ)) := by
  let S := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)
  have hae : {ω | longestRun B t ω = 0} =ᵐ[P] ⋂ s ∈ S, {ω | B s ω = 0} := by
    filter_upwards [bernoulli_ae_mem_zero_one hB] with ω hω
    have hx : ∀ k < t, (if h : k < T then B ⟨k, h⟩ ω else 0) ∈ ({0, 1} : Set ℕ) :=
      fun k hk ↦ by simp [show k < T by omega, hω]
    constructor
    · intro h
      simp only [longestRun, longestRunSeq_eq_zero_iff hx] at h
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, S]
      exact fun s hs ↦ by simpa [s.2] using h (s : ℕ) hs
    · intro h
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, S] at h
      simp only [longestRun, longestRunSeq_eq_zero_iff hx]
      exact fun k hk ↦ by simpa [show k < T by omega] using h ⟨k, by omega⟩ hk
  rw [measureReal_congr hae, prob_biInter_eq_prod hindep S (fun _ ↦ 0)]
  exact Finset.prod_congr rfl fun s _ ↦ prob_eq_zero (hB s)

/-- For `2 ≤ t ≤ T`,
`ℙ(D_t = t - 1) = (1 - p_{t-1}) ∏_{s < t-1} p_s + (1 - p_0) ∏_{1 ≤ s < t} p_s`. -/
theorem longestRun_prob_sub_one {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ T) :
    P.real {ω | longestRun B t ω = t - 1} =
      (1 - (p ⟨t - 1, by omega⟩ : ℝ)) *
        (∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t - 1), (p s : ℝ)) +
      (1 - (p ⟨0, by omega⟩ : ℝ)) *
        (∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < t), (p s : ℝ)) := by
  have := hindep.isProbabilityMeasure
  let S := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t)
  let E₁ := ⋂ s ∈ S, {ω | B s ω = if (s : ℕ) = t - 1 then 0 else 1}
  let E₂ := ⋂ s ∈ S, {ω | B s ω = if (s : ℕ) = 0 then 0 else 1}
  have hae : {ω | longestRun B t ω = t - 1} =ᵐ[P] E₁ ∪ E₂ := by
    filter_upwards [bernoulli_ae_mem_zero_one hB] with ω hω
    have hx : ∀ k < t, (if h : k < T then B ⟨k, h⟩ ω else 0) ∈ ({0, 1} : Set ℕ) :=
      fun k hk ↦ by simp [show k < T by omega, hω]
    simp only [longestRun, longestRunSeq_eq_sub_one_iff ht2 hx, Set.mem_union, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, E₁, E₂, S]
    constructor
    · rintro (⟨h1, h0⟩ | ⟨h0, h1⟩)
      · left; intro s hs; split_ifs with hlast
        · rw [show s = ⟨t - 1, by omega⟩ from Fin.ext hlast]
          simpa [show t - 1 < T by omega] using h0
        · simpa [s.2] using h1 (s : ℕ) (by omega)
      · right; intro s hs; split_ifs with hfirst
        · rw [show s = ⟨0, by omega⟩ from Fin.ext hfirst]
          simpa [show 0 < T by omega] using h0
        · simpa [s.2] using h1 (s : ℕ) (Finset.mem_Ico.mpr ⟨by omega, hs⟩)
    · rintro (h | h)
      · left; refine ⟨fun k hk ↦ ?_, ?_⟩
        · have := h ⟨k, by omega⟩ (by simp only; omega)
          simp only [show k ≠ t - 1 by omega, ↓reduceIte] at this
          simpa [show k < T by omega] using this
        · have := h ⟨t - 1, by omega⟩ (by simp only; omega)
          simp only [↓reduceIte] at this; simpa [show t - 1 < T by omega] using this
      · right; refine ⟨?_, fun k hk ↦ ?_⟩
        · have := h ⟨0, by omega⟩ (by simp only; omega)
          simp only [↓reduceIte] at this; simpa [show 0 < T by omega] using this
        · simp only [Finset.mem_Ico] at hk
          have := h ⟨k, by omega⟩ (by simp only; omega)
          simp only [show k ≠ 0 by omega, ↓reduceIte] at this
          simpa [show k < T by omega] using this
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    have h0a := Set.mem_iInter₂.mp h1 ⟨0, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩)
    have h0b := Set.mem_iInter₂.mp h2 ⟨0, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩)
    simp only [Set.mem_ofPred_eq, show (0 : ℕ) ≠ t - 1 by omega, ↓reduceIte] at h0a h0b; omega
  have hm₂ : NullMeasurableSet E₂ P := .biInter S.countable_toSet fun s _ ↦
    (hB s).aemeasurable.nullMeasurable (measurableSet_singleton _)
  rw [measureReal_congr hae, measureReal_union₀ hm₂ hdisj.aedisjoint]
  have hE₁ : P.real E₁ = (1 - (p ⟨t - 1, by omega⟩ : ℝ)) *
      (∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t - 1), (p s : ℝ)) := by
    have hsplit : S = insert ⟨t - 1, by omega⟩
        (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < t - 1)) := by
      ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [prob_biInter_eq_prod hindep S, hsplit, Finset.prod_insert
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
    simp only [↓reduceIte, prob_eq_zero (hB ⟨t - 1, by omega⟩)]
    congr 1; refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp [show (s : ℕ) ≠ t - 1 by omega, prob_eq_one (hB s)]
  have hE₂ : P.real E₂ = (1 - (p ⟨0, by omega⟩ : ℝ)) *
      (∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < t), (p s : ℝ)) := by
    have hS0 : S = Finset.univ.filter (fun s : Fin T ↦ 0 ≤ (s : ℕ) ∧ (s : ℕ) < t) := by
      ext s; simp [S]
    simpa only [E₂, hS0, zero_add] using prod_filter_Ico_with_first_zero hindep hB (by omega) ht
  rw [hE₁, hE₂]

private lemma measureReal_biUnion_longestRun {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin T → Ω → ℕ}
    (hB : ∀ i, AEMeasurable (B i) P) (t n : ℕ) :
    P.real (⋃ l ∈ Finset.range n, {ω | longestRun B t ω = l}) =
      ∑ l ∈ Finset.range n, P.real {ω | longestRun B t ω = l} :=
  measureReal_biUnion_finset₀
    (fun a _ b _ hab ↦ by
      dsimp only [Function.onFun]
      exact (Set.disjoint_left.mpr fun ω ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb; exact hab (ha.symm.trans hb)).aedisjoint)
    (fun l _ ↦ measurableSet_longestRun_in hB t {l})

private lemma prob_longestRun_le_eq_sum {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin T → Ω → ℕ}
    (hB : ∀ i, AEMeasurable (B i) P) (t L : ℕ) :
    P.real {ω | longestRun B t ω ≤ L} =
      ∑ l ∈ Finset.range (L + 1), P.real {ω | longestRun B t ω = l} := by
  have hunion : {ω | longestRun B t ω ≤ L} =
      ⋃ l ∈ Finset.range (L + 1), {ω | longestRun B t ω = l} := by ext ω; simp
  rw [hunion, measureReal_biUnion_longestRun hB t (L + 1)]

private lemma prob_decomp_terms {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t L : ℕ} (hL : 1 ≤ L) (ht2 : L + 2 ≤ t) (ht : t ≤ T) :
    P.real {ω | longestRun B t ω = L} =
      (∑ l ∈ Finset.range (L + 1), P.real {ω | longestRun B (t - L - 1) ω = l}) *
        (1 - (p ⟨t - L - 1, by omega⟩ : ℝ)) *
        (∏ k ∈ (Finset.Ico (t - L) t).attach,
          (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) +
      (∑ s ∈ (Finset.Ico (t - L + 1) t).attach,
        (1 - (p ⟨s.1 - 1, by have := Finset.mem_Ico.mp s.2; omega⟩ : ℝ)) *
          (∏ k ∈ (Finset.Ico s.1 t).attach,
            (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) *
          P.real {ω | longestRun B (s.1 - 1) ω = L}) +
      (1 - (p ⟨t - 1, by omega⟩ : ℝ)) * P.real {ω | longestRun B (t - 1) ω = L} := by
  have := hindep.isProbabilityMeasure
  have hBm : ∀ i, AEMeasurable (B i) P := fun i ↦ (hB i).aemeasurable
  let stepEv (s : ℕ) (A : Set ℕ) : Set Ω :=
    {ω | longestRun B (s - 1) ω ∈ A} ∩
      ⋂ k ∈ Finset.univ.filter (fun k : Fin T ↦ s - 1 ≤ (k : ℕ) ∧ (k : ℕ) < t),
        {ω | B k ω = if (k : ℕ) = s - 1 then 0 else 1}
  let E₁ := stepEv (t - L) (Set.Iic L)
  let E₂ := ⋃ s ∈ Finset.Ico (t - L + 1) t, stepEv s {L}
  let E₃ := stepEv t {L}
  have hae : {ω | longestRun B t ω = L} =ᵐ[P] E₁ ∪ E₂ ∪ E₃ := by
    filter_upwards [bernoulli_ae_mem_zero_one hB] with ω hω
    have hx : ∀ k < t, (if h : k < T then B ⟨k, h⟩ ω else 0) ∈ ({0, 1} : Set ℕ) :=
      fun k hk ↦ by simp [show k < T by omega, hω]
    have hstep (s : ℕ) (hs : s ∈ Finset.Ico (t - L) (t + 1)) :
        (∀ k : Fin T, s - 1 ≤ (k : ℕ) ∧ (k : ℕ) < t →
          B k ω = if (k : ℕ) = s - 1 then 0 else 1) ↔
        ((if h : s - 1 < T then B ⟨s - 1, h⟩ ω else 0) = 0 ∧
          ∀ k ∈ Finset.Ico s t, (if h : k < T then B ⟨k, h⟩ ω else 0) = 1) := by
      simp only [Finset.mem_Ico] at hs ⊢
      constructor
      · intro h; refine ⟨?_, fun k hk ↦ ?_⟩
        · have := h ⟨s - 1, by omega⟩ ⟨by simp only; omega, by simp only; omega⟩
          simp only [↓reduceIte] at this; simpa [show s - 1 < T by omega] using this
        · have := h ⟨k, by omega⟩ ⟨by simp only; omega, by simp only; omega⟩
          simp only [show k ≠ s - 1 by omega, ↓reduceIte] at this
          simpa [show k < T by omega] using this
      · rintro ⟨h0, h1⟩ k ⟨hk1, hk2⟩; split_ifs with heq
        · rw [show k = ⟨s - 1, by omega⟩ from Fin.ext heq]
          simpa [show s - 1 < T by omega] using h0
        · simpa [k.2] using h1 (k : ℕ) ⟨by omega, hk2⟩
    simp only [longestRun, longestRunSeq_eq_iff_decomp ht2 hx, Set.mem_union, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finset.mem_filter, Finset.mem_univ, true_and, stepEv, E₁, E₂, E₃]
    constructor
    · rintro (⟨hle, h0, h1⟩ | ⟨s, hs, h0, h1, hrun⟩ | ⟨h0, h1⟩)
      · exact Or.inl (Or.inl ⟨hle,
          (hstep (t - L) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).mpr ⟨h0, h1⟩⟩)
      · simp only [Finset.mem_Ico] at hs
        exact Or.inl (Or.inr ⟨s, Finset.mem_Ico.mpr hs, hrun,
          (hstep s (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).mpr ⟨h0, h1⟩⟩)
      · exact Or.inr ⟨h1, (hstep t (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self t⟩)).mpr
          ⟨h0, fun k hk ↦ by simp only [Finset.mem_Ico] at hk; omega⟩⟩
    · rintro ((⟨hle, hall⟩ | ⟨s, hs, hrun, hall⟩) | ⟨h1, hall⟩)
      · obtain ⟨h0, h1⟩ := (hstep (t - L) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).mp hall
        exact Or.inl ⟨hle, h0, h1⟩
      · simp only [Finset.mem_Ico] at hs
        obtain ⟨h0, h1⟩ := (hstep s (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).mp hall
        exact Or.inr (Or.inl ⟨s, Finset.mem_Ico.mpr hs, h0, h1, hrun⟩)
      · obtain ⟨h0, _⟩ := (hstep t (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self t⟩)).mp hall
        exact Or.inr (Or.inr ⟨h0, h1⟩)
  have hdisjStep {s₁ s₂ : ℕ} (hs₁ : t - L ≤ s₁) (hs₂ : s₂ ≤ t) (hlt : s₁ < s₂)
      {A₁ A₂ : Set ℕ} : Disjoint (stepEv s₁ A₁) (stepEv s₂ A₂) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      let idx : Fin T := ⟨s₂ - 1, by omega⟩
      have h1' := Set.mem_iInter₂.mp h1.2 idx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp only [idx]; omega, by simp only [idx]; omega⟩)
      have h2' := Set.mem_iInter₂.mp h2.2 idx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp only [idx]; omega, by simp only [idx]; omega⟩)
      simp only [Set.mem_ofPred_eq, idx, show s₂ - 1 ≠ s₁ - 1 by omega, ↓reduceIte] at h1' h2'
      omega
  have hmStep (s : ℕ) (A : Set ℕ) : NullMeasurableSet (stepEv s A) P :=
    (measurableSet_longestRun_in hBm (s - 1) A).inter
      (.biInter (Finset.univ.filter (fun k : Fin T ↦ s - 1 ≤ (k : ℕ) ∧ (k : ℕ) < t)).countable_toSet
        fun k _ ↦ (hB k).aemeasurable.nullMeasurable (measurableSet_singleton _))
  have hdisj12 : Disjoint E₁ E₂ := Set.disjoint_iUnion₂_right.mpr fun s hs ↦ by
    simp only [Finset.mem_Ico] at hs; exact hdisjStep le_rfl (by omega) (by omega)
  have hdisj123 : Disjoint (E₁ ∪ E₂) E₃ := Set.disjoint_union_left.mpr
    ⟨hdisjStep le_rfl le_rfl (by omega), Set.disjoint_iUnion₂_left.mpr fun s hs ↦ by
      simp only [Finset.mem_Ico] at hs; exact hdisjStep (by omega) le_rfl hs.2⟩
  have hm₂ : NullMeasurableSet E₂ P :=
    .biUnion (Finset.Ico (t - L + 1) t).countable_toSet fun s _ ↦ hmStep s {L}
  rw [measureReal_congr hae,
    measureReal_union₀ (hmStep t {L}) hdisj123.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
    measureReal_union₀ hm₂ hdisj12.aedisjoint (measure_ne_top P _) (measure_ne_top P _)]
  have hE₂ : P.real E₂ = ∑ s ∈ Finset.Ico (t - L + 1) t, P.real (stepEv s {L}) := by
    rw [measureReal_biUnion_finset₀]
    · intro s₁ hs₁ s₂ hs₂ hne
      dsimp only [Function.onFun]
      simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact (hdisjStep (by omega) (by omega) hlt).aedisjoint
      · exact (hdisjStep (by omega) (by omega) hgt).symm.aedisjoint
    · exact fun s _ ↦ hmStep s {L}
  have htermStep (s : ℕ) (hs1 : t - L ≤ s) (hs2 : s ≤ t) (A : Set ℕ) :
      P.real (stepEv s A) = P.real {ω | longestRun B (s - 1) ω ∈ A} *
        (1 - (p ⟨s - 1, by omega⟩ : ℝ)) *
        (∏ k ∈ (Finset.Ico s t).attach,
          (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) := by
    let S := Finset.univ.filter (fun k : Fin T ↦ s - 1 ≤ (k : ℕ) ∧ (k : ℕ) < t)
    have hprod0 := prod_filter_Ico_with_first_zero hindep hB (a := s - 1) (b := t) (by omega) ht
    rw [prob_inter_longestRun_eq_mul hindep hBm (s - 1) A S
      (fun k hk ↦ (Finset.mem_filter.mp hk).2.1),
      ← prob_biInter_eq_prod hindep S, hprod0,
      show s - 1 + 1 = s by omega, prod_filter_Ico_eq_prod_attach ht, mul_assoc]
  have hE₃_val : P.real E₃ =
      (1 - (p ⟨t - 1, by omega⟩ : ℝ)) * P.real {ω | longestRun B (t - 1) ω = L} := by
    rw [htermStep t (by omega) le_rfl {L},
      Finset.prod_eq_one fun k _ ↦ by have := Finset.mem_Ico.mp k.2; omega]
    simp only [Set.mem_singleton_iff, mul_one]; ring
  rw [hE₂, htermStep (t - L) le_rfl (by omega) (Set.Iic L), hE₃_val,
    ← Finset.sum_attach (Finset.Ico (t - L + 1) t)]
  simp only [Set.mem_Iic]
  rw [prob_longestRun_le_eq_sum hBm (t - L - 1) L]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs := Finset.mem_Ico.mp s.2
  rw [htermStep s.1 (by omega) (by omega) {L}]
  simp only [Set.mem_singleton_iff]; ring

/-- For `3 ≤ t ≤ T`, `ℙ(D_t = 1)` satisfies the one-run recurrence in terms of `D_{t-2}` and
`D_{t-1}`. -/
theorem longestRun_prob_one {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t : ℕ} (ht3 : 3 ≤ t) (ht : t ≤ T) :
    P.real {ω | longestRun B t ω = 1} =
      (∑ l ∈ Finset.range 2, P.real {ω | longestRun B (t - 2) ω = l}) *
        (1 - (p ⟨t - 2, by omega⟩ : ℝ)) * (p ⟨t - 1, by omega⟩ : ℝ) +
      (1 - (p ⟨t - 1, by omega⟩ : ℝ)) * P.real {ω | longestRun B (t - 1) ω = 1} := by
  have hrec := prob_decomp_terms hindep hB (L := 1) le_rfl (by omega) ht
  have hprod1 : (∏ k ∈ (Finset.Ico (t - 1) t).attach,
      (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) = (p ⟨t - 1, by omega⟩ : ℝ) :=
    Finset.prod_eq_single (s := (Finset.Ico (t - 1) t).attach)
      ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      (fun k _ hk ↦
        absurd (Subtype.ext (by have := Finset.mem_Ico.mp k.2; dsimp only; omega)) hk)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)
  have hsum0 : (∑ s ∈ (Finset.Ico (t - 1 + 1) t).attach,
      (1 - (p ⟨s.1 - 1, by have := Finset.mem_Ico.mp s.2; omega⟩ : ℝ)) *
        (∏ k ∈ (Finset.Ico s.1 t).attach,
          (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) *
        P.real {ω | longestRun B (s.1 - 1) ω = 1}) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by have := Finset.mem_Ico.mp s.2; omega
  rw [hprod1, hsum0, add_zero] at hrec
  simpa [show t - 1 - 1 = t - 2 by omega, show 1 + 1 = 2 from rfl] using hrec

/-- For `4 ≤ t ≤ T` and `2 ≤ L ≤ t - 2`, `ℙ(D_t = L)` satisfies the general three-part
recurrence. -/
theorem longestRun_prob_recurrence {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin T → Ω → ℕ} {p : Fin T → I}
    (hindep : iIndepFun B P) (hB : ∀ s : Fin T, HasLaw (B s) Ber((1 : ℕ), 0, p s) P)
    {t L : ℕ} (ht4 : 4 ≤ t) (ht : t ≤ T) (hL2 : 2 ≤ L) (hL : L ≤ t - 2) :
    P.real {ω | longestRun B t ω = L} =
      (∑ l ∈ Finset.range (L + 1), P.real {ω | longestRun B (t - L - 1) ω = l}) *
        (1 - (p ⟨t - L - 1, by omega⟩ : ℝ)) *
        (∏ k ∈ (Finset.Ico (t - L) t).attach,
          (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) +
      (∑ s ∈ (Finset.Ico (t - L + 1) t).attach,
        (1 - (p ⟨s.1 - 1, by have := Finset.mem_Ico.mp s.2; omega⟩ : ℝ)) *
          (∏ k ∈ (Finset.Ico s.1 t).attach,
            (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) *
          P.real {ω | longestRun B (s.1 - 1) ω = L}) +
      (1 - (p ⟨t - 1, by omega⟩ : ℝ)) * P.real {ω | longestRun B (t - 1) ω = L} :=
  prob_decomp_terms hindep hB (by omega) (by omega) ht

/-- The probabilities `ℙ(D_t = L)` for `L ∈ {0, ..., t}` sum to `1`. -/
theorem sum_longestRun_prob_eq_one {T : ℕ} {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin T → Ω → ℕ}
    (hB : ∀ i, AEMeasurable (B i) P) (t : ℕ) :
    ∑ L ∈ Finset.range (t + 1), P.real {ω | longestRun B t ω = L} = 1 := by
  have huniv : (Set.univ : Set Ω) =
      ⋃ L ∈ Finset.range (t + 1), {ω | longestRun B t ω = L} := by
    ext ω; simp [longestRun_le B t ω]
  rw [← measureReal_biUnion_longestRun hB t (t + 1), ← huniv, probReal_univ]

/-! ### Non-Vacuity Verification on Four Independent Bernoulli Trials -/

/-- Intended-domain verification on `Ω = Fin 4 → ℕ` under the product of four independent
Bernoulli measures with success probabilities `p = ![1/2, 1/3, 1/4, 1/5]`: the hypotheses hold
jointly and the exact `D_4` probabilities equal `1/5, 67/120, 23/120, 1/24, 1/120` (summing to
`1`). -/
theorem durationSimilarity_nonvacuity_example :
    let p : Fin 4 → I :=
      ![⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 4, by norm_num⟩, ⟨1 / 5, by norm_num⟩]
    let P : Measure (Fin 4 → ℕ) := Measure.pi (fun i : Fin 4 ↦ Ber((1 : ℕ), 0, p i))
    let B : Fin 4 → (Fin 4 → ℕ) → ℕ := fun i ω ↦ ω i
    iIndepFun B P ∧
      (∀ s : Fin 4, HasLaw (B s) Ber((1 : ℕ), 0, p s) P) ∧
      P.real {ω | longestRun B 4 ω = 0} = 1 / 5 ∧
      P.real {ω | longestRun B 4 ω = 1} = 67 / 120 ∧
      P.real {ω | longestRun B 4 ω = 2} = 23 / 120 ∧
      P.real {ω | longestRun B 4 ω = 3} = 1 / 24 ∧
      P.real {ω | longestRun B 4 ω = 4} = 1 / 120 ∧
      ∑ L ∈ Finset.range 5, P.real {ω | longestRun B 4 ω = L} = 1 := by
  intro p P B
  have hindep : iIndepFun B P := iIndepFun_pi fun i ↦ measurable_id.aemeasurable
  have hB : ∀ s : Fin 4, HasLaw (B s) Ber((1 : ℕ), 0, p s) P :=
    fun s ↦ (measurePreserving_eval (fun i : Fin 4 ↦ Ber((1 : ℕ), 0, p i)) s).hasLaw
  have hp0 : (p 0 : ℝ) = 1 / 2 := rfl
  have hp1 : (p 1 : ℝ) = 1 / 3 := rfl
  have hp2 : (p 2 : ℝ) = 1 / 4 := rfl
  have hp3 : (p 3 : ℝ) = 1 / 5 := rfl
  have hD4_0 : P.real {ω | longestRun B 4 ω = 0} = 1 / 5 := by
    rw [longestRun_prob_zero hindep hB (t := 4) le_rfl]
    simp [Fin.prod_univ_four, hp0, hp1, hp2, hp3]; norm_num
  have hD4_4 : P.real {ω | longestRun B 4 ω = 4} = 1 / 120 := by
    rw [longestRun_prob_self hindep hB (t := 4) (by omega) le_rfl]
    simp [Fin.prod_univ_four, hp0, hp1, hp2, hp3]; norm_num
  have hD4_3 : P.real {ω | longestRun B 4 ω = 3} = 1 / 24 := by
    rw [longestRun_prob_sub_one hindep hB (t := 4) (by omega) le_rfl,
      show Finset.univ.filter (fun s : Fin 4 ↦ (s : ℕ) < 3) = {0, 1, 2} by decide,
      show Finset.univ.filter (fun s : Fin 4 ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < 4) = {1, 2, 3} by decide]
    simp [hp0, hp1, hp2, hp3]; norm_num
  have hD2_0 : P.real {ω | longestRun B 2 ω = 0} = 1 / 3 := by
    rw [longestRun_prob_zero hindep hB (t := 2) (by omega),
      show Finset.univ.filter (fun s : Fin 4 ↦ (s : ℕ) < 2) = {0, 1} by decide]
    simp [hp0, hp1]; norm_num
  have hD2_1 : P.real {ω | longestRun B 2 ω = 1} = 1 / 2 := by
    rw [longestRun_prob_sub_one hindep hB (t := 2) le_rfl (by omega),
      show Finset.univ.filter (fun s : Fin 4 ↦ (s : ℕ) < 1) = {0} by decide,
      show Finset.univ.filter (fun s : Fin 4 ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < 2) = {1} by decide]
    simp [hp0, hp1]; norm_num
  have hD2_2 : P.real {ω | longestRun B 2 ω = 2} = 1 / 6 := by
    rw [longestRun_prob_self hindep hB (t := 2) (by omega) (by omega),
      show Finset.univ.filter (fun s : Fin 4 ↦ (s : ℕ) < 2) = {0, 1} by decide]
    simp [hp0, hp1]; norm_num
  have hD3_2 : P.real {ω | longestRun B 3 ω = 2} = 1 / 6 := by
    rw [longestRun_prob_sub_one hindep hB (t := 3) (by omega) (by omega),
      show Finset.univ.filter (fun s : Fin 4 ↦ (s : ℕ) < 2) = {0, 1} by decide,
      show Finset.univ.filter (fun s : Fin 4 ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) < 3) = {1, 2} by decide]
    simp [hp0, hp1, hp2]; norm_num
  have hD3_1 : P.real {ω | longestRun B 3 ω = 1} = 13 / 24 := by
    rw [longestRun_prob_one hindep hB (t := 3) le_rfl (by omega),
      sum_longestRun_prob_eq_one (fun i ↦ (hB i).aemeasurable) 1]
    simp [hD2_1, hp1, hp2]; norm_num
  have hD4_2 : P.real {ω | longestRun B 4 ω = 2} = 23 / 120 := by
    rw [longestRun_prob_recurrence hindep hB (t := 4) (L := 2) le_rfl le_rfl le_rfl le_rfl]
    have hsum1 : ∑ l ∈ Finset.range (2 + 1), P.real {ω | longestRun B (4 - 2 - 1) ω = l} = 1 := by
      rw [show 4 - 2 - 1 = 1 from rfl, Finset.sum_range_succ,
        longestRun_prob_eq_zero_of_lt (t := 1) (L := 2) le_rfl, add_zero]
      exact sum_longestRun_prob_eq_one (fun i ↦ (hB i).aemeasurable) 1
    have h24 : (∏ k ∈ (Finset.Ico (4 - 2) 4).attach,
        (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) = (p 2 : ℝ) * (p 3 : ℝ) := by
      have hcongr : (∏ k ∈ (Finset.Ico (4 - 2) 4).attach,
          (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) =
          ∏ k ∈ (Finset.Ico (4 - 2) 4).attach,
            (if h : k.1 < 4 then (p ⟨k.1, h⟩ : ℝ) else 0) :=
        Finset.prod_congr rfl fun k _ ↦ by
          have := Finset.mem_Ico.mp k.2; simp only [show k.1 < 4 by omega, ↓reduceDIte]
      rw [hcongr, Finset.prod_attach (Finset.Ico (4 - 2) 4)
        (fun k ↦ if h : k < 4 then (p ⟨k, h⟩ : ℝ) else 0),
        show Finset.Ico (4 - 2) 4 = {2, 3} by decide]
      simp
    have hsum34 : (∑ s ∈ (Finset.Ico (4 - 2 + 1) 4).attach,
        (1 - (p ⟨s.1 - 1, by have := Finset.mem_Ico.mp s.2; omega⟩ : ℝ)) *
          (∏ k ∈ (Finset.Ico s.1 4).attach,
            (p ⟨k.1, by have := Finset.mem_Ico.mp k.2; omega⟩ : ℝ)) *
          P.real {ω | longestRun B (s.1 - 1) ω = 2}) =
        (1 - (p 2 : ℝ)) * (p 3 : ℝ) * P.real {ω | longestRun B 2 ω = 2} := by
      rw [Finset.sum_eq_single ⟨3, by decide⟩]
      · simp only [Nat.reduceSub]
        rw [Finset.prod_eq_single (s := (Finset.Ico 3 4).attach) ⟨3, by decide⟩
          (fun k _ hk ↦
            absurd (Subtype.ext (by have := Finset.mem_Ico.mp k.2; dsimp only; omega)) hk)
          (fun h ↦ absurd (Finset.mem_attach _ _) h)]; rfl
      · intro s _ hsne
        exact absurd (Subtype.ext (by have := Finset.mem_Ico.mp s.2; dsimp only; omega)) hsne
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    rw [hsum1, h24, hsum34]; simp [hD2_2, hD3_2, hp1, hp2, hp3]; norm_num
  have hD4_1 : P.real {ω | longestRun B 4 ω = 1} = 67 / 120 := by
    rw [longestRun_prob_one hindep hB (t := 4) (by omega) le_rfl]
    simp [Finset.sum_range_succ, hD2_0, hD2_1, hD3_1, hp2, hp3]; norm_num
  refine ⟨hindep, hB, hD4_0, hD4_1, hD4_2, hD4_3, hD4_4, ?_⟩
  simp [Finset.sum_range_succ, hD4_0, hD4_1, hD4_2, hD4_3, hD4_4]; norm_num

end Papers.arxiv_2502_00302

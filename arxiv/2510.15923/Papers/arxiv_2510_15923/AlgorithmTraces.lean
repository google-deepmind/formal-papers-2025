module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2510_15923.Basic
public import Papers.arxiv_2510_15923.VectorRep
public import Papers.arxiv_2510_15923.Algorithms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instrumented Execution Traces for ABJ, Greedy, and Small Steps

This module implements instrumented execution traces for the Anderson–Bicknell-Johnson (ABJ)
recursive algorithm with borrow-carry normalization, the `k`-bonacci DP table, `S_{j+2}`
repeated-subtraction projection, scalar greedy pass, and the Small Steps algorithm (Appendix A of
`arXiv:2510.15923v2`), proving that every instrumented trace outputs the exact canonical
mathematical result while counting elementary operations.

## Main declarations

- **Trace combinators**: `AlgTrace`, `foldlCost`.
- **ABJ borrow-carry normalization and recursive trace**: `boundedStateNormalizeTrace`,
  `abjNormalizeAddTrace`, `abjNegDepth`, `abjPotential`, `abjStep`, `abjStepTrace`, `abjAlgTrace`.
- **Small Steps and greedy traces**: `smallStepsBoundTrace`, `kbonacciTableTrace`,
  `kbonacciProjTrace`, `vecGreedyScanTrace`, `vecGreedyTrace`, `smallStepsAlgTrace`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_15923

/-- Output of an instrumented algorithm paired with its counted elementary operations. -/
structure AlgTrace (α : Type*) where
  /-- Output value computed by the instrumented execution. -/
  val : α
  /-- Total elementary operation count charged along the execution trace. -/
  steps : ℕ

/-- Fold over a list while accumulating the elementary operation counts of each iteration. -/
def foldlCost {α β : Type*} (f : α → β → AlgTrace α) (init : α) : List β → AlgTrace α
  | [] => ⟨init, 0⟩
  | b :: bs =>
    let r₁ := f init b
    let r₂ := foldlCost f r₁.val bs
    ⟨r₂.val, r₁.steps + r₂.steps⟩

theorem foldlCost_val {α β : Type*} (f : α → β → AlgTrace α) (init : α) (l : List β) :
    (foldlCost f init l).val = l.foldl (fun a b ↦ (f a b).val) init := by
  induction l generalizing init with
  | nil => rfl
  | cons b bs ih => simp [foldlCost, ih]

theorem foldlCost_steps_le {α β : Type*} (f : α → β → AlgTrace α) (c : ℕ)
    (hc : ∀ a b, (f a b).steps ≤ c) (init : α) (l : List β) :
    (foldlCost f init l).steps ≤ l.length * c := by
  induction l generalizing init with
  | nil => simp [foldlCost]
  | cons b bs ih =>
    simp only [foldlCost, List.length_cons, Nat.succ_mul]
    have h1 := hc init b
    have h2 := ih (f init b).val
    omega

theorem foldlCost_steps_eq {α β : Type*} (f : α → β → AlgTrace α) (c : ℕ)
    (hc : ∀ a b, (f a b).steps = c) (init : α) (l : List β) :
    (foldlCost f init l).steps = l.length * c := by
  induction l generalizing init with
  | nil => simp [foldlCost]
  | cons b bs ih =>
    simp only [foldlCost, List.length_cons, Nat.succ_mul, hc init b, ih]
    omega

/-! ### Section 1: Instrumented Borrow-Carry Normalization -/

private def normTwos (k M : ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M + k)).filter (fun i ↦ d i = 2)

private def normPhi (k M : ℕ) (d : ℕ → ℕ) (q : ℕ) : ℕ :=
  if (normTwos k M d).Nonempty then
    2 * (∑ i ∈ Finset.Icc 1 (M + k), d i) +
      ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)).card
  else ∑ i ∈ Finset.Icc 1 (M + k), d i

private def normInv (k M : ℕ) (d : ℕ → ℕ) (q : ℕ) : Prop :=
  (normTwos k M d).Nonempty →
    q = 0 ∨ (k ≤ q ∧ d (q - k) = 0 ∧ ∀ i, d i = 2 → q - k < i ∧ i ≤ q)

private lemma foldStep_not_eq_two {k m : ℕ} {d : ℕ → ℕ} (hd2 : ∀ j, d j ≤ 2)
    (hdm1 : 1 < m → d (m - 1) = 0) (i : ℕ) (h2 : foldStep k m d i = 2) : d i = 2 := by
  rw [foldStep_apply] at h2
  split_ifs at h2 with h1 _
  · rw [h1.2, hdm1 h1.1] at h2; omega
  · have := hd2 i; omega
  · exact h2

private lemma foldStep_normInv {k M m q : ℕ} (_hm1 : 1 ≤ m)
    {d : ℕ → ℕ} (hd : BoundedState k M d)
    (hdm1 : 1 < m → d (m - 1) = 0) (hq : normInv k M d q) :
    normInv k M (foldStep k m d) q := by
  intro htwos'
  have htwos : (normTwos k M d).Nonempty := by
    obtain ⟨i, hi⟩ := htwos'
    rw [normTwos, Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_filter.mpr ⟨hi.1, foldStep_not_eq_two hd.2.1 hdm1 i hi.2⟩⟩
  rcases hq htwos with rfl | ⟨hkq, hds, hrange⟩
  · left; rfl
  · right
    have hms_ne : ¬ (1 < m ∧ q - k = m - 1) := by
      rintro ⟨hm_gt, heq⟩
      obtain ⟨i₀, hi₀⟩ := htwos'
      rw [normTwos, Finset.mem_filter] at hi₀
      have hi₀2 : d i₀ = 2 := foldStep_not_eq_two hd.2.1 hdm1 i₀ hi₀.2
      obtain ⟨hlo, hhi⟩ := hrange i₀ hi₀2
      have him : m ≤ i₀ ∧ i₀ < m + k := by omega
      rw [foldStep_apply] at hi₀
      have hnot1 : ¬ (1 < m ∧ i₀ = m - 1) := by omega
      simp only [hnot1, him, and_self, ↓reduceIte] at hi₀
      have := hd.2.1 i₀; omega
    refine ⟨hkq, ?_, fun i hi2 ↦ hrange i (foldStep_not_eq_two hd.2.1 hdm1 i hi2)⟩
    rw [foldStep_apply]; simp only [hms_ne, ↓reduceIte]
    split_ifs <;> omega

private lemma foldStep_normPhi_lt {k M m q : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hd : BoundedState k M d) (hall : ∀ j < k, 1 ≤ d (m + j))
    (hdm1 : 1 < m → d (m - 1) = 0) :
    normPhi k M (foldStep k m d) q < normPhi k M d q := by
  have hsum_add := foldStep_sum_add_le hk hm1 hmM1 hall
  have hsum_lt : ∑ i ∈ Finset.Icc 1 (M + k), foldStep k m d i <
      ∑ i ∈ Finset.Icc 1 (M + k), d i := by omega
  by_cases htwos' : (normTwos k M (foldStep k m d)).Nonempty
  · have htwos : (normTwos k M d).Nonempty := by
      obtain ⟨i, hi⟩ := htwos'
      rw [normTwos, Finset.mem_filter] at hi
      exact ⟨i, Finset.mem_filter.mpr ⟨hi.1, foldStep_not_eq_two hd.2.1 hdm1 i hi.2⟩⟩
    rw [normPhi, ite_eq_left htwos', normPhi, ite_eq_left htwos]
    have hsub :
        (Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ foldStep k m d i) ⊆
          insert (m - 1) ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_insert, Finset.mem_filter]
      rw [foldStep_apply] at hi
      by_cases h1 : 1 < m ∧ i = m - 1
      · left; exact h1.2
      · right; refine ⟨hi.1, hi.2.1, ?_⟩
        simp only [h1, ↓reduceIte] at hi
        split_ifs at hi <;> omega
    have hcard :
        ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ foldStep k m d i)).card ≤
          ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  · by_cases htwos : (normTwos k M d).Nonempty
    · obtain ⟨i₀, hi₀⟩ := id htwos
      rw [normTwos, Finset.mem_filter] at hi₀
      have hge2 : 2 ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i := by
        calc 2 = d i₀ := hi₀.2.symm
          _ ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀.1
      rw [normPhi, ite_eq_right htwos', normPhi, ite_eq_left htwos]
      omega
    · rw [normPhi, ite_eq_right htwos', normPhi, ite_eq_right htwos]
      exact hsum_lt

private lemma teleStep_two_bounds {k M a p : ℕ} (_hap : a ≤ p) (_hpak : p < a + k)
    {d : ℕ → ℕ} (hd : BoundedState k M d) (hda1 : 1 < a → d (a - 1) = 0)
    (hdp : d p = 2) (h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p)
    {i : ℕ} (hi2 : teleStep k a p d i = 2) :
    a + k ≤ i ∧ i ≤ p + k ∧ d i = 1 := by
  rw [teleStep_apply] at hi2
  split_ifs at hi2 with h1 h2 h3 h4
  · rw [h1.2, hda1 h1.1] at hi2; omega
  · have := hd.2.1 i; omega
  · rw [h3, hdp] at hi2; omega
  · have hnot2 : d i ≠ 2 := fun h ↦ by have := (h2_ap i h).2; omega
    have := hd.2.1 i; exact ⟨h4.1, h4.2, by omega⟩
  · exfalso; have := h2_ap i hi2; omega

private lemma teleStep_normInv {k M a p : ℕ} (hap : a ≤ p) (hpak : p < a + k)
    {d : ℕ → ℕ} (hd : BoundedState k M d) (hda1 : 1 < a → d (a - 1) = 0)
    (hdp : d p = 2) (h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p) :
    normInv k M (teleStep k a p d) (p + k) := by
  intro _
  right
  refine ⟨by omega, ?_, fun i hi2 ↦ ?_⟩
  · rw [show p + k - k = p by omega, teleStep_apply]
    have h1 : ¬ (1 < a ∧ p = a - 1) := by omega
    have h2 : ¬ (a ≤ p ∧ p < p) := by omega
    simp only [h1, h2, ↓reduceIte, hdp]
  · obtain ⟨hak, hpk, _⟩ := teleStep_two_bounds hap hpak hd hda1 hdp h2_ap hi2
    rw [show p + k - k = p by omega]
    exact ⟨by omega, hpk⟩

private lemma teleStep_normPhi_lt {k M a p q : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hpM : p ≤ M) (hpak : p < a + k) {d : ℕ → ℕ} (hd : BoundedState k M d)
    (ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hda1 : 1 < a → d (a - 1) = 0)
    (hdp : d p = 2) (h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p) (hq : normInv k M d q) :
    normPhi k M (teleStep k a p d) (p + k) < normPhi k M d q := by
  have htwos : (normTwos k M d).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdp⟩⟩
  have hsum_le := teleStep_sum_le ha1 hap hpM hpak ha_on hdp
  by_cases htwos' : (normTwos k M (teleStep k a p d)).Nonempty
  · rw [normPhi, ite_eq_left htwos', normPhi, ite_eq_left htwos]
    obtain ⟨p', hp'⟩ := htwos'
    rw [normTwos, Finset.mem_filter] at hp'
    obtain ⟨hp'_ak, hp'_pk, hdp'_1⟩ := teleStep_two_bounds hap hpak hd hda1 hdp h2_ap hp'.2
    have hq_lt_ak : q < a + k := by
      rcases hq htwos with rfl | ⟨hkq, hds, hrange⟩
      · omega
      · have hlt_p : q - k < p := (hrange p hdp).1
        have hnot_in : ¬ (a ≤ q - k) := fun h ↦ by
          have := ha_on (q - k) h (le_of_lt hlt_p); omega
        omega
    have hp'_mem : p' ∈ (Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i) :=
      Finset.mem_filter.mpr ⟨hp'.1, by omega, by omega⟩
    have hsub :
        (Finset.Icc 1 (M + k)).filter (fun i ↦ p + k < i ∧ 1 ≤ teleStep k a p d i) ⊆
          ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)).erase p' := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_erase, Finset.mem_filter]
      have hi_gt : p + k < i := hi.2.1
      have htele_eq : teleStep k a p d i = d i := by
        rw [teleStep_apply]
        have h1 : ¬ (1 < a ∧ i = a - 1) := by omega
        have h2 : ¬ (a ≤ i ∧ i < p) := by omega
        have h3 : i ≠ p := by omega
        have h4 : ¬ (a + k ≤ i ∧ i ≤ p + k) := by omega
        simp [h1, h2, h3, h4]
      refine ⟨by omega, hi.1, by omega, ?_⟩
      have := hi.2.2; rwa [htele_eq] at this
    have hcard_lt :
        ((Finset.Icc 1 (M + k)).filter (fun i ↦ p + k < i ∧ 1 ≤ teleStep k a p d i)).card <
          ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hp'_mem] at hle
      have hpos : 0 < ((Finset.Icc 1 (M + k)).filter (fun i ↦ q < i ∧ 1 ≤ d i)).card :=
        Finset.card_pos.mpr ⟨p', hp'_mem⟩
      omega
    omega
  · have hge2 : 2 ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i := by
      calc 2 = d p := hdp.symm
        _ ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [normPhi, ite_eq_right htwos', normPhi, ite_eq_left htwos]
    omega

private def boundedStateNormalizeAux (k M : ℕ) (hk : 2 ≤ k) (d : ℕ → ℕ) (hd : BoundedState k M d)
    (q : ℕ) (hq : normInv k M d q) :
    {res : AlgTrace (ℕ →₀ ℕ) // IsSatisfyingRep k res.val ∧
      (∀ i ∈ res.val.support, i ≤ M + k) ∧
      vecRepEval k res.val = boundedVecEval k M d ∧
      res.steps ≤ 2 * k * normPhi k M d q} := by
  generalize hμ : boundedPot k M d = μ
  induction μ using Nat.strongRecOn generalizing d q with
  | ind μ ih =>
    let runs := (Finset.Icc 1 (M + 1)).filter (fun m ↦ ∀ j ∈ Finset.range k, 1 ≤ d (m + j))
    by_cases hrun : runs.Nonempty
    · have hm_mem := Finset.min'_mem runs hrun; set m := runs.min' hrun
      have hm_f := Finset.mem_filter.mp hm_mem; obtain ⟨hm1, hmM1⟩ := Finset.mem_Icc.mp hm_f.1
      have hall : ∀ j < k, 1 ≤ d (m + j) := fun j hj ↦ hm_f.2 j (Finset.mem_range.mpr hj)
      have hdm1 : 1 < m → d (m - 1) = 0 := fun hm_gt ↦ by
        by_contra hne
        have hmem : m - 1 ∈ runs := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun j hj ↦ by
            have hj' := Finset.mem_range.mp hj
            by_cases hj0 : j = 0
            · subst hj0; rw [add_zero]; omega
            · have := hall (j - 1) (by omega); rwa [show m + (j - 1) = m - 1 + j by omega] at this⟩
        have := Finset.min'_le runs (m - 1) hmem; omega
      let stepOps := (Finset.Icc m (m + k - 1)).card + (if 1 < m then 1 else 0)
      obtain ⟨res, hrep, hsupp, heval, hsteps⟩ := ih _ (hμ ▸ foldStep_pot_lt hk hm1 hmM1 hall)
        (foldStep k m d) (foldStep_boundedState hk hm1 hmM1 hd hall hdm1) q
        (foldStep_normInv hm1 hd hdm1 hq) rfl
      refine ⟨⟨res.val, stepOps + res.steps⟩, hrep, hsupp,
        heval.trans (foldStep_eval_eq hk hm1 hmM1 hall), ?_⟩
      have hcard_step : stepOps ≤ 2 * k := by
        have hcard : (Finset.Icc m (m + k - 1)).card = k := by
          rw [Nat.card_Icc]; omega
        change (Finset.Icc m (m + k - 1)).card + (if 1 < m then 1 else 0) ≤ 2 * k
        rw [hcard]; split_ifs <;> omega
      have hphi := foldStep_normPhi_lt (q := q) hk hm1 hmM1 hd hall hdm1
      have hmul : 2 * k * normPhi k M (foldStep k m d) q + 2 * k ≤ 2 * k * normPhi k M d q := by
        calc 2 * k * normPhi k M (foldStep k m d) q + 2 * k
            = 2 * k * (normPhi k M (foldStep k m d) q + 1) := by ring
          _ ≤ 2 * k * normPhi k M d q := Nat.mul_le_mul_left _ hphi
      exact le_trans (add_le_add hcard_step hsteps) (by rw [add_comm]; exact hmul)
    · let twos := (Finset.Icc 1 (M + k)).filter (fun i ↦ d i = 2)
      by_cases htwos : twos.Nonempty
      · have hno2 : ¬ (∀ i, d i ≤ 1) := fun h ↦ by
          obtain ⟨x, hx⟩ := htwos; have := (Finset.mem_filter.mp hx).2; have := h x; omega
        have hex := hd.2.2.resolve_left hno2
        have hp_mem := Finset.max'_mem twos htwos; set p := twos.max' htwos
        have hdp : d p = 2 := (Finset.mem_filter.mp hp_mem).2
        have hpM : p ≤ M := by
          obtain ⟨L, R, _, _, hRM, _, h2in, _, _⟩ := hex
          exact le_trans (h2in p hdp).2 hRM
        let lefts := (Finset.Icc 1 p).filter (fun a ↦ ∀ t ∈ Finset.Icc a p, 1 ≤ d t)
        have hlefts : lefts.Nonempty := by
          obtain ⟨L, R, hL1, _, _, _, h2in, h1on, _⟩ := hex
          obtain ⟨hLp, hpR⟩ := h2in p hdp
          exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL1, hLp⟩,
            fun t ht ↦ h1on t (Finset.mem_Icc.mp ht).1
              (le_trans (Finset.mem_Icc.mp ht).2 hpR)⟩⟩
        have ha_mem := Finset.min'_mem lefts hlefts; set a := lefts.min' hlefts
        have ha_f := Finset.mem_filter.mp ha_mem; obtain ⟨ha1, hap⟩ := Finset.mem_Icc.mp ha_f.1
        have haL : ∀ L R, 1 ≤ L → (∀ i, d i = 2 → L ≤ i ∧ i ≤ R) →
            (∀ t, L ≤ t → t ≤ R → 1 ≤ d t) → a ≤ L := fun L R hL1 h2in h1on ↦ by
          obtain ⟨hLp, hpR⟩ := h2in p hdp
          exact Finset.min'_le lefts L (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL1, hLp⟩,
            fun t ht ↦ h1on t (Finset.mem_Icc.mp ht).1 (le_trans (Finset.mem_Icc.mp ht).2 hpR)⟩)
        have ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t := fun t ht1 ht2 ↦
          ha_f.2 t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
        have hda1 : 1 < a → d (a - 1) = 0 := fun ha_gt ↦ by
          by_contra hne
          have hmem : a - 1 ∈ lefts := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun t ht ↦ by
              obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
              by_cases hta : t = a - 1
              · rw [hta]; omega
              · exact ha_on t (by omega) ht2⟩
          have := Finset.min'_le lefts (a - 1) hmem; omega
        have hp_len : p - a + 1 ≤ k - 1 := by
          by_contra hbig
          exact hrun ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
            fun j hj ↦ ha_on (a + j) (by omega)
              (by have := Finset.mem_range.mp hj; omega)⟩⟩
        have h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p := fun i hi2 ↦ by
          obtain ⟨L, R, hL1, _, _, _, h2in, h1on, _⟩ := hex
          exact ⟨le_trans (haL L R hL1 h2in h1on) (h2in i hi2).1,
            Finset.le_max' twos i (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(hd.1 i (by omega)).1, (hd.1 i (by omega)).2⟩, hi2⟩)⟩
        have htail' : (∀ i, M < i → d i = 0) ∨
            ∃ s, 1 ≤ s ∧ s < a ∧ s ≤ M ∧ d s = 0 ∧ ∀ i, M < i → s + k < i → d i = 0 := by
          obtain ⟨L, R, _, _, _, _, h2in, _, htail⟩ := hex
          rcases htail with hclean | ⟨s, hs1, hsL, hsM, hds, hsclean⟩
          · exact Or.inl hclean
          · have hLp := (h2in p hdp).1
            exact Or.inr ⟨s, hs1, by by_contra hge; have := ha_on s (by omega) (by omega); omega,
              hsM, hds, hsclean⟩
        have hd'_aboveM : ∀ i, M < i → a + k ≤ i → i ≤ p + k → d i = 0 := fun i hiM hik _ ↦ by
          rcases htail' with hclean | ⟨s, _, hsa, _, _, hsclean⟩
          · exact hclean i hiM
          · exact hsclean i hiM (by omega)
        let stepOps := 2 * (Finset.Icc a p).card + (if 1 < a then 1 else 0)
        obtain ⟨res, hrep, hsupp, heval, hsteps⟩ := ih _
          (hμ ▸ teleStep_pot_lt hk ha1 hap hpM (by omega) ha_on hdp)
          (teleStep k a p d)
          (teleStep_boundedState hk ha1 hap hpM hp_len hd ha_on hda1 hdp h2_ap hd'_aboveM
            htail')
          (p + k) (teleStep_normInv hap (by omega) hd hda1 hdp h2_ap) rfl
        refine ⟨⟨res.val, stepOps + res.steps⟩, hrep, hsupp,
          heval.trans (teleStep_eval_eq hk ha1 hap hpM (by omega) ha_on hdp), ?_⟩
        have hcard_step : stepOps ≤ 2 * k := by
          have hcard : (Finset.Icc a p).card = p + 1 - a := Nat.card_Icc a p
          change 2 * (Finset.Icc a p).card + (if 1 < a then 1 else 0) ≤ 2 * k
          rw [hcard]; split_ifs <;> omega
        have hphi := teleStep_normPhi_lt ha1 hap hpM (by omega) hd ha_on hda1 hdp h2_ap hq
        have hmul :
            2 * k * normPhi k M (teleStep k a p d) (p + k) + 2 * k ≤ 2 * k * normPhi k M d q := by
          calc 2 * k * normPhi k M (teleStep k a p d) (p + k) + 2 * k
              = 2 * k * (normPhi k M (teleStep k a p d) (p + k) + 1) := by ring
            _ ≤ 2 * k * normPhi k M d q := Nat.mul_le_mul_left _ hphi
        exact le_trans (add_le_add hcard_step hsteps) (by rw [add_comm]; exact hmul)
      · have hle1 : ∀ i, d i ≤ 1 := fun i ↦ by
          by_contra hgt; have := hd.2.1 i
          exact htwos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hd.1 i (by omega)), by omega⟩⟩
        have hno_run : ∀ m, 1 ≤ m → ¬ (∀ j < k, 1 ≤ d (m + j)) := fun m hm hall ↦ by
          by_cases hmM : m ≤ M + 1
          · exact hrun ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmM⟩,
              fun j hj ↦ hall j (Finset.mem_range.mp hj)⟩⟩
          · have := hall (k - 1) (by omega); have := (hd.1 (m + (k - 1)) (by omega)).2; omega
        let c' : ℕ →₀ ℕ := Finsupp.onFinset (Finset.Icc 1 (M + k)) d fun i hi ↦
          Finset.mem_Icc.mpr (hd.1 i hi)
        exact ⟨⟨c', 0⟩, ⟨fun i hi ↦ (hd.1 i (Finsupp.mem_support_iff.mp hi)).1, hle1,
            fun m hm hall ↦ hno_run m hm fun j hj ↦ by
              have := hall j hj; change d (m + j) = 1 at this; omega⟩,
          fun i hi ↦ (hd.1 i (Finsupp.mem_support_iff.mp hi)).2, by
            rw [vecRepEval_def, boundedVecEval_def]
            refine Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
              (hd.1 i (Finsupp.mem_support_iff.mp hi))) fun i _ hni ↦ ?_
            have hdi0 : d i = 0 := Finsupp.notMem_support_iff.mp hni
            change (d i : ℤ) • kbonacciVec k (-(i : ℤ)) = 0; rw [hdi0]; simp,
          Nat.zero_le _⟩

/-- Instrumented borrow-carry normalization of a `BoundedState k M d`: executes `foldStep` and
`teleStep` updates, counting the number of cell updates (`k` or `k + 1` per `foldStep`,
`2 * (p - a + 1) + (0 or 1)` per `teleStep`). -/
def boundedStateNormalizeTrace (k M : ℕ) (hk : 2 ≤ k) (d : ℕ → ℕ) (hd : BoundedState k M d) :
    AlgTrace (ℕ →₀ ℕ) :=
  (boundedStateNormalizeAux k M hk d hd 0 (fun _ ↦ Or.inl rfl)).1

theorem boundedStateNormalizeTrace_spec {k M : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ}
    (hd : BoundedState k M d) :
    IsSatisfyingRep k (boundedStateNormalizeTrace k M hk d hd).val ∧
    (∀ i ∈ (boundedStateNormalizeTrace k M hk d hd).val.support, i ≤ M + k) ∧
    vecRepEval k (boundedStateNormalizeTrace k M hk d hd).val = boundedVecEval k M d ∧
    (boundedStateNormalizeTrace k M hk d hd).steps ≤ 6 * k * ∑ i ∈ Finset.Icc 1 (M + k), d i := by
  have h := (boundedStateNormalizeAux k M hk d hd 0 (fun _ ↦ Or.inl rfl)).2
  have hphi0 : normPhi k M d 0 ≤ 3 * ∑ i ∈ Finset.Icc 1 (M + k), d i := by
    rw [normPhi]; split_ifs
    · have hfilt : ((Finset.Icc 1 (M + k)).filter (fun i ↦ 0 < i ∧ 1 ≤ d i)).card ≤
          ∑ i ∈ Finset.Icc 1 (M + k), d i := by
        calc ((Finset.Icc 1 (M + k)).filter (fun i ↦ 0 < i ∧ 1 ≤ d i)).card
            = ∑ _i ∈ (Finset.Icc 1 (M + k)).filter (fun i ↦ 0 < i ∧ 1 ≤ d i), 1 := by simp
          _ ≤ ∑ i ∈ (Finset.Icc 1 (M + k)).filter (fun i ↦ 0 < i ∧ 1 ≤ d i), d i :=
              Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.2
          _ ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    · omega
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  calc (boundedStateNormalizeTrace k M hk d hd).steps
      ≤ 2 * k * normPhi k M d 0 := h.2.2.2
    _ ≤ 2 * k * (3 * ∑ i ∈ Finset.Icc 1 (M + k), d i) := Nat.mul_le_mul_left _ hphi0
    _ = 6 * k * ∑ i ∈ Finset.Icc 1 (M + k), d i := by ring

private lemma boundedState_add_single {k M p : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsSatisfyingRep k c) (hsupp : ∀ i ∈ c.support, i ≤ M) (hp1 : 1 ≤ p) (hpM : p ≤ M) :
    BoundedState k M (fun i ↦ c i + if i = p then 1 else 0) := by
  let d : ℕ → ℕ := fun i ↦ c i + if i = p then 1 else 0
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp [d] at hi; by_cases hip : i = p
    · exact ⟨by omega, by omega⟩
    · simp only [hip, ↓reduceIte, add_zero] at hi
      exact ⟨hc.1 i (Finsupp.mem_support_iff.mpr hi),
        le_trans (hsupp i (Finsupp.mem_support_iff.mpr hi)) (by omega)⟩
  · dsimp [d]; have := hc.2.1 i; split_ifs <;> omega
  · by_cases hcp : c p = 1
    · right; refine ⟨p, p, hp1, le_rfl, hpM, by omega, fun i hi2 ↦ ?_, fun t ht1 ht2 ↦ ?_,
        Or.inl fun i hiM ↦ ?_⟩
      · dsimp [d] at hi2; have := hc.2.1 i; split_ifs at hi2 with hip <;> omega
      · have : t = p := by omega
        subst this; dsimp [d]; simp [hcp]
      · dsimp [d]; have hip : i ≠ p := by omega
        have hci0 : c i = 0 := by
          by_contra hne; have := hsupp i (Finsupp.mem_support_iff.mpr hne); omega
        simp [hip, hci0]
    · left; intro i; dsimp [d]; have := hc.2.1 i; split_ifs with hip
      · subst hip; omega
      · omega

/-- Instrumented single-summand addition and borrow-carry normalization: given a satisfying
representation `c` and `1 ≤ p ≤ k`, computes `SR(eval(c) + X_{-p})` via `boundedStateNormalizeTrace`
in at most `6 * k * (c.support.card + 1)` elementary cell updates. -/
def abjNormalizeAddTrace (k : ℕ) (hk : 2 ≤ k) (c : ℕ →₀ ℕ) (hc : IsSatisfyingRep k c)
    (p : ℕ) (hp1 : 1 ≤ p) (hpk : p ≤ k) : AlgTrace (ℕ →₀ ℕ) :=
  let M := max (c.support.sup id) k
  let d : ℕ → ℕ := fun i ↦ c i + if i = p then 1 else 0
  have hsupp : ∀ i ∈ c.support, i ≤ M := fun _ hi ↦
    le_trans (Finset.le_sup (f := id) hi) (le_max_left _ _)
  boundedStateNormalizeTrace k M hk d
    (boundedState_add_single hk hc hsupp hp1 (le_trans hpk (le_max_right _ _)))

theorem abjNormalizeAddTrace_spec (k : ℕ) (hk : 2 ≤ k) (c : ℕ →₀ ℕ) (hc : IsSatisfyingRep k c)
    (p : ℕ) (hp1 : 1 ≤ p) (hpk : p ≤ k) :
    (abjNormalizeAddTrace k hk c hc p hp1 hpk).val =
      satisfyingRep k hk (vecRepEval k c + kbonacciVec k (-(p : ℤ))) ∧
    (abjNormalizeAddTrace k hk c hc p hp1 hpk).steps ≤ 6 * k * (c.support.card + 1) := by
  dsimp only [abjNormalizeAddTrace]
  set M := max (c.support.sup id) k
  set d : ℕ → ℕ := fun i ↦ c i + if i = p then 1 else 0
  have hsupp : ∀ i ∈ c.support, i ≤ M := fun _ hi ↦
    le_trans (Finset.le_sup (f := id) hi) (le_max_left _ _)
  have hpM : p ≤ M := le_trans hpk (le_max_right _ _)
  have hd := boundedState_add_single hk hc hsupp hp1 hpM
  have hspec := boundedStateNormalizeTrace_spec hk hd
  have heval_d : boundedVecEval k M d = vecRepEval k c + kbonacciVec k (-(p : ℤ)) := by
    rw [boundedVecEval_def]
    have hsplit : (∑ i ∈ Finset.Icc 1 (M + k),
        ((c i + if i = p then 1 else 0 : ℕ) : ℤ) • kbonacciVec k (-(i : ℤ))) =
        (∑ i ∈ Finset.Icc 1 (M + k), (c i : ℤ) • kbonacciVec k (-(i : ℤ))) +
          ∑ i ∈ Finset.Icc 1 (M + k), if i = p then kbonacciVec k (-(i : ℤ)) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_add]; ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [add_mul]
    change (∑ i ∈ Finset.Icc 1 (M + k),
        ((c i + if i = p then 1 else 0 : ℕ) : ℤ) • kbonacciVec k (-(i : ℤ))) = _
    rw [hsplit]
    have hite : (∑ i ∈ Finset.Icc 1 (M + k), if i = p then kbonacciVec k (-(i : ℤ)) else 0) =
        kbonacciVec k (-(p : ℤ)) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hp1, by omega⟩) hnot
    rw [hite]; congr 1; rw [vecRepEval_def]; symm
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
      ⟨hc.1 i hi, le_trans (hsupp i hi) (by omega)⟩) fun i _ hni ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hni]; simp
  refine ⟨eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨hspec.1, hspec.2.2.1.trans heval_d⟩, ?_⟩
  have hsum_d : ∑ i ∈ Finset.Icc 1 (M + k), d i = c.support.card + 1 := by
    dsimp [d]; rw [Finset.sum_add_distrib]
    have hite : (∑ i ∈ Finset.Icc 1 (M + k), if i = p then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hp1, by omega⟩) hnot
    have hcsum : ∑ i ∈ Finset.Icc 1 (M + k), c i = c.support.card := by
      rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
        ⟨hc.1 i hi, le_trans (hsupp i hi) (by omega)⟩)
        (fun i _ hni ↦ Finsupp.notMem_support_iff.mp hni)]
      calc ∑ i ∈ c.support, c i = ∑ _i ∈ c.support, 1 := Finset.sum_congr rfl fun i hi ↦ by
            have := hc.2.1 i; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); omega
        _ = c.support.card := by simp
    omega
  calc (boundedStateNormalizeTrace k M hk d hd).steps
      ≤ 6 * k * ∑ i ∈ Finset.Icc 1 (M + k), d i := hspec.2.2.2
    _ = 6 * k * (c.support.card + 1) := by rw [hsum_d]

/-! ### Section 2: Instrumented Anderson–Bicknell-Johnson Recursive Algorithm -/

/-- Maximum negative depth `max (0, max_i (-v_i))` of a vector `v : Fin m → ℤ`. -/
def abjNegDepth {m : ℕ} (v : Fin m → ℤ) : ℕ := Finset.univ.sup fun i : Fin m ↦ (-v i).toNat

theorem abjNegDepth_def {m : ℕ} (v : Fin m → ℤ) :
    abjNegDepth v = Finset.univ.sup (fun i : Fin m ↦ (-v i).toNat) := by rfl

/-- Exact step-count potential `d + ∑_i (v_i + d)` for the Anderson–Bicknell-Johnson recursive
algorithm, where `d = abjNegDepth v`. Every recursive step reduces `abjPotential` by `1`. -/
def abjPotential {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  abjNegDepth v + ∑ i : Fin m, (v i + (abjNegDepth v : ℤ)).toNat

theorem abjPotential_def {m : ℕ} (v : Fin m → ℤ) :
    abjPotential v = abjNegDepth v + ∑ i : Fin m, (v i + (abjNegDepth v : ℤ)).toNat := by rfl

theorem neg_le_abjNegDepth {m : ℕ} (v : Fin m → ℤ) (i : Fin m) :
    -(abjNegDepth v : ℤ) ≤ v i := by
  have := Finset.le_sup (f := fun j : Fin m ↦ (-v j).toNat) (Finset.mem_univ i)
  rw [← abjNegDepth_def] at this; omega

theorem abjNegDepth_eq_zero_of_nonneg {m : ℕ} {v : Fin m → ℤ} (hv : ∀ i, 0 ≤ v i) :
    abjNegDepth v = 0 :=
  Nat.eq_zero_of_le_zero <| by
    rw [abjNegDepth_def]; exact Finset.sup_le fun i _ ↦ by have := hv i; omega

theorem abjPotential_eq_zero_iff {m : ℕ} (v : Fin m → ℤ) : abjPotential v = 0 ↔ v = 0 := by
  constructor
  · intro h0; rw [abjPotential_def] at h0; ext i
    have hi_le : (v i + (abjNegDepth v : ℤ)).toNat ≤ 0 := by
      have := Finset.single_le_sum (f := fun j : Fin m ↦ (v j + (abjNegDepth v : ℤ)).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have := neg_le_abjNegDepth v i; simp only [Pi.zero_apply]; omega
  · rintro rfl
    simp [abjPotential_def, abjNegDepth_eq_zero_of_nonneg (v := (0 : Fin m → ℤ)) fun _ ↦ le_rfl]

/-- Single recursive step of the Anderson–Bicknell-Johnson algorithm (`main.tex` Appendix A, with
the repaired sign `w = v - X_{-k} = v + (1, …, 1)` in Case 2 so `v = w + X_{-k}` and entries
strictly increase): returns `(w, p)` with `v = w + X_{-p}`. -/
def abjStep (k : ℕ) (v : Fin (k - 1) → ℤ) : (Fin (k - 1) → ℤ) × ℕ :=
  if h : (Finset.univ.filter fun i : Fin (k - 1) ↦ 0 < v i).Nonempty then
    let i := (Finset.univ.filter fun i : Fin (k - 1) ↦ 0 < v i).min' h
    (v - Pi.single i 1, i.1 + 1)
  else
    (v - kbonacciVec k (-(k : ℤ)), k)

theorem abjStep_def (k : ℕ) (v : Fin (k - 1) → ℤ) :
    abjStep k v =
      if h : (Finset.univ.filter fun i : Fin (k - 1) ↦ 0 < v i).Nonempty then
        let i := (Finset.univ.filter fun i : Fin (k - 1) ↦ 0 < v i).min' h
        (v - Pi.single i 1, i.1 + 1)
      else
        (v - kbonacciVec k (-(k : ℤ)), k) := by rfl

theorem abjStep_add_eq {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjStep k v).1 + kbonacciVec k (-((abjStep k v).2 : ℤ)) = v := by
  dsimp only [abjStep]
  split_ifs with h
  · set i := (Finset.univ.filter fun j : Fin (k - 1) ↦ 0 < v j).min' h
    change (v - Pi.single i 1) + kbonacciVec k (-((i.1 + 1 : ℕ) : ℤ)) = v
    rw [kbonacciVec_neg_of_mem_Icc (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 ≤ k - 1),
      show (⟨i.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = i from Fin.ext (Nat.add_sub_cancel i.1 1),
      sub_add_cancel]
  · exact sub_add_cancel v _

theorem abjStep_idx_bounds {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    1 ≤ (abjStep k v).2 ∧ (abjStep k v).2 ≤ k := by
  dsimp only [abjStep]
  split_ifs with h
  · have hi := ((Finset.univ.filter fun j : Fin (k - 1) ↦ 0 < v j).min' h).2; omega
  · omega

theorem abjStep_invariants {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    abjPotential (abjStep k v).1 + 1 = abjPotential v ∧
    abjNegDepth (abjStep k v).1 ≤ abjNegDepth v ∧
    ∀ j : Fin (k - 1),
      (abjStep k v).1 j + (abjNegDepth (abjStep k v).1 : ℤ) ≤ v j + (abjNegDepth v : ℤ) := by
  dsimp only [abjStep]
  split_ifs with h
  · dsimp only
    set i := (Finset.univ.filter fun j : Fin (k - 1) ↦ 0 < v j).min' h
    have hi_pos : 0 < v i := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    set w : Fin (k - 1) → ℤ := v - Pi.single i 1
    have hw_eq : ∀ j : Fin (k - 1), (-w j).toNat = (-v j).toNat := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [w, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp only [w, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
    have hd_eq : abjNegDepth w = abjNegDepth v := by simp only [abjNegDepth_def, hw_eq]
    have hcoord_le : ∀ j : Fin (k - 1),
        w j + (abjNegDepth w : ℤ) ≤ v j + (abjNegDepth v : ℤ) := fun j ↦ by
      rw [hd_eq]; by_cases hj : j = i
      · subst hj; simp only [w, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp only [w, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, le_rfl]
    have hsum_drop : (∑ j : Fin (k - 1), (w j + (abjNegDepth w : ℤ)).toNat) + 1 =
        ∑ j : Fin (k - 1), (v j + (abjNegDepth v : ℤ)).toNat := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, (w j + (abjNegDepth w : ℤ)).toNat =
          ∑ j ∈ Finset.univ.erase i, (v j + (abjNegDepth v : ℤ)).toNat :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [w, Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, sub_zero,
            hd_eq]
      have hi_term : (w i + (abjNegDepth w : ℤ)).toNat + 1 =
          (v i + (abjNegDepth v : ℤ)).toNat := by
        simp only [w, Pi.sub_apply, Pi.single_eq_same, hd_eq]; omega
      omega
    exact ⟨by rw [abjPotential_def, abjPotential_def, ← hsum_drop, hd_eq]; omega,
      by omega, hcoord_le⟩
  · dsimp only
    set w : Fin (k - 1) → ℤ := v - kbonacciVec k (-(k : ℤ))
    have hall_le : ∀ j : Fin (k - 1), v j ≤ 0 := fun j ↦ by
      by_contra hgt; exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩⟩
    have hw_apply : ∀ j : Fin (k - 1), w j = v j + 1 := fun j ↦ by
      simp [w, kbonacciVec_neg_self hk]
    have hex_neg : ∃ j : Fin (k - 1), v j < 0 := by
      by_contra hall0; push Not at hall0
      exact hv (funext fun j ↦ by
        simp only [Pi.zero_apply]; have := hall_le j; have := hall0 j; omega)
    have hd_pos : 1 ≤ abjNegDepth v := by
      obtain ⟨j, hj⟩ := hex_neg
      have := Finset.le_sup (f := fun r : Fin (k - 1) ↦ (-v r).toNat) (Finset.mem_univ j)
      rw [← abjNegDepth_def] at this; omega
    have hd_drop : abjNegDepth w + 1 = abjNegDepth v := by
      refine le_antisymm ?_ ?_
      · have hle : abjNegDepth w ≤ abjNegDepth v - 1 := by
          rw [abjNegDepth_def]; refine Finset.sup_le fun j _ ↦ ?_
          have h1 : (-v j).toNat ≤ abjNegDepth v :=
            Finset.le_sup (f := fun r : Fin (k - 1) ↦ (-v r).toNat) (Finset.mem_univ j)
          rw [hw_apply j]; omega
        omega
      · rw [abjNegDepth_def]; refine Finset.sup_le fun j _ ↦ ?_
        have h1 : (-w j).toNat ≤ abjNegDepth w :=
          Finset.le_sup (f := fun r : Fin (k - 1) ↦ (-w r).toNat) (Finset.mem_univ j)
        rw [hw_apply j] at h1; omega
    have hshift : ∀ j : Fin (k - 1), w j + (abjNegDepth w : ℤ) = v j + (abjNegDepth v : ℤ) :=
      fun j ↦ by rw [hw_apply j]; omega
    refine ⟨?_, by omega, fun j ↦ le_of_eq (hshift j)⟩
    rw [abjPotential_def, abjPotential_def]; simp_rw [hshift]; omega

private def findFirstPosTrace {m : ℕ} (v : Fin m → ℤ) : List (Fin m) → AlgTrace (Option (Fin m))
  | [] => ⟨none, 0⟩
  | i :: is =>
    if 0 < v i then ⟨some i, 1⟩
    else
      let rest := findFirstPosTrace v is
      ⟨rest.val, 1 + rest.steps⟩

private lemma findFirstPosTrace_steps_le {m : ℕ} (v : Fin m → ℤ) (l : List (Fin m)) :
    (findFirstPosTrace v l).steps ≤ l.length := by
  induction l with
  | nil => simp [findFirstPosTrace]
  | cons i is ih =>
    simp only [findFirstPosTrace, List.length_cons]
    split_ifs
    · simp
    · dsimp only; omega

private lemma findFirstPosTrace_spec {m : ℕ} (v : Fin m → ℤ) (l : List (Fin m))
    (hsorted : l.Pairwise (· < ·)) :
    match (findFirstPosTrace v l).val with
    | none => ∀ i ∈ l, ¬ (0 < v i)
    | some i => i ∈ l ∧ 0 < v i ∧ ∀ j ∈ l, 0 < v j → i ≤ j := by
  induction l with
  | nil => simp [findFirstPosTrace]
  | cons i is ih =>
    rw [List.pairwise_cons] at hsorted
    simp only [findFirstPosTrace]
    split_ifs with hpos
    · refine ⟨by simp, hpos, fun j hj _ ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hsorted.1 j hmem)
    · have ih' := ih hsorted.2
      cases hval : (findFirstPosTrace v is).val with
      | none =>
        rw [hval] at ih'; intro j hj
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact hpos
        · exact ih' j hmem
      | some j =>
        rw [hval] at ih'
        refine ⟨by simp [ih'.1], ih'.2.1, fun r hr hvr ↦ ?_⟩
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact absurd hvr hpos
        · exact ih'.2.2 r hmem hvr

/-- Instrumented single ABJ step: scans coordinates sequentially up to the first positive entry
and updates either `1` coordinate (Case 1) or all `k - 1` coordinates (Case 2). -/
def abjStepTrace (k : ℕ) (v : Fin (k - 1) → ℤ) : AlgTrace ((Fin (k - 1) → ℤ) × ℕ) :=
  let scan := findFirstPosTrace v (List.finRange (k - 1))
  match scan.val with
  | some i => ⟨(v - Pi.single i 1, i.1 + 1), scan.steps + 1⟩
  | none => ⟨(v - kbonacciVec k (-(k : ℤ)), k), scan.steps + (k - 1)⟩

theorem abjStepTrace_val {k : ℕ} (v : Fin (k - 1) → ℤ) :
    (abjStepTrace k v).val = abjStep k v := by
  have hspec := findFirstPosTrace_spec v (List.finRange (k - 1)) (List.pairwise_lt_finRange (k - 1))
  dsimp only [abjStepTrace, abjStep]
  cases hval : (findFirstPosTrace v (List.finRange (k - 1))).val with
  | none =>
    rw [hval] at hspec
    have hne : ¬ (Finset.univ.filter fun i : Fin (k - 1) ↦ 0 < v i).Nonempty := by
      rintro ⟨i, hi⟩
      exact hspec i (List.mem_finRange i) (Finset.mem_filter.mp hi).2
    rw [dite_eq_right hne]
  | some i =>
    rw [hval] at hspec
    have hne : (Finset.univ.filter fun j : Fin (k - 1) ↦ 0 < v j).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hspec.2.1⟩⟩
    rw [dite_eq_left hne]
    have hmin : (Finset.univ.filter fun j : Fin (k - 1) ↦ 0 < v j).min' hne = i :=
      le_antisymm
        (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hspec.2.1⟩))
        (hspec.2.2 _ (List.mem_finRange _) (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2)
    rw [hmin]

theorem abjStepTrace_steps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjStepTrace k v).steps ≤ 2 * k := by
  have hle := findFirstPosTrace_steps_le v (List.finRange (k - 1))
  rw [List.length_finRange] at hle
  dsimp only [abjStepTrace]
  cases (findFirstPosTrace v (List.finRange (k - 1))).val <;> dsimp <;> omega

private def abjAlgTraceAux (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    {res : AlgTrace (ℕ →₀ ℕ) // IsSatisfyingRep k res.val ∧ res.val = satisfyingRep k hk v} :=
  if hv : v = 0 then
    ⟨⟨0, 0⟩, isSatisfyingRep_zero (by omega), hv ▸ (satisfyingRep_zero hk).symm⟩
  else
    let st := abjStepTrace k v
    let sub := abjAlgTraceAux k hk (abjStep k v).1
    let hbounds := abjStep_idx_bounds hk v
    let norm := abjNormalizeAddTrace k hk sub.1.val sub.2.1 (abjStep k v).2 hbounds.1 hbounds.2
    have hnorm :=
      abjNormalizeAddTrace_spec k hk sub.1.val sub.2.1 (abjStep k v).2 hbounds.1 hbounds.2
    have heq : norm.val = satisfyingRep k hk v := by
      dsimp only [norm]; rw [hnorm.1, sub.2.2, vecRepEval_satisfyingRep, abjStep_add_eq hk v]
    ⟨⟨norm.val, st.steps + sub.1.steps + norm.steps⟩,
      heq ▸ satisfyingRep_isSatisfyingRep hk v, heq⟩
termination_by abjPotential v
decreasing_by have h := (abjStep_invariants hk hv).1; omega

/-- Instrumented Anderson–Bicknell-Johnson recursive algorithm: recursively computes `SR(w)` and
normalizes `SR(w) + X_{-p}` via `abjNormalizeAddTrace`. -/
def abjAlgTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : AlgTrace (ℕ →₀ ℕ) :=
  (abjAlgTraceAux k hk v).1

theorem abjAlgTrace_val (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjAlgTrace k hk v).val = satisfyingRep k hk v :=
  (abjAlgTraceAux k hk v).2.2

theorem abjAlgTrace_steps_eq_zero_of_zero {k : ℕ} (hk : 2 ≤ k) :
    (abjAlgTrace k hk 0).steps = 0 := by
  rw [abjAlgTrace, abjAlgTraceAux, dite_eq_left rfl]

theorem abjAlgTrace_steps_pos_case {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    (abjAlgTrace k hk v).steps ≤
      (abjAlgTrace k hk (abjStep k v).1).steps +
        8 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) := by
  rw [abjAlgTrace, abjAlgTraceAux, dite_eq_right hv]
  have hbounds := abjStep_idx_bounds hk v
  have hnorm := (abjNormalizeAddTrace_spec k hk (abjAlgTraceAux k hk (abjStep k v).1).1.val
    (abjAlgTraceAux k hk (abjStep k v).1).2.1 (abjStep k v).2 hbounds.1 hbounds.2).2
  have hst := abjStepTrace_steps_le hk v
  have hsub_val : (abjAlgTraceAux k hk (abjStep k v).1).1.val =
      satisfyingRep k hk (abjStep k v).1 := (abjAlgTraceAux k hk (abjStep k v).1).2.2
  have hcard : (abjAlgTraceAux k hk (abjStep k v).1).1.val.support.card =
      (satisfyingRep k hk (abjStep k v).1).support.card :=
    congrArg (fun x ↦ x.support.card) hsub_val
  rw [hcard] at hnorm
  have hsteps_eq :
      (abjAlgTrace k hk (abjStep k v).1).steps = (abjAlgTraceAux k hk (abjStep k v).1).1.steps :=
    rfl
  have h8 : 2 * k + 6 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) ≤
      8 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) := by
    calc 2 * k + 6 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1)
        ≤ 2 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) +
            6 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = 8 * k * ((satisfyingRep k hk (abjStep k v).1).support.card + 1) := by ring
  dsimp only; omega

/-! ### Section 3: Instrumented Small Steps, `k`-bonacci Table, Projection, and Greedy -/

/-- Instrumented computation of `j_{ssb}`: scans coordinates for minimum and sign, then sums. -/
def smallStepsBoundTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : AlgTrace ℕ :=
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let scan := foldlCost (fun (acc : ℤ × Bool) i ↦ ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩)
    (v i₀, false) (List.finRange (k - 1))
  let vm := scan.val.1
  if scan.val.2 then
    let sumLoop := foldlCost (fun acc i ↦ ⟨acc + (v i - vm).toNat * k, 2⟩) 0
      (List.finRange (k - 1))
    ⟨(-vm).toNat * k + sumLoop.val, scan.steps + sumLoop.steps + 2⟩
  else
    let sumLoop := foldlCost (fun acc i ↦ ⟨acc + (v i).toNat * k, 2⟩) 0
      (List.finRange (k - 1))
    ⟨sumLoop.val - 1, scan.steps + sumLoop.steps + 1⟩

private lemma foldl_min_decide {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) :
    ((List.finRange m).foldl
      (fun (acc : ℤ × Bool) i ↦ (min acc.1 (v i), acc.2 || decide (v i < 0)))
      (v ⟨0, hm⟩, false)) =
    (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v, decide (∃ i : Fin m, v i < 0)) := by
  have hgen : ∀ (l : List (Fin m)) (init : ℤ × Bool),
      l.foldl (fun (acc : ℤ × Bool) i ↦ (min acc.1 (v i), acc.2 || decide (v i < 0))) init =
      (l.foldl (fun a i ↦ min a (v i)) init.1, init.2 || l.any (fun i ↦ decide (v i < 0))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  rw [hgen]; ext
  · change (List.finRange m).foldl (fun a i ↦ min a (v i)) (v ⟨0, hm⟩) =
      Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v
    have hmem : ∀ (l : List (Fin m)) (a : ℤ),
        (∀ x ∈ l, l.foldl (fun s i ↦ min s (v i)) a ≤ v x) ∧
        l.foldl (fun s i ↦ min s (v i)) a ≤ a ∧
        (l.foldl (fun s i ↦ min s (v i)) a = a ∨
          ∃ x ∈ l, l.foldl (fun s i ↦ min s (v i)) a = v x) := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a; simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih (min a (v x))
        refine ⟨fun y hy ↦ ?_, le_trans h2 (min_le_left _ _), ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_trans h2 (min_le_right _ _)
          · exact h1 y hy'
        · rcases h3 with heq | ⟨z, hz, heq⟩
          · rcases min_choice a (v x) with hmin | hmin
            · left; rw [heq, hmin]
            · right; exact ⟨x, by simp, by rw [heq, hmin]⟩
          · right; exact ⟨z, by simp [hz], heq⟩
    obtain ⟨h1, _, h3⟩ := hmem (List.finRange m) (v ⟨0, hm⟩)
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun i _ ↦ h1 i (List.mem_finRange i)
    · rcases h3 with heq | ⟨x, _, heq⟩
      · rw [heq]; exact Finset.inf'_le _ (Finset.mem_univ _)
      · rw [heq]; exact Finset.inf'_le _ (Finset.mem_univ _)
  · rw [Bool.false_or]
    by_cases hex : ∃ i : Fin m, v i < 0
    · rw [decide_eq_true hex, List.any_eq_true]
      obtain ⟨i, hi⟩ := hex; exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
    · rw [decide_eq_false hex, List.any_eq_false]
      intro i _; rw [decide_eq_true_eq]; exact fun hi ↦ hex ⟨i, hi⟩

theorem smallStepsBoundTrace_spec (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (smallStepsBoundTrace k hk v).val = smallStepsBound k hk v ∧
    (smallStepsBoundTrace k hk v).steps ≤ 4 * k := by
  dsimp only [smallStepsBoundTrace]
  rw [smallStepsBound_def]
  have hscan_val : (foldlCost (fun (acc : ℤ × Bool) i ↦
      ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩) (v ⟨0, by omega⟩, false)
      (List.finRange (k - 1))).val =
      (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v,
        decide (∃ i : Fin (k - 1), v i < 0)) := by
    rw [foldlCost_val]; exact foldl_min_decide (by omega) v
  have hscan_steps : (foldlCost (fun (acc : ℤ × Bool) i ↦
      ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩) (v ⟨0, by omega⟩, false)
      (List.finRange (k - 1))).steps = (k - 1) * 2 := by
    rw [foldlCost_steps_eq _ 2 (fun _ _ ↦ rfl), List.length_finRange]
  have hsum_val : ∀ (g : Fin (k - 1) → ℕ),
      (foldlCost (fun acc i ↦ ⟨acc + g i, 2⟩) 0 (List.finRange (k - 1))).val =
        ∑ i : Fin (k - 1), g i := fun g ↦ by
    rw [foldlCost_val]
    have hgen : ∀ (l : List (Fin (k - 1))) (init : ℕ),
        l.foldl (fun acc i ↦ acc + g i) init = init + (l.map g).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, Nat.add_assoc]
    rw [hgen, zero_add, Fin.sum_univ_def]
  have hsum_steps : ∀ (g : Fin (k - 1) → ℕ),
      (foldlCost (fun acc i ↦ ⟨acc + g i, 2⟩) 0 (List.finRange (k - 1))).steps = (k - 1) * 2 :=
    fun g ↦ by rw [foldlCost_steps_eq _ 2 (fun _ _ ↦ rfl), List.length_finRange]
  rw [hscan_val]
  by_cases hneg : ∃ i : Fin (k - 1), v i < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    rw [hsum_val (fun i ↦ (v i - Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v).toNat * k),
      hscan_steps, hsum_steps]
    exact ⟨rfl, by omega⟩
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsum_val (fun i ↦ (v i).toNat * k), hscan_steps, hsum_steps]
    refine ⟨?_, by omega⟩
    rw [← Finset.sum_mul, mul_comm]

/-- Instrumented dynamic-programming computation of `[x₀, x₁, …, x_N]` by summing the preceding `k`
values at each step `t = 2, …, N`. -/
def kbonacciTableTrace (k N : ℕ) : AlgTrace (ℕ → ℕ) :=
  match N with
  | 0 => ⟨fun _ ↦ 0, 0⟩
  | 1 => ⟨fun t ↦ if t = 1 then 1 else 0, 1⟩
  | t + 2 =>
    let prev := kbonacciTableTrace k (t + 1)
    let sumStep := foldlCost
      (fun acc r ↦ ⟨acc + if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0, 1⟩)
      0 (List.range k)
    ⟨Function.update prev.val (t + 2) sumStep.val, prev.steps + sumStep.steps⟩

theorem kbonacciTableTrace_spec (k N : ℕ) (hk : 2 ≤ k) :
    (∀ t ≤ N, (kbonacciTableTrace k N).val t = kbonacciNat k t) ∧
    (kbonacciTableTrace k N).steps ≤ k * N := by
  induction N with
  | zero =>
    refine ⟨fun t ht ↦ ?_, by simp [kbonacciTableTrace]⟩
    have : t = 0 := by omega
    subst this; simp [kbonacciTableTrace, kbonacciNat_zero hk]
  | succ N ih =>
    rcases N with _ | t
    · refine ⟨fun t ht ↦ ?_, by simp [kbonacciTableTrace]; omega⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · simp [kbonacciTableTrace, kbonacciNat_zero hk]
      · simp [kbonacciTableTrace, kbonacciNat_one (by omega : 1 ≤ k)]
    · simp only [kbonacciTableTrace]
      set prev := kbonacciTableTrace k (t + 1)
      have hfold_val : (foldlCost
          (fun acc r ↦ ⟨acc + if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0, 1⟩)
          0 (List.range k)).val =
          ∑ r ∈ Finset.range k, if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0 := by
        rw [foldlCost_val]
        have hgen : ∀ (l : List ℕ) (init : ℕ) (g : ℕ → ℕ),
            l.foldl (fun acc r ↦ acc + g r) init = init + (l.map g).sum := by
          intro l; induction l with
          | nil => intro init _; simp
          | cons x xs ihl => intro init g; simp [ihl, Nat.add_assoc]
        have hsum_range : ∀ (n : ℕ) (g : ℕ → ℕ),
            (List.map g (List.range n)).sum = ∑ r ∈ Finset.range n, g r := fun n g ↦ by
          induction n with
          | zero => simp
          | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
        rw [hgen, zero_add, hsum_range]
      have hfold_steps : (foldlCost
          (fun acc r ↦ ⟨acc + if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0, 1⟩)
          0 (List.range k)).steps = k := by
        rw [foldlCost_steps_eq _ 1 (fun _ _ ↦ rfl), List.length_range, mul_one]
      have hnext : (∑ r ∈ Finset.range k,
          if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0) = kbonacciNat k (t + 2) := by
        have hcast : ((kbonacciNat k (t + 2) : ℕ) : ℤ) =
            ∑ i ∈ Finset.Icc 1 k, kbonacci k ((t + 2 : ℤ) - i) := by
          rw [coe_kbonacciNat hk]
          exact_mod_cast kbonacci_recurrence (le_trans (by decide : 1 ≤ 2) hk) (t + 2 : ℤ)
        have hterm : ∀ r ∈ Finset.range k,
            ((if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0 : ℕ) : ℤ) =
              kbonacci k ((t + 2 : ℤ) - ((r + 1 : ℕ) : ℤ)) := fun r hr ↦ by
          rw [Finset.mem_range] at hr
          by_cases hle : r + 1 ≤ t + 2
          · rw [ite_eq_left hle, ih.1 (t + 2 - (r + 1)) (by omega), coe_kbonacciNat hk]
            congr 1; omega
          · rw [ite_eq_right hle, Nat.cast_zero]
            symm; exact kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
        have hbij : ∑ i ∈ Finset.Icc 1 k, kbonacci k ((t + 2 : ℤ) - i) =
            ∑ r ∈ Finset.range k, kbonacci k ((t + 2 : ℤ) - ((r + 1 : ℕ) : ℤ)) :=
          Finset.sum_bij (fun i _ ↦ i - 1)
            (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
            (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
            (fun r hr ↦ by
              rw [Finset.mem_range] at hr
              exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun i hi ↦ by rw [Finset.mem_Icc] at hi; congr 1; omega)
        rw [hbij] at hcast
        have hsum_int : ((∑ r ∈ Finset.range k,
            if r + 1 ≤ t + 2 then prev.val (t + 2 - (r + 1)) else 0 : ℕ) : ℤ) =
            (kbonacciNat k (t + 2) : ℤ) := by
          rw [hcast, Nat.cast_sum]; exact Finset.sum_congr rfl fun r hr ↦ hterm r hr
        exact_mod_cast hsum_int
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · by_cases hst : s = t + 2
        · subst hst; rw [Function.update_self, hfold_val, hnext]
        · rw [Function.update_of_ne hst]; exact ih.1 s (by omega)
      · rw [hfold_steps]; have := ih.2; nlinarith

private def natSubModTrace (n m : ℕ) (hm : 0 < m) : AlgTrace ℕ :=
  if h : m ≤ n then
    let sub := natSubModTrace (n - m) m hm
    ⟨sub.val, 1 + sub.steps⟩
  else ⟨n, 0⟩
termination_by n
decreasing_by omega

private lemma natSubModTrace_spec (n m : ℕ) (hm : 0 < m) :
    (natSubModTrace n m hm).val = n % m ∧ (natSubModTrace n m hm).steps = n / m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natSubModTrace]
    by_cases h : m ≤ n
    · rw [dite_eq_left h]
      have sub := ih (n - m) (by omega)
      dsimp only; rw [Nat.mod_eq_sub_mod h, Nat.div_eq_sub_div hm h]
      exact ⟨sub.1, by omega⟩
    · rw [dite_eq_right h]
      have hlt : n < m := by omega
      exact ⟨(Nat.mod_eq_of_lt hlt).symm, (Nat.div_eq_of_lt hlt).symm⟩

private def intAddModTrace (z : ℤ) (m : ℕ) (hm : 0 < m) : AlgTrace ℕ :=
  if hz : 0 ≤ z then ⟨z.toNat, 0⟩
  else
    let sub := intAddModTrace (z + m) m hm
    ⟨sub.val, 1 + sub.steps⟩
termination_by (-z).toNat
decreasing_by omega

private lemma intAddModTrace_spec (z : ℤ) (m : ℕ) (hm : 0 < m) (hz : z < m) :
    (intAddModTrace z m hm).val = (z % (m : ℤ)).toNat ∧
    (intAddModTrace z m hm).steps ≤ z.natAbs / m + 1 := by
  generalize hN : (-z).toNat = N
  induction N using Nat.strongRecOn generalizing z with
  | ind N ih =>
    rw [intAddModTrace]
    by_cases h0 : 0 ≤ z
    · rw [dite_eq_left h0]
      have hmod : z % (m : ℤ) = z := Int.emod_eq_of_lt h0 hz
      rw [hmod]; exact ⟨rfl, Nat.zero_le _⟩
    · rw [dite_eq_right h0]
      have hz_neg : z < 0 := by omega
      have hmod_step : (z + (m : ℤ)) % (m : ℤ) = z % (m : ℤ) := by
        rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
      by_cases hstep : 0 ≤ z + (m : ℤ)
      · have hmod : z % (m : ℤ) = z + (m : ℤ) := by
          rw [← hmod_step]; exact Int.emod_eq_of_lt hstep (by omega)
        have hstep_val : (intAddModTrace (z + m) m hm).val = (z + m).toNat := by
          rw [intAddModTrace, dite_eq_left hstep]
        have hstep_steps : (intAddModTrace (z + m) m hm).steps = 0 := by
          rw [intAddModTrace, dite_eq_left hstep]
        dsimp only; rw [hstep_val, hstep_steps, hmod]
        exact ⟨rfl, by simp⟩
      · have hsub := ih (-(z + m)).toNat (by omega) (z + m) (by omega) rfl
        rw [hmod_step] at hsub
        have hdiv : (z + m).natAbs / m + 1 = z.natAbs / m := by
          have h1 : (z + m).natAbs = z.natAbs - m := by omega
          rw [h1, ← Nat.div_eq_sub_div hm (by omega)]
        dsimp only; omega

/-- Instrumented modulo reduction of an integer `z` modulo `m > 0` by repeated subtraction or
addition of `m`. -/
def intModTrace (z : ℤ) (m : ℕ) (hm : 0 < m) : AlgTrace ℕ :=
  if 0 ≤ z then natSubModTrace z.toNat m hm
  else intAddModTrace z m hm

theorem intModTrace_spec (z : ℤ) (m : ℕ) (hm : 0 < m) :
    (intModTrace z m hm).val = (z % (m : ℤ)).toNat ∧
    (intModTrace z m hm).steps ≤ z.natAbs / m + 1 := by
  dsimp only [intModTrace]
  split_ifs with h0
  · obtain ⟨hv, hs⟩ := natSubModTrace_spec z.toNat m hm
    refine ⟨?_, ?_⟩
    · have hcast : ((z.toNat % m : ℕ) : ℤ) = z % (m : ℤ) := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg h0]
      rw [hv, ← hcast, Int.toNat_natCast]
    · have hnat : z.toNat = z.natAbs := by omega
      rw [hs, hnat]; omega
  · exact intAddModTrace_spec z m hm (by omega)

/-- Instrumented evaluation of `S_{j+2}(v)` using a precomputed `k`-bonacci table `tbl`:
dot-product loop over `Fin (k - 1)` followed by repeated-subtraction modulo `tbl (j + 2)`. -/
def kbonacciProjTrace (k : ℕ) (tbl : ℕ → ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : AlgTrace ℕ :=
  let dotLoop := foldlCost (fun acc (r : Fin (k - 1)) ↦
    ⟨acc + v r * (tbl (j + 1 - r.1) : ℤ), 1⟩) 0 (List.finRange (k - 1))
  let m := tbl (j + 2)
  if hm : 0 < m then
    let modRes := intModTrace dotLoop.val m hm
    ⟨modRes.val, dotLoop.steps + modRes.steps⟩
  else ⟨0, dotLoop.steps⟩

theorem kbonacciProjTrace_spec (k : ℕ) (hk : 2 ≤ k) {tbl : ℕ → ℕ} {j : ℕ}
    (htbl : ∀ t ≤ j + 2, tbl t = kbonacciNat k t) (v : Fin (k - 1) → ℤ) :
    (kbonacciProjTrace k tbl v j).val = (kbonacciProj k ((j : ℤ) + 2) v).toNat ∧
    (kbonacciProjTrace k tbl v j).steps ≤
      k + (kbonacciDot k ((j : ℤ) + 2) v).natAbs / kbonacciNat k (j + 2) := by
  dsimp only [kbonacciProjTrace]
  have hdot_val : (foldlCost (fun acc (r : Fin (k - 1)) ↦
      ⟨acc + v r * (tbl (j + 1 - r.1) : ℤ), 1⟩) 0 (List.finRange (k - 1))).val =
      kbonacciDot k ((j : ℤ) + 2) v := by
    rw [foldlCost_val]
    have hgen : ∀ (l : List (Fin (k - 1))) (init : ℤ) (g : Fin (k - 1) → ℤ),
        l.foldl (fun acc r ↦ acc + g r) init = init + (l.map g).sum := by
      intro l; induction l with
      | nil => intro init _; simp
      | cons x xs ih => intro init g; simp [ih, add_assoc]
    rw [hgen, zero_add, ← Fin.sum_univ_def, kbonacciDot_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    by_cases hle : r.1 ≤ j + 1
    · rw [htbl (j + 1 - r.1) (by omega), coe_kbonacciNat hk]; congr 1; omega
    · have h0 : j + 1 - r.1 = 0 := by omega
      rw [h0, htbl 0 (by omega), kbonacciNat_zero hk, Nat.cast_zero]
      symm; exact kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
  have hdot_steps : (foldlCost (fun acc (r : Fin (k - 1)) ↦
      ⟨acc + v r * (tbl (j + 1 - r.1) : ℤ), 1⟩) 0 (List.finRange (k - 1))).steps = k - 1 := by
    rw [foldlCost_steps_eq _ 1 (fun _ _ ↦ rfl), List.length_finRange, mul_one]
  have hm_eq : tbl (j + 2) = kbonacciNat k (j + 2) := htbl (j + 2) le_rfl
  have hm_pos : 0 < tbl (j + 2) := by rw [hm_eq]; exact kbonacciNat_pos hk (by omega)
  rw [dite_eq_left hm_pos, hdot_val, hdot_steps]
  have hmod := intModTrace_spec (kbonacciDot k ((j : ℤ) + 2) v) (tbl (j + 2)) hm_pos
  have hmod1 : (intModTrace (kbonacciDot k ((j : ℤ) + 2) v) (tbl (j + 2)) hm_pos).val =
      (kbonacciProj k ((j : ℤ) + 2) v).toNat := by
    rw [hmod.1, hm_eq, coe_kbonacciNat hk, Nat.cast_add, Nat.cast_ofNat, ← kbonacciProj_def]
  have hmod2 : (intModTrace (kbonacciDot k ((j : ℤ) + 2) v) (tbl (j + 2)) hm_pos).steps ≤
      (kbonacciDot k ((j : ℤ) + 2) v).natAbs / kbonacciNat k (j + 2) + 1 := by
    rw [← hm_eq]; exact hmod.2
  exact ⟨hmod1, by dsimp only; omega⟩

/-- Descending greedy pass over `t = j + 1` down to `2`, comparing `tbl t ≤ rem` and emitting
`Finsupp.single (j + 2 - t) 1` whenever `tbl t ≤ rem`. -/
def vecGreedyScanTrace (tbl : ℕ → ℕ) (j rem : ℕ) : ℕ → AlgTrace (ℕ →₀ ℕ)
  | 0 => ⟨0, 0⟩
  | 1 => ⟨0, 0⟩
  | t + 2 =>
    if tbl (t + 2) ≤ rem then
      let sub := vecGreedyScanTrace tbl j (rem - tbl (t + 2)) (t + 1)
      ⟨Finsupp.single (j - t) 1 + sub.val, 2 + sub.steps⟩
    else
      let sub := vecGreedyScanTrace tbl j rem (t + 1)
      ⟨sub.val, 1 + sub.steps⟩

private lemma vecGreedyScanTrace_steps_le (tbl : ℕ → ℕ) (j rem t : ℕ) :
    (vecGreedyScanTrace tbl j rem t).steps ≤ 2 * (t - 1) := by
  induction t using Nat.strongRecOn generalizing rem with
  | ind t ih =>
    rcases t with _ | _ | t
    · simp [vecGreedyScanTrace]
    · simp [vecGreedyScanTrace]
    · rw [vecGreedyScanTrace]; split_ifs
      · have := ih (t + 1) (by omega) (rem - tbl (t + 2)); dsimp; omega
      · have := ih (t + 1) (by omega) rem; dsimp; omega

private lemma vecGreedyScanTrace_apply {k : ℕ} (hk : 2 ≤ k) {tbl : ℕ → ℕ} {j m : ℕ}
    (hmj : m ≤ j + 1) (htbl : ∀ t ≤ m + 1, tbl t = kbonacciNat k t) :
    ∀ (rem : ℕ), rem < kbonacciNat k (m + 1) → ∀ (i : ℕ),
      (vecGreedyScanTrace tbl j rem m).val i =
        if j + 2 - m ≤ i ∧ i ≤ j then kbonacciGreedy k rem (j + 2 - i) else 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro rem hrem i
    rcases m with _ | _ | t
    · simp only [vecGreedyScanTrace, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · simp only [vecGreedyScanTrace, Finsupp.coe_zero, Pi.zero_apply]
      have hrem1 : rem < 1 := by simpa [kbonacciNat_two hk] using hrem
      have hr0 : rem = 0 := by omega
      subst hr0; simp [kbonacciGreedy_zero]
    · rw [vecGreedyScanTrace]
      have htbl_t : tbl (t + 2) = kbonacciNat k (t + 2) := htbl (t + 2) (by omega)
      have ht_le_j : t + 1 ≤ j := by omega
      have hrem_t3 : rem < kbonacciNat k (t + 3) := by
        simpa only [show t + 1 + 1 + 1 = t + 3 by omega] using hrem
      by_cases hle : tbl (t + 2) ≤ rem
      · rw [ite_eq_left hle]; dsimp only
        have hrem_pos : 0 < rem := by
          have := kbonacciNat_pos hk (n := t + 2) (by omega); omega
        have hmax_spec := maxKbonacciLe_spec hk hrem_pos
        have hmax_eq : maxKbonacciLe k rem = t + 2 := by
          apply le_antisymm
          · by_contra hgt
            have hlt : kbonacciNat k (t + 3) ≤ kbonacciNat k (maxKbonacciLe k rem) :=
              (kbonacciNat_strictMonoOn hk).le_iff_le (by change 2 ≤ t + 3; omega)
                (by change 2 ≤ maxKbonacciLe k rem; omega) |>.mpr (by omega)
            omega
          · by_contra hlt
            have hle' : kbonacciNat k (maxKbonacciLe k rem + 1) ≤ kbonacciNat k (t + 2) :=
              (kbonacciNat_strictMonoOn hk).le_iff_le (by change 2 ≤ maxKbonacciLe k rem + 1; omega)
                (by change 2 ≤ t + 2; omega) |>.mpr (by omega)
            omega
        have hrem'_lt : rem - tbl (t + 2) < kbonacciNat k (t + 2) := by
          have h2x := kbonacci_succ_le_two_mul hk (n := (t + 2 : ℤ)) (by omega)
          have hc1 := coe_kbonacciNat hk (t + 3)
          have hc2 := coe_kbonacciNat hk (t + 2)
          rw [show ((t + 3 : ℕ) : ℤ) = (t + 2 : ℤ) + 1 by push_cast; ring] at hc1
          rw [show ((t + 2 : ℕ) : ℤ) = (t + 2 : ℤ) by rfl] at hc2
          omega
        have ih_sub := ih (t + 1) (by omega) (by omega) (fun s hs ↦ htbl s (by omega))
          (rem - tbl (t + 2)) hrem'_lt i
        rw [Finsupp.add_apply, Finsupp.single_apply, ih_sub,
          kbonacciGreedy_pos hk hrem_pos, hmax_eq, ← htbl_t, Finsupp.add_apply,
          Finsupp.single_apply]
        by_cases hit : j - t = i
        · have hij : j + 2 - (t + 2) ≤ i ∧ i ≤ j := by omega
          have hnot_sub : ¬ (j + 2 - (t + 1) ≤ i ∧ i ≤ j) := by omega
          have hidx : j + 2 - i = t + 2 := by omega
          have hsupp_lt : ∀ s ∈ (kbonacciGreedy k (rem - tbl (t + 2))).support, s ≤ t + 1 := by
            by_cases hrem0 : rem - tbl (t + 2) = 0
            · simp [hrem0]
            · rw [supp_le_iff_kZeckendorfEval_lt hk (by omega)
                (kbonacciGreedy_spec hk (rem - tbl (t + 2))).1,
                (kbonacciGreedy_spec hk (rem - tbl (t + 2))).2]; exact hrem'_lt
          have hzero : kbonacciGreedy k (rem - tbl (t + 2)) (t + 2) = 0 := by
            by_contra hne
            have := hsupp_lt (t + 2) (Finsupp.mem_support_iff.mpr hne); omega
          rw [ite_eq_left hit, ite_eq_right hnot_sub, ite_eq_left hij, hidx, ite_eq_left rfl,
            hzero]
        · have hne_t : t + 2 ≠ j + 2 - i := fun h ↦ hit (by omega)
          have hcond_eq : (j + 2 - (t + 1) ≤ i ∧ i ≤ j) ↔ (j + 2 - (t + 2) ≤ i ∧ i ≤ j) := by
            omega
          by_cases hir : j + 2 - (t + 2) ≤ i ∧ i ≤ j
          · rw [ite_eq_right hit, ite_eq_left (hcond_eq.mpr hir), ite_eq_left hir,
              ite_eq_right hne_t, zero_add]
          · rw [ite_eq_right hit, ite_eq_right (mt hcond_eq.mp hir), ite_eq_right hir]
      · rw [ite_eq_right hle]; dsimp only
        have hrem'_lt : rem < kbonacciNat k (t + 2) := by omega
        have ih_sub := ih (t + 1) (by omega) (by omega) (fun s hs ↦ htbl s (by omega))
          rem hrem'_lt i
        rw [ih_sub]
        by_cases hit : i = j - t
        · have hij : j + 2 - (t + 2) ≤ i ∧ i ≤ j := by omega
          have hnot_sub : ¬ (j + 2 - (t + 1) ≤ i ∧ i ≤ j) := by omega
          have hsupp_lt : ∀ s ∈ (kbonacciGreedy k rem).support, s ≤ t + 1 := by
            by_cases hrem0 : rem = 0
            · simp [hrem0]
            · rw [supp_le_iff_kZeckendorfEval_lt hk (by omega) (kbonacciGreedy_spec hk rem).1,
                (kbonacciGreedy_spec hk rem).2]; exact hrem'_lt
          have hzero : kbonacciGreedy k rem (j + 2 - i) = 0 := by
            by_contra hne
            have := hsupp_lt (j + 2 - i) (Finsupp.mem_support_iff.mpr hne); omega
          rw [ite_eq_right hnot_sub, ite_eq_left hij, hzero]
        · have hcond_eq : (j + 2 - (t + 1) ≤ i ∧ i ≤ j) ↔ (j + 2 - (t + 2) ≤ i ∧ i ≤ j) := by
            omega
          by_cases hir : j + 2 - (t + 2) ≤ i ∧ i ≤ j
          · rw [ite_eq_left (hcond_eq.mpr hir), ite_eq_left hir]
          · rw [ite_eq_right (mt hcond_eq.mp hir), ite_eq_right hir]

/-- Instrumented vector Zeckendorf greedy algorithm (`vecZeckendorfGreedy`): builds the
`k`-bonacci table up to `j + 2`, evaluates `S_{j+2}(v)` by dot product and repeated subtraction,
and scans `t = j + 1` down to `2` greedily. -/
def vecGreedyTrace (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : AlgTrace (ℕ →₀ ℕ) :=
  let tbl := kbonacciTableTrace k (j + 2)
  let proj := kbonacciProjTrace k tbl.val v j
  let scan := vecGreedyScanTrace tbl.val j proj.val (j + 1)
  ⟨scan.val, tbl.steps + proj.steps + scan.steps⟩

theorem vecGreedyTrace_spec {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    (vecGreedyTrace k v j).val = vecZeckendorfGreedy k v j := by
  dsimp only [vecGreedyTrace]
  have htbl := (kbonacciTableTrace_spec k (j + 2) hk).1
  have hproj := (kbonacciProjTrace_spec k hk htbl v).1
  have hrem_lt : (kbonacciProjTrace k (kbonacciTableTrace k (j + 2)).val v j).val <
      kbonacciNat k ((j + 1) + 1) := by
    rw [hproj, show (j + 1) + 1 = j + 2 by omega]
    have hpos : (0 : ℤ) < kbonacci k ((j : ℤ) + 2) := kbonacci_pos hk (by omega)
    have hlt_int : kbonacciProj k ((j : ℤ) + 2) v < kbonacci k ((j : ℤ) + 2) := by
      rw [kbonacciProj_def]; exact Int.emod_lt_of_pos _ hpos
    have hnn : 0 ≤ kbonacciProj k ((j : ℤ) + 2) v := by
      rw [kbonacciProj_def]; exact Int.emod_nonneg _ hpos.ne'
    have hc : ((kbonacciProj k ((j : ℤ) + 2) v).toNat : ℤ) < (kbonacciNat k (j + 2) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn, coe_kbonacciNat hk]; exact_mod_cast hlt_int
    exact_mod_cast hc
  ext i
  rw [vecGreedyScanTrace_apply hk le_rfl (fun t ht ↦ htbl t (by omega)) _ hrem_lt i,
    vecZeckendorfGreedy_apply, hproj, show j + 2 - (j + 1) = 1 by omega]

theorem vecGreedyTrace_steps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    (vecGreedyTrace k v j).steps ≤
      k * (j + 2) + (k + (kbonacciDot k ((j : ℤ) + 2) v).natAbs / kbonacciNat k (j + 2)) +
        2 * j := by
  dsimp only [vecGreedyTrace]
  have htbl := kbonacciTableTrace_spec k (j + 2) hk
  have hproj := (kbonacciProjTrace_spec k hk htbl.1 v).2
  have hscan := vecGreedyScanTrace_steps_le (kbonacciTableTrace k (j + 2)).val j
    (kbonacciProjTrace k (kbonacciTableTrace k (j + 2)).val v j).val (j + 1)
  rw [show j + 1 - 1 = j by omega] at hscan
  omega

/-- Instrumented Small Steps algorithm: computes `j_{ssb}` and executes `vecGreedyTrace`. -/
def smallStepsAlgTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : AlgTrace (ℕ →₀ ℕ) :=
  let b := smallStepsBoundTrace k hk v
  let g := vecGreedyTrace k v b.val
  ⟨g.val, b.steps + g.steps⟩

theorem smallStepsAlgTrace_val {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    (smallStepsAlgTrace k hk v).val = satisfyingRep k hk v := by
  dsimp only [smallStepsAlgTrace]
  rw [vecGreedyTrace_spec hk, (smallStepsBoundTrace_spec k hk v).1]
  exact vecZeckendorfGreedy_smallStepsBound hk hv

theorem smallStepsAlgTrace_steps_eq (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (smallStepsAlgTrace k hk v).steps =
      (smallStepsBoundTrace k hk v).steps +
        (vecGreedyTrace k v (smallStepsBoundTrace k hk v).val).steps := by rfl

end Papers.arxiv_2510_15923

end

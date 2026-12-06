module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Sandhya M.
   L., Meaza Bogale, "Common Fixed Points via Rational φ-Contractive Conditions in Orbitally
   Complete Metric Spaces", arXiv:2509.06960v1, https://arxiv.org/abs/2509.06960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06960.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Common Fixed Point Theorems via Rational $\varphi$-Contractive Conditions

This module formalizes the main common fixed point theorems for three selfmaps, a pair of
selfmaps, and a sequence of selfmaps under rational $\varphi$-contractive conditions, reciprocal
continuity, and compatibility (or compatibility of type $(A)$) in orbitally complete metric
spaces, together with the motivating theorems of Jaggi and Phaneendra–Swatmaram.

## Main declarations

- `IsReciprocalContinuous.symm`, `IsCompatible.symm`: symmetry of reciprocal continuity and
  compatibility.
- `IsRationalPhiContractive.cauchySeq_orbit`: every $(S, T, A)$-orbit image sequence
  $\{A x_{n+1}\}$ under a rational $\varphi$-contractive triple is Cauchy.
- `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatible`: existence and uniqueness
  of a common fixed point of $(S, T, A)$ under $(S, T, A)$-orbital completeness, reciprocal
  continuity, and compatibility.
- `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatibleTypeA`: existence and
  uniqueness of a common fixed point of $(S, T, A)$ under $(S, T, A)$-orbital completeness,
  reciprocal continuity, and compatibility of type $(A)$.
- `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatible`,
  `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatibleTypeA`: convergence of the
  orbit sequence $\{A x_{n+1}\}$ to the unique common fixed point $u$ in the closure of the
  $(S, T, A)$-orbit set.
- `IsRationalPhiContractive₂.existsUnique_commonFixedPt`: two-map specialization ($S = T$)
  under compatibility or compatibility of type $(A)$.
- `IsRationalPhiContractive.existsUnique_commonFixedPt_seq`: extension to a sequence of
  selfmaps $\{S_j\}_{j \in \mathbb{N}}$ and $A$.
- `phaneendra_swatmaram_thm_1_5`, `jaggi_thm_1_1`: the motivating common fixed point theorems of
  Phaneendra–Swatmaram and Jaggi.
- `IsRationalPhiContractiveProd.cauchySeq_orbit`, `singleNumerator_not_commonFixedPt`,
  `note_3_8_counterexample`: product-form orbit Cauchy lemma (with coincidence) and counterexamples
  for missing numerator/coincidence clauses.

## Source correspondence

- Source: `Orbitally_complete_metric_spaces.tex` (`arXiv:2509.06960v1`)
- Section 1 (`INTRODUCTION`):
  - Theorem 1.1, Eq. (1.1): `jaggi_thm_1_1`
  - Theorem 1.2, Eq. (1.2): `phaneendra_swatmaram_thm_1_5`
- Section 3 (`MAIN RESULTS`):
  - Lemma 3.1: `IsRationalPhiContractive.cauchySeq_orbit`
  - Theorem 3.2: `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatible`
  - Theorem 3.3: `IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatibleTypeA`
  - Remark 3.4: `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatible`,
    `IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatibleTypeA`
  - Corollary 3.5: `IsRationalPhiContractive₂.existsUnique_commonFixedPt`
  - Corollary 3.6: `IsRationalPhiContractive.existsUnique_commonFixedPt_seq`
-/

namespace Papers.arxiv_2509_06960

public section

open Filter Set

section Symmetry

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- Reciprocal continuity is symmetric in the two selfmaps. -/
theorem IsReciprocalContinuous.symm {A S : X → X} (h : IsReciprocalContinuous A S) :
    IsReciprocalContinuous S A :=
  isReciprocalContinuous_iff.mpr fun x t hxS hxA ↦
    ⟨(isReciprocalContinuous_iff.mp h x t hxA hxS).2,
     (isReciprocalContinuous_iff.mp h x t hxA hxS).1⟩

/-- Compatibility is symmetric in the two selfmaps. -/
theorem IsCompatible.symm {A S : X → X} (h : IsCompatible A S) :
    IsCompatible S A :=
  isCompatible_iff.mpr fun x t hxS hxA ↦ by
    simpa only [dist_comm] using isCompatible_iff.mp h x t hxA hxS

end Symmetry

section MainTheorems

universe u

variable {X : Type u} [MetricSpace X]

omit [MetricSpace X] in
private lemma orbit_step_eq_of_apply_eq {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (heq_of : ∀ {p q : X}, A p = A q → S p = T q)
    {n : ℕ} (heq : A (x (n + 1)) = A (x (n + 2))) :
    A (x (n + 2)) = A (x (n + 3)) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · subst hk
    have h2 : A (x (2 * k + 2)) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two k
    have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
    rw [h2, h3, heq_of heq.symm]
  · subst hk
    have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
    have h4 : A (x (2 * k + 4)) = T (x (2 * k + 3)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_two (k + 1)
    have hidx : (2 * k + 1) + 2 = 2 * k + 3 := by omega
    rw [hidx, h3, h4, heq_of heq]

omit [MetricSpace X] in
private lemma orbit_eventually_const_of_apply_eq {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (heq_of : ∀ {p q : X}, A p = A q → S p = T q)
    {k : ℕ} (heq : A (x (k + 1)) = A (x (k + 2))) :
    ∀ m ≥ k, A (x (m + 1)) = A (x (k + 1)) := by
  have hstep : ∀ d : ℕ, A (x (k + d + 1)) = A (x (k + 1)) ∧
      A (x (k + d + 2)) = A (x (k + 1)) := by
    intro d
    induction d with
    | zero => exact ⟨rfl, heq.symm⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      have hnext := orbit_step_eq_of_apply_eq hx heq_of (ih.1.trans ih.2.symm)
      simpa [Nat.add_assoc] using hnext.symm.trans ih.2
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (hstep d).1

private lemma orbit_eventually_const_of_eq {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) {k : ℕ}
    (heq : A (x (k + 1)) = A (x (k + 2))) :
    ∀ m ≥ k, A (x (m + 1)) = A (x (k + 1)) :=
  orbit_eventually_const_of_apply_eq hx (fun hpq ↦ h.eq_of_apply_eq hpq) heq

private lemma contractive_le_of_le_max {φ : ℝ → ℝ} (hφ : IsControlFunction φ)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ φ (max a b)) :
    b ≤ φ a := by
  rcases le_or_gt b a with hba | hab
  · rwa [max_eq_left hba] at hle
  · rw [max_eq_right (le_of_lt hab)] at hle
    exact absurd hle (not_le_of_gt (hφ.apply_lt_self hb))

private lemma orbit_step_dist_le {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (hne : ∀ k : ℕ, A (x (k + 1)) ≠ A (x (k + 2)))
    (n : ℕ) :
    dist (A (x (n + 2))) (A (x (n + 3))) ≤ φ (dist (A (x (n + 1))) (A (x (n + 2)))) := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · subst hk
    have h2 : A (x (2 * k + 2)) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two k
    have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
    have hne1 : A (x (2 * k + 2)) ≠ A (x (2 * k + 1)) := (hne (2 * k)).symm
    have hdne : dist (A (x (2 * k + 1))) (A (x (2 * k + 2))) ≠ 0 :=
      dist_ne_zero.mpr (hne (2 * k))
    have hle := h.dist_le hne1
    rw [← h3, ← h2, dist_comm (A (x (2 * k + 3))) (A (x (2 * k + 2)))] at hle
    rw [rationalContractiveExpr_def, ← h3, ← h2, dist_self, zero_mul, zero_div,
      dist_comm (A (x (2 * k + 2))) (A (x (2 * k + 1))),
      mul_div_cancel_right₀ _ hdne, max_eq_left dist_nonneg] at hle
    exact contractive_le_of_le_max hφ (dist_pos.mpr (hne (2 * k + 1))) hle
  · subst hk
    have h2 : A (x (2 * k + 2)) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two k
    have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
    have h4 : A (x (2 * k + 4)) = T (x (2 * k + 3)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_two (k + 1)
    have hne1 : A (x (2 * k + 2)) ≠ A (x (2 * k + 3)) := hne (2 * k + 1)
    have hdne : dist (A (x (2 * k + 2))) (A (x (2 * k + 3))) ≠ 0 := dist_ne_zero.mpr hne1
    have hle := h.dist_le hne1
    rw [← h3, ← h4] at hle
    rw [rationalContractiveExpr_def, ← h3, ← h4, dist_self, mul_zero, zero_div,
      mul_div_cancel_left₀ _ hdne, max_eq_left dist_nonneg] at hle
    have hpos : 0 < dist (A (x (2 * k + 3))) (A (x (2 * k + 4))) := by
      simpa [Nat.add_assoc] using dist_pos.mpr (hne (2 * k + 2))
    simpa [Nat.add_assoc] using contractive_le_of_le_max hφ hpos hle

private lemma tendsto_step_zero_of_control {φ : ℝ → ℝ} (hφ : IsControlFunction φ)
    {u : ℕ → X} (h0 : u 0 ≠ u 1)
    (hstep_le : ∀ n : ℕ, dist (u (n + 1)) (u (n + 2)) ≤ φ (dist (u n) (u (n + 1)))) :
    Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (nhds 0) := by
  set d₀ : ℝ := dist (u 0) (u 1)
  have hd₀ : 0 < d₀ := dist_pos.mpr h0
  have hiter : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤ (φ^[n]) d₀ := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      calc dist (u (n + 1)) (u (n + 2))
          ≤ φ (dist (u n) (u (n + 1))) := hstep_le n
        _ ≤ φ ((φ^[n]) d₀) :=
          hφ.monotoneOn dist_nonneg (hφ.iterate_nonneg n (le_of_lt hd₀)) ih
        _ = (φ^[n + 1]) d₀ := (Function.iterate_succ_apply' φ n d₀).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hφ.tendsto_iterate_of_pos hd₀) (fun _ ↦ dist_nonneg) hiter

private lemma orbit_step_dist_tendsto {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (hne : ∀ k : ℕ, A (x (k + 1)) ≠ A (x (k + 2))) :
    Tendsto (fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))) atTop (nhds 0) :=
  tendsto_step_zero_of_control (isRationalPhiContractive_iff.mp h).1 (hne 0)
    (orbit_step_dist_le h hx hne)

private lemma cauchySeq_of_even_subseq {A : X → X} {x : ℕ → X}
    (heven : CauchySeq (fun n ↦ A (x (2 * n + 1))))
    (hstep : Tendsto (fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))) atTop (nhds 0)) :
    CauchySeq (fun n ↦ A (x (n + 1))) := by
  rw [Metric.cauchySeq_iff] at heven ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (ε / 3) (by linarith)
  refine ⟨2 * max N₁ N₂, fun p hp q hq ↦ ?_⟩
  have hhalf : ∀ r : ℕ, 2 * max N₁ N₂ ≤ r →
      N₁ ≤ r / 2 ∧ dist (A (x (r + 1))) (A (x (2 * (r / 2) + 1))) < ε / 3 := by
    intro r hr
    have hdiv : max N₁ N₂ ≤ r / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa [Nat.mul_comm] using hr)
    refine ⟨le_trans (le_max_left _ _) hdiv, ?_⟩
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' r
    · subst hk
      have h2k : (2 * k) / 2 = k := by omega
      rw [h2k, dist_self]
      linarith
    · subst hk
      have hk' : N₂ ≤ 2 * k := le_trans (le_trans (le_max_right _ _) hdiv) (by omega)
      have h2k : (2 * k + 1) / 2 = k := by omega
      rw [h2k, dist_comm]
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := A (x (2 * k + 1)))
        (y := A (x (2 * k + 2))))] using hN₂ (2 * k) hk'
  obtain ⟨hpN, hpdist⟩ := hhalf p hp
  obtain ⟨hqN, hqdist⟩ := hhalf q hq
  calc dist (A (x (p + 1))) (A (x (q + 1)))
      ≤ dist (A (x (p + 1))) (A (x (2 * (p / 2) + 1))) +
          dist (A (x (2 * (p / 2) + 1))) (A (x (2 * (q / 2) + 1))) +
          dist (A (x (2 * (q / 2) + 1))) (A (x (q + 1))) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (A (x (2 * (q / 2) + 1))) (A (x (q + 1)))]
        linarith [hN₁ (p / 2) hpN (q / 2) hqN]
    _ = ε := by ring

private lemma exists_bad_odd_subseq_indices {A : X → X} {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))) atTop (nhds 0))
    (hnot : ¬ CauchySeq (fun n ↦ A (x (2 * n + 1)))) :
    ∃ (ε : ℝ) (n m : ℕ → ℕ), 0 < ε ∧ (∀ k : ℕ, n k < m k) ∧
      Tendsto (fun k ↦ 2 * n k) atTop atTop ∧
      Tendsto (fun k ↦ 2 * m k) atTop atTop ∧
      Tendsto (fun k ↦ 2 * n k + 1) atTop atTop ∧
      Tendsto (fun k ↦ dist (A (x (2 * m k + 1))) (A (x (2 * n k + 1)))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (A (x (2 * m k + 1))) (A (x (2 * n k + 2)))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2)))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (A (x (2 * m k + 1))) (A (x (2 * n k + 3)))) atTop (nhds ε) := by
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  let y : ℕ → X := fun n ↦ A (x (2 * n + 1))
  let d : ℕ → ℝ := fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))
  have hex' : ∀ k : ℕ, ∃ n > k, ∃ m > n, ε ≤ dist (y m) (y n) := by
    intro k
    obtain ⟨p, hp, q, hq, hdist⟩ := hex (k + 1)
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact ⟨p, by omega, q, hpq, by rwa [dist_comm]⟩
    · simp at hdist; linarith
    · exact ⟨q, by omega, p, hqp, hdist⟩
  classical
  let n : ℕ → ℕ := fun k ↦ Classical.choose (hex' k)
  have hn_gt : ∀ k : ℕ, k < n k := fun k ↦ (Classical.choose_spec (hex' k)).1
  have hm_ex : ∀ k : ℕ, ∃ m : ℕ, n k < m ∧ ε ≤ dist (y m) (y (n k)) :=
    fun k ↦ (Classical.choose_spec (hex' k)).2
  let m : ℕ → ℕ := fun k ↦ Nat.find (hm_ex k)
  have hm_gt : ∀ k : ℕ, n k < m k := fun k ↦ (Nat.find_spec (hm_ex k)).1
  have hm_ge : ∀ k : ℕ, ε ≤ dist (y (m k)) (y (n k)) :=
    fun k ↦ (Nat.find_spec (hm_ex k)).2
  have hm_prev : ∀ k : ℕ, dist (y (m k - 1)) (y (n k)) < ε := by
    intro k
    have h1 : 1 ≤ m k := Nat.one_le_of_lt (hm_gt k)
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt (hm_gt k)) with heq | hlt
    · rw [← heq, dist_self]; exact hε
    · have hmin := Nat.find_min (hm_ex k) (Nat.sub_lt h1 zero_lt_one)
      push Not at hmin
      exact hmin hlt
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ le_trans hk (le_of_lt (hn_gt k))⟩
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦
      le_trans hk (le_of_lt (lt_trans (hn_gt k) (hm_gt k)))⟩
  have hstep_sub : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      Tendsto (fun k ↦ d (f k)) atTop (nhds 0) :=
    fun f hf ↦ hstep.comp hf
  have hlim1 : Tendsto (fun k ↦ dist (y (m k)) (y (n k))) atTop (nhds ε) := by
    have hup : ∀ k : ℕ, dist (y (m k)) (y (n k)) ≤
        d (2 * m k - 1) + d (2 * m k - 2) + ε := by
      intro k
      have h1 : 1 ≤ m k := Nat.one_le_of_lt (hm_gt k)
      have hidx1 : (2 * m k - 1) + 1 = 2 * m k := by omega
      have hidx2 : (2 * m k - 1) + 2 = 2 * m k + 1 := by omega
      have hidx3 : (2 * m k - 2) + 1 = 2 * (m k - 1) + 1 := by omega
      have hidx4 : (2 * m k - 2) + 2 = 2 * m k := by omega
      have hd1 : dist (y (m k)) (A (x (2 * m k))) = d (2 * m k - 1) := by
        dsimp [y, d]; rw [hidx1, hidx2, dist_comm]
      have hd2 : dist (A (x (2 * m k))) (y (m k - 1)) = d (2 * m k - 2) := by
        dsimp [y, d]; rw [hidx3, hidx4, dist_comm]
      calc dist (y (m k)) (y (n k))
          ≤ dist (y (m k)) (A (x (2 * m k))) +
              dist (A (x (2 * m k))) (y (m k - 1)) +
              dist (y (m k - 1)) (y (n k)) := dist_triangle4 _ _ _ _
        _ ≤ d (2 * m k - 1) + d (2 * m k - 2) + ε := by
            rw [hd1, hd2]; linarith [hm_prev k]
    have htop1 : Tendsto (fun k ↦ 2 * m k - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ by
        obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hm_top (N + 1)
        exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
    have htop2 : Tendsto (fun k ↦ 2 * m k - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ by
        obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hm_top (N + 1)
        exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
    have hrhs : Tendsto (fun k ↦ d (2 * m k - 1) + d (2 * m k - 2) + ε) atTop (nhds ε) := by
      simpa using ((hstep_sub _ htop1).add (hstep_sub _ htop2)).add tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hm_ge hup
  have h2n_top : Tendsto (fun k ↦ 2 * n k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hn_top N
      exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
  have h2m_top : Tendsto (fun k ↦ 2 * m k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hm_top N
      exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
  have h2n1_top : Tendsto (fun k ↦ 2 * n k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hn_top N
      exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩
  have hlim2 : Tendsto (fun k ↦ dist (y (m k)) (A (x (2 * n k + 2)))) atTop (nhds ε) := by
    have hdiff : Tendsto (fun k ↦ dist (y (m k)) (A (x (2 * n k + 2))) -
        dist (y (m k)) (y (n k))) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ by
          rw [Real.dist_eq, sub_zero, dist_comm (y (m k)) (A (x (2 * n k + 2))),
            dist_comm (y (m k)) (y (n k))]
          exact (abs_dist_sub_le (A (x (2 * n k + 2))) (y (n k)) (y (m k))).trans_eq
            (dist_comm _ _))
        (hstep_sub _ h2n_top)
    simpa using hdiff.add hlim1
  have hlim3 : Tendsto (fun k ↦ dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))))
      atTop (nhds ε) := by
    have hdiff : Tendsto (fun k ↦ dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) -
        dist (y (m k)) (A (x (2 * n k + 2)))) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ by
          rw [Real.dist_eq, sub_zero]
          exact (abs_dist_sub_le (A (x (2 * m k + 2))) (y (m k)) (A (x (2 * n k + 2)))).trans_eq
            (dist_comm _ _))
        (hstep_sub _ h2m_top)
    simpa using hdiff.add hlim2
  have hlim4 : Tendsto (fun k ↦ dist (y (m k)) (A (x (2 * n k + 3)))) atTop (nhds ε) := by
    have hdiff : Tendsto (fun k ↦ dist (y (m k)) (A (x (2 * n k + 3))) -
        dist (y (m k)) (A (x (2 * n k + 2)))) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ by
          rw [Real.dist_eq, sub_zero, dist_comm (y (m k)) (A (x (2 * n k + 3))),
            dist_comm (y (m k)) (A (x (2 * n k + 2)))]
          exact (abs_dist_sub_le (A (x (2 * n k + 3))) (A (x (2 * n k + 2))) (y (m k))).trans_eq
            (dist_comm _ _))
        (hstep_sub _ h2n1_top)
    simpa using hdiff.add hlim2
  exact ⟨ε, n, m, hε, hm_gt, h2n_top, h2m_top, h2n1_top, hlim1, hlim2, hlim3, hlim4⟩

private lemma cauchySeq_orbit_odd_subseq {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (hne : ∀ k : ℕ, A (x (k + 1)) ≠ A (x (k + 2))) :
    CauchySeq (fun n ↦ A (x (2 * n + 1))) := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  have hstep : Tendsto (fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))) atTop (nhds 0) :=
    orbit_step_dist_tendsto h hx hne
  by_contra hcauchy
  obtain ⟨ε, n, m, hε, _, h2n_top, h2m_top, h2n1_top, hlim1, hlim2, hlim3, hlim4⟩ :=
    exists_bad_odd_subseq_indices hstep hcauchy
  let y : ℕ → X := fun n ↦ A (x (2 * n + 1))
  let d : ℕ → ℝ := fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))
  have hstep_sub : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      Tendsto (fun k ↦ d (f k)) atTop (nhds 0) :=
    fun f hf ↦ hstep.comp hf
  have hev_pos : ∀ᶠ k in atTop, 0 < dist (y (m k)) (A (x (2 * n k + 2))) :=
    (tendsto_order.mp hlim2).1 (ε / 2) (half_lt_self hε) |>.mono
      fun _ hk ↦ lt_trans (half_pos hε) hk
  have hM_tendsto : Tendsto
      (fun k ↦ rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1)))
      atTop (nhds ε) := by
    have hrew : ∀ k : ℕ, rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1)) =
        max (dist (y (m k)) (A (x (2 * n k + 2))))
          (max (d (2 * n k + 1) * d (2 * m k) / dist (y (m k)) (A (x (2 * n k + 2))))
               (dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
                  dist (y (m k)) (A (x (2 * n k + 3))) /
                  dist (y (m k)) (A (x (2 * n k + 2))))) := by
      intro k
      have hS : S (x (2 * n k + 2)) = A (x (2 * n k + 3)) := by
        simpa [Nat.mul_add, Nat.add_assoc] using (hx.apply_two_mul_add_one (n k + 1)).symm
      have hT : T (x (2 * m k + 1)) = A (x (2 * m k + 2)) :=
        (hx.apply_two_mul_add_two (m k)).symm
      rw [rationalContractiveExpr_def, hS, hT]
      dsimp [y, d]
      rw [dist_comm (A (x (2 * n k + 2))) (A (x (2 * m k + 1))),
        dist_comm (A (x (2 * n k + 2))) (A (x (2 * m k + 2)))]
    simp_rw [hrew]
    have hterm2 : Tendsto (fun k ↦ d (2 * n k + 1) * d (2 * m k) /
        dist (y (m k)) (A (x (2 * n k + 2)))) atTop (nhds 0) := by
      rw [show (0 : ℝ) = 0 * 0 / ε by simp]
      exact ((hstep_sub _ h2n1_top).mul (hstep_sub _ h2m_top)).div hlim2 (ne_of_gt hε)
    have hterm3 : Tendsto (fun k ↦ dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
        dist (y (m k)) (A (x (2 * n k + 3))) /
        dist (y (m k)) (A (x (2 * n k + 2)))) atTop (nhds ε) := by
      rw [show ε = ε * ε / ε by exact (mul_div_cancel_right₀ ε (ne_of_gt hε)).symm]
      exact (hlim3.mul hlim4).div hlim2 (ne_of_gt hε)
    simpa [max_eq_right (le_of_lt hε), max_self] using hlim2.max (hterm2.max hterm3)
  have hφM_tendsto : Tendsto
      (fun k ↦ φ (rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1))))
      atTop (nhds (φ ε)) :=
    (hφ.continuousOn ε (le_of_lt hε)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_tendsto
        (Eventually.of_forall fun _ ↦ rationalContractiveExpr_nonneg _ _ _ _ _))
  have hev_bound : ∀ᶠ k in atTop, dist (y (m k)) (y (n k)) ≤
      d (2 * m k) + φ (rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1))) +
        d (2 * n k + 1) + d (2 * n k) := by
    refine hev_pos.mono fun k hkpos ↦ ?_
    have hne_pair : A (x (2 * n k + 2)) ≠ A (x (2 * m k + 1)) :=
      Ne.symm (dist_pos.mp hkpos)
    have hS : S (x (2 * n k + 2)) = A (x (2 * n k + 3)) := by
      simpa [Nat.mul_add, Nat.add_assoc] using (hx.apply_two_mul_add_one (n k + 1)).symm
    have hT : T (x (2 * m k + 1)) = A (x (2 * m k + 2)) :=
      (hx.apply_two_mul_add_two (m k)).symm
    have hcontr := h.dist_le hne_pair
    rw [hS, hT, dist_comm (A (x (2 * n k + 3))) (A (x (2 * m k + 2)))] at hcontr
    calc dist (y (m k)) (y (n k))
        ≤ dist (y (m k)) (A (x (2 * m k + 2))) +
            dist (A (x (2 * m k + 2))) (A (x (2 * n k + 3))) +
            dist (A (x (2 * n k + 3))) (A (x (2 * n k + 2))) +
            dist (A (x (2 * n k + 2))) (y (n k)) := by
          linarith [dist_triangle4 (y (m k)) (A (x (2 * m k + 2)))
            (A (x (2 * n k + 3))) (A (x (2 * n k + 2))),
            dist_triangle (y (m k)) (A (x (2 * n k + 2))) (y (n k))]
      _ ≤ d (2 * m k) + φ (rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1))) +
            d (2 * n k + 1) + d (2 * n k) := by
          have hd_m : dist (y (m k)) (A (x (2 * m k + 2))) = d (2 * m k) := rfl
          have hd_n1 : dist (A (x (2 * n k + 3))) (A (x (2 * n k + 2))) = d (2 * n k + 1) :=
            dist_comm _ _
          have hd_n0 : dist (A (x (2 * n k + 2))) (y (n k)) = d (2 * n k) := dist_comm _ _
          linarith
  have hrhs_tendsto : Tendsto (fun k ↦ d (2 * m k) +
      φ (rationalContractiveExpr S T A (x (2 * n k + 2)) (x (2 * m k + 1))) +
      d (2 * n k + 1) + d (2 * n k)) atTop (nhds (φ ε)) := by
    simpa using (((hstep_sub _ h2m_top).add hφM_tendsto).add
      (hstep_sub _ h2n1_top)).add (hstep_sub _ h2n_top)
  have hfinal : ε ≤ φ ε := le_of_tendsto_of_tendsto hlim1 hrhs_tendsto hev_bound
  linarith [hφ.apply_lt_self hε]

/-- Along any $(S, T, A)$-orbit of a rational $\varphi$-contractive triple, the image sequence
$\{A x_{n+1}\}$ is Cauchy. -/
theorem IsRationalPhiContractive.cauchySeq_orbit {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) :
    CauchySeq (fun n ↦ A (x (n + 1))) := by
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    have hev : ∀ᶠ n in atTop, A (x (n + 1)) = A (x (k + 1)) :=
      eventually_atTop.mpr ⟨k, orbit_eventually_const_of_eq h hx hk⟩
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h' ↦ h'.symm)).cauchySeq
  · push Not at hcoinc
    exact cauchySeq_of_even_subseq (cauchySeq_orbit_odd_subseq h hx hcoinc)
      (orbit_step_dist_tendsto h hx hcoinc)

/-- Product-form variant of `cauchySeq_orbit` (Note 4.9): along any $(S, T, A)$-orbit of a triple
satisfying the product-form rational $\varphi$-contractive inequality together with the
zero-distance coincidence condition $d(Ax, Ay) = 0 \implies d(Sx, Ty) = 0$, the image sequence
$\{A x_{n+1}\}$ is Cauchy for every $\varphi \in \Phi$. -/
theorem IsRationalPhiContractiveProd.cauchySeq_orbit {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractiveProd φ S T A)
    (hzero : ∀ x y : X, dist (A x) (A y) = 0 → dist (S x) (T y) = 0)
    {x₀ : X} {x : ℕ → X} (hx : IsSTAOrbit S T A x₀ x) :
    CauchySeq (fun n ↦ A (x (n + 1))) := by
  have hφ : IsControlFunction φ := (isRationalPhiContractiveProd_iff.mp h).1
  have hprod := (isRationalPhiContractiveProd_iff.mp h).2
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    have hev : ∀ᶠ n in atTop, A (x (n + 1)) = A (x (k + 1)) :=
      eventually_atTop.mpr ⟨k, orbit_eventually_const_of_apply_eq hx
        (fun hpq ↦ dist_eq_zero.mp (hzero _ _ (dist_eq_zero.mpr hpq))) hk⟩
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h' ↦ h'.symm)).cauchySeq
  · push Not at hcoinc
    let d : ℕ → ℝ := fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ dist_pos.mpr (hcoinc n)
    have hstep_sq : ∀ n : ℕ, d (n + 1) * d n ≤ φ (d n ^ 2) := by
      intro n
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
      · subst hk
        have h2 : A (x (2 * k + 2)) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two k
        have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
          simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
        have hle := hprod (x (2 * k + 2)) (x (2 * k + 1))
        rw [← h3, ← h2, dist_comm (A (x (2 * k + 3))) (A (x (2 * k + 2))),
          dist_comm (A (x (2 * k + 2))) (A (x (2 * k + 1))), dist_self, zero_mul,
          max_eq_left (mul_nonneg dist_nonneg dist_nonneg)] at hle
        change d (2 * k + 1) * d (2 * k) ≤ φ (max (d (2 * k) ^ 2) (d (2 * k + 1) * d (2 * k)))
          at hle
        rcases le_or_gt (d (2 * k + 1) * d (2 * k)) (d (2 * k) ^ 2) with h1 | h1
        · rwa [max_eq_left h1] at hle
        · rw [max_eq_right (le_of_lt h1)] at hle
          exact absurd hle (not_le_of_gt (hφ.apply_lt_self (mul_pos (hd_pos _) (hd_pos _))))
      · subst hk
        have h3 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
          simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
        have h4 : A (x (2 * k + 4)) = T (x (2 * k + 3)) := by
          simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_two (k + 1)
        have hle := hprod (x (2 * k + 2)) (x (2 * k + 3))
        rw [← h3, ← h4, dist_self, mul_zero,
          max_eq_left (mul_nonneg dist_nonneg dist_nonneg)] at hle
        have hle' : d (2 * k + 2) * d (2 * k + 1) ≤
            φ (max (d (2 * k + 1) ^ 2) (d (2 * k + 1) * d (2 * k + 2))) := by
          simpa [d, Nat.add_assoc] using hle
        rw [mul_comm (d (2 * k + 1)) (d (2 * k + 2))] at hle'
        rcases le_or_gt (d (2 * k + 2) * d (2 * k + 1)) (d (2 * k + 1) ^ 2) with h1 | h1
        · rw [max_eq_left h1] at hle'
          simpa [Nat.add_assoc] using hle'
        · rw [max_eq_right (le_of_lt h1)] at hle'
          exact absurd hle' (not_le_of_gt (hφ.apply_lt_self (mul_pos (hd_pos _) (hd_pos _))))
    have hanti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
      have hsq : d (n + 1) * d n < d n * d n := by
        calc d (n + 1) * d n ≤ φ (d n ^ 2) := hstep_sq n
          _ < d n ^ 2 := hφ.apply_lt_self (sq_pos_of_pos (hd_pos n))
          _ = d n * d n := sq (d n)
      exact le_of_lt ((mul_lt_mul_iff_left₀ (hd_pos n)).mp hsq)
    have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact le_of_lt (hd_pos k)⟩
    have htend_inf : Tendsto d atTop (nhds (⨅ n, d n)) := tendsto_atTop_ciInf hanti hbdd
    set L : ℝ := ⨅ n, d n
    have hL0 : 0 ≤ L := le_ciInf fun n ↦ le_of_lt (hd_pos n)
    have hstep : Tendsto d atTop (nhds 0) := by
      suffices hL : L = 0 by simpa [hL] using htend_inf
      by_contra hLne
      have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
      have hsq_lim : Tendsto (fun n ↦ d n ^ 2) atTop (nhds (L ^ 2)) := htend_inf.pow 2
      have hφ_lim : Tendsto (fun n ↦ φ (d n ^ 2)) atTop (nhds (φ (L ^ 2))) :=
        (hφ.continuousOn (L ^ 2) (sq_nonneg L)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq_lim
            (Eventually.of_forall fun _ ↦ sq_nonneg _))
      have hL_le : ∀ n : ℕ, L ^ 2 ≤ φ (d n ^ 2) := fun n ↦ by
        rw [sq]
        exact le_trans (mul_le_mul (ciInf_le hbdd (n + 1)) (ciInf_le hbdd n) hL0
          (le_of_lt (hd_pos (n + 1)))) (hstep_sq n)
      have hcontra : L ^ 2 ≤ φ (L ^ 2) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hφ_lim (Eventually.of_forall hL_le)
      linarith [hφ.apply_lt_self (sq_pos_of_pos hLpos)]
    refine cauchySeq_of_even_subseq ?_ hstep
    by_contra hnot
    obtain ⟨ε, n, m, hε, _, _, h2m_top, h2n1_top, _, hlim2, hlim3, hlim4⟩ :=
      exists_bad_odd_subseq_indices hstep hnot
    let y : ℕ → X := fun k ↦ A (x (2 * k + 1))
    have hstep_sub : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
        Tendsto (fun k ↦ d (f k)) atTop (nhds 0) := fun f hf ↦ hstep.comp hf
    have hlim2' : Tendsto (fun k ↦ dist (A (x (2 * n k + 2))) (y (m k))) atTop (nhds ε) := by
      simpa [dist_comm] using hlim2
    have hlim3' : Tendsto (fun k ↦ dist (A (x (2 * n k + 2))) (A (x (2 * m k + 2))))
        atTop (nhds ε) := by
      simpa [dist_comm] using hlim3
    have hlim_diag : Tendsto (fun k ↦ dist (A (x (2 * n k + 3))) (A (x (2 * m k + 2))))
        atTop (nhds ε) := by
      have hdiff : Tendsto (fun k ↦ dist (A (x (2 * n k + 3))) (A (x (2 * m k + 2))) -
          dist (y (m k)) (A (x (2 * n k + 3)))) atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ by
            rw [Real.dist_eq, sub_zero, dist_comm (A (x (2 * n k + 3))) (A (x (2 * m k + 2)))]
            exact (abs_dist_sub_le (A (x (2 * m k + 2))) (y (m k)) (A (x (2 * n k + 3)))).trans_eq
              (dist_comm _ _))
          (hstep_sub _ h2m_top)
      simpa [y] using hdiff.add hlim4
    have hS_step : ∀ k : ℕ, S (x (2 * n k + 2)) = A (x (2 * n k + 3)) := fun k ↦ by
      simpa [Nat.mul_add, Nat.add_assoc] using (hx.apply_two_mul_add_one (n k + 1)).symm
    have hT_step : ∀ k : ℕ, T (x (2 * m k + 1)) = A (x (2 * m k + 2)) := fun k ↦
      (hx.apply_two_mul_add_two (m k)).symm
    have hlhs : Tendsto (fun k ↦ dist (S (x (2 * n k + 2))) (T (x (2 * m k + 1))) *
        dist (A (x (2 * n k + 2))) (y (m k))) atTop (nhds (ε ^ 2)) := by
      simp_rw [hS_step, hT_step]
      rw [sq]
      exact hlim_diag.mul hlim2'
    have hM_lim : Tendsto (fun k ↦
        max (dist (A (x (2 * n k + 2))) (y (m k)) ^ 2)
          (max (dist (A (x (2 * n k + 2))) (S (x (2 * n k + 2))) *
                  dist (y (m k)) (T (x (2 * m k + 1))))
               (dist (A (x (2 * n k + 2))) (T (x (2 * m k + 1))) *
                  dist (y (m k)) (S (x (2 * n k + 2)))))) atTop (nhds (ε ^ 2)) := by
      simp_rw [hS_step, hT_step]
      have ht1 : Tendsto (fun k ↦ dist (A (x (2 * n k + 2))) (y (m k)) ^ 2)
          atTop (nhds (ε ^ 2)) := hlim2'.pow 2
      have ht2 : Tendsto (fun k ↦ dist (A (x (2 * n k + 2))) (A (x (2 * n k + 3))) *
          dist (y (m k)) (A (x (2 * m k + 2)))) atTop (nhds 0) := by
        simpa [d] using (hstep_sub _ h2n1_top).mul (hstep_sub _ h2m_top)
      have ht3 : Tendsto (fun k ↦ dist (A (x (2 * n k + 2))) (A (x (2 * m k + 2))) *
          dist (y (m k)) (A (x (2 * n k + 3)))) atTop (nhds (ε ^ 2)) := by
        rw [sq]
        exact hlim3'.mul hlim4
      simpa [max_eq_right (sq_nonneg ε), max_self] using ht1.max (ht2.max ht3)
    have hφM : Tendsto (fun k ↦ φ (max (dist (A (x (2 * n k + 2))) (y (m k)) ^ 2)
        (max (dist (A (x (2 * n k + 2))) (S (x (2 * n k + 2))) *
                dist (y (m k)) (T (x (2 * m k + 1))))
             (dist (A (x (2 * n k + 2))) (T (x (2 * m k + 1))) *
                dist (y (m k)) (S (x (2 * n k + 2))))))) atTop (nhds (φ (ε ^ 2))) :=
      (hφ.continuousOn (ε ^ 2) (sq_nonneg ε)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_lim
          (Eventually.of_forall fun _ ↦ le_max_of_le_left (sq_nonneg _)))
    have hle : ε ^ 2 ≤ φ (ε ^ 2) :=
      le_of_tendsto_of_tendsto hlhs hφM
        (Eventually.of_forall fun k ↦ hprod (x (2 * n k + 2)) (x (2 * m k + 1)))
    linarith [hφ.apply_lt_self (sq_pos_of_pos hε)]

private lemma unique_commonFixedPt {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {u v : X}
    (hu : S u = u ∧ T u = u ∧ A u = u) (hv : S v = v ∧ T v = v ∧ A v = v) :
    u = v := by
  by_contra huv
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  have hAuAv : A u ≠ A v := by rwa [hu.2.2, hv.2.2]
  have hdne : dist u v ≠ 0 := dist_ne_zero.mpr huv
  have hle := h.dist_le hAuAv
  rw [hu.1, hv.2.1, rationalContractiveExpr_def, hu.1, hu.2.2, hv.2.1, hv.2.2,
    dist_self, zero_mul, zero_div, dist_comm v u, mul_div_cancel_right₀ _ hdne,
    max_eq_right dist_nonneg, max_self] at hle
  linarith [hφ.apply_lt_self (dist_pos.mpr huv)]

omit [MetricSpace X] in
private lemma coincidence_of_orbit_eq_comm {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) {k : ℕ}
    (hconst : ∀ m ≥ k, A (x (m + 1)) = A (x (k + 1)))
    (hAS_comm : ∀ {p : X}, A p = S p → S (A p) = A (S p))
    (hAT_comm : ∀ {p : X}, A p = T p → T (A p) = A (T p)) :
    A (x (2 * (k + 1))) = A (x (k + 1)) ∧ S (x (2 * (k + 1))) = A (x (k + 1)) ∧
      S (A (x (k + 1))) = A (A (x (k + 1))) ∧ T (A (x (k + 1))) = A (A (x (k + 1))) := by
  set u₀ : X := x (2 * (k + 1))
  set v₀ : X := x (2 * (k + 1) + 1)
  set w : X := A (x (k + 1))
  have hAu₀ : A u₀ = w := by
    have hidx : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
    dsimp [u₀, w]; rw [← hidx]; exact hconst (2 * k + 1) (by omega)
  have hSu₀ : S u₀ = w := by
    rw [← hx.apply_two_mul_add_one (k + 1)]
    exact hconst (2 * (k + 1)) (by omega)
  have hAv₀ : A v₀ = w := hconst (2 * (k + 1)) (by omega)
  have hTv₀ : T v₀ = w := by
    rw [← hx.apply_two_mul_add_two (k + 1)]
    exact hconst (2 * (k + 1) + 1) (by omega)
  have hSw : S w = A w := by
    have h1 := hAS_comm (hAu₀.trans hSu₀.symm)
    rwa [hAu₀, hSu₀] at h1
  have hTw : T w = A w := by
    have h1 := hAT_comm (hAv₀.trans hTv₀.symm)
    rwa [hAv₀, hTv₀] at h1
  exact ⟨hAu₀, hSu₀, hSw, hTw⟩

private lemma exists_tendsto_commonFixedPt_of_orbit_eq {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x)
    (hAS_comm : ∀ {p : X}, A p = S p → S (A p) = A (S p))
    (hAT_comm : ∀ {p : X}, A p = T p → T (A p) = A (T p))
    {k : ℕ} (hk : A (x (k + 1)) = A (x (k + 2))) :
    ∃ u : X, (S u = u ∧ T u = u ∧ A u = u) ∧
      Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u) := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  have hconst := orbit_eventually_const_of_eq h hx hk
  obtain ⟨hAu₀, hSu₀, hSw, hTw⟩ := coincidence_of_orbit_eq_comm hx hconst hAS_comm hAT_comm
  set u₀ : X := x (2 * (k + 1))
  set w : X := A (x (k + 1))
  have hAw : A w = w := by
    by_contra hne
    have hAuAw : A u₀ ≠ A w := by rw [hAu₀]; exact Ne.symm hne
    have hdne : dist w (A w) ≠ 0 := dist_ne_zero.mpr (Ne.symm hne)
    have hle := h.dist_le hAuAw
    rw [hSu₀, hTw, rationalContractiveExpr_def, hAu₀, hSu₀, hTw, dist_self, zero_mul,
      zero_div, dist_comm (A w) w, mul_div_cancel_right₀ _ hdne,
      max_eq_right dist_nonneg, max_self] at hle
    linarith [hφ.apply_lt_self (dist_pos.mpr (Ne.symm hne))]
  refine ⟨w, ⟨hSw.trans hAw, hTw.trans hAw, hAw⟩, ?_⟩
  have hev : ∀ᶠ n in atTop, A (x (n + 1)) = w :=
    eventually_atTop.mpr ⟨k, hconst⟩
  exact tendsto_const_nhds.congr' (hev.mono fun _ h' ↦ h'.symm)

private lemma commonFixedPt_of_coincidence_limit {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) {u : X}
    (htend : Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u))
    (hAuSu : A u = S u) (hAuTu : A u = T u) :
    S u = u ∧ T u = u ∧ A u = u := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  suffices hSu : S u = u from ⟨hSu, hAuTu.symm.trans (hAuSu.trans hSu), hAuSu.trans hSu⟩
  by_contra hSu
  have hpos : 0 < dist (S u) u := dist_pos.mpr hSu
  have hodd : Tendsto (fun n ↦ A (x (2 * n + 1))) atTop (nhds u) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have heven : Tendsto (fun n ↦ A (x (2 * n + 2))) atTop (nhds u) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hdist_lim : Tendsto (fun n ↦ dist (A u) (A (x (2 * n + 1))))
      atTop (nhds (dist (S u) u)) := by
    rw [hAuSu]; exact tendsto_const_nhds.dist hodd
  have hev_pos : ∀ᶠ n in atTop, 0 < dist (A u) (A (x (2 * n + 1))) :=
    (tendsto_order.mp hdist_lim).1 (dist (S u) u / 2) (half_lt_self hpos) |>.mono
      fun _ hn ↦ lt_trans (half_pos hpos) hn
  have hM_tendsto : Tendsto (fun n ↦ rationalContractiveExpr S T A u (x (2 * n + 1)))
      atTop (nhds (dist (S u) u)) := by
    have hrew : ∀ n : ℕ, rationalContractiveExpr S T A u (x (2 * n + 1)) =
        max (dist (A u) (A (x (2 * n + 1))))
          (dist (A u) (A (x (2 * n + 2))) * dist (A (x (2 * n + 1))) (S u) /
            dist (A u) (A (x (2 * n + 1)))) := by
      intro n
      rw [rationalContractiveExpr_def, ← hAuSu, dist_self, zero_mul, zero_div,
        ← hx.apply_two_mul_add_two n,
        max_eq_right (div_nonneg (mul_nonneg dist_nonneg dist_nonneg) dist_nonneg)]
    simp_rw [hrew]
    have hterm3 : Tendsto (fun n ↦ dist (A u) (A (x (2 * n + 2))) *
        dist (A (x (2 * n + 1))) (S u) / dist (A u) (A (x (2 * n + 1))))
        atTop (nhds (dist (S u) u)) := by
      have hnum1 : Tendsto (fun n ↦ dist (A u) (A (x (2 * n + 2))))
          atTop (nhds (dist (S u) u)) := by
        rw [hAuSu]; exact tendsto_const_nhds.dist heven
      have hnum2 : Tendsto (fun n ↦ dist (A (x (2 * n + 1))) (S u))
          atTop (nhds (dist (S u) u)) := by
        simpa [dist_comm] using hodd.dist tendsto_const_nhds
      rw [show dist (S u) u = dist (S u) u * dist (S u) u / dist (S u) u by
        exact (mul_div_cancel_right₀ _ (ne_of_gt hpos)).symm]
      exact (hnum1.mul hnum2).div hdist_lim (ne_of_gt hpos)
    simpa [max_self] using hdist_lim.max hterm3
  have hφM_tendsto : Tendsto (fun n ↦ φ (rationalContractiveExpr S T A u (x (2 * n + 1))))
      atTop (nhds (φ (dist (S u) u))) :=
    (hφ.continuousOn (dist (S u) u) (le_of_lt hpos)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_tendsto
        (Eventually.of_forall fun _ ↦ rationalContractiveExpr_nonneg _ _ _ _ _))
  have hlhs_tendsto : Tendsto (fun n ↦ dist (S u) (T (x (2 * n + 1))))
      atTop (nhds (dist (S u) u)) := by
    simp_rw [← hx.apply_two_mul_add_two]
    exact tendsto_const_nhds.dist heven
  have hev_le : ∀ᶠ n in atTop, dist (S u) (T (x (2 * n + 1))) ≤
      φ (rationalContractiveExpr S T A u (x (2 * n + 1))) :=
    hev_pos.mono fun _ hn ↦ h.dist_le (dist_pos.mp hn)
  have hfinal : dist (S u) u ≤ φ (dist (S u) u) :=
    le_of_tendsto_of_tendsto hlhs_tendsto hφM_tendsto hev_le
  linarith [hφ.apply_lt_self hpos]

private lemma IsSTAOrbit.tendsto_subseqs {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) {u : X}
    (htend : Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u)) :
    Tendsto (fun n ↦ A (x (2 * n))) atTop (nhds u) ∧
      Tendsto (fun n ↦ S (x (2 * n))) atTop (nhds u) ∧
      Tendsto (fun n ↦ A (x (2 * n + 1))) atTop (nhds u) ∧
      Tendsto (fun n ↦ T (x (2 * n + 1))) atTop (nhds u) := by
  have hA_even : Tendsto (fun n ↦ A (x (2 * n))) atTop (nhds u) := by
    have hsub : Tendsto (fun n ↦ A (x (2 * (n + 1)))) atTop (nhds u) := by
      simpa [Function.comp_def, Nat.mul_add] using
        htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
    exact (tendsto_add_atTop_iff_nat 1).mp hsub
  have hS_even : Tendsto (fun n ↦ S (x (2 * n))) atTop (nhds u) := by
    simp_rw [← hx.apply_two_mul_add_one]
    exact htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hA_odd : Tendsto (fun n ↦ A (x (2 * n + 1))) atTop (nhds u) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hT_odd : Tendsto (fun n ↦ T (x (2 * n + 1))) atTop (nhds u) := by
    simp_rw [← hx.apply_two_mul_add_two]
    exact htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  exact ⟨hA_even, hS_even, hA_odd, hT_odd⟩

private lemma coincidence_of_reciprocal_compatible {A S : X → X}
    (hrcAS : IsReciprocalContinuous A S) (hcompAS : IsCompatible A S)
    {y : ℕ → X} {u : X}
    (hyA : Tendsto (fun n ↦ A (y n)) atTop (nhds u))
    (hyS : Tendsto (fun n ↦ S (y n)) atTop (nhds u)) :
    A u = S u := by
  obtain ⟨hAS_lim, hSA_lim⟩ := isReciprocalContinuous_iff.mp hrcAS y u hyA hyS
  have hSA_AS := isCompatible_iff.mp hcompAS y u hyA hyS
  exact dist_eq_zero.mp (tendsto_nhds_unique
    (hAS_lim.dist hSA_lim) (by simpa [dist_comm] using hSA_AS))

private lemma exists_tendsto_commonFixedPt_of_compatible {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatible A S) (hcompAT : IsCompatible A T) :
    ∃ u : X, (S u = u ∧ T u = u ∧ A u = u) ∧
      Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u) := by
  obtain ⟨hx, horb⟩ := isSTAOrbitallyComplete_iff.mp hcomp
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    exact exists_tendsto_commonFixedPt_of_orbit_eq h hx
      (hcompAS.commute_at_coincidence) (hcompAT.commute_at_coincidence) hk
  · obtain ⟨u, htend⟩ := horb (fun n ↦ A (x (n + 1))) (apply_mem_staOrbitSet A x)
      (h.cauchySeq_orbit hx)
    obtain ⟨hA_even, hS_even, hA_odd, hT_odd⟩ := hx.tendsto_subseqs htend
    have hAuSu : A u = S u := coincidence_of_reciprocal_compatible hrcAS hcompAS hA_even hS_even
    have hAuTu : A u = T u := coincidence_of_reciprocal_compatible hrcAT hcompAT hA_odd hT_odd
    exact ⟨u, commonFixedPt_of_coincidence_limit h hx htend hAuSu hAuTu, htend⟩

private lemma exists_tendsto_commonFixedPt_of_compatibleTypeA {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x₀ : X} {x : ℕ → X}
    (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatibleTypeA A S) (hcompAT : IsCompatibleTypeA A T) :
    ∃ u : X, (S u = u ∧ T u = u ∧ A u = u) ∧
      Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u) := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  obtain ⟨hx, horb⟩ := isSTAOrbitallyComplete_iff.mp hcomp
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    exact exists_tendsto_commonFixedPt_of_orbit_eq h hx
      (hcompAS.commute_at_coincidence) (hcompAT.commute_at_coincidence) hk
  · obtain ⟨u, htend⟩ := horb (fun n ↦ A (x (n + 1))) (apply_mem_staOrbitSet A x)
      (h.cauchySeq_orbit hx)
    obtain ⟨hA_even, hS_even, hA_odd, hT_odd⟩ := hx.tendsto_subseqs htend
    obtain ⟨hAS_lim, hSA_lim⟩ := isReciprocalContinuous_iff.mp hrcAS (fun n ↦ x (2 * n)) u
      hA_even hS_even
    obtain ⟨_, hSA_AA⟩ := isCompatibleTypeA_iff.mp hcompAS (fun n ↦ x (2 * n)) u
      hA_even hS_even
    have hAA_even : Tendsto (fun n ↦ A (A (x (2 * n)))) atTop (nhds (S u)) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_triangle (A (A (x (2 * n)))) (S (A (x (2 * n)))) (S u))
        (by simpa [dist_comm] using
          hSA_AA.add ((tendsto_const_nhds (x := S u)).dist hSA_lim))
    obtain ⟨_, hTA_lim⟩ := isReciprocalContinuous_iff.mp hrcAT (fun n ↦ x (2 * n + 1)) u
      hA_odd hT_odd
    obtain ⟨_, hTA_AA⟩ := isCompatibleTypeA_iff.mp hcompAT (fun n ↦ x (2 * n + 1)) u
      hA_odd hT_odd
    have hAA_odd : Tendsto (fun n ↦ A (A (x (2 * n + 1)))) atTop (nhds (T u)) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_triangle (A (A (x (2 * n + 1)))) (T (A (x (2 * n + 1)))) (T u))
        (by simpa [dist_comm] using
          hTA_AA.add ((tendsto_const_nhds (x := T u)).dist hTA_lim))
    have hlim_eq : ∀ {q : ℕ → X} {z : X},
        Tendsto (fun n ↦ A (q n)) atTop (nhds z) →
        Tendsto (fun n ↦ T (q n)) atTop (nhds z) → S u = z := by
      intro q z hAq hTq
      by_contra hne
      have hpos : 0 < dist (S u) z := dist_pos.mpr hne
      have hd_lim : Tendsto (fun n ↦ dist (A (A (x (2 * n)))) (A (q n)))
          atTop (nhds (dist (S u) z)) := hAA_even.dist hAq
      have hev_pos : ∀ᶠ n in atTop, 0 < dist (A (A (x (2 * n)))) (A (q n)) :=
        (tendsto_order.mp hd_lim).1 (dist (S u) z / 2) (half_lt_self hpos) |>.mono
          fun _ hn ↦ lt_trans (half_pos hpos) hn
      have hM_lim : Tendsto
          (fun n ↦ rationalContractiveExpr S T A (A (x (2 * n))) (q n))
          atTop (nhds (dist (S u) z)) := by
        simp_rw [rationalContractiveExpr_def]
        have ht2 : Tendsto (fun n ↦ dist (A (A (x (2 * n)))) (S (A (x (2 * n)))) *
            dist (A (q n)) (T (q n)) / dist (A (A (x (2 * n)))) (A (q n)))
            atTop (nhds 0) := by
          rw [show (0 : ℝ) = dist (S u) (S u) * dist z z / dist (S u) z by simp]
          exact ((hAA_even.dist hSA_lim).mul (hAq.dist hTq)).div hd_lim (ne_of_gt hpos)
        have ht3 : Tendsto (fun n ↦ dist (A (A (x (2 * n)))) (T (q n)) *
            dist (A (q n)) (S (A (x (2 * n)))) / dist (A (A (x (2 * n)))) (A (q n)))
            atTop (nhds (dist (S u) z)) := by
          have hnum : Tendsto (fun n ↦ dist (A (A (x (2 * n)))) (T (q n)) *
              dist (A (q n)) (S (A (x (2 * n)))))
              atTop (nhds (dist (S u) z * dist (S u) z)) := by
            simpa [dist_comm] using (hAA_even.dist hTq).mul (hAq.dist hSA_lim)
          rw [show dist (S u) z = dist (S u) z * dist (S u) z / dist (S u) z by
            exact (mul_div_cancel_right₀ _ (ne_of_gt hpos)).symm]
          exact hnum.div hd_lim (ne_of_gt hpos)
        simpa [max_eq_right (le_of_lt hpos), max_self] using hd_lim.max (ht2.max ht3)
      have hφM : Tendsto
          (fun n ↦ φ (rationalContractiveExpr S T A (A (x (2 * n))) (q n)))
          atTop (nhds (φ (dist (S u) z))) :=
        (hφ.continuousOn (dist (S u) z) (le_of_lt hpos)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_lim
            (Eventually.of_forall fun _ ↦ rationalContractiveExpr_nonneg _ _ _ _ _))
      have hfinal : dist (S u) z ≤ φ (dist (S u) z) :=
        le_of_tendsto_of_tendsto (hSA_lim.dist hTq) hφM
          (hev_pos.mono fun _ hn ↦ h.dist_le (dist_pos.mp hn))
      linarith [hφ.apply_lt_self hpos]
    have hSuTu : S u = T u := hlim_eq hAA_odd hTA_lim
    have hSu : S u = u := hlim_eq hA_odd hT_odd
    have hAuTu : A u = T u := by
      have hAS_odd : Tendsto (fun n ↦ A (A (x (2 * n + 1)))) atTop (nhds (A u)) := by
        simpa [hx.apply_two_mul_add_one] using hAS_lim
      exact tendsto_nhds_unique hAS_odd hAA_odd
    exact ⟨u, ⟨hSu, hSuTu.symm.trans hSu, hAuTu.trans (hSuTu.symm.trans hSu)⟩, htend⟩

/-- Existence and uniqueness of a common fixed point of a rational $\varphi$-contractive triple
$(S, T, A)$ in an $(S, T, A)$-orbitally complete metric space when $(A, S)$ and $(A, T)$ are
reciprocal continuous and compatible. -/
theorem IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatible
    {φ : ℝ → ℝ} {S T A : X → X} (h : IsRationalPhiContractive φ S T A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatible A S) (hcompAT : IsCompatible A T) :
    ∃! u : X, S u = u ∧ T u = u ∧ A u = u := by
  obtain ⟨u, hu, _⟩ :=
    exists_tendsto_commonFixedPt_of_compatible h hcomp hrcAS hrcAT hcompAS hcompAT
  exact ⟨u, hu, fun v hv ↦ unique_commonFixedPt h hv hu⟩

/-- Existence and uniqueness of a common fixed point of a rational $\varphi$-contractive triple
$(S, T, A)$ in an $(S, T, A)$-orbitally complete metric space when $(A, S)$ and $(A, T)$ are
reciprocal continuous and compatible of type $(A)$. -/
theorem IsRationalPhiContractive.existsUnique_commonFixedPt_of_compatibleTypeA
    {φ : ℝ → ℝ} {S T A : X → X} (h : IsRationalPhiContractive φ S T A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatibleTypeA A S) (hcompAT : IsCompatibleTypeA A T) :
    ∃! u : X, S u = u ∧ T u = u ∧ A u = u := by
  obtain ⟨u, hu, _⟩ :=
    exists_tendsto_commonFixedPt_of_compatibleTypeA h hcomp hrcAS hrcAT hcompAS hcompAT
  exact ⟨u, hu, fun v hv ↦ unique_commonFixedPt h hv hu⟩

/-- Under the hypotheses for compatible pairs, the orbit sequence $\{A x_{n+1}\}$ converges to
the unique common fixed point $u$, which belongs to $\overline{\mathcal{O}_{STA}(x_0)}$. -/
theorem IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatible
    {φ : ℝ → ℝ} {S T A : X → X} (h : IsRationalPhiContractive φ S T A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatible A S) (hcompAT : IsCompatible A T) :
    ∃! u : X, (S u = u ∧ T u = u ∧ A u = u) ∧
      Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u) ∧ u ∈ closure (staOrbitSet A x) := by
  obtain ⟨u, hu, htend⟩ :=
    exists_tendsto_commonFixedPt_of_compatible h hcomp hrcAS hrcAT hcompAS hcompAT
  have hmem : u ∈ closure (staOrbitSet A x) :=
    mem_closure_of_tendsto htend (Eventually.of_forall (apply_mem_staOrbitSet A x))
  exact ⟨u, ⟨hu, htend, hmem⟩, fun v hv ↦ unique_commonFixedPt h hv.1 hu⟩

/-- Under the hypotheses for pairs compatible of type $(A)$, the orbit sequence
$\{A x_{n+1}\}$ converges to the unique common fixed point $u$, which belongs to
$\overline{\mathcal{O}_{STA}(x_0)}$. -/
theorem IsRationalPhiContractive.tendsto_orbit_commonFixedPt_of_compatibleTypeA
    {φ : ℝ → ℝ} {S T A : X → X} (h : IsRationalPhiContractive φ S T A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hrcAS : IsReciprocalContinuous A S) (hrcAT : IsReciprocalContinuous A T)
    (hcompAS : IsCompatibleTypeA A S) (hcompAT : IsCompatibleTypeA A T) :
    ∃! u : X, (S u = u ∧ T u = u ∧ A u = u) ∧
      Tendsto (fun n ↦ A (x (n + 1))) atTop (nhds u) ∧ u ∈ closure (staOrbitSet A x) := by
  obtain ⟨u, hu, htend⟩ :=
    exists_tendsto_commonFixedPt_of_compatibleTypeA h hcomp hrcAS hrcAT hcompAS hcompAT
  have hmem : u ∈ closure (staOrbitSet A x) :=
    mem_closure_of_tendsto htend (Eventually.of_forall (apply_mem_staOrbitSet A x))
  exact ⟨u, ⟨hu, htend, hmem⟩, fun v hv ↦ unique_commonFixedPt h hv.1 hu⟩

/-- Two-map specialization ($S = T$) of the common fixed point theorem under reciprocal
continuity and either compatibility or compatibility of type $(A)$. -/
theorem IsRationalPhiContractive₂.existsUnique_commonFixedPt
    {φ : ℝ → ℝ} {S A : X → X} (h : IsRationalPhiContractive₂ φ S A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S S A x₀ x)
    (hrc : IsReciprocalContinuous A S)
    (hcompat : IsCompatible A S ∨ IsCompatibleTypeA A S) :
    ∃! u : X, S u = u ∧ A u = u := by
  have h' : IsRationalPhiContractive φ S S A := isRationalPhiContractive₂_iff.mp h
  rcases hcompat with hc | hcta
  · obtain ⟨u, hu, huniq⟩ :=
      h'.existsUnique_commonFixedPt_of_compatible hcomp hrc hrc hc hc
    exact ⟨u, ⟨hu.1, hu.2.2⟩, fun v hv ↦ huniq v ⟨hv.1, hv.1, hv.2⟩⟩
  · obtain ⟨u, hu, huniq⟩ :=
      h'.existsUnique_commonFixedPt_of_compatibleTypeA hcomp hrc hrc hcta hcta
    exact ⟨u, ⟨hu.1, hu.2.2⟩, fun v hv ↦ huniq v ⟨hv.1, hv.1, hv.2⟩⟩

private lemma existsUnique_commonFixedPt₂_of_symm_compatibleTypeA
    {φ : ℝ → ℝ} {S A : X → X} (h : IsRationalPhiContractive φ S S A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S S A x₀ x)
    (hrc : IsReciprocalContinuous S A) (hcta : IsCompatibleTypeA S A) :
    ∃! u : X, S u = u ∧ A u = u := by
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp h).1
  obtain ⟨hx, horb⟩ := isSTAOrbitallyComplete_iff.mp hcomp
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    have hcomm : ∀ {p : X}, A p = S p → S (A p) = A (S p) := fun hp ↦
      (hcta.commute_at_coincidence hp.symm).symm
    obtain ⟨u, hu, _⟩ := exists_tendsto_commonFixedPt_of_orbit_eq h hx hcomm hcomm hk
    exact ⟨u, ⟨hu.1, hu.2.2⟩, fun v hv ↦ unique_commonFixedPt h ⟨hv.1, hv.1, hv.2⟩ hu⟩
  · obtain ⟨u, htend⟩ := horb (fun n ↦ A (x (n + 1))) (apply_mem_staOrbitSet A x)
      (h.cauchySeq_orbit hx)
    have hA_seq : Tendsto (fun n ↦ A (x n)) atTop (nhds u) :=
      (tendsto_add_atTop_iff_nat 1).mp htend
    have hS_seq : Tendsto (fun n ↦ S (x n)) atTop (nhds u) := by
      have heq : (fun n ↦ S (x n)) = (fun n ↦ A (x (n + 1))) := by
        ext n
        have hstep := (isSTAOrbit_iff.mp hx).2 n
        split_ifs at hstep <;> exact hstep.symm
      rwa [heq]
    obtain ⟨hSA_lim, hAS_lim⟩ := isReciprocalContinuous_iff.mp hrc x u hS_seq hA_seq
    obtain ⟨_, hAS_SS⟩ := isCompatibleTypeA_iff.mp hcta x u hS_seq hA_seq
    have hSS_lim : Tendsto (fun n ↦ S (S (x n))) atTop (nhds (A u)) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_triangle (S (S (x n))) (A (S (x n))) (A u))
        (by simpa [dist_comm] using
          hAS_SS.add ((tendsto_const_nhds (x := A u)).dist hAS_lim))
    have hSuAu : S u = A u := by
      have heq : (fun n ↦ S (A (x (n + 1)))) = (fun n ↦ S (S (x n))) := by
        ext n
        have hstep := (isSTAOrbit_iff.mp hx).2 n
        split_ifs at hstep <;> rw [hstep]
      exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hSA_lim) (heq ▸ hSS_lim)
    have hu := commonFixedPt_of_coincidence_limit h hx htend hSuAu.symm hSuAu.symm
    exact ⟨u, ⟨hu.1, hu.2.2⟩, fun v hv ↦ unique_commonFixedPt h ⟨hv.1, hv.1, hv.2⟩ hu⟩

/-- Extension to a sequence of selfmaps $\{S_j\}_{j \in \mathbb{N}}$ and $A$: if $(S_0, S_j, A)$
satisfies the rational $\varphi$-contractive condition for every $j \in \mathbb{N}$, $X$ is
$(S_0, S_0, A)$-orbitally complete at $x_0$, and $(S_0, A)$ is reciprocal continuous and
compatible (or compatible of type $(A)$), then $\{S_j\}_{j \in \mathbb{N}}$ and $A$ have a
unique common fixed point. -/
theorem IsRationalPhiContractive.existsUnique_commonFixedPt_seq
    {φ : ℝ → ℝ} {S : ℕ → X → X} {A : X → X}
    (h : ∀ j : ℕ, IsRationalPhiContractive φ (S 0) (S j) A)
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete (S 0) (S 0) A x₀ x)
    (hrc : IsReciprocalContinuous (S 0) A)
    (hcompat : IsCompatible (S 0) A ∨ IsCompatibleTypeA (S 0) A) :
    ∃! u : X, A u = u ∧ ∀ j : ℕ, S j u = u := by
  have h0_uniq : ∃! u : X, S 0 u = u ∧ A u = u := by
    rcases hcompat with hc | hcta
    · exact (isRationalPhiContractive₂_iff.mpr (h 0)).existsUnique_commonFixedPt
        hcomp hrc.symm (Or.inl hc.symm)
    · exact existsUnique_commonFixedPt₂_of_symm_compatibleTypeA (h 0) hcomp hrc hcta
  obtain ⟨u, ⟨hS0u, hAu⟩, huniq⟩ := h0_uniq
  refine ⟨u, ⟨hAu, fun j ↦ ?_⟩, fun v ⟨hAv, hSv⟩ ↦ huniq v ⟨hSv 0, hAv⟩⟩
  have hS0Sj : S 0 u = S j u := (h j).eq_of_apply_eq (rfl : A u = A u)
  exact hS0Sj.symm.trans hS0u

end MainTheorems

section BackgroundTheorems

universe u

variable {X : Type u} [MetricSpace X]

/-- Phaneendra–Swatmaram common fixed point theorem for continuous weakly commuting selfmaps
satisfying a three-parameter rational contractive condition on an orbitally complete metric
space. -/
theorem phaneendra_swatmaram_thm_1_5
    {A S T : X → X} (hA : Continuous A) (hS : Continuous S) (hT : Continuous T)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hαβ : α + β < 1) (hαγ : α + γ < 1)
    (hcontr : ∀ x y : X,
      (A x ≠ A y → dist (S x) (T y) ≤
        α * dist (A x) (A y) +
          β * (dist (A x) (S x) * dist (A y) (T y) / dist (A x) (A y)) +
          γ * (dist (A x) (T y) * dist (A y) (S x) / dist (A x) (A y))) ∧
      (dist (A x) (A y) = 0 → dist (S x) (T y) = 0))
    {x₀ : X} {x : ℕ → X} (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hwAS : IsWeaklyCommuting A S) (hwAT : IsWeaklyCommuting A T) :
    CauchySeq (fun n ↦ A (x (n + 1))) ∧ ∃! u : X, S u = u ∧ T u = u ∧ A u = u := by
  have hαγ0 : 0 ≤ α + γ := add_nonneg hα hγ
  set φ : ℝ → ℝ := fun t ↦ (α + β) * t
  have hφ : IsControlFunction φ := isControlFunction_const_mul (add_nonneg hα hβ) hαβ
  have heq_of : ∀ {p q : X}, A p = A q → S p = T q := fun hpq ↦
    dist_eq_zero.mp ((hcontr _ _).2 (dist_eq_zero.mpr hpq))
  obtain ⟨hx, horb⟩ := isSTAOrbitallyComplete_iff.mp hcomp
  have hconst_of : ∀ {k : ℕ}, A (x (k + 1)) = A (x (k + 2)) →
      ∀ m ≥ k, A (x (m + 1)) = A (x (k + 1)) :=
    fun hk ↦ orbit_eventually_const_of_apply_eq hx heq_of hk
  have huniq : ∀ {u v : X},
      (S u = u ∧ T u = u ∧ A u = u) → (S v = v ∧ T v = v ∧ A v = v) → u = v := by
    intro u v hu hv
    by_contra huv
    have hAuAv : A u ≠ A v := by rwa [hu.2.2, hv.2.2]
    have hdne : dist u v ≠ 0 := dist_ne_zero.mpr huv
    have hle := (hcontr u v).1 hAuAv
    rw [hu.1, hu.2.2, hv.2.1, hv.2.2, dist_self, zero_mul, zero_div, mul_zero, add_zero,
      dist_comm v u, mul_div_cancel_right₀ _ hdne] at hle
    have hpos : 0 < dist u v := dist_pos.mpr huv
    nlinarith
  by_cases hcoinc : ∃ k : ℕ, A (x (k + 1)) = A (x (k + 2))
  · obtain ⟨k, hk⟩ := hcoinc
    have hev : ∀ᶠ n in atTop, A (x (n + 1)) = A (x (k + 1)) :=
      eventually_atTop.mpr ⟨k, hconst_of hk⟩
    have hcauchy : CauchySeq (fun n ↦ A (x (n + 1))) :=
      (tendsto_const_nhds.congr' (hev.mono fun _ h' ↦ h'.symm)).cauchySeq
    refine ⟨hcauchy, ?_⟩
    obtain ⟨hAu₀, hSu₀, hSw, hTw⟩ := coincidence_of_orbit_eq_comm hx (hconst_of hk)
      hwAS.isCompatible.commute_at_coincidence hwAT.isCompatible.commute_at_coincidence
    set u₀ : X := x (2 * (k + 1))
    set w : X := A (x (k + 1))
    have hAw : A w = w := by
      by_contra hne
      have hAuAw : A u₀ ≠ A w := by rw [hAu₀]; exact Ne.symm hne
      have hdne : dist w (A w) ≠ 0 := dist_ne_zero.mpr (Ne.symm hne)
      have hle := (hcontr u₀ w).1 hAuAw
      rw [hSu₀, hTw, hAu₀, dist_self, zero_mul, zero_div, mul_zero, add_zero,
        dist_comm (A w) w, mul_div_cancel_right₀ _ hdne] at hle
      have hpos : 0 < dist w (A w) := dist_pos.mpr (Ne.symm hne)
      nlinarith
    exact ⟨w, ⟨hSw.trans hAw, hTw.trans hAw, hAw⟩,
      fun v hv ↦ huniq hv ⟨hSw.trans hAw, hTw.trans hAw, hAw⟩⟩
  · push Not at hcoinc
    have h2 : ∀ k : ℕ, A (x (2 * k + 2)) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two
    have h3 : ∀ k : ℕ, A (x (2 * k + 3)) = S (x (2 * k + 2)) := fun k ↦ by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
    have h4 : ∀ k : ℕ, A (x (2 * k + 4)) = T (x (2 * k + 3)) := fun k ↦ by
      simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_two (k + 1)
    have hstep_le : ∀ n : ℕ,
        dist (A (x (n + 2))) (A (x (n + 3))) ≤ φ (dist (A (x (n + 1))) (A (x (n + 2)))) := by
      intro n
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
      · subst hk
        have hne1 : A (x (2 * k + 2)) ≠ A (x (2 * k + 1)) := (hcoinc (2 * k)).symm
        have hdne : dist (A (x (2 * k + 1))) (A (x (2 * k + 2))) ≠ 0 :=
          dist_ne_zero.mpr (hcoinc (2 * k))
        have hle := (hcontr (x (2 * k + 2)) (x (2 * k + 1))).1 hne1
        rw [← h3 k, ← h2 k, dist_self, zero_mul, zero_div, mul_zero, add_zero,
          dist_comm (A (x (2 * k + 3))) (A (x (2 * k + 2))),
          dist_comm (A (x (2 * k + 2))) (A (x (2 * k + 1))),
          mul_div_cancel_right₀ _ hdne] at hle
        have hpos : 0 < dist (A (x (2 * k + 2))) (A (x (2 * k + 3))) :=
          dist_pos.mpr (hcoinc (2 * k + 1))
        dsimp [φ]
        rcases lt_or_ge (dist (A (x (2 * k + 1))) (A (x (2 * k + 2))))
            (dist (A (x (2 * k + 2))) (A (x (2 * k + 3)))) with hlt | hge <;> nlinarith
      · subst hk
        have hne1 : A (x (2 * k + 2)) ≠ A (x (2 * k + 3)) := hcoinc (2 * k + 1)
        have hdne : dist (A (x (2 * k + 2))) (A (x (2 * k + 3))) ≠ 0 := dist_ne_zero.mpr hne1
        have hle := (hcontr (x (2 * k + 2)) (x (2 * k + 3))).1 hne1
        rw [← h3 k, ← h4 k, dist_self, mul_zero, zero_div, mul_zero, add_zero,
          mul_div_cancel_left₀ _ hdne] at hle
        have hpos : 0 < dist (A (x (2 * k + 3))) (A (x (2 * k + 4))) := by
          simpa [Nat.add_assoc] using dist_pos.mpr (hcoinc (2 * k + 2))
        have hidx1 : (2 * k + 1) + 1 = 2 * k + 2 := by omega
        have hidx2 : (2 * k + 1) + 2 = 2 * k + 3 := by omega
        have hidx3 : (2 * k + 1) + 3 = 2 * k + 4 := by omega
        dsimp [φ]
        rw [hidx1, hidx2, hidx3]
        rcases lt_or_ge (dist (A (x (2 * k + 2))) (A (x (2 * k + 3))))
            (dist (A (x (2 * k + 3))) (A (x (2 * k + 4)))) with hlt | hge <;> nlinarith
    have hstep_tend : Tendsto (fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))) atTop (nhds 0) :=
      tendsto_step_zero_of_control hφ (hcoinc 0) hstep_le
    have hcauchy : CauchySeq (fun n ↦ A (x (n + 1))) := by
      refine cauchySeq_of_even_subseq ?_ hstep_tend
      by_contra hnot
      obtain ⟨ε, n, m, hε, _, h2n_top, h2m_top, h2n1_top, hlim1, hlim2, hlim3, hlim4⟩ :=
        exists_bad_odd_subseq_indices hstep_tend hnot
      let y : ℕ → X := fun n ↦ A (x (2 * n + 1))
      let d : ℕ → ℝ := fun n ↦ dist (A (x (n + 1))) (A (x (n + 2)))
      have hev_pos : ∀ᶠ k in atTop, 0 < dist (y (m k)) (A (x (2 * n k + 2))) :=
        (tendsto_order.mp hlim2).1 (ε / 2) (half_lt_self hε) |>.mono
          fun _ hk ↦ lt_trans (half_pos hε) hk
      have hbound : ∀ k : ℕ, 0 < dist (y (m k)) (A (x (2 * n k + 2))) →
          dist (y (m k)) (y (n k)) ≤ d (2 * m k) +
            (α * dist (y (m k)) (A (x (2 * n k + 2))) +
              β * (d (2 * n k + 1) * d (2 * m k) / dist (y (m k)) (A (x (2 * n k + 2)))) +
              γ * (dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
                dist (y (m k)) (A (x (2 * n k + 3))) /
                dist (y (m k)) (A (x (2 * n k + 2))))) +
            d (2 * n k + 1) + d (2 * n k) := by
        intro k hkpos
        have hS : S (x (2 * n k + 2)) = A (x (2 * n k + 3)) := (h3 (n k)).symm
        have hT : T (x (2 * m k + 1)) = A (x (2 * m k + 2)) := (h2 (m k)).symm
        have hle := (hcontr (x (2 * n k + 2)) (x (2 * m k + 1))).1 (Ne.symm (dist_pos.mp hkpos))
        rw [hS, hT, dist_comm (A (x (2 * n k + 3))) (A (x (2 * m k + 2))),
          dist_comm (A (x (2 * n k + 2))) (A (x (2 * m k + 1))),
          dist_comm (A (x (2 * n k + 2))) (A (x (2 * m k + 2)))] at hle
        change dist (A (x (2 * m k + 2))) (A (x (2 * n k + 3))) ≤
          α * dist (y (m k)) (A (x (2 * n k + 2))) +
            β * (d (2 * n k + 1) * d (2 * m k) / dist (y (m k)) (A (x (2 * n k + 2)))) +
            γ * (dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
              dist (y (m k)) (A (x (2 * n k + 3))) /
              dist (y (m k)) (A (x (2 * n k + 2)))) at hle
        calc dist (y (m k)) (y (n k))
            ≤ dist (y (m k)) (A (x (2 * m k + 2))) +
                dist (A (x (2 * m k + 2))) (A (x (2 * n k + 3))) +
                dist (A (x (2 * n k + 3))) (A (x (2 * n k + 2))) +
                dist (A (x (2 * n k + 2))) (y (n k)) := by
              linarith [dist_triangle4 (y (m k)) (A (x (2 * m k + 2)))
                (A (x (2 * n k + 3))) (A (x (2 * n k + 2))),
                dist_triangle (y (m k)) (A (x (2 * n k + 2))) (y (n k))]
          _ ≤ _ := by
              have hd_m : dist (y (m k)) (A (x (2 * m k + 2))) = d (2 * m k) := rfl
              have hd_n1 : dist (A (x (2 * n k + 3))) (A (x (2 * n k + 2))) = d (2 * n k + 1) :=
                dist_comm _ _
              have hd_n0 : dist (A (x (2 * n k + 2))) (y (n k)) = d (2 * n k) := dist_comm _ _
              linarith
      have hrhs_lim : Tendsto (fun k ↦ d (2 * m k) +
          (α * dist (y (m k)) (A (x (2 * n k + 2))) +
            β * (d (2 * n k + 1) * d (2 * m k) / dist (y (m k)) (A (x (2 * n k + 2)))) +
            γ * (dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
              dist (y (m k)) (A (x (2 * n k + 3))) /
              dist (y (m k)) (A (x (2 * n k + 2))))) +
          d (2 * n k + 1) + d (2 * n k)) atTop (nhds ((α + γ) * ε)) := by
        have ht1 : Tendsto (fun k ↦ α * dist (y (m k)) (A (x (2 * n k + 2))))
            atTop (nhds (α * ε)) := tendsto_const_nhds.mul hlim2
        have ht2 : Tendsto (fun k ↦ β * (d (2 * n k + 1) * d (2 * m k) /
            dist (y (m k)) (A (x (2 * n k + 2))))) atTop (nhds 0) := by
          rw [show (0 : ℝ) = β * (0 * 0 / ε) by simp]
          exact tendsto_const_nhds.mul
            (((hstep_tend.comp h2n1_top).mul (hstep_tend.comp h2m_top)).div hlim2 (ne_of_gt hε))
        have ht3 : Tendsto (fun k ↦ γ * (dist (A (x (2 * m k + 2))) (A (x (2 * n k + 2))) *
            dist (y (m k)) (A (x (2 * n k + 3))) /
            dist (y (m k)) (A (x (2 * n k + 2))))) atTop (nhds (γ * ε)) := by
          rw [show γ * ε = γ * (ε * ε / ε) by
            rw [mul_div_cancel_right₀ ε (ne_of_gt hε)]]
          exact tendsto_const_nhds.mul ((hlim3.mul hlim4).div hlim2 (ne_of_gt hε))
        simpa [add_mul] using
          (((hstep_tend.comp h2m_top).add ((ht1.add ht2).add ht3)).add
            (hstep_tend.comp h2n1_top)).add (hstep_tend.comp h2n_top)
      have hfinal : ε ≤ (α + γ) * ε :=
        le_of_tendsto_of_tendsto hlim1 hrhs_lim (hev_pos.mono hbound)
      linarith [hαγ0, mul_lt_of_lt_one_left hε hαγ]
    refine ⟨hcauchy, ?_⟩
    obtain ⟨u, htend⟩ := horb (fun n ↦ A (x (n + 1))) (apply_mem_staOrbitSet A x) hcauchy
    obtain ⟨hA_even, hS_even, hA_odd, hT_odd⟩ := hx.tendsto_subseqs htend
    have hAuSu : A u = S u := coincidence_of_reciprocal_compatible
      (IsReciprocalContinuous.of_continuous hA hS) hwAS.isCompatible hA_even hS_even
    have hAuTu : A u = T u := coincidence_of_reciprocal_compatible
      (IsReciprocalContinuous.of_continuous hA hT) hwAT.isCompatible hA_odd hT_odd
    have hSu : S u = u := by
      by_contra hne
      have hpos : 0 < dist (S u) u := dist_pos.mpr hne
      have hd_lim : Tendsto (fun n ↦ dist (A u) (A (x (2 * n + 1))))
          atTop (nhds (dist (S u) u)) := by
        rw [hAuSu]; exact (tendsto_const_nhds (x := S u)).dist hA_odd
      have hev_pos : ∀ᶠ n in atTop, 0 < dist (A u) (A (x (2 * n + 1))) :=
        (tendsto_order.mp hd_lim).1 (dist (S u) u / 2) (half_lt_self hpos) |>.mono
          fun _ hn ↦ lt_trans (half_pos hpos) hn
      have hrhs : Tendsto (fun n ↦ α * dist (A u) (A (x (2 * n + 1))) +
          β * (dist (A u) (S u) * dist (A (x (2 * n + 1))) (T (x (2 * n + 1))) /
            dist (A u) (A (x (2 * n + 1)))) +
          γ * (dist (A u) (T (x (2 * n + 1))) * dist (A (x (2 * n + 1))) (S u) /
            dist (A u) (A (x (2 * n + 1)))))
          atTop (nhds ((α + γ) * dist (S u) u)) := by
        have ht1 : Tendsto (fun n ↦ α * dist (A u) (A (x (2 * n + 1))))
            atTop (nhds (α * dist (S u) u)) := tendsto_const_nhds.mul hd_lim
        have ht2 : Tendsto (fun n ↦ β * (dist (A u) (S u) *
            dist (A (x (2 * n + 1))) (T (x (2 * n + 1))) /
            dist (A u) (A (x (2 * n + 1))))) atTop (nhds 0) := by
          simp [← hAuSu]
        have ht3 : Tendsto (fun n ↦ γ * (dist (A u) (T (x (2 * n + 1))) *
            dist (A (x (2 * n + 1))) (S u) / dist (A u) (A (x (2 * n + 1)))))
            atTop (nhds (γ * dist (S u) u)) := by
          have hnum1 : Tendsto (fun n ↦ dist (A u) (T (x (2 * n + 1))))
              atTop (nhds (dist (S u) u)) := by
            rw [hAuSu]; exact (tendsto_const_nhds (x := S u)).dist hT_odd
          have hnum2 : Tendsto (fun n ↦ dist (A (x (2 * n + 1))) (S u))
              atTop (nhds (dist (S u) u)) := by
            simpa [dist_comm] using hA_odd.dist (tendsto_const_nhds (x := S u))
          rw [show γ * dist (S u) u = γ * (dist (S u) u * dist (S u) u / dist (S u) u) by
            rw [mul_div_cancel_right₀ _ (ne_of_gt hpos)]]
          exact tendsto_const_nhds.mul ((hnum1.mul hnum2).div hd_lim (ne_of_gt hpos))
        simpa [add_mul] using (ht1.add ht2).add ht3
      have hlhs : Tendsto (fun n ↦ dist (S u) (T (x (2 * n + 1))))
          atTop (nhds (dist (S u) u)) :=
        (tendsto_const_nhds (x := S u)).dist hT_odd
      have hfinal : dist (S u) u ≤ (α + γ) * dist (S u) u :=
        le_of_tendsto_of_tendsto hlhs hrhs
          (hev_pos.mono fun n hn ↦ (hcontr u (x (2 * n + 1))).1 (dist_pos.mp hn))
      nlinarith
    have hu : S u = u ∧ T u = u ∧ A u = u :=
      ⟨hSu, hAuTu.symm.trans (hAuSu.trans hSu), hAuSu.trans hSu⟩
    exact ⟨u, hu, fun v hv ↦ huniq hv hu⟩

/-- Jaggi's common fixed point theorem for two selfmaps on a complete metric space satisfying
a rational contractive condition with continuous composition $S \circ T$ and non-coincident
orbit iterates. -/
theorem jaggi_thm_1_1 [CompleteSpace X]
    {S T : X → X} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    (hcontr : ∀ x y : X, x ≠ y →
      dist (S x) (T y) ≤ α * (dist x (S x) * dist y (T y) / dist x y) + β * dist x y)
    (hST : Continuous (S ∘ T))
    {x₀ : X} {x : ℕ → X} (hx : IsSTAOrbit S T id x₀ x)
    (hne : ∀ n : ℕ, x (n + 1) ≠ x (n + 2)) :
    ∃! u : X, S u = u ∧ T u = u := by
  have h1α : 0 < 1 - α := by linarith
  set r : ℝ := β / (1 - α)
  have hr0 : 0 ≤ r := div_nonneg hβ (le_of_lt h1α)
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by linarith)
  have h2 : ∀ k : ℕ, x (2 * k + 2) = T (x (2 * k + 1)) := hx.apply_two_mul_add_two
  have h3 : ∀ k : ℕ, x (2 * k + 3) = S (x (2 * k + 2)) := fun k ↦ by
    simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_one (k + 1)
  have h4 : ∀ k : ℕ, x (2 * k + 4) = T (x (2 * k + 3)) := fun k ↦ by
    simpa [Nat.mul_add, Nat.add_assoc] using hx.apply_two_mul_add_two (k + 1)
  have hstep : ∀ n : ℕ, dist (x (n + 2)) (x (n + 3)) ≤ r * dist (x (n + 1)) (x (n + 2)) := by
    intro n
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · subst hk
      have hdne : dist (x (2 * k + 1)) (x (2 * k + 2)) ≠ 0 := dist_ne_zero.mpr (hne (2 * k))
      have hle := hcontr (x (2 * k + 2)) (x (2 * k + 1)) (hne (2 * k)).symm
      rw [← h3 k, ← h2 k, dist_comm (x (2 * k + 3)) (x (2 * k + 2)),
        dist_comm (x (2 * k + 2)) (x (2 * k + 1)), mul_div_cancel_right₀ _ hdne] at hle
      dsimp [r]; rw [div_mul_eq_mul_div, le_div_iff₀' h1α]; linarith
    · subst hk
      have hdne : dist (x (2 * k + 2)) (x (2 * k + 3)) ≠ 0 := dist_ne_zero.mpr (hne (2 * k + 1))
      have hle := hcontr (x (2 * k + 2)) (x (2 * k + 3)) (hne (2 * k + 1))
      rw [← h3 k, ← h4 k, mul_div_cancel_left₀ _ hdne] at hle
      have hle' :
          dist (x (2 * k + 3)) (x (2 * k + 4)) ≤ r * dist (x (2 * k + 2)) (x (2 * k + 3)) := by
        dsimp [r]; rw [div_mul_eq_mul_div, le_div_iff₀' h1α]; linarith
      simpa [Nat.add_assoc] using hle'
  have hcauchy : CauchySeq (fun n ↦ x (n + 1)) :=
    cauchySeq_of_le_geometric r (dist (x 1) (x 2)) hr1 fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc dist (x (n + 2)) (x (n + 3))
            ≤ r * dist (x (n + 1)) (x (n + 2)) := hstep n
          _ ≤ r * (dist (x 1) (x 2) * r ^ n) := mul_le_mul_of_nonneg_left ih hr0
          _ = dist (x 1) (x 2) * r ^ (n + 1) := by ring
  obtain ⟨u, htend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hodd : Tendsto (fun n ↦ x (2 * n + 1)) atTop (nhds u) :=
    htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hST_odd : Tendsto (fun n ↦ (S ∘ T) (x (2 * n + 1))) atTop (nhds u) := by
    have heq : (fun n ↦ (S ∘ T) (x (2 * n + 1))) = fun n ↦ x (2 * n + 3) :=
      funext fun n ↦ by simp only [Function.comp_apply]; rw [← h2 n, ← h3 n]
    rw [heq]
    exact htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
  have hSTu : S (T u) = u := tendsto_nhds_unique ((hST.tendsto u).comp hodd) hST_odd
  have hTu : T u = u := by
    by_contra hne
    have hpos : 0 < dist u (T u) := dist_pos.mpr (Ne.symm hne)
    have hle := hcontr (T u) u hne
    rw [hSTu, dist_comm (T u) u, mul_div_cancel_right₀ _ (dist_ne_zero.mpr (Ne.symm hne))] at hle
    nlinarith
  have hSu : S u = u := by have h := hSTu; rwa [hTu] at h
  refine ⟨u, ⟨hSu, hTu⟩, fun v ⟨hSv, hTv⟩ ↦ ?_⟩
  by_contra hvu
  have hpos : 0 < dist v u := dist_pos.mpr hvu
  have hle := hcontr v u hvu
  rw [hSv, hTu, dist_self, zero_mul, zero_div, mul_zero, zero_add] at hle
  nlinarith

end BackgroundTheorems

section SourceErrataCounterexamples

/-- Counterexample showing that the literal single-numerator formula printed in
Eq. (2.3) (omitting the second distance factor in the rational terms) does not
guarantee a common fixed point even when the coincidence clause
$d(Ax, Ay) = 0 \implies d(Sx, Ty) = 0$
of Definition 2.11 holds and the maps are continuous and commuting on a compact metric space:
on $X = \{0, 1/10\} \subset \mathbb{R}$ with $A = \mathrm{id}$, $S = T$ swapping $0$ and $1/10$,
and $\varphi(t) = \frac{1}{2} t$, both clauses of the literal single-numerator condition hold while
$S, T, A$ have no common fixed point. -/
theorem singleNumerator_not_commonFixedPt :
    let X := ({(0 : ℝ), 1 / 10} : Set ℝ)
    let A : X → X := id
    let S : X → X := fun x ↦ if x.1 = 0 then ⟨1 / 10, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
    let T : X → X := S
    let φ : ℝ → ℝ := fun t ↦ (1 / 2) * t
    IsControlFunction φ ∧
      (∀ x y : X,
        (A x ≠ A y → dist (S x) (T y) ≤ φ (max (dist (A x) (A y))
          (max (dist (A x) (S x) / dist (A x) (A y))
               (dist (A x) (T y) / dist (A x) (A y))))) ∧
        (dist (A x) (A y) = 0 → dist (S x) (T y) = 0)) ∧
      ¬ ∃ u : X, S u = u ∧ T u = u ∧ A u = u := by
  intro X A S T φ
  refine ⟨isControlFunction_const_mul (by norm_num) (by norm_num), fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩, ?_⟩
  · have hdist1 : dist (A x) (A y) = 1 / 10 := by
      rcases x with ⟨xval, hx⟩; rcases y with ⟨yval, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · simp [A, Subtype.dist_eq, Real.dist_eq]
      · simp [A, Subtype.dist_eq, Real.dist_eq]
      · exact False.elim (hxy rfl)
    have hnumS : dist (A x) (S x) = 1 / 10 := by
      rcases x with ⟨xval, hx⟩
      rcases hx with rfl | rfl <;> simp [A, S, Subtype.dist_eq, Real.dist_eq]
    have hS1 : (1 : ℝ) ≤ dist (A x) (S x) / dist (A x) (A y) := by
      rw [hnumS, hdist1, div_self (by norm_num)]
    have hlhs : dist (S x) (T y) = 1 / 10 := by
      rcases x with ⟨xval, hx⟩; rcases y with ⟨yval, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · simp [S, T, Subtype.dist_eq, Real.dist_eq]
      · simp [S, T, Subtype.dist_eq, Real.dist_eq]
      · exact False.elim (hxy rfl)
    have hmax : (1 : ℝ) ≤ max (dist (A x) (A y))
        (max (dist (A x) (S x) / dist (A x) (A y))
             (dist (A x) (T y) / dist (A x) (A y))) :=
      le_max_of_le_right (le_max_of_le_left hS1)
    change dist (S x) (T y) ≤ (1 / 2) * _
    linarith
  · intro hd
    have heq : x = y := dist_eq_zero.mp hd
    subst heq
    exact dist_self _
  · rintro ⟨⟨u, hu⟩, hSu, _, _⟩
    have hval := congrArg Subtype.val hSu
    rcases hu with rfl | rfl <;> norm_num [S] at hval

/-- Counterexample showing that dropping the coincidence clause $d(Ax, Ay) = 0 \implies
d(Sx, Ty) = 0$ in Note 4.9 allows non-Cauchy $(S, T, A)$-orbits even
under the product inequality Eq. (4.2) with $\varphi(t) = \frac{1}{2} t$. -/
theorem note_3_8_counterexample :
    let X := ({(0 : ℝ), 1, 2} : Set ℝ)
    let A : X → X := fun x ↦
      if x.1 = 2 then ⟨1, Or.inr (Or.inl rfl)⟩ else ⟨0, Or.inl rfl⟩
    let S : X → X := fun x ↦
      if x.1 = 2 then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr (Or.inl rfl)⟩
    let T : X → X := fun x ↦
      if x.1 = 2 then ⟨1, Or.inr (Or.inl rfl)⟩ else ⟨0, Or.inl rfl⟩
    let φ : ℝ → ℝ := fun t ↦ (1 / 2) * t
    let x : ℕ → X := fun n ↦
      if n % 4 = 0 ∨ n % 4 = 3 then ⟨2, Or.inr (Or.inr rfl)⟩
      else if n % 4 = 1 then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr (Or.inl rfl)⟩
    IsRationalPhiContractiveProd φ S T A ∧
      IsSTAOrbit S T A ⟨2, Or.inr (Or.inr rfl)⟩ x ∧ ¬ CauchySeq (fun n ↦ A (x (n + 1))) := by
  intro X A S T φ x
  rw [isRationalPhiContractiveProd_iff, isSTAOrbit_iff]
  refine ⟨⟨isControlFunction_const_mul (by norm_num) (by norm_num), fun p q ↦ ?_⟩,
    ⟨by simp [x], fun n ↦ ?_⟩, fun hcauchy ↦ ?_⟩
  · have hzero : dist (S p) (T q) * dist (A p) (A q) = 0 := by
      rcases p with ⟨pv, hp⟩; rcases q with ⟨qv, hq⟩
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        simp [A, S, T, Subtype.dist_eq, Real.dist_eq]
    rw [hzero]
    exact (isControlFunction_const_mul (by norm_num) (by norm_num)).apply_nonneg
      (le_max_of_le_left (sq_nonneg _))
  · rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
    · have he : Even n := ⟨n / 2, by omega⟩
      simp [x, A, S, he, h, show (n + 1) % 4 = 1 by omega]
    · have ho : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨n / 2, by omega⟩
      simp [x, A, T, ho, h, show (n + 1) % 4 = 2 by omega]
    · have he : Even n := ⟨n / 2, by omega⟩
      simp [x, A, S, he, h, show (n + 1) % 4 = 3 by omega]
    · have ho : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨n / 2, by omega⟩
      simp [x, A, T, ho, h, show (n + 1) % 4 = 0 by omega]
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
    have h4N : dist (A (x (4 * N + 1))) (A (x (4 * N + 3))) < 1 := hN (4 * N) (by omega)
      (4 * N + 2) (by omega)
    have h0 : (4 * N + 1) % 4 = 1 := by omega
    have h2 : (4 * N + 3) % 4 = 3 := by omega
    simp [x, A, h0, h2, Subtype.dist_eq, Real.dist_eq] at h4N

end SourceErrataCounterexamples

end

end Papers.arxiv_2509_06960

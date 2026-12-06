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

public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2509_06960.Defs

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Convergence of Common Fixed Points for Rational $\varphi$-Contractive Sequences

This module formalizes Section 5 (Theorem 5.1) and the Section 2 background sequence-convergence
theorem of Jaggi (Theorem 2.5) from `arXiv:2509.06960v1` under standard Lean axioms.

## Main declarations

- `unique_commonFixedPt_of_isRationalPhiContractive₂`: uniqueness of a common fixed point of
  $(S', A)$ under the two-map rational $\varphi$-contractive condition.
- `tendsto_commonFixedPt_imp`: forward implication and limit uniqueness in Theorem 5.1 (if
  $u_n \to u$ where $u_n$ is a common fixed point of $(S_n, A)$ and $S_n \to S$ pointwise with
  $A$ continuous, then $S u = A u = u$ uniquely).
- `tendsto_of_commonFixedPt_of_isBounded`: converse implication and limit uniqueness in Theorem 5.1
  when the sequence $(u_n)$ is bounded.
- `tendsto_of_commonFixedPt_of_tendsto_sub_atTop`: converse implication and limit uniqueness in
  Theorem 5.1 when $t - \varphi(t) \to \infty$ as $t \to \infty$, requiring no boundedness
  hypothesis on $(u_n)$.
- `tendsto_commonFixedPt_iff_of_isBounded`: full equivalence $u_n \to u \iff S u = A u = u$ of
  Theorem 5.1 for bounded sequences $(u_n)$.
- `jaggi_thm_1_7`: Jaggi's 1975 fixed-point convergence theorem (Theorem 2.5, Eq. (2.2)), deduced as
  the specialization $A = \mathrm{id}$ and $\varphi(t) = (\alpha + \beta) t$.
- `thm_4_1_unbounded_counterexample`: counterexample showing the unamended converse of
  Theorem 5.1 fails without boundedness or coercivity.

## Source correspondence

- Source: `Orbitally_complete_metric_spaces.tex` (`arXiv:2509.06960v1`)
- Section 2 (`Preliminaries`), Theorem 2.5 (Eq. (2.2), lines 136–146): `jaggi_thm_1_7`.
- Section 5 (`Convergence of fixed points for \varphi-contractive inequality involving rational
  expressions`), Theorem 5.1 (lines 920–1023):
  `unique_commonFixedPt_of_isRationalPhiContractive₂`, `tendsto_commonFixedPt_imp`,
  `tendsto_of_commonFixedPt_of_isBounded`, `tendsto_of_commonFixedPt_of_tendsto_sub_atTop`,
  `tendsto_commonFixedPt_iff_of_isBounded`.
-/

namespace Papers.arxiv_2509_06960

public section

open Filter Set

section Convergence

universe u

variable {X : Type u} [MetricSpace X]

private lemma dist_image_le_phi_add {φ : ℝ → ℝ} {S' A : X → X} {u' u w : X}
    (hS : IsRationalPhiContractive₂ φ S' A) (hu' : S' u' = u' ∧ A u' = u') (hAu : A u = u) :
    dist (S' u') (S' u) ≤ φ (dist u' u + dist u w + dist w (S' u)) := by
  have hS' : IsRationalPhiContractive φ S' S' A := isRationalPhiContractive₂_iff.mp hS
  have hφ : IsControlFunction φ := (isRationalPhiContractive_iff.mp hS').1
  set rhs : ℝ := dist u' u + dist u w + dist w (S' u)
  have hrhs : 0 ≤ rhs := by
    dsimp [rhs]
    linarith [show (0 : ℝ) ≤ dist u' u from dist_nonneg,
      show (0 : ℝ) ≤ dist u w from dist_nonneg,
      show (0 : ℝ) ≤ dist w (S' u) from dist_nonneg]
  rcases eq_or_ne u' u with rfl | hne
  · rw [dist_self]
    exact hφ.apply_nonneg hrhs
  · have hAne : A u' ≠ A u := by rwa [hu'.2, hAu]
    have hle : dist (S' u') (S' u) ≤ φ (rationalContractiveExpr S' S' A u' u) :=
      hS'.dist_le hAne
    have hmax : rationalContractiveExpr S' S' A u' u ≤ rhs := by
      rw [rationalContractiveExpr_def, hu'.1, hu'.2, hAu]
      have hdne : dist u' u ≠ 0 := dist_ne_zero.mpr hne
      have h1 : dist u' u ≤ rhs := by
        dsimp [rhs]
        linarith [show (0 : ℝ) ≤ dist u w from dist_nonneg,
          show (0 : ℝ) ≤ dist w (S' u) from dist_nonneg]
      have h2 : dist u' u' * dist u (S' u) / dist u' u ≤ rhs := by
        simpa using hrhs
      have h3 : dist u' (S' u) * dist u u' / dist u' u ≤ rhs := by
        rw [dist_comm u u', mul_div_cancel_right₀ _ hdne]
        dsimp [rhs]
        linarith [dist_triangle u' u (S' u), dist_triangle u w (S' u)]
      exact max_le h1 (max_le h2 h3)
    exact le_trans hle (hφ.monotoneOn (rationalContractiveExpr_nonneg S' S' A u' u) hrhs hmax)

private lemma limit_commonFixedPt_unique {φ : ℝ → ℝ} {S : ℕ → X → X} {A S_lim : X → X}
    {u : ℕ → X} {u_lim z : X}
    (hS : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A)
    (hu : ∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x)))
    (hulim : Tendsto u atTop (nhds u_lim))
    (hSz : S_lim z = z) (hAz : A z = z) :
    z = u_lim := by
  have hφ : IsControlFunction φ :=
    (isRationalPhiContractive_iff.mp (isRationalPhiContractive₂_iff.mp (hS 0))).1
  set d : ℝ := dist u_lim z
  have hd0 : 0 ≤ d := dist_nonneg
  have hbound (n : ℕ) :
      dist (u n) z ≤ φ (dist (u n) z + dist z (S n z)) + dist (S n z) z := by
    calc dist (u n) z = dist (S n (u n)) z := by rw [(hu n).1]
      _ ≤ dist (S n (u n)) (S n z) + dist (S n z) z := dist_triangle _ _ _
      _ ≤ φ (dist (u n) z + dist z z + dist z (S n z)) + dist (S n z) z :=
          add_le_add_left (dist_image_le_phi_add (w := z) (hS n) (hu n) hAz) _
      _ = φ (dist (u n) z + dist z (S n z)) + dist (S n z) z := by rw [dist_self, add_zero]
  have h1 : Tendsto (fun n ↦ dist (u n) z) atTop (nhds d) :=
    hulim.dist tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ dist (S n z) z) atTop (nhds 0) := by
    simpa [hSz] using (hSlim z).dist (tendsto_const_nhds (x := z))
  have h3 : Tendsto (fun n ↦ dist z (S n z)) atTop (nhds 0) := by
    simpa [hSz] using (tendsto_const_nhds (x := z)).dist (hSlim z)
  have harg : Tendsto (fun n ↦ dist (u n) z + dist z (S n z)) atTop (nhds d) := by
    simpa using h1.add h3
  have hphi : Tendsto (fun n ↦ φ (dist (u n) z + dist z (S n z))) atTop (nhds (φ d)) :=
    (hφ.continuousOn d hd0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
        (Eventually.of_forall fun _ ↦ add_nonneg dist_nonneg dist_nonneg))
  have hrhs :
      Tendsto (fun n ↦ φ (dist (u n) z + dist z (S n z)) + dist (S n z) z)
        atTop (nhds (φ d)) := by
    simpa using hphi.add h2
  have hd_le : d ≤ φ d := le_of_tendsto_of_tendsto h1 hrhs (Eventually.of_forall hbound)
  have hd_eq : d = 0 := by
    by_contra hne
    have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
    linarith [hφ.apply_lt_self hpos]
  exact (dist_eq_zero.mp hd_eq).symm

/-- Each common fixed point $u_n$ of $(S_n, A)$ under the two-map rational $\varphi$-contractive
condition is unique. -/
theorem unique_commonFixedPt_of_isRationalPhiContractive₂ {φ : ℝ → ℝ} {S' A : X → X} {u' z : X}
    (hS : IsRationalPhiContractive₂ φ S' A) (hu : S' u' = u' ∧ A u' = u')
    (hz : S' z = z ∧ A z = z) : z = u' := by
  have hφ : IsControlFunction φ :=
    (isRationalPhiContractive_iff.mp (isRationalPhiContractive₂_iff.mp hS)).1
  have hle : dist u' z ≤ φ (dist u' z) := by
    simpa [hu.1, hz.1] using dist_image_le_phi_add (w := z) hS hu hz.2
  by_contra hne
  have hpos : 0 < dist u' z := dist_pos.mpr (Ne.symm hne)
  linarith [hφ.apply_lt_self hpos]

/-- Theorem 5.1 (forward direction and limit uniqueness): if $A$ is continuous, $(S_n, A)$
satisfies the rational $\varphi$-contractive condition with common fixed point $u_n$,
$S_n \to S$ pointwise, and $u_n \to u$, then $S u = A u = u$ and $u$ is the unique common fixed
point of $S$ and $A$. -/
theorem tendsto_commonFixedPt_imp {φ : ℝ → ℝ} {S : ℕ → X → X} {A S_lim : X → X}
    {u : ℕ → X} {u_lim : X}
    (hA : Continuous A)
    (hS : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A)
    (hu : ∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x)))
    (hulim : Tendsto u atTop (nhds u_lim)) :
    (S_lim u_lim = u_lim ∧ A u_lim = u_lim) ∧
      ∀ z : X, S_lim z = z → A z = z → z = u_lim := by
  have hφ : IsControlFunction φ :=
    (isRationalPhiContractive_iff.mp (isRationalPhiContractive₂_iff.mp (hS 0))).1
  have hAulim : A u_lim = u_lim := by
    have hAu1 : Tendsto (fun n ↦ A (u n)) atTop (nhds (A u_lim)) :=
      (hA.tendsto u_lim).comp hulim
    have hAu2 : Tendsto (fun n ↦ A (u n)) atTop (nhds u_lim) :=
      hulim.congr fun n ↦ (hu n).2.symm
    exact tendsto_nhds_unique hAu1 hAu2
  have hSulim : S_lim u_lim = u_lim := by
    set d : ℝ := dist u_lim (S_lim u_lim)
    have hd0 : 0 ≤ d := dist_nonneg
    have hbound (n : ℕ) :
        d ≤ dist u_lim (u n) +
          φ (dist (u n) u_lim + d + dist (S_lim u_lim) (S n u_lim)) +
          dist (S n u_lim) (S_lim u_lim) := by
      calc d = dist u_lim (S_lim u_lim) := rfl
        _ ≤ dist u_lim (S n (u n)) + dist (S n (u n)) (S n u_lim) +
              dist (S n u_lim) (S_lim u_lim) := dist_triangle4 _ _ _ _
        _ = dist u_lim (u n) + dist (S n (u n)) (S n u_lim) +
              dist (S n u_lim) (S_lim u_lim) := by rw [(hu n).1]
        _ ≤ dist u_lim (u n) +
              φ (dist (u n) u_lim + d + dist (S_lim u_lim) (S n u_lim)) +
              dist (S n u_lim) (S_lim u_lim) := by
            gcongr
            exact dist_image_le_phi_add (hS n) (hu n) hAulim
    have h1 : Tendsto (fun n ↦ dist u_lim (u n)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := u_lim)).dist hulim
    have h2 : Tendsto (fun n ↦ dist (u n) u_lim) atTop (nhds 0) := by
      simpa using hulim.dist (tendsto_const_nhds (x := u_lim))
    have h3 : Tendsto (fun n ↦ dist (S n u_lim) (S_lim u_lim)) atTop (nhds 0) := by
      simpa using (hSlim u_lim).dist (tendsto_const_nhds (x := S_lim u_lim))
    have h4 : Tendsto (fun n ↦ dist (S_lim u_lim) (S n u_lim)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := S_lim u_lim)).dist (hSlim u_lim)
    have harg :
        Tendsto (fun n ↦ dist (u n) u_lim + d + dist (S_lim u_lim) (S n u_lim))
          atTop (nhds d) := by
      simpa using (h2.add tendsto_const_nhds).add h4
    have hphi :
        Tendsto (fun n ↦ φ (dist (u n) u_lim + d + dist (S_lim u_lim) (S n u_lim)))
          atTop (nhds (φ d)) :=
      (hφ.continuousOn d hd0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun _ ↦ add_nonneg (add_nonneg dist_nonneg hd0) dist_nonneg))
    have hrhs :
        Tendsto
          (fun n ↦ dist u_lim (u n) +
            φ (dist (u n) u_lim + d + dist (S_lim u_lim) (S n u_lim)) +
            dist (S n u_lim) (S_lim u_lim))
          atTop (nhds (φ d)) := by
      simpa using (h1.add hphi).add h3
    have hd_le : d ≤ φ d :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall hbound)
    have hd_eq : d = 0 := by
      by_contra hne
      have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
      linarith [hφ.apply_lt_self hpos]
    exact (dist_eq_zero.mp hd_eq).symm
  exact ⟨⟨hSulim, hAulim⟩, fun z hSz hAz ↦ limit_commonFixedPt_unique hS hu hSlim hulim hSz hAz⟩

/-- Theorem 5.1 (converse direction and limit uniqueness for bounded sequences): if $(S_n, A)$
satisfies the rational $\varphi$-contractive condition with common fixed point $u_n$,
$S_n \to S$ pointwise, $S u = A u = u$, and $(u_n)$ is bounded, then $u_n \to u$ and $u$ is
the unique common fixed point of $S$ and $A$. -/
theorem tendsto_of_commonFixedPt_of_isBounded {φ : ℝ → ℝ} {S : ℕ → X → X} {A S_lim : X → X}
    {u : ℕ → X} {u_lim : X}
    (hS : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A)
    (hu : ∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x)))
    (hulim : S_lim u_lim = u_lim ∧ A u_lim = u_lim)
    (hbdd : Bornology.IsBounded (range u)) :
    Tendsto u atTop (nhds u_lim) ∧
      ∀ z : X, S_lim z = z → A z = z → z = u_lim := by
  have hφ : IsControlFunction φ :=
    (isRationalPhiContractive_iff.mp (isRationalPhiContractive₂_iff.mp (hS 0))).1
  obtain ⟨M, hM_ball⟩ := hbdd.subset_closedBall u_lim
  have hM : ∀ n : ℕ, dist (u n) u_lim ≤ M := fun n ↦
    Metric.mem_closedBall.mp (hM_ball (mem_range_self n))
  let e : ℕ → ℝ := fun n ↦ dist (S n u_lim) (S_lim u_lim)
  have he_lim : Tendsto e atTop (nhds 0) := by
    simpa [e] using (hSlim u_lim).dist (tendsto_const_nhds (x := S_lim u_lim))
  have hstep (n : ℕ) : dist (u n) u_lim ≤ φ (dist (u n) u_lim + e n) + e n := by
    calc dist (u n) u_lim = dist (S n (u n)) (S_lim u_lim) := by rw [(hu n).1, hulim.1]
      _ ≤ dist (S n (u n)) (S n u_lim) + e n := dist_triangle _ _ _
      _ ≤ φ (dist (u n) u_lim + dist u_lim u_lim + dist u_lim (S n u_lim)) + e n :=
          add_le_add_left (dist_image_le_phi_add (w := u_lim) (hS n) (hu n) hulim.2) _
      _ = φ (dist (u n) u_lim + e n) + e n := by
          simp [e, dist_comm u_lim (S n u_lim), hulim.1]
  have htend : Tendsto u atTop (nhds u_lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M' : ℝ := max M ε + ε / 2
    have hεM' : ε ≤ M' := by
      dsimp [M']
      linarith [le_max_right M ε]
    have hsub0 : Icc ε M' ⊆ Ici 0 := fun t ht ↦ le_trans (le_of_lt hε) ht.1
    have hcont : ContinuousOn (fun t ↦ t - φ t) (Icc ε M') :=
      continuousOn_id.sub (hφ.continuousOn.mono hsub0)
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ε, left_mem_Icc.mpr hεM'⟩ hcont
    set δ : ℝ := t₀ - φ t₀
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hε ht₀.1
    have hδ_pos : 0 < δ := sub_pos.mpr (hφ.apply_lt_self ht₀_pos)
    let η : ℝ := min (ε / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ_pos)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he_lim η hη_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hge
    push Not at hge
    have he_lt : e n < η := by
      have h0 : 0 ≤ e n := dist_nonneg
      simpa [Real.dist_eq, abs_of_nonneg h0] using hN n hn
    have he_le_half_eps : e n ≤ ε / 2 := le_trans (le_of_lt he_lt) (min_le_left _ _)
    have he_lt_half_δ : e n < δ / 2 := lt_of_lt_of_le he_lt (min_le_right _ _)
    set s : ℝ := dist (u n) u_lim + e n
    have hs_mem : s ∈ Icc ε M' := by
      refine ⟨by dsimp [s]; linarith [show (0 : ℝ) ≤ e n from dist_nonneg], ?_⟩
      dsimp [s, M']
      linarith [hM n, le_max_left M ε]
    have hδ_le : δ ≤ s - φ s := hmin hs_mem
    have h1 := hstep n
    dsimp [s] at hδ_le h1
    linarith
  exact ⟨htend, fun z hSz hAz ↦ limit_commonFixedPt_unique hS hu hSlim htend hSz hAz⟩

/-- Theorem 5.1 (converse direction and limit uniqueness under coercive $t - \varphi(t)$):
when $t - \varphi(t) \to \infty$ as $t \to \infty$ (for instance $\varphi(t) = c t$ with
$c \in [0, 1)$), $S u = A u = u$ implies $u_n \to u$ and uniqueness of $u$ without assuming
boundedness of $(u_n)$. -/
theorem tendsto_of_commonFixedPt_of_tendsto_sub_atTop {φ : ℝ → ℝ} {S : ℕ → X → X}
    {A S_lim : X → X} {u : ℕ → X} {u_lim : X}
    (hS : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A)
    (hu : ∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x)))
    (hulim : S_lim u_lim = u_lim ∧ A u_lim = u_lim)
    (hcoercive : Tendsto (fun t ↦ t - φ t) atTop atTop) :
    Tendsto u atTop (nhds u_lim) ∧
      ∀ z : X, S_lim z = z → A z = z → z = u_lim := by
  let e : ℕ → ℝ := fun n ↦ dist (S n u_lim) (S_lim u_lim)
  have he_lim : Tendsto e atTop (nhds 0) := by
    simpa [e] using (hSlim u_lim).dist (tendsto_const_nhds (x := S_lim u_lim))
  have hstep (n : ℕ) : dist (u n) u_lim ≤ φ (dist (u n) u_lim + e n) + e n := by
    calc dist (u n) u_lim = dist (S n (u n)) (S_lim u_lim) := by rw [(hu n).1, hulim.1]
      _ ≤ dist (S n (u n)) (S n u_lim) + e n := dist_triangle _ _ _
      _ ≤ φ (dist (u n) u_lim + dist u_lim u_lim + dist u_lim (S n u_lim)) + e n :=
          add_le_add_left (dist_image_le_phi_add (w := u_lim) (hS n) (hu n) hulim.2) _
      _ = φ (dist (u n) u_lim + e n) + e n := by
          simp [e, dist_comm u_lim (S n u_lim), hulim.1]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp he_lim 1 zero_lt_one
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hcoercive 3
  set R : ℝ := max B 0
  have htail : ∀ n ≥ N₀, dist (u n) u_lim ≤ R := by
    intro n hn
    by_contra hgt
    push Not at hgt
    have he_le : e n ≤ 1 := by
      have h0 : 0 ≤ e n := dist_nonneg
      have hlt := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt
      exact le_of_lt hlt
    set s : ℝ := dist (u n) u_lim + e n
    have hsB : B ≤ s := by
      have hR : B ≤ R := le_max_left B 0
      have he0 : 0 ≤ e n := dist_nonneg
      dsimp [s]
      linarith
    have h3 : 3 ≤ s - φ s := hB s hsB
    have h1 := hstep n
    dsimp [s] at h3 h1
    linarith
  have hbdd : Bornology.IsBounded (range u) := by
    let M₀ : ℝ := (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one
      fun n ↦ dist (u n) u_lim
    refine (Metric.isBounded_closedBall (x := u_lim) (r := max M₀ R)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall]
    rcases le_or_gt n N₀ with hle | hgt
    · exact le_trans (Finset.le_sup' (fun k ↦ dist (u k) u_lim)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))) (le_max_left _ _)
    · exact le_trans (htail n (le_of_lt hgt)) (le_max_right _ _)
  exact tendsto_of_commonFixedPt_of_isBounded hS hu hSlim hulim hbdd

/-- Theorem 5.1 (full equivalence): under the hypotheses of Theorem 5.1 and boundedness of
$(u_n)$, $u_n \to u$ if and only if $S u = A u = u$. -/
theorem tendsto_commonFixedPt_iff_of_isBounded {φ : ℝ → ℝ} {S : ℕ → X → X} {A S_lim : X → X}
    {u : ℕ → X} {u_lim : X}
    (hA : Continuous A)
    (hS : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A)
    (hu : ∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x)))
    (hbdd : Bornology.IsBounded (range u)) :
    Tendsto u atTop (nhds u_lim) ↔ S_lim u_lim = u_lim ∧ A u_lim = u_lim :=
  ⟨fun h ↦ (tendsto_commonFixedPt_imp hA hS hu hSlim h).1,
   fun h ↦ (tendsto_of_commonFixedPt_of_isBounded hS hu hSlim h hbdd).1⟩

/-- Theorem 2.5 (Jaggi, 1975): if $S_n$ satisfies the rational contraction inequality
$d(S_n x, S_n y) \le \alpha\, d(x, S_n x)\, d(y, S_n y) / d(x, y) + \beta\, d(x, y)$ for $x \ne y$
with $\alpha, \beta \ge 0$ and $\alpha + \beta < 1$, $S_n u_n = u_n$, and $S_n \to S$ pointwise,
then $u_n \to u$ if and only if $S u = u$, and such a fixed point $u$ is unique. -/
theorem jaggi_thm_1_7 {S : ℕ → X → X} {S_lim : X → X} {u : ℕ → X} {u_lim : X} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    (hu : ∀ n : ℕ, S n (u n) = u n)
    (hcontr : ∀ (n : ℕ) (x y : X), x ≠ y →
      dist (S n x) (S n y) ≤
        α * dist x (S n x) * dist y (S n y) / dist x y + β * dist x y)
    (hSlim : ∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x))) :
    (Tendsto u atTop (nhds u_lim) ↔ S_lim u_lim = u_lim) ∧
      (S_lim u_lim = u_lim → ∀ z : X, S_lim z = z → z = u_lim) := by
  let φ : ℝ → ℝ := fun t ↦ (α + β) * t
  have hφ : IsControlFunction φ := isControlFunction_const_mul (add_nonneg hα hβ) hαβ
  have hS_contr : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) id := by
    intro n
    rw [isRationalPhiContractive₂_iff, isRationalPhiContractive_iff]
    refine ⟨hφ, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · have hne : x ≠ y := hxy
      set M : ℝ := rationalContractiveExpr (S n) (S n) id x y
      have hM1 : dist x y ≤ M := by
        dsimp [M]
        rw [rationalContractiveExpr_def]
        exact le_max_left _ _
      have hM2 : dist x (S n x) * dist y (S n y) / dist x y ≤ M := by
        dsimp [M]
        rw [rationalContractiveExpr_def]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      calc dist (S n x) (S n y)
          ≤ α * (dist x (S n x) * dist y (S n y) / dist x y) + β * dist x y := by
            simpa [mul_div_assoc, mul_assoc] using hcontr n x y hne
        _ ≤ α * M + β * M :=
            add_le_add (mul_le_mul_of_nonneg_left hM2 hα) (mul_le_mul_of_nonneg_left hM1 hβ)
        _ = φ M := by dsimp [φ]; ring
    · have heq : x = y := dist_eq_zero.mp hxy
      subst heq
      exact dist_self _
  have hcoercive : Tendsto (fun t ↦ t - φ t) atTop atTop := by
    have heq : (fun t ↦ t - φ t) = fun t ↦ (1 - (α + β)) * t := by
      ext t
      dsimp [φ]
      ring
    rw [heq]
    exact Tendsto.const_mul_atTop (sub_pos.mpr hαβ) tendsto_id
  refine ⟨⟨fun h ↦ (tendsto_commonFixedPt_imp continuous_id hS_contr
      (fun n ↦ ⟨hu n, rfl⟩) hSlim h).1.1,
    fun h ↦ (tendsto_of_commonFixedPt_of_tendsto_sub_atTop hS_contr
      (fun n ↦ ⟨hu n, rfl⟩) hSlim ⟨h, rfl⟩ hcoercive).1⟩,
    fun h z hz ↦ (tendsto_of_commonFixedPt_of_tendsto_sub_atTop hS_contr
      (fun n ↦ ⟨hu n, rfl⟩) hSlim ⟨h, rfl⟩ hcoercive).2 z hz rfl⟩

private structure CounterPt : Type where
  val : Option (ℕ × Bool)

private def counterCenter : CounterPt := ⟨none⟩
private def counterW (n : ℕ) : CounterPt := ⟨some (n, false)⟩
private def counterU (n : ℕ) : CounterPt := ⟨some (n, true)⟩

private lemma counterU_inj {m n : ℕ} (h : counterU m = counterU n) : m = n := by
  simpa [counterU] using congrArg CounterPt.val h

private def counterBranch (x : CounterPt) : ℕ :=
  match x.val with
  | none => 0
  | some (n, _) => n + 1

private noncomputable def counterRad (x : CounterPt) : ℝ :=
  match x.val with
  | none => 0
  | some (n, false) => 1 / ((n : ℝ) + 2)
  | some (n, true) => (n : ℝ) + 3

private lemma counterRad_nonneg (x : CounterPt) : 0 ≤ counterRad x := by
  rcases x with ⟨_ | ⟨n, _ | _⟩⟩
  · exact le_rfl
  · dsimp [counterRad]; positivity
  · dsimp [counterRad]; positivity

private lemma counterRad_pos_of_ne_center {x : CounterPt} (hx : x ≠ counterCenter) :
    0 < counterRad x := by
  rcases x with ⟨_ | ⟨n, _ | _⟩⟩
  · exact absurd rfl hx
  · dsimp [counterRad]; positivity
  · dsimp [counterRad]; positivity

private noncomputable def counterDist (x y : CounterPt) : ℝ :=
  if counterBranch x = counterBranch y then |counterRad x - counterRad y|
  else counterRad x + counterRad y

private lemma counterDist_same {x y : CounterPt} (h : counterBranch x = counterBranch y) :
    counterDist x y = |counterRad x - counterRad y| := by
  simp [counterDist, h]

private lemma counterDist_diff {x y : CounterPt} (h : counterBranch x ≠ counterBranch y) :
    counterDist x y = counterRad x + counterRad y := by
  simp [counterDist, h]

private lemma counterDist_self (x : CounterPt) : counterDist x x = 0 := by
  simp [counterDist]

private lemma counterDist_comm (x y : CounterPt) : counterDist x y = counterDist y x := by
  by_cases h : counterBranch x = counterBranch y
  · rw [counterDist_same h, counterDist_same h.symm, abs_sub_comm]
  · rw [counterDist_diff h, counterDist_diff (Ne.symm h), add_comm]

private lemma counterDist_triangle (x y z : CounterPt) :
    counterDist x z ≤ counterDist x y + counterDist y z := by
  have hx := counterRad_nonneg x
  have hy := counterRad_nonneg y
  have hz := counterRad_nonneg z
  by_cases hxz : counterBranch x = counterBranch z <;>
    by_cases hxy : counterBranch x = counterBranch y <;>
    by_cases hyz : counterBranch y = counterBranch z
  · rw [counterDist_same hxz, counterDist_same hxy, counterDist_same hyz]
    exact abs_sub_le (counterRad x) (counterRad y) (counterRad z)
  · exact absurd (hxy.symm.trans hxz) hyz
  · exact absurd (hxz.trans hyz.symm) hxy
  · rw [counterDist_same hxz, counterDist_diff hxy, counterDist_diff hyz]
    have habs : |counterRad x - counterRad z| ≤ counterRad x + counterRad z :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  · exact absurd (hxy.trans hyz) hxz
  · rw [counterDist_diff hxz, counterDist_same hxy, counterDist_diff hyz]
    linarith [le_abs_self (counterRad x - counterRad y)]
  · rw [counterDist_diff hxz, counterDist_diff hxy, counterDist_same hyz]
    linarith [le_abs_self (counterRad z - counterRad y), abs_sub_comm (counterRad y) (counterRad z)]
  · rw [counterDist_diff hxz, counterDist_diff hxy, counterDist_diff hyz]
    linarith

private lemma counterEq_of_dist_eq_zero {x y : CounterPt} (h : counterDist x y = 0) : x = y := by
  by_cases hbr : counterBranch x = counterBranch y
  · rw [counterDist_same hbr] at h
    have hrad : counterRad x = counterRad y := sub_eq_zero.mp (abs_eq_zero.mp h)
    rcases x with ⟨_ | ⟨n, b₁⟩⟩ <;> rcases y with ⟨_ | ⟨m, b₂⟩⟩
    · rfl
    · simp [counterBranch] at hbr
    · simp [counterBranch] at hbr
    · simp only [counterBranch, Nat.add_right_cancel_iff] at hbr
      subst hbr
      cases b₁ <;> cases b₂
      · rfl
      · dsimp [counterRad] at hrad
        have h1 : 1 / ((n : ℝ) + 2) < 1 :=
          div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2) |>.mpr (by linarith)
        linarith
      · dsimp [counterRad] at hrad
        have h1 : 1 / ((n : ℝ) + 2) < 1 :=
          div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2) |>.mpr (by linarith)
        linarith
      · rfl
  · rw [counterDist_diff hbr] at h
    have hx0 : counterRad x = 0 := by linarith [counterRad_nonneg x, counterRad_nonneg y]
    have hy0 : counterRad y = 0 := by linarith [counterRad_nonneg x, counterRad_nonneg y]
    have hx : x = counterCenter := by
      by_contra hne
      linarith [counterRad_pos_of_ne_center hne]
    have hy : y = counterCenter := by
      by_contra hne
      linarith [counterRad_pos_of_ne_center hne]
    rw [hx, hy]

private noncomputable instance : MetricSpace CounterPt :=
  { dist := counterDist
    dist_self := counterDist_self
    dist_comm := counterDist_comm
    dist_triangle := counterDist_triangle
    eq_of_dist_eq_zero := counterEq_of_dist_eq_zero }

/-- Counterexample showing that the unamended converse of Theorem 5.1 is false
without an extra boundedness hypothesis on $(u_n)$ or coercivity of $t - \varphi(t)$: on a star
metric space with control function $\varphi(t) = t^3 / (1 + t^2)$, continuous $A$, pointwise limit
$S_n \to S_{\lim}$ with common fixed point $u_{\lim}$ of $(S_{\lim}, A)$, and common fixed point
$u_n$ of $(S_n, A)$, the sequence $(u_n)$ diverges from $u_{\lim}$. -/
theorem thm_4_1_unbounded_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (φ : ℝ → ℝ) (S : ℕ → X → X) (A S_lim : X → X)
      (u : ℕ → X) (u_lim : X),
      Continuous A ∧
      (∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A) ∧
      (∀ n : ℕ, S n (u n) = u n ∧ A (u n) = u n) ∧
      (∀ x : X, Tendsto (fun n ↦ S n x) atTop (nhds (S_lim x))) ∧
      (S_lim u_lim = u_lim ∧ A u_lim = u_lim) ∧
      ¬ Tendsto u atTop (nhds u_lim) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 3 / (1 + t ^ 2)
  let u_lim : CounterPt := counterCenter
  let u : ℕ → CounterPt := counterU
  let A : CounterPt → CounterPt := fun x ↦ match x.val with
    | some (n, true) => counterU n
    | _ => counterCenter
  let S : ℕ → CounterPt → CounterPt := fun n x ↦ match x.val with
    | some (m, true) => if m = n then counterU n else counterW n
    | _ => counterW n
  let S_lim : CounterPt → CounterPt := fun _ ↦ counterCenter
  have hφ : IsControlFunction φ := by
    rw [isControlFunction_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((continuous_pow 3 : Continuous fun t : ℝ ↦ t ^ 3).div
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add (continuous_pow 2))
        fun t ↦ ne_of_gt (by positivity : 0 < 1 + t ^ 2))).continuousOn
    · intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      exact div_nonneg (pow_nonneg ht0 3) (by positivity)
    · intro a ha b hb hab
      have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
      have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
      change a ^ 3 / (1 + a ^ 2) ≤ b ^ 3 / (1 + b ^ 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : 0 ≤ b ^ 2 + a * b + a ^ 2 + a ^ 2 * b ^ 2 := by positivity
      have hfactor : 0 ≤ (b - a) * (b ^ 2 + a * b + a ^ 2 + a ^ 2 * b ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hab) hpoly
      linarith
    · intro t ht
      change t ^ 3 / (1 + t ^ 2) < t
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
  have hdist_u_ge : ∀ (n : ℕ) (z : CounterPt), z ≠ counterU n →
      (2 : ℝ) ≤ dist (counterU n) z := by
    intro n z hz
    change (2 : ℝ) ≤ counterDist (counterU n) z
    by_cases hbr : counterBranch (counterU n) = counterBranch z
    · rw [counterDist_same hbr]
      rcases z with ⟨_ | ⟨m, _ | _⟩⟩
      · simp [counterBranch, counterU] at hbr
      · simp only [counterBranch, counterU, Nat.add_right_cancel_iff] at hbr
        subst hbr
        dsimp [counterRad, counterU]
        have h1 : 1 / ((n : ℝ) + 2) < 1 :=
          div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2) |>.mpr (by linarith)
        have hpos : 0 ≤ ((n : ℝ) + 3) - 1 / ((n : ℝ) + 2) := by linarith
        rw [abs_of_nonneg hpos]
        linarith
      · simp only [counterBranch, counterU, Nat.add_right_cancel_iff] at hbr
        exact absurd (congrArg counterU hbr.symm) hz
    · rw [counterDist_diff hbr]
      have hrz : 0 ≤ counterRad z := counterRad_nonneg z
      have hru : counterRad (counterU n) = (n : ℝ) + 3 := rfl
      linarith
  have hdist_u_ge' : ∀ (n : ℕ) (z : CounterPt), z ≠ counterU n →
      (2 : ℝ) ≤ dist z (counterU n) := fun n z hz ↦ by
    rw [dist_comm]
    exact hdist_u_ge n z hz
  have hA_cont : Continuous A := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    have hAeq : A y = A x := by
      rcases x with ⟨_ | ⟨k, _ | _⟩⟩ <;> rcases y with ⟨_ | ⟨m, _ | _⟩⟩
      · rfl
      · rfl
      · exfalso
        have h2 := hdist_u_ge m counterCenter (by simp [counterCenter, counterU])
        exact absurd (lt_of_le_of_lt h2 hy) (by norm_num)
      · rfl
      · rfl
      · exfalso
        have h2 := hdist_u_ge m (counterW k) (by simp [counterW, counterU])
        exact absurd (lt_of_le_of_lt h2 hy) (by norm_num)
      · exfalso
        have h2 := hdist_u_ge' k counterCenter (by simp [counterCenter, counterU])
        exact absurd (lt_of_le_of_lt h2 hy) (by norm_num)
      · exfalso
        have h2 := hdist_u_ge' k (counterW m) (by simp [counterW, counterU])
        exact absurd (lt_of_le_of_lt h2 hy) (by norm_num)
      · by_cases hmk : m = k
        · subst hmk; rfl
        · exfalso
          have h2 := hdist_u_ge' k (counterU m) (fun h ↦ hmk (counterU_inj h))
          exact absurd (lt_of_le_of_lt h2 hy) (by norm_num)
    rwa [hAeq, dist_self]
  have hstep_ray : ∀ n : ℕ, ((n : ℝ) + 3) - 1 / ((n : ℝ) + 2) ≤ φ ((n : ℝ) + 3) := by
    intro n
    dsimp [φ]
    rw [le_div_iff₀ (by positivity)]
    have hmul : (((n : ℝ) + 3) - 1 / ((n : ℝ) + 2)) * (1 + ((n : ℝ) + 3) ^ 2) ≤
        ((n : ℝ) + 3) ^ 3 ↔
        ((((n : ℝ) + 3) - 1 / ((n : ℝ) + 2)) * (1 + ((n : ℝ) + 3) ^ 2)) * ((n : ℝ) + 2) ≤
        ((n : ℝ) + 3) ^ 3 * ((n : ℝ) + 2) :=
      (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).symm
    rw [hmul]
    have hclear : (((n : ℝ) + 3) - 1 / ((n : ℝ) + 2)) * (1 + ((n : ℝ) + 3) ^ 2) *
        ((n : ℝ) + 2) =
        (((n : ℝ) + 3) * ((n : ℝ) + 2) - 1) * (1 + ((n : ℝ) + 3) ^ 2) := by
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [hclear]
    nlinarith
  have hS_not_u : ∀ (n : ℕ) (z : CounterPt), z ≠ counterU n → S n z = counterW n := by
    intro n z hz
    rcases z with ⟨_ | ⟨m, _ | _⟩⟩
    · rfl
    · rfl
    · have hmn : m ≠ n := fun h ↦ hz (by subst h; rfl)
      simp [S, counterU, hmn]
  have hS_u : ∀ n : ℕ, S n (counterU n) = counterU n := fun n ↦ by simp [S, counterU]
  have hS_contr : ∀ n : ℕ, IsRationalPhiContractive₂ φ (S n) A := by
    intro n
    rw [isRationalPhiContractive₂_iff, isRationalPhiContractive_iff]
    refine ⟨hφ, fun x y ↦ ⟨fun hxy ↦ ?_, fun hd ↦ ?_⟩⟩
    · by_cases hx : x = counterU n <;> by_cases hy : y = counterU n
      · exfalso; exact hxy (by rw [hx, hy])
      · have hd1 : dist (S n x) (S n y) = ((n : ℝ) + 3) - 1 / ((n : ℝ) + 2) := by
          rw [hx, hS_u, hS_not_u n y hy]
          change counterDist (counterU n) (counterW n) = _
          have hbr : counterBranch (counterU n) = counterBranch (counterW n) := rfl
          rw [counterDist_same hbr]
          dsimp [counterRad, counterU, counterW]
          have h1 : 1 / ((n : ℝ) + 2) < 1 :=
            div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2) |>.mpr (by linarith)
          exact abs_of_nonneg (by linarith)
        have hdA_ge : (n : ℝ) + 3 ≤ dist (A x) (A y) := by
          rw [hx]
          rcases y with ⟨_ | ⟨m, _ | _⟩⟩
          · change (n : ℝ) + 3 ≤ counterDist (counterU n) counterCenter
            rw [counterDist_diff (by simp [counterBranch, counterU, counterCenter])]
            simp [counterRad, counterU, counterCenter]
          · change (n : ℝ) + 3 ≤ counterDist (counterU n) counterCenter
            rw [counterDist_diff (by simp [counterBranch, counterU, counterCenter])]
            simp [counterRad, counterU, counterCenter]
          · have hmn : m ≠ n := fun h ↦ hy (by subst h; rfl)
            change (n : ℝ) + 3 ≤ counterDist (counterU n) (counterU m)
            rw [counterDist_diff (by simp [counterBranch, counterU, hmn.symm])]
            dsimp [counterRad, counterU]
            linarith
        have hleM : (n : ℝ) + 3 ≤ rationalContractiveExpr (S n) (S n) A x y :=
          le_trans hdA_ge (by rw [rationalContractiveExpr_def]; exact le_max_left _ _)
        exact le_trans (by linarith [hd1, hstep_ray n])
          (hφ.monotoneOn (Set.mem_Ici.mpr (by positivity))
            (Set.mem_Ici.mpr (rationalContractiveExpr_nonneg _ _ _ _ _)) hleM)
      · have hd1 : dist (S n x) (S n y) = ((n : ℝ) + 3) - 1 / ((n : ℝ) + 2) := by
          rw [hS_not_u n x hx, hy, hS_u]
          change counterDist (counterW n) (counterU n) = _
          have hbr : counterBranch (counterW n) = counterBranch (counterU n) := rfl
          rw [counterDist_same hbr, abs_sub_comm]
          dsimp [counterRad, counterU, counterW]
          have h1 : 1 / ((n : ℝ) + 2) < 1 :=
            div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2) |>.mpr (by linarith)
          exact abs_of_nonneg (by linarith)
        have hdA_ge : (n : ℝ) + 3 ≤ dist (A x) (A y) := by
          rw [hy]
          rcases x with ⟨_ | ⟨m, _ | _⟩⟩
          · change (n : ℝ) + 3 ≤ counterDist counterCenter (counterU n)
            rw [counterDist_diff (by simp [counterBranch, counterCenter, counterU])]
            simp [counterRad, counterCenter, counterU]
          · change (n : ℝ) + 3 ≤ counterDist counterCenter (counterU n)
            rw [counterDist_diff (by simp [counterBranch, counterCenter, counterU])]
            simp [counterRad, counterCenter, counterU]
          · have hmn : m ≠ n := fun h ↦ hx (by subst h; rfl)
            change (n : ℝ) + 3 ≤ counterDist (counterU m) (counterU n)
            rw [counterDist_diff (by simp [counterBranch, counterU, hmn])]
            dsimp [counterRad, counterU]
            linarith
        have hleM : (n : ℝ) + 3 ≤ rationalContractiveExpr (S n) (S n) A x y :=
          le_trans hdA_ge (by rw [rationalContractiveExpr_def]; exact le_max_left _ _)
        exact le_trans (by linarith [hd1, hstep_ray n])
          (hφ.monotoneOn (Set.mem_Ici.mpr (by positivity))
            (Set.mem_Ici.mpr (rationalContractiveExpr_nonneg _ _ _ _ _)) hleM)
      · rw [hS_not_u n x hx, hS_not_u n y hy, dist_self]
        exact hφ.apply_nonneg (Set.mem_Ici.mpr (rationalContractiveExpr_nonneg _ _ _ _ _))
    · have hAxAy : A x = A y := dist_eq_zero.mp hd
      rcases x with ⟨_ | ⟨k, _ | _⟩⟩ <;> rcases y with ⟨_ | ⟨l, _ | _⟩⟩
      · exact dist_self _
      · exact dist_self _
      · have hval := congrArg CounterPt.val hAxAy; simp [A, counterCenter, counterU] at hval
      · exact dist_self _
      · exact dist_self _
      · have hval := congrArg CounterPt.val hAxAy; simp [A, counterCenter, counterU] at hval
      · have hval := congrArg CounterPt.val hAxAy; simp [A, counterCenter, counterU] at hval
      · have hval := congrArg CounterPt.val hAxAy; simp [A, counterCenter, counterU] at hval
      · have hval := congrArg CounterPt.val hAxAy
        simp only [A, counterU, Option.some.injEq, Prod.mk.injEq, and_true] at hval
        subst hval
        exact dist_self _
  refine ⟨CounterPt, inferInstance, φ, S, A, S_lim, u, u_lim, hA_cont, hS_contr,
    fun n ↦ ⟨hS_u n, rfl⟩, fun x ↦ ?_, ⟨rfl, rfl⟩, fun hlim ↦ ?_⟩
  · have hwn : Tendsto (fun n ↦ dist (counterW n) u_lim) atTop (nhds 0) := by
      have hdist_w : ∀ n : ℕ, dist (counterW n) u_lim = 1 / ((n : ℝ) + 2) := fun n ↦ by
        change counterDist (counterW n) counterCenter = _
        rw [counterDist_diff (by simp [counterBranch, counterW, counterCenter])]
        dsimp [counterRad, counterW, counterCenter]
        ring
      simp_rw [hdist_w]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_le_of_lt hle hN
    have hSn : ∀ᶠ n in atTop, S n x = counterW n := by
      rcases x with ⟨_ | ⟨k, _ | _⟩⟩
      · exact Eventually.of_forall fun n ↦
          hS_not_u n counterCenter (by simp [counterCenter, counterU])
      · exact Eventually.of_forall fun n ↦
          hS_not_u n (counterW k) (by simp [counterW, counterU])
      · exact eventually_atTop.mpr ⟨k + 1, fun n hn ↦
          hS_not_u n (counterU k) (fun h ↦ by have := counterU_inj h; omega)⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine hwn.congr' (hSn.mono fun n hn ↦ ?_)
    dsimp only
    rw [hn]
  · have hge3 : ∀ n : ℕ, (3 : ℝ) ≤ dist (u n) u_lim := fun n ↦ by
      change (3 : ℝ) ≤ counterDist (counterU n) counterCenter
      rw [counterDist_diff (by simp [counterBranch, counterU, counterCenter])]
      dsimp [counterRad, counterU, counterCenter]
      linarith
    have h0 : Tendsto (fun n ↦ dist (u n) u_lim) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim
    have hle0 : (3 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h0 (Eventually.of_forall hge3)
    linarith

end Convergence

end

end Papers.arxiv_2509_06960

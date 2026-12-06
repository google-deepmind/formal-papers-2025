module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2511_14459.Spaces

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Switching-Zero Finiteness, Bang-Bang Growth, and Perturbation Stability (`arXiv:2511.14459`)

This module formalizes Lemmas 1, 2, and 3 of Alberto Domínguez Corella and Vladimir M. Veliov,
*Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems* (`arXiv:2511.14459`,
`Sozopol_rev1.tex`), Sections 2 and 3, proved directly in Lean with
standard axioms on top of `PaperLib.Geometry.Convex.Polytope.EdgeDirections`:

- **Finiteness of $\hat Z$ (`finite_switchingZeroSet`)**: under Assumption 3 and compactness of
  $[0, T]$, the zeros of $\langle \hat\sigma(t), e \rangle$ for each unit edge direction
  $e \in E(U)$ are isolated at separation strictly greater than $\tau$, so $\hat Z$ is finite
  (Section 2, lines 352–356).
- **Lemma 2 (`exists_pos_abs_inner_switching_ge_mul_rpow`)**: assuming Assumption 3 and continuity
  of $\hat\sigma$ on $[0, T]$, there exists $\kappa_0 > 0$ such that for every
  $\varepsilon \in (0, T)$, $t \in \Sigma(\varepsilon)$, and $e \in E(U)$,
  $|\langle \hat\sigma(t), e \rangle| \ge \kappa_0 \varepsilon^\nu$
  (Section 3, Lemma 2, lines 402–429).
- **Lemma 1 (`ae_mem_extremePoints_and_exists_pos_integral_ge`)**: under Assumptions 1 and 3
  (with continuous $\hat\sigma$ on $[0, T]$), the reference control $\hat u$ satisfies:
  (i) $\hat u$ is a.e. equal to a piecewise constant function on $[0, T]$ taking values in the
  vertex set $V = \mathrm{ext}(U)$ (constant on each component of $[0, T] \setminus \hat Z$);
  (ii) there exists $\gamma > 0$ such that for every admissible control $u \in \mathcal{U}$,
  $\int_0^T \langle \hat\sigma(t), u(t) - \hat u(t) \rangle\,dt \ge \gamma \|u - \hat u\|_1^{\nu+1}$
  (Section 2, Lemma 1, lines 361–368; proved completely without axioms, matching
  Osmolovskii--Veliov [Os+Ve-20, Proposition 4.1]).
- **Lemma 3 (`exists_pos_ae_eq_offZeroSet_of_norm_sub_le`)**: under Assumptions 1 and 3 (with
  continuous $\hat\sigma$), there exist $\kappa_1 > 0$ and $\rho_1 > 0$ such that for every
  $\sigma \in L^\infty([0, T]; \mathbb{R}^m)$ with $\|\sigma - \hat\sigma\|_\infty \le \rho_1$ and
  every $u \in \mathcal{U}$ satisfying $-\sigma(t) \in N_U(u(t))$ a.e. on $[0, T]$, one has
  $u(t) = \hat u(t)$ for a.e. $t \in \Sigma(\kappa_1 \|\sigma - \hat\sigma\|_\infty^{1/\nu})$,
  and hence $d^*(u, \hat u) \le \kappa_1 \|\sigma - \hat\sigma\|_\infty^{1/\nu}$
  (Section 3, Lemma 3, lines 431–466).
- **Sufficiency for Assumption 2 (`assumption2_of_switching_perturbation_bound`)**: Eq. `(10)`
  (lines 370–376) together with Lemma 1 implies Assumption 2 with
  $\gamma_0 = \gamma - \gamma_1 > 0$.

## Main declarations

- `Papers.«arxiv-2511.14459».AffineControlProblem.finite_switchingZeroSet`: finiteness of
  $\hat Z$.
- `Papers.«arxiv-2511.14459».AffineControlProblem.exists_pos_abs_inner_switching_ge_mul_rpow`:
  Lemma 2.
- `Papers.«arxiv-2511.14459».AffineControlProblem.ae_mem_extremePoints_of_assumption3`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.exists_piecewise_const_vertex_ae_eq`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.exists_pos_integral_switching_ge_l1_rpow`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.lemma1_bangBang_and_growth`:
  Lemma 1, both bang-bang piecewise-constant vertex structure and the growth
  estimate $\int_0^T \langle \hat\sigma, u - \hat u \rangle \ge \gamma \|u - \hat u\|_1^{\nu+1}$.
- `Papers.«arxiv-2511.14459».AffineControlProblem.exists_pos_ae_eq_offZeroSet_of_norm_sub_le`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.exists_pos_bangBangDist_le_of_norm_sub_le`:
  Lemma 3 and its direct $d^*$ bound.
- `Papers.«arxiv-2511.14459».AffineControlProblem.assumption2_of_switching_perturbation_bound`:
  Eq. `(10)` implies Assumption 2.

## Source correspondence

- `Sozopol_rev1.tex` (`arXiv:2511.14459`):
  - Lines 352–356: `finite_switchingZeroSet`.
  - Lines 361–368 (Lemma 1): `exists_piecewise_const_vertex_ae_eq`,
    `exists_pos_integral_switching_ge_l1_rpow`, `lemma1_bangBang_and_growth`.
  - Lines 370–376 (Eq. `(10)`): `assumption2_of_switching_perturbation_bound`.
  - Lines 402–429 (Lemma 2): `exists_pos_abs_inner_switching_ge_mul_rpow`.
  - Lines 431–466 (Lemma 3): `exists_pos_ae_eq_offZeroSet_of_norm_sub_le`,
    `exists_pos_bangBangDist_le_of_norm_sub_le`.

## Formalization notes

See `README.md#formalization-notes` for the minor notation note in Lemma 3 (`\rho_1` vs
`\rho_0` on line 432) and the implicit continuity of $\hat\sigma$ on $[0, T]$ used in Lemma 2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

namespace AffineControlProblem

variable {n m : ℕ} (P : AffineControlProblem n m)

/-! ### 1. Finiteness of the Switching Zero Set $\hat Z$ -/

/-- Under Assumption 3, for each fixed edge direction `e ∈ E(U)`, any two distinct zeros of
`t ↦ ⟪σHat t, e⟫` in `[0, T]` are separated by strictly more than `τ`. -/
private lemma tau_lt_abs_sub_of_zero_eq {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν τ μ : ℝ}
    (hμ : 0 < μ)
    (hA3 : ∀ s ∈ Icc (0 : ℝ) P.T, ∀ e ∈ Convex.polytopeEdgeDirs P.U,
      ⟪σHat s, e⟫ = 0 → ∀ t ∈ Icc (0 : ℝ) P.T, |t - s| ≤ τ → μ * |t - s| ^ ν ≤ |⟪σHat t, e⟫|)
    {e : EuclideanSpace ℝ (Fin m)} (he : e ∈ Convex.polytopeEdgeDirs P.U)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) P.T) (hs₂ : s₂ ∈ Icc (0 : ℝ) P.T)
    (h0₁ : ⟪σHat s₁, e⟫ = 0) (h0₂ : ⟪σHat s₂, e⟫ = 0) (hne : s₁ ≠ s₂) :
    τ < |s₂ - s₁| := by
  by_contra hle
  push Not at hle
  have hge := hA3 s₁ hs₁ e he h0₁ s₂ hs₂ hle
  rw [h0₂, abs_zero] at hge
  have hpos : 0 < |s₂ - s₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hmul : 0 < μ * |s₂ - s₁| ^ ν := mul_pos hμ (Real.rpow_pos_of_pos hpos ν)
  linarith

/-- **Finiteness of $\hat Z$** (Section 2, lines 352–356): if $U$ is a convex polytope and
$\hat\sigma$ satisfies Assumption 3 with exponent $\nu > 0$ (in particular $\nu \ge 1$), then
$\hat Z = \{s \in [0, T] \mid \exists e \in E(U),\, \langle \hat\sigma(s), e \rangle = 0\}$ is
finite. Note: this holds purely from Assumption 3 and compactness of $[0, T]$, even without
continuity of $\hat\sigma$. -/
theorem finite_switchingZeroSet {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hU : Convex.IsPolytope P.U) (hA3 : P.SatisfiesAssumption3 σHat ν) :
    (P.switchingZeroSet σHat).Finite := by
  rcases hA3 with ⟨τ, hτ, μ, hμ, hA3⟩
  have hEfin : (Convex.polytopeEdgeDirs P.U).Finite := hU.finite_polytopeEdgeDirs
  have hZeq : P.switchingZeroSet σHat =
      ⋃ e ∈ Convex.polytopeEdgeDirs P.U, {s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0} := by
    ext s; simp [switchingZeroSet_def]
  rw [hZeq]
  refine hEfin.biUnion fun e he ↦ ?_
  -- Any set `S ⊆ [0, T]` with pairwise distance `> τ` is finite by compactness of `[0, T]`.
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0}
  have hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → τ < dist s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Real.dist_eq, abs_sub_comm]
    exact P.tau_lt_abs_sub_of_zero_eq hμ hA3 he hs₁.1 hs₂.1 hs₁.2 hs₂.2 hne
  -- Cover `[0, T]` by finitely many open balls of radius `τ / 2`; each contains ≤ 1 point of `S`.
  have hcov : Icc (0 : ℝ) P.T ⊆ ⋃ x ∈ Icc (0 : ℝ) P.T, Metric.ball x (τ / 2) :=
    fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (by linarith))
  obtain ⟨F, _, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) hcov
  have hSsub : S ⊆ ⋃ x ∈ F, (S ∩ Metric.ball x (τ / 2)) := by
    intro s hs
    have hsF := hFcov hs.1
    rw [mem_iUnion₂] at hsF ⊢
    obtain ⟨x, hxF, hsb⟩ := hsF
    exact ⟨x, hxF, hs, hsb⟩
  refine (hFfin.biUnion fun x _ ↦ ?_).subset hSsub
  have hsubsing : (S ∩ Metric.ball x (τ / 2)).Subsingleton := by
    rintro s₁ ⟨hs₁, hb₁⟩ s₂ ⟨hs₂, hb₂⟩
    by_contra hne
    have hgt := hsep s₁ hs₁ s₂ hs₂ hne
    have htri : dist s₁ s₂ ≤ dist s₁ x + dist x s₂ := dist_triangle s₁ x s₂
    rw [dist_comm x s₂] at htri
    rw [Metric.mem_ball] at hb₁ hb₂
    linarith
  exact hsubsing.finite

/-! ### 2. Lemma 2: Uniform Lower Bound on $|\langle \hat\sigma(t), e \rangle|$ -/

/-- **Lemma 2 (Section 3, lines 402–429)**: suppose $U$ is a convex polytope,
$\hat\sigma : \mathbb{R} \to \mathbb{R}^m$ is continuous on $[0, T]$, and Assumption 3 holds with
$\nu > 0$. Then there exists $\kappa_0 > 0$ such that for every $\varepsilon \in (0, T)$,
$t \in \Sigma(\varepsilon)$, and $e \in E(U)$,
\[
  |\langle \hat\sigma(t), e \rangle| \ge \kappa_0 \varepsilon^\nu.
\] -/
theorem exists_pos_abs_inner_switching_ge_mul_rpow
    {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hU : Convex.IsPolytope P.U) (hν : 0 < ν)
    (hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 σHat ν) :
    ∃ κ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < P.T →
      ∀ t ∈ offZeroSet P.T (P.switchingZeroSet σHat) ε,
      ∀ e ∈ Convex.polytopeEdgeDirs P.U,
        κ₀ * ε ^ ν ≤ |⟪σHat t, e⟫| := by
  classical
  rcases hA3 with ⟨τ, hτ, μ, hμ, hA3⟩
  let Z := P.switchingZeroSet σHat
  have hEfin : (Convex.polytopeEdgeDirs P.U).Finite := hU.finite_polytopeEdgeDirs
  let Efin : Finset (EuclideanSpace ℝ (Fin m)) := hEfin.toFinset
  have hpos_Ke : ∀ e ∈ Convex.polytopeEdgeDirs P.U, ∃ δe > (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) P.T \ ({s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0} + Ioo (-τ) τ),
        δe ≤ |⟪σHat t, e⟫| := by
    intro e he
    let Ze : Set ℝ := {s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0}
    let Ke : Set ℝ := Icc (0 : ℝ) P.T \ (Ze + Ioo (-τ) τ)
    have hOpen_e : IsOpen (Ze + Ioo (-τ) τ) := by
      have heq : Ze + Ioo (-τ) τ = ⋃ z ∈ Ze, Ioo (z - τ) (z + τ) := by
        ext t
        simp only [Set.mem_add, mem_Ioo, mem_iUnion]
        constructor
        · rintro ⟨z, hz, y, hy, rfl⟩
          exact ⟨z, hz, by linarith [hy.1], by linarith [hy.2]⟩
        · rintro ⟨z, hz, ht1, ht2⟩
          exact ⟨z, hz, t - z, ⟨by linarith, by linarith⟩, by ring⟩
      rw [heq]
      exact isOpen_biUnion fun _ _ ↦ isOpen_Ioo
    have hKe_comp : IsCompact Ke := isCompact_Icc.diff hOpen_e
    rcases Ke.eq_empty_or_nonempty with hKemp | hKne
    · exact ⟨1, zero_lt_one, fun t ht ↦ absurd (hKemp ▸ ht) (notMem_empty t)⟩
    · have hcont_e : ContinuousOn (fun t ↦ |⟪σHat t, e⟫|) Ke :=
        ((hσCont.mono sdiff_subset).inner continuousOn_const).abs
      obtain ⟨t₀, ht₀K, ht₀min⟩ := hKe_comp.exists_isMinOn hKne hcont_e
      have hne0 : ⟪σHat t₀, e⟫ ≠ 0 := by
        intro h0
        have ht₀Ze : t₀ ∈ Ze := ⟨ht₀K.1, h0⟩
        apply ht₀K.2
        exact ⟨t₀, ht₀Ze, 0, ⟨by linarith, hτ⟩, add_zero t₀⟩
      exact ⟨|⟪σHat t₀, e⟫|, abs_pos.mpr hne0, fun t ht ↦ ht₀min ht⟩
  choose δFun hδPos hδLe using hpos_Ke
  have hex_δ : ∃ δ > (0 : ℝ), ∀ e ∈ Convex.polytopeEdgeDirs P.U,
      ∀ t ∈ Icc (0 : ℝ) P.T \ ({s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0} + Ioo (-τ) τ),
        δ ≤ |⟪σHat t, e⟫| := by
    rcases Efin.eq_empty_or_nonempty with hemp | hEne
    · refine ⟨1, zero_lt_one, fun e he ↦ ?_⟩
      have : e ∈ Efin := hEfin.mem_toFinset.mpr he
      simp [hemp] at this
    · let val : EuclideanSpace ℝ (Fin m) → ℝ := fun e ↦
        if he : e ∈ Convex.polytopeEdgeDirs P.U then δFun e he else 1
      let δ : ℝ := Efin.inf' hEne val
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hEne).mpr fun e he ↦ by
        have he' : e ∈ Convex.polytopeEdgeDirs P.U := hEfin.mem_toFinset.mp he
        simp only [val, he', dite_true]
        exact hδPos e he'
      refine ⟨δ, hδ_pos, fun e he t ht ↦ ?_⟩
      have hle : δ ≤ val e := Finset.inf'_le val (hEfin.mem_toFinset.mpr he)
      simp only [val, he, dite_true] at hle
      exact hle.trans (hδLe e he t ht)
  obtain ⟨δ, hδ, hδ_bound⟩ := hex_δ
  have hTν_pos : 0 < P.T ^ ν := Real.rpow_pos_of_pos P.hT ν
  refine ⟨min μ (δ / P.T ^ ν), lt_min hμ (div_pos hδ hTν_pos),
    fun ε hε hεT t ht e he ↦ ?_⟩
  rcases mem_offZeroSet_iff.mp ht with ⟨ht0T, hgtZ⟩
  let Ze : Set ℝ := {s ∈ Icc (0 : ℝ) P.T | ⟪σHat s, e⟫ = 0}
  by_cases ht_in : t ∈ Ze + Ioo (-τ) τ
  · rcases ht_in with ⟨s, hsZe, y, hy, rfl⟩
    have hsZ : s ∈ Z := ⟨hsZe.1, e, he, hsZe.2⟩
    have hts_lt : |(s + y) - s| < τ := by rw [add_sub_cancel_left]; exact abs_lt.mpr hy
    have hts_gt : ε < |(s + y) - s| := hgtZ s hsZ
    have hA3_ge := hA3 s hsZe.1 e he hsZe.2 (s + y) ht0T hts_lt.le
    have hrpow_le : ε ^ ν ≤ |(s + y) - s| ^ ν :=
      Real.rpow_le_rpow hε.le hts_gt.le hν.le
    calc min μ (δ / P.T ^ ν) * ε ^ ν
        ≤ μ * ε ^ ν := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hε.le ν)
      _ ≤ μ * |(s + y) - s| ^ ν := mul_le_mul_of_nonneg_left hrpow_le hμ.le
      _ ≤ |⟪σHat (s + y), e⟫| := hA3_ge
  · have hδ_t : δ ≤ |⟪σHat t, e⟫| := hδ_bound e he t ⟨ht0T, ht_in⟩
    have hrpow_le : ε ^ ν ≤ P.T ^ ν := Real.rpow_le_rpow hε.le hεT.le hν.le
    calc min μ (δ / P.T ^ ν) * ε ^ ν
        ≤ (δ / P.T ^ ν) * ε ^ ν :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hε.le ν)
      _ ≤ (δ / P.T ^ ν) * P.T ^ ν :=
          mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hδ.le hTν_pos.le)
      _ = δ := div_mul_cancel₀ δ hTν_pos.ne'
      _ ≤ |⟪σHat t, e⟫| := hδ_t

/-! ### 3. Lemma 1: Bang-Bang Vertex Structure and $L^1$ Growth Bound -/

/-- **Almost-everywhere vertex optimality (bang-bang part of Lemma 1)**: if $U$ is a nonempty
convex polytope, $\hat\sigma$ satisfies Assumption 3 with $\nu > 0$, and
$-\hat\sigma(t) \in N_U(\hat u(t))$ a.e. on $[0, T]$, then $\hat u(t)$ lies in the vertex set
$V = \mathrm{ext}(U)$ for a.e. $t \in [0, T]$, and on $[0, T] \setminus \hat Z$ the value of
$\hat u(t)$ is uniquely determined by $\hat\sigma(t)$ as the unique element of
`Convex.supportFaceSet P.U (-σHat t)`. -/
theorem ae_mem_extremePoints_of_assumption3 {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hU : Convex.IsPolytope P.U) (hUne : P.U.Nonempty)
    (hA3 : P.SatisfiesAssumption3 σHat ν)
    {uHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat t)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      uHat t ∈ P.U.extremePoints ℝ ∧ Convex.supportFaceSet P.U (-σHat t) = {uHat t} := by
  have hZfin : (P.switchingZeroSet σHat).Finite := P.finite_switchingZeroSet hU hA3
  have hZnull : volume (P.switchingZeroSet σHat) = 0 := hZfin.measure_zero volume
  have hnotZ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), t ∉ P.switchingZeroSet σHat := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hcomp : ∀ᵐ t : ℝ, t ∉ P.switchingZeroSet σHat := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hZnull
    filter_upwards [hcomp] with t ht _
    exact ht
  filter_upwards [hopt, hnotZ, ae_restrict_mem measurableSet_Icc] with t ht_opt ht_notZ ht0T
  have hne0 : ∀ e ∈ Convex.polytopeEdgeDirs P.U, ⟪-σHat t, e⟫ ≠ 0 := by
    intro e he h0
    rw [inner_neg_left, neg_eq_zero] at h0
    exact ht_notZ ⟨ht0T, e, he, h0⟩
  obtain ⟨v, hv_ext, hsupp⟩ :=
    hU.existsUnique_supportFaceSet_of_forall_edge_ne_zero hUne hne0
  have hu_in_supp : uHat t ∈ Convex.supportFaceSet P.U (-σHat t) := by
    refine ⟨ht_opt.1, fun y hy ↦ ?_⟩
    have hle := ht_opt.2 y hy
    rw [inner_sub_right] at hle
    linarith [real_inner_comm (-σHat t) y, real_inner_comm (-σHat t) (uHat t)]
  rw [hsupp, mem_singleton_iff] at hu_in_supp
  subst hu_in_supp
  exact ⟨hv_ext, hsupp⟩

/-- **Piecewise-constant vertex representative (Lemma 1, part 1, lines 361–363)**:
if $U$ is a nonempty convex polytope, $\hat\sigma$ is continuous on $[0, T]$ and satisfies
Assumption 3 with $\nu > 0$, and $-\hat\sigma(t) \in N_U(\hat u(t))$ a.e. on $[0, T]$, then there
exists a function $v_{\mathrm{pw}} : \mathbb{R} \to \mathbb{R}^m$ taking values in
$V = \mathrm{ext}(U)$ that agrees with $\hat u$ a.e. on $[0, T]$ and is constant on every
connected component (open interval) disjoint from the finite switching set $\hat Z$. -/
theorem exists_piecewise_const_vertex_ae_eq {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hU : Convex.IsPolytope P.U) (hUne : P.U.Nonempty)
    (hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 σHat ν)
    {uHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat t)) :
    ∃ vPw : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ t ∈ Icc (0 : ℝ) P.T, vPw t ∈ P.U.extremePoints ℝ) ∧
      (uHat =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] vPw) ∧
      (∀ a b : ℝ, Ioo a b ⊆ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat →
        ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, vPw t₁ = vPw t₂) := by
  classical
  have hZfin : (P.switchingZeroSet σHat).Finite := P.finite_switchingZeroSet hU hA3
  have hZnull : volume (P.switchingZeroSet σHat) = 0 := hZfin.measure_zero volume
  -- Pick a fallback vertex `v₀ ∈ ext(U)` for the finitely many points of `Z`.
  have hVne : (P.U.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUemp : P.U = ∅ := by rw [hU.convexHull_extremePoints, hemp, convexHull_empty]
    exact hUne.ne_empty hUemp
  obtain ⟨v₀, hv₀⟩ := hVne
  -- On `[0, T] \ Z`, define `vPw t` as the unique vertex in `supportFaceSet P.U (-σHat t)`.
  have hex_v : ∀ t ∈ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat,
      ∃ v ∈ P.U.extremePoints ℝ, Convex.supportFaceSet P.U (-σHat t) = {v} := by
    rintro t ⟨ht0T, htNotZ⟩
    refine hU.existsUnique_supportFaceSet_of_forall_edge_ne_zero hUne fun e he h0 ↦ ?_
    rw [inner_neg_left, neg_eq_zero] at h0
    exact htNotZ ⟨ht0T, e, he, h0⟩
  choose vFun hvFun_ext hvFun_supp using hex_v
  let vPw : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat then vFun t ht else v₀
  refine ⟨vPw, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [vPw]
    split_ifs with ht
    · exact hvFun_ext t ht
    · exact hv₀
  · have hae := P.ae_mem_extremePoints_of_assumption3 hU hUne hA3 hopt
    have hnotZ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), t ∉ P.switchingZeroSet σHat := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hcomp : ∀ᵐ t : ℝ, t ∉ P.switchingZeroSet σHat := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hZnull
      filter_upwards [hcomp] with t ht _
      exact ht
    filter_upwards [hae, hnotZ, ae_restrict_mem measurableSet_Icc] with t ⟨_, hsupp⟩ htNotZ ht0T
    have ht_mem : t ∈ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat := ⟨ht0T, htNotZ⟩
    simp only [vPw, ht_mem, dite_true]
    have h1 : ({uHat t} : Set _) = {vFun t ht_mem} := hsupp.symm.trans (hvFun_supp t ht_mem)
    exact mem_singleton_iff.mp (h1 ▸ mem_singleton (uHat t))
  · -- Continuity of `σHat` on `[0, T]` implies `vPw` is locally constant on `Ioo a b`,
    -- hence constant since `Ioo a b` is connected!
    intro a b hsub t₁ ht₁ t₂ ht₂
    -- Show `vPw` is constant on `Ioo a b` via connectedness and openness of level sets.
    have hval_eq : ∀ t ∈ Ioo a b, ∀ e ∈ Convex.vertexEdgeDirs P.U (vPw t), 0 < ⟪σHat t, e⟫ := by
      intro t ht e he
      have ht_mem : t ∈ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat := hsub ht
      have hv_eq : vPw t = vFun t ht_mem := by simp only [vPw, ht_mem, dite_true]
      rw [hv_eq] at he
      rcases he with ⟨v', hadj, rfl⟩
      have hsupp_t := hvFun_supp t ht_mem
      have hv_in : vFun t ht_mem ∈ Convex.supportFaceSet P.U (-σHat t) :=
        hsupp_t ▸ mem_singleton _
      have hv'_le : ⟪v', -σHat t⟫ ≤ ⟪vFun t ht_mem, -σHat t⟫ :=
        hv_in.2 v' (extremePoints_subset hadj.2.1)
      have hne0 : ⟪σHat t, ‖v' - vFun t ht_mem‖⁻¹ • (v' - vFun t ht_mem)⟫ ≠ 0 := fun h0 ↦
        ht_mem.2 ⟨ht_mem.1, _, Convex.vertexEdgeDirs_subset_polytopeEdgeDirs P.U _ ⟨v', hadj, rfl⟩,
          h0⟩
      have hnn : 0 ≤ ⟪σHat t, ‖v' - vFun t ht_mem‖⁻¹ • (v' - vFun t ht_mem)⟫ := by
        rw [real_inner_smul_right, inner_sub_right]
        have hinv : 0 ≤ ‖v' - vFun t ht_mem‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
        have hdiff : 0 ≤ ⟪σHat t, v'⟫ - ⟪σHat t, vFun t ht_mem⟫ := by
          rw [inner_neg_right, inner_neg_right, neg_le_neg_iff] at hv'_le
          linarith [real_inner_comm (σHat t) v', real_inner_comm (σHat t) (vFun t ht_mem)]
        exact mul_nonneg hinv hdiff
      exact lt_of_le_of_ne hnn hne0.symm
    -- Each fiber `{t ∈ Ioo a b | vPw t = v}` is open in `ℝ`: if `vPw t = v`, then `⟪σHat t, e⟫ > 0`
    -- for all `e ∈ E(v)` (finite), so by continuity of `σHat` the same holds on a neighborhood of
    -- `t` inside `Ioo a b`, forcing `supportFaceSet P.U (-σHat s) = {v}` and hence `vPw s = v`.
    have hopen_fiber : ∀ v ∈ P.U.extremePoints ℝ, IsOpen {t ∈ Ioo a b | vPw t = v} := by
      intro v hv
      rw [Metric.isOpen_iff]
      rintro t ⟨ht, htv⟩
      have hEfin_v : (Convex.vertexEdgeDirs P.U v).Finite := hU.finite_vertexEdgeDirs v
      have hpos_v : ∀ e ∈ Convex.vertexEdgeDirs P.U v, 0 < ⟪σHat t, e⟫ := by
        intro e he; rw [← htv] at he; exact hval_eq t ht e he
      have hopen_e : ∀ e ∈ Convex.vertexEdgeDirs P.U v,
          IsOpen {s : ℝ | s ∈ Ioo a b ∧ 0 < ⟪σHat s, e⟫} := by
        intro e _
        have hcont_on : ContinuousOn (fun s ↦ ⟪σHat s, e⟫) (Ioo a b) :=
          (hσCont.mono (fun s hs ↦ (hsub hs).1)).inner continuousOn_const
        have hopen_pre := hcont_on.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
        simpa [Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using hopen_pre
      have hopen_inter : IsOpen (Ioo a b ∩ ⋂ e ∈ Convex.vertexEdgeDirs P.U v,
          {s : ℝ | s ∈ Ioo a b ∧ 0 < ⟪σHat s, e⟫}) :=
        isOpen_Ioo.inter (hEfin_v.isOpen_biInter hopen_e)
      have ht_in : t ∈ Ioo a b ∩ ⋂ e ∈ Convex.vertexEdgeDirs P.U v,
          {s : ℝ | s ∈ Ioo a b ∧ 0 < ⟪σHat s, e⟫} :=
        ⟨ht, mem_iInter₂.mpr fun e he ↦ ⟨ht, hpos_v e he⟩⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_inter t ht_in
      refine ⟨r, hr, fun s hs ↦ ?_⟩
      have hs_in := hball hs
      refine ⟨hs_in.1, ?_⟩
      have hs_pos : ∀ e ∈ Convex.vertexEdgeDirs P.U v, 0 < ⟪σHat s, e⟫ := fun e he ↦
        (mem_iInter₂.mp hs_in.2 e he).2
      have hs_mem : s ∈ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat := hsub hs_in.1
      have hvs_eq : vPw s = vFun s hs_mem := by simp only [vPw, hs_mem, dite_true]
      rw [hvs_eq]
      have hvs_in : vFun s hs_mem ∈ P.U := extremePoints_subset (hvFun_ext s hs_mem)
      have hvs_supp : vFun s hs_mem ∈ Convex.supportFaceSet P.U (-σHat s) :=
        hvFun_supp s hs_mem ▸ mem_singleton _
      by_contra hne
      have hgt0 := hU.inner_pos_of_forall_vertexEdgeDirs_pos hv hs_pos (vFun s hs_mem) hvs_in hne
      have hle0 := hvs_supp.2 v (extremePoints_subset hv)
      rw [inner_neg_right, inner_neg_right, neg_le_neg_iff] at hle0
      rw [inner_sub_right] at hgt0
      linarith [real_inner_comm (σHat s) (vFun s hs_mem), real_inner_comm (σHat s) v]
    -- Apply connectedness of `Ioo a b` to the clopen fiber `{t ∈ Ioo a b | vPw t = vPw t₁}`.
    let v₁ := vPw t₁
    have hv₁_ext : v₁ ∈ P.U.extremePoints ℝ := by
      have ht₁_mem := hsub ht₁
      simp only [v₁, vPw, ht₁_mem, dite_true]
      exact hvFun_ext t₁ ht₁_mem
    let U₁ : Set ℝ := {t ∈ Ioo a b | vPw t = v₁}
    let U₂ : Set ℝ := ⋃ v ∈ (P.U.extremePoints ℝ \ {v₁}), {t ∈ Ioo a b | vPw t = v}
    have hU₁_open : IsOpen U₁ := hopen_fiber v₁ hv₁_ext
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun v hv ↦ hopen_fiber v hv.1
    have hcov : Ioo a b ⊆ U₁ ∪ U₂ := by
      intro t ht
      by_cases hteq : vPw t = v₁
      · exact Or.inl ⟨ht, hteq⟩
      · refine Or.inr (mem_iUnion₂.mpr ⟨vPw t, ⟨?_, hteq⟩, ht, rfl⟩)
        have htm := hsub ht
        simp only [vPw, htm, dite_true]
        exact hvFun_ext t htm
    have hdisj : Ioo a b ∩ (U₁ ∩ U₂) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨_, h1⟩ h2
      rcases mem_iUnion₂.mp h2 with ⟨v, hv, _, h2'⟩
      exact hv.2 (h2'.symm.trans h1)
    have hconn := isPreconnected_Ioo (a := a) (b := b) U₁ U₂ hU₁_open hU₂_open hcov
    have hne1 : (Ioo a b ∩ U₁).Nonempty := ⟨t₁, ht₁, ht₁, rfl⟩
    by_contra hne
    have hne2 : (Ioo a b ∩ U₂).Nonempty := by
      refine ⟨t₂, ht₂, mem_iUnion₂.mpr ⟨vPw t₂, ⟨?_, Ne.symm hne⟩, ht₂, rfl⟩⟩
      have htm := hsub ht₂
      simp only [vPw, htm, dite_true]
      exact hvFun_ext t₂ htm
    have hne_inter := hconn hne1 hne2
    rw [hdisj] at hne_inter
    exact hne_inter.ne_empty rfl

/-- Elementary integral estimate for a nonnegatively-bounded function on a finite union of
intervals around a finite set `Z` of size `N`: for any measurable `g : ℝ → ℝ` with `0 ≤ g t ≤ D`
and `I = ∫_{0}^T g`, if `κ₀ > 0` and `ν > 0`, then
`∫_{t ∈ [0, T]} (dist(t, Z))^ν * g(t) dt ≥ c * I^(ν + 1)` via layer-cake / Chebyshev splitting at
radius `ε = I / (4 * D * N)` (Osmolovskii--Veliov [Os+Ve-20, Proposition 4.1]). -/
private lemma integral_rpow_dist_mul_ge_of_finite_zeros
    {T D κ₀ ν : ℝ} (hT : 0 < T) (hD : 0 < D) (hκ₀ : 0 < κ₀) (hν : 0 < ν)
    {Z : Set ℝ} (hZfin : Z.Finite) :
    ∃ γ > (0 : ℝ), ∀ (g h : ℝ → ℝ),
      IntegrableOn g (Icc (0 : ℝ) T) →
      IntegrableOn h (Icc (0 : ℝ) T) →
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ g t ∧ g t ≤ D) →
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ h t) →
      (∀ ε : ℝ, 0 < ε → ε < T →
        ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), κ₀ * ε ^ ν * g t ≤ h t) →
      γ * (∫ t in Icc (0 : ℝ) T, g t) ^ (ν + 1) ≤ ∫ t in Icc (0 : ℝ) T, h t := by
  classical
  let N : ℕ := max hZfin.toFinset.card 1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let γ : ℝ := κ₀ / (2 * (4 * D * (N : ℝ)) ^ ν)
  have h4DN_pos : 0 < 4 * D * (N : ℝ) := by positivity
  have hγ_pos : 0 < γ := div_pos hκ₀ (mul_pos two_pos (Real.rpow_pos_of_pos h4DN_pos ν))
  refine ⟨γ, hγ_pos, fun g h hg hh hg_bnd hh_nn hcomp ↦ ?_⟩
  let I : ℝ := ∫ t in Icc (0 : ℝ) T, g t
  change γ * I ^ (ν + 1) ≤ ∫ t in Icc (0 : ℝ) T, h t
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae (hg_bnd.mono fun _ ht ↦ ht.1)
  have hI_le : I ≤ D * T := by
    calc I ≤ ∫ _ in Icc (0 : ℝ) T, D :=
          integral_mono_ae hg (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hg_bnd.mono fun _ ht ↦ ht.2)
      _ = D * T := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT.le, mul_comm]
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · rw [← hI0, Real.zero_rpow (by linarith), mul_zero]
    exact integral_nonneg_of_ae hh_nn
  · let ε : ℝ := I / (4 * D * (N : ℝ))
    have hε_pos : 0 < ε := div_pos hIpos h4DN_pos
    have hε_lt_T : ε < T := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right hZfin.toFinset.card 1
      have h1 : ε ≤ (D * T) / (4 * D * (N : ℝ)) :=
        div_le_div_of_nonneg_right hI_le h4DN_pos.le
      have h2 : (D * T) / (4 * D * (N : ℝ)) = T / (4 * (N : ℝ)) := by
        field_simp [hD.ne', hNpos.ne']
      have h3 : T / (4 * (N : ℝ)) < T := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    let S : Set ℝ := Z + Icc (-ε) ε
    have hS_meas : MeasurableSet S :=
      (isCompact_add_Icc_of_isCompact hZfin.isCompact ε).isClosed.measurableSet
    have hvolS : volume S ≤ ENNReal.ofReal (2 * ε * (N : ℝ)) := by
      have hS_eq : S = ⋃ z ∈ hZfin.toFinset, Icc (z - ε) (z + ε) := by
        ext t
        simp only [S, Set.mem_add, mem_Icc, mem_iUnion, Finite.mem_toFinset]
        constructor
        · rintro ⟨z, hz, y, hy, rfl⟩
          exact ⟨z, hz, by linarith [hy.1], by linarith [hy.2]⟩
        · rintro ⟨z, hz, ht1, ht2⟩
          exact ⟨z, hz, t - z, ⟨by linarith, by linarith⟩, by ring⟩
      have hcard_le : (hZfin.toFinset.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_left hZfin.toFinset.card 1
      rw [hS_eq]
      calc volume (⋃ z ∈ hZfin.toFinset, Icc (z - ε) (z + ε))
          ≤ ∑ z ∈ hZfin.toFinset, volume (Icc (z - ε) (z + ε)) := measure_biUnion_finset_le _ _
        _ = ∑ _z ∈ hZfin.toFinset, ENNReal.ofReal (2 * ε) := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Real.volume_Icc]; ring_nf
        _ = (hZfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (2 * ε * (hZfin.toFinset.card : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ε),
              ENNReal.ofReal_natCast, mul_comm]
        _ ≤ ENNReal.ofReal (2 * ε * (N : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
    -- Bound the integral of `g` over `[0, T] ∩ S` by `I / 2`.
    have hmeas_inter_fin : volume (Icc (0 : ℝ) T ∩ S) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    have hvolS_ne_top : volume S ≠ ⊤ := (hvolS.trans_lt ENNReal.ofReal_lt_top).ne
    have hvol_le : (volume (Icc (0 : ℝ) T ∩ S)).toReal ≤ 2 * ε * (N : ℝ) := by
      calc (volume (Icc (0 : ℝ) T ∩ S)).toReal
          ≤ (volume S).toReal := ENNReal.toReal_mono hvolS_ne_top (measure_mono inter_subset_right)
        _ ≤ (ENNReal.ofReal (2 * ε * (N : ℝ))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolS
        _ = 2 * ε * (N : ℝ) := ENNReal.toReal_ofReal (by positivity)
    have hint_S_le : (∫ t in Icc (0 : ℝ) T ∩ S, g t) ≤ I / 2 := by
      have hsub : Icc (0 : ℝ) T ∩ S ⊆ Icc (0 : ℝ) T := inter_subset_left
      calc ∫ t in Icc (0 : ℝ) T ∩ S, g t
          ≤ ∫ _ in Icc (0 : ℝ) T ∩ S, D := by
            refine integral_mono_ae (hg.mono_set hsub)
              (integrableOn_const (hs := hmeas_inter_fin)) ?_
            exact (ae_restrict_of_ae_restrict_of_subset hsub hg_bnd).mono fun _ ht ↦ ht.2
        _ = (volume (Icc (0 : ℝ) T ∩ S)).toReal * D := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ (2 * ε * (N : ℝ)) * D := mul_le_mul_of_nonneg_right hvol_le hD.le
        _ = I / 2 := by dsimp only [ε]; field_simp [hD.ne', hNpos.ne']; ring
    -- Split `I = ∫_{Icc 0 T ∩ S} g + ∫_{offZeroSet T Z ε} g`, so `∫_{offZeroSet T Z ε} g ≥ I / 2`.
    have hsplit_g : I =
        (∫ t in Icc (0 : ℝ) T ∩ S, g t) + ∫ t in offZeroSet T Z ε, g t := by
      dsimp only [I]; rw [offZeroSet_def]
      have hun : Icc (0 : ℝ) T ∩ S ∪ Icc (0 : ℝ) T \ S = Icc (0 : ℝ) T := inter_union_sdiff _ _
      have hdisj : Disjoint (Icc (0 : ℝ) T ∩ S) (Icc (0 : ℝ) T \ S) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      rw [← setIntegral_union hdisj (measurableSet_Icc.diff hS_meas)
        (hg.mono_set inter_subset_left) (hg.mono_set sdiff_subset), hun]
    have hoff_g_ge : I / 2 ≤ ∫ t in offZeroSet T Z ε, g t := by linarith
    -- Compare `∫_{Icc 0 T} h ≥ ∫_{offZeroSet T Z ε} h ≥ κ₀ * ε^ν * ∫_{offZeroSet T Z ε} g`.
    have hsub_off : offZeroSet T Z ε ⊆ Icc (0 : ℝ) T := sdiff_subset
    have hh_off_le : (∫ t in offZeroSet T Z ε, h t) ≤ ∫ t in Icc (0 : ℝ) T, h t :=
      setIntegral_mono_set hh hh_nn hsub_off.eventuallySubset
    have hcomp_int : κ₀ * ε ^ ν * (∫ t in offZeroSet T Z ε, g t) ≤
        ∫ t in offZeroSet T Z ε, h t := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((hg.mono_set hsub_off).const_mul (κ₀ * ε ^ ν))
        (hh.mono_set hsub_off) (hcomp ε hε_pos hε_lt_T)
    have hpow_eq : γ * I ^ (ν + 1) = κ₀ * ε ^ ν * (I / 2) := by
      dsimp only [γ, ε]
      rw [Real.rpow_add hIpos, Real.rpow_one, Real.div_rpow hIpos.le h4DN_pos.le]
      field_simp [(Real.rpow_pos_of_pos h4DN_pos ν).ne']
    have hκεν_nn : 0 ≤ κ₀ * ε ^ ν := mul_nonneg hκ₀.le (Real.rpow_nonneg hε_pos.le ν)
    calc γ * I ^ (ν + 1)
        = κ₀ * ε ^ ν * (I / 2) := hpow_eq
      _ ≤ κ₀ * ε ^ ν * ∫ t in offZeroSet T Z ε, g t :=
          mul_le_mul_of_nonneg_left hoff_g_ge hκεν_nn
      _ ≤ ∫ t in offZeroSet T Z ε, h t := hcomp_int
      _ ≤ ∫ t in Icc (0 : ℝ) T, h t := hh_off_le

/-- **Lemma 1, growth estimate (Section 2, lines 361–368)**: under Assumptions 1
and 3 (with $\hat\sigma$ continuous on $[0, T]$ and $\nu > 0$) for a reference pair satisfying
$-\hat\sigma(t) \in N_U(\hat u(t))$ a.e. on $[0, T]$, there exists $\gamma > 0$ such that for
every admissible control $u \in \mathcal{U}$,
\[
  \int_0^T \langle \hat\sigma(t), u(t) - \hat u(t) \rangle \, dt \ge
    \gamma \|u - \hat u\|_1^{\nu+1}.
\] -/
theorem exists_pos_integral_switching_ge_l1_rpow
    {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ} {Z : Set ℝ}
    (hU : Convex.IsPolytope P.U) (hUne : P.U.Nonempty) (hν : 0 < ν)
    (hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 σHat ν)
    (uHat : AdmissibleControl P.T P.U Z)
    (hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat.rep t)) :
    ∃ γ > (0 : ℝ), ∀ u : AdmissibleControl P.T P.U Z,
      γ * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1) ≤
        ∫ t in Icc (0 : ℝ) P.T, ⟪σHat t, u.rep t - uHat.rep t⟫ := by
  have hZfin : (P.switchingZeroSet σHat).Finite := P.finite_switchingZeroSet hU hA3
  obtain ⟨κ₀, hκ₀, hLH2⟩ := P.exists_pos_abs_inner_switching_ge_mul_rpow hU hν hσCont hA3
  obtain ⟨cP, hcP, hpoly_margin⟩ :=
    hU.exists_pos_inner_ge_mul_norm_sub_of_forall_vertexEdgeDirs_ge
  -- Bound the diameter of the compact polytope `P.U` by some `D > 0`.
  obtain ⟨R, hR⟩ := hU.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let D : ℝ := 2 * max R 0 + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hUdiam : ∀ x ∈ P.U, ∀ y ∈ P.U, ‖x - y‖ ≤ D := by
    intro x hx y hy
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ max R 0 + max R 0 :=
          add_le_add (hxR.trans (le_max_left R 0)) (hyR.trans (le_max_left R 0))
      _ ≤ D := by dsimp only [D]; linarith
  -- Apply `integral_rpow_dist_mul_ge_of_finite_zeros` with constant `cP * κ₀ > 0`.
  obtain ⟨γ, hγ_pos, hγ_bound⟩ := integral_rpow_dist_mul_ge_of_finite_zeros P.hT hD_pos
    (mul_pos hcP hκ₀) hν hZfin
  refine ⟨γ, hγ_pos, fun u ↦ ?_⟩
  have hae_ext := P.ae_mem_extremePoints_of_assumption3 hU hUne hA3 hopt
  let g : ℝ → ℝ := fun t ↦ ‖u.rep t - uHat.rep t‖
  let h : ℝ → ℝ := fun t ↦ ⟪σHat t, u.rep t - uHat.rep t⟫
  have hg_int : IntegrableOn g (Icc (0 : ℝ) P.T) := by
    refine (integrableOn_const (C := D) (hs := measure_Icc_lt_top.ne)).mono'
      (u.aestronglyMeasurable_rep.sub uHat.aestronglyMeasurable_rep).norm ?_
    filter_upwards [u.ae_mem_rep, uHat.ae_mem_rep] with t hu huH
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hUdiam _ hu _ huH
  have hh_int : IntegrableOn h (Icc (0 : ℝ) P.T) := by
    obtain ⟨Mσ, hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσCont
    have hσ_meas : AEStronglyMeasurable σHat (volume.restrict (Icc (0 : ℝ) P.T)) :=
      hσCont.aestronglyMeasurable measurableSet_Icc
    have hinner_meas : AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) P.T)) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))).comp_aestronglyMeasurable
        (hσ_meas.prodMk (u.aestronglyMeasurable_rep.sub uHat.aestronglyMeasurable_rep))
    refine (integrableOn_const (C := max Mσ 0 * D) (hs := measure_Icc_lt_top.ne)).mono'
      hinner_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, u.ae_mem_rep, uHat.ae_mem_rep] with
      t ht hu huH
    rw [Real.norm_eq_abs]
    calc |⟪σHat t, u.rep t - uHat.rep t⟫|
        ≤ ‖σHat t‖ * ‖u.rep t - uHat.rep t‖ := abs_real_inner_le_norm _ _
      _ ≤ max Mσ 0 * D := mul_le_mul ((hMσ t ht).trans (le_max_left Mσ 0))
          (hUdiam _ hu _ huH) (norm_nonneg _) (le_max_right Mσ 0)
  have hg_bnd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), 0 ≤ g t ∧ g t ≤ D := by
    filter_upwards [u.ae_mem_rep, uHat.ae_mem_rep] with t hu huH
    exact ⟨norm_nonneg _, hUdiam _ hu _ huH⟩
  have hh_nn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), 0 ≤ h t := by
    filter_upwards [hopt, u.ae_mem_rep] with t ht_opt hu
    have hle := ht_opt.2 (u.rep t) hu
    rw [inner_neg_left] at hle
    linarith
  have hcomp : ∀ ε : ℝ, 0 < ε → ε < P.T →
      ∀ᵐ t ∂volume.restrict (offZeroSet P.T (P.switchingZeroSet σHat) ε),
        (cP * κ₀) * ε ^ ν * g t ≤ h t := by
    intro ε hε hεT
    have hsub : offZeroSet P.T (P.switchingZeroSet σHat) ε ⊆ Icc (0 : ℝ) P.T := sdiff_subset
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae_ext
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hopt
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub u.ae_mem_rep
    have h4 : ∀ᵐ t ∂volume.restrict (offZeroSet P.T (P.switchingZeroSet σHat) ε),
        t ∈ offZeroSet P.T (P.switchingZeroSet σHat) ε :=
      ae_restrict_mem (measurableSet_offZeroSet_of_isCompact hZfin.isCompact ε)
    filter_upwards [h1, h2, h3, h4] with t ⟨hv_ext, _⟩ ht_opt hut ht_off
    have hge_edge : ∀ e ∈ Convex.vertexEdgeDirs P.U (uHat.rep t),
        κ₀ * ε ^ ν ≤ ⟪σHat t, e⟫ := by
      intro e he
      rcases he with ⟨v', hadj, rfl⟩
      have he_E : ‖v' - uHat.rep t‖⁻¹ • (v' - uHat.rep t) ∈ Convex.polytopeEdgeDirs P.U :=
        ⟨uHat.rep t, v', hadj, rfl⟩
      have habs := hLH2 ε hε hεT t ht_off _ he_E
      have hnn : 0 ≤ ⟪σHat t, ‖v' - uHat.rep t‖⁻¹ • (v' - uHat.rep t)⟫ := by
        rw [real_inner_smul_right]
        have hle := ht_opt.2 v' (extremePoints_subset hadj.2.1)
        rw [inner_neg_left] at hle
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
      rwa [abs_of_nonneg hnn] at habs
    have hmargin := hpoly_margin (uHat.rep t) hv_ext (σHat t) (κ₀ * ε ^ ν)
      (mul_nonneg hκ₀.le (Real.rpow_nonneg hε.le ν)) hge_edge (u.rep t) hut
    simpa only [g, h, mul_assoc] using hmargin
  simpa only [l1Dist_def, g, h] using hγ_bound g h hg_int hh_int hg_bnd hh_nn hcomp

/-- **Lemma 1 (Section 2, lines 361–368), combined form**: under Assumption 1,
Assumption 3 ($\nu > 0$), reference optimality $0 \in \Phi(\hat y)$, and continuity of
$\hat\sigma = \nabla_u H(\cdot, \hat x, \hat p)$ on $[0, T]$:
1. $\hat u$ is a.e. equal on $[0, T]$ to a function taking values in $V = \mathrm{ext}(U)$ that is
   constant on every open interval disjoint from $\hat Z$, and
2. there exists $\gamma > 0$ such that
   $\int_0^T \langle \hat\sigma(t), u(t) - \hat u(t) \rangle\,dt \ge
     \gamma \|u - \hat u\|_1^{\nu+1}$
   for all $u \in \mathcal{U}$. -/
theorem lemma1_bangBang_and_growth {ν : ℝ} {Z : Set ℝ}
    (hA1 : P.SatisfiesAssumption1) (hν : 0 < ν)
    {yHat : StateAdjointControl P.T n m P.U Z}
    (hRef : (0 : ResidualSpace P.T n m) ∈ P.optimalityMap yHat)
    (hσCont : ContinuousOn (P.switchingFunOfPair yHat.state yHat.adjoint) (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 (P.switchingFunOfPair yHat.state yHat.adjoint) ν) :
    let σHat := P.switchingFunOfPair yHat.state yHat.adjoint
    (∃ vPw : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ t ∈ Icc (0 : ℝ) P.T, vPw t ∈ P.U.extremePoints ℝ) ∧
      (yHat.control.rep =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] vPw) ∧
      (∀ a b : ℝ, Ioo a b ⊆ Icc (0 : ℝ) P.T \ P.switchingZeroSet σHat →
        ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, vPw t₁ = vPw t₂)) ∧
    (∃ γ > (0 : ℝ), ∀ u : AdmissibleControl P.T P.U Z,
      γ * (l1Dist P.T u.rep yHat.control.rep) ^ (ν + 1) ≤
        ∫ t in Icc (0 : ℝ) P.T, ⟪σHat t, u.rep t - yHat.control.rep t⟫) := by
  have hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -(P.switchingFunOfPair yHat.state yHat.adjoint t) ∈
        VariationalAnalysis.convexNormalCone P.U (yHat.control.rep t) := by
    have hρ0 : (0 : ResidualSpace P.T n m).rho =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hRef.2.2.2.2, hρ0] with t ht h0t
    rw [h0t, Pi.zero_apply, zero_sub] at ht
    simpa [switchingFunOfPair_def] using ht
  exact ⟨P.exists_piecewise_const_vertex_ae_eq hA1.polytope_U hA1.nonempty_U hσCont hA3 hopt,
    P.exists_pos_integral_switching_ge_l1_rpow hA1.polytope_U hA1.nonempty_U hν hσCont hA3
      yHat.control hopt⟩

/-- **Equation `(10)` (Section 2, lines 370–376) implies Assumption 2**:
if $\int_0^T \langle \hat\sigma(t), u(t) - \hat u(t) \rangle\,dt \ge
\gamma \|u - \hat u\|_1^{\nu+1}$
(from Lemma 1) and there exists $\gamma_1 < \gamma$ such that
$\int_0^T \langle \sigma[u](t) - \hat\sigma(t), u(t) - \hat u(t) \rangle\,dt \ge
-\gamma_1 \|u - \hat u\|_1^{\nu+1}$
for all $u \in \mathcal{U}$ with $\|u - \hat u\|_1 \le \alpha_0$, then Assumption 2 holds with
$\gamma_0 = \gamma - \gamma_1 > 0$. -/
theorem assumption2_of_switching_perturbation_bound
    {σHat : ℝ → EuclideanSpace ℝ (Fin m)}
    {σOf : ∀ {Z : Set ℝ}, AdmissibleControl P.T P.U Z → ℝ → EuclideanSpace ℝ (Fin m)}
    {Z : Set ℝ} {uHat : AdmissibleControl P.T P.U Z}
    {ν γ γ₁ α₀ : ℝ} (hγ₁ : γ₁ < γ)
    (hLbb : ∀ u : AdmissibleControl P.T P.U Z,
      γ * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1) ≤
        ∫ t in Icc (0 : ℝ) P.T, ⟪σHat t, u.rep t - uHat.rep t⟫)
    (hEH70 : ∀ u : AdmissibleControl P.T P.U Z, l1Dist P.T u.rep uHat.rep ≤ α₀ →
      IntegrableOn (fun t ↦ ⟪σOf u t - σHat t, u.rep t - uHat.rep t⟫) (Icc (0 : ℝ) P.T) ∧
      IntegrableOn (fun t ↦ ⟪σHat t, u.rep t - uHat.rep t⟫) (Icc (0 : ℝ) P.T) ∧
      -(γ₁ * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1)) ≤
        ∫ t in Icc (0 : ℝ) P.T, ⟪σOf u t - σHat t, u.rep t - uHat.rep t⟫) :
    0 < γ - γ₁ ∧ ∀ u : AdmissibleControl P.T P.U Z, l1Dist P.T u.rep uHat.rep ≤ α₀ →
      (γ - γ₁) * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1) ≤
        ∫ t in Icc (0 : ℝ) P.T, ⟪σOf u t, u.rep t - uHat.rep t⟫ := by
  refine ⟨sub_pos.mpr hγ₁, fun u hu ↦ ?_⟩
  obtain ⟨h1_int, h2_int, h1_ge⟩ := hEH70 u hu
  have h2_ge := hLbb u
  have heq : (fun t ↦ ⟪σOf u t, u.rep t - uHat.rep t⟫) =
      fun t ↦ ⟪σOf u t - σHat t, u.rep t - uHat.rep t⟫ + ⟪σHat t, u.rep t - uHat.rep t⟫ := by
    ext t
    rw [inner_sub_left]
    ring
  rw [heq, integral_add h1_int h2_int]
  linarith

/-! ### 4. Lemma 3: Control Stability Outside $\Sigma$ -/

/-- **Lemma 3 (Section 3, lines 431–466)**: under Assumptions 1 and 3 (with
continuous $\hat\sigma$ on $[0, T]$ and $\nu > 0$) and reference optimality
$-\hat\sigma(t) \in N_U(\hat u(t))$ a.e. on $[0, T]$, there exist positive numbers $\kappa_1 > 0$
and $\rho_1 > 0$ such that for every $\sigma \in L^\infty([0, T]; \mathbb{R}^m)$ with
$\|\sigma - \hat\sigma\|_\infty \le \rho_1$ and every admissible control $u \in \mathcal{U}$
satisfying $-\sigma(t) \in N_U(u(t))$ a.e. on $[0, T]$, one has
\[
  u(t) = \hat u(t) \quad \text{for a.e. } t \in
    \Sigma\bigl(\kappa_1 \|\sigma - \hat\sigma\|_\infty^{1/\nu}\bigr).
\] -/
theorem exists_pos_ae_eq_offZeroSet_of_norm_sub_le
    {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ} {Z : Set ℝ}
    (hU : Convex.IsPolytope P.U) (hUne : P.U.Nonempty) (hν : 0 < ν)
    (hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 σHat ν)
    (uHat : AdmissibleControl P.T P.U Z)
    (hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat.rep t)) :
    ∃ κ₁ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ),
      ∀ (σ : ℝ → EuclideanSpace ℝ (Fin m)) (M : ℝ), 0 ≤ M → M ≤ ρ₁ →
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), ‖σ t - σHat t‖ ≤ M) →
      ∀ u : AdmissibleControl P.T P.U Z,
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          -σ t ∈ VariationalAnalysis.convexNormalCone P.U (u.rep t)) →
        ∀ᵐ t ∂volume.restrict (offZeroSet P.T (P.switchingZeroSet σHat) (κ₁ * M ^ (1 / ν))),
          u.rep t = uHat.rep t := by
  obtain ⟨κ₀, hκ₀, hLH2⟩ := P.exists_pos_abs_inner_switching_ge_mul_rpow hU hν hσCont hA3
  have hZfin : (P.switchingZeroSet σHat).Finite := P.finite_switchingZeroSet hU hA3
  have hae_ext := P.ae_mem_extremePoints_of_assumption3 hU hUne hA3 hopt
  -- Choose `κ₁ = (2 / κ₀) ^ (1 / ν) > 0` so `κ₀ * κ₁ ^ ν = 2 > 1`,
  -- and `ρ₁ = (T / (2 * κ₁)) ^ ν > 0` so `ε = κ₁ * M ^ (1 / ν) ≤ T / 2 < T`.
  let κ₁ : ℝ := (2 / κ₀) ^ (1 / ν)
  have hκ₁_pos : 0 < κ₁ := Real.rpow_pos_of_pos (div_pos two_pos hκ₀) (1 / ν)
  have hκ₀_κ₁ : κ₀ * κ₁ ^ ν = 2 := by
    dsimp only [κ₁]
    rw [← Real.rpow_mul (div_nonneg two_pos.le hκ₀.le), one_div_mul_cancel hν.ne', Real.rpow_one,
      mul_div_cancel₀ 2 hκ₀.ne']
  let ρ₁ : ℝ := (P.T / (2 * κ₁)) ^ ν
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (div_pos P.hT (mul_pos two_pos hκ₁_pos)) ν
  -- Also handle the `M = 0` case directly without needing `ε > 0`!
  refine ⟨κ₁, hκ₁_pos, ρ₁, hρ₁_pos, fun σ M hM_nn hM_le hσ_diff u hu_opt ↦ ?_⟩
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · -- Case `M = 0`: `σ = σHat` a.e. on `[0, T]`, and on `Σ(0) = [0, T] \ Z` we know
    -- `supportFaceSet P.U (-σHat t) = {uHat t}` a.e., forcing `u t = uHat t`.
    rw [Real.zero_rpow (one_div_pos.mpr hν).ne', mul_zero]
    have hsub : offZeroSet P.T (P.switchingZeroSet σHat) 0 ⊆ Icc (0 : ℝ) P.T := sdiff_subset
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae_ext
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hσ_diff
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub hu_opt
    filter_upwards [h1, h2, h3] with t ⟨_, hsupp⟩ hdiff hu_t
    have hσeq : σ t = σHat t := sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
    rw [hσeq] at hu_t
    have hu_in : u.rep t ∈ Convex.supportFaceSet P.U (-σHat t) := by
      refine ⟨hu_t.1, fun y hy ↦ ?_⟩
      have hle := hu_t.2 y hy
      rw [inner_sub_right] at hle
      linarith [real_inner_comm (-σHat t) y, real_inner_comm (-σHat t) (u.rep t)]
    exact mem_singleton_iff.mp (hsupp ▸ hu_in)
  · -- Case `0 < M ≤ ρ₁`: set `ε = κ₁ * M ^ (1 / ν) ∈ (0, T)`.
    let ε : ℝ := κ₁ * M ^ (1 / ν)
    have hε_pos : 0 < ε := mul_pos hκ₁_pos (Real.rpow_pos_of_pos hM_pos (1 / ν))
    have hε_lt_T : ε < P.T := by
      have hpow_le : M ^ (1 / ν) ≤ ρ₁ ^ (1 / ν) :=
        Real.rpow_le_rpow hM_pos.le hM_le (one_div_pos.mpr hν).le
      have hρpow : ρ₁ ^ (1 / ν) = P.T / (2 * κ₁) := by
        dsimp only [ρ₁]
        rw [← Real.rpow_mul (div_nonneg P.hT.le (mul_pos two_pos hκ₁_pos).le),
          mul_one_div_cancel hν.ne', Real.rpow_one]
      have hle : ε ≤ P.T / 2 := by
        calc ε = κ₁ * M ^ (1 / ν) := rfl
          _ ≤ κ₁ * (P.T / (2 * κ₁)) := by
              rw [← hρpow]; exact mul_le_mul_of_nonneg_left hpow_le hκ₁_pos.le
          _ = P.T / 2 := by field_simp [hκ₁_pos.ne']
      linarith [P.hT]
    have hsub : offZeroSet P.T (P.switchingZeroSet σHat) ε ⊆ Icc (0 : ℝ) P.T := sdiff_subset
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae_ext
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hopt
    have h3 := ae_restrict_of_ae_restrict_of_subset hsub hσ_diff
    have h4 := ae_restrict_of_ae_restrict_of_subset hsub hu_opt
    have h5 : ∀ᵐ t ∂volume.restrict (offZeroSet P.T (P.switchingZeroSet σHat) ε),
        t ∈ offZeroSet P.T (P.switchingZeroSet σHat) ε :=
      ae_restrict_mem (measurableSet_offZeroSet_of_isCompact hZfin.isCompact ε)
    filter_upwards [h1, h2, h3, h4, h5] with t ⟨hv_ext, _⟩ ht_opt hdiff hu_t ht_off
    -- For every edge direction `e ∈ E(uHat t)`, `⟪σ t, e⟫ > 0`:
    have hpos_edge : ∀ e ∈ Convex.vertexEdgeDirs P.U (uHat.rep t), 0 < ⟪σ t, e⟫ := by
      intro e he
      have he_E : e ∈ Convex.polytopeEdgeDirs P.U :=
        Convex.vertexEdgeDirs_subset_polytopeEdgeDirs P.U _ he
      have hnorm_e : ‖e‖ = 1 := Convex.norm_eq_one_of_mem_polytopeEdgeDirs he_E
      have habs_ge : κ₀ * ε ^ ν ≤ |⟪σHat t, e⟫| := hLH2 ε hε_pos hε_lt_T t ht_off e he_E
      have hnn : 0 ≤ ⟪σHat t, e⟫ := by
        rcases he with ⟨v', hadj, rfl⟩
        rw [real_inner_smul_right]
        have hle := ht_opt.2 v' (extremePoints_subset hadj.2.1)
        rw [inner_neg_left] at hle
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
      rw [abs_of_nonneg hnn] at habs_ge
      have h2M : κ₀ * ε ^ ν = 2 * M := by
        dsimp only [ε]
        rw [Real.mul_rpow hκ₁_pos.le (Real.rpow_nonneg hM_pos.le (1 / ν)),
          ← Real.rpow_mul hM_pos.le, one_div_mul_cancel hν.ne', Real.rpow_one,
          ← mul_assoc, hκ₀_κ₁]
      have hpert : |⟪σ t - σHat t, e⟫| ≤ M := by
        calc |⟪σ t - σHat t, e⟫| ≤ ‖σ t - σHat t‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ = ‖σ t - σHat t‖ := by rw [hnorm_e, mul_one]
          _ ≤ M := hdiff
      have hdecomp : ⟪σ t, e⟫ = ⟪σHat t, e⟫ + ⟪σ t - σHat t, e⟫ := by
        rw [inner_sub_left]; ring
      linarith [neg_abs_le ⟪σ t - σHat t, e⟫]
    exact hU.eq_of_neg_mem_convexNormalCone_of_forall_vertexEdgeDirs_pos hv_ext hpos_edge hu_t

/-- **Corollary of Lemma 3 in terms of the bang-bang metric $d^*$**: under the hypotheses of
Lemma 3, whenever $\|\sigma - \hat\sigma\|_\infty \le \rho_1$ and $-\sigma \in N_{\mathcal{U}}(u)$,
one has $d^*(u, \hat u) \le \kappa_1 \|\sigma - \hat\sigma\|_\infty^{1/\nu}$. -/
theorem exists_pos_bangBangDist_le_of_norm_sub_le
    {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hU : Convex.IsPolytope P.U) (hUne : P.U.Nonempty) (hν : 0 < ν)
    (hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T))
    (hA3 : P.SatisfiesAssumption3 σHat ν)
    (uHat : AdmissibleControl P.T P.U (P.switchingZeroSet σHat))
    (hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat.rep t)) :
    ∃ κ₁ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ),
      ∀ (σ : ℝ → EuclideanSpace ℝ (Fin m)) (M : ℝ), 0 ≤ M → M ≤ ρ₁ →
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T), ‖σ t - σHat t‖ ≤ M) →
      ∀ u : AdmissibleControl P.T P.U (P.switchingZeroSet σHat),
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          -σ t ∈ VariationalAnalysis.convexNormalCone P.U (u.rep t)) →
        bangBangDist P.T (P.switchingZeroSet σHat) u.rep uHat.rep ≤ κ₁ * M ^ (1 / ν) := by
  obtain ⟨κ₁, hκ₁, ρ₁, hρ₁, hLH3⟩ :=
    P.exists_pos_ae_eq_offZeroSet_of_norm_sub_le hU hUne hν hσCont hA3 uHat hopt
  refine ⟨κ₁, hκ₁, ρ₁, hρ₁, fun σ M hM_nn hM_le hσ_diff u hu_opt ↦ ?_⟩
  exact bangBangDist_le_of_ae_eq_offZeroSet_nonneg
    (mul_nonneg hκ₁.le (Real.rpow_nonneg hM_nn (1 / ν)))
    (hLH3 σ M hM_nn hM_le hσ_diff u hu_opt)

end AffineControlProblem

end Papers.arxiv_2511_14459

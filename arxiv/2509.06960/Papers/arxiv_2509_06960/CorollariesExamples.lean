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
import Mathlib.Topology.MetricSpace.Basic

/-!
# Corollaries, Illustrative Examples, and Notes on Rational $\varphi$-Contractions

This module formalizes the linear-contraction corollary, the two-point repeated-orbit example,
the illustrative examples comparing weak commutativity, compatibility, compatibility of type $(A)$,
reciprocal continuity, and orbital completeness, and the product-form and linear-majorant notes,
all proved under standard Lean axioms.

## Main declarations

- `corollary_3_1_cauchy`, `corollary_3_1`: Cauchy orbits and unique common fixed point under linear
  contraction $\varphi(t) = c t$ ($c \in [0, 1)$).
- `Ex14Space`, `ex14A`–`ex14_no_common_fixed_point`: weakly commuting maps on $\{0, 1\}$ with
  repeated orbit terms (`ex14Orbit`, `ex14_orbit_repeated_terms`).
- `Ex32Space`, `ex32S`–`ex32_not_linear_contractive`: nonlinear rational $\varphi$-contraction on
  $[0, \infty)$ failing every linear bound.
- `Ex33Space`, `ex33A`–`ex33_unique_common_fixed_point`: reciprocal continuous compatible maps on
  $(0, 1]$ not of type $(A)$.
- `Ex34Space`, `ex34A`–`ex34_unique_common_fixed_point`: maps on $(0, 2]$ with common fixed point
  $1 \in \overline{\mathcal{O}_{STA}(x_0)} \setminus \mathcal{O}_{STA}(x_0)$.
- `ex35A`–`ex35_unique_common_fixed_point`: sequence of selfmaps $S_n$ on $(0, 1]$.
- `ex36A`–`ex36_no_common_fixed_point`: compatible maps on $(0, 1]$ failing reciprocal continuity.
- `Ex37Space`, `ex37A`–`ex37_no_common_fixed_point`: reciprocal continuous maps on $[0, 1/2]$
  failing compatibility.
- `IsRationalPhiContractive.isRationalPhiContractiveProd`,
  `IsRationalPhiContractiveProd.isRationalPhiContractive`,
  `isRationalPhiContractive_of_linear_rational`: product-form equivalence and linear majorants.

## Source correspondence

- Source: `Orbitally_complete_metric_spaces.tex` (`arXiv:2509.06960v1`)
- Section 2, Example 2.4 & Observation (lines 125–132): `Ex14Space`–`ex14_no_common_fixed_point`
- Section 4 (`COROLLARIES AND EXAMPLES`): Corollary 4.1 (`corollary_3_1_cauchy`,
  `corollary_3_1`), Remark 4.2 & Example 4.3 (`Ex32Space`–`ex32_not_linear_contractive`),
  Example 4.4 (`Ex33Space`–`ex33_unique_common_fixed_point`), Example 4.5
  (`Ex34Space`–`ex34_unique_common_fixed_point`), Example 4.6
  (`ex35A`–`ex35_unique_common_fixed_point`), Example 4.7
  (`ex36A`–`ex36_no_common_fixed_point`), Example 4.8
  (`Ex37Space`–`ex37_no_common_fixed_point`), Note 4.9 (`isRationalPhiContractiveProd`,
  `isRationalPhiContractive`), Note 4.10 (`isRationalPhiContractive_of_linear_rational`)
-/

namespace Papers.arxiv_2509_06960

public section

open Filter Set
private lemma tendsto_one_div_add_real_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c)))).congr
    fun n ↦ (one_div ((n : ℝ) + c)).symm
private lemma tendsto_of_cauchySeq_two_points {Y : Type*} [MetricSpace Y] (a b : Y)
    {c : ℕ → Y} (hc : ∀ n, c n = a ∨ c n = b) (hcauchy : CauchySeq c) :
    ∃ u : Y, Tendsto c atTop (nhds u) := by
  by_cases hab : dist a b = 0
  · refine ⟨a, tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_⟩
    rcases hc n with h | h
    · exact h
    · rw [h]; exact (dist_eq_zero.mp hab).symm
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (dist a b)
      (lt_of_le_of_ne dist_nonneg (Ne.symm hab))
    refine ⟨c N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
    have hd := hN n hn N le_rfl
    rcases hc n with hcn | hcn <;> rcases hc N with hcN | hcN
    · rw [hcn, hcN]
    · rw [hcn, hcN] at hd; linarith
    · rw [hcn, hcN, dist_comm] at hd; linarith
    · rw [hcn, hcN]
private lemma half_distA_le_contractive {Y : Type*} [MetricSpace Y] (S T A : Y → Y) (x y : Y)
    (h : dist (S x) (T y) ≤ (1 / 2) * dist (A x) (A y)) :
    dist (S x) (T y) ≤ (1 / 2) * rationalContractiveExpr S T A x y := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [rationalContractiveExpr_def]; exact le_max_left _ _
private lemma isSTAOrbitallyComplete_of_eventually_const {Y : Type*} [MetricSpace Y]
    {S T A : Y → Y} {x₀ : Y} {x : ℕ → Y} (hx : IsSTAOrbit S T A x₀ x)
    (b : Y) (hb : ∀ n ≥ 1, A (x (n + 1)) = b) : IsSTAOrbitallyComplete S T A x₀ x := by
  rw [isSTAOrbitallyComplete_iff]; refine ⟨hx, fun c hc hcauchy ↦ ?_⟩
  refine tendsto_of_cauchySeq_two_points (A (x 1)) b (fun n ↦ ?_) hcauchy
  obtain ⟨k, hk⟩ := mem_staOrbitSet.mp (hc n); rw [← hk]
  rcases k with _ | k
  · exact Or.inl rfl
  · exact Or.inr (hb (k + 1) (by omega))
private lemma isSTAOrbitallyComplete_of_step_fix {Y : Type*} [MetricSpace Y]
    {S T A : Y → Y} {x₀ : Y} {x : ℕ → Y} (hx : IsSTAOrbit S T A x₀ x)
    (b : Y) (hSb : S b = b) (hTb : T b = b) (hAinv : ∀ z, A z = b → z = b)
    (h2 : A (x 2) = b) : IsSTAOrbitallyComplete S T A x₀ x := by
  refine isSTAOrbitallyComplete_of_eventually_const hx b fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simpa using h2
  | succ m ih =>
    have hxm : x (1 + m + 1) = b := hAinv _ (ih (by omega))
    rw [show 1 + (m + 1) + 1 = 1 + m + 1 + 1 by omega, (isSTAOrbit_iff.mp hx).2 (1 + m + 1), hxm]
    split_ifs <;> assumption

section Corollary31

universe u
variable {X : Type u} [MetricSpace X]
private lemma linear_rational_step_even {S T A : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hcontr : IsRationalPhiContractive (fun t ↦ c * t) S T A)
    {u u' v' : X} (hu' : A u' = S u) (hv' : A v' = T u') :
    dist (A u') (A v') ≤ c * dist (A u) (A u') := by
  by_cases heq : A u = A u'
  · rw [hu', hv', hcontr.eq_of_apply_eq heq, dist_self]; exact mul_nonneg hc0 dist_nonneg
  · have h1 := hcontr.dist_le heq
    rw [← hu', ← hv', rationalContractiveExpr_def, ← hu', ← hv',
      mul_div_cancel_left₀ _ (dist_ne_zero.mpr heq),
      show dist (A u) (A v') * dist (A u') (A u') / dist (A u) (A u') = 0 by simp,
      max_eq_left dist_nonneg] at h1
    rcases le_total (dist (A u) (A u')) (dist (A u') (A v')) with hle | hge
    · rw [max_eq_right hle] at h1; rw [le_antisymm (by nlinarith) dist_nonneg]
      exact mul_nonneg hc0 dist_nonneg
    · rwa [max_eq_left hge] at h1
private lemma linear_rational_step_odd {S T A : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hcontr : IsRationalPhiContractive (fun t ↦ c * t) S T A)
    {u u' v' : X} (hu' : A u' = T u) (hv' : A v' = S u') :
    dist (A u') (A v') ≤ c * dist (A u) (A u') := by
  by_cases heq : A u' = A u
  · have hst : S u' = T u := hcontr.eq_of_apply_eq heq
    rw [hv', hst, ← hu', dist_self]; exact mul_nonneg hc0 dist_nonneg
  · have h1 := hcontr.dist_le heq
    rw [← hv', ← hu', rationalContractiveExpr_def, ← hv', ← hu',
      dist_comm (A u) (A u'), mul_div_cancel_right₀ _ (dist_ne_zero.mpr heq),
      show dist (A u') (A u') * dist (A u) (A v') / dist (A u') (A u) = 0 by simp,
      max_eq_left dist_nonneg, dist_comm (A v') (A u')] at h1
    rcases le_total (dist (A u') (A u)) (dist (A u') (A v')) with hle | hge
    · rw [max_eq_right hle] at h1; rw [le_antisymm (by nlinarith) dist_nonneg]
      exact mul_nonneg hc0 dist_nonneg
    · rw [max_eq_left hge, dist_comm (A u') (A u)] at h1; exact h1
private lemma linear_rational_step {S T A : X → X} {x₀ : X} {x : ℕ → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hcontr : IsRationalPhiContractive (fun t ↦ c * t) S T A)
    (hx : IsSTAOrbit S T A x₀ x) (n : ℕ) :
    dist (A (x (n + 1))) (A (x (n + 2))) ≤ c * dist (A (x n)) (A (x (n + 1))) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simpa [two_mul] using linear_rational_step_even hc0 hc1 hcontr
      (hx.apply_two_mul_add_one k) (hx.apply_two_mul_add_two k)
  · have hy2 : A (x (2 * k + 3)) = S (x (2 * k + 2)) := by
      have h := hx.apply_two_mul_add_one (k + 1)
      rwa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at h
    simpa [Nat.add_assoc] using
      linear_rational_step_odd hc0 hc1 hcontr (hx.apply_two_mul_add_two k) hy2

/-- The orbit sequence $\{A x_{n+1}\}$ generated by an $(S, T, A)$-orbit under a linear
rational $\varphi$-contraction with $\varphi(t) = c t$ and $c \in [0, 1)$ is a Cauchy sequence. -/
theorem corollary_3_1_cauchy {S T A : X → X} {x₀ : X} {x : ℕ → X} {c : ℝ}
    (hc : c ∈ Ico (0 : ℝ) 1) (hcontr : IsRationalPhiContractive (fun t ↦ c * t) S T A)
    (hx : IsSTAOrbit S T A x₀ x) : CauchySeq (fun n ↦ A (x (n + 1))) := by
  refine cauchySeq_of_le_geometric c (dist (A (x 1)) (A (x 2))) hc.2 fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    calc dist (A (x (n + 2))) (A (x (n + 3)))
        ≤ c * dist (A (x (n + 1))) (A (x (n + 2))) :=
          linear_rational_step hc.1 hc.2 hcontr hx (n + 1)
      _ ≤ c * (dist (A (x 1)) (A (x 2)) * c ^ n) := mul_le_mul_of_nonneg_left ih hc.1
      _ = dist (A (x 1)) (A (x 2)) * c ^ (n + 1) := by ring

/-- For continuous selfmaps $S, T, A$ satisfying a linear rational $\varphi$-contractive
condition with $\varphi(t) = c t$ ($c \in [0, 1)$), if $(X, d)$ is $(S, T, A)$-orbitally complete
at $x_0$ along $x$ and $(A, S)$ and $(A, T)$ are weakly commuting, then $\{A x_{n+1}\}$ is Cauchy
and $S, T, A$ possess a unique common fixed point. -/
theorem corollary_3_1 {S T A : X → X} {x₀ : X} {x : ℕ → X} {c : ℝ}
    (hc : c ∈ Ico (0 : ℝ) 1) (hS : Continuous S) (hT : Continuous T) (hA : Continuous A)
    (hcontr : IsRationalPhiContractive (fun t ↦ c * t) S T A)
    (hcomp : IsSTAOrbitallyComplete S T A x₀ x)
    (hwAS : IsWeaklyCommuting A S) (hwAT : IsWeaklyCommuting A T) :
    CauchySeq (fun n ↦ A (x (n + 1))) ∧ ∃! u : X, S u = u ∧ T u = u ∧ A u = u := by
  have hx : IsSTAOrbit S T A x₀ x := (isSTAOrbitallyComplete_iff.mp hcomp).1
  have hcauchy : CauchySeq (fun n ↦ A (x (n + 1))) := corollary_3_1_cauchy hc hcontr hx
  refine ⟨hcauchy, ?_⟩
  obtain ⟨u, hu⟩ := (isSTAOrbitallyComplete_iff.mp hcomp).2 (fun n ↦ A (x (n + 1)))
    (fun n ↦ apply_mem_staOrbitSet A x n) hcauchy
  have hu_even : Tendsto (fun k ↦ A (x (2 * k + 1))) atTop (nhds u) :=
    hu.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hu_odd : Tendsto (fun k ↦ A (x (2 * k + 2))) atTop (nhds u) :=
    hu.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hS_even : Tendsto (fun k ↦ S (x (2 * k))) atTop (nhds u) := by
    simpa [hx.apply_two_mul_add_one] using hu_even
  have hT_odd : Tendsto (fun k ↦ T (x (2 * k + 1))) atTop (nhds u) := by
    simpa [hx.apply_two_mul_add_two] using hu_odd
  have hA_even : Tendsto (fun k ↦ A (x (2 * k))) atTop (nhds u) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    rwa [show (fun k ↦ A (x (2 * (k + 1)))) = (fun k ↦ A (x (2 * k + 2))) by ext k; ring_nf]
  have hSu : S u = A u := dist_eq_zero.mp (tendsto_nhds_unique
    (((hS.tendsto u).comp hA_even).dist ((hA.tendsto u).comp hS_even))
    (isCompatible_iff.mp hwAS.isCompatible (fun k ↦ x (2 * k)) u hA_even hS_even))
  have hTu : T u = A u := dist_eq_zero.mp (tendsto_nhds_unique
    (((hT.tendsto u).comp hu_even).dist ((hA.tendsto u).comp hT_odd))
    (isCompatible_iff.mp hwAT.isCompatible (fun k ↦ x (2 * k + 1)) u hu_even hT_odd))
  have hAu : A u = u := by
    by_contra hne
    have hbound : ∀ᶠ k in atTop, dist (S (x (2 * k))) (A u) ≤
        c * max (dist (A (x (2 * k))) (A u)) (dist (A u) (S (x (2 * k)))) := by
      filter_upwards [hA_even.eventually_ne (Ne.symm hne)] with k hk
      have hle := hcontr.dist_le hk
      rw [hTu, rationalContractiveExpr_def, hTu, dist_self, mul_zero, zero_div,
        mul_div_cancel_left₀ _ (dist_ne_zero.mpr hk), max_eq_right dist_nonneg] at hle
      exact hle
    have hle_lim := le_of_tendsto_of_tendsto (hS_even.dist tendsto_const_nhds)
      (tendsto_const_nhds.mul
        ((hA_even.dist tendsto_const_nhds).max (tendsto_const_nhds.dist hS_even))) hbound
    rw [dist_comm (A u) u, max_self] at hle_lim
    have hpos : 0 < dist u (A u) := dist_pos.mpr (Ne.symm hne); nlinarith [hc.2]
  refine ⟨u, ⟨hSu.trans hAu, hTu.trans hAu, hAu⟩, ?_⟩
  rintro v ⟨hSv, hTv, hAv⟩; by_contra hvu
  have hle := hcontr.dist_le (show A v ≠ A u by rwa [hAv, hAu])
  have hdne : dist v u ≠ 0 := dist_ne_zero.mpr hvu
  rw [rationalContractiveExpr_def, hSv, hTu, hAv, hAu, dist_self, zero_mul, zero_div,
    dist_comm u v, mul_div_cancel_left₀ _ hdne, max_eq_right dist_nonneg, max_self] at hle
  have hpos : 0 < dist v u := dist_pos.mpr hvu; nlinarith [hc.2]
end Corollary31

section Example14

/-- Carrier space $X = \{0, 1\} \subset \mathbb{R}$ for Example 1.4. -/
@[nolint defsWithUnderscore] abbrev Ex14Space := ({0, 1} : Set ℝ)

/-- Selfmap $A$ on $\{0, 1\}$ exchanging $0$ and $1$. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex14A (x : Ex14Space) : Ex14Space :=
  if x.1 = 0 then ⟨1, by simp⟩ else ⟨0, by simp⟩
@[simp] lemma ex14A_apply (x : Ex14Space) :
    ex14A x = if x.1 = 0 then ⟨1, by simp⟩ else ⟨0, by simp⟩ := rfl

/-- Selfmap $S = A$ on $\{0, 1\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex14S (x : Ex14Space) : Ex14Space := ex14A x
@[simp] lemma ex14S_apply (x : Ex14Space) : ex14S x = ex14A x := rfl

/-- Identity selfmap $T = \mathrm{id}$ on $\{0, 1\}$. -/
@[expose, nolint defsWithUnderscore] def ex14T (x : Ex14Space) : Ex14Space := x
@[simp] lemma ex14T_apply (x : Ex14Space) : ex14T x = x := rfl

/-- Explicit period-$4$ orbit sequence $(0, 0, 1, 1, 0, 0, \dots)$ starting at $0$. -/
@[expose, nolint defsWithUnderscore] def ex14Orbit (n : ℕ) : Ex14Space :=
  if n % 4 < 2 then ⟨0, by simp⟩ else ⟨1, by simp⟩
@[simp] lemma ex14Orbit_apply (n : ℕ) :
    ex14Orbit n = if n % 4 < 2 then ⟨0, by simp⟩ else ⟨1, by simp⟩ := rfl

/-- In Example 1.4, $(A, S)$ is weakly commuting. -/
theorem ex14_weaklyCommuting_AS : IsWeaklyCommuting ex14A ex14S :=
  isWeaklyCommuting_iff.mpr fun _ ↦ by simp
/-- In Example 1.4, $(A, T)$ is weakly commuting. -/
theorem ex14_weaklyCommuting_AT : IsWeaklyCommuting ex14A ex14T :=
  isWeaklyCommuting_iff.mpr fun _ ↦ by simp

/-- The sequence `ex14Orbit` is an $(S, T, A)$-orbit starting at $0$. -/
theorem ex14_isSTAOrbit : IsSTAOrbit ex14S ex14T ex14A ⟨0, by simp⟩ ex14Orbit := by
  rw [isSTAOrbit_iff]; refine ⟨by simp, fun n ↦ ?_⟩
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · have : Even n := ⟨n / 2, by omega⟩; simp [h, this, show (n + 1) % 4 = 1 by omega]
  · have : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨n / 2, by omega⟩
    simp [h, this, show (n + 1) % 4 = 2 by omega]
  · have : Even n := ⟨n / 2, by omega⟩; simp [h, this, show (n + 1) % 4 = 3 by omega]
  · have : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨n / 2, by omega⟩
    simp [h, this, show (n + 1) % 4 = 0 by omega]

/-- In Example 1.4, $A x_{2k+2} = A x_{2k+3}$ for every $k \in \mathbb{N}$. -/
theorem ex14_orbit_repeated_terms (k : ℕ) :
    ex14A (ex14Orbit (2 * k + 2)) = ex14A (ex14Orbit (2 * k + 3)) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [show (2 * (m + m) + 2) % 4 = 2 by omega, show (2 * (m + m) + 3) % 4 = 3 by omega]
  · simp [show (2 * (2 * m + 1) + 2) % 4 = 0 by omega, show (2 * (2 * m + 1) + 3) % 4 = 1 by omega]

/-- In Example 1.4, the maps $S, T, A$ have no common fixed point. -/
theorem ex14_no_common_fixed_point :
    ¬ ∃ u : Ex14Space, ex14S u = u ∧ ex14T u = u ∧ ex14A u = u := by
  rintro ⟨⟨u, hu⟩, _, _, hAu⟩; rcases mem_insert_iff.mp hu with rfl | h <;> simp_all
end Example14

section Remark32

/-- Carrier space $X = [0, \infty)$ for the example following Remark 3.2. -/
@[nolint defsWithUnderscore] abbrev Ex32Space := Set.Ici (0 : ℝ)

/-- Selfmap $S(x) = x / (1 + x)$ on $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex32S (x : Ex32Space) : Ex32Space :=
  ⟨x.1 / (1 + x.1), div_nonneg x.2 (by have : 0 ≤ x.1 := x.2; linarith)⟩
@[simp] lemma ex32S_apply (x : Ex32Space) :
    ex32S x = ⟨x.1 / (1 + x.1), div_nonneg x.2 (by have : 0 ≤ x.1 := x.2; linarith)⟩ := rfl

/-- Selfmap $T = S$ on $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex32T (x : Ex32Space) : Ex32Space := ex32S x
@[simp] lemma ex32T_apply (x : Ex32Space) : ex32T x = ex32S x := rfl

/-- Identity selfmap $A = \mathrm{id}$ on $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore] def ex32A (x : Ex32Space) : Ex32Space := x
@[simp] lemma ex32A_apply (x : Ex32Space) : ex32A x = x := rfl

/-- Explicit orbit sequence $x_n = x_0 / (1 + n x_0)$ on $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex32Orbit (x₀ : Ex32Space) (n : ℕ) : Ex32Space :=
  ⟨x₀.1 / (1 + (n : ℝ) * x₀.1), div_nonneg x₀.2 (by have : 0 ≤ x₀.1 := x₀.2; positivity)⟩
@[simp] lemma ex32Orbit_apply (x₀ : Ex32Space) (n : ℕ) :
    ex32Orbit x₀ n =
      ⟨x₀.1 / (1 + (n : ℝ) * x₀.1), div_nonneg x₀.2 (by have : 0 ≤ x₀.1 := x₀.2; positivity)⟩ := rfl

/-- On $[0, \infty)$, $S(x) = T(x) = x / (1 + x)$ and $A = \mathrm{id}$ satisfy the rational
$\varphi$-contractive condition with $\varphi(t) = t / (t + 1)$. -/
theorem ex32_isRationalPhiContractive :
    IsRationalPhiContractive ratComparison ex32S ex32T ex32A := by
  rw [isRationalPhiContractive_iff]
  refine ⟨isControlFunction_ratComparison, fun x y ↦ ⟨fun _ ↦ ?_, fun hd ↦ ?_⟩⟩
  · have hx0 : 0 ≤ x.1 := x.2; have hy0 : 0 ≤ y.1 := y.2
    have hx1 : 0 < 1 + x.1 := by linarith
    have hy1 : 0 < 1 + y.1 := by linarith
    have hdiff : x.1 / (1 + x.1) - y.1 / (1 + y.1) = (x.1 - y.1) / ((1 + x.1) * (1 + y.1)) := by
      field_simp; ring
    have habs_le : |x.1 - y.1| ≤ x.1 + y.1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hprod_ge : 1 + |x.1 - y.1| ≤ (1 + x.1) * (1 + y.1) := by nlinarith
    have hrat_le : dist (ex32S x) (ex32T y) ≤ ratComparison (dist (ex32A x) (ex32A y)) := by
      rw [ex32T_apply, Subtype.dist_eq, Real.dist_eq, ex32S_apply, ex32S_apply, hdiff, abs_div,
        abs_of_pos (mul_pos hx1 hy1), Subtype.dist_eq, Real.dist_eq, ex32A_apply, ex32A_apply,
        ratComparison_apply, add_comm (|x.1 - y.1|) 1]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith [abs_nonneg (x.1 - y.1)]) hprod_ge
    refine hrat_le.trans (isControlFunction_ratComparison.monotoneOn dist_nonneg
      (rationalContractiveExpr_nonneg ex32S ex32T ex32A x y) ?_)
    rw [rationalContractiveExpr_def]; exact le_max_left _ _
  · have hxy : x = y := dist_eq_zero.mp hd; subst hxy; exact dist_self _

/-- In Remark 3.2's example, $(A, S)$ is weakly commuting. -/
theorem ex32_weaklyCommuting_AS : IsWeaklyCommuting ex32A ex32S :=
  isWeaklyCommuting_iff.mpr fun _ ↦ by simp
/-- In Remark 3.2's example, $(A, T)$ is weakly commuting. -/
theorem ex32_weaklyCommuting_AT : IsWeaklyCommuting ex32A ex32T :=
  isWeaklyCommuting_iff.mpr fun _ ↦ by simp

/-- The explicit sequence `ex32Orbit x₀` is an $(S, T, A)$-orbit starting at $x_0$ and converges
to $0$ as $n \to \infty$. -/
theorem ex32_orbit_tendsto_zero (x₀ : Ex32Space) :
    IsSTAOrbit ex32S ex32T ex32A x₀ (ex32Orbit x₀) ∧
      Tendsto (fun n ↦ ex32A (ex32Orbit x₀ n)) atTop (nhds ⟨0, le_rfl⟩) := by
  rw [isSTAOrbit_iff]; refine ⟨⟨by ext; simp, fun n ↦ ?_⟩, ?_⟩
  · ext; simp only [ex32A_apply, ex32Orbit_apply, ex32S_apply, ex32T_apply, ite_self,
      Nat.cast_add, Nat.cast_one]
    have hx0 : 0 ≤ x₀.1 := x₀.2; have h1 : 0 < 1 + (n : ℝ) * x₀.1 := by positivity
    have h2 : 0 < 1 + ((n : ℝ) + 1) * x₀.1 := by positivity
    field_simp; ring
  · simp only [tendsto_subtype_rng]
    rcases x₀.2.eq_or_lt with h0 | hpos
    · convert tendsto_const_nhds (x := (0 : ℝ)) using 2 with n; simp [← h0]
    · convert tendsto_one_div_add_real_nat (1 / x₀.1) using 2 with n
      simp only [ex32A_apply, ex32Orbit_apply]
      have hx0' : x₀.1 ≠ 0 := ne_of_gt hpos; have hd : 1 + (n : ℝ) * x₀.1 ≠ 0 := by positivity
      field_simp; ring

/-- In Remark 3.2's example, $[0, \infty)$ is $(S, T, A)$-orbitally complete at every $x_0$. -/
theorem ex32_isSTAOrbitallyComplete {x₀ : Ex32Space} {x : ℕ → Ex32Space}
    (hx : IsSTAOrbit ex32S ex32T ex32A x₀ x) : IsSTAOrbitallyComplete ex32S ex32T ex32A x₀ x := by
  have : CompleteSpace Ex32Space := isClosed_Ici.completeSpace_coe
  rw [isSTAOrbitallyComplete_iff]; exact ⟨hx, fun _ _ hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- In Remark 3.2's example, $0$ is the unique common fixed point of $S, T, A$. -/
theorem ex32_unique_common_fixed_point :
    ∃! u : Ex32Space, ex32S u = u ∧ ex32T u = u ∧ ex32A u = u := by
  refine ⟨⟨0, le_rfl⟩, ⟨by ext; simp, by ext; simp, rfl⟩, ?_⟩
  rintro ⟨u, hu0⟩ ⟨hSu, _, _⟩; have hu0' : 0 ≤ u := hu0
  have hval : u / (1 + u) = u := congrArg Subtype.val hSu
  have h1 : 1 + u ≠ 0 := by linarith
  have hsq : u * u = 0 := by field_simp at hval; linarith
  ext; exact mul_self_eq_zero.mp hsq

/-- In Remark 3.2's example, there is no $c \in [0, 1)$ such that $S, T, A$ satisfy the linear
rational contraction condition with $\varphi(t) = c t$. -/
theorem ex32_not_linear_contractive :
    ¬ ∃ c ∈ Ico (0 : ℝ) 1, IsRationalPhiContractive (fun t ↦ c * t) ex32S ex32T ex32A := by
  rintro ⟨c, hc, hcontr⟩
  set r : ℝ := (1 - c) / (c + 1)
  have hrpos : 0 < r := div_pos (by linarith [hc.2]) (by linarith [hc.1])
  let x : Ex32Space := ⟨r, le_of_lt hrpos⟩; let y : Ex32Space := ⟨0, le_rfl⟩
  have hle := hcontr.dist_le (show ex32A x ≠ ex32A y from
    fun h ↦ by have : r = 0 := congrArg Subtype.val h; linarith)
  have hdA : dist (ex32A x) (ex32A y) = r := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp [x, y, abs_of_pos hrpos]
  have hdS : dist (ex32S x) (ex32T y) = r / (1 + r) := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp only [ex32T_apply, ex32S_apply, x, y, zero_div,
      sub_zero]; exact abs_of_pos (div_pos hrpos (by linarith))
  have hTy : dist (ex32A y) (ex32T y) = 0 := by rw [Subtype.dist_eq, Real.dist_eq]; simp [y]
  have hdAySx : dist (ex32A y) (ex32S x) = r / (1 + r) := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp only [ex32A_apply, ex32S_apply, x, y, zero_sub,
      abs_neg]; exact abs_of_pos (div_pos hrpos (by linarith))
  have hdAxTy : dist (ex32A x) (ex32T y) = r := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp [x, y, abs_of_pos hrpos]
  rw [rationalContractiveExpr_def, hTy, mul_zero, zero_div, hdA, hdAxTy, hdAySx,
    mul_div_cancel_left₀ _ (ne_of_gt hrpos),
    max_eq_right (div_nonneg (le_of_lt hrpos) (by linarith)),
    max_eq_left (div_le_self (le_of_lt hrpos) (by linarith)), hdS] at hle
  have hcontra : 1 ≤ c * (1 + r) := by
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 1 + r by linarith)
    rw [div_mul_cancel₀ _ (show 1 + r ≠ 0 by linarith)] at hmul; nlinarith
  have hval : c * (1 + r) = 2 * c / (c + 1) := by
    dsimp only [r]; have : c + 1 ≠ 0 := by linarith [hc.1]
    field_simp; ring
  rw [hval, le_div_iff₀ (by linarith [hc.1])] at hcontra; linarith [hc.2]
end Remark32

section Example33

/-- Carrier space $X = (0, 1]$ for Examples 3.3, 3.5, and 3.6. -/
@[nolint defsWithUnderscore] noncomputable abbrev Ex33Space := Set.Ioc (0 : ℝ) 1

/-- Selfmap $A$ on $(0, 1]$ in Example 3.3. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex33A (x : Ex33Space) : Ex33Space :=
  if h : x.1 ≤ 1 / 3 then ⟨1 - 2 * x.1, ⟨by linarith, by have := x.2.1; linarith⟩⟩
  else ⟨1 / 6, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex33A_apply (x : Ex33Space) :
    ex33A x = if h : x.1 ≤ 1 / 3 then ⟨1 - 2 * x.1, ⟨by linarith, by have := x.2.1; linarith⟩⟩
      else ⟨1 / 6, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex33A_val_of_le {x : Ex33Space} (h : x.1 ≤ 1 / 3) : (ex33A x).1 = 1 - 2 * x.1 := by
  rw [ex33A_apply]; split_ifs; rfl
private lemma ex33A_val_of_gt {x : Ex33Space} (h : ¬ x.1 ≤ 1 / 3) : (ex33A x).1 = 1 / 6 := by
  rw [ex33A_apply]; split_ifs; rfl
private lemma ex33A_val_eq_third {x : Ex33Space} (h : (ex33A x).1 = 1 / 3) : x.1 = 1 / 3 := by
  by_cases hle : x.1 ≤ 1 / 3 <;>
    [rw [ex33A_val_of_le hle] at h; rw [ex33A_val_of_gt hle] at h] <;> linarith
private lemma ex33A_fix_eq_third {u : Ex33Space} (h : (ex33A u).1 = u.1) : u.1 = 1 / 3 := by
  by_cases hu : u.1 ≤ 1 / 3 <;>
    [rw [ex33A_val_of_le hu] at h; rw [ex33A_val_of_gt hu] at h] <;> linarith

/-- Selfmap $S$ on $(0, 1]$ in Example 3.3. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex33S (x : Ex33Space) : Ex33Space :=
  if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  else ⟨3 / 8, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex33S_apply (x : Ex33Space) :
    ex33S x = if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
      else ⟨3 / 8, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex33S_val_of_le {x : Ex33Space} (h : x.1 ≤ 1 / 3) : (ex33S x).1 = x.1 := by
  rw [ex33S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
private lemma ex33S_val_of_gt {x : Ex33Space} (h : ¬ x.1 ≤ 1 / 3) :
    (ex33S x).1 = if x.1 < 1 then 1 / 3 else 3 / 8 := by
  rw [ex33S_apply, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]; split_ifs <;> rfl

/-- Selfmap $T$ on $(0, 1]$ in Example 3.3. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex33T (x : Ex33Space) : Ex33Space :=
  if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  else ⟨5 / 12, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex33T_apply (x : Ex33Space) :
    ex33T x = if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
      else ⟨5 / 12, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex33T_val_of_le {x : Ex33Space} (h : x.1 ≤ 1 / 3) : (ex33T x).1 = x.1 := by
  rw [ex33T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
private lemma ex33T_val_of_gt {x : Ex33Space} (h : ¬ x.1 ≤ 1 / 3) :
    (ex33T x).1 = if x.1 < 1 then 1 / 3 else 5 / 12 := by
  rw [ex33T_apply, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]; split_ifs <;> rfl

/-- In Example 3.3, the contractive inequality holds with $\varphi(t) = \frac{1}{2} t$ whenever
$Ax \ne Ay$. -/
theorem ex33_contractive_of_ne (x y : Ex33Space) (hxy : ex33A x ≠ ex33A y) :
    dist (ex33S x) (ex33T y) ≤ (1 / 2) * rationalContractiveExpr ex33S ex33T ex33A x y := by
  refine half_distA_le_contractive _ _ _ x y ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  by_cases hx : x.1 ≤ 1 / 3 <;> by_cases hy : y.1 ≤ 1 / 3
  · rw [ex33S_val_of_le hx, ex33T_val_of_le hy, ex33A_val_of_le hx, ex33A_val_of_le hy,
      show (1 - 2 * x.1) - (1 - 2 * y.1) = -2 * (x.1 - y.1) by ring,
      abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    linarith [abs_nonneg (x.1 - y.1)]
  · rw [ex33S_val_of_le hx, ex33T_val_of_gt hy, ex33A_val_of_le hx, ex33A_val_of_gt hy,
      abs_of_nonneg (show 0 ≤ (1 - 2 * x.1) - 1 / 6 by linarith)]
    split_ifs <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · rw [ex33S_val_of_gt hx, ex33T_val_of_le hy, ex33A_val_of_gt hx, ex33A_val_of_le hy,
      abs_of_nonpos (show 1 / 6 - (1 - 2 * y.1) ≤ 0 by linarith)]
    split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  · exfalso; apply hxy; ext; rw [ex33A_val_of_gt hx, ex33A_val_of_gt hy]

/-- In Example 3.3, the zero-distance clause of `IsRationalPhiContractive` fails at $x = y = 1$. -/
theorem ex33_not_isRationalPhiContractive :
    ¬ IsRationalPhiContractive (fun t ↦ (1 / 2) * t) ex33S ex33T ex33A := by
  rw [isRationalPhiContractive_iff]; rintro ⟨_, h⟩
  let one : Ex33Space := ⟨1, ⟨zero_lt_one, le_rfl⟩⟩
  have h1 := (h one one).2 (dist_self _); rw [Subtype.dist_eq, Real.dist_eq] at h1
  norm_num [one] at h1
private lemma ex33WitnessSeq_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 4) := by positivity
private noncomputable def ex33WitnessSeq (n : ℕ) : Ex33Space :=
  ⟨1 / 3 - 1 / ((n : ℝ) + 4),
    ⟨by have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (4 : ℝ) ≤ (n : ℝ) + 4); linarith,
     by have := ex33WitnessSeq_pos n; linarith⟩⟩
private lemma ex33WitnessSeq_val (n : ℕ) : (ex33WitnessSeq n).1 = 1 / 3 - 1 / ((n : ℝ) + 4) := rfl
private lemma ex33WitnessSeq_lt (n : ℕ) : (ex33WitnessSeq n).1 < 1 / 3 := by
  have := ex33WitnessSeq_pos n; rw [ex33WitnessSeq_val]; linarith
private lemma ex33WitnessSeq_tendsto_self :
    Tendsto ex33WitnessSeq atTop (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
  rw [tendsto_subtype_rng]; simp only [ex33WitnessSeq_val]
  convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (tendsto_one_div_add_real_nat 4) using 1
  congr 1; norm_num
private lemma ex33WitnessSeq_tendsto_A :
    Tendsto (fun n ↦ ex33A (ex33WitnessSeq n)) atTop
      (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
  rw [tendsto_subtype_rng, show (fun n ↦ (ex33A (ex33WitnessSeq n)).1) =
      fun n : ℕ ↦ 1 / 3 + 2 * (1 / ((n : ℝ) + 4)) by
    ext n; rw [ex33A_val_of_le (le_of_lt (ex33WitnessSeq_lt n)), ex33WitnessSeq_val]; ring]
  convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).add
    ((tendsto_one_div_add_real_nat 4).const_mul 2) using 1; congr 1; norm_num
private lemma isCompatible_of_reciprocalContinuous_eq {Y : Type*} [MetricSpace Y] {A F : Y → Y}
    (hrc : IsReciprocalContinuous A F)
    (heq : ∀ {x : ℕ → Y} {t : Y}, Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ F (x n)) atTop (nhds t) → A t = F t) : IsCompatible A F := by
  rw [isCompatible_iff]; intro x t hA hF
  obtain ⟨h1, h2⟩ := (isReciprocalContinuous_iff.mp hrc) x t hA hF
  have hd := h2.dist h1; rwa [heq hA hF, dist_self] at hd
private lemma ex33_properties_of_agree {F : Ex33Space → Ex33Space}
    (hFle : ∀ z : Ex33Space, z.1 ≤ 1 / 3 → F z = z)
    (hFgt : ∀ z : Ex33Space, ¬ (z.1 ≤ 1 / 3) → (1 / 3 : ℝ) ≤ (F z).1)
    (hFA : ∀ z : Ex33Space, z.1 ≤ 1 / 3 → (F (ex33A z)).1 = 1 / 3) :
    IsReciprocalContinuous ex33A F ∧ IsCompatible ex33A F ∧ ¬ IsCompatibleTypeA ex33A F := by
  have hlim : ∀ {x : ℕ → Ex33Space} {t : Ex33Space},
      Tendsto (fun n ↦ ex33A (x n)) atTop (nhds t) → Tendsto (fun n ↦ F (x n)) atTop (nhds t) →
      t.1 = 1 / 3 ∧ (∀ᶠ n in atTop, (x n).1 ≤ 1 / 3) ∧
        Tendsto (fun n ↦ (x n).1) atTop (nhds (1 / 3)) := by
    intro x t hA hF
    have hdist : Tendsto (fun n ↦ dist (ex33A (x n)) (F (x n))) atTop (nhds 0) := by
      simpa using hA.dist hF
    have hev : ∀ᶠ n in atTop, (x n).1 ≤ 1 / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp hdist (1 / 6) (by norm_num)] with n hn
      by_contra hgt; have hge := hFgt (x n) hgt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        ex33A_val_of_gt hgt, abs_of_nonpos (by linarith)] at hn; linarith
    have hx_tend : Tendsto (fun n ↦ (x n).1) atTop (nhds t.1) :=
      ((continuous_subtype_val.tendsto t).comp hF).congr'
        (by filter_upwards [hev] with n hn; dsimp only [Function.comp_apply]; rw [hFle (x n) hn])
    have hAx_tend : Tendsto (fun n ↦ 1 - 2 * (x n).1) atTop (nhds t.1) :=
      ((continuous_subtype_val.tendsto t).comp hA).congr'
        (by filter_upwards [hev] with n hn
            dsimp only [Function.comp_apply]; rw [ex33A_val_of_le hn])
    have ht_eq : 1 - 2 * t.1 = t.1 :=
      (tendsto_nhds_unique hAx_tend
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx_tend.const_mul 2))).symm
    have ht_val : t.1 = 1 / 3 := by linarith
    exact ⟨ht_val, hev, ht_val ▸ hx_tend⟩
  have hrc : IsReciprocalContinuous ex33A F := by
    rw [isReciprocalContinuous_iff]; intro x t hA hF; obtain ⟨ht, hev, hx⟩ := hlim hA hF
    refine ⟨?_, ?_⟩
    · rw [tendsto_subtype_rng, ex33A_val_of_le (by linarith), ht]
      refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.const_mul 2)).congr' ?_
      filter_upwards [hev] with n hn; rw [hFle (x n) hn, ex33A_val_of_le hn]
    · rw [tendsto_subtype_rng, hFle t (by linarith), ht]
      exact tendsto_const_nhds.congr' (by filter_upwards [hev] with n hn; exact (hFA (x n) hn).symm)
  refine ⟨hrc, isCompatible_of_reciprocalContinuous_eq hrc fun hA hF ↦ ?_, ?_⟩
  · obtain ⟨ht, _, _⟩ := hlim hA hF
    ext; rw [ex33A_val_of_le (by linarith), hFle _ (by linarith)]; linarith
  · rw [isCompatibleTypeA_iff]; intro h
    have hle : ∀ n, (ex33WitnessSeq n).1 ≤ 1 / 3 := fun n ↦ le_of_lt (ex33WitnessSeq_lt n)
    have hF : Tendsto (fun n ↦ F (ex33WitnessSeq n)) atTop
        (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
      convert ex33WitnessSeq_tendsto_self using 2 with n; exact hFle _ (hle n)
    obtain ⟨_, h2⟩ := h ex33WitnessSeq _ ex33WitnessSeq_tendsto_A hF
    have hconst : (fun n ↦ dist (F (ex33A (ex33WitnessSeq n))) (ex33A (ex33A (ex33WitnessSeq n)))) =
        fun _ ↦ 1 / 6 := by
      ext n
      have hgt : ¬ ((ex33A (ex33WitnessSeq n)).1 ≤ 1 / 3) := by
        have := ex33WitnessSeq_pos n; rw [ex33A_val_of_le (hle n), ex33WitnessSeq_val]; linarith
      rw [Subtype.dist_eq, Real.dist_eq, hFA _ (hle n), ex33A_val_of_gt hgt]; norm_num
    rw [hconst] at h2
    have : (1 / 6 : ℝ) = 0 := (tendsto_nhds_unique h2 (tendsto_const_nhds (x := (1 / 6 : ℝ)))).symm
    norm_num at this
private lemma ex33_props_of_gt_eq {F : Ex33Space → Ex33Space}
    (hFle : ∀ z : Ex33Space, z.1 ≤ 1 / 3 → F z = z)
    (hFgt : ∀ z : Ex33Space, ¬ (z.1 ≤ 1 / 3) →
      (F z).1 = if z.1 < 1 then 1 / 3 else (F ⟨1, ⟨zero_lt_one, le_rfl⟩⟩).1)
    (h1 : 1 / 3 ≤ (F ⟨1, ⟨zero_lt_one, le_rfl⟩⟩).1) :
    IsReciprocalContinuous ex33A F ∧ IsCompatible ex33A F ∧ ¬ IsCompatibleTypeA ex33A F := by
  refine ex33_properties_of_agree hFle
    (fun z hz ↦ by rw [hFgt z hz]; split_ifs <;> linarith) (fun z hz ↦ ?_)
  have hge : 1 / 3 ≤ (ex33A z).1 := by rw [ex33A_val_of_le hz]; linarith
  have hlt1 : (ex33A z).1 < 1 := by rw [ex33A_val_of_le hz]; have := z.2.1; linarith
  by_cases heq : (ex33A z).1 ≤ 1 / 3
  · rw [hFle _ heq]; exact le_antisymm heq hge
  · rw [hFgt _ heq, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt1).elim)]
private lemma ex33S_props :
    IsReciprocalContinuous ex33A ex33S ∧ IsCompatible ex33A ex33S ∧
      ¬ IsCompatibleTypeA ex33A ex33S :=
  ex33_props_of_gt_eq (fun z hz ↦ by ext; exact ex33S_val_of_le hz)
    (fun z hz ↦ by rw [ex33S_val_of_gt hz]; split_ifs <;> norm_num) (by norm_num)
private lemma ex33T_props :
    IsReciprocalContinuous ex33A ex33T ∧ IsCompatible ex33A ex33T ∧
      ¬ IsCompatibleTypeA ex33A ex33T :=
  ex33_props_of_gt_eq (fun z hz ↦ by ext; exact ex33T_val_of_le hz)
    (fun z hz ↦ by rw [ex33T_val_of_gt hz]; split_ifs <;> norm_num) (by norm_num)

/-- In Example 3.3, $(A, S)$ is reciprocal continuous. -/
theorem ex33_reciprocalContinuous_AS : IsReciprocalContinuous ex33A ex33S := ex33S_props.1
/-- In Example 3.3, $(A, T)$ is reciprocal continuous. -/
theorem ex33_reciprocalContinuous_AT : IsReciprocalContinuous ex33A ex33T := ex33T_props.1
/-- In Example 3.3, $(A, S)$ is compatible. -/
theorem ex33_compatible_AS : IsCompatible ex33A ex33S := ex33S_props.2.1
/-- In Example 3.3, $(A, T)$ is compatible. -/
theorem ex33_compatible_AT : IsCompatible ex33A ex33T := ex33T_props.2.1
/-- In Example 3.3, $(A, S)$ is not compatible of type $(A)$. -/
theorem ex33_not_compatibleTypeA_AS : ¬ IsCompatibleTypeA ex33A ex33S := ex33S_props.2.2
/-- In Example 3.3, $(A, T)$ is not compatible of type $(A)$. -/
theorem ex33_not_compatibleTypeA_AT : ¬ IsCompatibleTypeA ex33A ex33T := ex33T_props.2.2
private lemma ex33_type_isSTAOrbitallyComplete {S T : Ex33Space → Ex33Space}
    (hSle : ∀ z : Ex33Space, z.1 ≤ 1 / 3 → S z = z)
    (hTle : ∀ z : Ex33Space, z.1 ≤ 1 / 3 → T z = z)
    (hSgt : ∀ z : Ex33Space, ¬ z.1 ≤ 1 / 3 → (S z).1 = if z.1 < 1 then 1 / 3 else 3 / 8)
    (hTgt : ∀ z : Ex33Space, ¬ z.1 ≤ 1 / 3 →
      (T z).1 = if z.1 < 1 then 1 / 3 else (T ⟨1, ⟨zero_lt_one, le_rfl⟩⟩).1)
    (hT1 : (T ⟨1, ⟨zero_lt_one, le_rfl⟩⟩).1 ∈ Ioo (1 / 3 : ℝ) (1 / 2))
    {x₀ : Ex33Space} {x : ℕ → Ex33Space} (hx : IsSTAOrbit S T ex33A x₀ x) :
    IsSTAOrbitallyComplete S T ex33A x₀ x := by
  let third : Ex33Space := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  have hstep1 : ex33A (x 1) = third ∨ (x₀.1 = 1 / 6 ∧ ex33A (x 1) = x₀) := by
    have h0 := congrArg Subtype.val (hx.apply_two_mul_add_one 0)
    simp only [mul_zero, zero_add, (isSTAOrbit_iff.mp hx).1] at h0
    by_cases hx0 : x₀.1 ≤ 1 / 3
    · rw [hSle x₀ hx0] at h0
      by_cases hx1 : (x 1).1 ≤ 1 / 3
      · rw [ex33A_val_of_le hx1] at h0; left; ext; rw [ex33A_val_of_le hx1]; simp [third]; linarith
      · rw [ex33A_val_of_gt hx1] at h0
        right; exact ⟨h0.symm, by ext; rw [ex33A_val_of_gt hx1]; exact h0⟩
    · rw [hSgt x₀ hx0] at h0
      by_cases hx01 : x₀.1 < 1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hx01).elim)] at h0; left; ext; exact h0
      · rw [ite_eq_right_iff.mpr (fun hy ↦ (hx01 hy).elim)] at h0; exfalso
        by_cases hx1 : (x 1).1 ≤ 1 / 3
        · rw [ex33A_val_of_le hx1] at h0
          have h2 := congrArg Subtype.val (hx.apply_two_mul_add_two 0)
          simp only [mul_zero, zero_add, hTle (x 1) hx1] at h2
          by_cases hx2 : (x 2).1 ≤ 1 / 3 <;>
            [rw [ex33A_val_of_le hx2] at h2; rw [ex33A_val_of_gt hx2] at h2] <;> linarith
        · rw [ex33A_val_of_gt hx1] at h0; norm_num at h0
  refine isSTAOrbitallyComplete_of_step_fix hx third
    (hSle third (by norm_num)) (hTle third (by norm_num))
    (fun z hz ↦ by ext; exact ex33A_val_eq_third (congrArg Subtype.val hz)) ?_
  have h2eq := congrArg Subtype.val (hx.apply_two_mul_add_two 0)
  simp only [mul_zero, zero_add] at h2eq
  rcases hstep1 with h1 | ⟨_, h1⟩
  · ext; rw [h2eq, hTle (x 1) (by linarith [ex33A_val_eq_third (congrArg Subtype.val h1)])]
    exact ex33A_val_eq_third (congrArg Subtype.val h1)
  · have h1v := congrArg Subtype.val h1
    have hx1gt : ¬ ((x 1).1 ≤ 1 / 3) := fun hle ↦ by rw [ex33A_val_of_le hle] at h1v; linarith
    have hx1lt1 : (x 1).1 < 1 := by
      by_contra hge
      rw [hTgt (x 1) hx1gt, ite_eq_right_iff.mpr (fun hy ↦ (hge hy).elim)] at h2eq
      obtain ⟨hT1lo, hT1hi⟩ := hT1
      by_cases hx2 : (x 2).1 ≤ 1 / 3
      · rw [ex33A_val_of_le hx2] at h2eq
        have h3 := congrArg Subtype.val (hx.apply_two_mul_add_one 1)
        rw [show 2 * 1 + 1 = 3 by omega, show 2 * 1 = 2 by omega, hSle (x 2) hx2] at h3
        by_cases hx3 : (x 3).1 ≤ 1 / 3 <;>
          [rw [ex33A_val_of_le hx3] at h3; rw [ex33A_val_of_gt hx3] at h3] <;> linarith
      · rw [ex33A_val_of_gt hx2] at h2eq; linarith
    ext; rw [h2eq, hTgt (x 1) hx1gt, ite_eq_left_iff.mpr (fun hn ↦ (hn hx1lt1).elim)]

/-- In Example 3.3, $(0, 1]$ is $(S, T, A)$-orbitally complete at every $x_0 \in (0, 1]$. -/
theorem ex33_isSTAOrbitallyComplete {x₀ : Ex33Space} {x : ℕ → Ex33Space}
    (hx : IsSTAOrbit ex33S ex33T ex33A x₀ x) : IsSTAOrbitallyComplete ex33S ex33T ex33A x₀ x :=
  ex33_type_isSTAOrbitallyComplete (fun z hz ↦ by ext; exact ex33S_val_of_le hz)
    (fun z hz ↦ by ext; exact ex33T_val_of_le hz) (fun _ hz ↦ ex33S_val_of_gt hz)
    (fun _ hz ↦ by rw [ex33T_val_of_gt hz]; split_ifs <;> norm_num) ⟨by norm_num, by norm_num⟩ hx

/-- In Example 3.3, $1/3$ is the unique common fixed point of $S, T, A$. -/
theorem ex33_unique_common_fixed_point :
    ∃! u : Ex33Space, ex33S u = u ∧ ex33T u = u ∧ ex33A u = u := by
  let third : Ex33Space := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨third, ⟨by ext; simp [third], by ext; simp [third], by ext; simp [third]; norm_num⟩, ?_⟩
  rintro u ⟨_, _, hAu⟩; ext; exact ex33A_fix_eq_third (congrArg Subtype.val hAu)
end Example33

section Example34

/-- Carrier space $X = (0, 2]$ for Example 3.4. -/
@[nolint defsWithUnderscore] abbrev Ex34Space := Set.Ioc (0 : ℝ) 2

/-- Selfmap $A$ on $(0, 2]$ in Example 3.4. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex34A (x : Ex34Space) : Ex34Space :=
  if h : 1 / 2 < x.1 ∧ x.1 ≤ 1 then ⟨2 * x.1 - 1, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  else ⟨2, ⟨by norm_num, le_rfl⟩⟩
@[simp] lemma ex34A_apply (x : Ex34Space) :
    ex34A x = if h : 1 / 2 < x.1 ∧ x.1 ≤ 1 then
        ⟨2 * x.1 - 1, ⟨by linarith [h.1], by linarith [h.2]⟩⟩ else ⟨2, ⟨by norm_num, le_rfl⟩⟩ := rfl
private lemma ex34A_val_of_mem {x : Ex34Space} (h : 1 / 2 < x.1 ∧ x.1 ≤ 1) :
    (ex34A x).1 = 2 * x.1 - 1 := by rw [ex34A_apply]; split_ifs; rfl
private lemma ex34A_val_of_not_mem {x : Ex34Space} (h : ¬ (1 / 2 < x.1 ∧ x.1 ≤ 1)) :
    (ex34A x).1 = 2 := by rw [ex34A_apply]; split_ifs; rfl

/-- Selfmap $S$ on $(0, 2]$ in Example 3.4. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex34S (x : Ex34Space) : Ex34Space :=
  if 1 / 2 < x.1 ∧ x.1 ≤ 1 then x else ⟨3 / 2, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex34S_apply (x : Ex34Space) :
    ex34S x = if 1 / 2 < x.1 ∧ x.1 ≤ 1 then x else ⟨3 / 2, ⟨by norm_num, by norm_num⟩⟩ := rfl

/-- Selfmap $T$ on $(0, 2]$ in Example 3.4. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex34T (x : Ex34Space) : Ex34Space :=
  if 1 / 2 < x.1 ∧ x.1 ≤ 1 then x else ⟨5 / 4, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex34T_apply (x : Ex34Space) :
    ex34T x = if 1 / 2 < x.1 ∧ x.1 ≤ 1 then x else ⟨5 / 4, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex34_orbit_bounds {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) (n : ℕ) :
    1 - (1 - x₀.1) / (2 : ℝ) ^ n ∈ Ioo (1 / 2 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hdiv : (1 - x₀.1) / (2 : ℝ) ^ n ≤ 1 - x₀.1 :=
      div_le_self (by linarith [hx₀.2]) (one_le_pow₀ (by norm_num))
    linarith [hx₀.1, hdiv]
  · have hpos : 0 < (1 - x₀.1) / (2 : ℝ) ^ n := div_pos (by linarith [hx₀.2]) (by positivity)
    linarith [hpos]

/-- Explicit orbit sequence $x_n = 1 - (1 - x_0) / 2^n$ for $x_0 \in (1/2, 1)$ in Example 3.4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex34Orbit (x₀ : Ex34Space) (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) (n : ℕ) :
    Ex34Space :=
  ⟨1 - (1 - x₀.1) / (2 : ℝ) ^ n,
    ⟨by linarith [(ex34_orbit_bounds hx₀ n).1], by linarith [(ex34_orbit_bounds hx₀ n).2]⟩⟩
@[simp] lemma ex34Orbit_apply (x₀ : Ex34Space) (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) (n : ℕ) :
    ex34Orbit x₀ hx₀ n = ⟨1 - (1 - x₀.1) / (2 : ℝ) ^ n,
      ⟨by linarith [(ex34_orbit_bounds hx₀ n).1], by linarith [(ex34_orbit_bounds hx₀ n).2]⟩⟩ := rfl

/-- In Example 3.4, the contractive inequality holds with $\varphi(t) = \frac{1}{2} t$ whenever
$Ax \ne Ay$. -/
theorem ex34_contractive_of_ne (x y : Ex34Space) (hxy : ex34A x ≠ ex34A y) :
    dist (ex34S x) (ex34T y) ≤ (1 / 2) * rationalContractiveExpr ex34S ex34T ex34A x y := by
  refine half_distA_le_contractive _ _ _ x y ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  by_cases hx : 1 / 2 < x.1 ∧ x.1 ≤ 1 <;> by_cases hy : 1 / 2 < y.1 ∧ y.1 ≤ 1
  · rw [ex34S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hx).elim),
      ex34T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hy).elim),
      ex34A_val_of_mem hx, ex34A_val_of_mem hy,
      show (2 * x.1 - 1) - (2 * y.1 - 1) = 2 * (x.1 - y.1) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x.1 - y.1)]
  · rw [ex34S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hx).elim),
      ex34T_apply, ite_eq_right_iff.mpr (fun hy' ↦ (hy hy').elim),
      ex34A_val_of_mem hx, ex34A_val_of_not_mem hy,
      abs_of_nonpos (show x.1 - 5 / 4 ≤ 0 by linarith [hx.2]),
      abs_of_nonpos (show 2 * x.1 - 1 - 2 ≤ 0 by linarith [hx.2])]; linarith
  · rw [ex34S_apply, ite_eq_right_iff.mpr (fun hy' ↦ (hx hy').elim),
      ex34T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hy).elim),
      ex34A_val_of_not_mem hx, ex34A_val_of_mem hy,
      abs_of_nonneg (show 0 ≤ 3 / 2 - y.1 by linarith [hy.2]),
      abs_of_nonneg (show 0 ≤ 2 - (2 * y.1 - 1) by linarith [hy.2])]; linarith
  · exfalso; apply hxy; ext; rw [ex34A_val_of_not_mem hx, ex34A_val_of_not_mem hy]

/-- In Example 3.4, the zero-distance clause of `IsRationalPhiContractive` fails at $x = y = 2$. -/
theorem ex34_not_isRationalPhiContractive :
    ¬ IsRationalPhiContractive (fun t ↦ (1 / 2) * t) ex34S ex34T ex34A := by
  rw [isRationalPhiContractive_iff]; rintro ⟨_, h⟩
  let two : Ex34Space := ⟨2, ⟨by norm_num, le_rfl⟩⟩
  have h1 := (h two two).2 (dist_self _); rw [Subtype.dist_eq, Real.dist_eq] at h1
  norm_num [two] at h1
private lemma ex34_properties_of_agree {F : Ex34Space → Ex34Space}
    (hFin : ∀ z : Ex34Space, 1 / 2 < z.1 ∧ z.1 ≤ 1 → F z = z)
    (hFout : ∀ z : Ex34Space, ¬ (1 / 2 < z.1 ∧ z.1 ≤ 1) → (F z).1 ≤ 3 / 2) :
    IsReciprocalContinuous ex34A F ∧ IsCompatible ex34A F ∧ IsCompatibleTypeA ex34A F := by
  have hmem : ∀ {z : Ex34Space}, 3 / 4 < z.1 ∧ z.1 ≤ 1 →
      (1 / 2 < z.1 ∧ z.1 ≤ 1) ∧ (1 / 2 < (ex34A z).1 ∧ (ex34A z).1 ≤ 1) := by
    intro z hz; refine ⟨⟨by linarith [hz.1], hz.2⟩, ?_⟩
    rw [ex34A_val_of_mem ⟨by linarith [hz.1], hz.2⟩]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hlim : ∀ {x : ℕ → Ex34Space} {t : Ex34Space},
      Tendsto (fun n ↦ ex34A (x n)) atTop (nhds t) → Tendsto (fun n ↦ F (x n)) atTop (nhds t) →
      t.1 = 1 ∧ (∀ᶠ n in atTop, 3 / 4 < (x n).1 ∧ (x n).1 ≤ 1) ∧
        Tendsto (fun n ↦ (x n).1) atTop (nhds 1) := by
    intro x t hA hF
    have hdist : Tendsto (fun n ↦ dist (ex34A (x n)) (F (x n))) atTop (nhds 0) := by
      simpa using hA.dist hF
    have hev : ∀ᶠ n in atTop, 1 / 2 < (x n).1 ∧ (x n).1 ≤ 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hdist (1 / 2) (by norm_num)] with n hn
      by_contra hnot; have hle := hFout (x n) hnot
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        ex34A_val_of_not_mem hnot, abs_of_nonneg (by linarith)] at hn; linarith
    have hx_tend : Tendsto (fun n ↦ (x n).1) atTop (nhds t.1) :=
      ((continuous_subtype_val.tendsto t).comp hF).congr'
        (by filter_upwards [hev] with n hn; dsimp only [Function.comp_apply]; rw [hFin (x n) hn])
    have hAx_tend : Tendsto (fun n ↦ 2 * (x n).1 - 1) atTop (nhds t.1) :=
      ((continuous_subtype_val.tendsto t).comp hA).congr'
        (by filter_upwards [hev] with n hn
            dsimp only [Function.comp_apply]; rw [ex34A_val_of_mem hn])
    have ht_eq : 2 * t.1 - 1 = t.1 :=
      (tendsto_nhds_unique hAx_tend
        ((hx_tend.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ))))).symm
    have ht_val : t.1 = 1 := by linarith
    have hx1 : Tendsto (fun n ↦ (x n).1) atTop (nhds 1) := ht_val ▸ hx_tend
    refine ⟨ht_val, ?_, hx1⟩
    filter_upwards [hev, hx1.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))]
      with n hn1 hn2; exact ⟨hn2, hn1.2⟩
  have hsub_of : ∀ {x : ℕ → Ex34Space}, Tendsto (fun n ↦ (x n).1) atTop (nhds 1) →
      Tendsto (fun n ↦ 2 * (x n).1 - 1) atTop (nhds 1) := by
    intro _ hx
    convert (hx.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ))) using 1; congr 1; norm_num
  have hrc : IsReciprocalContinuous ex34A F := by
    rw [isReciprocalContinuous_iff]; intro x t hA hF; obtain ⟨ht, hev, hx⟩ := hlim hA hF
    refine ⟨?_, ?_⟩
    · rw [tendsto_subtype_rng, ex34A_val_of_mem ⟨by linarith, by linarith⟩, ht]
      convert (hsub_of hx).congr' ?_ using 2; · norm_num
      filter_upwards [hev] with n hn; rw [hFin (x n) (hmem hn).1, ex34A_val_of_mem (hmem hn).1]
    · rw [tendsto_subtype_rng, hFin t ⟨by linarith, by linarith⟩, ht]
      refine (hsub_of hx).congr' ?_; filter_upwards [hev] with n hn
      rw [hFin (ex34A (x n)) (hmem hn).2, ex34A_val_of_mem (hmem hn).1]
  have hcomp : IsCompatible ex34A F :=
    isCompatible_of_reciprocalContinuous_eq hrc fun hA hF ↦ by
      obtain ⟨ht, _, _⟩ := hlim hA hF
      ext; rw [ex34A_val_of_mem ⟨by linarith, by linarith⟩, hFin _ ⟨by linarith, by linarith⟩]
      linarith
  have htypeA : IsCompatibleTypeA ex34A F := by
    rw [isCompatibleTypeA_iff]; intro x t hA hF; obtain ⟨_, hev, hx⟩ := hlim hA hF
    have hFA : Tendsto (fun n ↦ (F (ex34A (x n))).1) atTop (nhds 1) := by
      refine (hsub_of hx).congr' ?_; filter_upwards [hev] with n hn
      rw [hFin (ex34A (x n)) (hmem hn).2, ex34A_val_of_mem (hmem hn).1]
    have hFF : Tendsto (fun n ↦ (F (F (x n))).1) atTop (nhds 1) := hx.congr'
      (by filter_upwards [hev] with n hn; rw [hFin (x n) (hmem hn).1, hFin (x n) (hmem hn).1])
    have hAA : Tendsto (fun n ↦ (ex34A (ex34A (x n))).1) atTop (nhds 1) := by
      have h2 : Tendsto (fun n ↦ 2 * (2 * (x n).1 - 1) - 1) atTop (nhds 1) := by
        convert ((hsub_of hx).const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ))) using 1
        congr 1; norm_num
      refine h2.congr' ?_; filter_upwards [hev] with n hn
      rw [ex34A_val_of_mem (hmem hn).2, ex34A_val_of_mem (hmem hn).1]
    exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using (hFA.sub hFF).abs,
           by simpa [Subtype.dist_eq, Real.dist_eq] using (hFA.sub hAA).abs⟩
  exact ⟨hrc, hcomp, htypeA⟩
private lemma ex34S_props :
    IsReciprocalContinuous ex34A ex34S ∧ IsCompatible ex34A ex34S ∧ IsCompatibleTypeA ex34A ex34S :=
  ex34_properties_of_agree
    (fun z hz ↦ by rw [ex34S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hz).elim)])
    (fun z hz ↦ by rw [ex34S_apply, ite_eq_right_iff.mpr (fun hy ↦ (hz hy).elim)])
private lemma ex34T_props :
    IsReciprocalContinuous ex34A ex34T ∧ IsCompatible ex34A ex34T ∧ IsCompatibleTypeA ex34A ex34T :=
  ex34_properties_of_agree
    (fun z hz ↦ by rw [ex34T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hz).elim)])
    (fun z hz ↦ by rw [ex34T_apply, ite_eq_right_iff.mpr (fun hy ↦ (hz hy).elim)]; norm_num)

/-- In Example 3.4, $(A, S)$ is reciprocal continuous. -/
theorem ex34_reciprocalContinuous_AS : IsReciprocalContinuous ex34A ex34S := ex34S_props.1
/-- In Example 3.4, $(A, T)$ is reciprocal continuous. -/
theorem ex34_reciprocalContinuous_AT : IsReciprocalContinuous ex34A ex34T := ex34T_props.1
/-- In Example 3.4, $(A, S)$ is compatible. -/
theorem ex34_compatible_AS : IsCompatible ex34A ex34S := ex34S_props.2.1
/-- In Example 3.4, $(A, T)$ is compatible. -/
theorem ex34_compatible_AT : IsCompatible ex34A ex34T := ex34T_props.2.1
/-- In Example 3.4, $(A, S)$ is compatible of type $(A)$. -/
theorem ex34_compatibleTypeA_AS : IsCompatibleTypeA ex34A ex34S := ex34S_props.2.2
/-- In Example 3.4, $(A, T)$ is compatible of type $(A)$. -/
theorem ex34_compatibleTypeA_AT : IsCompatibleTypeA ex34A ex34T := ex34T_props.2.2
private lemma ex34Orbit_mem_Ioo {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) (n : ℕ) :
    (ex34Orbit x₀ hx₀ n).1 ∈ Ioo (1 / 2 : ℝ) 1 := ex34_orbit_bounds hx₀ n
private lemma ex34A_orbit_succ {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) (n : ℕ) :
    ex34A (ex34Orbit x₀ hx₀ (n + 1)) = ex34Orbit x₀ hx₀ n := by
  have hm := ex34Orbit_mem_Ioo hx₀ (n + 1)
  ext; rw [ex34A_val_of_mem ⟨hm.1, le_of_lt hm.2⟩]; simp only [ex34Orbit_apply, pow_succ]; ring

/-- For $x_0 \in (1/2, 1)$, `ex34Orbit` is an $(S, T, A)$-orbit starting at $x_0$. -/
theorem ex34_isSTAOrbit {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) :
    IsSTAOrbit ex34S ex34T ex34A x₀ (ex34Orbit x₀ hx₀) := by
  rw [isSTAOrbit_iff]; refine ⟨by ext; simp, fun n ↦ ?_⟩
  have hm := ex34Orbit_mem_Ioo hx₀ n
  have hm' : 1 / 2 < (ex34Orbit x₀ hx₀ n).1 ∧ (ex34Orbit x₀ hx₀ n).1 ≤ 1 := ⟨hm.1, le_of_lt hm.2⟩
  rw [ex34A_orbit_succ]; split_ifs
  · rw [ex34S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hm').elim)]
  · rw [ex34T_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hm').elim)]

/-- For $x_0 \in (1/2, 1)$, the common fixed point $1$ is not in $\mathcal{O}_{STA}(x_0)$. -/
theorem ex34_one_not_mem_orbitSet {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) :
    (⟨1, ⟨zero_lt_one, by norm_num⟩⟩ : Ex34Space) ∉ staOrbitSet ex34A (ex34Orbit x₀ hx₀) := by
  rw [mem_staOrbitSet]; rintro ⟨n, hn⟩; rw [ex34A_orbit_succ] at hn
  have hlt := (ex34Orbit_mem_Ioo hx₀ n).2; rw [hn] at hlt; norm_num at hlt

/-- For $x_0 \in (1/2, 1)$, $1 \in \overline{\mathcal{O}_{STA}(x_0)}$. -/
theorem ex34_one_mem_closure_orbitSet {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) :
    (⟨1, ⟨zero_lt_one, by norm_num⟩⟩ : Ex34Space) ∈
      closure (staOrbitSet ex34A (ex34Orbit x₀ hx₀)) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1); rw [one_div] at hn
  refine ⟨ex34A (ex34Orbit x₀ hx₀ (n + 1)), apply_mem_staOrbitSet _ _ n, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, ex34A_orbit_succ]; simp only [ex34Orbit_apply]
  have hpos : 0 < (1 - x₀.1) / (2 : ℝ) ^ n := div_pos (by linarith [hx₀.2]) (by positivity)
  rw [show 1 - (1 - (1 - x₀.1) / (2 : ℝ) ^ n) = (1 - x₀.1) / (2 : ℝ) ^ n by ring,
    abs_of_pos hpos, div_eq_mul_inv, ← inv_pow]
  have hle1 : 1 - x₀.1 ≤ 1 := by linarith [x₀.2.1]
  exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_lt (by rwa [one_mul])

/-- For $x_0 \in (1/2, 1)$, $(0, 2]$ is $(S, T, A)$-orbitally complete along `ex34Orbit`. -/
theorem ex34_isSTAOrbitallyComplete {x₀ : Ex34Space} (hx₀ : x₀.1 ∈ Ioo (1 / 2 : ℝ) 1) :
    IsSTAOrbitallyComplete ex34S ex34T ex34A x₀ (ex34Orbit x₀ hx₀) := by
  rw [isSTAOrbitallyComplete_iff]; refine ⟨ex34_isSTAOrbit hx₀, fun c hc hcauchy ↦ ?_⟩
  have hsub : ∀ n, (c n).1 ∈ Icc (1 / 2 : ℝ) 2 := fun n ↦ by
    obtain ⟨k, hk⟩ := mem_staOrbitSet.mp (hc n); rw [← hk, ex34A_orbit_succ]
    have hm := ex34Orbit_mem_Ioo hx₀ k
    exact ⟨le_of_lt hm.1, le_trans (le_of_lt hm.2) (by norm_num)⟩
  let c' : ℕ → Icc (1 / 2 : ℝ) 2 := fun n ↦ ⟨(c n).1, hsub n⟩
  have hcauchy' : CauchySeq c' := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    exact fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  have : CompleteSpace (Icc (1 / 2 : ℝ) 2) := isClosed_Icc.completeSpace_coe
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy'
  refine ⟨⟨u.1, ⟨by linarith [u.2.1], u.2.2⟩⟩, ?_⟩
  rw [tendsto_subtype_rng]; exact (continuous_subtype_val.tendsto u).comp hu

/-- In Example 3.4, $1$ is the unique common fixed point of $S, T, A$. -/
theorem ex34_unique_common_fixed_point :
    ∃! u : Ex34Space, ex34S u = u ∧ ex34T u = u ∧ ex34A u = u := by
  let one : Ex34Space := ⟨1, ⟨zero_lt_one, by norm_num⟩⟩
  refine ⟨one, ⟨by ext; simp [one]; norm_num, by ext; simp [one]; norm_num,
    by ext; simp [one]; norm_num⟩, ?_⟩
  rintro u ⟨hSu, _, hAu⟩; have hval := congrArg Subtype.val hAu
  by_cases hu : 1 / 2 < u.1 ∧ u.1 ≤ 1
  · rw [ex34A_val_of_mem hu] at hval; ext; simp [one]; linarith
  · rw [ex34A_val_of_not_mem hu] at hval
    have hSval := congrArg Subtype.val hSu
    rw [ex34S_apply, ite_eq_right_iff.mpr (fun hy ↦ (hu hy).elim)] at hSval; linarith
end Example34

section Example35

/-- Selfmap $A$ on $(0, 1]$ in Example 3.5 (identical to Example 3.3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex35A (x : Ex33Space) : Ex33Space := ex33A x
@[simp] lemma ex35A_apply (x : Ex33Space) : ex35A x = ex33A x := rfl
private lemma ex35_inv_pos (n : ℕ) : 0 < 1 / (24 * ((n : ℝ) + 1)) := by positivity
private lemma ex35_inv_le (n : ℕ) : 1 / (24 * ((n : ℝ) + 1)) ≤ 1 / 24 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Sequence of selfmaps $S_n$ on $(0, 1]$ ($n \in \mathbb{N}$ indexing $n + 1 \ge 1$). -/
@[expose, nolint defsWithUnderscore] noncomputable def ex35S (n : ℕ) (x : Ex33Space) : Ex33Space :=
  if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  else ⟨5 / 12 - 1 / (24 * ((n : ℝ) + 1)),
    ⟨by have := ex35_inv_le n; linarith, by have := ex35_inv_pos n; linarith⟩⟩
@[simp] lemma ex35S_apply (n : ℕ) (x : Ex33Space) :
    ex35S n x = if x.1 ≤ 1 / 3 then x else if x.1 < 1 then ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
      else ⟨5 / 12 - 1 / (24 * ((n : ℝ) + 1)),
        ⟨by have := ex35_inv_le n; linarith, by have := ex35_inv_pos n; linarith⟩⟩ := rfl
private lemma ex35S_val_of_le (n : ℕ) {x : Ex33Space} (h : x.1 ≤ 1 / 3) : (ex35S n x).1 = x.1 := by
  rw [ex35S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
private lemma ex35S_val_of_gt (n : ℕ) {x : Ex33Space} (h : ¬ x.1 ≤ 1 / 3) :
    (ex35S n x).1 = if x.1 < 1 then 1 / 3 else 5 / 12 - 1 / (24 * ((n : ℝ) + 1)) := by
  rw [ex35S_apply, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]; split_ifs <;> rfl
private lemma ex35S_zero_eq_ex33S : ex35S 0 = ex33S := by
  ext x; simp only [ex35S_apply, ex33S_apply]; split_ifs <;> norm_num

/-- In Example 3.5, for every $j \in \mathbb{N}$, $(S_0, S_j)$ satisfies the rational contractive
inequality with $\varphi(t) = \frac{1}{2} t$ whenever $Ax \ne Ay$. -/
theorem ex35_contractive_of_ne (j : ℕ) (x y : Ex33Space) (hxy : ex35A x ≠ ex35A y) :
    dist (ex35S 0 x) (ex35S j y) ≤
      (1 / 2) * rationalContractiveExpr (ex35S 0) (ex35S j) ex35A x y := by
  refine half_distA_le_contractive _ _ _ x y ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ex35A_apply, ex35A_apply]
  have hpos := ex35_inv_pos j; have hle24 := ex35_inv_le j
  by_cases hx : x.1 ≤ 1 / 3 <;> by_cases hy : y.1 ≤ 1 / 3
  · rw [ex35S_val_of_le 0 hx, ex35S_val_of_le j hy, ex33A_val_of_le hx, ex33A_val_of_le hy,
      show (1 - 2 * x.1) - (1 - 2 * y.1) = -2 * (x.1 - y.1) by ring,
      abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    linarith [abs_nonneg (x.1 - y.1)]
  · rw [ex35S_val_of_le 0 hx, ex35S_val_of_gt j hy, ex33A_val_of_le hx, ex33A_val_of_gt hy,
      abs_of_nonneg (show 0 ≤ (1 - 2 * x.1) - 1 / 6 by linarith)]
    split_ifs <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · rw [ex35S_val_of_gt 0 hx, ex35S_val_of_le j hy, ex33A_val_of_gt hx, ex33A_val_of_le hy,
      abs_of_nonpos (show 1 / 6 - (1 - 2 * y.1) ≤ 0 by linarith)]
    split_ifs
    · rw [abs_of_nonneg (show 0 ≤ 1 / 3 - y.1 by linarith)]; linarith
    · rw [abs_of_nonneg (show 0 ≤ 5 / 12 - 1 / (24 * ((0 : ℕ) + 1)) - y.1 by norm_num; linarith)]
      norm_num; linarith
  · exfalso; apply hxy; ext; rw [ex35A_apply, ex35A_apply, ex33A_val_of_gt hx, ex33A_val_of_gt hy]

/-- In Example 3.5, the zero-distance clause of `IsRationalPhiContractive` fails for every $j$. -/
theorem ex35_not_isRationalPhiContractive (j : ℕ) :
    ¬ IsRationalPhiContractive (fun t ↦ (1 / 2) * t) (ex35S 0) (ex35S j) ex35A := by
  rw [isRationalPhiContractive_iff]; rintro ⟨_, h⟩
  let half : Ex33Space := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let one : Ex33Space := ⟨1, ⟨zero_lt_one, le_rfl⟩⟩
  have h1 := (h half one).2 (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [half, one])
  rw [Subtype.dist_eq, Real.dist_eq] at h1; have hle24 := ex35_inv_le j
  simp only [ex35S_apply, half, one] at h1; norm_num at h1
  have hmul : ((j : ℝ) + 1)⁻¹ * (1 / 24) = 1 / (24 * ((j : ℝ) + 1)) := by field_simp
  rw [hmul] at h1; linarith
private lemma ex35S_props (n : ℕ) :
    IsReciprocalContinuous ex35A (ex35S n) ∧ IsCompatible ex35A (ex35S n) := by
  have hle24 := ex35_inv_le n
  have h := ex33_properties_of_agree (fun z hz ↦ by ext; exact ex35S_val_of_le n hz)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact ⟨h.1, h.2.1⟩
  · rw [ex35S_val_of_gt n hz]; split_ifs
    · norm_num
    · have hmul : ((n : ℝ) + 1)⁻¹ * (1 / 24) = 1 / (24 * ((n : ℝ) + 1)) := by field_simp
      linarith
  · have hge : 1 / 3 ≤ (ex33A z).1 := by rw [ex33A_val_of_le hz]; linarith
    have hlt1 : (ex33A z).1 < 1 := by rw [ex33A_val_of_le hz]; have := z.2.1; linarith
    by_cases heq : (ex33A z).1 ≤ 1 / 3
    · rw [ex35S_val_of_le n heq]; exact le_antisymm heq hge
    · rw [ex35S_val_of_gt n heq, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt1).elim)]

/-- In Example 3.5, $(S_n, A)$ is reciprocal continuous for every $n \in \mathbb{N}$. -/
theorem ex35_reciprocalContinuous (n : ℕ) : IsReciprocalContinuous (ex35S n) ex35A := by
  have hrc := (ex35S_props n).1; rw [isReciprocalContinuous_iff] at hrc ⊢
  exact fun x t hSn hA ↦ ⟨(hrc x t hA hSn).2, (hrc x t hA hSn).1⟩

/-- In Example 3.5, $(S_n, A)$ is compatible for every $n \in \mathbb{N}$. -/
theorem ex35_compatible (n : ℕ) : IsCompatible (ex35S n) ex35A := by
  have hcomp := (ex35S_props n).2; rw [isCompatible_iff] at hcomp ⊢
  intro x t hSn hA; simpa only [dist_comm] using hcomp x t hA hSn

/-- In Example 3.5, $(S_n, A)$ is not compatible of type $(A)$ for any $n \in \mathbb{N}$. -/
theorem ex35_not_compatibleTypeA (n : ℕ) : ¬ IsCompatibleTypeA (ex35S n) ex35A := by
  rw [isCompatibleTypeA_iff]; intro h
  have hle : ∀ k, (ex33WitnessSeq k).1 ≤ 1 / 3 := fun k ↦ le_of_lt (ex33WitnessSeq_lt k)
  have hSn : Tendsto (fun k ↦ ex35S n (ex33WitnessSeq k)) atTop
      (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
    rw [show (fun k ↦ ex35S n (ex33WitnessSeq k)) = ex33WitnessSeq from
      funext fun k ↦ by ext; exact ex35S_val_of_le n (hle k)]
    exact ex33WitnessSeq_tendsto_self
  obtain ⟨h1, _⟩ := h ex33WitnessSeq _ hSn ex33WitnessSeq_tendsto_A
  have hval :
      (fun k ↦ dist (ex35A (ex35S n (ex33WitnessSeq k))) (ex35A (ex35A (ex33WitnessSeq k)))) =
      fun k : ℕ ↦ 1 / 6 + 2 * (1 / ((k : ℝ) + 4)) := by
    ext k; have hpos := ex33WitnessSeq_pos k
    have hgt : ¬ ((ex33A (ex33WitnessSeq k)).1 ≤ 1 / 3) := by
      rw [ex33A_val_of_le (hle k), ex33WitnessSeq_val]; linarith
    have hSw : ex35S n (ex33WitnessSeq k) = ex33WitnessSeq k := by
      ext; exact ex35S_val_of_le n (hle k)
    rw [Subtype.dist_eq, Real.dist_eq, hSw, ex35A_apply, ex35A_apply,
      ex33A_val_of_le (hle k), ex33A_val_of_gt hgt, ex33WitnessSeq_val,
      abs_of_nonneg (by linarith)]; ring
  rw [hval] at h1
  have hlim' : Tendsto (fun k : ℕ ↦ 1 / 6 + 2 * (1 / ((k : ℝ) + 4))) atTop (nhds (1 / 6)) := by
    convert (tendsto_const_nhds (x := (1 / 6 : ℝ))).add
      ((tendsto_one_div_add_real_nat 4).const_mul 2) using 1; congr 1; norm_num
  have : (1 / 6 : ℝ) = 0 := tendsto_nhds_unique hlim' h1; norm_num at this

/-- In Example 3.5, $(0, 1]$ is $(S_0, S_0, A)$-orbitally complete at every $x_0 \in (0, 1]$. -/
theorem ex35_isSTAOrbitallyComplete {x₀ : Ex33Space} {x : ℕ → Ex33Space}
    (hx : IsSTAOrbit (ex35S 0) (ex35S 0) ex35A x₀ x) :
    IsSTAOrbitallyComplete (ex35S 0) (ex35S 0) ex35A x₀ x :=
  ex33_type_isSTAOrbitallyComplete (fun z hz ↦ by ext; exact ex35S_val_of_le 0 hz)
    (fun z hz ↦ by ext; exact ex35S_val_of_le 0 hz)
    (fun _ hz ↦ by rw [ex35S_zero_eq_ex33S]; exact ex33S_val_of_gt hz)
    (fun _ hz ↦ by rw [ex35S_zero_eq_ex33S, ex33S_val_of_gt hz]; split_ifs <;> norm_num)
    ⟨by rw [ex35S_zero_eq_ex33S]; norm_num, by rw [ex35S_zero_eq_ex33S]; norm_num⟩ hx

/-- In Example 3.5, $1/3$ is the unique common fixed point of $A$ and all $S_n$. -/
theorem ex35_unique_common_fixed_point :
    ∃! u : Ex33Space, ex35A u = u ∧ ∀ n : ℕ, ex35S n u = u := by
  let third : Ex33Space := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨third, ⟨by ext; simp [third]; norm_num, fun n ↦ by ext; simp [third]⟩, ?_⟩
  rintro u ⟨hAu, _⟩; rw [ex35A_apply] at hAu
  ext; exact ex33A_fix_eq_third (congrArg Subtype.val hAu)
end Example35

section Example36

/-- Selfmap $A$ on $(0, 1]$ in Example 3.6. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex36A (x : Ex33Space) : Ex33Space :=
  if h : x.1 < 1 / 3 then ⟨1 - 2 * x.1, ⟨by linarith, by have := x.2.1; linarith⟩⟩
  else ⟨1 / 6, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex36A_apply (x : Ex33Space) :
    ex36A x = if h : x.1 < 1 / 3 then ⟨1 - 2 * x.1, ⟨by linarith, by have := x.2.1; linarith⟩⟩
      else ⟨1 / 6, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex36A_val_of_lt {x : Ex33Space} (h : x.1 < 1 / 3) : (ex36A x).1 = 1 - 2 * x.1 := by
  rw [ex36A_apply]; split_ifs; rfl
private lemma ex36A_val_of_ge {x : Ex33Space} (h : ¬ x.1 < 1 / 3) : (ex36A x).1 = 1 / 6 := by
  rw [ex36A_apply]; split_ifs; rfl

/-- Selfmap $S$ on $(0, 1]$ in Example 3.6. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex36S (x : Ex33Space) : Ex33Space :=
  if x.1 ≤ 1 / 3 then x else ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
@[simp] lemma ex36S_apply (x : Ex33Space) :
    ex36S x = if x.1 ≤ 1 / 3 then x else ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩ := rfl
private lemma ex36S_val_of_le {x : Ex33Space} (h : x.1 ≤ 1 / 3) : (ex36S x).1 = x.1 := by
  rw [ex36S_apply, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
private lemma ex36S_val_of_gt {x : Ex33Space} (h : ¬ x.1 ≤ 1 / 3) : (ex36S x).1 = 1 / 3 := by
  rw [ex36S_apply, ite_eq_right_iff.mpr fun hy ↦ (h hy).elim]
private lemma ex36S_val_of_ge_third {x : Ex33Space} (h : ¬ x.1 < 1 / 3) : (ex36S x).1 = 1 / 3 := by
  by_cases hle : x.1 ≤ 1 / 3
  · rw [ex36S_val_of_le hle]; exact le_antisymm hle (not_lt.mp h)
  · exact ex36S_val_of_gt hle

/-- Selfmap $T = S$ on $(0, 1]$ in Example 3.6. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex36T (x : Ex33Space) : Ex33Space := ex36S x
@[simp] lemma ex36T_apply (x : Ex33Space) : ex36T x = ex36S x := rfl

/-- In Example 3.6, $S, T, A$ satisfy the full rational $\varphi$-contractive condition with
$\varphi(t) = \frac{1}{2} t$. -/
theorem ex36_isRationalPhiContractive :
    IsRationalPhiContractive (fun t ↦ (1 / 2) * t) ex36S ex36T ex36A := by
  rw [isRationalPhiContractive_iff]
  refine ⟨isControlFunction_const_mul (by norm_num) (by norm_num),
    fun x y ↦ ⟨fun hxy ↦ half_distA_le_contractive _ _ _ x y ?_, fun hd ↦ ?_⟩⟩
  · rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ex36T_apply]
    by_cases hx : x.1 < 1 / 3 <;> by_cases hy : y.1 < 1 / 3
    · rw [ex36S_val_of_le (le_of_lt hx), ex36S_val_of_le (le_of_lt hy),
        ex36A_val_of_lt hx, ex36A_val_of_lt hy,
        show (1 - 2 * x.1) - (1 - 2 * y.1) = -2 * (x.1 - y.1) by ring,
        abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
      linarith [abs_nonneg (x.1 - y.1)]
    · rw [ex36S_val_of_le (le_of_lt hx), ex36S_val_of_ge_third hy,
        ex36A_val_of_lt hx, ex36A_val_of_ge hy,
        abs_of_nonpos (show x.1 - 1 / 3 ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ (1 - 2 * x.1) - 1 / 6 by linarith)]; linarith
    · rw [ex36S_val_of_ge_third hx, ex36S_val_of_le (le_of_lt hy),
        ex36A_val_of_ge hx, ex36A_val_of_lt hy,
        abs_of_nonneg (show 0 ≤ 1 / 3 - y.1 by linarith),
        abs_of_nonpos (show 1 / 6 - (1 - 2 * y.1) ≤ 0 by linarith)]; linarith
    · exfalso; apply hxy; ext; rw [ex36A_val_of_ge hx, ex36A_val_of_ge hy]
  · have heq := congrArg Subtype.val (dist_eq_zero.mp hd)
    by_cases hx : x.1 < 1 / 3 <;> by_cases hy : y.1 < 1 / 3
    · rw [ex36A_val_of_lt hx, ex36A_val_of_lt hy] at heq
      have hxy : x = y := by ext; linarith
      subst hxy; exact dist_self _
    · exfalso; rw [ex36A_val_of_lt hx, ex36A_val_of_ge hy] at heq; linarith
    · exfalso; rw [ex36A_val_of_ge hx, ex36A_val_of_lt hy] at heq; linarith
    · rw [Subtype.dist_eq, Real.dist_eq, ex36T_apply,
        ex36S_val_of_ge_third hx, ex36S_val_of_ge_third hy, sub_self, abs_zero]

/-- In Example 3.6, $(A, S)$ is compatible. -/
theorem ex36_compatible_AS : IsCompatible ex36A ex36S := by
  rw [isCompatible_iff]; intro x t hA hS
  have hdist : Tendsto (fun n ↦ dist (ex36A (x n)) (ex36S (x n))) atTop (nhds 0) := by
    simpa using hA.dist hS
  have hev : ∀ᶠ n in atTop, (x n).1 < 1 / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hdist (1 / 6) (by norm_num)] with n hn
    by_contra hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      ex36A_val_of_ge hge, ex36S_val_of_ge_third hge, abs_of_nonpos (by norm_num)] at hn; linarith
  have hx_tend : Tendsto (fun n ↦ (x n).1) atTop (nhds t.1) :=
    ((continuous_subtype_val.tendsto t).comp hS).congr'
      (by filter_upwards [hev] with n hn
          dsimp only [Function.comp_apply]; rw [ex36S_val_of_le (le_of_lt hn)])
  have hAx_tend : Tendsto (fun n ↦ 1 - 2 * (x n).1) atTop (nhds t.1) :=
    ((continuous_subtype_val.tendsto t).comp hA).congr'
      (by filter_upwards [hev] with n hn; dsimp only [Function.comp_apply]; rw [ex36A_val_of_lt hn])
  have ht_eq : 1 - 2 * t.1 = t.1 :=
    (tendsto_nhds_unique hAx_tend
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx_tend.const_mul 2))).symm
  have ht_val : t.1 = 1 / 3 := by linarith
  have hx13 : Tendsto (fun n ↦ (x n).1) atTop (nhds (1 / 3)) := ht_val ▸ hx_tend
  have hlim : Tendsto (fun n ↦ |1 / 3 - (1 - 2 * (x n).1)|) atTop (nhds 0) := by
    have hsub : Tendsto (fun n ↦ 1 / 3 - (1 - 2 * (x n).1)) atTop (nhds 0) := by
      convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx13.const_mul 2)) using 1; congr 1; norm_num
    simpa using hsub.abs
  refine hlim.congr' ?_; filter_upwards [hev] with n hn
  have hgt : ¬ ((ex36A (x n)).1 ≤ 1 / 3) := by rw [ex36A_val_of_lt hn]; linarith
  have hSxn : ex36S (x n) = x n := by ext; exact ex36S_val_of_le (le_of_lt hn)
  rw [Subtype.dist_eq, Real.dist_eq, ex36S_val_of_gt hgt, hSxn, ex36A_val_of_lt hn]

/-- In Example 3.6, $(A, S)$ is not reciprocal continuous. -/
theorem ex36_not_reciprocalContinuous_AS : ¬ IsReciprocalContinuous ex36A ex36S := by
  rw [isReciprocalContinuous_iff]; intro h
  have hlt := ex33WitnessSeq_lt
  have hA : Tendsto (fun n ↦ ex36A (ex33WitnessSeq n)) atTop
      (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
    convert ex33WitnessSeq_tendsto_A using 2 with n; ext
    rw [ex36A_val_of_lt (hlt n), ex33A_val_of_le (le_of_lt (hlt n))]
  have hS : Tendsto (fun n ↦ ex36S (ex33WitnessSeq n)) atTop
      (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
    convert ex33WitnessSeq_tendsto_self using 2 with n
    ext; exact ex36S_val_of_le (le_of_lt (hlt n))
  obtain ⟨hAS, _⟩ := h ex33WitnessSeq _ hA hS
  have hAS' : Tendsto (fun n ↦ ex36A (ex33WitnessSeq n)) atTop
      (nhds (ex36A ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩)) := by
    convert hAS using 2 with n
    exact congrArg ex36A (by ext; exact (ex36S_val_of_le (le_of_lt (hlt n))).symm)
  have hval := congrArg Subtype.val (tendsto_nhds_unique hAS' hA); norm_num at hval

/-- In Example 3.6, no $(S, T, A)$-orbit exists for any starting point $x_0 \in (0, 1]$
because $1/3 \notin \mathrm{range}(A)$. -/
theorem ex36_not_exists_isSTAOrbit :
    ¬ ∃ (x₀ : Ex33Space) (x : ℕ → Ex33Space), IsSTAOrbit ex36S ex36T ex36A x₀ x := by
  rintro ⟨x₀, x, hx⟩
  have hA_ne : ∀ z : Ex33Space, (ex36A z).1 ≠ 1 / 3 := fun z ↦ by
    by_cases hz : z.1 < 1 / 3 <;> [rw [ex36A_val_of_lt hz]; rw [ex36A_val_of_ge hz]] <;> linarith
  have h1 := congrArg Subtype.val (hx.apply_two_mul_add_one 0)
  have h2 := congrArg Subtype.val (hx.apply_two_mul_add_two 0)
  simp only [mul_zero, zero_add, ex36T_apply, (isSTAOrbit_iff.mp hx).1] at h1 h2
  by_cases hx0 : x₀.1 ≤ 1 / 3
  · rw [ex36S_val_of_le hx0] at h1
    have hx1 : ¬ ((x 1).1 < 1 / 3) := fun hlt ↦ by rw [ex36A_val_of_lt hlt] at h1; linarith
    rw [ex36S_val_of_ge_third hx1] at h2; exact hA_ne (x 2) h2
  · rw [ex36S_val_of_gt hx0] at h1; exact hA_ne (x 1) h1

/-- In Example 3.6, no $(S, T, A)$-orbit exists (so `IsSTAOrbitallyComplete ex36S ex36T ex36A x₀ x`
never holds), while every Cauchy sequence taking values in `staOrbitSet ex36A x` converges in
$(0, 1]$ because `range ex36A ⊆ [1/6, 1]`. -/
theorem ex36_isSTAOrbitallyComplete :
    (∀ (x₀ : Ex33Space) (x : ℕ → Ex33Space),
      ¬ IsSTAOrbitallyComplete ex36S ex36T ex36A x₀ x) ∧
    (∀ (x c : ℕ → Ex33Space), (∀ n : ℕ, c n ∈ staOrbitSet ex36A x) → CauchySeq c →
      ∃ l : Ex33Space, Tendsto c atTop (nhds l)) := by
  refine ⟨fun x₀ x h ↦ ex36_not_exists_isSTAOrbit ⟨x₀, x, (isSTAOrbitallyComplete_iff.mp h).1⟩,
    fun x c hc hcauchy ↦ ?_⟩
  have hmem : ∀ n : ℕ, (c n).1 ∈ Set.Icc (1 / 6 : ℝ) 1 := fun n ↦ by
    obtain ⟨k, hk⟩ := mem_staOrbitSet.mp (hc n); rw [← hk]
    by_cases hlt : (x (k + 1)).1 < 1 / 3
    · rw [ex36A_val_of_lt hlt]; exact ⟨by linarith, by linarith [(x (k + 1)).2.1]⟩
    · rw [ex36A_val_of_ge hlt]; norm_num
  have hc_real : CauchySeq (fun n ↦ (c n).1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    simpa [Subtype.dist_eq] using Metric.cauchySeq_iff.mp hcauchy ε hε
  obtain ⟨l₀, hl₀⟩ := cauchySeq_tendsto_of_complete hc_real
  have hl₀_mem := isClosed_Icc.mem_of_tendsto hl₀ (Eventually.of_forall hmem)
  exact ⟨⟨l₀, ⟨by linarith [hl₀_mem.1], hl₀_mem.2⟩⟩, tendsto_subtype_rng.mpr hl₀⟩

/-- In Example 3.6, the maps $S, T, A$ have no common fixed point. -/
theorem ex36_no_common_fixed_point :
    ¬ ∃ u : Ex33Space, ex36S u = u ∧ ex36T u = u ∧ ex36A u = u := by
  rintro ⟨u, _, _, hAu⟩; have hval := congrArg Subtype.val hAu
  by_cases hu : u.1 < 1 / 3 <;>
    [rw [ex36A_val_of_lt hu] at hval; rw [ex36A_val_of_ge hu] at hval] <;> linarith
end Example36

section Example37

/-- Carrier space $X = [0, 1/2]$ for Example 3.7. -/
@[nolint defsWithUnderscore] noncomputable abbrev Ex37Space := Set.Icc (0 : ℝ) (1 / 2)

/-- Selfmap $A$ on $[0, 1/2]$ in Example 3.7. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex37A (x : Ex37Space) : Ex37Space :=
  if x.1 ≤ 1 / 3 then ⟨0, ⟨le_rfl, by norm_num⟩⟩ else x
@[simp] lemma ex37A_apply (x : Ex37Space) :
    ex37A x = if x.1 ≤ 1 / 3 then ⟨0, ⟨le_rfl, by norm_num⟩⟩ else x := rfl
private lemma ex37A_val_of_le {x : Ex37Space} (h : x.1 ≤ 1 / 3) : (ex37A x).1 = 0 := by
  rw [ex37A_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
private lemma ex37A_val_of_gt {x : Ex37Space} (h : ¬ x.1 ≤ 1 / 3) : (ex37A x).1 = x.1 := by
  rw [ex37A_apply, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]

/-- Selfmap $S$ on $[0, 1/2]$ in Example 3.7. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex37S (x : Ex37Space) : Ex37Space :=
  if x.1 < 1 / 3 then ⟨1 / 2, ⟨by norm_num, le_rfl⟩⟩
  else ⟨1 / 2 - (1 / 2) * x.1, ⟨by have := x.2.2; linarith, by have := x.2.1; linarith⟩⟩
@[simp] lemma ex37S_apply (x : Ex37Space) :
    ex37S x = if x.1 < 1 / 3 then ⟨1 / 2, ⟨by norm_num, le_rfl⟩⟩
      else ⟨1 / 2 - (1 / 2) * x.1, ⟨by have := x.2.2; linarith, by have := x.2.1; linarith⟩⟩ := rfl
private lemma ex37S_val_of_lt {x : Ex37Space} (h : x.1 < 1 / 3) : (ex37S x).1 = 1 / 2 := by
  rw [ex37S_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
private lemma ex37S_val_of_ge {x : Ex37Space} (h : ¬ x.1 < 1 / 3) :
    (ex37S x).1 = 1 / 2 - (1 / 2) * x.1 := by
  rw [ex37S_apply, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]

/-- Selfmap $T = S$ on $[0, 1/2]$ in Example 3.7. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex37T (x : Ex37Space) : Ex37Space := ex37S x
@[simp] lemma ex37T_apply (x : Ex37Space) : ex37T x = ex37S x := rfl

/-- In Example 3.7, the contractive inequality holds with $\varphi(t) = \frac{1}{2} t$ whenever
$Ax \ne Ay$. -/
theorem ex37_contractive_of_ne (x y : Ex37Space) (hxy : ex37A x ≠ ex37A y) :
    dist (ex37S x) (ex37T y) ≤ (1 / 2) * rationalContractiveExpr ex37S ex37T ex37A x y := by
  refine half_distA_le_contractive _ _ _ x y ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ex37T_apply]
  have hy0 : 0 ≤ y.1 := y.2.1; have hx0 : 0 ≤ x.1 := x.2.1
  by_cases hx : x.1 ≤ 1 / 3 <;> by_cases hy : y.1 ≤ 1 / 3
  · exfalso; apply hxy; ext; rw [ex37A_val_of_le hx, ex37A_val_of_le hy]
  · rw [ex37S_val_of_ge (show ¬ y.1 < 1 / 3 by linarith), ex37A_val_of_le hx, ex37A_val_of_gt hy,
      abs_of_nonpos (show (0 : ℝ) - y.1 ≤ 0 by linarith)]
    by_cases hx' : x.1 < 1 / 3 <;>
      [rw [ex37S_val_of_lt hx', abs_of_nonneg (by linarith)];
       rw [ex37S_val_of_ge hx', abs_of_nonneg (by linarith)]] <;> linarith
  · rw [ex37S_val_of_ge (show ¬ x.1 < 1 / 3 by linarith), ex37A_val_of_gt hx, ex37A_val_of_le hy,
      abs_of_nonneg (show 0 ≤ x.1 - 0 by linarith)]
    by_cases hy' : y.1 < 1 / 3 <;>
      [rw [ex37S_val_of_lt hy', abs_of_nonpos (by linarith)];
       rw [ex37S_val_of_ge hy', abs_of_nonpos (by linarith)]] <;> linarith
  · rw [ex37S_val_of_ge (show ¬ x.1 < 1 / 3 by linarith),
      ex37S_val_of_ge (show ¬ y.1 < 1 / 3 by linarith), ex37A_val_of_gt hx, ex37A_val_of_gt hy,
      show (1 / 2 - 1 / 2 * x.1) - (1 / 2 - 1 / 2 * y.1) = (-1 / 2) * (x.1 - y.1) by ring,
      abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; linarith

/-- In Example 3.7, the zero-distance clause of `IsRationalPhiContractive` fails at $x = 0$ and
$y = 1/3$. -/
theorem ex37_not_isRationalPhiContractive :
    ¬ IsRationalPhiContractive (fun t ↦ (1 / 2) * t) ex37S ex37T ex37A := by
  rw [isRationalPhiContractive_iff]; rintro ⟨_, h⟩
  let z0 : Ex37Space := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  let z13 : Ex37Space := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  have h1 := (h z0 z13).2 (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [z0, z13])
  rw [Subtype.dist_eq, Real.dist_eq] at h1; norm_num [z0, z13] at h1

/-- In Example 3.7, $(A, S)$ is reciprocal continuous. -/
theorem ex37_reciprocalContinuous_AS : IsReciprocalContinuous ex37A ex37S := by
  rw [isReciprocalContinuous_iff]; intro x t hA hS
  have hdist : Tendsto (fun n ↦ dist (ex37A (x n)) (ex37S (x n))) atTop (nhds 0) := by
    simpa using hA.dist hS
  have hev : ∀ᶠ n in atTop, ¬ ((x n).1 ≤ 1 / 3) := by
    filter_upwards [Metric.tendsto_nhds.mp hdist (1 / 3) (by norm_num)] with n hn hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      ex37A_val_of_le hle] at hn
    by_cases hlt : (x n).1 < 1 / 3
    · rw [ex37S_val_of_lt hlt, abs_of_nonpos (by norm_num)] at hn; linarith
    · rw [ex37S_val_of_ge hlt, le_antisymm hle (not_lt.mp hlt), abs_of_nonpos (by norm_num)] at hn
      linarith
  have hx_tend : Tendsto (fun n ↦ (x n).1) atTop (nhds t.1) :=
    ((continuous_subtype_val.tendsto t).comp hA).congr'
      (by filter_upwards [hev] with n hn; dsimp only [Function.comp_apply]; rw [ex37A_val_of_gt hn])
  have hSx_tend : Tendsto (fun n ↦ 1 / 2 - (1 / 2) * (x n).1) atTop (nhds t.1) :=
    ((continuous_subtype_val.tendsto t).comp hS).congr'
      (by filter_upwards [hev] with n hn
          dsimp only [Function.comp_apply]; rw [ex37S_val_of_ge (by linarith)])
  have ht_eq : 1 / 2 - (1 / 2) * t.1 = t.1 :=
    (tendsto_nhds_unique hSx_tend
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hx_tend.const_mul (1 / 2)))).symm
  have ht_val : t.1 = 1 / 3 := by linarith
  have hx13 : Tendsto (fun n ↦ (x n).1) atTop (nhds (1 / 3)) := ht_val ▸ hx_tend
  refine ⟨?_, ?_⟩
  · rw [tendsto_subtype_rng, ex37A_val_of_le (by linarith)]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hev] with n hn
    have hle : (ex37S (x n)).1 ≤ 1 / 3 := by
      rw [ex37S_val_of_ge (by linarith)]; linarith [not_le.mp hn]
    exact (ex37A_val_of_le hle).symm
  · rw [tendsto_subtype_rng, ex37S_val_of_ge (by linarith), ht_val]
    refine ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hx13.const_mul (1 / 2))).congr' ?_
    filter_upwards [hev] with n hn
    have hAx : ex37A (x n) = x n := by ext; exact ex37A_val_of_gt hn
    rw [hAx, ex37S_val_of_ge (by linarith)]
private lemma ex37WitnessSeq_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 7) := by positivity
private lemma ex37WitnessSeq_le7 (n : ℕ) : 1 / ((n : ℝ) + 7) ≤ 1 / 7 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
private noncomputable def ex37WitnessSeq (n : ℕ) : Ex37Space :=
  ⟨1 / 3 + 1 / ((n : ℝ) + 7), ⟨by have := ex37WitnessSeq_pos n; linarith,
    by have := ex37WitnessSeq_le7 n; linarith⟩⟩
private lemma ex37WitnessSeq_val (n : ℕ) : (ex37WitnessSeq n).1 = 1 / 3 + 1 / ((n : ℝ) + 7) := rfl
private lemma ex37WitnessSeq_gt (n : ℕ) : ¬ ((ex37WitnessSeq n).1 ≤ 1 / 3) := by
  have := ex37WitnessSeq_pos n; rw [ex37WitnessSeq_val]; linarith
private lemma ex37WitnessSeq_tendsto :
    Tendsto (fun n ↦ ex37A (ex37WitnessSeq n)) atTop (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) ∧
      Tendsto (fun n ↦ ex37S (ex37WitnessSeq n)) atTop
        (nhds ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩) := by
  have hinv := tendsto_one_div_add_real_nat 7
  refine ⟨?_, ?_⟩
  · rw [tendsto_subtype_rng, show (fun n ↦ (ex37A (ex37WitnessSeq n)).1) =
        fun n : ℕ ↦ 1 / 3 + 1 / ((n : ℝ) + 7) by
      ext n; rw [ex37A_val_of_gt (ex37WitnessSeq_gt n), ex37WitnessSeq_val]]
    convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hinv using 1; congr 1; norm_num
  · rw [tendsto_subtype_rng, show (fun n ↦ (ex37S (ex37WitnessSeq n)).1) =
        fun n : ℕ ↦ 1 / 3 - 1 / 2 * (1 / ((n : ℝ) + 7)) by
      ext n; rw [ex37S_val_of_ge (by linarith [ex37WitnessSeq_gt n]), ex37WitnessSeq_val]; ring]
    convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hinv.const_mul (1 / 2)) using 1
    congr 1; norm_num
private lemma ex37WitnessSeq_elim {α c : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ α + c * (1 / ((n : ℝ) + 7))) atTop (nhds 0)) : α = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ α + c * (1 / ((n : ℝ) + 7))) atTop (nhds α) := by
    convert (tendsto_const_nhds (x := α)).add
      ((tendsto_one_div_add_real_nat 7).const_mul c) using 1; congr 1; norm_num
  exact tendsto_nhds_unique hlim h1
private lemma ex37A_witness (n : ℕ) : ex37A (ex37WitnessSeq n) = ex37WitnessSeq n := by
  ext; exact ex37A_val_of_gt (ex37WitnessSeq_gt n)
private lemma ex37S_witness_lt (n : ℕ) : (ex37S (ex37WitnessSeq n)).1 < 1 / 3 := by
  have := ex37WitnessSeq_pos n
  rw [ex37S_val_of_ge (by linarith [ex37WitnessSeq_gt n]), ex37WitnessSeq_val]; linarith

/-- In Example 3.7, $(A, S)$ is not compatible. -/
theorem ex37_not_compatible_AS : ¬ IsCompatible ex37A ex37S := by
  rw [isCompatible_iff]; intro h; obtain ⟨hA, hS⟩ := ex37WitnessSeq_tendsto
  have hlim := h ex37WitnessSeq ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩ hA hS
  have hval : (fun n ↦ dist (ex37S (ex37A (ex37WitnessSeq n))) (ex37A (ex37S (ex37WitnessSeq n)))) =
      fun n : ℕ ↦ 1 / 3 + (-1 / 2) * (1 / ((n : ℝ) + 7)) := by
    ext n; have hpos := ex37WitnessSeq_pos n; have hle7 := ex37WitnessSeq_le7 n
    have hnot : ¬ ((ex37WitnessSeq n).1 < 1 / 3) := by linarith [ex37WitnessSeq_gt n]
    rw [Subtype.dist_eq, Real.dist_eq, ex37A_witness,
      ex37A_val_of_le (le_of_lt (ex37S_witness_lt n)), ex37S_val_of_ge hnot,
      ex37WitnessSeq_val, abs_of_nonneg (by linarith)]; ring
  rw [hval] at hlim; have := ex37WitnessSeq_elim hlim; norm_num at this

/-- In Example 3.7, $(A, S)$ is not compatible of type $(A)$. -/
theorem ex37_not_compatibleTypeA_AS : ¬ IsCompatibleTypeA ex37A ex37S := by
  rw [isCompatibleTypeA_iff]; intro h; obtain ⟨hA, hS⟩ := ex37WitnessSeq_tendsto
  obtain ⟨h1, _⟩ := h ex37WitnessSeq ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩ hA hS
  have hval : (fun n ↦ dist (ex37S (ex37A (ex37WitnessSeq n))) (ex37S (ex37S (ex37WitnessSeq n)))) =
      fun n : ℕ ↦ 1 / 6 + (1 / 2) * (1 / ((n : ℝ) + 7)) := by
    ext n; have hpos := ex37WitnessSeq_pos n; have hle7 := ex37WitnessSeq_le7 n
    have hnot : ¬ ((ex37WitnessSeq n).1 < 1 / 3) := by linarith [ex37WitnessSeq_gt n]
    rw [Subtype.dist_eq, Real.dist_eq, ex37A_witness, ex37S_val_of_lt (ex37S_witness_lt n),
      ex37S_val_of_ge hnot, ex37WitnessSeq_val, abs_of_nonpos (by linarith)]; ring
  rw [hval] at h1; have := ex37WitnessSeq_elim h1; norm_num at this

/-- In Example 3.7, no $(S, T, A)$-orbit exists for any starting point $x_0 \in [0, 1/2]$
because $1/4 \notin \mathrm{range}(A)$ blocks the second orbit step. -/
theorem ex37_not_exists_isSTAOrbit :
    ¬ ∃ (x₀ : Ex37Space) (x : ℕ → Ex37Space), IsSTAOrbit ex37S ex37T ex37A x₀ x := by
  rintro ⟨x₀, x, hx⟩
  have h1 := congrArg Subtype.val (hx.apply_two_mul_add_one 0)
  have h2 := congrArg Subtype.val (hx.apply_two_mul_add_two 0)
  simp only [mul_zero, zero_add, ex37T_apply, (isSTAOrbit_iff.mp hx).1] at h1 h2
  have hS_ge : ∀ z : Ex37Space, 1 / 4 ≤ (ex37S z).1 := fun z ↦ by
    by_cases hz : z.1 < 1 / 3
    · rw [ex37S_val_of_lt hz]; norm_num
    · rw [ex37S_val_of_ge hz]; linarith [z.2.2]
  have hx1_gt : ¬ ((x 1).1 ≤ 1 / 3) := fun hle ↦ by
    rw [ex37A_val_of_le hle] at h1; linarith [hS_ge x₀]
  rw [ex37A_val_of_gt hx1_gt] at h1
  have hx0_lt : x₀.1 < 1 / 3 := by
    by_contra hge; rw [ex37S_val_of_ge hge] at h1
    linarith [not_le.mp hx1_gt, show 0 ≤ x₀.1 from x₀.2.1]
  rw [ex37S_val_of_lt hx0_lt] at h1
  rw [ex37S_val_of_ge (by linarith), h1] at h2
  by_cases hx2 : (x 2).1 ≤ 1 / 3
  · rw [ex37A_val_of_le hx2] at h2; norm_num at h2
  · rw [ex37A_val_of_gt hx2] at h2; linarith [not_le.mp hx2]

/-- In Example 3.7, no $(S, T, A)$-orbit exists (so `IsSTAOrbitallyComplete ex37S ex37T ex37A x₀ x`
never holds), while $[0, 1/2]$ is complete so every Cauchy sequence in `staOrbitSet ex37A x`
converges in $[0, 1/2]$. -/
theorem ex37_isSTAOrbitallyComplete :
    (∀ (x₀ : Ex37Space) (x : ℕ → Ex37Space),
      ¬ IsSTAOrbitallyComplete ex37S ex37T ex37A x₀ x) ∧
    (∀ (x c : ℕ → Ex37Space), (∀ n : ℕ, c n ∈ staOrbitSet ex37A x) → CauchySeq c →
      ∃ l : Ex37Space, Tendsto c atTop (nhds l)) := by
  have : CompleteSpace Ex37Space := isClosed_Icc.completeSpace_coe
  exact ⟨fun x₀ x h ↦ ex37_not_exists_isSTAOrbit ⟨x₀, x, (isSTAOrbitallyComplete_iff.mp h).1⟩,
    fun _ _ _ hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- In Example 3.7, the maps $S, T, A$ have no common fixed point. -/
theorem ex37_no_common_fixed_point :
    ¬ ∃ u : Ex37Space, ex37S u = u ∧ ex37T u = u ∧ ex37A u = u := by
  rintro ⟨u, hSu, _, hAu⟩
  by_cases hu : u.1 ≤ 1 / 3
  · have h0 : u.1 = 0 := by
      have := congrArg Subtype.val hAu; rw [ex37A_val_of_le hu] at this; exact this.symm
    have hS0 := congrArg Subtype.val hSu; simp [h0] at hS0
  · have := congrArg Subtype.val hSu; rw [ex37S_val_of_ge (by linarith)] at this; linarith
end Example37

section Notes38And39

universe u
variable {X : Type u} [MetricSpace X]
private lemma mul_rationalContractiveExpr (S T A : X → X) (x y : X) (hxy : A x ≠ A y) :
    dist (A x) (A y) * rationalContractiveExpr S T A x y = max (dist (A x) (A y) ^ 2)
      (max (dist (A x) (S x) * dist (A y) (T y)) (dist (A x) (T y) * dist (A y) (S x))) := by
  have hdne : dist (A x) (A y) ≠ 0 := dist_ne_zero.mpr hxy
  rw [rationalContractiveExpr_def, mul_max_of_nonneg _ _ dist_nonneg,
    mul_max_of_nonneg _ _ dist_nonneg, ← sq, mul_div_cancel₀ _ hdne, mul_div_cancel₀ _ hdne]

/-- Under superhomogeneity $s\,\varphi(t) \le \varphi(st)$ on $[0, \infty)$, the rational
$\varphi$-contractive condition implies the product-form inequality without denominators. -/
theorem IsRationalPhiContractive.isRationalPhiContractiveProd {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) (hφ_mul : ∀ t ≥ 0, ∀ s ≥ 0, s * φ t ≤ φ (s * t)) :
    IsRationalPhiContractiveProd φ S T A := by
  obtain ⟨hφ, hbound⟩ := isRationalPhiContractive_iff.mp h
  rw [isRationalPhiContractiveProd_iff]; refine ⟨hφ, fun x y ↦ ?_⟩
  by_cases hxy : A x = A y
  · rw [hxy, dist_self, mul_zero]; exact hφ.apply_nonneg (le_max_of_le_left (sq_nonneg _))
  · calc dist (S x) (T y) * dist (A x) (A y) = dist (A x) (A y) * dist (S x) (T y) := mul_comm _ _
      _ ≤ dist (A x) (A y) * φ (rationalContractiveExpr S T A x y) :=
          mul_le_mul_of_nonneg_left ((hbound x y).1 hxy) dist_nonneg
      _ ≤ φ (dist (A x) (A y) * rationalContractiveExpr S T A x y) :=
          hφ_mul _ (rationalContractiveExpr_nonneg S T A x y) _ dist_nonneg
      _ = φ (max (dist (A x) (A y) ^ 2)
            (max (dist (A x) (S x) * dist (A y) (T y))
                 (dist (A x) (T y) * dist (A y) (S x)))) := by
          rw [mul_rationalContractiveExpr S T A x y hxy]

/-- Conversely, under subhomogeneity $\varphi(st) \le s\,\varphi(t)$ for $s > 0$ and the
zero-distance coincidence condition, the product-form inequality implies the rational
$\varphi$-contractive condition. -/
theorem IsRationalPhiContractiveProd.isRationalPhiContractive {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractiveProd φ S T A) (hφ_mul : ∀ t ≥ 0, ∀ s > 0, φ (s * t) ≤ s * φ t)
    (hzero : ∀ x y : X, dist (A x) (A y) = 0 → dist (S x) (T y) = 0) :
    IsRationalPhiContractive φ S T A := by
  obtain ⟨hφ, hprod_all⟩ := isRationalPhiContractiveProd_iff.mp h
  rw [isRationalPhiContractive_iff]; refine ⟨hφ, fun x y ↦ ⟨fun hxy ↦ ?_, hzero x y⟩⟩
  have hdpos : 0 < dist (A x) (A y) := dist_pos.mpr hxy
  have hprod := hprod_all x y; rw [← mul_rationalContractiveExpr S T A x y hxy] at hprod
  have hsub := hφ_mul _ (rationalContractiveExpr_nonneg S T A x y) _ hdpos
  have hmul : dist (S x) (T y) * dist (A x) (A y) ≤
      φ (rationalContractiveExpr S T A x y) * dist (A x) (A y) := by
    linarith [mul_comm (dist (A x) (A y)) (φ (rationalContractiveExpr S T A x y))]
  exact le_of_mul_le_mul_right hmul hdpos

/-- Three-term rational linear contractions with $\alpha, \beta, \gamma \ge 0$ and
$\alpha + \beta + \gamma < 1$ reduce to $\varphi(t) = (\alpha + \beta + \gamma) t$. -/
theorem isRationalPhiContractive_of_linear_rational {S T A : X → X} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hineq : ∀ x y : X, A x ≠ A y → dist (S x) (T y) ≤
      α * dist (A x) (A y) + β * (dist (A x) (S x) * dist (A y) (T y) / dist (A x) (A y)) +
        γ * (dist (A x) (T y) * dist (A y) (S x) / dist (A x) (A y)))
    (hzero : ∀ x y : X, dist (A x) (A y) = 0 → dist (S x) (T y) = 0) :
    IsRationalPhiContractive (fun t ↦ (α + β + γ) * t) S T A := by
  rw [isRationalPhiContractive_iff]
  refine ⟨isControlFunction_const_mul (by linarith) hsum, fun x y ↦ ⟨fun hxy ↦ ?_, hzero x y⟩⟩
  have hM1 : dist (A x) (A y) ≤ rationalContractiveExpr S T A x y :=
    by rw [rationalContractiveExpr_def]; exact le_max_left _ _
  have hM2 : dist (A x) (S x) * dist (A y) (T y) / dist (A x) (A y) ≤
      rationalContractiveExpr S T A x y :=
    by rw [rationalContractiveExpr_def]; exact le_max_of_le_right (le_max_left _ _)
  have hM3 : dist (A x) (T y) * dist (A y) (S x) / dist (A x) (A y) ≤
      rationalContractiveExpr S T A x y :=
    by rw [rationalContractiveExpr_def]; exact le_max_of_le_right (le_max_right _ _)
  refine (hineq x y hxy).trans ?_
  calc _ ≤ α * rationalContractiveExpr S T A x y + β * rationalContractiveExpr S T A x y +
        γ * rationalContractiveExpr S T A x y := by gcongr
    _ = _ := by ring
end Notes38And39
end
end Papers.arxiv_2509_06960

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Simultaneous
import Papers.arxiv_2512_13291.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shooting Argument and Simultaneous Quenching Dichotomy (Section 4.2 and Theorem 1.2)

Formalization of the shooting argument on $(0, 1)$ in Section 4.2 (Lemmas 4.7–4.9) and the main
dichotomy Theorem 1.2 (`teo.simultaneo`) of `arXiv:2512.13291`:

* `Papers.arxiv_2512_13291.AdmissibleShootingData`: admissible base initial data $(u_0, v_0)$
  for the shooting family $(\delta u_0, (1 - \delta) v_0)$, $\delta \in (0, 1)$ (equation (4.3)).
* `Papers.arxiv_2512_13291.shootingQuenchingTime`, `Papers.arxiv_2512_13291.shootingSolU`,
  `Papers.arxiv_2512_13291.shootingSolV`: finite quenching time $T_\delta$ and classical
  solution $(u_\delta, v_\delta)$ along the shooting ray.
* `Papers.arxiv_2512_13291.shootingSetOnlyV` ($A^+$),
  `Papers.arxiv_2512_13291.shootingSetOnlyU` ($A^-$),
  `Papers.arxiv_2512_13291.shootingSetSim` ($A$): partition of $(0, 1)$ by quenching behavior.
* `Papers.arxiv_2512_13291.shootingSets_nonempty`: Lemma 4.7 (`lema.sets.nonempty`).
* `Papers.arxiv_2512_13291.continuous_shootingQuenchingTime`: Lemma 4.8.
* `Papers.arxiv_2512_13291.shootingSets_open` and
  `Papers.arxiv_2512_13291.shootingSetSim_nonempty`: Lemma 4.9 (`lema.sets.open`).
* `Papers.arxiv_2512_13291.simultaneous_vs_nonsimultaneous_quenching`: Theorem 1.2
  (`teo.simultaneo`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (Theorem 1.2 / `teo.simultaneo`, lines 174–202) and Section 4.2 (lines 720–834).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13291

open Filter Topology MeasureTheory
open scoped Topology

/-- Admissible base initial data $(u_0, v_0) \in C(\overline{\Omega}, \mathbb{R})^2$ for the
shooting family $(\delta u_0, (1 - \delta) v_0)$, $\delta \in (0, 1)$, satisfying
$\|u_0\|_\infty \le \min\{1, (\mu / 2)^{1/q}\}$ and
$\|v_0\|_\infty \le \min\{1, (\lambda / 2)^{1/p}\}$ (equation (4.3)). -/
def AdmissibleShootingData {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (lam mu p q : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) : Prop :=
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) ∧
  ‖u₀‖ ≤ min 1 ((mu / 2) ^ (1 / q)) ∧
  ‖v₀‖ ≤ min 1 ((lam / 2) ^ (1 / p))

@[simp, grind =]
theorem admissibleShootingData_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (lam mu p q : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) :
    AdmissibleShootingData hΩ lam mu p q u₀ v₀ ↔
      (let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
      (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) ∧
      ‖u₀‖ ≤ min 1 ((mu / 2) ^ (1 / q)) ∧
      ‖v₀‖ ≤ min 1 ((lam / 2) ^ (1 / p))) := Iff.rfl

/-- Concrete existence of admissible shooting initial data for any positive parameters. -/
theorem exists_admissibleShootingData {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {lam mu p q alpha beta : ℝ}
    (hp : IsPosParams lam mu p q alpha beta) :
    ∃ u₀ v₀ : C(closure Ω, ℝ), AdmissibleShootingData hΩ lam mu p q u₀ v₀ := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let bu : ℝ := min 1 ((mu / 2) ^ (1 / q))
  let bv : ℝ := min 1 ((lam / 2) ^ (1 / p))
  have hbu : 0 < bu := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hp.mu_pos) _)
  have hbv : 0 < bv := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hp.lam_pos) _)
  refine ⟨ContinuousMap.const (closure Ω) (bu / 2), ContinuousMap.const (closure Ω) (bv / 2),
    fun _ ↦ ⟨half_pos hbu, half_pos hbv⟩, ?_, ?_⟩
  · exact (ContinuousMap.norm_le _ hbu.le).mpr fun _ ↦ by
      simp only [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (half_pos hbu)]
      linarith
  · exact (ContinuousMap.norm_le _ hbv.le).mpr fun _ ↦ by
      simp only [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (half_pos hbv)]
      linarith

private lemma shooting_init_small {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {lam mu p q alpha beta : ℝ}
    (_hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ‖δ • u₀‖ ≤ 1 ∧ ‖(1 - δ) • v₀‖ ≤ 1 ∧
    ∀ x : closure Ω,
      (δ • u₀) x ≤ (mu / ((max 1 ‖(1 - δ) • v₀‖) ^ (1 + beta) + 1)) ^ (1 / q) ∧
      ((1 - δ) • v₀) x ≤ (lam / ((max 1 ‖δ • u₀‖) ^ (1 + alpha) + 1)) ^ (1 / p) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨hpos₀, hu₀_norm, hv₀_norm⟩ := (admissibleShootingData_iff hΩ lam mu p q u₀ v₀).mp hadm
  have hδ_pos : 0 < δ := hδ.1
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hnorm_uδ : ‖δ • u₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖u₀‖ ≤ 1 * ‖u₀‖ := mul_le_mul_of_nonneg_right hδ.2.le (norm_nonneg _)
      _ = ‖u₀‖ := one_mul _
      _ ≤ 1 := hu₀_norm.trans (min_le_left _ _)
  have hnorm_vδ : ‖(1 - δ) • v₀‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg h1δ_pos.le]
    calc (1 - δ) * ‖v₀‖ ≤ 1 * ‖v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖v₀‖ := one_mul _
      _ ≤ 1 := hv₀_norm.trans (min_le_left _ _)
  refine ⟨hnorm_uδ, hnorm_vδ, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [max_eq_left hnorm_vδ, Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num]
    have h1 : (δ • u₀) x ≤ ‖u₀‖ := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      calc δ * u₀ x ≤ 1 * u₀ x := mul_le_mul_of_nonneg_right hδ.2.le (hpos₀ x).1.le
        _ = u₀ x := one_mul _
        _ ≤ ‖u₀‖ := (le_abs_self _).trans (u₀.norm_coe_le_norm x)
    exact h1.trans (hu₀_norm.trans (min_le_right _ _))
  · rw [max_eq_left hnorm_uδ, Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num]
    have h1 : ((1 - δ) • v₀) x ≤ ‖v₀‖ := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      calc (1 - δ) * v₀ x ≤ 1 * v₀ x := mul_le_mul_of_nonneg_right (by linarith) (hpos₀ x).2.le
        _ = v₀ x := one_mul _
        _ ≤ ‖v₀‖ := (le_abs_self _).trans (v₀.norm_coe_le_norm x)
    exact h1.trans (hv₀_norm.trans (min_le_right _ _))

/-- Existence of a finite-time quenching classical solution $(u_\delta, v_\delta)$ for the
shooting initial data $(\delta u_0, (1 - \delta) v_0)$, $\delta \in (0, 1)$, via Lemma 2.4. -/
theorem exists_shooting_solution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (T_δ : ℝ) (u_δ v_δ : ℝ → C(closure Ω, ℝ)),
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
        (δ • u₀) ((1 - δ) • v₀) (T_δ : WithTop ℝ) u_δ v_δ ∧
      Quenches T_δ u_δ v_δ := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨hpos₀, _, _⟩ := (admissibleShootingData_iff hΩ lam mu p q u₀ v₀).mp hadm
  have hpos_δ : ∀ x : closure Ω, 0 < (δ • u₀) x ∧ 0 < ((1 - δ) • v₀) x := fun x ↦
    ⟨mul_pos hδ.1 (hpos₀ x).1, mul_pos (sub_pos.mpr hδ.2) (hpos₀ x).2⟩
  have hwp := (afjWellPosednessHypothesis_iff Ω J lam mu p q alpha beta).mp
    (afjWellPosedness Ω J lam mu p q alpha beta)
  obtain ⟨T_wt, u_δ, v_δ, hsol, hdic, _, _, _⟩ :=
    hwp hΩ hJ hp (δ • u₀) ((1 - δ) • v₀) hpos_δ
  obtain ⟨a₀, ha₀⟩ := hΩ.nonempty
  let x₀ : closure Ω := ⟨a₀, subset_closure ha₀⟩
  obtain ⟨_, _, hsmall⟩ := shooting_init_small hΩ hp hadm hδ
  have hT_le := (finite_time_quenching_of_small_point hΩ hJ hp zero_lt_one x₀
    (hsmall x₀).1 (hsmall x₀).2 hsol).2.2
  rcases hdic with rfl | ⟨T_fin, rfl, hq⟩
  · exact absurd hT_le (not_le_of_gt (WithTop.coe_lt_top _))
  · exact ⟨T_fin, u_δ, v_δ, hsol, hq⟩

/-- Finite quenching time $T_\delta > 0$ for the shooting initial data
$(\delta u_0, (1 - \delta) v_0)$ at $\delta \in (0, 1)$. -/
def shootingQuenchingTime {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  Classical.choose (exists_shooting_solution hΩ hJ hp hadm hδ)

/-- First component $u_\delta$ of the shooting solution with initial data
$(\delta u_0, (1 - \delta) v_0)$. -/
def shootingSolU {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : ℝ → C(closure Ω, ℝ) :=
  Classical.choose (Classical.choose_spec (exists_shooting_solution hΩ hJ hp hadm hδ))

/-- Second component $v_\delta$ of the shooting solution with initial data
$(\delta u_0, (1 - \delta) v_0)$. -/
def shootingSolV {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : ℝ → C(closure Ω, ℝ) :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_shooting_solution hΩ hJ hp hadm hδ)))

/-- Shooting subset $A^+ \subset (0, 1)$ where only the component $v_\delta$ quenches. -/
def shootingSetOnlyV {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀) : Set ℝ :=
  {δ | ∃ hδ : δ ∈ Set.Ioo (0 : ℝ) 1,
    ¬ QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolU hΩ hJ hp hadm hδ) ∧
    QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolV hΩ hJ hp hadm hδ)}

/-- Shooting subset $A^- \subset (0, 1)$ where only the component $u_\delta$ quenches. -/
def shootingSetOnlyU {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀) : Set ℝ :=
  {δ | ∃ hδ : δ ∈ Set.Ioo (0 : ℝ) 1,
    QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolU hΩ hJ hp hadm hδ) ∧
    ¬ QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolV hΩ hJ hp hadm hδ)}

/-- Shooting subset $A \subset (0, 1)$ where both components $u_\delta$ and $v_\delta$ quench
simultaneously. -/
def shootingSetSim {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀) : Set ℝ :=
  {δ | ∃ hδ : δ ∈ Set.Ioo (0 : ℝ) 1,
    IsSimultaneousQuenching (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolU hΩ hJ hp hadm hδ)
        (shootingSolV hΩ hJ hp hadm hδ)}

section ShootingHelpers

private lemma not_quenchesComponent_of_lower_bound {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {w : ℝ → C(closure Ω, ℝ)}
    (hT : 0 < T_fin) (hΩ_ne : Ω.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hw_ge : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ w t x) :
    ¬ QuenchesComponent T_fin w := by
  intro hw
  have hwu := (quenchesComponent_iff T_fin w).mp hw
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  obtain ⟨t, ht_lt, ht_ico⟩ := ((hwu.2.2 δ hδ).and_eventually hIco).exists
  have hw_min : δ ≤ spatialMin (w t) := le_spatialMin hΩ_ne (w t) (hw_ge t ht_ico)
  linarith

private lemma exists_lower_bound_of_antitone_not_quenchesComponent {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T_fin : ℝ} {w : ℝ → C(closure Ω, ℝ)}
    (hT : 0 < T_fin) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hw_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < w t x)
    (hw_anti : ∀ x : closure Ω, AntitoneOn (fun t ↦ w t x) (Set.Ico 0 T_fin))
    (hnq : ¬ QuenchesComponent T_fin w) :
    ∃ c > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, c ≤ w t x := by
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  have hnn : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), 0 ≤ spatialMin (w t) := by
    filter_upwards [hIco] with t ht
    exact (spatialMin_pos_of_pos hΩ_ne hΩ_bdd (w t) (hw_pos t ht)).le
  simp only [quenchesComponent_iff, hT, hnn, true_and, not_forall, Filter.not_frequently,
    not_lt] at hnq
  obtain ⟨c, hc, hev⟩ := hnq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t₁ : ℝ := max 0 (T_fin - r / 2)
  have ht₁_ico : t₁ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  refine ⟨c, hc, fun t ht x ↦ ?_⟩
  have hball : ∀ s ∈ Set.Ico 0 T_fin, t₁ ≤ s → s ∈ Metric.ball T_fin r ∩ Set.Iio T_fin := by
    intro s hs hle
    refine ⟨?_, hs.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    have : T_fin - r / 2 ≤ t₁ := le_max_right _ _
    linarith
  rcases le_total t t₁ with hle | hge
  · exact (hr_sub (hball t₁ ht₁_ico le_rfl)).trans
      ((spatialMin_le hΩ_bdd (w t₁) x).trans (hw_anti x ht ht₁_ico hle))
  · exact (hr_sub (hball t ht hge)).trans (spatialMin_le hΩ_bdd (w t) x)

private lemma shooting_isClassicalSolution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
      (δ • u₀) ((1 - δ) • v₀) ((shootingQuenchingTime hΩ hJ hp hadm hδ : ℝ) : WithTop ℝ)
      (shootingSolU hΩ hJ hp hadm hδ) (shootingSolV hΩ hJ hp hadm hδ) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_shooting_solution hΩ hJ hp hadm hδ)))).1

private lemma shooting_quenches {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Quenches (shootingQuenchingTime hΩ hJ hp hadm hδ)
      (shootingSolU hΩ hJ hp hadm hδ) (shootingSolV hΩ hJ hp hadm hδ) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_shooting_solution hΩ hJ hp hadm hδ)))).2

private lemma shooting_pos_on_Ico {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ t ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ), ∀ x : closure Ω,
      0 < shootingSolU hΩ hJ hp hadm hδ t x ∧ 0 < shootingSolV hΩ hJ hp hadm hδ t x := by
  intro t ht x
  have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
  have ht' : t ∈ timeInterval ((shootingQuenchingTime hΩ hJ hp hadm hδ : ℝ) : WithTop ℝ) := by
    rwa [timeInterval_coe]
  exact ⟨hsol.u_pos ht' x, hsol.v_pos ht' x⟩

private lemma shooting_mem_partition {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    δ ∈ shootingSetOnlyV hΩ hJ hp hadm ∨
    δ ∈ shootingSetOnlyU hΩ hJ hp hadm ∨
    δ ∈ shootingSetSim hΩ hJ hp hadm := by
  have hq := shooting_quenches hΩ hJ hp hadm hδ
  have hpos := shooting_pos_on_Ico hΩ hJ hp hadm hδ
  rcases quenchesComponent_or_of_quenches hq hpos hΩ.nonempty hΩ.isBounded with hu | hv
  · by_cases hv : QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolV hΩ hJ hp hadm hδ)
    · exact Or.inr (Or.inr ⟨hδ, (isSimultaneousQuenching_iff _ _ _).mpr ⟨hu, hv⟩⟩)
    · exact Or.inr (Or.inl ⟨hδ, hu, hv⟩)
  · by_cases hu : QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolU hΩ hJ hp hadm hδ)
    · exact Or.inr (Or.inr ⟨hδ, (isSimultaneousQuenching_iff _ _ _).mpr ⟨hu, hv⟩⟩)
    · exact Or.inl ⟨hδ, hu, hv⟩

private lemma rpow_lower_bound_of_ode_ineq {a T_fin : ℝ} {w dw : ℝ → ℝ}
    (_ha : 0 < a) (_hT : 0 < T_fin)
    (hw_pos : ∀ t ∈ Set.Ico 0 T_fin, 0 < w t)
    (hw_deriv : ∀ t ∈ Set.Ico 0 T_fin,
      HasDerivWithinAt w (dw t) (timeInterval (T_fin : WithTop ℝ)) t)
    (hw_ineq : ∀ t ∈ Set.Ico 0 T_fin, (w t) ^ a * dw t < -1) :
    AntitoneOn w (Set.Ico 0 T_fin) ∧
    ∀ t ∈ Set.Ico 0 T_fin, (T_fin - t) ^ (1 / (1 + a)) ≤ w t := by
  have h1a : 0 < 1 + a := by linarith
  have hIco_eq : Set.Ico 0 T_fin = timeInterval (T_fin : WithTop ℝ) := (timeInterval_coe T_fin).symm
  have hanti : AntitoneOn w (Set.Ico 0 T_fin) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T_fin)
      (fun t ht ↦ ((hw_deriv t ht).mono (fun _ h ↦ hIco_eq ▸ h)).continuousWithinAt)
      (fun t ht ↦ ((hw_deriv t (interior_subset ht)).mono (fun _ h ↦ hIco_eq ▸ interior_subset h)))
      (fun t ht ↦ by
        have ht' := interior_subset ht
        have h1 := hw_ineq t ht'
        have ha_pos : 0 < (w t) ^ a := Real.rpow_pos_of_pos (hw_pos t ht') _
        by_contra hd; push Not at hd
        linarith [mul_nonneg ha_pos.le hd.le])
  refine ⟨hanti, fun t ht ↦ ?_⟩
  have hstep : ∀ s ∈ Set.Ico t T_fin, (1 + a) * (s - t) ≤ (w t) ^ (1 + a) := by
    intro s hs
    let g : ℝ → ℝ := fun r ↦ (w r) ^ (1 + a) + (1 + a) * r
    have hg_deriv : ∀ r ∈ Set.Icc t s,
        HasDerivWithinAt g ((1 + a) * ((w r) ^ a * dw r + 1)) (Set.Icc t s) r := by
      intro r hr
      have hr_ico : r ∈ Set.Ico 0 T_fin := ⟨ht.1.trans hr.1, hr.2.trans_lt hs.2⟩
      have hdw := (hw_deriv r hr_ico).mono
        (fun (z : ℝ) (hz : z ∈ Set.Icc t s) ↦ hIco_eq ▸ ⟨ht.1.trans hz.1, hz.2.trans_lt hs.2⟩)
      have hpow := hdw.rpow_const (Or.inl (hw_pos r hr_ico).ne') (p := 1 + a)
      have hlin : HasDerivWithinAt (fun z ↦ (1 + a) * z) (1 + a) (Set.Icc t s) r := by
        simpa using ((hasDerivAt_id r).const_mul (1 + a)).hasDerivWithinAt
      convert hpow.add hlin using 1
      rw [show 1 + a - 1 = a by ring]; ring
    have hanti_g : AntitoneOn g (Set.Icc t s) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t s)
        (fun r hr ↦ (hg_deriv r hr).continuousWithinAt)
        (fun r hr ↦ (hg_deriv r (interior_subset hr)).mono interior_subset)
        (fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos h1a.le
          (by linarith [hw_ineq r ⟨ht.1.trans (interior_subset hr).1,
            (interior_subset hr).2.trans_lt hs.2⟩]))
    have hle := hanti_g (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1) hs.1
    dsimp [g] at hle
    have hpos_s : 0 ≤ (w s) ^ (1 + a) := Real.rpow_nonneg (hw_pos s ⟨ht.1.trans hs.1, hs.2⟩).le _
    linarith
  have hlim_sup : (1 + a) * (T_fin - t) ≤ (w t) ^ (1 + a) := by
    have hlim : Tendsto (fun s : ℝ ↦ (1 + a) * (s - t)) (nhdsWithin T_fin (Set.Ico t T_fin))
        (nhds ((1 + a) * (T_fin - t))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto T_fin).mono_left
        nhdsWithin_le_nhds
    have : NeBot (nhdsWithin T_fin (Set.Ico t T_fin)) := by
      rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
      rintro ⟨r, hr, hbot⟩
      let s := max ((t + T_fin) / 2) (T_fin - r / 2)
      refine hbot ⟨?_, ⟨le_of_lt (lt_of_lt_of_le (by linarith [ht.2])
          (le_max_left ((t + T_fin) / 2) (T_fin - r / 2))),
        max_lt (by linarith [ht.2]) (by linarith)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by have := le_max_right ((t + T_fin) / 2) (T_fin - r / 2); linarith,
             by have : s < T_fin := max_lt (by linarith [ht.2]) (by linarith); linarith⟩
    exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hstep s hs)
  have hle_pow : T_fin - t ≤ (w t) ^ (1 + a) :=
    (le_mul_of_one_le_left (sub_pos.mpr ht.2).le (by linarith)).trans hlim_sup
  have h2 := Real.rpow_le_rpow (sub_pos.mpr ht.2).le hle_pow
    (div_nonneg zero_le_one h1a.le)
  rw [← Real.rpow_mul (hw_pos t ht).le, mul_one_div_cancel h1a.ne', Real.rpow_one] at h2
  exact h2

private lemma shooting_pointwise_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let T_δ := shootingQuenchingTime hΩ hJ hp hadm hδ
    let u_δ := shootingSolU hΩ hJ hp hadm hδ
    let v_δ := shootingSolV hΩ hJ hp hadm hδ
    (∀ x : closure Ω, T_δ ≤ min ((δ * u₀ x) ^ (1 + alpha) / (1 + alpha))
      (((1 - δ) * v₀ x) ^ (1 + beta) / (1 + beta))) ∧
    T_δ ≤ 1 ∧
    (∀ t ∈ Set.Ico 0 T_δ, ∀ x : closure Ω,
      (u_δ t x) ^ alpha * derivWithin (fun s ↦ u_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1 ∧
      (v_δ t x) ^ beta * derivWithin (fun s ↦ v_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1) ∧
    (∀ x : closure Ω, AntitoneOn (fun t ↦ u_δ t x) (Set.Ico 0 T_δ) ∧
      AntitoneOn (fun t ↦ v_δ t x) (Set.Ico 0 T_δ)) ∧
    (∀ t ∈ Set.Ico 0 T_δ, ∀ x : closure Ω,
      (T_δ - t) ^ (1 / (1 + alpha)) ≤ u_δ t x ∧
      (T_δ - t) ^ (1 / (1 + beta)) ≤ v_δ t x) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨hpos₀, hu₀_norm, _⟩ := (admissibleShootingData_iff hΩ lam mu p q u₀ v₀).mp hadm
  have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
  have hq := shooting_quenches hΩ hJ hp hadm hδ
  set T_δ := shootingQuenchingTime hΩ hJ hp hadm hδ
  set u_δ := shootingSolU hΩ hJ hp hadm hδ
  set v_δ := shootingSolV hΩ hJ hp hadm hδ
  obtain ⟨_, _, hsmall⟩ := shooting_init_small hΩ hp hadm hδ
  have hpt : ∀ x : closure Ω,
      (∀ t ∈ timeInterval (T_δ : WithTop ℝ),
        (u_δ t x) ^ alpha * derivWithin (fun s ↦ u_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1 ∧
        (v_δ t x) ^ beta * derivWithin (fun s ↦ v_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1) ∧
      T_δ ≤ min ((δ * u₀ x) ^ (1 + alpha) / (1 + alpha))
        (((1 - δ) * v₀ x) ^ (1 + beta) / (1 + beta)) := by
    intro x
    obtain ⟨h1, _, h3⟩ := finite_time_quenching_of_small_point hΩ hJ hp zero_lt_one x
      (hsmall x).1 (hsmall x).2 hsol
    exact ⟨h1, by simpa only [ContinuousMap.smul_apply, smul_eq_mul, one_mul] using
      WithTop.coe_le_coe.mp h3⟩
  obtain ⟨a₀, ha₀⟩ := hΩ.nonempty
  let x₀ : closure Ω := ⟨a₀, subset_closure ha₀⟩
  have hT_le_one : T_δ ≤ 1 := by
    have h1 := (hpt x₀).2.trans (min_le_left _ _)
    have h2 : δ * u₀ x₀ ≤ 1 := by
      have h3 : u₀ x₀ ≤ 1 :=
        ((le_abs_self _).trans (u₀.norm_coe_le_norm x₀)).trans (hu₀_norm.trans (min_le_left _ _))
      nlinarith [(hpos₀ x₀).1, hδ.1, hδ.2]
    have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
    have hpow : (δ * u₀ x₀) ^ (1 + alpha) ≤ 1 := by
      simpa using Real.rpow_le_rpow (mul_nonneg hδ.1.le (hpos₀ x₀).1.le) h2 h1a.le
    calc T_δ ≤ (δ * u₀ x₀) ^ (1 + alpha) / (1 + alpha) := h1
      _ ≤ 1 / (1 + alpha) := div_le_div_of_nonneg_right hpow h1a.le
      _ ≤ 1 := (div_le_one h1a).mpr (by linarith [hp.alpha_pos])
  have hderiv : ∀ t ∈ Set.Ico 0 T_δ, ∀ x : closure Ω,
      (u_δ t x) ^ alpha * derivWithin (fun s ↦ u_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1 ∧
      (v_δ t x) ^ beta * derivWithin (fun s ↦ v_δ s x) (timeInterval (T_δ : WithTop ℝ)) t < -1 :=
    fun t ht x ↦ (hpt x).1 t (by rwa [timeInterval_coe])
  have hu_aux : ∀ x : closure Ω, AntitoneOn (fun t ↦ u_δ t x) (Set.Ico 0 T_δ) ∧
      ∀ t ∈ Set.Ico 0 T_δ, (T_δ - t) ^ (1 / (1 + alpha)) ≤ u_δ t x := fun x ↦
    rpow_lower_bound_of_ode_ineq hp.alpha_pos hq.pos_time
      (fun t ht ↦ hsol.u_pos (by rwa [timeInterval_coe]) x)
      (fun t ht ↦ by
        have ht' : t ∈ timeInterval (T_δ : WithTop ℝ) := by rwa [timeInterval_coe]
        have hd := hsol.hasDerivWithinAt_u ht' x
        rwa [← hsol.derivWithin_u ht' x] at hd)
      (fun t ht ↦ (hderiv t ht x).1)
  have hv_aux : ∀ x : closure Ω, AntitoneOn (fun t ↦ v_δ t x) (Set.Ico 0 T_δ) ∧
      ∀ t ∈ Set.Ico 0 T_δ, (T_δ - t) ^ (1 / (1 + beta)) ≤ v_δ t x := fun x ↦
    rpow_lower_bound_of_ode_ineq hp.beta_pos hq.pos_time
      (fun t ht ↦ hsol.v_pos (by rwa [timeInterval_coe]) x)
      (fun t ht ↦ by
        have ht' : t ∈ timeInterval (T_δ : WithTop ℝ) := by rwa [timeInterval_coe]
        have hd := hsol.hasDerivWithinAt_v ht' x
        rwa [← hsol.derivWithin_v ht' x] at hd)
      (fun t ht ↦ (hderiv t ht x).2)
  exact ⟨fun x ↦ (hpt x).2, hT_le_one, hderiv,
    fun x ↦ ⟨(hu_aux x).1, (hv_aux x).1⟩,
    fun t ht x ↦ ⟨(hu_aux x).2 t ht, (hv_aux x).2 t ht⟩⟩

private lemma shooting_exponent_pos {p alpha beta : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hp_lt : p - beta < 1) :
    0 < 1 + alpha ∧ 0 < 1 + beta ∧ 0 < 1 + beta - p ∧ 0 < (1 + beta - p) / (1 + beta) :=
  ⟨by linarith, by linarith, by linarith, div_pos (by linarith) (by linarith)⟩

private lemma exp_rpow_lower_bound_of_coupled_ode {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (_hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam p alpha beta T_fin : ℝ} (hlam : 0 < lam) (hp : 0 < p) (halpha : 0 < alpha)
    (hbeta : 0 < beta) (hp_lt : p - beta < 1) (_hT : 0 < T_fin)
    {u v : ℝ → C(closure Ω, ℝ)}
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hu_deriv : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ u s x)
        (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
        (timeInterval (T_fin : WithTop ℝ)) t)
    (hv_lower : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, (T_fin - t) ^ (1 / (1 + beta)) ≤ v t x)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_t : t₀ ≤ t) (ht : t < T_fin) (x : closure Ω) :
    Real.exp ((1 + alpha) * t) * (u t x) ^ (1 + alpha) ≥
      Real.exp ((1 + alpha) * t₀) * (u t₀ x) ^ (1 + alpha) -
      (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) *
      Real.exp ((1 + alpha) * T_fin) *
      ((T_fin - t₀) ^ ((1 + beta - p) / (1 + beta)) -
       (T_fin - t) ^ ((1 + beta - p) / (1 + beta))) := by
  obtain ⟨h1a, h1b, h1bp, hγ⟩ := shooting_exponent_pos halpha hbeta hp_lt
  let γ : ℝ := (1 + beta - p) / (1 + beta)
  let C₀ : ℝ := (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) * Real.exp ((1 + alpha) * T_fin)
  let Φ : ℝ → ℝ := fun s ↦ Real.exp ((1 + alpha) * s) * (u s x) ^ (1 + alpha) -
    C₀ * (T_fin - s) ^ γ
  have hIco_eq : Set.Ico 0 T_fin = timeInterval (T_fin : WithTop ℝ) := (timeInterval_coe T_fin).symm
  have hΦ_deriv : ∀ s ∈ Set.Icc t₀ t,
      HasDerivWithinAt Φ
        ((1 + alpha) * Real.exp ((1 + alpha) * s) *
          ((u s x) ^ (1 + alpha) +
           (u s x) ^ alpha *
             (nonlocalDiff Ω J (u s) x - lam * (v s x) ^ (-p) * (u s x) ^ (-alpha))) +
         C₀ * γ * (T_fin - s) ^ (γ - 1))
        (Set.Icc t₀ t) s := by
    intro s hs
    have hs_ico : s ∈ Set.Ico 0 T_fin := ⟨ht₀.trans hs.1, hs.2.trans_lt ht⟩
    have hdu := (hu_deriv s hs_ico x).mono
      (fun (r : ℝ) (hr : r ∈ Set.Icc t₀ t) ↦ hIco_eq ▸ ⟨ht₀.trans hr.1, hr.2.trans_lt ht⟩)
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp ((1 + alpha) * r))
        (Real.exp ((1 + alpha) * s) * (1 + alpha)) (Set.Icc t₀ t) s := by
      simpa using (((hasDerivAt_id' s).const_mul (1 + alpha)).exp).hasDerivWithinAt
    have hpow := hdu.rpow_const (Or.inl (hu_pos s hs_ico x).ne') (p := 1 + alpha)
    have hterm1 : HasDerivWithinAt (fun r ↦ Real.exp ((1 + alpha) * r) * (u r x) ^ (1 + alpha))
        ((1 + alpha) * Real.exp ((1 + alpha) * s) *
          ((u s x) ^ (1 + alpha) +
           (u s x) ^ alpha *
             (nonlocalDiff Ω J (u s) x - lam * (v s x) ^ (-p) * (u s x) ^ (-alpha))))
        (Set.Icc t₀ t) s := by
      convert hexp.mul hpow using 1
      rw [show 1 + alpha - 1 = alpha by ring]; ring
    have hrpow_deriv := (((hasDerivAt_id' s).const_sub T_fin).rpow_const
      (Or.inl (sub_pos.mpr hs_ico.2).ne') (p := γ))
    have hterm2 : HasDerivWithinAt (fun r ↦ C₀ * (T_fin - r) ^ γ)
        (-(C₀ * γ * (T_fin - s) ^ (γ - 1))) (Set.Icc t₀ t) s := by
      convert (hrpow_deriv.const_mul C₀).hasDerivWithinAt using 1; ring
    convert hterm1.sub hterm2 using 1; ring
  have hmono : MonotoneOn Φ (Set.Icc t₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t)
      (fun s hs ↦ (hΦ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ ?_)
    have hs_ico : s ∈ Set.Ico 0 T_fin :=
      ⟨ht₀.trans (interior_subset hs).1, (interior_subset hs).2.trans_lt ht⟩
    have hu_s := hu_pos s hs_ico x
    have hv_s := hv_pos s hs_ico x
    have hdiff_ge : -(u s x) ≤ nonlocalDiff Ω J (u s) x := by
      rw [nonlocalDiff_def]
      have h1 : 0 ≤ ∫ y in Ω, J (x.1 - y) * extendZero (u s) y := by
        refine integral_nonneg fun y ↦ ?_
        by_cases hy : y ∈ closure Ω
        · rw [extendZero_of_mem _ hy]
          exact mul_nonneg (hJ.nonneg _) (hu_pos s hs_ico _).le
        · rw [extendZero_def, Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)),
            Pi.zero_apply, mul_zero]
      have h2 : 0 ≤ complementIntegral Ω J x.1 := complementIntegral_nonneg Ω hJ.nonneg x.1
      linarith
    have hcancel : (u s x) ^ alpha * (lam * (v s x) ^ (-p) * (u s x) ^ (-alpha)) =
        lam * (v s x) ^ (-p) := by
      calc (u s x) ^ alpha * (lam * (v s x) ^ (-p) * (u s x) ^ (-alpha))
          = lam * (v s x) ^ (-p) * ((u s x) ^ alpha * (u s x) ^ (-alpha)) := by ring
        _ = lam * (v s x) ^ (-p) * (u s x) ^ (alpha + -alpha) := by rw [← Real.rpow_add hu_s]
        _ = lam * (v s x) ^ (-p) := by simp
    have hu_ode : -(lam * (v s x) ^ (-p)) ≤ (u s x) ^ (1 + alpha) +
        (u s x) ^ alpha *
          (nonlocalDiff Ω J (u s) x - lam * (v s x) ^ (-p) * (u s x) ^ (-alpha)) := by
      rw [mul_sub, hcancel]
      have h1 : -((u s x) ^ (1 + alpha)) ≤ (u s x) ^ alpha * nonlocalDiff Ω J (u s) x := by
        calc -((u s x) ^ (1 + alpha))
            = (u s x) ^ alpha * (-(u s x)) := by
              rw [add_comm, Real.rpow_add_one hu_s.ne']; ring
          _ ≤ (u s x) ^ alpha * nonlocalDiff Ω J (u s) x :=
              mul_le_mul_of_nonneg_left hdiff_ge (Real.rpow_nonneg hu_s.le _)
      linarith
    have hv_pow : (v s x) ^ (-p) ≤ (T_fin - s) ^ (γ - 1) := by
      have hsub_pos : 0 < T_fin - s := sub_pos.mpr hs_ico.2
      have h1 : (v s x) ^ (-p) ≤ ((T_fin - s) ^ (1 / (1 + beta))) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hsub_pos _) (hv_lower s hs_ico x)
          (neg_nonpos.mpr hp.le)
      rw [← Real.rpow_mul hsub_pos.le] at h1
      have hexp : 1 / (1 + beta) * -p = γ - 1 := by
        dsimp [γ]; field_simp [h1b.ne']; ring
      rwa [hexp] at h1
    have hcoeff : C₀ * γ = lam * (1 + alpha) * Real.exp ((1 + alpha) * T_fin) := by
      dsimp [C₀, γ]; field_simp [h1b.ne', h1bp.ne']
    have hexp_le : Real.exp ((1 + alpha) * s) ≤ Real.exp ((1 + alpha) * T_fin) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_ico.2.le h1a.le)
    have hmain := mul_le_mul_of_nonneg_left hu_ode
      (mul_nonneg h1a.le (Real.exp_pos ((1 + alpha) * s)).le)
    have hmain2 : -(C₀ * γ * (T_fin - s) ^ (γ - 1)) ≤
        -((1 + alpha) * Real.exp ((1 + alpha) * s) * (lam * (v s x) ^ (-p))) := by
      rw [hcoeff]
      have h1 : (1 + alpha) * Real.exp ((1 + alpha) * s) * (lam * (v s x) ^ (-p)) ≤
          lam * (1 + alpha) * Real.exp ((1 + alpha) * T_fin) * (T_fin - s) ^ (γ - 1) := by
        calc (1 + alpha) * Real.exp ((1 + alpha) * s) * (lam * (v s x) ^ (-p))
            = (lam * (1 + alpha) * Real.exp ((1 + alpha) * s)) * (v s x) ^ (-p) := by ring
          _ ≤ (lam * (1 + alpha) * Real.exp ((1 + alpha) * T_fin)) * (T_fin - s) ^ (γ - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hlam.le h1a.le)) hv_pow
                (Real.rpow_nonneg hv_s.le _)
                (mul_nonneg (mul_nonneg hlam.le h1a.le) (Real.exp_pos ((1 + alpha) * T_fin)).le)
      linarith
    linarith
  have hle := hmono (Set.left_mem_Icc.mpr ht₀_t) (Set.right_mem_Icc.mpr ht₀_t) ht₀_t
  dsimp [Φ, C₀, γ] at hle; linarith

private lemma not_quenchesComponent_of_small_horizon {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam p alpha beta T_fin u_init_min : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hp_lt : p - beta < 1)
    (hT : 0 < T_fin) (hT_le_one : T_fin ≤ 1) (hu_init : 0 < u_init_min)
    {u v : ℝ → C(closure Ω, ℝ)}
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hu_deriv : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ u s x)
        (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
        (timeInterval (T_fin : WithTop ℝ)) t)
    (hv_lower : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, (T_fin - t) ^ (1 / (1 + beta)) ≤ v t x)
    (hu₀_ge : ∀ x : closure Ω, u_init_min ≤ u 0 x)
    (hhorizon :
      ((lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) * Real.exp (1 + alpha)) *
        T_fin ^ ((1 + beta - p) / (1 + beta)) ≤ u_init_min ^ (1 + alpha) / 2) :
    ¬ QuenchesComponent T_fin u := by
  obtain ⟨h1a, h1b, h1bp, hγ⟩ := shooting_exponent_pos halpha hbeta hp_lt
  let γ : ℝ := (1 + beta - p) / (1 + beta)
  let A₁ : ℝ := u_init_min ^ (1 + alpha)
  let B₀ : ℝ := (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) * Real.exp (1 + alpha)
  have hA₁ : 0 < A₁ := Real.rpow_pos_of_pos hu_init _
  refine not_quenchesComponent_of_lower_bound
    (δ := ((A₁ / 2) * Real.exp (-(1 + alpha))) ^ (1 / (1 + alpha))) hT hΩ.nonempty
    (Real.rpow_pos_of_pos (mul_pos (half_pos hA₁) (Real.exp_pos _)) _) fun t ht x ↦ ?_
  have hest := exp_rpow_lower_bound_of_coupled_ode hΩ hJ hlam hp halpha hbeta hp_lt hT
    hu_pos hv_pos hu_deriv hv_lower le_rfl ht.1 ht.2 x
  rw [mul_zero, Real.exp_zero, one_mul, sub_zero] at hest
  have hinit_ge : A₁ ≤ (u 0 x) ^ (1 + alpha) := Real.rpow_le_rpow hu_init.le (hu₀_ge x) h1a.le
  have hexp_T : Real.exp ((1 + alpha) * T_fin) ≤ Real.exp (1 + alpha) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsub_nn : 0 ≤ (T_fin - t) ^ γ := Real.rpow_nonneg (sub_pos.mpr ht.2).le _
  have hcoeff_nn : 0 ≤ lam * (1 + alpha) * (1 + beta) / (1 + beta - p) :=
    div_nonneg (mul_nonneg (mul_nonneg hlam.le h1a.le) h1b.le) h1bp.le
  have h2 : (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) *
      Real.exp ((1 + alpha) * T_fin) * (T_fin ^ γ - (T_fin - t) ^ γ) ≤ B₀ * T_fin ^ γ := by
    have hsub_le : T_fin ^ γ - (T_fin - t) ^ γ ≤ T_fin ^ γ := by linarith
    have hsub_ge : 0 ≤ T_fin ^ γ - (T_fin - t) ^ γ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (sub_pos.mpr ht.2).le (by linarith [ht.1]) hγ.le)
    have hmul1 : (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) *
        Real.exp ((1 + alpha) * T_fin) * (T_fin ^ γ - (T_fin - t) ^ γ) ≤
        B₀ * (T_fin ^ γ - (T_fin - t) ^ γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_T hcoeff_nn) hsub_ge
    exact hmul1.trans (mul_le_mul_of_nonneg_left hsub_le
      (mul_nonneg hcoeff_nn (Real.exp_pos _).le))
  have h3 : A₁ / 2 ≤ Real.exp ((1 + alpha) * t) * (u t x) ^ (1 + alpha) := by
    dsimp [γ, B₀, A₁] at h2 hhorizon; linarith
  have hexp_t : Real.exp ((1 + alpha) * t) ≤ Real.exp (1 + alpha) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2.le])
  have hu_t := hu_pos t ht x
  have h4 : (A₁ / 2) * Real.exp (-(1 + alpha)) ≤ (u t x) ^ (1 + alpha) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc A₁ / 2 ≤ Real.exp ((1 + alpha) * t) * (u t x) ^ (1 + alpha) := h3
      _ ≤ Real.exp (1 + alpha) * (u t x) ^ (1 + alpha) :=
          mul_le_mul_of_nonneg_right hexp_t (Real.rpow_nonneg hu_t.le _)
      _ = (u t x) ^ (1 + alpha) * Real.exp (1 + alpha) := mul_comm _ _
  have h5 := Real.rpow_le_rpow (mul_nonneg (half_pos hA₁).le (Real.exp_pos _).le) h4
    (div_nonneg zero_le_one h1a.le)
  rw [← Real.rpow_mul hu_t.le, mul_one_div_cancel h1a.ne', Real.rpow_one] at h5
  exact h5

private lemma not_quenchesComponent_of_near_t_hat {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam p alpha beta T_fin c t_hat ε : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hp_lt : p - beta < 1)
    (hT : 0 < T_fin) (hc : 0 < c) (ht_hat : t_hat ∈ Set.Ico 0 T_fin)
    (_hε : 0 < ε) (hε_one : ε ≤ 1) (hT_sub : T_fin - t_hat < ε)
    {u v : ℝ → C(closure Ω, ℝ)}
    (hu_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < u t x)
    (hv_pos : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, 0 < v t x)
    (hu_anti : ∀ x : closure Ω, AntitoneOn (fun t ↦ u t x) (Set.Ico 0 T_fin))
    (hu_deriv : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ u s x)
        (nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha))
        (timeInterval (T_fin : WithTop ℝ)) t)
    (hv_lower : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, (T_fin - t) ^ (1 / (1 + beta)) ≤ v t x)
    (hu_hat : ∀ x : closure Ω, c / 2 ≤ u t_hat x)
    (heps_bd : (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) *
      ε ^ ((1 + beta - p) / (1 + beta)) ≤ (c * Real.exp (-1) / 2) ^ (1 + alpha) / 2) :
    ¬ QuenchesComponent T_fin u := by
  obtain ⟨h1a, h1b, h1bp, hγ⟩ := shooting_exponent_pos halpha hbeta hp_lt
  let γ : ℝ := (1 + beta - p) / (1 + beta)
  let A₀ : ℝ := (c * Real.exp (-1) / 2) ^ (1 + alpha)
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) _
  refine not_quenchesComponent_of_lower_bound (δ := (A₀ / 2) ^ (1 / (1 + alpha))) hT hΩ.nonempty
    (Real.rpow_pos_of_pos (half_pos hA₀) _) fun t ht x ↦ ?_
  rcases le_total t t_hat with hle | hge
  · have hA₀_le : A₀ / 2 ≤ (c / 2) ^ (1 + alpha) := by
      dsimp [A₀]
      have h3 : c * Real.exp (-1) / 2 ≤ c / 2 := by
        have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith
      have h4 := Real.rpow_le_rpow (by positivity) h3 h1a.le
      linarith
    have h5 := Real.rpow_le_rpow (half_pos hA₀).le hA₀_le (div_nonneg zero_le_one h1a.le)
    rw [← Real.rpow_mul (half_pos hc).le, mul_one_div_cancel h1a.ne', Real.rpow_one] at h5
    exact h5.trans ((hu_hat x).trans (hu_anti x ht ht_hat hle))
  · have hest := exp_rpow_lower_bound_of_coupled_ode hΩ hJ hlam hp halpha hbeta hp_lt hT
      hu_pos hv_pos hu_deriv hv_lower ht_hat.1 hge ht.2 x
    have hexp_hat : Real.exp ((1 + alpha) * T_fin) * A₀ ≤
        Real.exp ((1 + alpha) * t_hat) * (u t_hat x) ^ (1 + alpha) := by
      have h1 : Real.exp ((1 + alpha) * T_fin) * (Real.exp (-1)) ^ (1 + alpha) ≤
          Real.exp ((1 + alpha) * t_hat) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h2 : A₀ = (c / 2) ^ (1 + alpha) * (Real.exp (-1)) ^ (1 + alpha) := by
        dsimp [A₀]
        rw [show c * Real.exp (-1) / 2 = (c / 2) * Real.exp (-1) by ring,
          Real.mul_rpow (half_pos hc).le (Real.exp_pos _).le]
      calc Real.exp ((1 + alpha) * T_fin) * A₀
          = (Real.exp ((1 + alpha) * T_fin) * (Real.exp (-1)) ^ (1 + alpha)) *
              (c / 2) ^ (1 + alpha) := by rw [h2]; ring
        _ ≤ Real.exp ((1 + alpha) * t_hat) * (u t_hat x) ^ (1 + alpha) :=
            mul_le_mul h1 (Real.rpow_le_rpow (half_pos hc).le (hu_hat x) h1a.le)
              (Real.rpow_nonneg (half_pos hc).le _) (Real.exp_pos _).le
    have hrpow_sub : (T_fin - t_hat) ^ γ - (T_fin - t) ^ γ ≤ ε ^ γ := by
      have h1 : 0 ≤ (T_fin - t) ^ γ := Real.rpow_nonneg (sub_pos.mpr ht.2).le _
      have h2 : (T_fin - t_hat) ^ γ ≤ ε ^ γ :=
        Real.rpow_le_rpow (sub_pos.mpr ht_hat.2).le hT_sub.le hγ.le
      linarith
    have h3 : Real.exp ((1 + alpha) * T_fin) * (A₀ / 2) ≤
        Real.exp ((1 + alpha) * t) * (u t x) ^ (1 + alpha) := by
      dsimp [A₀, γ] at hexp_hat hrpow_sub heps_bd
      have h4 := mul_le_mul_of_nonneg_left hrpow_sub
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hlam.le h1a.le) h1b.le) h1bp.le)
          (Real.exp_pos ((1 + alpha) * T_fin)).le)
      nlinarith [Real.exp_pos ((1 + alpha) * T_fin)]
    have hexp_t_le : Real.exp ((1 + alpha) * t) ≤ Real.exp ((1 + alpha) * T_fin) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le h1a.le)
    have hu_t := hu_pos t ht x
    have h4 : A₀ / 2 ≤ (u t x) ^ (1 + alpha) := by
      have h5 : Real.exp ((1 + alpha) * T_fin) * (A₀ / 2) ≤
          Real.exp ((1 + alpha) * T_fin) * (u t x) ^ (1 + alpha) :=
        h3.trans (mul_le_mul_of_nonneg_right hexp_t_le (Real.rpow_nonneg hu_t.le _))
      exact le_of_mul_le_mul_left h5 (Real.exp_pos _)
    have h5 := Real.rpow_le_rpow (half_pos hA₀).le h4 (div_nonneg zero_le_one h1a.le)
    rw [← Real.rpow_mul hu_t.le, mul_one_div_cancel h1a.ne', Real.rpow_one] at h5
    exact h5

private lemma shooting_dist_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (u₀ v₀ : C(closure Ω, ℝ))
    {δ δ₀ ρ : ℝ} (hdist : |δ - δ₀| < ρ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    let M_init : ℝ := max ‖u₀‖ (max ‖v₀‖ 1)
    0 < M_init ∧ ‖δ • u₀ - δ₀ • u₀‖ < ρ * M_init ∧ ‖(1 - δ) • v₀ - (1 - δ₀) • v₀‖ < ρ * M_init := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let M_init : ℝ := max ‖u₀‖ (max ‖v₀‖ 1)
  have hM_init : 0 < M_init := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hM_init, ?_, ?_⟩
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |δ - δ₀| * ‖u₀‖ ≤ |δ - δ₀| * M_init :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    exact h1.trans_lt (mul_lt_mul_of_pos_right hdist hM_init)
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      show (1 - δ) - (1 - δ₀) = -(δ - δ₀) by ring, abs_neg]
    have h1 : |δ - δ₀| * ‖v₀‖ ≤ |δ - δ₀| * M_init :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)
    exact h1.trans_lt (mul_lt_mul_of_pos_right hdist hM_init)

private lemma shooting_cont_dep_at {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    {t_hat η : ℝ} (ht_hat : t_hat ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀))
    (hη : 0 < η) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∃ ρ > 0, ∀ {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1), |δ - δ₀| < ρ →
      t_hat ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ) ∧
      ‖shootingSolU hΩ hJ hp hadm hδ t_hat -
        shootingSolU hΩ hJ hp hadm hδ₀ t_hat‖ < η ∧
      ‖shootingSolV hΩ hJ hp hadm hδ t_hat -
        shootingSolV hΩ hJ hp hadm hδ₀ t_hat‖ < η := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hsol₀ := shooting_isClassicalSolution hΩ hJ hp hadm hδ₀
  have hq₀ := shooting_quenches hΩ hJ hp hadm hδ₀
  have hwp := (afjWellPosednessHypothesis_iff Ω J lam mu p q alpha beta).mp
    (afjWellPosedness Ω J lam mu p q alpha beta)
  obtain ⟨T_can₀, u_can₀, v_can₀, _, _, _, huniq₀, hcont₀⟩ :=
    hwp hΩ hJ hp (δ₀ • u₀) ((1 - δ₀) • v₀) (fun x ↦ ⟨hsol₀.u₀_pos x, hsol₀.v₀_pos x⟩)
  obtain ⟨hT₀_eq, huv₀_eq⟩ := huniq₀ _ _ _ hsol₀
    (Or.inr ⟨shootingQuenchingTime hΩ hJ hp hadm hδ₀, rfl, hq₀⟩)
  have ht_in₀ : t_hat ∈ timeInterval T_can₀ := by
    rw [← hT₀_eq, timeInterval_coe]
    exact ht_hat
  obtain ⟨ρ₀, hρ₀, hdep⟩ := hcont₀ t_hat ht_in₀ η hη
  let M_init : ℝ := max ‖u₀‖ (max ‖v₀‖ 1)
  have hM_init : 0 < M_init := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ρ₀ / M_init, div_pos hρ₀ hM_init, fun {δ} hδ hdist ↦ ?_⟩
  have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
  have hq := shooting_quenches hΩ hJ hp hadm hδ
  obtain ⟨_, hdu_lt, hdv_lt⟩ := shooting_dist_bounds hΩ u₀ v₀ hdist
  have hmul_rho : (ρ₀ / M_init) * M_init = ρ₀ := div_mul_cancel₀ _ hM_init.ne'
  rw [hmul_rho] at hdu_lt hdv_lt
  obtain ⟨T', u', v', hsol', hdic', ht'_in, hu'_close, hv'_close⟩ :=
    hdep (δ • u₀) ((1 - δ) • v₀) (fun x ↦ ⟨hsol.u₀_pos x, hsol.v₀_pos x⟩) hdu_lt hdv_lt
  obtain ⟨T_can, u_can, v_can, _, _, _, huniq, _⟩ :=
    hwp hΩ hJ hp (δ • u₀) ((1 - δ) • v₀) (fun x ↦ ⟨hsol.u₀_pos x, hsol.v₀_pos x⟩)
  obtain ⟨hT1, huv1⟩ := huniq _ _ _ hsol
    (Or.inr ⟨shootingQuenchingTime hΩ hJ hp hadm hδ, rfl, hq⟩)
  obtain ⟨hT2, huv2⟩ := huniq _ _ _ hsol' hdic'
  have ht'_can : t_hat ∈ timeInterval T_can := by rwa [hT2] at ht'_in
  have ht_ico_δ : t_hat ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ) := by
    have h1 : t_hat ∈ timeInterval ((shootingQuenchingTime hΩ hJ hp hadm hδ : ℝ) :
        WithTop ℝ) := by rwa [hT1]
    rwa [timeInterval_coe] at h1
  rw [(huv2 t_hat ht'_can).1, ← (huv1 t_hat ht'_can).1, ← (huv₀_eq t_hat ht_in₀).1] at hu'_close
  rw [(huv2 t_hat ht'_can).2, ← (huv1 t_hat ht'_can).2, ← (huv₀_eq t_hat ht_in₀).2] at hv'_close
  exact ⟨ht_ico_δ, hu'_close, hv'_close⟩

private lemma exists_small_horizon_param {lam p alpha beta u_init_min : ℝ}
    (hlam : 0 < lam) (_hp : 0 < p) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hp_lt : p - beta < 1) (hu_init : 0 < u_init_min) :
    ∃ η₀ > 0, η₀ ≤ 1 / 2 ∧
      ∀ T_fin : ℝ, 0 < T_fin → T_fin ≤ (η₀ / 2) ^ (1 + beta) →
        ((lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) * Real.exp (1 + alpha)) *
          T_fin ^ ((1 + beta - p) / (1 + beta)) ≤
          ((1 / 2 : ℝ) * u_init_min) ^ (1 + alpha) / 2 := by
  obtain ⟨h1a, h1b, h1bp, hγ⟩ := shooting_exponent_pos halpha hbeta hp_lt
  let γ : ℝ := (1 + beta - p) / (1 + beta)
  let A₁ : ℝ := ((1 / 2 : ℝ) * u_init_min) ^ (1 + alpha)
  have hA₁ : 0 < A₁ := Real.rpow_pos_of_pos (mul_pos (by norm_num) hu_init) _
  let B₀ : ℝ := (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) * Real.exp (1 + alpha)
  have hB₀ : 0 < B₀ := mul_pos (div_pos (mul_pos (mul_pos hlam h1a) h1b) h1bp) (Real.exp_pos _)
  let η₀ : ℝ := min (1 / 2 : ℝ) ((A₁ / (2 * B₀)) ^ (1 / ((1 + beta) * γ)))
  have hη₀ : 0 < η₀ := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hA₁ (mul_pos two_pos hB₀)) _)
  refine ⟨η₀, hη₀, min_le_left _ _, fun T_fin hT hT_le ↦ ?_⟩
  have h1 : T_fin ^ γ ≤ ((η₀ / 2) ^ (1 + beta)) ^ γ := Real.rpow_le_rpow hT.le hT_le hγ.le
  rw [← Real.rpow_mul (half_pos hη₀).le] at h1
  have h2 : η₀ / 2 ≤ (A₁ / (2 * B₀)) ^ (1 / ((1 + beta) * γ)) :=
    (half_le_self hη₀.le).trans (min_le_right _ _)
  have h3 := Real.rpow_le_rpow (half_pos hη₀).le h2 (mul_pos h1b hγ).le
  rw [← Real.rpow_mul (div_pos hA₁ (mul_pos two_pos hB₀)).le,
    one_div_mul_cancel (mul_pos h1b hγ).ne', Real.rpow_one] at h3
  have hcancel : B₀ * (A₁ / (2 * B₀)) = A₁ / 2 := by field_simp [hB₀.ne']
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hB₀.le
  rwa [hcancel] at h4

private lemma exists_open_ball_horizon_param {lam p alpha beta T₀ c : ℝ}
    (hlam : 0 < lam) (_hp : 0 < p) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hp_lt : p - beta < 1) (hT₀ : 0 < T₀) (hc : 0 < c) :
    ∃ ε > 0, ε ≤ T₀ / 2 ∧ ε ≤ 1 ∧
      (lam * (1 + alpha) * (1 + beta) / (1 + beta - p)) *
        ε ^ ((1 + beta - p) / (1 + beta)) ≤ (c * Real.exp (-1) / 2) ^ (1 + alpha) / 2 := by
  obtain ⟨h1a, h1b, h1bp, hγ⟩ := shooting_exponent_pos halpha hbeta hp_lt
  let γ : ℝ := (1 + beta - p) / (1 + beta)
  let A₀ : ℝ := (c * Real.exp (-1) / 2) ^ (1 + alpha)
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) _
  let B₀ : ℝ := lam * (1 + alpha) * (1 + beta) / (1 + beta - p)
  have hB₀ : 0 < B₀ := div_pos (mul_pos (mul_pos hlam h1a) h1b) h1bp
  let ε : ℝ := min (min (T₀ / 2) 1) ((A₀ / (2 * B₀)) ^ (1 / γ))
  have hε : 0 < ε := lt_min (lt_min (half_pos hT₀) zero_lt_one)
    (Real.rpow_pos_of_pos (div_pos hA₀ (mul_pos two_pos hB₀)) _)
  refine ⟨ε, hε, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have h2 := Real.rpow_le_rpow hε.le (min_le_right _ _ : ε ≤ (A₀ / (2 * B₀)) ^ (1 / γ)) hγ.le
  rw [← Real.rpow_mul (div_pos hA₀ (mul_pos two_pos hB₀)).le,
    one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
  have hcancel : B₀ * (A₀ / (2 * B₀)) = A₀ / 2 := by field_simp [hB₀.ne']
  have h3 := mul_le_mul_of_nonneg_left h2 hB₀.le
  rwa [hcancel] at h3

end ShootingHelpers

/-- Nonemptiness of the single-component shooting sets $A^+$ and $A^-$ when
$p - \beta, q - \alpha < 1$ (Lemma 4.7, `lema.sets.nonempty`). -/
theorem shootingSets_nonempty {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    (hp_lt : p - beta < 1) (hq_lt : q - alpha < 1) :
    (shootingSetOnlyV hΩ hJ hp hadm).Nonempty ∧
    (shootingSetOnlyU hΩ hJ hp hadm).Nonempty := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨hpos₀, hu₀_norm, hv₀_norm⟩ := (admissibleShootingData_iff hΩ lam mu p q u₀ v₀).mp hadm
  obtain ⟨a₀, ha₀⟩ := hΩ.nonempty
  let x₀ : closure Ω := ⟨a₀, subset_closure ha₀⟩
  have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
  have h1b : 0 < 1 + beta := by linarith [hp.beta_pos]
  refine ⟨?_, ?_⟩
  · let mu_min : ℝ := spatialMin u₀
    have hmu_pos : 0 < mu_min := spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded u₀
      fun x ↦ (hpos₀ x).1
    obtain ⟨η₀, hη₀, hη₀_le, hη₀_bd⟩ := exists_small_horizon_param
      hp.lam_pos hp.p_pos hp.alpha_pos hp.beta_pos hp_lt hmu_pos
    let δ : ℝ := 1 - η₀ / 2
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
    have hq := shooting_quenches hΩ hJ hp hadm hδ
    have hbnds := shooting_pointwise_bounds hΩ hJ hp hadm hδ
    dsimp only at hbnds
    set T_δ := shootingQuenchingTime hΩ hJ hp hadm hδ
    set u_δ := shootingSolU hΩ hJ hp hadm hδ
    have hT_le_bd : T_δ ≤ (η₀ / 2) ^ (1 + beta) := by
      have hv_le : v₀ x₀ ≤ 1 :=
        ((le_abs_self _).trans (v₀.norm_coe_le_norm x₀)).trans (hv₀_norm.trans (min_le_left _ _))
      have h1δ_eq : 1 - δ = η₀ / 2 := by dsimp [δ]; ring
      have hpow := Real.rpow_le_rpow (mul_nonneg (sub_pos.mpr hδ.2).le (hpos₀ x₀).2.le)
        (mul_le_of_le_one_right (sub_pos.mpr hδ.2).le hv_le) h1b.le
      rw [← h1δ_eq]
      exact ((hbnds.1 x₀).trans (min_le_right _ _)).trans
        ((div_le_div_of_nonneg_right hpow h1b.le).trans
          (div_le_self (Real.rpow_nonneg (sub_pos.mpr hδ.2).le _) (by linarith [hp.beta_pos])))
    have hnotu : ¬ QuenchesComponent T_δ u_δ :=
      not_quenchesComponent_of_small_horizon hΩ hJ hp.lam_pos hp.p_pos hp.alpha_pos hp.beta_pos
        hp_lt hq.pos_time hbnds.2.1 (mul_pos (by norm_num) hmu_pos)
        (fun s hs y ↦ hsol.u_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.v_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.hasDerivWithinAt_u (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ (hbnds.2.2.2.2 s hs y).2)
        (fun y ↦ by
          have h0 : u_δ 0 y = δ * u₀ y := by simpa using DFunLike.congr_fun hsol.u_init y
          rw [h0]
          exact mul_le_mul (by dsimp [δ]; linarith) (spatialMin_le hΩ.isBounded u₀ y)
            hmu_pos.le (by dsimp [δ]; linarith))
        (hη₀_bd T_δ hq.pos_time hT_le_bd)
    exact ⟨δ, hδ, hnotu, (quenchesComponent_or_of_quenches hq
      (shooting_pos_on_Ico hΩ hJ hp hadm hδ) hΩ.nonempty hΩ.isBounded).resolve_left hnotu⟩
  · let mv_min : ℝ := spatialMin v₀
    have hmv_pos : 0 < mv_min := spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded v₀
      fun x ↦ (hpos₀ x).2
    obtain ⟨η₀, hη₀, hη₀_le, hη₀_bd⟩ := exists_small_horizon_param
      hp.mu_pos hp.q_pos hp.beta_pos hp.alpha_pos hq_lt hmv_pos
    let δ : ℝ := η₀ / 2
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
    have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
    have hq := shooting_quenches hΩ hJ hp hadm hδ
    have hbnds := shooting_pointwise_bounds hΩ hJ hp hadm hδ
    dsimp only at hbnds
    set T_δ := shootingQuenchingTime hΩ hJ hp hadm hδ
    set v_δ := shootingSolV hΩ hJ hp hadm hδ
    have hT_le_bd : T_δ ≤ (η₀ / 2) ^ (1 + alpha) := by
      have hu_le : u₀ x₀ ≤ 1 :=
        ((le_abs_self _).trans (u₀.norm_coe_le_norm x₀)).trans (hu₀_norm.trans (min_le_left _ _))
      have hpow := Real.rpow_le_rpow (mul_nonneg hδ.1.le (hpos₀ x₀).1.le)
        (mul_le_of_le_one_right hδ.1.le hu_le) h1a.le
      exact ((hbnds.1 x₀).trans (min_le_left _ _)).trans
        ((div_le_div_of_nonneg_right hpow h1a.le).trans
          (div_le_self (Real.rpow_nonneg hδ.1.le _) (by linarith [hp.alpha_pos])))
    have hnotv : ¬ QuenchesComponent T_δ v_δ :=
      not_quenchesComponent_of_small_horizon hΩ hJ hp.mu_pos hp.q_pos hp.beta_pos hp.alpha_pos
        hq_lt hq.pos_time hbnds.2.1 (mul_pos (by norm_num) hmv_pos)
        (fun s hs y ↦ hsol.v_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.u_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.hasDerivWithinAt_v (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ (hbnds.2.2.2.2 s hs y).1)
        (fun y ↦ by
          have h0 : v_δ 0 y = (1 - δ) * v₀ y := by simpa using DFunLike.congr_fun hsol.v_init y
          rw [h0]
          exact mul_le_mul (by dsimp [δ]; linarith) (spatialMin_le hΩ.isBounded v₀ y)
            hmv_pos.le (by dsimp [δ]; linarith))
        (hη₀_bd T_δ hq.pos_time hT_le_bd)
    exact ⟨δ, hδ, (quenchesComponent_or_of_quenches hq
      (shooting_pos_on_Ico hΩ hJ hp hadm hδ) hΩ.nonempty hΩ.isBounded).resolve_right hnotv,
      hnotv⟩

/-- Continuity of the shooting quenching time $\delta \mapsto T_\delta$ on $(0, 1)$
(Lemma 4.8). -/
theorem continuous_shootingQuenchingTime {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀) :
    Continuous (fun δ : Set.Ioo (0 : ℝ) 1 ↦
      shootingQuenchingTime hΩ hJ hp hadm δ.2) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [Metric.continuous_iff]
  rintro ⟨δ₀, hδ₀⟩ η hη
  have hq₀ := shooting_quenches hΩ hJ hp hadm hδ₀
  have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
  have h1b : 0 < 1 + beta := by linarith [hp.beta_pos]
  let ε₁ : ℝ := min (1 / 2 : ℝ) (min ((η / 2) ^ (1 / (1 + alpha)) / 2)
    ((η / 2) ^ (1 / (1 + beta)) / 2))
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (lt_min
    (half_pos (Real.rpow_pos_of_pos (half_pos hη) _))
    (half_pos (Real.rpow_pos_of_pos (half_pos hη) _)))
  have hε₁_u : 2 * ε₁ ≤ (η / 2) ^ (1 / (1 + alpha)) := by
    have h1 : ε₁ ≤ (η / 2) ^ (1 / (1 + alpha)) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε₁_v : 2 * ε₁ ≤ (η / 2) ^ (1 / (1 + beta)) := by
    have h1 : ε₁ ≤ (η / 2) ^ (1 / (1 + beta)) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hIco₀ : Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀) ∈
      nhdsWithin (shootingQuenchingTime hΩ hJ hp hadm hδ₀)
        (Set.Iio (shootingQuenchingTime hΩ hJ hp hadm hδ₀)) := Ico_mem_nhdsLT hq₀.pos_time
  obtain ⟨t_hat, ht_lt, ht_ico⟩ :=
    ((((quenches_iff _ _ _).mp hq₀).2.2 ε₁ hε₁).and_eventually hIco₀).exists
  obtain ⟨ρ, hρ, hdep⟩ := shooting_cont_dep_at hΩ hJ hp hadm hδ₀ ht_ico hε₁
  have hclose_of_rpow : ∀ {a dt w_min r_bnd : ℝ}, 0 < a → 0 < dt →
      dt ^ (1 / a) ≤ w_min → w_min < r_bnd → r_bnd ≤ (η / 2) ^ (1 / a) → dt < η / 2 := by
    intro a dt w_min r_bnd ha hdt h1 h2 h3
    have hw_nn : 0 ≤ w_min := (Real.rpow_nonneg hdt.le _).trans h1
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hdt.le _) h1 ha.le
    rw [← Real.rpow_mul hdt.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h4
    have h5 := (Real.rpow_lt_rpow hw_nn h2 ha).trans_le
      (Real.rpow_le_rpow (hw_nn.trans h2.le) h3 ha.le)
    rw [← Real.rpow_mul (half_pos hη).le, one_div_mul_cancel ha.ne', Real.rpow_one] at h5
    linarith
  refine ⟨ρ, hρ, fun ⟨δ, hδ⟩ hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  obtain ⟨ht_ico_δ, hu'_close, hv'_close⟩ := hdep hδ hdist
  have hbnds₀ := shooting_pointwise_bounds hΩ hJ hp hadm hδ₀
  have hbnds := shooting_pointwise_bounds hΩ hJ hp hadm hδ
  dsimp only at hbnds₀ hbnds
  have hT₀_close : shootingQuenchingTime hΩ hJ hp hadm hδ₀ - t_hat < η / 2 := by
    rcases min_lt_iff.mp ht_lt with hu_small | hv_small
    · obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded
        (shootingSolU hΩ hJ hp hadm hδ₀ t_hat)
      exact hclose_of_rpow h1a (sub_pos.mpr ht_ico.2)
        (hx ▸ (hbnds₀.2.2.2.2 t_hat ht_ico x).1) hu_small (by linarith)
    · obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded
        (shootingSolV hΩ hJ hp hadm hδ₀ t_hat)
      exact hclose_of_rpow h1b (sub_pos.mpr ht_ico.2)
        (hx ▸ (hbnds₀.2.2.2.2 t_hat ht_ico x).2) hv_small (by linarith)
  have hT_close : shootingQuenchingTime hΩ hJ hp hadm hδ - t_hat < η / 2 := by
    have hmin_δ : min (spatialMin (shootingSolU hΩ hJ hp hadm hδ t_hat))
        (spatialMin (shootingSolV hΩ hJ hp hadm hδ t_hat)) < 2 * ε₁ := by
      have hdu := (abs_le.mp (abs_spatialMin_sub_le hΩ.nonempty hΩ.isBounded
        (shootingSolU hΩ hJ hp hadm hδ t_hat)
        (shootingSolU hΩ hJ hp hadm hδ₀ t_hat))).2.trans_lt hu'_close
      have hdv := (abs_le.mp (abs_spatialMin_sub_le hΩ.nonempty hΩ.isBounded
        (shootingSolV hΩ hJ hp hadm hδ t_hat)
        (shootingSolV hΩ hJ hp hadm hδ₀ t_hat))).2.trans_lt hv'_close
      rcases min_lt_iff.mp ht_lt with hu_small | hv_small
      · exact (min_le_left _ _).trans_lt (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    rcases min_lt_iff.mp hmin_δ with hu_small | hv_small
    · obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded
        (shootingSolU hΩ hJ hp hadm hδ t_hat)
      exact hclose_of_rpow h1a (sub_pos.mpr ht_ico_δ.2)
        (hx ▸ (hbnds.2.2.2.2 t_hat ht_ico_δ x).1) hu_small hε₁_u
    · obtain ⟨x, hx⟩ := exists_spatialMin_eq hΩ.nonempty hΩ.isBounded
        (shootingSolV hΩ hJ hp hadm hδ t_hat)
      exact hclose_of_rpow h1b (sub_pos.mpr ht_ico_δ.2)
        (hx ▸ (hbnds.2.2.2.2 t_hat ht_ico_δ x).2) hv_small hε₁_v
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩ <;> linarith [ht_ico.2, ht_ico_δ.2]

/-- Openness of the single-component shooting sets $A^+$ and $A^-$ when
$p - \beta, q - \alpha < 1$ (Lemma 4.9, `lema.sets.open`). -/
theorem shootingSets_open {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    (hp_lt : p - beta < 1) (hq_lt : q - alpha < 1) :
    IsOpen (shootingSetOnlyV hΩ hJ hp hadm) ∧
    IsOpen (shootingSetOnlyU hΩ hJ hp hadm) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  refine ⟨?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro δ₀ ⟨hδ₀, hnu₀, _⟩
    have hsol₀ := shooting_isClassicalSolution hΩ hJ hp hadm hδ₀
    have hq₀ := shooting_quenches hΩ hJ hp hadm hδ₀
    have hbnds₀ := shooting_pointwise_bounds hΩ hJ hp hadm hδ₀
    dsimp only at hbnds₀
    have hpos_u₀ : ∀ t ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀),
        ∀ x : closure Ω, 0 < shootingSolU hΩ hJ hp hadm hδ₀ t x := fun t ht x ↦
      hsol₀.u_pos (by rwa [timeInterval_coe]) x
    obtain ⟨c, hc, hu₀_ge⟩ := exists_lower_bound_of_antitone_not_quenchesComponent
      hq₀.pos_time hΩ.nonempty hΩ.isBounded hpos_u₀ (fun x ↦ (hbnds₀.2.2.2.1 x).1) hnu₀
    obtain ⟨ε, hε, hε_half, hε_one, heps_bd⟩ := exists_open_ball_horizon_param
      hp.lam_pos hp.p_pos hp.alpha_pos hp.beta_pos hp_lt hq₀.pos_time hc
    let t_hat : ℝ := shootingQuenchingTime hΩ hJ hp hadm hδ₀ - ε / 3
    have ht_hat_ico : t_hat ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀) :=
      ⟨by dsimp [t_hat]; linarith [hq₀.pos_time], by dsimp [t_hat]; linarith⟩
    obtain ⟨ρ₁, hρ₁, hcont_T⟩ := Metric.continuous_iff.mp
      (continuous_shootingQuenchingTime hΩ hJ hp hadm) ⟨δ₀, hδ₀⟩ (ε / 4) (by positivity)
    obtain ⟨ρ₂, hρ₂, hdep⟩ := shooting_cont_dep_at hΩ hJ hp hadm hδ₀ ht_hat_ico
      (half_pos hc)
    let μ₂ : ℝ := min (min δ₀ (1 - δ₀)) (min ρ₁ ρ₂)
    refine ⟨μ₂, lt_min (lt_min hδ₀.1 (sub_pos.mpr hδ₀.2)) (lt_min hρ₁ hρ₂), fun δ hdist ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hdist
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : μ₂ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : μ₂ ≤ 1 - δ₀ := (min_le_left _ _).trans (min_le_right _ _)
      rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
    have hT_near : |shootingQuenchingTime hΩ hJ hp hadm hδ -
        shootingQuenchingTime hΩ hJ hp hadm hδ₀| < ε / 4 := by
      have h1 : dist (⟨δ, hδ⟩ : Set.Ioo (0 : ℝ) 1) ⟨δ₀, hδ₀⟩ < ρ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa [Real.dist_eq] using hcont_T ⟨δ, hδ⟩ h1
    obtain ⟨ht_ico_δ, hu'_close, _⟩ :=
      hdep hδ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
    have hq := shooting_quenches hΩ hJ hp hadm hδ
    have hbnds := shooting_pointwise_bounds hΩ hJ hp hadm hδ
    dsimp only at hbnds
    have hnotu : ¬ QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolU hΩ hJ hp hadm hδ) :=
      not_quenchesComponent_of_near_t_hat hΩ hJ hp.lam_pos hp.p_pos hp.alpha_pos hp.beta_pos
        hp_lt hq.pos_time hc ht_ico_δ hε hε_one
        (by have h1 := (abs_lt.mp hT_near).2; dsimp [t_hat] at h1 ⊢; linarith)
        (fun s hs y ↦ hsol.u_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.v_pos (by rwa [timeInterval_coe]) y)
        (fun y ↦ (hbnds.2.2.2.1 y).1)
        (fun s hs y ↦ hsol.hasDerivWithinAt_u (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ (hbnds.2.2.2.2 s hs y).2)
        (fun y ↦ by
          have h1 := (abs_le.mp (((shootingSolU hΩ hJ hp hadm hδ t_hat -
            shootingSolU hΩ hJ hp hadm hδ₀ t_hat).norm_coe_le_norm y).trans_lt
            hu'_close).le).1
          rw [ContinuousMap.sub_apply] at h1
          have h2 := hu₀_ge t_hat ht_hat_ico y
          linarith)
        heps_bd
    exact ⟨hδ, hnotu, (quenchesComponent_or_of_quenches hq
      (shooting_pos_on_Ico hΩ hJ hp hadm hδ) hΩ.nonempty hΩ.isBounded).resolve_left hnotu⟩
  · rw [Metric.isOpen_iff]
    rintro δ₀ ⟨hδ₀, _, hnv₀⟩
    have hsol₀ := shooting_isClassicalSolution hΩ hJ hp hadm hδ₀
    have hq₀ := shooting_quenches hΩ hJ hp hadm hδ₀
    have hbnds₀ := shooting_pointwise_bounds hΩ hJ hp hadm hδ₀
    dsimp only at hbnds₀
    have hpos_v₀ : ∀ t ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀),
        ∀ x : closure Ω, 0 < shootingSolV hΩ hJ hp hadm hδ₀ t x := fun t ht x ↦
      hsol₀.v_pos (by rwa [timeInterval_coe]) x
    obtain ⟨c, hc, hv₀_ge⟩ := exists_lower_bound_of_antitone_not_quenchesComponent
      hq₀.pos_time hΩ.nonempty hΩ.isBounded hpos_v₀ (fun x ↦ (hbnds₀.2.2.2.1 x).2) hnv₀
    obtain ⟨ε, hε, hε_half, hε_one, heps_bd⟩ := exists_open_ball_horizon_param
      hp.mu_pos hp.q_pos hp.beta_pos hp.alpha_pos hq_lt hq₀.pos_time hc
    let t_hat : ℝ := shootingQuenchingTime hΩ hJ hp hadm hδ₀ - ε / 3
    have ht_hat_ico : t_hat ∈ Set.Ico 0 (shootingQuenchingTime hΩ hJ hp hadm hδ₀) :=
      ⟨by dsimp [t_hat]; linarith [hq₀.pos_time], by dsimp [t_hat]; linarith⟩
    obtain ⟨ρ₁, hρ₁, hcont_T⟩ := Metric.continuous_iff.mp
      (continuous_shootingQuenchingTime hΩ hJ hp hadm) ⟨δ₀, hδ₀⟩ (ε / 4) (by positivity)
    obtain ⟨ρ₂, hρ₂, hdep⟩ := shooting_cont_dep_at hΩ hJ hp hadm hδ₀ ht_hat_ico
      (half_pos hc)
    let μ₂ : ℝ := min (min δ₀ (1 - δ₀)) (min ρ₁ ρ₂)
    refine ⟨μ₂, lt_min (lt_min hδ₀.1 (sub_pos.mpr hδ₀.2)) (lt_min hρ₁ hρ₂), fun δ hdist ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hdist
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : μ₂ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : μ₂ ≤ 1 - δ₀ := (min_le_left _ _).trans (min_le_right _ _)
      rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
    have hT_near : |shootingQuenchingTime hΩ hJ hp hadm hδ -
        shootingQuenchingTime hΩ hJ hp hadm hδ₀| < ε / 4 := by
      have h1 : dist (⟨δ, hδ⟩ : Set.Ioo (0 : ℝ) 1) ⟨δ₀, hδ₀⟩ < ρ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa [Real.dist_eq] using hcont_T ⟨δ, hδ⟩ h1
    obtain ⟨ht_ico_δ, _, hv'_close⟩ :=
      hdep hδ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hsol := shooting_isClassicalSolution hΩ hJ hp hadm hδ
    have hq := shooting_quenches hΩ hJ hp hadm hδ
    have hbnds := shooting_pointwise_bounds hΩ hJ hp hadm hδ
    dsimp only at hbnds
    have hnotv : ¬ QuenchesComponent (shootingQuenchingTime hΩ hJ hp hadm hδ)
        (shootingSolV hΩ hJ hp hadm hδ) :=
      not_quenchesComponent_of_near_t_hat hΩ hJ hp.mu_pos hp.q_pos hp.beta_pos hp.alpha_pos
        hq_lt hq.pos_time hc ht_ico_δ hε hε_one
        (by have h1 := (abs_lt.mp hT_near).2; dsimp [t_hat] at h1 ⊢; linarith)
        (fun s hs y ↦ hsol.v_pos (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ hsol.u_pos (by rwa [timeInterval_coe]) y)
        (fun y ↦ (hbnds.2.2.2.1 y).2)
        (fun s hs y ↦ hsol.hasDerivWithinAt_v (by rwa [timeInterval_coe]) y)
        (fun s hs y ↦ (hbnds.2.2.2.2 s hs y).1)
        (fun y ↦ by
          have h1 := (abs_le.mp (((shootingSolV hΩ hJ hp hadm hδ t_hat -
            shootingSolV hΩ hJ hp hadm hδ₀ t_hat).norm_coe_le_norm y).trans_lt
            hv'_close).le).1
          rw [ContinuousMap.sub_apply] at h1
          have h2 := hv₀_ge t_hat ht_hat_ico y
          linarith)
        heps_bd
    exact ⟨hδ, (quenchesComponent_or_of_quenches hq
      (shooting_pos_on_Ico hΩ hJ hp hadm hδ) hΩ.nonempty hΩ.isBounded).resolve_right hnotv,
      hnotv⟩

/-- Nonemptiness of the simultaneous-quenching shooting set $A \subset (0, 1)$ when
$p - \beta, q - \alpha < 1$, deduced from the connectedness of $(0, 1)$ and the openness and
nonemptiness of $A^+$ and $A^-$ (Lemma 4.9). -/
theorem shootingSetSim_nonempty {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} (hadm : AdmissibleShootingData hΩ lam mu p q u₀ v₀)
    (hp_lt : p - beta < 1) (hq_lt : q - alpha < 1) :
    (shootingSetSim hΩ hJ hp hadm).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨hV_ne, hU_ne⟩ := shootingSets_nonempty hΩ hJ hp hadm hp_lt hq_lt
  obtain ⟨hV_open, hU_open⟩ := shootingSets_open hΩ hJ hp hadm hp_lt hq_lt
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      shootingSetOnlyV hΩ hJ hp hadm ∪ shootingSetOnlyU hΩ hJ hp hadm := by
    intro δ hδ
    rcases shooting_mem_partition hΩ hJ hp hadm hδ with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · rw [hemp] at h3
      exact False.elim h3
  have hdisj : Disjoint (shootingSetOnlyV hΩ hJ hp hadm)
      (shootingSetOnlyU hΩ hJ hp hadm) := by
    rw [Set.disjoint_left]
    rintro δ ⟨_, hnu, _⟩ ⟨_, hu, _⟩
    exact hnu hu
  have hne1 : (Set.Ioo (0 : ℝ) 1 ∩ shootingSetOnlyV hΩ hJ hp hadm).Nonempty := by
    obtain ⟨δ, hδ⟩ := hV_ne
    exact ⟨δ, hδ.1, hδ⟩
  have hne2 : (Set.Ioo (0 : ℝ) 1 ∩ shootingSetOnlyU hΩ hJ hp hadm).Nonempty := by
    obtain ⟨δ, hδ⟩ := hU_ne
    exact ⟨δ, hδ.1, hδ⟩
  have hsub_V : Set.Ioo (0 : ℝ) 1 ⊆ shootingSetOnlyV hΩ hJ hp hadm :=
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1)).isPreconnected.subset_left_of_subset_union
      hV_open hU_open hdisj hsub hne1
  obtain ⟨δ, hδ_Ioo, hδ_U⟩ := hne2
  exact hdisj.le_bot ⟨hsub_V hδ_Ioo, hδ_U⟩

/-! ### Main Theorem 1.2: Simultaneous vs. Non-Simultaneous Quenching Dichotomy -/

/-- Characterization of simultaneous versus non-simultaneous quenching in terms of $p - \beta$
and $q - \alpha$ (Theorem 1.2, `teo.simultaneo`):
1. If $p - \beta, q - \alpha \ge 1$, every quenching solution quenches simultaneously with
   $Q(u) = Q(v)$.
2. If $q - \alpha \ge 1 > p - \beta$, for every quenching solution $(u, v)$ there exists
   $\delta > 0$ such that $u(x, t) \ge \delta$ on $\overline{\Omega} \times [0, T)$.
3. If $p - \beta \ge 1 > q - \alpha$, for every quenching solution $(u, v)$ there exists
   $\delta > 0$ such that $v(x, t) \ge \delta$ on $\overline{\Omega} \times [0, T)$.
4. If $p - \beta, q - \alpha < 1$, both simultaneous and non-simultaneous quenching solutions
   exist for suitable positive initial data. -/
theorem simultaneous_vs_nonsimultaneous_quenching {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta) :
    (∀ {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)},
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
        (T_fin : WithTop ℝ) u v →
      Quenches T_fin u v →
      (1 ≤ p - beta ∧ 1 ≤ q - alpha →
        IsSimultaneousQuenching T_fin u v ∧
        quenchingSetU Ω T_fin u = quenchingSetV Ω T_fin v) ∧
      (1 ≤ q - alpha ∧ p - beta < 1 →
        ∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ u t x) ∧
      (1 ≤ p - beta ∧ q - alpha < 1 →
        ∃ δ > 0, ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, δ ≤ v t x)) ∧
    (p - beta < 1 → q - alpha < 1 →
      (∃ (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
        (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) ∧
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
          (T_fin : WithTop ℝ) u v ∧
        IsSimultaneousQuenching T_fin u v) ∧
      (∃ (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
        (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) ∧
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
          (T_fin : WithTop ℝ) u v ∧
        Quenches T_fin u v ∧ ¬ IsSimultaneousQuenching T_fin u v)) := by
  refine ⟨?_, ?_⟩
  · intro u₀ v₀ T_fin u v hsol hq
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hp_ge, hq_ge⟩
      have hmax : 1 ≤ max (p - beta) (q - alpha) := hp_ge.trans (le_max_left _ _)
      exact (quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.2 ⟨hp_ge, hq_ge⟩
    · rintro ⟨hq_ge, hp_lt⟩
      have hmax : 1 ≤ max (p - beta) (q - alpha) := hq_ge.trans (le_max_right _ _)
      exact ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).2.1 ⟨hq_ge, hp_lt⟩).2.2
    · rintro ⟨hp_ge, hq_lt⟩
      have hmax : 1 ≤ max (p - beta) (q - alpha) := hp_ge.trans (le_max_left _ _)
      exact ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq hmax).1 ⟨hp_ge, hq_lt⟩).2.2
  · intro hp_lt hq_lt
    obtain ⟨u₀, v₀, hadm⟩ := exists_admissibleShootingData hΩ hp
    obtain ⟨δ_sim, hδ_sim, hsim⟩ := shootingSetSim_nonempty hΩ hJ hp hadm hp_lt hq_lt
    obtain ⟨⟨δ_v, hδ_v, hnu, _⟩, _⟩ := shootingSets_nonempty hΩ hJ hp hadm hp_lt hq_lt
    have hsol_sim := shooting_isClassicalSolution hΩ hJ hp hadm hδ_sim
    have hsol_v := shooting_isClassicalSolution hΩ hJ hp hadm hδ_v
    refine ⟨⟨δ_sim • u₀, (1 - δ_sim) • v₀,
        shootingQuenchingTime hΩ hJ hp hadm hδ_sim,
        shootingSolU hΩ hJ hp hadm hδ_sim,
        shootingSolV hΩ hJ hp hadm hδ_sim,
        fun x ↦ ⟨hsol_sim.u₀_pos x, hsol_sim.v₀_pos x⟩, hsol_sim, hsim⟩,
      ⟨δ_v • u₀, (1 - δ_v) • v₀,
        shootingQuenchingTime hΩ hJ hp hadm hδ_v,
        shootingSolU hΩ hJ hp hadm hδ_v,
        shootingSolV hΩ hJ hp hadm hδ_v,
        fun x ↦ ⟨hsol_v.u₀_pos x, hsol_v.v₀_pos x⟩, hsol_v,
        shooting_quenches hΩ hJ hp hadm hδ_v,
        fun h ↦ hnu ((isSimultaneousQuenching_iff _ _ _).mp h).1⟩⟩

end Papers.arxiv_2512_13291

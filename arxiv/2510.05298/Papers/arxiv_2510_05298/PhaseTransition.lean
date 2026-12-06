module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05298.GrowthChainBasics

/-!
# Phase Transition for Pure-Growth and Hopf-Square Markov Chains

Formalizes Theorem 6 and Corollary 7 (Theorem 1) of
arXiv:2510.05298v1 (`Hopf-Square.tex`, lines 164–175, 357–378, and
571–640).

Using the shift operator `(Σ α)(i) = α(i + 1)` on stay probabilities, we establish the first-step
conditioning recursion
`𝔼[X_{n+1}^α] = (1 - α(0)) (1 + 𝔼[X_n^{Σ α}]) + α(0) 𝔼[X_n^α]`,
deduce asymptotic shift-invariance of `𝔼[X_n^α] / n` as `n → ∞`, combine this with one-step
expectation comparison bounds to prove the three-regime phase transition for `X_n^α`
(Theorem 6), and specialize to `α(i) = q^i / (q^i + 1)` to obtain the phase transition
at `q = 1` for the Hopf-square Markov chain on `U_q(\mathfrak{sl}_2)` (Theorem 1 / Corollary 7).

## Main declarations

* Shift recursion & invariance: `shiftAlpha`, `growthChain_expectation_succ`,
  `growthChain_liminf_shift_le`, `growthChain_limsup_le_shift`, `growthChain_tendsto_iff_shift`,
  `growthChain_liminf_iterate_shift_le`, `growthChain_limsup_le_iterate_shift`,
  `growthChain_tendsto_iff_iterate_shift`.
* Comparison bounds: `growthChain_expectation_step`, `growthChain_expectation_ge_mul`,
  `growthChain_expectation_le_mul`.
* Phase transition theorems: `growthChain_tendsto_one_of_antitone`,
  `growthChain_tendsto_half_of_eq_half`, `growthChain_tendsto_zero_of_monotone`,
  `growthChain_phase_transition`, `hopfAlpha_strictAnti`, `hopfAlpha_antitone`,
  `hopfAlpha_tendsto_zero`, `hopfAlpha_strictMono`, `hopfAlpha_monotone`,
  `hopfAlpha_tendsto_one`, `hopfChain_tendsto_one`, `hopfChain_tendsto_half`,
  `hopfChain_tendsto_zero`, `hopfChain_phase_transition`.

## Source correspondence (`Hopf-Square.tex`)

* Shift recursion & asymptotic shift-invariance (lines 571–613): `shiftAlpha`,
  `growthChain_expectation_succ`, `growthChain_liminf_shift_le`, `growthChain_limsup_le_shift`,
  `growthChain_tendsto_iff_shift`, `growthChain_tendsto_iff_iterate_shift`.
* Expectation comparison bounds (lines 615–637): `growthChain_expectation_step`,
  `growthChain_expectation_ge_mul`, `growthChain_expectation_le_mul`.
* Theorem 6 (lines 358–369, 615–640): `growthChain_tendsto_one_of_antitone`,
  `growthChain_tendsto_half_of_eq_half`, `growthChain_tendsto_zero_of_monotone`,
  `growthChain_phase_transition`.
* Corollary 7 / Theorem 1 (lines 164–175, 370–378):
  `hopfAlpha_strictAnti`, `hopfAlpha_tendsto_zero`, `hopfAlpha_strictMono`,
  `hopfAlpha_tendsto_one`, `hopfChain_phase_transition`.
-/

public section
namespace Papers.arxiv_2510_05298

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace HopfSquare

/-! ### 1. Shift operator and first-step expectation recursion -/

section ShiftRecursion

/-- Left shift `(Σ α)(i) = α(i + 1)` of a stay-probability sequence `α : ℕ → ℝ`. -/
@[expose] def shiftAlpha (α : ℕ → ℝ) (i : ℕ) : ℝ := α (i + 1)

theorem shiftAlpha_def (α : ℕ → ℝ) : shiftAlpha α = fun i ↦ α (i + 1) := rfl

@[simp, grind =] theorem shiftAlpha_apply (α : ℕ → ℝ) (i : ℕ) :
    shiftAlpha α i = α (i + 1) := rfl

/-- Shifting preserves the property `∀ i, α i ∈ [0, 1]`. -/
theorem shiftAlpha_mem_Icc {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (i : ℕ) :
    shiftAlpha α i ∈ Set.Icc 0 1 :=
  hα (i + 1)

/-- `k`-fold iterate `(Σ^k α)(i) = α(i + k)`. -/
@[simp, grind =] theorem shiftAlpha_iterate_apply (α : ℕ → ℝ) (k i : ℕ) :
    (shiftAlpha^[k] α) i = α (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftAlpha_apply, ih]
    ring_nf

/-- Iterated shifting preserves `∀ i, α i ∈ [0, 1]`. -/
theorem shiftAlpha_iterate_mem_Icc {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (k i : ℕ) :
    (shiftAlpha^[k] α) i ∈ Set.Icc 0 1 := by
  rw [shiftAlpha_iterate_apply]
  exact hα (i + k)

private lemma integral_growthChainLaw_step (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (f : ℕ → ℝ) (n : ℕ) :
    ∫ x : ℕ → ℕ, f (x (n + 1)) ∂(growthChainLaw α hα) =
      ∫ x : ℕ → ℕ, (α (x n) * f (x n) + (1 - α (x n)) * f (x n + 1)) ∂(growthChainLaw α hα) := by
  let μ := growthChainLaw α hα
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k x ↦ x k
  have hX : HasLaw (fun x k ↦ X k x) (growthChainLaw α hα) μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ k, StronglyMeasurable (X k) := fun k ↦ (measurable_pi_apply k).stronglyMeasurable
  rw [← integral_condExp ((Filtration.natural X hX_m).le n) (f := fun x ↦ f (X (n + 1) x))]
  exact integral_congr_ae (condExp_growthChain hX_m hX f n)

private lemma integral_growthChainLaw_zero_comp (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (f : ℕ → ℝ) :
    ∫ x : ℕ → ℕ, f (x 0) ∂(growthChainLaw α hα) = f 0 := by
  let μ := growthChainLaw α hα
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k x ↦ x k
  have hX : HasLaw (fun x k ↦ X k x) (growthChainLaw α hα) μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hae : (fun x : ℕ → ℕ ↦ f (x 0)) =ᵐ[μ] fun _ ↦ f 0 :=
    (growthChain_ae_zero hX).mono fun x hx ↦ by
      have h0 : x 0 = 0 := hx
      simp [h0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma integral_growthChainLaw_succ_comp (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (f : ℕ → ℝ) (n : ℕ) :
    ∫ x : ℕ → ℕ, f (x (n + 1)) ∂(growthChainLaw α hα) =
      α 0 * ∫ x : ℕ → ℕ, f (x n) ∂(growthChainLaw α hα) +
        (1 - α 0) * ∫ x : ℕ → ℕ, f (x n + 1)
          ∂(growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) := by
  induction n generalizing f with
  | zero =>
    rw [integral_growthChainLaw_step α hα f 0, integral_growthChainLaw_zero_comp α hα f,
      integral_growthChainLaw_zero_comp (shiftAlpha α) (shiftAlpha_mem_Icc hα)
        (fun k ↦ f (k + 1))]
    let μ := growthChainLaw α hα
    let X : ℕ → (ℕ → ℕ) → ℕ := fun k x ↦ x k
    have hX : HasLaw (fun x k ↦ X k x) (growthChainLaw α hα) μ :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hae : (fun x : ℕ → ℕ ↦ α (x 0) * f (x 0) + (1 - α (x 0)) * f (x 0 + 1)) =ᵐ[μ]
        fun _ ↦ α 0 * f 0 + (1 - α 0) * f 1 :=
      (growthChain_ae_zero hX).mono fun x hx ↦ by
        have h0 : x 0 = 0 := hx
        simp [h0]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  | succ n ih =>
    let g : ℕ → ℝ := fun k ↦ α k * f k + (1 - α k) * f (k + 1)
    have hstep1 : ∫ x : ℕ → ℕ, f (x (n + 2)) ∂(growthChainLaw α hα) =
        ∫ x : ℕ → ℕ, g (x (n + 1)) ∂(growthChainLaw α hα) :=
      integral_growthChainLaw_step α hα f (n + 1)
    have hstep2 : ∫ x : ℕ → ℕ, g (x n) ∂(growthChainLaw α hα) =
        ∫ x : ℕ → ℕ, f (x (n + 1)) ∂(growthChainLaw α hα) :=
      (integral_growthChainLaw_step α hα f n).symm
    have hstep3 : ∫ x : ℕ → ℕ, g (x n + 1)
          ∂(growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) =
        ∫ x : ℕ → ℕ, f (x (n + 1) + 1)
          ∂(growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) := by
      have h := integral_growthChainLaw_step (shiftAlpha α) (shiftAlpha_mem_Icc hα)
        (fun k ↦ f (k + 1)) n
      simpa [g, shiftAlpha_apply, Nat.add_assoc] using h.symm
    rw [hstep1, ih g, hstep2, hstep3]

/-- Transfer `𝔼[f(X_n)]` from any realization `X` to the canonical path measure
`growthChainLaw`. -/
theorem growthChain_integral_comp_eq_canon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (f : ℕ → ℝ) (n : ℕ) :
    ∫ ω, f (X n ω) ∂μ = ∫ x : ℕ → ℕ, f (x n) ∂(growthChainLaw α hα) := by
  rw [← hX.map_eq]
  exact (integral_map hX.aemeasurable ((measurable_of_countable f).comp
    (measurable_pi_apply n)).aestronglyMeasurable).symm

/-- Basic expectation bounds `0 ≤ 𝔼[X_n]` and `𝔼[X_n] ≤ n` for any realization `X`. -/
theorem growthChain_expectation_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    0 ≤ ∫ ω, (X n ω : ℝ) ∂μ ∧ ∫ ω, (X n ω : ℝ) ∂μ ≤ (n : ℝ) := by
  refine ⟨integral_nonneg fun _ ↦ Nat.cast_nonneg _, ?_⟩
  have hle : ∫ ω, (X n ω : ℝ) ∂μ ≤ ∫ _ : Ω, (n : ℝ) ∂μ :=
    integral_mono_ae (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n)
      (integrable_const (n : ℝ)) ((growthChain_ae_le hX).mono fun _ hω ↦ Nat.cast_le.mpr (hω n))
  simpa using hle

/-- **First-step conditioning recursion for expectation** (lines 594–596):
`𝔼[X_{n+1}^α] = (1 - α(0)) (1 + 𝔼[X_n^{Σ α}]) + α(0) 𝔼[X_n^α]`. -/
theorem growthChain_expectation_succ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) μ')
    (n : ℕ) :
    ∫ ω, (X (n + 1) ω : ℝ) ∂μ =
      (1 - α 0) * (1 + ∫ ω, (X' n ω : ℝ) ∂μ') + α 0 * ∫ ω, (X n ω : ℝ) ∂μ := by
  rw [growthChain_integral_comp_eq_canon hα hX (fun k : ℕ ↦ (k : ℝ)) (n + 1),
    growthChain_integral_comp_eq_canon hα hX (fun k : ℕ ↦ (k : ℝ)) n,
    growthChain_integral_comp_eq_canon (shiftAlpha_mem_Icc hα) hX' (fun k : ℕ ↦ (k : ℝ)) n,
    integral_growthChainLaw_succ_comp α hα (fun k : ℕ ↦ (k : ℝ)) n]
  have hplus : ∫ x : ℕ → ℕ, ((x n + 1 : ℕ) : ℝ)
        ∂(growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) =
      1 + ∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) := by
    have hint := integrable_comp_growthChain
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw (fun (x : ℕ → ℕ) k ↦ x k)
        (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))
        (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))) (fun k : ℕ ↦ (k : ℝ)) n
    simp only [Nat.cast_add, Nat.cast_one]
    rw [integral_add hint (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
    ring
  rw [hplus]
  ring

end ShiftRecursion

/-! ### 2. Asymptotic shift-invariance of normalized expectations -/

section ShiftInvariance

private lemma seq_isBoundedUnder_le_one {u : ℕ → ℝ} (hu1 : ∀ n, u n ≤ 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
  ⟨1, Filter.Eventually.of_forall (p := fun n : ℕ ↦ u n ≤ 1) hu1⟩

private lemma seq_isBoundedUnder_ge_zero {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
  ⟨0, Filter.Eventually.of_forall (p := fun n : ℕ ↦ 0 ≤ u n) hu0⟩

private lemma seq_liminf_ge_of_contraction {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1)
    (hv0 : ∀ n, 0 ≤ v n) (hv1 : ∀ n, v n ≤ 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hdiff : Filter.Tendsto (fun n ↦ u (n + 1) - p * u n - (1 - p) * v n) Filter.atTop (nhds 0)) :
    Filter.liminf v Filter.atTop ≤ Filter.liminf u Filter.atTop := by
  have hub_le := seq_isBoundedUnder_le_one hu1
  have hub_ge := seq_isBoundedUnder_ge_zero hu0
  have hvb_le := seq_isBoundedUnder_le_one hv1
  have hvb_ge := seq_isBoundedUnder_ge_zero hv0
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlv_ev : ∀ᶠ n in Filter.atTop, Filter.liminf v Filter.atTop - ε / 4 < v n :=
    eventually_lt_of_lt_liminf (by linarith) hvb_ge
  have hdiff_ev : ∀ᶠ n in Filter.atTop,
      -((1 - p) * (ε / 4)) < u (n + 1) - p * u n - (1 - p) * v n :=
    (Metric.tendsto_nhds.mp hdiff ((1 - p) * (ε / 4))
      (mul_pos h1p (by linarith))).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn
      linarith [(abs_lt.mp hn).1]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlv_ev.and hdiff_ev)
  let L := Filter.liminf v Filter.atTop - ε / 2
  have hstep : ∀ k : ℕ, L ≤ u (N + k) - p ^ k * (u N - L) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hv_k, hd_k⟩ := hN (N + k) (Nat.le_add_right N k)
      have hrec : L ≤ u (N + k + 1) - p * (u (N + k) - L) := by
        dsimp only [L] at hv_k ⊢
        nlinarith
      have hmul : p * (u (N + k) - L) ≥ p ^ (k + 1) * (u N - L) := by
        have h1 : p * L ≤ p * (u (N + k) - p ^ k * (u N - L)) :=
          mul_le_mul_of_nonneg_left ih hp0
        rw [pow_succ']
        nlinarith
      rw [← Nat.add_assoc]
      linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ p ^ k * (u N - L)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const (u N - L)
  have hpow_ev : ∀ᶠ k in Filter.atTop, p ^ k * (u N - L) > -(ε / 2) :=
    (Metric.tendsto_nhds.mp hpow (ε / 2) (by linarith)).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      linarith [(abs_lt.mp hk).1]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hpow_ev
  have hu_ev : ∀ᶠ m in Filter.atTop, Filter.liminf v Filter.atTop - ε ≤ u m := by
    refine Filter.eventually_atTop.mpr ⟨N + K, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hk1 : L ≤ u (N + K + k) - p ^ (K + k) * (u N - L) := by
      have hassoc : N + (K + k) = N + K + k := (Nat.add_assoc N K k).symm
      rw [← hassoc]
      exact hstep (K + k)
    have hk2 : p ^ (K + k) * (u N - L) > -(ε / 2) := hK (K + k) (Nat.le_add_right K k)
    dsimp only [L] at hk1 hk2
    linarith
  have hle := Filter.le_liminf_of_le hub_le.isCoboundedUnder_ge hu_ev
  linarith

private lemma seq_limsup_le_of_contraction {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1)
    (hv0 : ∀ n, 0 ≤ v n) (hv1 : ∀ n, v n ≤ 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hdiff : Filter.Tendsto (fun n ↦ u (n + 1) - p * u n - (1 - p) * v n) Filter.atTop (nhds 0)) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  have hub_le := seq_isBoundedUnder_le_one hu1
  have hub_ge := seq_isBoundedUnder_ge_zero hu0
  have hvb_le := seq_isBoundedUnder_le_one hv1
  have hvb_ge := seq_isBoundedUnder_ge_zero hv0
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hLv_ev : ∀ᶠ n in Filter.atTop, v n < Filter.limsup v Filter.atTop + ε / 4 :=
    eventually_lt_of_limsup_lt (by linarith) hvb_le
  have hdiff_ev : ∀ᶠ n in Filter.atTop,
      u (n + 1) - p * u n - (1 - p) * v n < (1 - p) * (ε / 4) :=
    (Metric.tendsto_nhds.mp hdiff ((1 - p) * (ε / 4))
      (mul_pos h1p (by linarith))).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn
      linarith [(abs_lt.mp hn).2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLv_ev.and hdiff_ev)
  let L := Filter.limsup v Filter.atTop + ε / 2
  have hstep : ∀ k : ℕ, u (N + k) - p ^ k * (u N - L) ≤ L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hv_k, hd_k⟩ := hN (N + k) (Nat.le_add_right N k)
      have hrec : u (N + k + 1) - p * (u (N + k) - L) ≤ L := by
        dsimp only [L] at hv_k ⊢
        nlinarith
      have hmul : p * (u (N + k) - L) ≤ p ^ (k + 1) * (u N - L) := by
        have h1 : p * (u (N + k) - p ^ k * (u N - L)) ≤ p * L :=
          mul_le_mul_of_nonneg_left ih hp0
        rw [pow_succ']
        nlinarith
      rw [← Nat.add_assoc]
      linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ p ^ k * (u N - L)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const (u N - L)
  have hpow_ev : ∀ᶠ k in Filter.atTop, p ^ k * (u N - L) < ε / 2 :=
    (Metric.tendsto_nhds.mp hpow (ε / 2) (by linarith)).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      linarith [(abs_lt.mp hk).2]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hpow_ev
  have hu_ev : ∀ᶠ m in Filter.atTop, u m ≤ Filter.limsup v Filter.atTop + ε := by
    refine Filter.eventually_atTop.mpr ⟨N + K, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hk1 : u (N + K + k) - p ^ (K + k) * (u N - L) ≤ L := by
      have hassoc : N + (K + k) = N + K + k := (Nat.add_assoc N K k).symm
      rw [← hassoc]
      exact hstep (K + k)
    have hk2 : p ^ (K + k) * (u N - L) < ε / 2 := hK (K + k) (Nat.le_add_right K k)
    dsimp only [L] at hk1 hk2
    linarith
  exact Filter.limsup_le_of_le hub_ge.isCoboundedUnder_le hu_ev

private lemma norm_exp_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    0 ≤ (∫ ω, (X n ω : ℝ) ∂μ) / n :=
  div_nonneg (growthChain_expectation_bounds hX n).1 (Nat.cast_nonneg n)

private lemma norm_exp_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    (∫ ω, (X n ω : ℝ) ∂μ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (growthChain_expectation_bounds hX n).2

private lemma norm_exp_contraction_diff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) μ') :
    let u : ℕ → ℝ := fun n ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n
    let v : ℕ → ℝ := fun n ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n
    Filter.Tendsto (fun n ↦ u (n + 1) - α 0 * u n - (1 - α 0) * v n) Filter.atTop (nhds 0) := by
  intro u v
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - α 0) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 - α 0 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 : Filter.Tendsto (fun n : ℕ ↦ ((1 - α 0) * (-1 / ((n + 1 : ℕ) : ℝ))) * v n)
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun n : ℕ ↦ ‖1 - α 0‖ * ‖-1 / ((n + 1 : ℕ) : ℝ)‖ * 1)
        Filter.atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).norm.const_mul
        ‖1 - α 0‖).mul_const (1 : ℝ)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hb)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_exp_nonneg hX' n)]
    exact mul_le_mul_of_nonneg_left (norm_exp_le_one hX' n)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 : Filter.Tendsto (fun n : ℕ ↦ (α 0 * (-1 / ((n + 1 : ℕ) : ℝ))) * u n)
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun n : ℕ ↦ ‖α 0‖ * ‖-1 / ((n + 1 : ℕ) : ℝ)‖ * 1)
        Filter.atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).norm.const_mul
        ‖α 0‖).mul_const (1 : ℝ)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hb)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_exp_nonneg hX n)]
    exact mul_le_mul_of_nonneg_left (norm_exp_le_one hX n)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have heq : (fun n ↦ u (n + 1) - α 0 * u n - (1 - α 0) * v n) =ᶠ[Filter.atTop]
      fun n ↦ (1 - α 0) / ((n + 1 : ℕ) : ℝ) +
        ((1 - α 0) * (-1 / ((n + 1 : ℕ) : ℝ))) * v n +
        (α 0 * (-1 / ((n + 1 : ℕ) : ℝ))) * u n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [u, v]
    rw [growthChain_expectation_succ hα hX hX' n]
    push_cast at hn1 ⊢
    field_simp [hn0, hn1]
    ring
  simpa using ((h1.add h2).add h3).congr' heq.symm

/-- One-step shift lower bound on `liminf` of `𝔼[X_n^α] / n` when `α(0) < 1`. -/
theorem growthChain_liminf_shift_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (hα0 : α 0 < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) μ') :
    Filter.liminf (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop :=
  seq_liminf_ge_of_contraction (norm_exp_nonneg hX) (norm_exp_le_one hX)
    (norm_exp_nonneg hX') (norm_exp_le_one hX') (hα 0).1 hα0 (norm_exp_contraction_diff hα hX hX')

/-- One-step shift upper bound on `limsup` of `𝔼[X_n^α] / n` when `α(0) < 1`. -/
theorem growthChain_limsup_le_shift {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (hα0 : α 0 < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) μ') :
    Filter.limsup (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop :=
  seq_limsup_le_of_contraction (norm_exp_nonneg hX) (norm_exp_le_one hX)
    (norm_exp_nonneg hX') (norm_exp_le_one hX') (hα 0).1 hα0 (norm_exp_contraction_diff hα hX hX')

/-- **Asymptotic shift-invariance** (lines 605–607): when `α(0) < 1`, `𝔼[X_n^α] / n → L`
if and only if `𝔼[X_n^{Σ α}] / n → L`. -/
theorem growthChain_tendsto_iff_shift {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (hα0 : α 0 < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)) μ')
    (L : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop (nhds L) := by
  let u : ℕ → ℝ := fun n ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n
  let v : ℕ → ℝ := fun n ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n
  have hub_le := seq_isBoundedUnder_le_one (norm_exp_le_one hX)
  have hub_ge := seq_isBoundedUnder_ge_zero (norm_exp_nonneg hX)
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have h1 : Filter.Tendsto (fun n ↦ u (n + 1)) Filter.atTop (nhds L) :=
      hu.comp (tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n ↦ (1 - α 0) * v n) Filter.atTop (nhds ((1 - α 0) * L)) := by
      have hsub := (h1.sub (hu.const_mul (α 0))).sub (norm_exp_contraction_diff hα hX hX')
      have hL : L - α 0 * L - 0 = (1 - α 0) * L := by ring
      rw [hL] at hsub
      exact hsub.congr fun n ↦ by dsimp only [u, v]; ring
    have hne : 1 - α 0 ≠ 0 := sub_ne_zero.mpr hα0.ne'
    simpa [hne] using h2.const_mul (1 - α 0)⁻¹
  · refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ hub_le hub_ge
    · rw [← hv.liminf_eq]
      exact growthChain_liminf_shift_le hα hα0 hX hX'
    · rw [← hv.limsup_eq]
      exact growthChain_limsup_le_shift hα hα0 hX hX'

private lemma growthChainLaw_iterate_shift_step {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {k : ℕ} (hα_lt : ∀ j < k + 1, α j < 1) :
    (∀ j < k, shiftAlpha α j < 1) ∧
      ((fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ)
        ∂(growthChainLaw (shiftAlpha^[k + 1] α) (shiftAlpha_iterate_mem_Icc hα (k + 1)))) / n) =
      fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ)
        ∂(growthChainLaw (shiftAlpha^[k] (shiftAlpha α))
          (shiftAlpha_iterate_mem_Icc (shiftAlpha_mem_Icc hα) k))) / n) := by
  refine ⟨fun j hj ↦ hα_lt (j + 1) (Nat.succ_lt_succ hj), ?_⟩
  congr 2

private lemma growthChainLaw_liminf_iterate_shift_le {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {k : ℕ} (hα_lt : ∀ j < k, α j < 1) :
    Filter.liminf (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ)
        ∂(growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k))) / n)
        Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw α hα)) / n)
        Filter.atTop := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    obtain ⟨hα'_lt, heq⟩ := growthChainLaw_iterate_shift_step hα hα_lt
    have hstep1 := growthChain_liminf_shift_le hα (hα_lt 0 (Nat.zero_lt_succ k))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw α hα) (growthChainLaw α hα))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))
          (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)))
    rw [heq]
    exact (ih (shiftAlpha_mem_Icc hα) hα'_lt).trans hstep1

private lemma growthChainLaw_limsup_le_iterate_shift {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {k : ℕ} (hα_lt : ∀ j < k, α j < 1) :
    Filter.limsup (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw α hα)) / n)
        Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ)
        ∂(growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k))) / n)
        Filter.atTop := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    obtain ⟨hα'_lt, heq⟩ := growthChainLaw_iterate_shift_step hα hα_lt
    have hstep1 := growthChain_limsup_le_shift hα (hα_lt 0 (Nat.zero_lt_succ k))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw α hα) (growthChainLaw α hα))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))
          (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα)))
    rw [heq]
    exact hstep1.trans (ih (shiftAlpha_mem_Icc hα) hα'_lt)

private lemma growthChainLaw_tendsto_iff_iterate_shift {α : ℕ → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc 0 1) {k : ℕ} (hα_lt : ∀ j < k, α j < 1) (L : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw α hα)) / n)
        Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ)
        ∂(growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k))) / n)
        Filter.atTop (nhds L) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    obtain ⟨hα'_lt, heq⟩ := growthChainLaw_iterate_shift_step hα hα_lt
    rw [heq, growthChain_tendsto_iff_shift hα (hα_lt 0 (Nat.zero_lt_succ k))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw α hα) (growthChainLaw α hα))
      (⟨aemeasurable_id, Measure.map_id⟩ :
        HasLaw (fun (x : ℕ → ℕ) n ↦ x n) (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))
          (growthChainLaw (shiftAlpha α) (shiftAlpha_mem_Icc hα))) L]
    exact ih (shiftAlpha_mem_Icc hα) hα'_lt

private lemma norm_exp_fun_eq_canon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) =
      fun n : ℕ ↦ (∫ x : ℕ → ℕ, (x n : ℝ) ∂(growthChainLaw α hα)) / n :=
  funext fun n ↦ by rw [growthChain_integral_comp_eq_canon hα hX]

/-- Iterated `k`-step shift lower bound on `liminf` (lines 609–613). -/
theorem growthChain_liminf_iterate_shift_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {k : ℕ} (hα_lt : ∀ j < k, α j < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω)
      (growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)) μ') :
    Filter.liminf (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop := by
  rw [norm_exp_fun_eq_canon hα hX, norm_exp_fun_eq_canon (shiftAlpha_iterate_mem_Icc hα k) hX']
  exact growthChainLaw_liminf_iterate_shift_le hα hα_lt

/-- Iterated `k`-step shift upper bound on `limsup` (lines 609–613). -/
theorem growthChain_limsup_le_iterate_shift {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {k : ℕ} (hα_lt : ∀ j < k, α j < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω)
      (growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)) μ') :
    Filter.limsup (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop := by
  rw [norm_exp_fun_eq_canon hα hX, norm_exp_fun_eq_canon (shiftAlpha_iterate_mem_Icc hα k) hX']
  exact growthChainLaw_limsup_le_iterate_shift hα hα_lt

/-- Iterated asymptotic shift-invariance (line 613): when `α j < 1` for all `j < k`,
`𝔼[X_n^α] / n → L` if and only if `𝔼[X_n^{Σ^k α}] / n → L`. -/
theorem growthChain_tendsto_iff_iterate_shift {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {k : ℕ}
    (hα_lt : ∀ j < k, α j < 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) {X' : ℕ → Ω' → ℕ}
    (hX' : HasLaw (fun ω n ↦ X' n ω)
      (growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)) μ') (L : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X' n ω : ℝ) ∂μ') / n) Filter.atTop (nhds L) := by
  rw [norm_exp_fun_eq_canon hα hX, norm_exp_fun_eq_canon (shiftAlpha_iterate_mem_Icc hα k) hX']
  exact growthChainLaw_tendsto_iff_iterate_shift hα hα_lt L

end ShiftInvariance

/-! ### 3. Expectation comparison bounds -/

section ComparisonBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- One-step drift identity `𝔼[X_{n+1}^α] = 𝔼[X_n^α] + 𝔼[1 - α(X_n^α)]`. -/
theorem growthChain_expectation_step {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    ∫ ω, (X (n + 1) ω : ℝ) ∂μ = ∫ ω, (X n ω : ℝ) ∂μ + ∫ ω, (1 - α (X n ω)) ∂μ := by
  rw [growthChain_integral_comp_eq_canon hα hX (fun k : ℕ ↦ (k : ℝ)) (n + 1),
    growthChain_integral_comp_eq_canon hα hX (fun k : ℕ ↦ (k : ℝ)) n,
    growthChain_integral_comp_eq_canon hα hX (fun k : ℕ ↦ 1 - α k) n,
    integral_growthChainLaw_step α hα (fun k : ℕ ↦ (k : ℝ)) n]
  let ν := growthChainLaw α hα
  let Y : ℕ → (ℕ → ℕ) → ℕ := fun k x ↦ x k
  have hY : HasLaw (fun x k ↦ Y k x) (growthChainLaw α hα) ν := ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := integrable_comp_growthChain hY (fun k : ℕ ↦ (k : ℝ)) n
  have h2 := integrable_comp_growthChain hY (fun k : ℕ ↦ 1 - α k) n
  have hfun : (fun x : ℕ → ℕ ↦ α (x n) * (x n : ℝ) + (1 - α (x n)) * ((x n + 1 : ℕ) : ℝ)) =
      fun x : ℕ → ℕ ↦ (x n : ℝ) + (1 - α (x n)) :=
    funext fun x ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring
  rw [hfun, integral_add h1 h2]

variable [IsProbabilityMeasure μ]

/-- Lower comparison bound (line 619): if `p ≤ 1 - α(i)` for all `i`, then
`n * p ≤ 𝔼[X_n^α]`. -/
theorem growthChain_expectation_ge_mul {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {p : ℝ} (hp : ∀ i, p ≤ 1 - α i) (n : ℕ) :
    (n : ℝ) * p ≤ ∫ ω, (X n ω : ℝ) ∂μ := by
  induction n with
  | zero =>
    have hae : (fun ω ↦ (X 0 ω : ℝ)) =ᵐ[μ] fun _ ↦ 0 :=
      (growthChain_ae_zero hX).mono fun ω h ↦ by
        have h0 : X 0 ω = 0 := h
        simp [h0]
    rw [integral_congr_ae hae]
    simp
  | succ n ih =>
    rw [growthChain_expectation_step hX n]
    have hstep : p ≤ ∫ ω, (1 - α (X n ω)) ∂μ := by
      have hle : ∫ _ : Ω, p ∂μ ≤ ∫ ω, (1 - α (X n ω)) ∂μ :=
        integral_mono (integrable_const p)
          (integrable_comp_growthChain hX (fun k : ℕ ↦ 1 - α k) n) fun ω ↦ hp (X n ω)
      simpa using hle
    push_cast
    linarith

/-- Upper comparison bound (line 634): if `1 - α(i) ≤ p` for all `i`, then
`𝔼[X_n^α] ≤ n * p`. -/
theorem growthChain_expectation_le_mul {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {p : ℝ} (hp : ∀ i, 1 - α i ≤ p) (n : ℕ) :
    ∫ ω, (X n ω : ℝ) ∂μ ≤ (n : ℝ) * p := by
  induction n with
  | zero =>
    have hae : (fun ω ↦ (X 0 ω : ℝ)) =ᵐ[μ] fun _ ↦ 0 :=
      (growthChain_ae_zero hX).mono fun ω h ↦ by
        have h0 : X 0 ω = 0 := h
        simp [h0]
    rw [integral_congr_ae hae]
    simp
  | succ n ih =>
    rw [growthChain_expectation_step hX n]
    have hstep : ∫ ω, (1 - α (X n ω)) ∂μ ≤ p := by
      have hle : ∫ ω, (1 - α (X n ω)) ∂μ ≤ ∫ _ : Ω, p ∂μ :=
        integral_mono (integrable_comp_growthChain hX (fun k : ℕ ↦ 1 - α k) n)
          (integrable_const p) fun ω ↦ hp (X n ω)
      simpa using hle
    push_cast
    linarith

end ComparisonBounds

/-! ### 4. Phase transition for the generalized pure-growth chain (Theorem 6) -/

section PhaseTransitionTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Subcritical (`0 ≤ q < 1`) regime of Theorem 6**:
if `α(i) ∈ [0, 1)`, `α` is antitone, and `α(i) → 0` as `i → ∞`, then `𝔼[X_n^α] / n → 1`. -/
theorem growthChain_tendsto_one_of_antitone {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hα_lt : ∀ i, α i < 1) (hant : Antitone α)
    (htend : Filter.Tendsto α Filter.atTop (nhds 0))
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 1) := by
  let u : ℕ → ℝ := fun n ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n
  have hub_le := seq_isBoundedUnder_le_one (norm_exp_le_one hX)
  have hub_ge := seq_isBoundedUnder_ge_zero (norm_exp_nonneg hX)
  have hliminf_ge : ∀ k : ℕ, 1 - α k ≤ Filter.liminf u Filter.atTop := by
    intro k
    let ν := growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)
    let Y : ℕ → (ℕ → ℕ) → ℕ := fun n x ↦ x n
    have hY : HasLaw (fun x n ↦ Y n x)
        (growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)) ν :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hbound : ∀ᶠ n in Filter.atTop, 1 - α k ≤ (∫ x, (Y n x : ℝ) ∂ν) / n := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hge := growthChain_expectation_ge_mul hY (p := 1 - α k) (fun i ↦ by
        rw [shiftAlpha_iterate_apply]
        linarith [hant (Nat.le_add_left k i)]) n
      exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
    have h1 := Filter.le_liminf_of_le
      (seq_isBoundedUnder_le_one (norm_exp_le_one hY)).isCoboundedUnder_ge hbound
    exact h1.trans (growthChain_liminf_iterate_shift_le hα (fun j _ ↦ hα_lt j) hX hY)
  have htend1 : Filter.Tendsto (fun k : ℕ ↦ 1 - α k) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
  have hliminf_one : 1 ≤ Filter.liminf u Filter.atTop :=
    le_of_tendsto htend1 (Filter.Eventually.of_forall hliminf_ge)
  have hlimsup_one : Filter.limsup u Filter.atTop ≤ 1 :=
    Filter.limsup_le_of_le hub_ge.isCoboundedUnder_le
      (Filter.Eventually.of_forall (norm_exp_le_one hX))
  exact tendsto_of_le_liminf_of_limsup_le hliminf_one hlimsup_one hub_le hub_ge

/-- **Critical (`q = 1`) regime of Theorem 6**:
if `α(i) = 1 / 2` for all `i`, then `𝔼[X_n^α] / n → 1 / 2`. -/
theorem growthChain_tendsto_half_of_eq_half {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hhalf : ∀ i, α i = 1 / 2)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds (1 / 2)) := by
  have hexp : ∀ n : ℕ, ∫ ω, (X n ω : ℝ) ∂μ = (n : ℝ) * (1 / 2) := fun n ↦
    le_antisymm (growthChain_expectation_le_mul hX (fun i ↦ by rw [hhalf i]; norm_num) n)
      (growthChain_expectation_ge_mul hX (fun i ↦ by rw [hhalf i]; norm_num) n)
  have hev : (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) =ᶠ[Filter.atTop] fun _ ↦ 1 / 2 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hexp n]
    field_simp [hn0]
  exact tendsto_const_nhds.congr' hev.symm

private lemma growthChain_ae_le_const_of_eq_one {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    {j : ℕ} (hj : α j = 1) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, X n ω ≤ j := by
  refine ae_all_iff.mpr fun n ↦ ?_
  rw [ae_iff, show {ω | ¬ X n ω ≤ j} = ⋃ k : {k : ℕ // j < k}, {ω | X n ω = k.1} by
    ext ω; simp [not_le]]
  refine measure_iUnion_null fun k ↦ ?_
  have hreal : μ.real {ω | X n ω = k.1} = 0 := by
    rw [growthChain_dist hα hX n k.1,
      Finset.prod_eq_zero (Finset.mem_range.mpr k.2) (by simp [hj]), zero_mul]
  exact (measureReal_eq_zero_iff).mp hreal

/-- **Supercritical (`q > 1`) regime of Theorem 6**:
if `α` is monotone and `α(i) → 1` as `i → ∞`, then `𝔼[X_n^α] / n → 0`. -/
theorem growthChain_tendsto_zero_of_monotone {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hmono : Monotone α) (htend : Filter.Tendsto α Filter.atTop (nhds 1))
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 0) := by
  by_cases h_all : ∀ j, α j < 1
  · let u : ℕ → ℝ := fun n ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n
    have hub_le := seq_isBoundedUnder_le_one (norm_exp_le_one hX)
    have hub_ge := seq_isBoundedUnder_ge_zero (norm_exp_nonneg hX)
    have hlimsup_le : ∀ k : ℕ, Filter.limsup u Filter.atTop ≤ 1 - α k := by
      intro k
      let ν := growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)
      let Y : ℕ → (ℕ → ℕ) → ℕ := fun n x ↦ x n
      have hY : HasLaw (fun x n ↦ Y n x)
          (growthChainLaw (shiftAlpha^[k] α) (shiftAlpha_iterate_mem_Icc hα k)) ν :=
        ⟨aemeasurable_id, Measure.map_id⟩
      have hbound : ∀ᶠ n in Filter.atTop, (∫ x, (Y n x : ℝ) ∂ν) / n ≤ 1 - α k := by
        refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hle := growthChain_expectation_le_mul hY (p := 1 - α k) (fun i ↦ by
          rw [shiftAlpha_iterate_apply]
          linarith [hmono (Nat.le_add_left k i)]) n
        exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
      have h1 := Filter.limsup_le_of_le
        (seq_isBoundedUnder_ge_zero (norm_exp_nonneg hY)).isCoboundedUnder_le hbound
      exact (growthChain_limsup_le_iterate_shift hα (fun j _ ↦ h_all j) hX hY).trans h1
    have htend0 : Filter.Tendsto (fun k : ℕ ↦ 1 - α k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
    have hlimsup_zero : Filter.limsup u Filter.atTop ≤ 0 :=
      ge_of_tendsto htend0 (Filter.Eventually.of_forall hlimsup_le)
    have hliminf_zero : 0 ≤ Filter.liminf u Filter.atTop :=
      Filter.le_liminf_of_le hub_le.isCoboundedUnder_ge
        (Filter.Eventually.of_forall (norm_exp_nonneg hX))
    exact tendsto_of_le_liminf_of_limsup_le hliminf_zero hlimsup_zero hub_le hub_ge
  · push Not at h_all
    obtain ⟨j, hj⟩ := h_all
    have hj_eq : α j = 1 := le_antisymm (hα j).2 hj
    refine squeeze_zero (g := fun n : ℕ ↦ (j : ℝ) / n) (norm_exp_nonneg hX) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hle : ∫ ω, (X n ω : ℝ) ∂μ ≤ (j : ℝ) := by
      have h1 : ∫ ω, (X n ω : ℝ) ∂μ ≤ ∫ _ : Ω, (j : ℝ) ∂μ :=
        integral_mono_ae (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n)
          (integrable_const (j : ℝ))
          ((growthChain_ae_le_const_of_eq_one hX hj_eq).mono fun _ hω ↦ Nat.cast_le.mpr (hω n))
      simpa using h1
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)

/-- **Phase transition in expectation for the generalized pure-growth chain (Theorem 6)**:
for `α : ℕ → ℝ` with `α(i) ∈ [0, 1]`, as `n → ∞`:
* if `α(i) < 1` is antitone with `α(i) → 0` (`0 ≤ q < 1` regime), `𝔼[X_n^α] / n → 1`;
* if `α(i) = 1 / 2` for all `i` (`q = 1` regime), `𝔼[X_n^α] / n → 1 / 2`;
* if `α(i)` is monotone with `α(i) → 1` (`q > 1` regime), `𝔼[X_n^α] / n → 0`. -/
theorem growthChain_phase_transition {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ((∀ i, α i < 1) → Antitone α → Filter.Tendsto α Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 1)) ∧
    ((∀ i, α i = 1 / 2) →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds (1 / 2))) ∧
    (Monotone α → Filter.Tendsto α Filter.atTop (nhds 1) →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 0)) :=
  ⟨fun hlt hant htend ↦ growthChain_tendsto_one_of_antitone hα hlt hant htend hX,
   fun hhalf ↦ growthChain_tendsto_half_of_eq_half hα hhalf hX,
   fun hmono htend ↦ growthChain_tendsto_zero_of_monotone hα hmono htend hX⟩

end PhaseTransitionTheorem

/-! ### 5. Phase transition for the Hopf-square Markov chain (Theorem 1) -/

section HopfPhaseTransition

/-- For `0 < q < 1`, `hopfAlpha q i = q^i / (q^i + 1)` is strictly decreasing in `i`. -/
theorem hopfAlpha_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : StrictAnti (hopfAlpha q) := by
  intro i j hij
  rw [hopfAlpha_def, hopfAlpha_def]
  have hpi : 0 < q ^ i := pow_pos hq0 i
  have hpj : 0 < q ^ j := pow_pos hq0 j
  have hlt : q ^ j < q ^ i := by
    have hqinv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
    have hpow := pow_lt_pow_right₀ hqinv hij
    rw [inv_pow, inv_pow] at hpow
    exact (inv_lt_inv₀ hpi hpj).mp hpow
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `0 ≤ q < 1`, `hopfAlpha q` is antitone (`1/2, 0, 0, …` at `q = 0`, strictly decreasing
for `0 < q < 1`). -/
theorem hopfAlpha_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Antitone (hopfAlpha q) := by
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · intro i j hij
    rw [hopfAlpha_def, hopfAlpha_def]
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => norm_num [zero_pow (Nat.succ_ne_zero j)]
    | succ i =>
      have hj : j ≠ 0 := by omega
      simp [zero_pow (Nat.succ_ne_zero i), zero_pow hj]
  · exact (hopfAlpha_strictAnti hpos hq1).antitone

/-- For `0 ≤ q < 1`, `hopfAlpha q i → 0` as `i → ∞`. -/
theorem hopfAlpha_tendsto_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (hopfAlpha q) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun i : ℕ ↦ q ^ i) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hden : Filter.Tendsto (fun i : ℕ ↦ q ^ i + 1) Filter.atTop (nhds 1) := by
    simpa using hpow.add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun i : ℕ ↦ q ^ i / (q ^ i + 1)) Filter.atTop (nhds (0 / 1)) :=
    Filter.Tendsto.div hpow hden one_ne_zero
  rw [zero_div] at hdiv
  exact hdiv

/-- For `1 < q`, `hopfAlpha q i = q^i / (q^i + 1)` is strictly increasing in `i`. -/
theorem hopfAlpha_strictMono {q : ℝ} (hq1 : 1 < q) : StrictMono (hopfAlpha q) := by
  intro i j hij
  rw [hopfAlpha_def, hopfAlpha_def]
  have hpi : 0 < q ^ i := pow_pos (by linarith) i
  have hpj : 0 < q ^ j := pow_pos (by linarith) j
  have hlt : q ^ i < q ^ j := pow_lt_pow_right₀ hq1 hij
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `1 ≤ q`, `hopfAlpha q` is monotone nondecreasing in `i`. -/
theorem hopfAlpha_monotone {q : ℝ} (hq1 : 1 ≤ q) : Monotone (hopfAlpha q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hgt
  · intro i j _
    simp
  · exact (hopfAlpha_strictMono hgt).monotone

/-- For `1 < q`, `hopfAlpha q i → 1` as `i → ∞`. -/
theorem hopfAlpha_tendsto_one {q : ℝ} (hq1 : 1 < q) :
    Filter.Tendsto (hopfAlpha q) Filter.atTop (nhds 1) := by
  have hq0 : 0 < q := by linarith
  have hinv : Filter.Tendsto (fun i : ℕ ↦ (q⁻¹) ^ i) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq1)
  have hden : Filter.Tendsto (fun i : ℕ ↦ 1 + (q⁻¹) ^ i) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have heq : hopfAlpha q = fun i : ℕ ↦ (1 + (q⁻¹) ^ i)⁻¹ := by
    ext i
    have hqi : q ^ i ≠ 0 := pow_ne_zero i hq0.ne'
    have hden_ne : q ^ i + 1 ≠ 0 := by linarith [pow_pos hq0 i]
    rw [hopfAlpha_def, inv_pow]
    field_simp [hqi, hden_ne]
  rw [heq]
  simpa using hden.inv₀ one_ne_zero

section Realization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Subcritical (`0 ≤ q < 1`) limit `lim_{n → ∞} 𝔼[X_n] / n = 1` for the Hopf-square chain. -/
theorem hopfChain_tendsto_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 1) :=
  growthChain_tendsto_one_of_antitone (hopfAlpha_mem_Icc hq0) (hopfAlpha_lt_one hq0)
    (hopfAlpha_antitone hq0 hq1) (hopfAlpha_tendsto_zero hq0 hq1) hX

/-- Critical (`q = 1`) limit `lim_{n → ∞} 𝔼[X_n] / n = 1 / 2` for the Hopf-square chain. -/
theorem hopfChain_tendsto_half {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 1 zero_le_one) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds (1 / 2)) :=
  growthChain_tendsto_half_of_eq_half (hopfAlpha_mem_Icc zero_le_one) hopfAlpha_one hX

/-- Supercritical (`q > 1`) limit `lim_{n → ∞} 𝔼[X_n] / n = 0` for the Hopf-square chain. -/
theorem hopfChain_tendsto_zero {q : ℝ} (hq1 : 1 < q) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q (by linarith)) μ) :
    Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 0) :=
  growthChain_tendsto_zero_of_monotone (hopfAlpha_mem_Icc (by linarith))
    (hopfAlpha_monotone hq1.le) (hopfAlpha_tendsto_one hq1) hX

/-- **Phase transition of the Hopf-square Markov chain (Theorem 1)**:
for `0 ≤ q` and any realization `X` of the Hopf-square chain `hopfChainLaw q hq`,
`lim_{n → ∞} 𝔼[X_n] / n` equals `1` for `0 ≤ q < 1` (in particular `0 < q < 1`),
`1 / 2` for `q = 1`, and `0` for `q > 1`. -/
theorem hopfChain_phase_transition {q : ℝ} (hq : 0 ≤ q) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) :
    (q < 1 →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 1)) ∧
    (q = 1 →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds (1 / 2))) ∧
    (1 < q →
      Filter.Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / n) Filter.atTop (nhds 0)) :=
  ⟨fun hq1 ↦ hopfChain_tendsto_one hq hq1 hX,
   fun hq1 ↦ by subst hq1; exact hopfChain_tendsto_half hX,
   fun hq1 ↦ hopfChain_tendsto_zero hq1 hX⟩

end Realization
end HopfPhaseTransition

end HopfSquare
end Papers.arxiv_2510_05298

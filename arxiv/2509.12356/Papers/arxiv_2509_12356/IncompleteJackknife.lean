module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2509_12356.BinomialCountBounds
import Papers.arxiv_2509_12356.CompleteJackknife
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance
import Papers.arxiv_2509_12356.IncompleteJackknifeHT
import Papers.arxiv_2509_12356.IncompleteJackknifeNorm
import Papers.arxiv_2509_12356.IncompleteNormBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Consistency of the Delete-`d` Jackknife for Incomplete Generalized U-Statistics

Centering invariance, zero-count centering transfer, and ratio consistency of the delete-`d` and
delete-`1` jackknife variance estimators for general (possibly uncentered) incomplete
Bernoulli-sampled randomized generalized $U$-statistics (Theorem 3.2).

## Main declarations

- `tendsto_variance_genUStat_div`: variance scaling for general (possibly uncentered) incomplete
  generalized $U$-statistics (`Supp_VarEst_incompl.tex`, lines 1075--1128).
- `incomplJkdVarEst_scaled_tendstoInProbAtTop`, `incomplJkdVarEst_ratio_consistency`,
  `incomplJkVarEst_ratio_consistency`: general non-centered delete-`d` and delete-`1` jackknife
  consistency (Theorem 3.2).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, lines 287--299;
`Parts/Supp_VarEst_incompl.tex`, lines 1075--1128) under standard Lean axioms:

- `Supp_VarEst_incompl.tex` (1075--1128): `incomplJkdVarEst_scaled_tendstoInProbAtTop`,
  `tendsto_variance_genUStat_div`.
- Theorem 3.2: `incomplJkdVarEst_ratio_consistency`,
  `incomplJkVarEst_ratio_consistency`.

## Formalization notes

- `IsRowLrCondition` corresponds to Assumption 2 (`Parts/Main_GenUStat.tex:164-177`) in the
  `2026-06-11` revision; `IsAsymptoticHajekDominance` bundles `1 ≤ s n` eventually and
  `s n / n → 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Asymptotics Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Centering Invariance Helpers -/

section CenteringInvariance

private lemma hoeffdingKernel_one_ae_sub_const {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (θ : ℝ) :
    hoeffdingKernel μ ν s (fun y w ↦ h y w - θ) 1 =ᵐ[Measure.pi fun _ : Fin 1 ↦ μ]
      hoeffdingKernel μ ν s h 1 := by
  let π₁ := Measure.pi fun _ : Fin 1 ↦ μ
  let π_s1 := Measure.pi fun _ : Fin (s - 1) ↦ μ
  have hF : Integrable (fun q : (Fin 1 → α) × ((Fin (s - 1) → α) × β) ↦
      h (joinTuple hs q.1 q.2.1) q.2.2) (π₁.prod (π_s1.prod ν)) :=
    (measurePreserving_joinTuple_prod μ ν hs).integrable_comp_of_integrable
      (hh2.integrable one_le_two)
  have hmean : genKernelMean μ ν s (fun y w ↦ h y w - θ) = genKernelMean μ ν s h - θ := by
    rw [genKernelMean_def, genKernelMean_def]
    have hh2_int : Integrable (fun p : (Fin s → α) × β ↦ h p.1 p.2)
        ((Measure.pi fun _ : Fin s ↦ μ).prod ν) := hh2.integrable one_le_two
    change ∫ p : (Fin s → α) × β, (h p.1 p.2 - θ) ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) = _
    rw [integral_sub hh2_int (integrable_const θ), integral_const, probReal_univ, one_smul]
  filter_upwards [Integrable.prod_right_ae hF] with x hx
  rw [hoeffdingKernel_one, hoeffdingKernel_one, hoeffdingCondProj_of_le μ ν hs,
    hoeffdingCondProj_of_le μ ν hs, hmean]
  have hx' : ∫ p : (Fin (s - 1) → α) × β, (h (joinTuple hs x p.1) p.2 - θ) ∂(π_s1.prod ν) =
      (∫ p : (Fin (s - 1) → α) × β, h (joinTuple hs x p.1) p.2 ∂(π_s1.prod ν)) - θ := by
    rw [integral_sub hx (integrable_const θ), integral_const, probReal_univ, one_smul]
  rw [hx']; ring

private lemma hoeffdingProjVar_one_sub_const {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) (θ : ℝ) :
    hoeffdingProjVar μ ν s (fun y w ↦ h y w - θ) 1 = hoeffdingProjVar μ ν s h 1 := by
  rw [hoeffdingProjVar_def, hoeffdingProjVar_def]
  exact variance_congr (hoeffdingKernel_one_ae_sub_const μ ν hs hh2 θ)

private lemma zetaFullVar_sub_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : ℕ) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h)) (θ : ℝ) :
    zetaFullVar μ ν s (fun y w ↦ h y w - θ) = zetaFullVar μ ν s h := by
  rw [zetaFullVar_def, zetaFullVar_def]
  exact variance_sub_const hh_meas.aestronglyMeasurable θ

private lemma isRowLrCondition_sub_const {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (θ : ℕ → ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hLr : IsRowLrCondition s μ ν h) :
    IsRowLrCondition s μ ν (fun n y w ↦ h n y w - θ n) := by
  rcases (isRowLrCondition_iff s μ ν h).mp hLr with ⟨hζ₁, r, hr1, hr2, hInt, hTend⟩
  have hae : ∀ᶠ n in atTop,
      (fun z : α n ↦ hoeffdingKernel (μ n) (ν n) (s n)
        (fun y w ↦ h n y w - θ n) 1 (fun _ ↦ z)) =ᵐ[μ n]
        (fun z : α n ↦ hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)) ∧
      hoeffdingProjVar (μ n) (ν n) (s n) (fun y w ↦ h n y w - θ n) 1 =
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs1, hh2] with n _ _ hsn h2n
    have mp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (α n)).symm (μ n)
        (Measure.pi fun _ : Fin 1 ↦ μ n) := (measurePreserving_funUnique (μ n) (Fin 1)).symm
    have hq := mp1.quasiMeasurePreserving.ae
      (hoeffdingKernel_one_ae_sub_const (μ n) (ν n) hsn h2n (θ n))
    refine ⟨hq.mono fun z hz ↦ ?_, hoeffdingProjVar_one_sub_const (μ n) (ν n) hsn h2n (θ n)⟩
    have hfun : (MeasurableEquiv.funUnique (Fin 1) (α n)).symm z = fun _ : Fin 1 ↦ z := rfl
    rwa [hfun] at hz
  refine (isRowLrCondition_iff _ _ _ _).mpr
    ⟨hae.and hζ₁ |>.mono fun _ ⟨h1, h2⟩ ↦ h1.2 ▸ h2, r, hr1, hr2, ?_, ?_⟩
  · filter_upwards [hae, hInt] with n ⟨hk, hv⟩ hIn
    refine hIn.congr (hk.mono fun z hz ↦ ?_)
    dsimp only at hz ⊢; rw [hz, hv]
  · refine hTend.congr' (hae.mono fun n ⟨hk, hv⟩ ↦ ?_)
    dsimp only; rw [hv]
    congr 1
    refine integral_congr_ae (hk.mono fun z hz ↦ ?_)
    dsimp only at hz ⊢; rw [hz]

private lemma isAsymptoticHajekDominance_sub_const {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (θ : ℕ → ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hs1 : ∀ᶠ n in atTop, 1 ≤ s n) (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h) :
    IsAsymptoticHajekDominance s μ ν (fun n y w ↦ h n y w - θ n) := by
  have hζ₁_eq : ∀ᶠ n in atTop, hoeffdingProjVar (μ n) (ν n) (s n)
      (fun y w ↦ h n y w - θ n) 1 = hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs1, hh2] with n _ _ hs1n h2n
    exact hoeffdingProjVar_one_sub_const (μ n) (ν n) hs1n h2n (θ n)
  have hζ_full_eq : ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n)
      (fun y w ↦ h n y w - θ n) = zetaFullVar (μ n) (ν n) (s n) (h n) := by
    filter_upwards [hμ, hν, hh_meas] with n _ _ hmn
    exact zetaFullVar_sub_const (μ n) (ν n) (s n) hmn (θ n)
  rcases (isAsymptoticHajekDominance_iff s μ ν h).mp hH with ⟨h1, h2, h3, h4⟩
  refine (isAsymptoticHajekDominance_iff s μ ν _).mpr ⟨h1, h2, ?_, ?_⟩
  · filter_upwards [hζ₁_eq, h3] with n hq h3n; rwa [hq]
  · refine h4.congr' ?_
    filter_upwards [hζ₁_eq, hζ_full_eq] with n hq1 hqf
    rw [hq1, hqf]

private lemma isAsymptoticallySufficientSampling_sub_const {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (θ N : ℕ → ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hAS : IsAsymptoticallySufficientSampling s μ ν h N) :
    IsAsymptoticallySufficientSampling s μ ν (fun n y w ↦ h n y w - θ n) N := by
  have hζ₁_eq : ∀ᶠ n in atTop, hoeffdingProjVar (μ n) (ν n) (s n)
      (fun y w ↦ h n y w - θ n) 1 = hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs1, hh2] with n _ _ hs1n h2n
    exact hoeffdingProjVar_one_sub_const (μ n) (ν n) hs1n h2n (θ n)
  rcases (isAsymptoticallySufficientSampling_iff s μ ν h N).mp hAS with ⟨h1, h2, h3, h4, h5⟩
  refine (isAsymptoticallySufficientSampling_iff s μ ν _ N).mpr ⟨h1, h2, h3, ?_, ?_⟩
  · filter_upwards [hζ₁_eq, h4] with n hq h4n; rwa [hq]
  · refine h5.congr' (hζ₁_eq.mono fun n hq ↦ by dsimp only; rw [hq])

private lemma genKernelMean_sub_self {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n))) :
    ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n)
      (fun y w ↦ h n y w - genKernelMean (μ n) (ν n) (s n) (h n)) = 0 := by
  filter_upwards [hμ, hν, hh2] with n _ _ h2n
  rw [genKernelMean_def]
  have h2n' : Integrable (fun p : (Fin (s n) → α n) × β n ↦ h n p.1 p.2)
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) := h2n.integrable one_le_two
  change ∫ p : (Fin (s n) → α n) × β n,
    (h n p.1 p.2 - genKernelMean (μ n) (ν n) (s n) (h n))
    ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) = 0
  rw [integral_sub h2n' (integrable_const _), integral_const, probReal_univ, one_smul,
    ← genKernelMean_def, sub_self]

end CenteringInvariance

/-! ### 2. Main Incomplete Jackknife Consistency Theorems (`thm:JK_Consistency_incompl`) -/

section MainIncompleteConsistency

private lemma exists_finite_trunc_design {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    {P : ∀ n, Measure (Ω n)} {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {s : ℕ → ℕ} {p : ℕ → unitInterval} {Z : ∀ n, Fin n → Ω n → α n}
    {W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n}
    {ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool}
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n)) :
    ∃ P' : ∀ n, Measure (Ω n),
      (∀ n, IsFiniteMeasure (P' n)) ∧
      (∀ᶠ n in atTop, P' n = P n) ∧
      (∀ᶠ n in atTop,
        IsGenUStatDesign (P' n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  refine ⟨fun n ↦ if N₀ ≤ n then P n else 0, fun n ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hn
    · have := (hN₀ n hn).prob_P; infer_instance
    · infer_instance
  · exact eventually_ge_atTop N₀ |>.mono fun n hn ↦ by dsimp only; simp only [hn, ↓reduceIte]
  · exact eventually_ge_atTop N₀ |>.mono fun n hn ↦ by
      dsimp only; simp only [hn, ↓reduceIte]; exact hN₀ n hn

/-- Variance scale for incomplete generalized $U$-statistics (`Supp_VarEst_incompl.tex`,
lines 1075--1128): under `asm:hajek_dominance` and `asm:AS_Sampling` with bounded
$\zeta_{s_n}^{s_n}$ and $\theta_{s_n}$, $\sigma_n^2 = \mathrm{Var}[U_{n,s,N,\omega}] > 0$
eventually and $\frac{n \sigma_n^2}{s_n^2 \zeta_{s,\omega}^1} \to 1$. -/
theorem tendsto_variance_genUStat_div {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M) :
    (∀ᶠ n in atTop, 0 < Var[fun ω ↦ genUStat (s n) n (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n]) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 1) := by
  obtain ⟨P', hfin, hP'_eq, hD'⟩ := exists_finite_trunc_design hD
  have := hfin
  let θ : ℕ → ℝ := fun n ↦ genKernelMean (μ n) (ν n) (s n) (h n)
  let h₀ : ∀ n, (Fin (s n) → α n) → β n → ℝ := fun n y w ↦ h n y w - θ n
  have hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) := hD.mono fun _ hDn ↦ hDn.prob_μ
  have hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) := hD.mono fun _ hDn ↦ hDn.prob_ν
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := hs2.mono fun _ hs2n ↦ by omega
  have hζ₁_eq : ∀ᶠ n in atTop, hoeffdingProjVar (μ n) (ν n) (s n) (h₀ n) 1 =
      hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs1, hh2] with n _ _ hs1n h2n
    exact hoeffdingProjVar_one_sub_const (μ n) (ν n) hs1n h2n (θ n)
  have hζ_full_eq : ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h₀ n) =
      zetaFullVar (μ n) (ν n) (s n) (h n) := by
    filter_upwards [hμ, hν, hh_meas] with n _ _ hmn
    exact zetaFullVar_sub_const (μ n) (ν n) (s n) hmn (θ n)
  have hh₀_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h₀ n)) :=
    hh_meas.mono fun _ hmn ↦ hmn.sub measurable_const
  have hh₀_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h₀ n y w) :=
    hh_sym.mono fun n hsymn w perm x ↦ by
      dsimp only [h₀]; rw [(isSymmetricKernel_iff.mp (hsymn w)) perm x]
  have hh₀_2 : ∀ᶠ n in atTop, MemLp (Function.uncurry (h₀ n)) 2
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) := by
    filter_upwards [hμ, hν, hh2] with n _ _ h2n; exact h2n.sub (memLp_const _)
  have hh₀_0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h₀ n) = 0 :=
    genKernelMean_sub_self s μ ν h hμ hν hh2
  have hH₀ := isAsymptoticHajekDominance_sub_const s μ ν h θ hμ hν hs1 hh_meas hh2 hH
  have hAS₀ := isAsymptoticallySufficientSampling_sub_const s μ ν h θ _ hμ hν hs1 hh2 hAS
  obtain ⟨C₀, hC₀⟩ := hζ_bdd
  have hζ₀_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h₀ n) ≤ C :=
    ⟨C₀, by filter_upwards [hζ_full_eq, hC₀] with n hq hCn; rwa [hq]⟩
  have hvar₀ := tendsto_variance_genUStat_div_of_centered P' μ ν s p Z W ρ h₀
    hD' hs2 hh₀_meas hh₀_sym hh₀_2 hh₀_0 hH₀ hAS₀ hζ₀_bdd
  let ζ₁ : ℕ → ℝ := fun n ↦ hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
  have hζ₁_pos : ∀ᶠ n in atTop, 0 < ζ₁ n :=
    (isAsymptoticHajekDominance_iff s μ ν h).mp hH |>.2.2.1
  have hvar₀' : Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ genUStat (s n) n (h₀ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n)) atTop (𝓝 1) :=
    hvar₀.2.congr' (hζ₁_eq.mono fun n hq ↦ by dsimp only [ζ₁]; rw [hq])
  have hVar_bigO : (fun n : ℕ ↦ (n : ℝ) *
      Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] /
      ((s n : ℝ) ^ 2 * ζ₁ n)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) *
        Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] /
        ((s n : ℝ) ^ 2 * ζ₁ n)) atTop (𝓝 1) := by
      refine hvar₀'.congr' (hs2.mp (hζ₁_pos.mono fun n hζn hs2n ↦ ?_))
      have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [ζ₁, h₀]; field_simp [hs_ne, hζn.ne']
    exact ht1.isBigO_one ℝ
  have hN_div_n : Tendsto (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop :=
    hAS.tendsto_div_natCast_atTop_of_zetaFullVar_le hμ hν hs2 hh_meas hh_sym hh2 hC₀
  have hU₀_mem : ∀ᶠ n in atTop, MemLp (fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) 2 (P' n) := by
    filter_upwards [hD', hh₀_2] with n hDn h2n
    exact memLp_two_genUStat_of_memLp_kernel hDn h2n
  have hvar_tr := incomplZeroCountVarCenteringTransfer P' μ ν s p Z W ρ h θ ζ₁
    hs1 hD' hζ₁_pos hN_div_n hθ_bdd hAS.inv_hoeffdingProjVar_isLittleO hVar_bigO hU₀_mem
  have hvar_diff_tend : Tendsto (fun n : ℕ ↦
      |(n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n) -
      (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h₀ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n)|)
      atTop (𝓝 0) := by
    refine hvar_tr.congr' ?_
    filter_upwards [hs2, hζ₁_pos] with n hs2n hζn
    have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnn : 0 ≤ (n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n) := by positivity
    have heq : (n : ℝ) / (s n : ℝ) ^ 2 *
          (Var[fun ω ↦ genUStat (s n) n (h n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n) -
        (n : ℝ) / (s n : ℝ) ^ 2 *
          (Var[fun ω ↦ genUStat (s n) n (h₀ n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n) =
        ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
          (Var[fun ω ↦ genUStat (s n) n (h n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] -
          Var[fun ω ↦ genUStat (s n) n (h₀ n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n]) := by
      dsimp only [h₀]; field_simp [hs_ne, hζn.ne']
    rw [heq, abs_mul, abs_of_nonneg hnn]
  have hvar_sub0 : Tendsto (fun n : ℕ ↦
      (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n) -
      (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h₀ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hvar_diff_tend)
  have hvar_final : Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ genUStat (s n) n (h n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n))
        atTop (𝓝 1) := by
      simpa only [sub_add_cancel, zero_add] using hvar_sub0.add hvar₀'
    exact ht'.congr' (hP'_eq.mono fun n hPn ↦ by dsimp only [ζ₁]; rw [hPn])
  have hpos_ev : ∀ᶠ n in atTop, 0 < Var[fun ω ↦ genUStat (s n) n (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] := by
    filter_upwards [eventually_ge_atTop 1, hs2, hζ₁_pos,
      hvar_final.eventually (lt_mem_nhds one_pos)] with n hn1 hs2n hζ1n hpos
    have h1 : 0 < (n : ℝ) / (s n : ℝ) ^ 2 := by positivity
    have h2 : 0 < Var[fun ω ↦ genUStat (s n) n (h n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] / ζ₁ n :=
      pos_of_mul_pos_right hpos h1.le
    simpa [hζ1n.ne'] using mul_pos h2 hζ1n
  exact ⟨hpos_ev, hvar_final⟩

/-- Scaled convergence
$\frac{n \hat{\sigma}_{JKD}^2(D_{[n]}; d_n, \omega)}{s_n^2 \zeta_{s,\omega}^1}
\xrightarrow{\mathbb{P}} 1$ for general (possibly uncentered) kernels. -/
theorem incomplJkdVarEst_scaled_tendstoInProbAtTop {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M) :
    TendstoInProbAtTop P (fun n ω ↦
      (n : ℝ) * jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) 1 := by
  obtain ⟨P', hfin, hP'_eq, hD'⟩ := exists_finite_trunc_design hD
  have := hfin
  let θ : ℕ → ℝ := fun n ↦ genKernelMean (μ n) (ν n) (s n) (h n)
  let h₀ : ∀ n, (Fin (s n) → α n) → β n → ℝ := fun n y w ↦ h n y w - θ n
  have hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) := hD.mono fun _ hDn ↦ hDn.prob_μ
  have hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) := hD.mono fun _ hDn ↦ hDn.prob_ν
  have hs1 : ∀ᶠ n in atTop, 1 ≤ s n := hs2.mono fun _ hs2n ↦ by omega
  have hζ₁_eq : ∀ᶠ n in atTop, hoeffdingProjVar (μ n) (ν n) (s n) (h₀ n) 1 =
      hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs1, hh2] with n _ _ hs1n h2n
    exact hoeffdingProjVar_one_sub_const (μ n) (ν n) hs1n h2n (θ n)
  have hζ_full_eq : ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h₀ n) =
      zetaFullVar (μ n) (ν n) (s n) (h n) := by
    filter_upwards [hμ, hν, hh_meas] with n _ _ hmn
    exact zetaFullVar_sub_const (μ n) (ν n) (s n) hmn (θ n)
  have hh₀_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h₀ n)) :=
    hh_meas.mono fun _ hmn ↦ hmn.sub measurable_const
  have hh₀_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h₀ n y w) :=
    hh_sym.mono fun n hsymn w perm x ↦ by
      dsimp only [h₀]; rw [(isSymmetricKernel_iff.mp (hsymn w)) perm x]
  have hh₀_2 : ∀ᶠ n in atTop, MemLp (Function.uncurry (h₀ n)) 2
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) := by
    filter_upwards [hμ, hν, hh2] with n _ _ h2n; exact h2n.sub (memLp_const _)
  have hh₀_0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h₀ n) = 0 :=
    genKernelMean_sub_self s μ ν h hμ hν hh2
  have hH₀ := isAsymptoticHajekDominance_sub_const s μ ν h θ hμ hν hs1 hh_meas hh2 hH
  have hLr₀ := isRowLrCondition_sub_const s μ ν h θ hμ hν hs1 hh2 hLr
  have hAS₀ := isAsymptoticallySufficientSampling_sub_const s μ ν h θ _ hμ hν hs1 hh2 hAS
  obtain ⟨C₀, hC₀⟩ := hζ_bdd
  have hζ₀_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h₀ n) ≤ C :=
    ⟨C₀, by filter_upwards [hζ_full_eq, hC₀] with n hq hCn; rwa [hq]⟩
  have hjkd₀ := incomplJkdVarEst_scaled_tendstoInProbAtTop_of_centered P' μ ν s d p Z W ρ h₀
    hD' hs2 hd1 hsd hsd_o hh₀_meas hh₀_sym hh₀_2 hh₀_0 hH₀ hLr₀ hAS₀ hζ₀_bdd
  have hvar₀ := tendsto_variance_genUStat_div_of_centered P' μ ν s p Z W ρ h₀
    hD' hs2 hh₀_meas hh₀_sym hh₀_2 hh₀_0 hH₀ hAS₀ hζ₀_bdd
  let ζ₁ : ℕ → ℝ := fun n ↦ hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
  have hζ₁_pos : ∀ᶠ n in atTop, 0 < ζ₁ n :=
    (isAsymptoticHajekDominance_iff s μ ν h).mp hH |>.2.2.1
  have hjkd₀' : TendstoInProbAtTop P' (fun n ω ↦
      (n : ℝ) * jkdVarEst (s n) (d n) n (h₀ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * ζ₁ n)) 1 := by
    rw [tendstoInProbAtTop_iff] at hjkd₀ ⊢
    intro ε hε
    refine (hjkd₀ ε hε).congr' (hζ₁_eq.mono fun n hq ↦ ?_)
    exact congrArg (P' n).real <| Set.ext fun ω ↦ by simp only [mem_ofPred_eq, ζ₁, hq]
  have hvar₀' : Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ genUStat (s n) n (h₀ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] / ζ₁ n)) atTop (𝓝 1) :=
    hvar₀.2.congr' (hζ₁_eq.mono fun n hq ↦ by dsimp only [ζ₁]; rw [hq])
  have hVar_bigO : (fun n : ℕ ↦ (n : ℝ) *
      Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] /
      ((s n : ℝ) ^ 2 * ζ₁ n)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) *
        Var[fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P' n] /
        ((s n : ℝ) ^ 2 * ζ₁ n)) atTop (𝓝 1) := by
      refine hvar₀'.congr' (hs2.mp (hζ₁_pos.mono fun n hζn hs2n ↦ ?_))
      have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [ζ₁, h₀]; field_simp [hs_ne, hζn.ne']
    exact ht1.isBigO_one ℝ
  have hp_pos : ∀ᶠ n in atTop, 0 < (p n : ℝ) :=
    ((isAsymptoticallySufficientSampling_iff s μ ν h _).mp hAS).2.1.mono fun n hn ↦ by
      by_contra hle
      have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
      rw [h0, zero_mul] at hn; exact lt_irrefl 0 hn
  have hNd_ratio : Tendsto (fun n ↦ (p n : ℝ) * ((n - d n).choose (s n) : ℝ) /
      ((p n : ℝ) * (n.choose (s n) : ℝ))) atTop (𝓝 1) := by
    refine (tendsto_avoidChoose_div_choose_one hsd hsd_o).congr' (hp_pos.mono fun n hpn ↦ ?_)
    dsimp only; rw [mul_div_mul_left _ _ hpn.ne']
  have hN_div_n : Tendsto (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop :=
    hAS.tendsto_div_natCast_atTop_of_zetaFullVar_le hμ hν hs2 hh_meas hh_sym hh2 hC₀
  have hU₀_mem : ∀ᶠ n in atTop, MemLp (fun ω ↦ genUStat (s n) n (fun y w ↦ h n y w - θ n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) 2 (P' n) := by
    filter_upwards [hD', hh₀_2] with n hDn h2n
    exact memLp_two_genUStat_of_memLp_kernel hDn h2n
  have hjkd_tr := (incomplZeroCountCenteringTransfer P' μ ν s d p Z W ρ h θ ζ₁
    hs1 hd1 hD' hζ₁_pos hNd_ratio hN_div_n hθ_bdd
    hAS.inv_hoeffdingProjVar_isLittleO hVar_bigO hjkd₀'.isBigOInProbabilityAt hU₀_mem).1
  have hjkd_diff_P : TendstoInProbAtTop P' (fun n ω ↦
      (n : ℝ) * jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * ζ₁ n) -
      (n : ℝ) * jkdVarEst (s n) (d n) n (h₀ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * ζ₁ n)) 0 := by
    rw [tendstoInProbAtTop_zero_iff]
    intro ε hε
    refine (hjkd_tr ε hε).congr' (hζ₁_pos.mono fun n _ ↦ ?_)
    refine congrArg (P' n).real <| Set.ext fun ω ↦ ?_
    have hnn : 0 ≤ (n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n) := by positivity
    have heq : (n : ℝ) * jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) / ((s n : ℝ) ^ 2 * ζ₁ n) -
        (n : ℝ) * jkdVarEst (s n) (d n) n (h₀ n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) / ((s n : ℝ) ^ 2 * ζ₁ n) =
        ((n : ℝ) / ((s n : ℝ) ^ 2 * ζ₁ n)) *
          (jkdVarEst (s n) (d n) n (h n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) -
          jkdVarEst (s n) (d n) n (h₀ n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) := by
      dsimp only [h₀]; ring
    rw [mem_ofPred_eq, mem_ofPred_eq, heq, abs_mul, abs_of_nonneg hnn]
  have hjkd_final' : TendstoInProbAtTop P' (fun n ω ↦
      (n : ℝ) * jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) 1 := by
    rw [tendstoInProbAtTop_iff]
    intro ε hε
    have hsum := hjkd₀'.add_zero hjkd_diff_P
    rw [tendstoInProbAtTop_iff] at hsum
    refine (hsum ε hε).congr fun n ↦ congrArg (P' n).real <| Set.ext fun ω ↦ ?_
    simp only [mem_ofPred_eq, ζ₁, add_sub_cancel]
  rw [tendstoInProbAtTop_iff] at hjkd_final' ⊢
  intro ε hε
  exact (hjkd_final' ε hε).congr' (hP'_eq.mono fun n hPn ↦ by dsimp only; rw [hPn])

/-- Delete-`d` jackknife variance estimator ratio consistency for incomplete generalized
$U$-statistics (`thm:JK_Consistency_incompl`):
$\hat{\sigma}_{JKD}^2(D_{[n]}; d_n, \omega) / \sigma_n^2 \xrightarrow{\mathbb{P}} 1$. -/
theorem incomplJkdVarEst_ratio_consistency {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M) :
    TendstoInProbAtTop P (fun n ω ↦
      jkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        Var[fun ω' ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω') (fun e ↦ W n e ω') (fun e ↦ ρ n e ω'); P n]) 1 := by
  obtain ⟨P', hfin, hP'_eq, hD'⟩ := exists_finite_trunc_design hD
  have := hfin
  have hvar := tendsto_variance_genUStat_div P' μ ν s p Z W ρ h
    hD' hs2 hh_meas hh_sym hh2 hH hAS hζ_bdd hθ_bdd
  have hjkd := incomplJkdVarEst_scaled_tendstoInProbAtTop P' μ ν s d p Z W ρ h
    hD' hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hH hLr hAS hζ_bdd hθ_bdd
  have hdiv := hjkd.div_tendsto one_ne_zero hvar.2
  rw [div_one] at hdiv
  have hζ₁_pos : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 :=
    (isAsymptoticHajekDominance_iff s μ ν h).mp hH |>.2.2.1
  rw [tendstoInProbAtTop_iff] at hdiv ⊢
  intro ε hε
  refine (hdiv ε hε).congr' ?_
  filter_upwards [hP'_eq, hs2, hsd, hζ₁_pos, hvar.1] with n hPn hs2n hsdn hζ1n hσn
  rw [hPn]
  refine congrArg (P n).real <| Set.ext fun ω ↦ iff_of_eq <| congrArg (fun t ↦ ε ≤ |t - 1|) ?_
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hPn] at hσn
  field_simp [hs_ne, hn_ne, hζ1n.ne', hσn.ne']

/-- Ordinary ($d = 1$) jackknife variance estimator ratio consistency for incomplete generalized
$U$-statistics (`thm:JK_Consistency_incompl`):
$\hat{\sigma}_{JK}^2(D_{[n]}; \omega) / \sigma_n^2 \xrightarrow{\mathbb{P}} 1$. -/
theorem incomplJkVarEst_ratio_consistency {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C)
    (hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M) :
    TendstoInProbAtTop P (fun n ω ↦
      jkVarEst (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        Var[fun ω' ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω') (fun e ↦ W n e ω') (fun e ↦ ρ n e ω'); P n]) 1 := by
  rcases (isAsymptoticHajekDominance_iff s μ ν h).mp hH with ⟨hs1_H, hs_o, _⟩
  have hsd : ∀ᶠ n in atTop, s n + 1 ≤ n := by
    filter_upwards [eventually_ge_atTop 2, hs1_H,
      (Metric.tendsto_nhds.mp hs_o) (1 / 2) (by norm_num)] with n hn2 hs1n hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h2s : 2 * s n ≤ n := by
      exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 2 * (s n : ℝ) ≤ n)
    omega
  refine (incomplJkdVarEst_ratio_consistency P μ ν s (fun _ ↦ 1) p Z W ρ h hD hs2
    (Eventually.of_forall fun _ ↦ le_rfl) hsd (hs_o.congr fun n ↦ by simp)
    hh_meas hh_sym hh2 hH hLr hAS hζ_bdd hθ_bdd).congr ?_
  filter_upwards with n ω
  rw [jkdVarEst_one_eq_jkVarEst]

end MainIncompleteConsistency

end Papers.arxiv_2509_12356

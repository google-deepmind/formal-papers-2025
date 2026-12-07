module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.GlobalWeakSolutions

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Global Weak Solutions Base Helpers (`IsGlobalWeakSolutionCPKG` and Cauchy Estimate)

This module formalizes the global weak solution predicate `IsGlobalWeakSolutionCPKG` (combining
continuity, initial condition, energy and momentum conservation, and the `ContDiff ℝ ∞` weak PDE
and weak kinematic equation $\partial_t \phi = \phi_t$, equivalent to `IsWeakSolutionPhi4` via
`isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4`), global existence and uniqueness of weak
solutions in $Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ for
$L \in (0, 2\pi)$ (Theorem 1.3, `\label{lwpthm2}`), and the zero-mean test-function and kinematic
equivalences (Remark 2.5, `\label{remweaksol}`) of
`klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».IsGlobalWeakSolutionCPKG`,
  `Papers.«arxiv-2506.05547».IsGlobalWeakSolutionCPKG_def`: global weak solution predicate for
  `\eqref{CPKG}` on $[0, +\infty)$.
* `Papers.«arxiv-2506.05547».isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4`: equivalence between
  `IsGlobalWeakSolutionCPKG` and `IsWeakSolutionPhi4`.
* `Papers.«arxiv-2506.05547».lwpthm2`: Theorem 1.3 (`\label{lwpthm2}`, lines 272–274, 481–536).
* `Papers.«arxiv-2506.05547».remweaksol`: Remark 2.5 (`\label{remweaksol}`, lines 538–543).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Theorem 1.3 (`\label{lwpthm2}`, lines 272–274, 481–536): `IsGlobalWeakSolutionCPKG`,
    `lwpthm2`.
  * Remark 2.5 (`\label{remweaksol}`, lines 538–543): `remweaksol`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Global Weak Solution Definition -/

section WeakDef

/-- Global weak solution predicate for the $\phi^4$-equation `\eqref{CPKG}` in $C([0, +\infty), Y)$
(Theorem 1.3, `\label{lwpthm2}`, and Remark 2.5, `\label{remweaksol}`): continuity, initial
condition, conservation of energy and momentum, the weak PDE formulation, and the weak kinematic
equation $\partial_t \phi = \phi_t$. -/
def IsGlobalWeakSolutionCPKG (L : ℝ) [Fact (0 < L)] (U₀ : EnergySpace L)
    (Φ : ℝ → EnergySpace L) : Prop :=
  ContinuousOn Φ (Set.Ici 0) ∧
  Φ 0 = U₀ ∧
  (∀ t : ℝ, 0 ≤ t → energyFunctional L ((Φ t).1.1, (Φ t).2.1) =
    energyFunctional L (U₀.1.1, U₀.2.1)) ∧
  (∀ t : ℝ, 0 ≤ t → momentumFunctional L ((Φ t).1.1, (Φ t).2.1) =
    momentumFunctional L (U₀.1.1, U₀.2.1)) ∧
  (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      ∫ t in Set.Ioi (0 : ℝ),
        (l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
          ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
            l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
            ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
              (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0) ∧
  (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      ∫ t in Set.Ioi (0 : ℝ),
        (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
          ψ t * l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0)

/-- Definitional unfolding of `IsGlobalWeakSolutionCPKG`. -/
theorem IsGlobalWeakSolutionCPKG_def (L : ℝ) [Fact (0 < L)] (U₀ : EnergySpace L)
    (Φ : ℝ → EnergySpace L) :
    IsGlobalWeakSolutionCPKG L U₀ Φ ↔
      ContinuousOn Φ (Set.Ici 0) ∧
      Φ 0 = U₀ ∧
      (∀ t : ℝ, 0 ≤ t → energyFunctional L ((Φ t).1.1, (Φ t).2.1) =
        energyFunctional L (U₀.1.1, U₀.2.1)) ∧
      (∀ t : ℝ, 0 ≤ t → momentumFunctional L ((Φ t).1.1, (Φ t).2.1) =
        momentumFunctional L (U₀.1.1, U₀.2.1)) ∧
      (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
          ∫ t in Set.Ioi (0 : ℝ),
            (l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
              ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
                l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                  (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
                ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
                  (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0) ∧
      (∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
          ∫ t in Set.Ioi (0 : ℝ),
            (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
              ψ t * l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) =
            0) := by
  rfl

/-- Exact equivalence between `IsGlobalWeakSolutionCPKG` and `IsWeakSolutionPhi4`. -/
theorem isGlobalWeakSolutionCPKG_iff_isWeakSolutionPhi4 {L : ℝ} [Fact (0 < L)]
    (U₀ : EnergySpace L) (Φ : ℝ → EnergySpace L) :
    IsGlobalWeakSolutionCPKG L U₀ Φ ↔ IsWeakSolutionPhi4 L U₀ Φ := by
  rw [IsGlobalWeakSolutionCPKG_def, IsWeakSolutionPhi4_def]

end WeakDef

/-! ### 2. Fourier Truncation, Modes, Continuity of Functionals, and Cauchy Estimate -/

section Helpers

/-- Extensionality on `HPerM L m` via underlying torus function. -/
theorem hperM_eq' {L : ℝ} [Fact (0 < L)] {m : ℕ} {a b : HPerM L m}
    (h : a.1.val = b.1.val) : a = b := by
  ext1; exact PeriodicSobolev.ext h

/-- Symmetric integer-frequency box `[-n, n]` in `Fin 1 → ℤ`. -/
def boxFinset (n : ℕ) : Finset (Fin 1 → ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).image fun j _ ↦ j

private theorem mem_boxFinset_iff {n : ℕ} {k : Fin 1 → ℤ} :
    k ∈ boxFinset n ↔ -(n : ℤ) ≤ k 0 ∧ k 0 ≤ n := by
  simp only [boxFinset, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hk; refine ⟨k 0, hk, ?_⟩; ext i; fin_cases i; rfl

private theorem tendsto_boxFinset :
    Tendsto boxFinset atTop (atTop : Filter (Finset (Fin 1 → ℤ))) := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup (fun k ↦ (k 0).natAbs), fun n hn k hk ↦ mem_boxFinset_iff.mpr ?_⟩
  have hle : (k 0).natAbs ≤ n :=
    (Finset.le_sup (f := fun k : Fin 1 → ℤ ↦ (k 0).natAbs) hk).trans hn
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle)

/-- Zero-mean Fourier truncation operator onto frequency box `S`. -/
def truncHPerM {L : ℝ} [Fact (0 < L)] {m₀ : ℕ} (m : ℕ) (S : Finset (Fin 1 → ℤ))
    (u : HPerM L m₀) : HPerM L m :=
  let T := S ∪ S.image Neg.neg
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦ if k ∈ T then torusCosCoeff u.1.val k else 0
  let s : (Fin 1 → ℤ) → ℝ := fun k ↦ if k ∈ T then torusSinCoeff u.1.val k else 0
  have hmemT : ∀ k, (-k ∈ T ↔ k ∈ T) := fun k ↦ by
    simp only [T, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hk | ⟨j, hj, hjk⟩)
      · exact Or.inr ⟨-k, hk, neg_neg k⟩
      · exact Or.inl ((neg_inj.1 hjk) ▸ hj)
    · rintro (hk | ⟨j, hj, hjk⟩)
      · exact Or.inr ⟨k, hk, rfl⟩
      · rw [← hjk, neg_neg]; exact Or.inl hj
  let f : HPer L m := PeriodicSobolev.ofRealFourierCoeffs c s
    (fun k ↦ by
      by_cases hk : k ∈ T
      · simp [c, hk, (hmemT k).2 hk, torusCosCoeff_neg]
      · have hnk : -k ∉ T := mt (hmemT k).1 hk; simp [c, hk, hnk])
    (fun k ↦ by
      by_cases hk : k ∈ T
      · simp [s, hk, (hmemT k).2 hk, torusSinCoeff_neg]
      · have hnk : -k ∉ T := mt (hmemT k).1 hk; simp [s, hk, hnk])
    (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [c, s, hk])
  ⟨f, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have h0 : torusCosCoeff u.1.val 0 = 0 := by
      have hm := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
      rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
    dsimp only [f]
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    by_cases h : (0 : Fin 1 → ℤ) ∈ T <;> simp [c, h, h0]⟩

/-- Convergence of zero-mean Fourier box truncations to `u`. -/
theorem tendsto_truncHPerM {L : ℝ} [hL : Fact (0 < L)] {m₀ m : ℕ} (hm : m₀ ≤ m)
    (u : HPerM L m₀) :
    Tendsto (fun n ↦ toLowerHPerM hm (truncHPerM m (boxFinset n) u)) atTop (𝓝 u) := by
  have heq (n : ℕ) : (toLowerHPerM hm (truncHPerM m (boxFinset n) u)).1 =
      PeriodicSobolev.freqTrunc (boxFinset n) u.1 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [coe_toLowerHPerM, PeriodicSobolev.val_toLower, truncHPerM,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, PeriodicSobolev.torusCosCoeff_freqTrunc]
    · simp only [coe_toLowerHPerM, PeriodicSobolev.val_toLower, truncHPerM,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, PeriodicSobolev.torusSinCoeff_freqTrunc]
  rw [tendsto_subtype_rng]
  simpa only [Function.comp_def, heq] using
    (PeriodicSobolev.tendsto_freqTrunc u.1).comp tendsto_boxFinset

private theorem ne_neg_of_ne_zero {k₀ : Fin 1 → ℤ} (hk₀ : k₀ ≠ 0) : k₀ ≠ -k₀ := fun h ↦ by
  have h0 : k₀ 0 = -k₀ 0 := congrArg (fun f ↦ f 0) h
  have hz : k₀ 0 = 0 := by omega
  exact hk₀ (by ext i; fin_cases i; exact hz)

/-- Normalized zero-mean cosine Fourier mode in `HPerM L 1`. -/
def cosModeHPerM (L : ℝ) [Fact (0 < L)] (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) : HPerM L 1 :=
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦ if k = k₀ ∨ k = -k₀ then 1 else 0
  let s : (Fin 1 → ℤ) → ℝ := fun _ ↦ 0
  ⟨PeriodicSobolev.ofRealFourierCoeffs c s
    (fun k ↦ by
      have h1 : (-k = k₀) ↔ (k = -k₀) :=
        ⟨fun h ↦ by rw [← h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
      have h2 : (-k = -k₀) ↔ (k = k₀) := neg_inj
      simp only [c, h1, h2, or_comm])
    (fun _ ↦ by simp [s])
    (summable_of_ne_finset_zero (s := ({k₀, -k₀} : Finset (Fin 1 → ℤ))) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, s, hk.1, hk.2]), by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    have h0 : (0 : Fin 1 → ℤ) ≠ k₀ ∧ (0 : Fin 1 → ℤ) ≠ -k₀ :=
      ⟨hk₀.symm, fun h ↦ hk₀ (neg_eq_zero.mp h.symm)⟩
    simp [c, h0.1, h0.2]⟩

/-- Normalized zero-mean sine Fourier mode in `HPerM L 1`. -/
def sinModeHPerM (L : ℝ) [Fact (0 < L)] (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) : HPerM L 1 :=
  let c : (Fin 1 → ℤ) → ℝ := fun _ ↦ 0
  let s : (Fin 1 → ℤ) → ℝ := fun k ↦ if k = k₀ then 1 else if k = -k₀ then -1 else 0
  ⟨PeriodicSobolev.ofRealFourierCoeffs c s (fun _ ↦ rfl)
    (fun k ↦ by
      by_cases h1 : k = k₀
      · subst h1; simp [s, (ne_neg_of_ne_zero hk₀).symm]
      · by_cases h2 : k = -k₀
        · subst h2; simp [s, h1]
        · have hn1 : -k ≠ k₀ := fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)
          have hn2 : -k ≠ -k₀ := fun h ↦ h1 (neg_inj.mp h)
          simp [s, h1, h2, hn1, hn2])
    (summable_of_ne_finset_zero (s := ({k₀, -k₀} : Finset (Fin 1 → ℤ))) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, s, hk.1, hk.2]), by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]⟩

/-- $L^2$ inner product against `cosModeHPerM`. -/
theorem l2Inner_cosModeHPerM {L : ℝ} [hL : Fact (0 < L)] (u : L2Per L)
    (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) :
    l2Inner L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cosModeHPerM L k₀ hk₀).1) =
      2 * L * torusCosCoeff u.val k₀ := by
  let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cosModeHPerM L k₀ hk₀).1
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦ L ^ 1 * (1 + periodicFreqSq L k) ^ 0 *
    (torusCosCoeff u.val k * torusCosCoeff p₀.val k +
      torusSinCoeff u.val k * torusSinCoeff p₀.val k)
  have hsum : HasSum f (∑ k ∈ ({k₀, -k₀} : Finset (Fin 1 → ℤ)), f k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, p₀, cosModeHPerM, PeriodicSobolev.val_toLower,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hk.1, hk.2]
  have huniq := (PeriodicSobolev.hasSum_inner u p₀).unique hsum
  rw [Finset.sum_pair (ne_neg_of_ne_zero hk₀)] at huniq
  rw [l2Inner_def, ← inner_L2Per_eq_inner_toL2, huniq]
  have hne := ne_neg_of_ne_zero hk₀
  simp only [f, p₀, cosModeHPerM, PeriodicSobolev.val_toLower,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, pow_one, pow_zero, mul_one,
    torusCosCoeff_neg, mul_zero, add_zero, true_or, or_true, hne, hne.symm, ↓reduceIte]
  ring

/-- $L^2$ inner product against `sinModeHPerM`. -/
theorem l2Inner_sinModeHPerM {L : ℝ} [hL : Fact (0 < L)] (u : L2Per L)
    (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) :
    l2Inner L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (sinModeHPerM L k₀ hk₀).1) =
      2 * L * torusSinCoeff u.val k₀ := by
  let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (sinModeHPerM L k₀ hk₀).1
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦ L ^ 1 * (1 + periodicFreqSq L k) ^ 0 *
    (torusCosCoeff u.val k * torusCosCoeff p₀.val k +
      torusSinCoeff u.val k * torusSinCoeff p₀.val k)
  have hsum : HasSum f (∑ k ∈ ({k₀, -k₀} : Finset (Fin 1 → ℤ)), f k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, p₀, sinModeHPerM, PeriodicSobolev.val_toLower,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hk.1, hk.2]
  have huniq := (PeriodicSobolev.hasSum_inner u p₀).unique hsum
  rw [Finset.sum_pair (ne_neg_of_ne_zero hk₀)] at huniq
  rw [l2Inner_def, ← inner_L2Per_eq_inner_toL2, huniq]
  have hne := ne_neg_of_ne_zero hk₀
  simp only [f, p₀, sinModeHPerM, PeriodicSobolev.val_toLower,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, pow_one, pow_zero, mul_one,
    torusSinCoeff_neg, mul_zero, zero_add, hne.symm, ↓reduceIte]
  ring

/-- Gradient $L^2$ inner product against `cosModeHPerM`. -/
theorem l2Inner_dx_cosModeHPerM {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1)
    (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) :
    l2Inner L (dxCLM L 0 u) (dxCLM L 0 (cosModeHPerM L k₀ hk₀).1) =
      2 * L * periodicFreqSq L k₀ * torusCosCoeff u.val k₀ := by
  let p₀ := dxCLM L 0 (cosModeHPerM L k₀ hk₀).1
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦ L ^ 1 *
    (torusCosCoeff (dxCLM L 0 u).val k * torusCosCoeff p₀.val k +
      torusSinCoeff (dxCLM L 0 u).val k * torusSinCoeff p₀.val k)
  have hsum : HasSum f (∑ k ∈ ({k₀, -k₀} : Finset (Fin 1 → ℤ)), f k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, p₀, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, cosModeHPerM,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hk.1, hk.2]
  have huniq := (hasSum_inner_periodicBoxMeasure hL.out (dxCLM L 0 u).val p₀.val).unique hsum
  rw [Finset.sum_pair (ne_neg_of_ne_zero hk₀)] at huniq
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, huniq]
  have hne := ne_neg_of_ne_zero hk₀
  simp only [f, p₀, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, cosModeHPerM,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, pow_one, mul_zero, zero_add,
    true_or, or_true, hne, hne.symm, ↓reduceIte, torusCosCoeff_neg, Pi.neg_apply, Int.cast_neg,
    periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Gradient $L^2$ inner product against `sinModeHPerM`. -/
theorem l2Inner_dx_sinModeHPerM {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1)
    (k₀ : Fin 1 → ℤ) (hk₀ : k₀ ≠ 0) :
    l2Inner L (dxCLM L 0 u) (dxCLM L 0 (sinModeHPerM L k₀ hk₀).1) =
      2 * L * periodicFreqSq L k₀ * torusSinCoeff u.val k₀ := by
  let p₀ := dxCLM L 0 (sinModeHPerM L k₀ hk₀).1
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦ L ^ 1 *
    (torusCosCoeff (dxCLM L 0 u).val k * torusCosCoeff p₀.val k +
      torusSinCoeff (dxCLM L 0 u).val k * torusSinCoeff p₀.val k)
  have hsum : HasSum f (∑ k ∈ ({k₀, -k₀} : Finset (Fin 1 → ℤ)), f k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, p₀, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, sinModeHPerM,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hk.1, hk.2]
  have huniq := (hasSum_inner_periodicBoxMeasure hL.out (dxCLM L 0 u).val p₀.val).unique hsum
  rw [Finset.sum_pair (ne_neg_of_ne_zero hk₀)] at huniq
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, huniq]
  have hne := ne_neg_of_ne_zero hk₀
  simp only [f, p₀, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, sinModeHPerM,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, pow_one, mul_zero, add_zero,
    hne.symm, ↓reduceIte, torusSinCoeff_neg, Pi.neg_apply, Int.cast_neg,
    periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-- Zero-mean $L^2$ element vanishes if all cosine and sine mode pairings vanish. -/
theorem eq_zero_of_inner_modes_eq_zero {L : ℝ} [hL : Fact (0 < L)] (z : L2PerM L)
    (hcos : ∀ (k : Fin 1 → ℤ) (hk : k ≠ 0),
      l2Inner L z.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cosModeHPerM L k hk).1) = 0)
    (hsin : ∀ (k : Fin 1 → ℤ) (hk : k ≠ 0),
      l2Inner L z.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (sinModeHPerM L k hk).1) = 0) :
    z = 0 := by
  have h2L : (2 * L : ℝ) ≠ 0 := by linarith [hL.out]
  refine hperM_eq' (eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_))
  · rw [Submodule.coe_zero, PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out]
    by_cases hk : k = 0
    · subst hk
      have hm := (mem_periodicZeroMeanSubspace_iff z.1).1 z.2
      rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
    · have hc := hcos k hk
      rw [l2Inner_cosModeHPerM z.1 k hk] at hc
      exact (mul_eq_zero.mp hc).resolve_left h2L
  · rw [Submodule.coe_zero, PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out]
    by_cases hk : k = 0
    · subst hk; exact torusSinCoeff_zero _
    · have hs := hsin k hk
      rw [l2Inner_sinModeHPerM z.1 k hk] at hs
      exact (mul_eq_zero.mp hs).resolve_left h2L

/-- Continuous linear functional given by $L^2$ pairing with `v`. -/
def l2InnerCLM (L : ℝ) [Fact (0 < L)] (v : L2Per L) : L2Per L →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ l2Inner L u v
      map_add' := fun x y ↦ by simp only [l2Inner_def, map_add, inner_add_left]
      map_smul' := fun c x ↦ by
        simp only [l2Inner_def, RingHom.id_apply, map_smul, real_inner_smul_left, smul_eq_mul] }
    ‖PeriodicSobolev.toL2 v‖ fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, l2Inner_def, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (PeriodicSobolev.norm_toL2_le u) (norm_nonneg _)).trans_eq
          (mul_comm _ _))

/-- Evaluation of `l2InnerCLM`. -/
theorem l2InnerCLM_apply {L : ℝ} [Fact (0 < L)] (v u : L2Per L) :
    l2InnerCLM L v u = l2Inner L u v := by rfl

/-- Continuous linear functional on `L2PerM L` given by $L^2$ pairing with `v`. -/
def l2InnerM_CLM (L : ℝ) [Fact (0 < L)] (v : L2Per L) : L2PerM L →L[ℝ] ℝ :=
  (l2InnerCLM L v).comp (periodicZeroMeanSubspace 1 L 0).subtypeL

/-- Evaluation of `l2InnerM_CLM`. -/
theorem l2InnerM_CLM_apply {L : ℝ} [Fact (0 < L)] (v : L2Per L) (u : L2PerM L) :
    l2InnerM_CLM L v u = l2Inner L u.1 v := by rfl

/-- Nonlinear weak-PDE spatial pairing functional on `EnergySpace L`. -/
def gPdeFn (L : ℝ) [Fact (0 < L)] (p : HPerM L 1) (U : EnergySpace L) : ℝ :=
  let p₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
  l2Inner L (dxCLM L 0 U.1.1) (dxCLM L 0 p.1) -
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1) p₀ +
    l2Inner L (cubicFluctL2M L U.1).1 p₀

/-- Definitional unfolding of `gPdeFn`. -/
theorem gPdeFn_def (L : ℝ) [Fact (0 < L)] (p : HPerM L 1) (U : EnergySpace L) :
    gPdeFn L p U =
      l2Inner L (dxCLM L 0 U.1.1) (dxCLM L 0 p.1) -
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
        l2Inner L (cubicFluctL2M L U.1).1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) := by
  rfl

/-- Integral form of `gPdeFn`. -/
theorem gPdeFn_eq {L : ℝ} [Fact (0 < L)] (p : HPerM L 1) (U : EnergySpace L) :
    gPdeFn L p U = l2Inner L (dxCLM L 0 U.1.1) (dxCLM L 0 p.1) -
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
      ∫ x, ((U.1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
        (p.1.val : UnitAddTorus (Fin 1) → ℝ) x) ∂(periodicBoxMeasure 1 L) := by
  dsimp only [gPdeFn]; rw [l2Inner_cubicFluctL2M_eq]

/-- Continuity of `gPdeFn L p` on `EnergySpace L`. -/
theorem continuous_gPdeFn (L : ℝ) [Fact (0 < L)] (p : HPerM L 1) :
    Continuous (gPdeFn L p) := by
  let p₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
  have h1 : Continuous fun U : EnergySpace L ↦
      l2InnerCLM L (dxCLM L 0 p.1) (dxCLM L 0 U.1.1) :=
    (l2InnerCLM L (dxCLM L 0 p.1) ∘L dxCLM L 0).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun U : EnergySpace L ↦
      l2InnerCLM L p₀ (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1.1) :=
    (l2InnerCLM L p₀ ∘L PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have h3 : Continuous fun U : EnergySpace L ↦ l2InnerM_CLM L p₀ (cubicFluctL2M L U.1) :=
    (l2InnerM_CLM L p₀).continuous.comp ((continuous_cubicFluctL2M L).comp continuous_fst)
  exact (h1.sub h2).add h3

/-- Continuity of cosine Fourier mode along a continuous curve in `HPerM L m`. -/
theorem continuousOn_cosCoeff {L : ℝ} [Fact (0 < L)] {m : ℕ} {f : ℝ → HPerM L m}
    (hf : ContinuousOn f (Set.Ici 0)) (k : Fin 1 → ℤ) :
    ContinuousOn (fun s ↦ torusCosCoeff (f s).1.val k) (Set.Ici 0) := by
  have heq : (fun s ↦ torusCosCoeff (f s).1.val k) =
      fun s ↦ PeriodicSobolev.cosCoeffCLM k (f s).1 :=
    funext fun s ↦ (PeriodicSobolev.cosCoeffCLM_apply k (f s).1).symm
  rw [heq]
  exact ((PeriodicSobolev.cosCoeffCLM k).continuous.comp continuous_subtype_val).comp_continuousOn
    hf

/-- Continuity of sine Fourier mode along a continuous curve in `HPerM L m`. -/
theorem continuousOn_sinCoeff {L : ℝ} [Fact (0 < L)] {m : ℕ} {f : ℝ → HPerM L m}
    (hf : ContinuousOn f (Set.Ici 0)) (k : Fin 1 → ℤ) :
    ContinuousOn (fun s ↦ torusSinCoeff (f s).1.val k) (Set.Ici 0) := by
  have heq : (fun s ↦ torusSinCoeff (f s).1.val k) =
      fun s ↦ PeriodicSobolev.sinCoeffCLM k (f s).1 :=
    funext fun s ↦ (PeriodicSobolev.sinCoeffCLM_apply k (f s).1).symm
  rw [heq]
  exact ((PeriodicSobolev.sinCoeffCLM k).continuous.comp continuous_subtype_val).comp_continuousOn
    hf

/-- Continuity of finite sum of continuous functions on a set. -/
theorem continuousOn_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) {s : Set ℝ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i ∈ S, f i t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of quartic integral `l4Integral L` on `HPer L 1`. -/
theorem continuous_l4Integral (L : ℝ) [Fact (0 < L)] : Continuous (l4Integral L) := by
  have heq : l4Integral L = fun u : HPer L 1 ↦
      l2Inner L (mulH1L2CLM L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u))
        (mulH1L2CLM L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)) :=
    funext l4Integral_eq_l2Inner_sq
  have hsq : Continuous (fun u : HPer L 1 ↦
      mulH1L2CLM L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)) :=
    (mulH1L2CLM L).continuous₂.comp
      (continuous_id.prodMk (PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous)
  rw [heq]; simp_rw [l2Inner_def]
  exact (PeriodicSobolev.toL2.continuous.comp hsq).inner (PeriodicSobolev.toL2.continuous.comp hsq)

/-- Continuity of `energyFunctional L` on `HPer L 1 × L2Per L`. -/
theorem continuous_energyFunctional (L : ℝ) [Fact (0 < L)] :
    Continuous (energyFunctional L) := by
  rw [show energyFunctional L = fun U : HPer L 1 × L2Per L ↦
      (1 / 2 : ℝ) * (‖PeriodicSobolev.toL2 (dxCLM L 0 U.1)‖ ^ 2 +
        ‖PeriodicSobolev.toL2 U.2‖ ^ 2 -
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1)‖ ^ 2 +
        (1 / 2 : ℝ) * l4Integral L U.1) from funext energyFunctional_def]
  exact continuous_const.mul
    (((((continuous_norm.pow 2).comp ((PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous.comp
      continuous_fst)).add ((continuous_norm.pow 2).comp
        (PeriodicSobolev.toL2.continuous.comp continuous_snd))).sub
      ((continuous_norm.pow 2).comp ((PeriodicSobolev.toL2 ∘L
        PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp continuous_fst))).add
      (continuous_const.mul ((continuous_l4Integral L).comp continuous_fst)))

/-- Continuity of `momentumFunctional L` on `HPer L 1 × L2Per L`. -/
theorem continuous_momentumFunctional (L : ℝ) [Fact (0 < L)] :
    Continuous (momentumFunctional L) := by
  rw [show momentumFunctional L = fun U : HPer L 1 × L2Per L ↦
      ⟪PeriodicSobolev.toL2 (dxCLM L 0 U.1), PeriodicSobolev.toL2 U.2⟫_ℝ from
    funext fun U ↦ by rw [momentumFunctional_def, l2Inner_def]]
  exact ((PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous.comp continuous_fst).inner
    (PeriodicSobolev.toL2.continuous.comp continuous_snd)

/-- Upper bound `T > 0` for a compactly supported smooth test function. -/
theorem exists_upper_bound_support {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ψ t = 0 ∧ deriv ψ t = 0 := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hsupp.isBounded
  refine ⟨max r 0 + 1, by positivity, fun t ht ↦ ?_⟩
  have hnot : t ∉ tsupport ψ := fun hmem ↦ by
    have hball := hr hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
    linarith [le_max_left r 0]
  have hev : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact ⟨hev.eq_of_nhds, by simp [hev.deriv_eq]⟩

/-- Reduction of `(0, ∞)` integral to `(0..T)` when vanishing on `[T, ∞)`. -/
theorem setIntegral_Ioi_eq_intervalIntegral {F : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ t, T ≤ t → F t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), F t = ∫ t in (0 : ℝ)..T, F t := by
  rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1; ext t
  by_cases h1 : 0 < t <;> by_cases h2 : t ≤ T
  · simp [Set.indicator, h1, h2]
  · simp [Set.indicator, h1, h2, hzero t (le_of_not_ge h2)]
  · simp [Set.indicator, h1]
  · simp [Set.indicator, h1]

/-- Derivative formulas for global strong solutions mapped into `EnergySpace L`. -/
theorem strongSolution_toEnergy_hasDeriv {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsGlobalStrongSolutionCPKG3 L W₀ W) {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun r ↦ (strongToEnergyState L (W r)).1.1)
      (toLowerHPerM (by omega : 1 ≤ 2) (W t).2).1 (Set.Ico 0 T) t ∧
    HasDerivWithinAt (fun r ↦ (strongToEnergyState L (W r)).2.1)
      (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)).1 (Set.Ico 0 T) t :=
  strongToEnergyState_hasDerivWithinAt (hW.restrict hT) ht

/-- Gronwall Cauchy estimate comparing two global strong solutions in `EnergySpace L`. -/
theorem diff_strongSolution_cauchy_bound {L : ℝ} [hL : Fact (0 < L)]
    (hL2pi : L < 2 * Real.pi) {W₀₁ W₀₂ : HPerM L 3 × HPerM L 2}
    {W₁ W₂ : ℝ → HPerM L 3 × HPerM L 2}
    (hW₁ : IsGlobalStrongSolutionCPKG3 L W₀₁ W₁)
    (hW₂ : IsGlobalStrongSolutionCPKG3 L W₀₂ W₂)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    (hb₁ : ∀ s ∈ Set.Icc 0 T, ‖(strongToEnergyState L (W₁ s)).1‖ ≤ R)
    (hb₂ : ∀ s ∈ Set.Icc 0 T, ‖(strongToEnergyState L (W₂ s)).1‖ ≤ R) :
    let M₄ : ℝ := 1 - (L / (2 * Real.pi)) ^ 2
    let C_R : ℝ := (sobolevH1LInfConst L) ^ 2 * (3 * R ^ 2)
    let K : ℝ := C_R * (L / (2 * Real.pi)) / M₄
    ∀ t ∈ Set.Icc 0 T,
      ‖strongToEnergyState L (W₁ t) - strongToEnergyState L (W₂ t)‖ ^ 2 ≤
        2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T) *
          ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ ^ 2 := by
  intro M₄ C_R K t ht
  have hM4_pos : 0 < M₄ := by
    dsimp only [M₄]
    have h1 : (L / (2 * Real.pi)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos (by positivity))]
      nlinarith [hL2pi, hL.out, Real.pi_pos]
    linarith
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; positivity
  have hK_nn : 0 ≤ K :=
    div_nonneg (mul_nonneg hCR_nn (div_nonneg hL.out.le (by positivity))) hM4_pos.le
  let Φ₁ : ℝ → EnergySpace L := fun s ↦ strongToEnergyState L (W₁ s)
  let Φ₂ : ℝ → EnergySpace L := fun s ↦ strongToEnergyState L (W₂ s)
  let w : ℝ → HPer L 1 := fun s ↦ (Φ₁ s).1.1 - (Φ₂ s).1.1
  let v : ℝ → L2Per L := fun s ↦ (Φ₁ s).2.1 - (Φ₂ s).2.1
  let E_lin : ℝ → ℝ := fun s ↦
    ‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 -
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s))‖ ^ 2
  have hE_lower : ∀ s, M₄ * (‖PeriodicSobolev.toL2 (v s)‖ ^ 2 +
      ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2) ≤ E_lin s := fun s ↦ by
    have hpw := poincare_wirtinger_dx ((Φ₁ s).1 - (Φ₂ s).1)
    have heq1 : ((Φ₁ s).1 - (Φ₂ s).1).1 = w s := rfl
    rw [heq1] at hpw
    dsimp only [E_lin, M₄]
    rw [PeriodicSobolev.toL2_toLower]
    nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 (v s)‖]
  have hPhi_le_E : ∀ s, ‖Φ₁ s - Φ₂ s‖ ^ 2 ≤
      ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * E_lin s := fun s ↦ by
    have hpw := poincare_wirtinger_dx ((Φ₁ s).1 - (Φ₂ s).1)
    have h1 : ‖(Φ₁ s).1 - (Φ₂ s).1‖ ^ 2 =
        ‖PeriodicSobolev.toL2 (w s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 := by
      change ‖w s‖ ^ 2 = _
      rw [norm_sq_one_eq_L2_add_periodicGradEnergy, ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy]
    have h2 : ‖(Φ₁ s).2 - (Φ₂ s).2‖ ^ 2 = ‖PeriodicSobolev.toL2 (v s)‖ ^ 2 := by
      change ‖v s‖ ^ 2 = _; rw [norm_toL2_eq_norm_L2Per]
    have hsum : ‖Φ₁ s - Φ₂ s‖ ^ 2 ≤
        (1 + (L / (2 * Real.pi)) ^ 2) *
          (‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2) := by
      have hmax : ‖Φ₁ s - Φ₂ s‖ = max ‖(Φ₁ s).1 - (Φ₂ s).1‖ ‖(Φ₁ s).2 - (Φ₂ s).2‖ := rfl
      have hmax_sq : ‖Φ₁ s - Φ₂ s‖ ^ 2 ≤ ‖(Φ₁ s).1 - (Φ₂ s).1‖ ^ 2 + ‖(Φ₁ s).2 - (Φ₂ s).2‖ ^ 2 := by
        rw [hmax]
        rcases le_total ‖(Φ₁ s).1 - (Φ₂ s).1‖ ‖(Φ₁ s).2 - (Φ₂ s).2‖ with hm | hm
        · rw [max_eq_right hm]; linarith [sq_nonneg ‖(Φ₁ s).1 - (Φ₂ s).1‖]
        · rw [max_eq_left hm]; linarith [sq_nonneg ‖(Φ₁ s).2 - (Φ₂ s).2‖]
      have h1' : ‖(Φ₁ s).1 - (Φ₂ s).1‖ ^ 2 ≤
          (1 + (L / (2 * Real.pi)) ^ 2) * ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 := by
        have : ((Φ₁ s).1 - (Φ₂ s).1).1 = w s := rfl
        rw [this] at hpw
        nlinarith
      have hnonneg : 0 ≤ (L / (2 * Real.pi)) ^ 2 * ‖PeriodicSobolev.toL2 (v s)‖ ^ 2 := by
        positivity
      nlinarith
    have hdiv : ‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 ≤
        E_lin s / M₄ := (le_div_iff₀ hM4_pos).mpr (by rw [mul_comm]; exact hE_lower s)
    calc ‖Φ₁ s - Φ₂ s‖ ^ 2
        ≤ (1 + (L / (2 * Real.pi)) ^ 2) * (E_lin s / M₄) :=
          hsum.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
      _ = ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * E_lin s := by ring
  have hE0_le : E_lin 0 ≤ 2 * ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ ^ 2 := by
    have hw0 : w 0 = (strongToEnergyState L W₀₁).1.1 - (strongToEnergyState L W₀₂).1.1 := by
      dsimp only [w, Φ₁, Φ₂]; rw [hW₁.initial, hW₂.initial]
    have hv0 : v 0 = (strongToEnergyState L W₀₁).2.1 - (strongToEnergyState L W₀₂).2.1 := by
      dsimp only [v, Φ₁, Φ₂]; rw [hW₁.initial, hW₂.initial]
    have h1 : ‖PeriodicSobolev.toL2 (dxCLM L 0 (w 0))‖ ^ 2 ≤ ‖w 0‖ ^ 2 := by
      rw [norm_sq_one_eq_L2_add_periodicGradEnergy, ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy]
      linarith [sq_nonneg ‖PeriodicSobolev.toL2 (w 0)‖]
    have h2 : ‖PeriodicSobolev.toL2 (v 0)‖ ^ 2 = ‖v 0‖ ^ 2 := by
      rw [norm_toL2_eq_norm_L2Per]
    have hw_le : ‖w 0‖ ≤ ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ := by
      rw [hw0]; exact le_max_left _ _
    have hv_le : ‖v 0‖ ≤ ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ := by
      rw [hv0]; exact le_max_right _ _
    dsimp only [E_lin]
    nlinarith [sq_nonneg
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w 0))‖,
      norm_nonneg (w 0), norm_nonneg (v 0)]
  let T₁ : ℝ := T + 1
  have hT1 : 0 < T₁ := by dsimp only [T₁]; linarith
  have hΦ₁_eq : Φ₁ = fun s ↦
      (toLowerHPerM (by omega : 1 ≤ 3) (W₁ s).1, toLowerHPerM (by omega : 0 ≤ 2) (W₁ s).2) :=
    funext fun s ↦ strongToEnergyState_def L (W₁ s)
  have hΦ₂_eq : Φ₂ = fun s ↦
      (toLowerHPerM (by omega : 1 ≤ 3) (W₂ s).1, toLowerHPerM (by omega : 0 ≤ 2) (W₂ s).2) :=
    funext fun s ↦ strongToEnergyState_def L (W₂ s)
  have hΦ₁_cont : ContinuousOn Φ₁ (Set.Ico 0 T₁) := hΦ₁_eq ▸
    ((toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp continuous_fst |>.prodMk
      ((toLowerHPerM (by omega : 0 ≤ 2)).continuous.comp continuous_snd)).comp_continuousOn
        (hW₁.continuousOn.mono Ico_subset_Ici_self)
  have hΦ₂_cont : ContinuousOn Φ₂ (Set.Ico 0 T₁) := hΦ₂_eq ▸
    ((toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp continuous_fst |>.prodMk
      ((toLowerHPerM (by omega : 0 ≤ 2)).continuous.comp continuous_snd)).comp_continuousOn
        (hW₂.continuousOn.mono Ico_subset_Ici_self)
  have hw_cont : ContinuousOn w (Set.Ico 0 T₁) :=
    (continuous_subtype_val.comp continuous_fst |>.comp_continuousOn hΦ₁_cont).sub
      (continuous_subtype_val.comp continuous_fst |>.comp_continuousOn hΦ₂_cont)
  have hv_cont : ContinuousOn v (Set.Ico 0 T₁) :=
    (continuous_subtype_val.comp continuous_snd |>.comp_continuousOn hΦ₁_cont).sub
      (continuous_subtype_val.comp continuous_snd |>.comp_continuousOn hΦ₂_cont)
  have hE_cont : ContinuousOn E_lin (Set.Ico 0 T₁) :=
    let n2 := continuous_norm.pow 2
    ((n2.comp PeriodicSobolev.toL2.continuous).comp_continuousOn hv_cont |>.add
      ((n2.comp (PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous).comp_continuousOn hw_cont)).sub
      ((n2.comp (PeriodicSobolev.toL2 ∘L
        PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous).comp_continuousOn hw_cont)
  let E_lin' : ℝ → ℝ := fun s ↦
    -2 * ⟪PeriodicSobolev.toL2 (v s),
      PeriodicSobolev.toL2 (cubicFluctL2M L (Φ₁ s).1 - cubicFluctL2M L (Φ₂ s).1).1⟫_ℝ
  have hE_deriv : ∀ s ∈ Set.Ico 0 T₁, HasDerivWithinAt E_lin (E_lin' s) (Set.Ico 0 T₁) s := by
    intro s hs
    obtain ⟨hdφ1, hdψ1⟩ := strongSolution_toEnergy_hasDeriv hW₁ hT1 hs
    obtain ⟨hdφ2, hdψ2⟩ := strongSolution_toEnergy_hasDeriv hW₂ hT1 hs
    have hdw := hdφ1.sub hdφ2
    have hdv := hdψ1.sub hdψ2
    have hcomb := (((norm_toL2_sq_derivWithin hdv).add
      (norm_toL2_sq_derivWithin ((dxCLM L 0).hasFDerivAt.comp_hasDerivWithinAt s hdw))).sub
        (norm_toL2_sq_derivWithin ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt
          |>.comp_hasDerivWithinAt s hdw))).congr (fun _ _ ↦ rfl) rfl
    let diff_t : HPer L 1 := (toLowerHPerM (by omega : 1 ≤ 2) (W₁ s).2).1 -
      (toLowerHPerM (by omega : 1 ≤ 2) (W₂ s).2).1
    let diff_x : HPer L 1 := (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W₁ s).1)).1 -
      (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W₂ s).1)).1
    have hvt_L2 : PeriodicSobolev.toL2 (v s) = PeriodicSobolev.toL2 diff_t := by
      dsimp only [v, diff_t, Φ₁, Φ₂]; rw [strongToEnergyState_def, strongToEnergyState_def]
      rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1)]
      congr 1; apply PeriodicSobolev.ext
      rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_toLower, PeriodicSobolev.val_sub,
        val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM]
    have hdx_L2 : PeriodicSobolev.toL2 (dxCLM L 0 (w s)) = PeriodicSobolev.toL2 diff_x := by
      rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1)]
      congr 1; apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp only [w, diff_x, Φ₁, Φ₂]; rw [strongToEnergyState_def, strongToEnergyState_def]
        simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_toLower, map_sub,
          torusCosCoeff_sub_periodic hL.out, torusCosCoeff_dxCLM, coe_dxZeroMeanCLM,
          val_toLowerHPerM]
      · dsimp only [w, diff_x, Φ₁, Φ₂]; rw [strongToEnergyState_def, strongToEnergyState_def]
        simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_toLower, map_sub,
          torusSinCoeff_sub_periodic hL.out, torusSinCoeff_dxCLM, coe_dxZeroMeanCLM,
          val_toLowerHPerM]
    have ha_eq : PeriodicSobolev.toL2
        ((dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W₁ s).1)) +
            toLowerHPerM (by omega : 0 ≤ 3) (W₁ s).1 -
            cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W₁ s).1)).1 -
          (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W₂ s).1)) +
            toLowerHPerM (by omega : 0 ≤ 3) (W₂ s).1 -
            cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W₂ s).1)).1) =
        PeriodicSobolev.toL2 (dxCLM L 0 diff_x) +
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s)) -
          PeriodicSobolev.toL2 (cubicFluctL2M L (Φ₁ s).1 - cubicFluctL2M L (Φ₂ s).1).1 := by
      rw [← map_add, ← map_sub]; congr 1
      apply PeriodicSobolev.ext
      dsimp only [w, diff_x, Φ₁, Φ₂]; rw [strongToEnergyState_def, strongToEnergyState_def]
      simp only [AddSubgroupClass.coe_sub, Submodule.coe_add, PeriodicSobolev.val_sub,
        PeriodicSobolev.val_add, coe_dxZeroMeanCLM, PeriodicSobolev.val_toLower, map_sub,
        val_toLowerHPerM]
      abel
    have hcancel : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (w s)),
          PeriodicSobolev.toL2 (dxCLM L 0 diff_t)⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (v s), PeriodicSobolev.toL2 (dxCLM L 0 diff_x)⟫_ℝ = 0 := by
      rw [hdx_L2, hvt_L2, real_inner_comm (PeriodicSobolev.toL2 (dxCLM L 0 diff_x)),
        inner_toL2_dxCLM_skew diff_x diff_t]; ring
    have hsub_map : PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) diff_t) =
        PeriodicSobolev.toL2 (v s) := by rw [PeriodicSobolev.toL2_toLower, hvt_L2]
    refine hcomb.congr_deriv ?_
    dsimp only [E_lin', Function.comp_apply, Pi.sub_apply]
    rw [ha_eq, inner_sub_right, inner_add_right, hsub_map,
      real_inner_comm (PeriodicSobolev.toL2 (v s))
        (PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s)))]
    linarith [hcancel]
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * E_lin s - E_lin 0
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (E_lin' s - K * E_lin s)
  have hφ_cont : ContinuousOn φ (Set.Ico 0 T₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hE_cont).sub continuousOn_const
  have hφ0 : φ 0 ≤ 0 := by dsimp only [φ]; rw [mul_zero, Real.exp_zero, one_mul, sub_self]
  have hφ_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt φ (φ' s) (Set.Ico 0 T) s := by
    intro s hs
    have hs1 : s ∈ Set.Ico 0 T₁ := ⟨hs.1, by dsimp only [T₁]; linarith [hs.2]⟩
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-K * r)) (-K * Real.exp (-K * s))
        (Set.Ico 0 T₁) s := by
      have h1 := ((hasDerivAt_id s).const_mul (-K)).exp.hasDerivWithinAt (s := Set.Ico 0 T₁)
      simpa [Function.comp_def, mul_comm] using h1
    have hd1 := ((hexp.mul (hE_deriv s hs1)).sub (hasDerivWithinAt_const s _ (E_lin 0))).mono
      (fun x (hx : x ∈ Set.Ico 0 T) ↦ ⟨hx.1, by dsimp only [T₁]; linarith [hx.2]⟩)
    exact hd1.congr_deriv (by dsimp only [φ']; ring)
  have hφ'_bound : ∀ s ∈ Set.Ico 0 T, φ' s ≤ 0 * φ s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 T := Ico_subset_Icc_self hs
    have h1 : ‖(Φ₁ s).1‖ ≤ R := hb₁ s hs_cc
    have h2 : ‖(Φ₂ s).1‖ ≤ R := hb₂ s hs_cc
    have hcub : ‖PeriodicSobolev.toL2
        (cubicFluctL2M L (Φ₁ s).1 - cubicFluctL2M L (Φ₂ s).1).1‖ ≤
        C_R * ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s))‖ := by
      rw [norm_toL2_eq_norm_L2Per]
      refine (norm_cubicFluctL2M_sub_le (Φ₁ s).1 (Φ₂ s).1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (norm_nonneg _))
      nlinarith [norm_nonneg (Φ₁ s).1, norm_nonneg (Φ₂ s).1]
    have hpw := poincare_wirtinger_dx ((Φ₁ s).1 - (Φ₂ s).1)
    have hLpi_nn : 0 ≤ L / (2 * Real.pi) := div_nonneg hL.out.le (by positivity)
    have hpw' : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s))‖ ≤
        (L / (2 * Real.pi)) * ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ := by
      rw [PeriodicSobolev.toL2_toLower]
      have heq1 : ((Φ₁ s).1 - (Φ₂ s).1).1 = w s := rfl
      rw [heq1] at hpw
      have hr := mul_nonneg hLpi_nn (norm_nonneg (PeriodicSobolev.toL2 (dxCLM L 0 (w s))))
      nlinarith [norm_nonneg (PeriodicSobolev.toL2 (w s)), hr]
    have hcs : E_lin' s ≤
        2 * (C_R * (L / (2 * Real.pi))) *
          (‖PeriodicSobolev.toL2 (v s)‖ * ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖) := by
      dsimp only [E_lin']
      have h3 := ((neg_le_abs _).trans (abs_real_inner_le_norm (PeriodicSobolev.toL2 (v s))
        (PeriodicSobolev.toL2 (cubicFluctL2M L (Φ₁ s).1 - cubicFluctL2M L (Φ₂ s).1).1))).trans
        (mul_le_mul_of_nonneg_left (hcub.trans (mul_le_mul_of_nonneg_left hpw' hCR_nn))
          (norm_nonneg _))
      linarith
    have hsq := two_mul_le_add_sq ‖PeriodicSobolev.toL2 (v s)‖
      ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖
    have hnn_c : 0 ≤ C_R * (L / (2 * Real.pi)) := mul_nonneg hCR_nn hLpi_nn
    have hsum : 2 * (C_R * (L / (2 * Real.pi))) *
        (‖PeriodicSobolev.toL2 (v s)‖ * ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖) ≤
        C_R * (L / (2 * Real.pi)) *
          (‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2) := by
      nlinarith
    have hlow : C_R * (L / (2 * Real.pi)) *
        (‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2) ≤
        K * E_lin s := by
      have hdiv : ‖PeriodicSobolev.toL2 (v s)‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 ≤
          E_lin s / M₄ := by
        rw [le_div_iff₀ hM4_pos, mul_comm]; exact hE_lower s
      have hmul := mul_le_mul_of_nonneg_left hdiv hnn_c
      dsimp only [K]; linarith [show C_R * (L / (2 * Real.pi)) * (E_lin s / M₄) =
        (C_R * (L / (2 * Real.pi)) / M₄) * E_lin s by ring]
    dsimp only [φ']; rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hcs.trans (hsum.trans hlow)))
  have hgron_Ico := gronwall_of_derivWithin_Ico
    (hφ_cont.mono fun x hx ↦ ⟨hx.1, by dsimp only [T₁]; linarith [hx.2]⟩) hφ0 hφ_deriv hφ'_bound
  have hφ_t : φ t ≤ 0 := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact hgron_Ico t ⟨ht.1, hlt⟩
    · have : (𝓝[Set.Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ico hT.ne ▸ right_mem_Icc.mpr hT.le)
      rw [heq]
      exact le_of_tendsto ((hφ_cont T ⟨hT.le, by dsimp only [T₁]; linarith⟩).tendsto.mono_left
        (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ico 0 T) ↦
          ⟨hx.1, by dsimp only [T₁]; linarith [hx.2]⟩)) (eventually_nhdsWithin_of_forall hgron_Ico)
  have hEt : E_lin t ≤ Real.exp (K * T) * E_lin 0 := by
    dsimp only [φ] at hφ_t
    have hmul : E_lin t ≤ Real.exp (K * t) * E_lin 0 := by
      have hpos := Real.exp_pos (K * t)
      have h1 := mul_le_mul_of_nonneg_left (sub_nonpos.mp hφ_t) hpos.le
      rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero,
        one_mul] at h1
      linarith
    have hE0_nn : 0 ≤ E_lin 0 :=
      (mul_nonneg hM4_pos.le (by positivity)).trans (hE_lower 0)
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)) hE0_nn)
  calc ‖Φ₁ t - Φ₂ t‖ ^ 2
      ≤ ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * E_lin t := hPhi_le_E t
    _ ≤ ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * (Real.exp (K * T) * E_lin 0) :=
        mul_le_mul_of_nonneg_left hEt (by positivity)
    _ ≤ ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) *
          (Real.exp (K * T) * (2 * ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE0_le (Real.exp_pos _).le)
          (by positivity)
    _ = 2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T) *
          ‖strongToEnergyState L W₀₁ - strongToEnergyState L W₀₂‖ ^ 2 := by ring

end Helpers


end Papers.arxiv_2506_05547

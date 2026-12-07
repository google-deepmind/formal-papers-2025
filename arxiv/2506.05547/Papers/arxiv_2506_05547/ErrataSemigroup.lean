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

public import Papers.arxiv_2506_05547.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Source Discrepancy Counterexamples for Lemma 2.1 (`\label{lemmaC0}`) in `arXiv:2506.05547`

This module formalizes counterexamples to the literal contraction statement of Lemma 2.1
(`\label{lemmaC0}`, lines 317–342) in `klein-gordon-cubic4.tex`.
The paper claims that $A(\phi, \psi) = (\partial_x^{-1} \psi, \partial_x^3 \phi)$ generates a
$C_0$-semigroup of contractions on $X = H^2_{\mathrm{per}, m}([0, L]) \times
L^2_{\mathrm{per}, m}([0, L])$, writing at line 325 that
$(A(\phi, \psi), (\phi, \psi))_X = (\partial_x^{-1}\psi, \phi)_{H^2_{\mathrm{per}}} +
(\partial_x^3\phi, \psi)_{L^2_{\mathrm{per}}} = 0$. In fact, $(\partial_x^{-1}\psi, \phi)_{H^2}$
contains lower-order $L^2$ and $H^1$ terms, so for **every** $L > 0$:

1. On the first harmonic $k_0 = 1$ ($\xi = 2\pi / L$), taking $\phi(x) = \cos(\xi x)$ and
   $\psi(x) = \sin(\xi x)$ makes
   $\langle A(\phi, \psi), (\phi, \psi) \rangle_{H^2 \times L^2} > 0$
   (`semigroupGeneratorA_inner_pos`).
2. Consequently, `semigroupGeneratorAHilb L` on the Hilbert direct sum
   `WithLp 2 (HPerM L 2 × L2PerM L)` is not dissipative (`semigroupGeneratorAHilb_not_dissipative`)
   and generates no contraction semigroup (`semigroupGeneratorAHilb_no_contractionSemigroup`).
3. Likewise, `semigroupGeneratorA L` on `PhaseSpace L = HPerM L 2 × L2PerM L` (`max` product
   norm) fails the Lumer–Phillips dissipativity bound `λ * ‖U‖ ≤ ‖λ • U - A U‖`
   (`semigroupGeneratorA_not_dissipative`) and generates no contraction semigroup
   (`semigroupGeneratorA_no_contractionSemigroup`).

The repaired form of Lemma 2.1—similarity via a continuous linear equivalence to a contraction
semigroup generator on the homogeneous Hilbert space $\dot{H}^2_{\mathrm{per}, m} \times
L^2_{\mathrm{per}, m}$—is formalized in `Papers.«arxiv-2506.05547».SemigroupC0`.

## Main declarations

* `Papers.«arxiv-2506.05547».semigroupGeneratorAHilb`: canonical Hilbert-space realization of
  `semigroupGeneratorA L` on `WithLp 2 (HPerM L 2 × L2PerM L)`.
* `Papers.«arxiv-2506.05547».semigroupGeneratorA_inner_pos`: explicit element of `D(A)` with
  strictly positive $H^2 \times L^2$ inner product $\langle A U, U \rangle_{H^2 \times L^2} > 0$.
* `Papers.«arxiv-2506.05547».semigroupGeneratorAHilb_not_dissipative`,
  `Papers.«arxiv-2506.05547».semigroupGeneratorAHilb_no_contractionSemigroup`: disproof of
  dissipativity and contraction-semigroup generation in the $H^2 \times L^2$ Hilbert norm.
* `Papers.«arxiv-2506.05547».semigroupGeneratorA_not_dissipative`,
  `Papers.«arxiv-2506.05547».semigroupGeneratorA_no_contractionSemigroup`: disproof of
  dissipativity and contraction-semigroup generation in the `PhaseSpace L` product norm.

## Source correspondence

* `klein-gordon-cubic4.tex`, Lemma 2.1 (`\label{lemmaC0}`,
  lines 317–342).
-/

public section

noncomputable section

open TauCeti.Semigroups UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2506_05547

private def hilbOfLpLinearMap (L : ℝ) [Fact (0 < L)] :
    WithLp 2 (HPerM L 2 × L2PerM L) →ₗ[ℝ] PhaseSpace L where
  toFun := WithLp.ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def hilbToPhaseDom {L : ℝ} [Fact (0 < L)]
    (w : (semigroupGeneratorA L).domain.comap (hilbOfLpLinearMap L)) :
    (semigroupGeneratorA L).domain :=
  ⟨WithLp.ofLp w.1, Submodule.mem_comap.1 w.2⟩

/-- Canonical Hilbert-space realization of `semigroupGeneratorA L` on the $L^2$-direct sum
`WithLp 2 (HPerM L 2 × L2PerM L)` carrying the $H^2_{\mathrm{per}} \times L^2_{\mathrm{per}}$
inner product of Lemma 2.1 (`\label{lemmaC0}`, line 325). -/
def semigroupGeneratorAHilb (L : ℝ) [Fact (0 < L)] :
    WithLp 2 (HPerM L 2 × L2PerM L) →ₗ.[ℝ] WithLp 2 (HPerM L 2 × L2PerM L) where
  domain := (semigroupGeneratorA L).domain.comap (hilbOfLpLinearMap L)
  toFun :=
    { toFun := fun w ↦ WithLp.toLp 2 (semigroupGeneratorA L (hilbToPhaseDom w))
      map_add' := fun w₁ w₂ ↦ by
        have h : hilbToPhaseDom (w₁ + w₂) = hilbToPhaseDom w₁ + hilbToPhaseDom w₂ :=
          Subtype.ext rfl
        rw [h]
        exact congrArg (WithLp.toLp 2) ((semigroupGeneratorA L).map_add _ _)
      map_smul' := fun r w ↦ by
        have h : hilbToPhaseDom (r • w) = r • hilbToPhaseDom w := Subtype.ext rfl
        rw [h]
        exact congrArg (WithLp.toLp 2) ((semigroupGeneratorA L).map_smul r _) }

section Counterexamples

private def modeOne : Fin 1 → ℤ := fun _ ↦ 1

private theorem modeOne_ne_zero : modeOne ≠ 0 := by
  intro h
  have : modeOne 0 = (0 : Fin 1 → ℤ) 0 := congrFun h 0
  simp [modeOne] at this

private theorem neg_modeOne_ne_modeOne : -modeOne ≠ modeOne := by
  intro h
  have : (-modeOne) 0 = modeOne 0 := congrFun h 0
  simp [modeOne] at this

private theorem neg_modeOne_ne_zero : -modeOne ≠ 0 :=
  neg_ne_zero.2 modeOne_ne_zero

private def cosModeOne (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPerM L m :=
  let c : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = modeOne ∨ j = -modeOne then 1 else 0
  have hc : ∀ j, c (-j) = c j := fun j ↦ by
    dsimp only [c]
    by_cases hj1 : j = modeOne <;> by_cases hj2 : j = -modeOne
    · rw [hj1]; simp
    · rw [hj1]; simp
    · rw [hj2]; simp
    · simp [hj1, hj2, show -j ≠ modeOne from fun h ↦ hj2 (neg_eq_iff_eq_neg.1 h),
        show -j ≠ -modeOne from fun h ↦ hj1 (neg_inj.1 h)]
  have hsum : Summable fun j : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L j) ^ m * (c j ^ 2 + (0 : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {modeOne, -modeOne}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [c, hj.1, hj.2]
  ⟨PeriodicSobolev.ofRealFourierCoeffs c 0 hc (fun _ ↦ by simp) hsum, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    simp [c, modeOne_ne_zero, eq_comm]⟩

private def sinModeOne (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPerM L m :=
  let s : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = modeOne then 1 else if j = -modeOne then -1 else 0
  have hs : ∀ j, s (-j) = -s j := fun j ↦ by
    dsimp only [s]
    by_cases hj1 : j = modeOne
    · rw [hj1]; simp [neg_modeOne_ne_modeOne]
    · by_cases hj2 : j = -modeOne
      · rw [hj2]; simp [neg_modeOne_ne_modeOne]
      · simp [hj1, hj2, show -j ≠ modeOne from fun h ↦ hj2 (neg_eq_iff_eq_neg.1 h),
          show -j ≠ -modeOne from fun h ↦ hj1 (neg_inj.1 h)]
  have hsum : Summable fun j : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L j) ^ m * ((0 : ℝ) ^ 2 + s j ^ 2) :=
    summable_of_ne_finset_zero (s := {modeOne, -modeOne}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [s, hj.1, hj.2]
  ⟨PeriodicSobolev.ofRealFourierCoeffs 0 s (fun _ ↦ by simp) hs hsum, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    rfl⟩

private theorem torusCosCoeff_cosModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) :
    torusCosCoeff (cosModeOne L m).1.val k =
      if k = modeOne ∨ k = -modeOne then 1 else 0 :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_cosModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) :
    torusSinCoeff (cosModeOne L m).1.val k = 0 :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusCosCoeff_sinModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) :
    torusCosCoeff (sinModeOne L m).1.val k = 0 :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_sinModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) :
    torusSinCoeff (sinModeOne L m).1.val k =
      if k = modeOne then 1 else if k = -modeOne then -1 else 0 :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem hperM_ext_val {L : ℝ} [Fact (0 < L)] {m : ℕ} {u v : HPerM L m}
    (hcos : ∀ k : Fin 1 → ℤ, torusCosCoeff u.1.val k = torusCosCoeff v.1.val k)
    (hsin : ∀ k : Fin 1 → ℤ, torusSinCoeff u.1.val k = torusSinCoeff v.1.val k) : u = v := by
  ext1
  apply PeriodicSobolev.ext
  exact eq_of_torusCoeff_eq_periodic (Fact.out : 0 < L) hcos hsin

private theorem cosModeOne_val_eq {L : ℝ} [Fact (0 < L)] (m₁ m₂ : ℕ) :
    (cosModeOne L m₁).1.val = (cosModeOne L m₂).1.val :=
  eq_of_torusCoeff_eq_periodic (Fact.out : 0 < L)
    (fun k ↦ by rw [torusCosCoeff_cosModeOne, torusCosCoeff_cosModeOne])
    (fun k ↦ by rw [torusSinCoeff_cosModeOne, torusSinCoeff_cosModeOne])

private theorem sinModeOne_val_eq {L : ℝ} [Fact (0 < L)] (m₁ m₂ : ℕ) :
    (sinModeOne L m₁).1.val = (sinModeOne L m₂).1.val :=
  eq_of_torusCoeff_eq_periodic (Fact.out : 0 < L)
    (fun k ↦ by rw [torusCosCoeff_sinModeOne, torusCosCoeff_sinModeOne])
    (fun k ↦ by rw [torusSinCoeff_sinModeOne, torusSinCoeff_sinModeOne])

private theorem dxZeroMean_cosModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) :
    dxZeroMeanCLM L m (cosModeOne L (m + 1)) = (2 * Real.pi / L) • sinModeOne L m := by
  apply hperM_ext_val <;> intro k
  · rw [coe_dxZeroMeanCLM, torusCosCoeff_dxCLM, torusSinCoeff_cosModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic (Fact.out : 0 < L),
      torusCosCoeff_sinModeOne]
    simp
  · rw [coe_dxZeroMeanCLM, torusSinCoeff_dxCLM, torusCosCoeff_cosModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic (Fact.out : 0 < L),
      torusSinCoeff_sinModeOne]
    by_cases hk1 : k = modeOne
    · subst hk1; simp [modeOne]
    · by_cases hk2 : k = -modeOne
      · subst hk2; simp [modeOne, neg_modeOne_ne_modeOne]; ring
      · simp [hk1, hk2]

private theorem dxZeroMean_sinModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) :
    dxZeroMeanCLM L m (sinModeOne L (m + 1)) = (-(2 * Real.pi / L)) • cosModeOne L m := by
  apply hperM_ext_val <;> intro k
  · rw [coe_dxZeroMeanCLM, torusCosCoeff_dxCLM, torusSinCoeff_sinModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic (Fact.out : 0 < L),
      torusCosCoeff_cosModeOne]
    by_cases hk1 : k = modeOne
    · subst hk1; simp [modeOne]
    · by_cases hk2 : k = -modeOne
      · subst hk2; simp [modeOne, neg_modeOne_ne_modeOne]; ring
      · simp [hk1, hk2]
  · rw [coe_dxZeroMeanCLM, torusSinCoeff_dxCLM, torusCosCoeff_sinModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic (Fact.out : 0 < L),
      torusSinCoeff_cosModeOne]
    simp

private theorem dxInv_sinModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) :
    dxInvCLM L m (sinModeOne L m) = (L / (2 * Real.pi)) • cosModeOne L (m + 1) := by
  apply hperM_ext_val <;> intro k
  · rw [torusCosCoeff_dxInvCLM, torusSinCoeff_sinModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic (Fact.out : 0 < L),
      torusCosCoeff_cosModeOne]
    by_cases hk0 : k = 0
    · subst hk0
      simp [modeOne_ne_zero.symm, neg_modeOne_ne_zero.symm]
    · simp only [hk0, ↓reduceIte]
      by_cases hk1 : k = modeOne
      · subst hk1; simp [modeOne]
      · by_cases hk2 : k = -modeOne
        · subst hk2; simp [modeOne, neg_modeOne_ne_modeOne]; ring
        · simp [hk1, hk2]
  · rw [torusSinCoeff_dxInvCLM, torusCosCoeff_sinModeOne, Submodule.coe_smul,
      PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic (Fact.out : 0 < L),
      torusSinCoeff_cosModeOne]
    simp

private theorem inner_cosModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) :
    ⟪cosModeOne L m, cosModeOne L m⟫_ℝ = 2 * L * (1 + (2 * Real.pi / L) ^ 2) ^ m := by
  rw [Submodule.coe_inner]
  have hsum := PeriodicSobolev.hasSum_inner (cosModeOne L m).1 (cosModeOne L m).1
  have hfin : (∑ k ∈ ({modeOne, -modeOne} : Finset (Fin 1 → ℤ)),
      L ^ 1 * (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (cosModeOne L m).1.val k * torusCosCoeff (cosModeOne L m).1.val k +
          torusSinCoeff (cosModeOne L m).1.val k * torusSinCoeff (cosModeOne L m).1.val k)) =
      ⟪(cosModeOne L m).1, (cosModeOne L m).1⟫_ℝ := by
    rw [← hsum.tsum_eq]
    exact (tsum_eq_sum fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [torusCosCoeff_cosModeOne, torusSinCoeff_cosModeOne, hk.1, hk.2]).symm
  rw [← hfin, Finset.sum_pair neg_modeOne_ne_modeOne.symm]
  have hfm : periodicFreqSq L modeOne = (2 * Real.pi / L) ^ 2 := by
    simp [periodicFreqSq_def, modeOne]
  have hfnm : periodicFreqSq L (-modeOne) = (2 * Real.pi / L) ^ 2 := by
    rw [periodicFreqSq_neg, hfm]
  simp only [torusCosCoeff_cosModeOne, torusSinCoeff_cosModeOne, true_or, or_true, ↓reduceIte,
    hfm, hfnm]
  ring

private theorem inner_sinModeOne {L : ℝ} [Fact (0 < L)] (m : ℕ) :
    ⟪sinModeOne L m, sinModeOne L m⟫_ℝ = 2 * L * (1 + (2 * Real.pi / L) ^ 2) ^ m := by
  rw [Submodule.coe_inner]
  have hsum := PeriodicSobolev.hasSum_inner (sinModeOne L m).1 (sinModeOne L m).1
  have hfin : (∑ k ∈ ({modeOne, -modeOne} : Finset (Fin 1 → ℤ)),
      L ^ 1 * (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (sinModeOne L m).1.val k * torusCosCoeff (sinModeOne L m).1.val k +
          torusSinCoeff (sinModeOne L m).1.val k * torusSinCoeff (sinModeOne L m).1.val k)) =
      ⟪(sinModeOne L m).1, (sinModeOne L m).1⟫_ℝ := by
    rw [← hsum.tsum_eq]
    exact (tsum_eq_sum fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [torusCosCoeff_sinModeOne, torusSinCoeff_sinModeOne, hk.1, hk.2]).symm
  rw [← hfin, Finset.sum_pair neg_modeOne_ne_modeOne.symm]
  have hfm : periodicFreqSq L modeOne = (2 * Real.pi / L) ^ 2 := by
    simp [periodicFreqSq_def, modeOne]
  have hfnm : periodicFreqSq L (-modeOne) = (2 * Real.pi / L) ^ 2 := by
    rw [periodicFreqSq_neg, hfm]
  simp only [torusCosCoeff_sinModeOne, torusSinCoeff_sinModeOne, ↓reduceIte,
    neg_modeOne_ne_modeOne, hfm, hfnm]
  ring

private theorem norm_cosModeOne_two {L : ℝ} [hL : Fact (0 < L)] (a : ℝ) :
    ‖a • cosModeOne L 2‖ = |a| * Real.sqrt (2 * L) * (1 + (2 * Real.pi / L) ^ 2) := by
  have hsq : ‖cosModeOne L 2‖ ^ 2 = 2 * L * ((1 + (2 * Real.pi / L) ^ 2) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_cosModeOne]
  have hnorm : ‖cosModeOne L 2‖ = Real.sqrt (2 * L) * (1 + (2 * Real.pi / L) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_mul (by linarith [hL.out] : 0 ≤ 2 * L),
      Real.sqrt_sq (by positivity : 0 ≤ 1 + (2 * Real.pi / L) ^ 2)]
  rw [norm_smul, Real.norm_eq_abs, hnorm, mul_assoc]

private theorem norm_sinModeOne_zero {L : ℝ} [Fact (0 < L)] (b : ℝ) :
    ‖b • sinModeOne L 0‖ = |b| * Real.sqrt (2 * L) := by
  have hsq : ‖sinModeOne L 0‖ ^ 2 = 2 * L := by
    rw [← real_inner_self_eq_norm_sq, inner_sinModeOne]
    ring
  have hnorm : ‖sinModeOne L 0‖ = Real.sqrt (2 * L) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [norm_smul, Real.norm_eq_abs, hnorm]

private def modeOneState (L : ℝ) [Fact (0 < L)] (a b : ℝ) : PhaseSpace L :=
  (a • cosModeOne L 2, b • sinModeOne L 0)

private theorem modeOneState_mem_domain (L : ℝ) [Fact (0 < L)] (a b : ℝ) :
    modeOneState L a b ∈ (semigroupGeneratorA L).domain := by
  rw [mem_semigroupGeneratorA_domain_iff]
  refine ⟨?_, ?_⟩
  · have h3 : (a • cosModeOne L 3).1.val = (modeOneState L a b).1.1.val := by
      simp only [modeOneState, Submodule.coe_smul, PeriodicSobolev.val_smul,
        cosModeOne_val_eq 3 2]
    rw [← h3]
    exact (a • cosModeOne L 3).1.mem
  · have h1 : (b • sinModeOne L 1).1.val = (modeOneState L a b).2.1.val := by
      simp only [modeOneState, Submodule.coe_smul, PeriodicSobolev.val_smul,
        sinModeOne_val_eq 1 0]
    rw [← h1]
    exact (b • sinModeOne L 1).1.mem

private theorem semigroupGeneratorA_modeOneState (L : ℝ) [Fact (0 < L)] (a b : ℝ) :
    semigroupGeneratorA L ⟨modeOneState L a b, modeOneState_mem_domain L a b⟩ =
      ((b * (L / (2 * Real.pi))) • cosModeOne L 2,
        (-(a * (2 * Real.pi / L) ^ 3)) • sinModeOne L 0) := by
  have hφ : ((a • cosModeOne L 3 : HPerM L 3) : HPer L 3).val =
      (modeOneState L a b).1.1.val := by
    simp only [modeOneState, Submodule.coe_smul, PeriodicSobolev.val_smul, cosModeOne_val_eq 3 2]
  have hψ : ((b • sinModeOne L 1 : HPerM L 1) : HPer L 1).val =
      (modeOneState L a b).2.1.val := by
    simp only [modeOneState, Submodule.coe_smul, PeriodicSobolev.val_smul, sinModeOne_val_eq 1 0]
  rw [semigroupGeneratorA_apply ⟨modeOneState L a b, modeOneState_mem_domain L a b⟩
    (a • cosModeOne L 3) (b • sinModeOne L 1) hφ hψ]
  ext1
  · dsimp only
    rw [map_smul, dxInv_sinModeOne, smul_smul]
  · dsimp only
    have hs1 : dxZeroMeanCLM L 2 (a • cosModeOne L 3) =
        (a * (2 * Real.pi / L)) • sinModeOne L 2 := by
      rw [map_smul, dxZeroMean_cosModeOne, smul_smul]
    have hs2 : dxZeroMeanCLM L 1 ((a * (2 * Real.pi / L)) • sinModeOne L 2) =
        (-(a * (2 * Real.pi / L) ^ 2)) • cosModeOne L 1 := by
      rw [map_smul, dxZeroMean_sinModeOne, smul_smul]; congr 1; ring
    have hs3 : dxZeroMeanCLM L 0 ((-(a * (2 * Real.pi / L) ^ 2)) • cosModeOne L 1) =
        (-(a * (2 * Real.pi / L) ^ 3)) • sinModeOne L 0 := by
      rw [map_smul, dxZeroMean_cosModeOne, smul_smul]; congr 1; ring
    rw [hs1, hs2, hs3]

/-- **Counterexample to Lemma 2.1 (`\label{lemmaC0}`, line 325)**: for every $L > 0$, the
first-harmonic pair $U_0 = (\cos(2\pi x / L), \sin(2\pi x / L)) \in D(A)$ has strictly positive
$H^2_{\mathrm{per}} \times L^2_{\mathrm{per}}$ inner product
$\langle (A U_0)_1, (U_0)_1 \rangle_{H^2} + \langle (A U_0)_2, (U_0)_2 \rangle_{L^2} > 0$,
disproving the identity `(A(\phi, \psi), (\phi, \psi))_X = 0` at line 325. -/
theorem semigroupGeneratorA_inner_pos (L : ℝ) [hL : Fact (0 < L)] :
    ∃ U : (semigroupGeneratorA L).domain,
      0 < ⟪(semigroupGeneratorA L U).1, (U : PhaseSpace L).1⟫_ℝ +
        ⟪(semigroupGeneratorA L U).2, (U : PhaseSpace L).2⟫_ℝ := by
  let U : (semigroupGeneratorA L).domain :=
    ⟨modeOneState L 1 1, modeOneState_mem_domain L 1 1⟩
  refine ⟨U, ?_⟩
  have hA := semigroupGeneratorA_modeOneState L 1 1
  have h1 : (semigroupGeneratorA L U).1 = (L / (2 * Real.pi)) • cosModeOne L 2 := by
    simpa [U, one_mul] using congrArg Prod.fst hA
  have h2 : (semigroupGeneratorA L U).2 = (-(2 * Real.pi / L) ^ 3) • sinModeOne L 0 := by
    simpa [U, one_mul] using congrArg Prod.snd hA
  have hu1 : (U : PhaseSpace L).1 = cosModeOne L 2 := one_smul ℝ _
  have hu2 : (U : PhaseSpace L).2 = sinModeOne L 0 := one_smul ℝ _
  rw [h1, h2, hu1, hu2, real_inner_smul_left, real_inner_smul_left,
    inner_cosModeOne, inner_sinModeOne]
  have hpow0 : (1 + (2 * Real.pi / L) ^ 2) ^ (0 : ℕ) = 1 := pow_zero _
  have hL0 : 0 < L := hL.out
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hid :
      L / (2 * Real.pi) * (2 * L * (1 + (2 * Real.pi / L) ^ 2) ^ 2) +
        (-(2 * Real.pi / L) ^ 3) * (2 * L * (1 + (2 * Real.pi / L) ^ 2) ^ 0) =
      2 * L * (L / (2 * Real.pi) + 4 * Real.pi / L) := by
    rw [hpow0]
    field_simp [hL0.ne', hpi0.ne']
    ring
  rw [hid]
  positivity

/-- **Counterexample to Lemma 2.1 (`\label{lemmaC0}`) in the $H^2 \times L^2$ Hilbert norm**:
for every $L > 0$, `semigroupGeneratorAHilb L` is not dissipative on
`WithLp 2 (HPerM L 2 × L2PerM L)`. -/
theorem semigroupGeneratorAHilb_not_dissipative (L : ℝ) [Fact (0 < L)] :
    ¬ IsDissipative (semigroupGeneratorAHilb L) := by
  rw [isDissipative_iff_real_inner_nonpos]
  push Not
  obtain ⟨U, hU⟩ := semigroupGeneratorA_inner_pos L
  let w : (semigroupGeneratorAHilb L).domain :=
    ⟨WithLp.toLp 2 (U : PhaseSpace L), Submodule.mem_comap.2 U.2⟩
  refine ⟨w, ?_⟩
  have hpair :
      ⟪semigroupGeneratorAHilb L w, (w : WithLp 2 (HPerM L 2 × L2PerM L))⟫_ℝ =
        ⟪(semigroupGeneratorA L U).1, (U : PhaseSpace L).1⟫_ℝ +
          ⟪(semigroupGeneratorA L U).2, (U : PhaseSpace L).2⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    rfl
  rw [hpair]
  exact hU

/-- **Counterexample to Lemma 2.1 (`\label{lemmaC0}`) in the $H^2 \times L^2$ Hilbert norm**:
for every $L > 0$, `semigroupGeneratorAHilb L` is not the generator of any $C_0$-semigroup of
contractions on `WithLp 2 (HPerM L 2 × L2PerM L)`. -/
theorem semigroupGeneratorAHilb_no_contractionSemigroup (L : ℝ) [Fact (0 < L)] :
    ¬ ∃ S : ContractionSemigroup (WithLp 2 (HPerM L 2 × L2PerM L)),
      S.toStronglyContinuousSemigroup.generator = semigroupGeneratorAHilb L := by
  rintro ⟨S, hS⟩
  have hd := S.isDissipative_generator
  rw [hS] at hd
  exact semigroupGeneratorAHilb_not_dissipative L hd

/-- **Counterexample to Lemma 2.1 (`\label{lemmaC0}`) in the `PhaseSpace L` product norm**:
for every $L > 0$, `semigroupGeneratorA L` is not dissipative on
`PhaseSpace L = HPerM L 2 × L2PerM L`. -/
theorem semigroupGeneratorA_not_dissipative (L : ℝ) [hL : Fact (0 < L)] :
    ¬ IsDissipative (semigroupGeneratorA L) := by
  rw [isDissipative_iff]
  push Not
  have hL0 : 0 < L := hL.out
  have hpi0 : 0 < Real.pi := Real.pi_pos
  let ξ : ℝ := 2 * Real.pi / L
  have hξ : 0 < ξ := by positivity
  let lam : ℝ := ξ ^ 3 + 1
  have hlam : 1 < lam := by dsimp [lam]; linarith [pow_pos hξ 3]
  have hlam0 : 0 < lam := by linarith
  let b : ℝ := ξ / (2 * lam)
  have hb0 : 0 < b := by positivity
  let U : (semigroupGeneratorA L).domain :=
    ⟨modeOneState L 1 b, modeOneState_mem_domain L 1 b⟩
  refine ⟨lam, hlam0, U, ?_⟩
  have hU_ge : Real.sqrt (2 * L) * (1 + ξ ^ 2) ≤ ‖(U : PhaseSpace L)‖ := by
    have hfst : ‖(U : PhaseSpace L).1‖ ≤ ‖(U : PhaseSpace L)‖ := le_max_left _ _
    have hn1 : ‖(U : PhaseSpace L).1‖ = Real.sqrt (2 * L) * (1 + ξ ^ 2) := by
      change ‖(1 : ℝ) • cosModeOne L 2‖ = _
      rw [norm_cosModeOne_two, abs_one, one_mul]
    linarith
  have hA := semigroupGeneratorA_modeOneState L 1 b
  have hsub1 : (lam • (U : PhaseSpace L) - semigroupGeneratorA L U).1 =
      (lam - 1 / (2 * lam)) • cosModeOne L 2 := by
    change lam • ((1 : ℝ) • cosModeOne L 2) - (semigroupGeneratorA L U).1 = _
    rw [show (semigroupGeneratorA L U).1 = (b * (L / (2 * Real.pi))) • cosModeOne L 2 from
      congrArg Prod.fst hA, smul_smul, ← sub_smul]
    congr 1
    dsimp only [b, ξ]
    field_simp [hL0.ne', hpi0.ne', hlam0.ne']
  have hsub2 : (lam • (U : PhaseSpace L) - semigroupGeneratorA L U).2 =
      (ξ / 2 + ξ ^ 3) • sinModeOne L 0 := by
    change lam • (b • sinModeOne L 0) - (semigroupGeneratorA L U).2 = _
    rw [show (semigroupGeneratorA L U).2 = (-((1 : ℝ) * (2 * Real.pi / L) ^ 3)) • sinModeOne L 0
      from congrArg Prod.snd hA, smul_smul, ← sub_smul]
    congr 1
    dsimp only [b, ξ]
    field_simp [hlam0.ne']
    ring
  have hcoeff1_pos : 0 < lam - 1 / (2 * lam) := by
    have hlt : 1 / (2 * lam) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hcoeff1_lt : lam - 1 / (2 * lam) < lam := by
    have hp : 0 < 1 / (2 * lam) := by positivity
    linarith
  have hcoeff2_lt : ξ / 2 + ξ ^ 3 < lam * (1 + ξ ^ 2) := by
    have hdiff : lam * (1 + ξ ^ 2) - (ξ / 2 + ξ ^ 3) =
        ξ ^ 5 + (ξ - 1 / 4) ^ 2 + 15 / 16 := by
      dsimp only [lam]
      ring
    linarith [pow_pos hξ 5, sq_nonneg (ξ - 1 / 4)]
  have hsqrt_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by linarith)
  have hn_fst : ‖(lam • (U : PhaseSpace L) - semigroupGeneratorA L U).1‖ <
      lam * ‖(U : PhaseSpace L)‖ := by
    rw [hsub1, norm_cosModeOne_two, abs_of_pos hcoeff1_pos]
    have h1 : (lam - 1 / (2 * lam)) * Real.sqrt (2 * L) * (1 + ξ ^ 2) <
        lam * (Real.sqrt (2 * L) * (1 + ξ ^ 2)) := by
      nlinarith [show 0 < Real.sqrt (2 * L) * (1 + ξ ^ 2) from by positivity]
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hU_ge hlam0.le)
  have hn_snd : ‖(lam • (U : PhaseSpace L) - semigroupGeneratorA L U).2‖ <
      lam * ‖(U : PhaseSpace L)‖ := by
    rw [hsub2, norm_sinModeOne_zero, abs_of_pos (by positivity)]
    have h1 : (ξ / 2 + ξ ^ 3) * Real.sqrt (2 * L) <
        lam * (Real.sqrt (2 * L) * (1 + ξ ^ 2)) := by
      nlinarith
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hU_ge hlam0.le)
  change max ‖(lam • (U : PhaseSpace L) - semigroupGeneratorA L U).1‖
      ‖(lam • (U : PhaseSpace L) - semigroupGeneratorA L U).2‖ < lam * ‖(U : PhaseSpace L)‖
  exact max_lt hn_fst hn_snd

/-- **Counterexample to Lemma 2.1 (`\label{lemmaC0}`) in the `PhaseSpace L` product norm**:
for every $L > 0$, `semigroupGeneratorA L` is not the generator of any $C_0$-semigroup of
contractions on `PhaseSpace L = HPerM L 2 × L2PerM L`. -/
theorem semigroupGeneratorA_no_contractionSemigroup (L : ℝ) [Fact (0 < L)] :
    ¬ ∃ S : ContractionSemigroup (PhaseSpace L),
      S.toStronglyContinuousSemigroup.generator = semigroupGeneratorA L := by
  rintro ⟨S, hS⟩
  have hd := S.isDissipative_generator
  rw [hS] at hd
  exact semigroupGeneratorA_not_dissipative L hd

end Counterexamples

end Papers.arxiv_2506_05547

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


public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Papers.arxiv_2506_05547.Defs
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Similarity

import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Zero-Mean Sobolev Embeddings and $C_0$-Semigroup Generation for `arXiv:2506.05547`

This module formalizes zero-mean periodic Sobolev inclusions and projections together with the
repaired Lemma 2.1 (`\label{lemmaC0}`, lines 317–342) for the linearized operator
$A(\phi, \psi) = (\partial_x^{-1}\psi, \partial_x^3\phi)$ on
$X = H^2_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ in
`klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».toLowerHPerM`, `periodicFluctProjHPerM`,
  `inner_L2Per_eq_inner_toL2`, `norm_toL2_eq_norm_L2Per`: zero-mean Sobolev embeddings,
  projections, and inner-product identities.
* `Papers.«arxiv-2506.05547».hilbContractionSemigroup`,
  `Papers.«arxiv-2506.05547».semigroup_of_lemmaC0`,
  `Papers.«arxiv-2506.05547».semigroup_of_lemmaC0_norm_bound`,
  `Papers.«arxiv-2506.05547».generator_semigroup_of_lemmaC0`,
  `Papers.«arxiv-2506.05547».lemmaC0`: repaired Lemma 2.1 (`\label{lemmaC0}`).

## Source correspondence

* `klein-gordon-cubic4.tex`, Lemma 2.1 (`\label{lemmaC0}`,
  lines 317–342): `hilbContractionSemigroup`, `semigroup_of_lemmaC0`,
  `generator_semigroup_of_lemmaC0`, `lemmaC0`.

## Formalization notes

* `klein-gordon-cubic4.tex`, Lemma 2.1 (`\label{lemmaC0}`,
  lines 317–342) states that $A$ generates a $C_0$-semigroup of contractions directly on
  $X = H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$, omitting lower-order terms in the
  inhomogeneous $H^2$ inner product at line 325. In reality $A$ is not dissipative and generates
  no contraction semigroup in either the `PhaseSpace L` norm or the inhomogeneous $H^2 \times L^2$
  Hilbert norm (`Papers.«arxiv-2506.05547».ErrataSemigroup`). Conjugating by `phaseToHilbCLE` onto
  $\dot{H}^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ yields a contraction semigroup whose
  similar semigroup on $X$ is uniformly bounded (`semigroup_of_lemmaC0_norm_bound`) and suffices
  for Lemma 2.2 (`\label{lwpthm1}`). See also `Papers.«arxiv-2506.05547».Errata`.
-/


noncomputable section
public section

open Filter MeasureTheory Metric Set Topology UnitAddTorus TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Zero-Mean Sobolev Embeddings and Semigroup Generation (Lemma 2.1, `\label{lemmaC0}`) -/

section LemmaC0

/-- Continuous inclusion $H^{m_2}_{\mathrm{per}, m}([0, L]) \hookrightarrow
H^{m_1}_{\mathrm{per}, m}([0, L])$ for $m_1 \le m_2$. -/
def toLowerHPerM {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    HPerM L m₂ →L[ℝ] HPerM L m₁ :=
  ((PeriodicSobolev.toLower h) ∘L (periodicZeroMeanSubspace 1 L m₂).subtypeL).codRestrict
    (periodicZeroMeanSubspace 1 L m₁) fun u ↦ by
      rw [mem_periodicZeroMeanSubspace_iff, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype, PeriodicSobolev.toL2_toLower]
      exact (mem_periodicZeroMeanSubspace_iff u.1).1 u.2

@[simp]
theorem coe_toLowerHPerM {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : HPerM L m₂) :
    ((toLowerHPerM h u : HPerM L m₁) : HPer L m₁) = PeriodicSobolev.toLower h u.1 := by
  simp only [toLowerHPerM]; rfl

/-- Zero-mean fluctuation projection $H^m_{\mathrm{per}}([0, L]) \to
H^m_{\mathrm{per}, m}([0, L])$. -/
def periodicFluctProjHPerM (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPer L m →L[ℝ] HPerM L m :=
  (periodicFluctProj 1 L m).codRestrict (periodicZeroMeanSubspace 1 L m) fun u ↦
    (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_periodicFluctProj u)

@[simp]
theorem coe_periodicFluctProjHPerM {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L m) :
    ((periodicFluctProjHPerM L m u : HPerM L m) : HPer L m) = periodicFluctProj 1 L m u := by
  simp only [periodicFluctProjHPerM]; rfl

/-- Agreement of the `L2Per L` Hilbert inner product with `PeriodicSobolev.toL2`. -/
theorem inner_L2Per_eq_inner_toL2 {L : ℝ} [hL : Fact (0 < L)] (u v : L2Per L) :
    ⟪u, v⟫_ℝ = ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hL.out u.val v.val
  have h2 := PeriodicSobolev.hasSum_inner u v
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  simp only [pow_zero, mul_one] at h2
  exact h2.unique h1

/-- Norm equality `‖PeriodicSobolev.toL2 v‖ = ‖v‖` for `v : L2Per L`. -/
theorem norm_toL2_eq_norm_L2Per {L : ℝ} [Fact (0 < L)] (v : L2Per L) :
    ‖PeriodicSobolev.toL2 v‖ = ‖v‖ := by
  have hsq : ‖PeriodicSobolev.toL2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_L2Per_eq_inner_toL2]
  nlinarith [norm_nonneg v, norm_nonneg (PeriodicSobolev.toL2 v)]

theorem norm_dxCLM_apply_le {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (u : HPer L (m + 1)) :
    ‖dxCLM L m u‖ ≤ ‖u‖ := by
  have hsq : ‖dxCLM L m u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (dxCLM L m u))
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM]
    have hfreq : (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 ≤ 1 + periodicFreqSq L k := by
      rw [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      linarith
    have h1 : (1 + periodicFreqSq L k) ^ m * (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 ≤
        (1 + periodicFreqSq L k) ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hfreq (one_add_periodicFreqSq_pow_pos L m k).le
    have hcs : 0 ≤ L ^ 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
      mul_nonneg (pow_nonneg hL.out.le 1) (by positivity)
    nlinarith
  nlinarith [norm_nonneg (dxCLM L m u), norm_nonneg u]

theorem norm_toLower_apply_le {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : HPer L m₂) : ‖PeriodicSobolev.toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖PeriodicSobolev.toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (PeriodicSobolev.toLower h u))
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [PeriodicSobolev.val_toLower]
    have hpow : (1 + periodicFreqSq L k) ^ m₁ ≤ (1 + periodicFreqSq L k) ^ m₂ :=
      pow_le_pow_right₀ (by linarith [periodicFreqSq_nonneg L k]) h
    have hcs : 0 ≤ L ^ 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
      mul_nonneg (pow_nonneg hL.out.le 1) (by positivity)
    nlinarith
  nlinarith [norm_nonneg (PeriodicSobolev.toLower h u), norm_nonneg u]

private def mkHPerM_of_mem {L : ℝ} [Fact (0 < L)] {m m' : ℕ} (u : HPerM L m)
    (hm : MemPeriodicSobolev L m' u.1.val) : HPerM L m' :=
  ⟨⟨u.1.val, hm⟩, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have h0 := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at h0⟩

private def dx2ZeroMeanCLE (L : ℝ) [Fact (0 < L)] : HPerM L 2 ≃L[ℝ] L2PerM L :=
  ContinuousLinearEquiv.equivOfInverse
    (dxZeroMeanCLM L 0 ∘L dxZeroMeanCLM L 1) (dxInvCLM L 1 ∘L dxInvCLM L 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

private abbrev HilbPhaseSpace (L : ℝ) [Fact (0 < L)] : Type :=
  WithLp 2 (L2PerM L × L2PerM L)

private def toProdL2CLE (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F) ≃L[ℝ] WithLp 2 (E × F) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := WithLp.prod_continuous_toLp 2 E F }
    { toFun := WithLp.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := WithLp.prod_continuous_ofLp 2 E F }
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private def phaseToHilbCLE (L : ℝ) [Fact (0 < L)] : PhaseSpace L ≃L[ℝ] HilbPhaseSpace L :=
  ((dx2ZeroMeanCLE L).prodCongr (ContinuousLinearEquiv.refl ℝ (L2PerM L))).trans
    (toProdL2CLE (L2PerM L) (L2PerM L))

private def hilbDomainSubmodule (L : ℝ) [Fact (0 < L)] : Submodule ℝ (HilbPhaseSpace L) where
  carrier := {w | MemPeriodicSobolev L 1 (WithLp.ofLp w).1.1.val ∧
    MemPeriodicSobolev L 1 (WithLp.ofLp w).2.1.val}
  zero_mem' := ⟨memPeriodicSobolev_zero Fact.out 1, memPeriodicSobolev_zero Fact.out 1⟩
  add_mem' hw₁ hw₂ := ⟨hw₁.1.add Fact.out hw₂.1, hw₁.2.add Fact.out hw₂.2⟩
  smul_mem' r _ hw := ⟨hw.1.smul Fact.out r, hw.2.smul Fact.out r⟩

private def hilbDomFst {L : ℝ} [Fact (0 < L)] (w : hilbDomainSubmodule L) : HPerM L 1 :=
  mkHPerM_of_mem (WithLp.ofLp w.1).1 w.2.1

private def hilbDomSnd {L : ℝ} [Fact (0 < L)] (w : hilbDomainSubmodule L) : HPerM L 1 :=
  mkHPerM_of_mem (WithLp.ofLp w.1).2 w.2.2

private def hilbGeneratorA (L : ℝ) [Fact (0 < L)] : HilbPhaseSpace L →ₗ.[ℝ] HilbPhaseSpace L where
  domain := hilbDomainSubmodule L
  toFun :=
    { toFun := fun w ↦
        WithLp.toLp 2 (dxZeroMeanCLM L 0 (hilbDomSnd w), dxZeroMeanCLM L 0 (hilbDomFst w))
      map_add' := fun w₁ w₂ ↦ by
        have h1 : hilbDomFst (w₁ + w₂) = hilbDomFst w₁ + hilbDomFst w₂ := by
          ext1; apply PeriodicSobolev.ext; rfl
        have h2 : hilbDomSnd (w₁ + w₂) = hilbDomSnd w₁ + hilbDomSnd w₂ := by
          ext1; apply PeriodicSobolev.ext; rfl
        rw [h1, h2, map_add, map_add]; rfl
      map_smul' := fun r w ↦ by
        have h1 : hilbDomFst (r • w) = r • hilbDomFst w := by
          ext1; apply PeriodicSobolev.ext; rfl
        have h2 : hilbDomSnd (r • w) = r • hilbDomSnd w := by
          ext1; apply PeriodicSobolev.ext; rfl
        rw [h1, h2, map_smul, map_smul, RingHom.id_apply]; rfl }

private theorem hilbGeneratorA_isDissipative (L : ℝ) [Fact (0 < L)] :
    IsDissipative (hilbGeneratorA L) := by
  rw [isDissipative_iff_real_inner_nonpos]; intro w
  let u : HPerM L 1 := hilbDomFst w; let v : HPerM L 1 := hilbDomSnd w
  have hu_eq : (WithLp.ofLp (w : HilbPhaseSpace L)).1 = toLowerHPerM (by omega : 0 ≤ 1) u := by
    ext1; apply PeriodicSobolev.ext; rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; rfl
  have hv_eq : (WithLp.ofLp (w : HilbPhaseSpace L)).2 = toLowerHPerM (by omega : 0 ≤ 1) v := by
    ext1; apply PeriodicSobolev.ext; rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; rfl
  have hinner : ⟪hilbGeneratorA L w, (w : HilbPhaseSpace L)⟫_ℝ =
      ⟪PeriodicSobolev.toL2 (dxCLM L 0 v.1), PeriodicSobolev.toL2 u.1⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (dxCLM L 0 u.1), PeriodicSobolev.toL2 v.1⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    have ha1 : (WithLp.ofLp (hilbGeneratorA L w)).1 = dxZeroMeanCLM L 0 v := rfl
    have ha2 : (WithLp.ofLp (hilbGeneratorA L w)).2 = dxZeroMeanCLM L 0 u := rfl
    rw [ha1, ha2, hu_eq, hv_eq, Submodule.coe_inner, Submodule.coe_inner,
      inner_L2Per_eq_inner_toL2, inner_L2Per_eq_inner_toL2]
    simp only [coe_dxZeroMeanCLM, coe_toLowerHPerM, PeriodicSobolev.toL2_toLower]
  rw [hinner, inner_toL2_dxCLM_skew v.1 u.1, real_inner_comm (PeriodicSobolev.toL2 v.1)]; linarith

private theorem freqTrunc_zeroMean {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (S : Finset (Fin 1 → ℤ)) (u : HPerM L m) :
    PeriodicSobolev.freqTrunc S u.1 ∈ periodicZeroMeanSubspace 1 L m := by
  rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
    PeriodicSobolev.torusCosCoeff_freqTrunc]
  have h0 : torusCosCoeff u.1.val 0 = 0 := by
    have hm := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
  split_ifs <;> simp [h0]

private theorem memPeriodicSobolev_freqTrunc {L : ℝ} [Fact (0 < L)] (m m' : ℕ)
    (S : Finset (Fin 1 → ℤ)) (u : PeriodicSobolev 1 L m) :
    MemPeriodicSobolev L m' (PeriodicSobolev.freqTrunc S u).val := by
  rw [memPeriodicSobolev_iff]
  refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ ?_
  rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]; simp [hk]

private theorem hilbGeneratorA_dense_domain (L : ℝ) [Fact (0 < L)] :
    Dense ((hilbGeneratorA L).domain : Set (HilbPhaseSpace L)) := by
  rw [dense_iff_closure_eq]; ext w; simp only [Set.mem_univ, iff_true]
  let u : L2PerM L := (WithLp.ofLp w).1; let v : L2PerM L := (WithLp.ofLp w).2
  let seq : Finset (Fin 1 → ℤ) → HilbPhaseSpace L := fun S ↦
    WithLp.toLp 2 (⟨PeriodicSobolev.freqTrunc S u.1, freqTrunc_zeroMean S u⟩,
      ⟨PeriodicSobolev.freqTrunc S v.1, freqTrunc_zeroMean S v⟩)
  refine mem_closure_of_tendsto (f := seq) (b := atTop) ?_ (Eventually.of_forall fun S ↦ ?_)
  · have hu : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
        (⟨PeriodicSobolev.freqTrunc S u.1, freqTrunc_zeroMean S u⟩ : L2PerM L)) atTop (𝓝 u) :=
      tendsto_subtype_rng.2 (PeriodicSobolev.tendsto_freqTrunc u.1)
    have hv : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
        (⟨PeriodicSobolev.freqTrunc S v.1, freqTrunc_zeroMean S v⟩ : L2PerM L)) atTop (𝓝 v) :=
      tendsto_subtype_rng.2 (PeriodicSobolev.tendsto_freqTrunc v.1)
    exact ((WithLp.prod_continuous_toLp 2 (L2PerM L) (L2PerM L)).tendsto (u, v)).comp
      (hu.prodMk_nhds hv)
  · exact ⟨memPeriodicSobolev_freqTrunc 0 1 S u.1, memPeriodicSobolev_freqTrunc 0 1 S v.1⟩

private theorem neg_mode1_ne_self {k : Fin 1 → ℤ} (hk : k ≠ 0) : -k ≠ k := by
  intro h; apply hk
  have h0 : (-k) 0 = k 0 := congrFun h 0
  simp only [Pi.neg_apply] at h0
  have hk0 : k 0 = 0 := by omega
  ext i; rw [Subsingleton.elim i 0]; exact hk0

private def cosModeHPerM (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) (hk : k ≠ 0) :
    HPerM L m :=
  let c : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k ∨ j = -k then 1 else 0
  have hc : ∀ j, c (-j) = c j := fun j ↦ by
    dsimp only [c]; by_cases hj1 : j = k <;> by_cases hj2 : j = -k
    · rw [hj1]; simp
    · rw [hj1]; simp
    · rw [hj2]; simp
    · simp [hj1, hj2, show -j ≠ k from fun h ↦ hj2 (neg_eq_iff_eq_neg.1 h),
        show -j ≠ -k from fun h ↦ hj1 (neg_inj.1 h)]
  have hsum : Summable fun j : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L j) ^ m * (c j ^ 2 + (0 : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [c, hj.1, hj.2]
  ⟨PeriodicSobolev.ofRealFourierCoeffs c 0 hc (fun _ ↦ by simp) hsum, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]; simp [c, hk, eq_comm]⟩

private def sinModeHPerM (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) (hk : k ≠ 0) :
    HPerM L m :=
  let hkne := neg_mode1_ne_self hk
  let s : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k then 1 else if j = -k then -1 else 0
  have hs : ∀ j, s (-j) = -s j := fun j ↦ by
    dsimp only [s]; by_cases hj1 : j = k
    · rw [hj1]; simp [hkne]
    · by_cases hj2 : j = -k
      · rw [hj2]; simp [hkne]
      · simp [hj1, hj2, show -j ≠ k from fun h ↦ hj2 (neg_eq_iff_eq_neg.1 h),
          show -j ≠ -k from fun h ↦ hj1 (neg_inj.1 h)]
  have hsum : Summable fun j : Fin 1 → ℤ ↦
      (1 + periodicFreqSq L j) ^ m * ((0 : ℝ) ^ 2 + s j ^ 2) :=
    summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [s, hj.1, hj.2]
  ⟨PeriodicSobolev.ofRealFourierCoeffs 0 s (fun _ ↦ by simp) hs hsum, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]; rfl⟩

private theorem periodicGradInner_eq_inner_dxCLM {L : ℝ} [hL : Fact (0 < L)] (u v : HPer L 1) :
    periodicGradInner 1 L u v =
      ⟪PeriodicSobolev.toL2 (dxCLM L 0 u), PeriodicSobolev.toL2 (dxCLM L 0 v)⟫_ℝ := by
  have h1 := hasSum_periodicGradInner u v
  have h2 := hasSum_inner_periodicBoxMeasure hL.out (dxCLM L 0 u).val (dxCLM L 0 v).val
  simp only [PeriodicSobolev.toL2_apply]
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
    periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring

private theorem memPeriodicSobolev_one_of_weakDeriv {L : ℝ} [hL : Fact (0 < L)]
    (v0 h0 : L2Per L) (hh0_zeroMean : IsPeriodicZeroMean (PeriodicSobolev.toL2 h0))
    (hweak : ∀ η : HPerM L 1,
      ⟪PeriodicSobolev.toL2 v0, PeriodicSobolev.toL2 (dxCLM L 0 η.1)⟫_ℝ =
        -⟪PeriodicSobolev.toL2 h0, PeriodicSobolev.toL2 η.1⟫_ℝ) :
    MemPeriodicSobolev L 1 v0.val ∧
      ∀ k : Fin 1 → ℤ,
        torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff v0.val k ∧
        torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff v0.val k := by
  have hL0 : L ^ 1 ≠ 0 := pow_ne_zero 1 hL.out.ne'
  have hcoeff_rel : ∀ k : Fin 1 → ℤ,
      torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff v0.val k ∧
      torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff v0.val k := by
    intro k; by_cases hk : k = 0
    · subst hk
      have hh0 : torusCosCoeff h0.val 0 = 0 := by
        rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hh0_zeroMean
      simp [hh0, torusSinCoeff_zero]
    · have hkne := neg_mode1_ne_self hk; constructor
      · let ηc := cosModeHPerM L 1 k hk
        have hwc := hweak ηc; simp only [PeriodicSobolev.toL2_apply] at hwc
        have heq :=
          (hasSum_inner_periodicBoxMeasure hL.out v0.val (dxCLM L 0 ηc.1).val).tsum_eq.trans
          (hwc.trans (hasSum_inner_periodicBoxMeasure hL.out h0.val ηc.1.val).neg.tsum_eq.symm)
        rw [tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [ηc, cosModeHPerM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
                PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
                PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2],
            tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [ηc, cosModeHPerM, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
                PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2],
            Finset.sum_pair hkne.symm, Finset.sum_pair hkne.symm] at heq
        simp only [ηc, cosModeHPerM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Pi.zero_apply, ↓reduceIte,
          true_or, mul_zero, mul_one, neg_zero, zero_add, add_zero, torusCosCoeff_neg,
          torusSinCoeff_neg] at heq
        linarith [mul_left_cancel₀ hL0 (show L ^ 1 *
          (2 * (-(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff v0.val k)) =
          L ^ 1 * (2 * torusCosCoeff h0.val k) by linarith)]
      · let ηs := sinModeHPerM L 1 k hk
        have hws := hweak ηs; simp only [PeriodicSobolev.toL2_apply] at hws
        have heq :=
          (hasSum_inner_periodicBoxMeasure hL.out v0.val (dxCLM L 0 ηs.1).val).tsum_eq.trans
          (hws.trans (hasSum_inner_periodicBoxMeasure hL.out h0.val ηs.1.val).neg.tsum_eq.symm)
        rw [tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [ηs, sinModeHPerM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
                PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
                PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2],
            tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp [ηs, sinModeHPerM, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
                PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2],
            Finset.sum_pair hkne.symm, Finset.sum_pair hkne.symm] at heq
        simp only [ηs, sinModeHPerM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Pi.zero_apply, ↓reduceIte,
          mul_zero, mul_one, neg_zero, zero_add, add_zero, torusCosCoeff_neg,
          torusSinCoeff_neg] at heq
        linarith [mul_left_cancel₀ hL0 (show L ^ 1 *
          (2 * ((2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff v0.val k)) =
          L ^ 1 * (2 * torusSinCoeff h0.val k) by linarith)]
  refine ⟨?_, hcoeff_rel⟩
  rw [memPeriodicSobolev_iff]
  refine (((memPeriodicSobolev_iff L 0 v0.val).1 v0.mem).add
    ((memPeriodicSobolev_iff L 0 h0.val).1 h0.mem)).congr fun k ↦ ?_
  obtain ⟨hc, hs⟩ := hcoeff_rel k
  rw [hc, hs, periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

private theorem hilbGeneratorA_one_sub_surjective (L : ℝ) [hL : Fact (0 < L)] :
    Function.Surjective fun w : (hilbGeneratorA L).domain ↦
      (1 : ℝ) • (w : HilbPhaseSpace L) - hilbGeneratorA L w := by
  intro fg
  let f : L2PerM L := (WithLp.ofLp fg).1; let g : L2PerM L := (WithLp.ofLp fg).2
  have hB : IsCoercive (innerSL ℝ : HPerM L 1 →L[ℝ] HPerM L 1 →L[ℝ] ℝ) :=
    ⟨1, zero_lt_one, fun u ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul, sq]⟩
  let ℓ : StrongDual ℝ (HPerM L 1) :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (periodicBoxMeasure 1 L))
        (PeriodicSobolev.toL2 f.1)).comp
      (PeriodicSobolev.toL2 ∘L (periodicZeroMeanSubspace 1 L 1).subtypeL) -
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (periodicBoxMeasure 1 L))
        (PeriodicSobolev.toL2 g.1)).comp
      (PeriodicSobolev.toL2 ∘L dxCLM L 0 ∘L (periodicZeroMeanSubspace 1 L 1).subtypeL)
  let u : HPerM L 1 := hB.solutionOfFunctional ℓ
  have hu_weak : ∀ η : HPerM L 1,
      ⟪PeriodicSobolev.toL2 u.1, PeriodicSobolev.toL2 η.1⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (dxCLM L 0 u.1), PeriodicSobolev.toL2 (dxCLM L 0 η.1)⟫_ℝ =
      ⟪PeriodicSobolev.toL2 f.1, PeriodicSobolev.toL2 η.1⟫_ℝ -
        ⟪PeriodicSobolev.toL2 g.1, PeriodicSobolev.toL2 (dxCLM L 0 η.1)⟫_ℝ := by
    intro η
    have h1 : innerSL ℝ u η = ⟪PeriodicSobolev.toL2 u.1, PeriodicSobolev.toL2 η.1⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (dxCLM L 0 u.1), PeriodicSobolev.toL2 (dxCLM L 0 η.1)⟫_ℝ := by
      rw [innerSL_apply_apply, Submodule.coe_inner, inner_one_eq_L2_add_periodicGradInner,
        periodicGradInner_eq_inner_dxCLM]
    rw [← h1]; exact hB.apply_solutionOfFunctional_eq ℓ η
  let v0 : L2PerM L := dxZeroMeanCLM L 0 u + g
  let h0 : L2PerM L := toLowerHPerM (by omega : 0 ≤ 1) u - f
  obtain ⟨hv0_mem, hcoeff_rel⟩ := memPeriodicSobolev_one_of_weakDeriv v0.1 h0.1
    ((mem_periodicZeroMeanSubspace_iff h0.1).1 h0.2) fun η ↦ by
      have hw := hu_weak η
      have hv0_l2 : PeriodicSobolev.toL2 v0.1 =
          PeriodicSobolev.toL2 (dxCLM L 0 u.1) + PeriodicSobolev.toL2 g.1 := by simp [v0, map_add]
      have hh0_l2 : PeriodicSobolev.toL2 h0.1 =
          PeriodicSobolev.toL2 u.1 - PeriodicSobolev.toL2 f.1 := by simp [h0, map_sub]
      rw [hv0_l2, hh0_l2, inner_add_left, inner_sub_left]; linarith
  let v0_H1 : HPerM L 1 := mkHPerM_of_mem v0 hv0_mem
  have hv0_low : toLowerHPerM (by omega : 0 ≤ 1) v0_H1 = v0 := by
    ext1; apply PeriodicSobolev.ext; rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; rfl
  let w : (hilbGeneratorA L).domain :=
    ⟨WithLp.toLp 2 (toLowerHPerM (by omega : 0 ≤ 1) u, toLowerHPerM (by omega : 0 ≤ 1) v0_H1),
      ⟨by rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; exact u.1.mem,
        by rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; exact v0_H1.1.mem⟩⟩
  refine ⟨w, ?_⟩
  have hsnd_eq : hilbDomSnd w = v0_H1 := by
    ext1; apply PeriodicSobolev.ext
    change (toLowerHPerM (by omega : 0 ≤ 1) v0_H1).1.val = v0_H1.1.val
    rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]
  have hfst_eq : hilbDomFst w = u := by
    ext1; apply PeriodicSobolev.ext
    change (toLowerHPerM (by omega : 0 ≤ 1) u).1.val = u.1.val
    rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]
  have hdx_v : dxZeroMeanCLM L 0 (hilbDomSnd w) = h0 := by
    rw [hsnd_eq]; ext1; apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [coe_dxZeroMeanCLM, torusCosCoeff_dxCLM, (hcoeff_rel k).1]; rfl
    · rw [coe_dxZeroMeanCLM, torusSinCoeff_dxCLM, (hcoeff_rel k).2]; rfl
  have hdx_u : dxZeroMeanCLM L 0 (hilbDomFst w) = dxZeroMeanCLM L 0 u := by rw [hfst_eq]
  apply WithLp.ofLp_injective; rw [WithLp.ofLp_sub, WithLp.ofLp_smul]; ext1
  · simp only [Prod.fst_sub, one_smul]
    change toLowerHPerM (by omega : 0 ≤ 1) u - dxZeroMeanCLM L 0 (hilbDomSnd w) = f
    rw [hdx_v]; dsimp only [h0]; abel
  · simp only [Prod.snd_sub, one_smul]
    change toLowerHPerM (by omega : 0 ≤ 1) v0_H1 - dxZeroMeanCLM L 0 (hilbDomFst w) = g
    rw [hv0_low, hdx_u]; dsimp only [v0]; abel

private theorem hilbGeneratorA_isMDissipative (L : ℝ) [Fact (0 < L)] :
    IsMDissipative (hilbGeneratorA L) :=
  (hilbGeneratorA_isDissipative L).isMDissipative zero_lt_one (hilbGeneratorA_one_sub_surjective L)

/-- The contraction $C_0$-semigroup on `WithLp 2 (L2PerM L × L2PerM L)` generated by the conjugate
operator of `semigroupGeneratorA L` (Lemma 2.1, `\label{lemmaC0}`). -/
def hilbContractionSemigroup (L : ℝ) [Fact (0 < L)] :
    ContractionSemigroup (WithLp 2 (L2PerM L × L2PerM L)) :=
  (hilbGeneratorA_isMDissipative L).yosidaLimitSemigroup (hilbGeneratorA_dense_domain L)

/-- The strongly continuous semigroup on `PhaseSpace L = HPerM L 2 × L2PerM L` obtained by
conjugating `hilbContractionSemigroup L` (Lemma 2.1, `\label{lemmaC0}`). -/
def semigroup_of_lemmaC0 (L : ℝ) [Fact (0 < L)] : StronglyContinuousSemigroup (PhaseSpace L) :=
  (hilbContractionSemigroup L).toStronglyContinuousSemigroup.similar (phaseToHilbCLE L).symm

/-- Uniform operator-norm bound for `semigroup_of_lemmaC0 L` on $[0, +\infty)$. -/
theorem semigroup_of_lemmaC0_norm_bound (L : ℝ) [Fact (0 < L)] :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ t : ℝ, 0 ≤ t → ‖(semigroup_of_lemmaC0 L).realOperator t‖ ≤ C_S := by
  let e := phaseToHilbCLE L
  refine ⟨‖(e.symm : HilbPhaseSpace L →L[ℝ] PhaseSpace L)‖ *
      ‖(e : PhaseSpace L →L[ℝ] HilbPhaseSpace L)‖ + 1, by positivity, fun t ht ↦ ?_⟩
  rw [semigroup_of_lemmaC0,
    StronglyContinuousSemigroup.similar_realOperator _ (phaseToHilbCLE L).symm t,
    ContinuousLinearEquiv.symm_symm]
  have hcon : ‖(hilbContractionSemigroup L).toStronglyContinuousSemigroup.realOperator t‖ ≤ 1 := by
    simpa using (hilbContractionSemigroup L).hasGrowthBound.bound t ht
  calc ‖((e.symm : HilbPhaseSpace L →L[ℝ] PhaseSpace L).comp
          (((hilbContractionSemigroup L).toStronglyContinuousSemigroup.realOperator t).comp
            (e : PhaseSpace L →L[ℝ] HilbPhaseSpace L)))‖
      ≤ ‖(e.symm : HilbPhaseSpace L →L[ℝ] PhaseSpace L)‖ *
          ‖((hilbContractionSemigroup L).toStronglyContinuousSemigroup.realOperator t).comp
            (e : PhaseSpace L →L[ℝ] HilbPhaseSpace L)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e.symm : HilbPhaseSpace L →L[ℝ] PhaseSpace L)‖ *
          (‖(hilbContractionSemigroup L).toStronglyContinuousSemigroup.realOperator t‖ *
            ‖(e : PhaseSpace L →L[ℝ] HilbPhaseSpace L)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖(e.symm : HilbPhaseSpace L →L[ℝ] PhaseSpace L)‖ *
          (1 * ‖(e : PhaseSpace L →L[ℝ] HilbPhaseSpace L)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcon (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by linarith

/-- **Lemma 2.1 (`\label{lemmaC0}`) — Generator Identification**:
the generator of `semigroup_of_lemmaC0 L` on `PhaseSpace L = HPerM L 2 × L2PerM L` equals
`semigroupGeneratorA L`. -/
theorem generator_semigroup_of_lemmaC0 (L : ℝ) [Fact (0 < L)] :
    (semigroup_of_lemmaC0 L).generator = semigroupGeneratorA L := by
  let S_hilb := (hilbContractionSemigroup L).toStronglyContinuousSemigroup
  have hgen_hilb : S_hilb.generator = hilbGeneratorA L :=
    (hilbGeneratorA_isMDissipative L).yosidaLimitSemigroup_generator (hilbGeneratorA_dense_domain L)
  have hgen_apply : ∀ (x : S_hilb.generator.domain) (y : (hilbGeneratorA L).domain),
      (x : HilbPhaseSpace L) = (y : HilbPhaseSpace L) →
      S_hilb.generator x = hilbGeneratorA L y := by
    revert hgen_hilb; generalize S_hilb.generator = G
    rintro rfl x y hxy; exact congrArg _ (Subtype.ext hxy)
  have hdx2_val : ∀ (u2 : HPerM L 2) (u3 : HPerM L 3), u2.1.val = u3.1.val →
      (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 u2)).1.val =
        (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 u3)).1.val := by
    intro u2 u3 hu23
    refine eq_of_torusCoeff_eq_periodic (Fact.out : 0 < L) (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [coe_dxZeroMeanCLM, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, hu23]
    · simp only [coe_dxZeroMeanCLM, torusSinCoeff_dxCLM, torusCosCoeff_dxCLM, hu23]
  have hdom_iff : ∀ U : PhaseSpace L, U ∈ (semigroup_of_lemmaC0 L).domain ↔
      U ∈ (semigroupGeneratorA L).domain := by
    intro U
    rw [semigroup_of_lemmaC0, S_hilb.mem_similar_domain_iff (phaseToHilbCLE L).symm U,
      ContinuousLinearEquiv.symm_symm, ← S_hilb.generator_domain, hgen_hilb,
      mem_semigroupGeneratorA_domain_iff]
    change (MemPeriodicSobolev L 1 (WithLp.ofLp (phaseToHilbCLE L U)).1.1.val ∧
      MemPeriodicSobolev L 1 (WithLp.ofLp (phaseToHilbCLE L U)).2.1.val) ↔
      (MemPeriodicSobolev L 3 U.1.1.val ∧ MemPeriodicSobolev L 1 U.2.1.val)
    have h1eq : (WithLp.ofLp (phaseToHilbCLE L U)).1 =
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 U.1) := rfl
    have h2eq : (WithLp.ofLp (phaseToHilbCLE L U)).2 = U.2 := rfl
    rw [h1eq, h2eq]
    refine and_congr_left' ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
    · let w : HPerM L 1 := mkHPerM_of_mem (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 U.1)) h1
      let u3 : HPerM L 3 := dxInvCLM L 2 (dxInvCLM L 1 w)
      have hu3_val : u3.1.val = U.1.1.val := by
        have hinv : dxInvCLM L 1 (dxInvCLM L 0 (toLowerHPerM (by omega : 0 ≤ 1) w)) = U.1 := by
          have hw : toLowerHPerM (by omega : 0 ≤ 1) w =
              dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 U.1) := by
            ext1; apply PeriodicSobolev.ext; rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]; rfl
          have hs1 := congrArg (dxInvCLM L 0) hw
          rw [dxInvCLM_dxZeroMeanCLM] at hs1
          have hs2 := congrArg (dxInvCLM L 1) hs1
          rwa [dxInvCLM_dxZeroMeanCLM] at hs2
        rw [← hinv]
        refine eq_of_torusCoeff_eq_periodic (Fact.out : 0 < L) (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [u3, torusCosCoeff_dxInvCLM, torusSinCoeff_dxInvCLM,
            coe_toLowerHPerM, PeriodicSobolev.val_toLower]
        · simp only [u3, torusSinCoeff_dxInvCLM, torusCosCoeff_dxInvCLM,
            coe_toLowerHPerM, PeriodicSobolev.val_toLower]
      rw [← hu3_val]
      exact u3.1.mem
    · let u3 : HPerM L 3 := mkHPerM_of_mem U.1 h3
      rw [hdx2_val U.1 u3 rfl]
      exact (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 u3)).1.mem
  refine LinearPMap.ext ?_ ?_
  · ext U; rw [(semigroup_of_lemmaC0 L).generator_domain]; exact hdom_iff U
  · intro U hU1 hU2
    have hU_dom : U ∈ (semigroup_of_lemmaC0 L).domain := by
      rwa [(semigroup_of_lemmaC0 L).generator_domain] at hU1
    have hsim : (semigroup_of_lemmaC0 L).generator
        ⟨U, by rw [(semigroup_of_lemmaC0 L).generator_domain]; exact hU_dom⟩ =
        (phaseToHilbCLE L).symm (S_hilb.generator ⟨phaseToHilbCLE L U, by
          rw [S_hilb.generator_domain]
          exact (S_hilb.mem_similar_domain_iff (phaseToHilbCLE L).symm U).mp hU_dom⟩) := by
      simpa [semigroup_of_lemmaC0] using
        S_hilb.similar_generator_apply (phaseToHilbCLE L).symm hU_dom
    change (semigroup_of_lemmaC0 L).generator ⟨U, hU1⟩ = semigroupGeneratorA L ⟨U, hU2⟩
    have hsub1 : (⟨U, hU1⟩ : (semigroup_of_lemmaC0 L).generator.domain) =
        ⟨U, by rw [(semigroup_of_lemmaC0 L).generator_domain]; exact hU_dom⟩ := Subtype.ext rfl
    rw [hsub1, hsim]
    have heU_dom : phaseToHilbCLE L U ∈ hilbDomainSubmodule L := by
      have h := (S_hilb.mem_similar_domain_iff (phaseToHilbCLE L).symm U).mp hU_dom
      simp only [ContinuousLinearEquiv.symm_symm, ← S_hilb.generator_domain, hgen_hilb] at h
      exact h
    rw [hgen_apply _ ⟨phaseToHilbCLE L U, heU_dom⟩ rfl]
    obtain ⟨hU3, hU1'⟩ := (mem_semigroupGeneratorA_domain_iff U).1 hU2
    let φ3 : HPerM L 3 := mkHPerM_of_mem U.1 hU3
    let ψ1 : HPerM L 1 := mkHPerM_of_mem U.2 hU1'
    rw [semigroupGeneratorA_apply ⟨U, hU2⟩ φ3 ψ1 rfl rfl]
    ext1
    · change (dxInvCLM L 1 ∘L dxInvCLM L 0)
        (dxZeroMeanCLM L 0 (hilbDomSnd ⟨phaseToHilbCLE L U, heU_dom⟩)) = dxInvCLM L 1 ψ1
      have hsnd : hilbDomSnd ⟨phaseToHilbCLE L U, heU_dom⟩ = ψ1 := by
        ext1; apply PeriodicSobolev.ext; rfl
      rw [hsnd, ContinuousLinearMap.comp_apply, dxInvCLM_dxZeroMeanCLM]
    · change dxZeroMeanCLM L 0 (hilbDomFst ⟨phaseToHilbCLE L U, heU_dom⟩) =
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 φ3))
      have hfst : hilbDomFst ⟨phaseToHilbCLE L U, heU_dom⟩ =
          dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 φ3) := by
        ext1; apply PeriodicSobolev.ext; exact hdx2_val U.1 φ3 rfl
      rw [hfst]

/-- **Repaired Lemma 2.1 (`\label{lemmaC0}`, lines 317–342)**:
the linear operator $A(\phi, \psi) = (\partial_x^{-1}\psi, \partial_x^3 \phi)$ on
$X = H^2_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ with domain
$D(A) = H^3_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$ is similar via a
continuous linear equivalence (`phaseToHilbCLE L`) to the generator of a $C_0$-semigroup of
contractions on the homogeneous Hilbert space `WithLp 2 (L2PerM L × L2PerM L)`, and generates a
uniformly bounded strongly continuous semigroup on $X$ (`semigroup_of_lemmaC0_norm_bound`).
For the counterexamples showing that literal contraction fails in the inhomogeneous
$H^2 \times L^2$ norm, see `Papers.«arxiv-2506.05547».ErrataSemigroup`. -/
theorem lemmaC0 (L : ℝ) [Fact (0 < L)] :
    ∃ (e : PhaseSpace L ≃L[ℝ] WithLp 2 (L2PerM L × L2PerM L))
      (S_hilb : ContractionSemigroup (WithLp 2 (L2PerM L × L2PerM L)))
      (S : StronglyContinuousSemigroup (PhaseSpace L)),
      S = S_hilb.toStronglyContinuousSemigroup.similar e.symm ∧
      S.generator = semigroupGeneratorA L :=
  ⟨phaseToHilbCLE L, hilbContractionSemigroup L, semigroup_of_lemmaC0 L, rfl,
    generator_semigroup_of_lemmaC0 L⟩

end LemmaC0


end Papers.arxiv_2506_05547

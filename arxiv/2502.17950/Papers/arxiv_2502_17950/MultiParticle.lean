module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Defs
public import Papers.arxiv_2502_17950.BarronSpace
public import Papers.arxiv_2502_17950.Coulomb3D

import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Multi-Particle Coulomb Interaction Operators in Momentum Space

This module formalizes the multi-center Coulomb potential identity `(1.2)` and Section 3
of Harry Yserentant, *The regularity of electronic wave functions in Barron
spaces* (`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699), transferring the three-dimensional
Coulomb Fourier and weighted $L^1$ bounds to the $N$-electron configuration space
`ConfSpace N = (ℝ³)^N`.

## Main declarations

* `Papers.arxiv_2502_17950.coulombPotential_eq_paper_form`: equivalence of
  `CoulombEigenfunction.coulombPotential` with the symmetric double-sum form `(1.2)`.
* `Papers.arxiv_2502_17950.particlePotMul`, `Papers.arxiv_2502_17950.particleKernelOp`:
  electron-wise multiplication `V_i` and momentum-space integral operator `K_i` from `(3.1)`.
* `Papers.arxiv_2502_17950.integrable_particlePotMul`,
  `Papers.arxiv_2502_17950.unitaryFourier_particlePotMul`,
  `Papers.arxiv_2502_17950.continuous_particleKernelOp`: Fourier representation `F (V_i u) =
  K_i (F u)` (Lemma 3.2, `(3.3)`) and continuity of `K_i f` for Schwartz `f`.
* `Papers.arxiv_2502_17950.memLp_particleKernelOp`,
  `Papers.arxiv_2502_17950.particleKernelOp_weightedL1_bound`,
  `Papers.arxiv_2502_17950.norm_toLp_particleKernelOp_le`: weighted $L^1$ estimate
  `‖K_i f‖_{1,s} ≤ κ(-s) ‖f‖_{1,0}` for `s < -1` (Lemma 3.1, `(3.2)`).
* `Papers.arxiv_2502_17950.shiftedParticlePotMul`, `Papers.arxiv_2502_17950.phaseShift`,
  `Papers.arxiv_2502_17950.phaseShiftSchwartz`,
  `Papers.arxiv_2502_17950.unitaryFourier_shiftedParticlePotMul`: nuclear shift potentials
  `V_{i,a}`, phase-shift operators `τ_i(a)`, and identity `(3.6)`.
* `Papers.arxiv_2502_17950.pairPotMul`, `Papers.arxiv_2502_17950.pairOrthoEquiv`,
  `Papers.arxiv_2502_17950.pairPotMul_eq_conj`,
  `Papers.arxiv_2502_17950.unitaryFourier_pairPotMul`: pairwise repulsion `V_{ij}`, orthogonal
  rotations `Q_{ij}` from `(3.9)`, conjugation identity, and Fourier representation `(3.10)`.
* `Papers.arxiv_2502_17950.multiCoulombKernelOp`, `Papers.arxiv_2502_17950.multiCoulombConst`,
  `Papers.arxiv_2502_17950.unitaryFourier_coulombPotential_mul`,
  `Papers.arxiv_2502_17950.multiCoulombKernelOp_weightedL1_bound`,
  `Papers.arxiv_2502_17950.norm_toLp_multiCoulombKernelOp_le`: total momentum-space interaction
  operator `\mathcal{K}` from `(3.11)`, identity `\mathcal{F}(Vu) = \mathcal{K}\mathcal{F}u`, and
  weighted $L^1$ estimate (Lemma 3.3, `(3.12)`–`(3.13)`).

## Source correspondence

* `paper.tex`:
  * Eq. `(1.2)`: `coulombPotential_eq_paper_form`.
  * Eq. `(3.1)`: `particlePotMul`, `particleKernelOp`.
  * Lemma 3.1, eq. `(3.2)`: `memLp_particleKernelOp`,
    `particleKernelOp_weightedL1_bound`, `norm_toLp_particleKernelOp_le`.
  * Lemma 3.2, eq. `(3.3)`: `integrable_particlePotMul`,
    `unitaryFourier_particlePotMul`, `continuous_particleKernelOp`.
  * Eqs. `(3.4)`–`(3.6)`: `shiftedParticlePotMul`, `phaseShift`, `phaseShiftSchwartz`,
    `norm_phaseShift`, `integrable_shiftedParticlePotMul`, `unitaryFourier_shiftedParticlePotMul`.
  * Eqs. `(3.7)`–`(3.10)`: `pairPotMul`, `pairOrthoEquiv`, `pairPotMul_eq_conj`,
    `integrable_pairPotMul`, `unitaryFourier_pairPotMul`.
  * Eq. `(3.11)`, Lemma 3.3, eqs. `(3.12)`–`(3.13)`: `multiCoulombKernelOp`,
    `multiCoulombConst`, `integrable_coulombPotential_mul_schwartz`,
    `unitaryFourier_coulombPotential_mul`, `continuous_multiCoulombKernelOp`,
    `memLp_multiCoulombKernelOp`, `multiCoulombKernelOp_weightedL1_bound`,
    `norm_toLp_multiCoulombKernelOp_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Multi-Center Coulomb Potential Identity -/

/-- The canonical multi-center Coulomb potential `CoulombEigenfunction.coulombPotential a Z`
coincides with the symmetric double-sum form
`-∑ i, ∑ ν, Z ν / ‖x i - a ν‖ + (1 / 2) * ∑ i, ∑ j, if i ≠ j then 1 / ‖x i - x j‖ else 0`. -/
theorem coulombPotential_eq_paper_form {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (x : ConfSpace N) :
    CoulombEigenfunction.coulombPotential a Z x =
      -∑ i : Fin N, ∑ ν : Fin K, Z ν / ‖x i - a ν‖ +
        (1 / 2 : ℝ) *
          ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (1 : ℝ) / ‖x i - x j‖ else 0 := by
  rw [CoulombEigenfunction.coulombPotential_def]
  congr 1
  · rw [Finset.sum_comm]
  · set f : Fin N → Fin N → ℝ := fun i j ↦ (1 : ℝ) / ‖x i - x j‖
    have hsplit : ∀ i j : Fin N, (if i ≠ j then f i j else 0) =
        (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h <;>
        simp [*, ne_of_lt, ne_of_gt, not_lt.mpr (le_of_lt _)]
    have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [f, norm_sub_rev]
    have hdouble : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then f i j else 0) =
        2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
      simp_rw [hsplit, Finset.sum_add_distrib, hswap]; ring
    linarith

/-! ### Electron-wise Operators `V_i` and `K_i` -/

/-- Multiplication by the single-electron Coulomb factor `‖x i‖⁻¹`. -/
def particlePotMul {N : ℕ} (i : Fin N) (u : ConfSpace N → ℂ) (x : ConfSpace N) : ℂ :=
  ((‖x i‖⁻¹ : ℝ) : ℂ) * u x

/-- Unfolding lemma for `particlePotMul`. -/
theorem particlePotMul_def {N : ℕ} (i : Fin N) (u : ConfSpace N → ℂ) (x : ConfSpace N) :
    particlePotMul i u x = ((‖x i‖⁻¹ : ℝ) : ℂ) * u x := by
  rw [particlePotMul]

/-- Momentum-space Coulomb kernel operator acting on the `i`-th electron frequency variable. -/
def particleKernelOp {N : ℕ} (i : Fin N) (f : ConfSpace N → ℂ) (ω : ConfSpace N) : ℂ :=
  coulombKernelOp (fun η : Vec3 ↦ f (CoulombEigenfunction.updateParticle ω i η)) (ω i)

/-- Unfolding lemma for `particleKernelOp`. -/
theorem particleKernelOp_def {N : ℕ} (i : Fin N) (f : ConfSpace N → ℂ) (ω : ConfSpace N) :
    particleKernelOp i f ω =
      coulombKernelOp (fun η : Vec3 ↦ f (CoulombEigenfunction.updateParticle ω i η)) (ω i) := by
  rw [particleKernelOp]

section ParticleSplitHelpers

private abbrev RestSpace {N : ℕ} (i : Fin N) : Type :=
  PiLp 2 (fun _ : {k : Fin N // k ≠ i} ↦ Vec3)

private def splitHomeomorph {N : ℕ} (i : Fin N) : ConfSpace N ≃ₜ Vec3 × RestSpace i :=
  (CoulombEigenfunction.splitParticleEquiv i).toHomeomorph.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ Vec3 (RestSpace i)).toHomeomorph

private lemma splitHomeomorph_symm_apply_self {N : ℕ} (i : Fin N) (p : Vec3 × RestSpace i) :
    (splitHomeomorph i).symm p i = p.1 :=
  CoulombEigenfunction.splitParticleEquiv_symm_apply_self i (WithLp.toLp 2 p)

private lemma updateParticle_eq_splitHomeomorph_symm {N : ℕ} (i : Fin N)
    (ω : ConfSpace N) (η : Vec3) :
    CoulombEigenfunction.updateParticle ω i η =
      (splitHomeomorph i).symm (η, (splitHomeomorph i ω).2) := by
  ext k a; change _ = (CoulombEigenfunction.splitParticleEquiv i).symm (WithLp.toLp 2 _) k a
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, splitHomeomorph]

private lemma updateParticle_splitHomeomorph_symm {N : ℕ} (i : Fin N)
    (p : Vec3 × RestSpace i) (η : Vec3) :
    CoulombEigenfunction.updateParticle ((splitHomeomorph i).symm p) i η =
      (splitHomeomorph i).symm (η, p.2) := by
  rw [updateParticle_eq_splitHomeomorph_symm, Homeomorph.apply_symm_apply]

private lemma measurePreserving_splitHomeomorph_symm {N : ℕ} (i : Fin N) :
    MeasurePreserving (splitHomeomorph i).symm (volume.prod volume) volume :=
  (CoulombEigenfunction.splitParticleEquiv i).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := Vec3) (V := RestSpace i))

private lemma finrank_confSpace_eq_add {N : ℕ} (i : Fin N) :
    Module.finrank ℝ (ConfSpace N) = Module.finrank ℝ Vec3 + Module.finrank ℝ (RestSpace i) := by
  let e : ConfSpace N ≃ₗ[ℝ] Vec3 × RestSpace i :=
    (CoulombEigenfunction.splitParticleEquiv i).toLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Vec3 × RestSpace i))
  rw [e.finrank_eq, Module.finrank_prod]

private lemma inner_splitHomeomorph {N : ℕ} (i : Fin N) (ω x : ConfSpace N) :
    ⟪ω, x⟫_ℝ = ⟪(splitHomeomorph i ω).1, (splitHomeomorph i x).1⟫_ℝ +
      ⟪(splitHomeomorph i ω).2, (splitHomeomorph i x).2⟫_ℝ := by
  rw [← (CoulombEigenfunction.splitParticleEquiv i).inner_map_map ω x, WithLp.prod_inner_apply]
  rfl

private lemma norm_snd_le_norm_splitHomeomorph_symm {N : ℕ} (i : Fin N)
    (p : Vec3 × RestSpace i) : ‖p.2‖ ≤ ‖(splitHomeomorph i).symm p‖ := by
  change ‖p.2‖ ≤ ‖(CoulombEigenfunction.splitParticleEquiv i).symm (WithLp.toLp 2 p)‖
  rw [(CoulombEigenfunction.splitParticleEquiv i).symm.norm_map]
  have hsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg (WithLp.toLp 2 p)]

private def singleParticleCLM {N : ℕ} (i : Fin N) : Vec3 →L[ℝ] ConfSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ CoulombEigenfunction.updateParticle 0 i v
      map_add' := fun _ _ ↦ by ext k a; by_cases h : k = i <;> simp [h]
      map_smul' := fun _ _ ↦ by ext k a; by_cases h : k = i <;> simp [h] }

private lemma isometry_updateParticle {N : ℕ} (i : Fin N) (ω : ConfSpace N) :
    Isometry (fun η : Vec3 ↦ CoulombEigenfunction.updateParticle ω i η) := by
  refine Isometry.of_dist_eq fun η₁ η₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖CoulombEigenfunction.updateParticle ω i η₁ -
        CoulombEigenfunction.updateParticle ω i η₂‖ ^ 2 = ‖η₁ - η₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (η₁ - η₂), norm_nonneg
    (CoulombEigenfunction.updateParticle ω i η₁ - CoulombEigenfunction.updateParticle ω i η₂)]

private def sliceSchwartz {N : ℕ} (i : Fin N) (ω : ConfSpace N)
    (f : 𝓢(ConfSpace N, ℂ)) : 𝓢(Vec3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun η : Vec3 ↦ CoulombEigenfunction.updateParticle ω i η)
    (by
      have hfn : (fun η : Vec3 ↦ CoulombEigenfunction.updateParticle ω i η) =
          (fun _ : Vec3 ↦ CoulombEigenfunction.updateParticle ω i 0) +
            (singleParticleCLM i : Vec3 → ConfSpace N) := by
        funext η; ext k a; change _ = _ + CoulombEigenfunction.updateParticle 0 i η k a
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [hfn]
      exact (Function.HasTemperateGrowth.const _).add (singleParticleCLM i).hasTemperateGrowth)
    (isometry_updateParticle i ω).antilipschitzWith f

private def shiftSchwartz {N : ℕ} (s : ConfSpace N) (u : 𝓢(ConfSpace N, ℂ)) :
    𝓢(ConfSpace N, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : ConfSpace N ↦ x + s)
    (show Function.HasTemperateGrowth (fun x : ConfSpace N ↦ x + s) from
      (ContinuousLinearMap.id ℝ (ConfSpace N)).hasTemperateGrowth.add (.const s))
    (isometry_add_right s).antilipschitzWith u

private lemma shiftSchwartz_apply {N : ℕ} (s : ConfSpace N) (u : 𝓢(ConfSpace N, ℂ))
    (x : ConfSpace N) : shiftSchwartz s u x = u (x + s) :=
  rfl

private lemma one_add_pow_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (1 + r) ^ k ≤ 2 ^ k * (1 + r ^ k) := by
  by_cases h1 : r ≤ 1
  · have hle : (1 + r) ^ k ≤ 2 ^ k := by gcongr; linarith
    nlinarith [pow_nonneg hr k, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  · push Not at h1
    have hle : (1 + r) ^ k ≤ (2 * r) ^ k := by gcongr; linarith
    rw [mul_pow] at hle; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]

private lemma unitaryFourier_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : ℂ) (f : E → ℂ) (ω : E) :
    unitaryFourier (fun x : E ↦ c * f x) ω = c * unitaryFourier f ω := by
  rw [unitaryFourier_eq_integral, unitaryFourier_eq_integral, ← mul_assoc, mul_comm c, mul_assoc]
  congr 1; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma unitaryFourier_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) (ω : E) :
    unitaryFourier (fun x : E ↦ f x + g x) ω = unitaryFourier f ω + unitaryFourier g ω := by
  have hmul : ∀ {h : E → ℂ}, Integrable h volume →
      Integrable (fun x : E ↦ Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * h x) volume :=
    fun {h} hh ↦ hh.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp, show (-Complex.I * (⟪ω, x⟫ : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul])
  rw [unitaryFourier_eq_integral, unitaryFourier_eq_integral, unitaryFourier_eq_integral,
    ← mul_add, ← integral_add (hmul hf) (hmul hg)]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma unitaryFourier_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (ω : E) : unitaryFourier (fun x : E ↦ -f x) ω = -unitaryFourier f ω := by
  simpa using unitaryFourier_const_mul (-1 : ℂ) f ω

private lemma unitaryFourier_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : E) : unitaryFourier (fun _ : E ↦ (0 : ℂ)) ω = 0 := by
  rw [unitaryFourier_eq_integral]; simp

private lemma unitaryFourier_finsetSum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ a ∈ s, Integrable (f a) volume) (ω : E) :
    unitaryFourier (fun x : E ↦ ∑ a ∈ s, f a x) ω = ∑ a ∈ s, unitaryFourier (f a) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitaryFourier_zero]
  | @insert a s has ih =>
    have hs : ∀ b ∈ s, Integrable (f b) volume := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hrew : (fun x : E ↦ ∑ b ∈ insert a s, f b x) = fun x : E ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert has
    rw [hrew, unitaryFourier_add (hf a (Finset.mem_insert_self a s)) (integrable_finsetSum s hs),
      ih hs, Finset.sum_insert has]

end ParticleSplitHelpers

/-! ### Fourier Representation of `V_i u` and Continuity of `K_i f` -/

/-- For every electron index `i` and Schwartz function `u : 𝓢(ConfSpace N, ℂ)`,
`particlePotMul i u` is integrable on `ConfSpace N`. -/
theorem integrable_particlePotMul {N : ℕ} (i : Fin N) (u : 𝓢(ConfSpace N, ℂ)) :
    Integrable (particlePotMul i u) volume := by
  let φ := splitHomeomorph i
  have hmp : MeasurePreserving φ.symm (volume.prod volume) volume :=
    measurePreserving_splitHomeomorph_symm i
  rw [← hmp.integrable_comp_emb φ.symm.measurableEmbedding]
  let g : Vec3 × RestSpace i → ℂ := fun p ↦ ((‖p.1‖⁻¹ : ℝ) : ℂ) * u (φ.symm p)
  have hEq : (particlePotMul i u) ∘ φ.symm = g := funext fun p ↦ by
    simp [Function.comp_apply, particlePotMul_def, g, φ, splitHomeomorph_symm_apply_self]
  rw [hEq]
  have hmeas : AEStronglyMeasurable g (volume.prod volume) :=
    ((Complex.continuous_ofReal.measurable.comp
      ((continuous_norm.measurable.comp measurable_fst).inv)).mul
      (u.continuous.comp φ.symm.continuous).measurable).aestronglyMeasurable
  let S : Set (Vec3 × RestSpace i) := ball (0 : Vec3) 1 ×ˢ (univ : Set (RestSpace i))
  rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
  refine ⟨?_, ?_⟩
  · set k : ℕ := Module.finrank ℝ (RestSpace i) + 1
    let C : ℝ := (2 : ℝ) ^ k * (SchwartzMap.seminorm ℝ 0 0 u + SchwartzMap.seminorm ℝ k 0 u)
    have hbound : ∀ p : Vec3 × RestSpace i, ‖u (φ.symm p)‖ ≤ C * (1 + ‖p.2‖) ^ (-(k : ℝ)) := by
      intro p
      have hu0 : ‖u (φ.symm p)‖ ≤ SchwartzMap.seminorm ℝ 0 0 u :=
        SchwartzMap.norm_le_seminorm ℝ u (φ.symm p)
      have huk : ‖p.2‖ ^ k * ‖u (φ.symm p)‖ ≤ SchwartzMap.seminorm ℝ k 0 u :=
        le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le_norm_splitHomeomorph_symm i p) k)
          (norm_nonneg _)) (by simpa [norm_iteratedFDeriv_zero] using
            SchwartzMap.le_seminorm ℝ k 0 u (φ.symm p))
      have hmul : (1 + ‖p.2‖) ^ k * ‖u (φ.symm p)‖ ≤ C := calc
        (1 + ‖p.2‖) ^ k * ‖u (φ.symm p)‖
            ≤ (2 ^ k * (1 + ‖p.2‖ ^ k)) * ‖u (φ.symm p)‖ := by
              gcongr; exact one_add_pow_le (norm_nonneg p.2) k
        _ = 2 ^ k * (‖u (φ.symm p)‖ + ‖p.2‖ ^ k * ‖u (φ.symm p)‖) := by ring
        _ ≤ C := by dsimp only [C]; gcongr
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hball : Integrable (fun x₁ : Vec3 ↦ ‖x₁‖ ^ (-1 : ℝ)) (volume.restrict (ball 0 1)) :=
      TauCeti.integrableOn_norm_rpow_ball (E := Vec3) (mu := volume)
        (by rw [finrank_vec3]; norm_num)
    have hrest : Integrable (fun x₂ : RestSpace i ↦ (1 + ‖x₂‖) ^ (-(k : ℝ))) volume :=
      integrable_one_add_norm (E := RestSpace i) (r := (k : ℝ))
        (by dsimp only [k]; push_cast; linarith)
    have hres : (volume.prod volume).restrict S =
        (volume.restrict (ball (0 : Vec3) 1)).prod (volume : Measure (RestSpace i)) := by
      dsimp only [S]; rw [Measure.restrict_prod_eq_prod_univ]
    rw [IntegrableOn, hres]
    refine ((hball.mul_prod hrest).const_mul C).mono' (hres ▸ hmeas.restrict)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p.1)),
      ← Real.rpow_neg_one ‖p.1‖]
    calc ‖p.1‖ ^ (-1 : ℝ) * ‖u (φ.symm p)‖
        ≤ ‖p.1‖ ^ (-1 : ℝ) * (C * (1 + ‖p.2‖) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbound p) (Real.rpow_nonneg (norm_nonneg p.1) _)
      _ = C * (‖p.1‖ ^ (-1 : ℝ) * (1 + ‖p.2‖) ^ (-(k : ℝ))) := by ring
  · have hu_prod : Integrable (fun p : Vec3 × RestSpace i ↦ ‖u (φ.symm p)‖) (volume.prod volume) :=
      (hmp.integrable_comp_emb φ.symm.measurableEmbedding).mpr (u.integrable (μ := volume)).norm
    refine hu_prod.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ).compl] with p hp
    have hp1 : 1 ≤ ‖p.1‖ := by
      have hnot : p.1 ∉ ball (0 : Vec3) 1 := fun h ↦ hp ⟨h, trivial⟩
      simpa [Metric.mem_ball, dist_zero_right] using hnot
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p.1))]
    calc ‖p.1‖⁻¹ * ‖u (φ.symm p)‖ ≤ 1 * ‖u (φ.symm p)‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp1) (norm_nonneg _)
      _ = ‖u (φ.symm p)‖ := one_mul _

/-- For every electron index `i` and Schwartz function `u : 𝓢(ConfSpace N, ℂ)`, the unitary
Fourier transform of `particlePotMul i u` equals `particleKernelOp i (unitaryFourier u)`. -/
theorem unitaryFourier_particlePotMul {N : ℕ} (i : Fin N) (u : 𝓢(ConfSpace N, ℂ))
    (ω : ConfSpace N) :
    unitaryFourier (particlePotMul i u) ω = particleKernelOp i (unitaryFourier u) ω := by
  let φ := splitHomeomorph i
  have hmp : MeasurePreserving φ.symm (volume.prod volume) volume :=
    measurePreserving_splitHomeomorph_symm i
  let w : 𝓢(Vec3, ℂ) :=
    unitaryFourierInvSchwartzCLM Vec3
      (sliceSchwartz i ω (unitaryFourierSchwartzCLM (ConfSpace N) u))
  have huf_w : ∀ η : Vec3, unitaryFourier w η =
      unitaryFourier u (CoulombEigenfunction.updateParticle ω i η) := fun η ↦ by
    rw [← unitaryFourierSchwartzCLM_apply]; simp [w, sliceSchwartz]
  let ω₁ : Vec3 := (φ ω).1
  let ω₂ : RestSpace i := (φ ω).2
  have hω₁ : ω₁ = ω i := CoulombEigenfunction.splitParticleEquiv_apply_fst i ω
  let c₁ : ℂ := (((2 * π) ^ (-((Module.finrank ℝ Vec3 : ℝ) / 2)) : ℝ) : ℂ)
  let c₂ : ℂ := (((2 * π) ^ (-((Module.finrank ℝ (RestSpace i) : ℝ) / 2)) : ℝ) : ℂ)
  let cN : ℂ := (((2 * π) ^ (-((Module.finrank ℝ (ConfSpace N) : ℝ) / 2)) : ℝ) : ℂ)
  have hcN : cN = c₁ * c₂ := by
    dsimp only [cN, c₁, c₂]; norm_cast
    rw [finrank_confSpace_eq_add i, Nat.cast_add, ← Real.rpow_add two_pi_pos]; congr 1; ring
  have hv_int : Integrable (fun p : Vec3 × RestSpace i ↦ u (φ.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb φ.symm.measurableEmbedding).mpr (u.integrable (μ := volume))
  let G : Vec3 × RestSpace i → ℂ :=
    fun p ↦ Complex.exp (-Complex.I * (⟪ω₂, p.2⟫_ℝ : ℂ)) * u (φ.symm p)
  have hG_int : Integrable G (volume.prod volume) :=
    hv_int.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_snd)))).aestronglyMeasurable.mul
        hv_int.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        dsimp only [G]; rw [norm_mul, Complex.norm_exp,
          show (-Complex.I * (⟪ω₂, p.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul])
  let h₁ : Vec3 → ℂ := fun x₁ ↦ c₂ * ∫ x₂ : RestSpace i, G (x₁, x₂)
  have hh₁_int : Integrable h₁ volume := (hG_int.integral_prod_left).const_mul c₂
  have huf_h₁ : ∀ η : Vec3, unitaryFourier h₁ η = unitaryFourier w η := fun η ↦ by
    rw [huf_w η, unitaryFourier_eq_integral, unitaryFourier_eq_integral]
    let H : Vec3 × RestSpace i → ℂ := fun p ↦ Complex.exp (-Complex.I * (⟪η, p.1⟫_ℝ : ℂ)) * G p
    have hH_int : Integrable H (volume.prod volume) :=
      hG_int.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_fst)))).aestronglyMeasurable.mul
          hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          dsimp only [H]; rw [norm_mul, Complex.norm_exp,
            show (-Complex.I * (⟪η, p.1⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul])
    have hstep1 : ∫ x₁ : Vec3, Complex.exp (-Complex.I * (⟪η, x₁⟫_ℝ : ℂ)) * h₁ x₁ =
        c₂ * ∫ p : Vec3 × RestSpace i, H p ∂(volume.prod volume) := by
      rw [integral_prod H hH_int, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
      dsimp only [h₁, H]; rw [← mul_assoc, mul_comm _ c₂, mul_assoc, integral_const_mul]
    have hstep2 : ∫ x : ConfSpace N,
          Complex.exp (-Complex.I * (⟪CoulombEigenfunction.updateParticle ω i η, x⟫_ℝ : ℂ)) * u x =
        ∫ p : Vec3 × RestSpace i, H p ∂(volume.prod volume) := by
      rw [← hmp.integral_comp φ.symm.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply, H, G]
      have hupd : φ (CoulombEigenfunction.updateParticle ω i η) = (η, ω₂) := by
        rw [updateParticle_eq_splitHomeomorph_symm]; exact φ.apply_symm_apply (η, ω₂)
      have hinn : ⟪CoulombEigenfunction.updateParticle ω i η, φ.symm p⟫_ℝ =
          ⟪η, p.1⟫_ℝ + ⟪ω₂, p.2⟫_ℝ := by
        rw [inner_splitHomeomorph i, show splitHomeomorph i = φ from rfl, hupd,
          φ.apply_symm_apply p]
      rw [hinn, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
    change c₁ * _ = cN * _; rw [hstep1, hstep2, hcN, mul_assoc]
  have hae : h₁ =ᵐ[volume] (w : Vec3 → ℂ) := by
    have hneg_int : Integrable (fun x₁ : Vec3 ↦ -(w x₁)) volume :=
      (w.integrable (μ := volume)).neg
    have hsub0 := ae_eq_zero_of_unitaryFourierInv_eq_zero
      (hh₁_int.sub (w.integrable (μ := volume))) fun x ↦ by
        rw [unitaryFourierInv_eq_unitaryFourier_neg,
          show (h₁ - (w : Vec3 → ℂ)) = fun x₁ : Vec3 ↦ h₁ x₁ + -(w x₁) by
            ext; simp [sub_eq_add_neg],
          unitaryFourier_add hh₁_int hneg_int, unitaryFourier_neg, huf_h₁ (-x), add_neg_cancel]
    exact hsub0.mono fun _ hx ↦ sub_eq_zero.mp hx
  have hpot_int : Integrable (fun p : Vec3 × RestSpace i ↦
      Complex.exp (-Complex.I * (⟪ω₁, p.1⟫_ℝ : ℂ)) * ((coulomb3D p.1 : ℂ) * G p))
      (volume.prod volume) := by
    have hbase := (hmp.integrable_comp_emb φ.symm.measurableEmbedding).mpr
      (integrable_particlePotMul i u)
    have hm1 : AEStronglyMeasurable
        (fun p : Vec3 × RestSpace i ↦ Complex.exp (-Complex.I * (⟪ω₁, p.1⟫_ℝ : ℂ)))
        (volume.prod volume) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_fst)))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : Vec3 × RestSpace i ↦ (coulomb3D p.1 : ℂ))
        (volume.prod volume) := by
      rw [show (fun p : Vec3 × RestSpace i ↦ (coulomb3D p.1 : ℂ)) = fun p ↦ ((‖p.1‖⁻¹ : ℝ) : ℂ) by
        ext p; rw [coulomb3D_def]]
      exact (Complex.continuous_ofReal.measurable.comp
        ((continuous_norm.measurable.comp measurable_fst).inv)).aestronglyMeasurable
    refine hbase.norm.mono' (hm1.mul (hm2.mul hG_int.aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, G]
    rw [particlePotMul_def, coulomb3D_def, splitHomeomorph_symm_apply_self, norm_mul, norm_mul,
      norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      show (-Complex.I * (⟪ω₁, p.1⟫_ℝ : ℂ)).re = 0 by simp,
      show (-Complex.I * (⟪ω₂, p.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul, one_mul]
  have huf_eq : unitaryFourier (particlePotMul i u) ω =
      unitaryFourier (fun x₁ : Vec3 ↦ (coulomb3D x₁ : ℂ) * h₁ x₁) ω₁ := by
    rw [unitaryFourier_eq_integral, unitaryFourier_eq_integral]
    change cN * _ = c₁ * _
    have hcomp : ∫ x : ConfSpace N,
          Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * particlePotMul i u x =
        ∫ p : Vec3 × RestSpace i,
          Complex.exp (-Complex.I * (⟪ω₁, p.1⟫_ℝ : ℂ)) * ((coulomb3D p.1 : ℂ) * G p)
            ∂(volume.prod volume) := by
      rw [← hmp.integral_comp φ.symm.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply, G]
      have hinn : ⟪ω, φ.symm p⟫_ℝ = ⟪ω₁, p.1⟫_ℝ + ⟪ω₂, p.2⟫_ℝ := by
        rw [inner_splitHomeomorph i, show splitHomeomorph i = φ from rfl, φ.apply_symm_apply p]
      rw [hinn, Complex.ofReal_add, mul_add, Complex.exp_add, particlePotMul_def, coulomb3D_def,
        splitHomeomorph_symm_apply_self]; ring
    rw [hcomp, integral_prod _ hpot_int, hcN, mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
    dsimp only [h₁]; rw [integral_const_mul, integral_const_mul]
    rw [← mul_assoc, ← mul_assoc, mul_comm c₂]
    ring
  have hae_mul : (fun x₁ : Vec3 ↦ (coulomb3D x₁ : ℂ) * h₁ x₁) =ᵐ[volume]
      (fun x₁ : Vec3 ↦ (coulomb3D x₁ : ℂ) * w x₁) :=
    hae.mono fun x₁ hx₁ ↦ by dsimp only; rw [hx₁]
  rw [huf_eq, unitaryFourier_congr_ae hae_mul ω₁, unitaryFourier_coulomb3D_mul w ω₁, hω₁,
    particleKernelOp_def]
  congr 1; exact funext huf_w

/-- For every electron index `i` and Schwartz function `f : 𝓢(ConfSpace N, ℂ)`,
`particleKernelOp i f` is continuous on `ConfSpace N`. -/
theorem continuous_particleKernelOp {N : ℕ} (i : Fin N) (f : 𝓢(ConfSpace N, ℂ)) :
    Continuous (particleKernelOp i f) := by
  let u : 𝓢(ConfSpace N, ℂ) := unitaryFourierInvSchwartzCLM (ConfSpace N) f
  have huf : unitaryFourier u = (f : ConfSpace N → ℂ) := funext fun ω ↦ by
    rw [← unitaryFourierSchwartzCLM_apply]; simp [u]
  rw [show particleKernelOp i f = unitaryFourier (particlePotMul i u) from
    funext fun ω ↦ by rw [unitaryFourier_particlePotMul i u ω, huf]]
  exact continuous_unitaryFourier (integrable_particlePotMul i u)

/-! ### Weighted `L¹` Estimate for `K_i` -/

private lemma lintegral_weight_mul_enorm_particleKernelOp_le {N : ℕ} (i : Fin N)
    {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    ∫⁻ ω : ConfSpace N,
        ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f ω‖ₑ ≤
      ENNReal.ofReal (kappa (-s)) * ∫⁻ ω : ConfSpace N, ‖f ω‖ₑ := by
  let φ := splitHomeomorph i
  have hmp : MeasurePreserving φ.symm (volume.prod volume) volume :=
    measurePreserving_splitHomeomorph_symm i
  have hϑ : 1 < -s := by linarith
  have hmeas_lhs : AEMeasurable (fun p : Vec3 × RestSpace i ↦
      ENNReal.ofReal ((1 + ‖p.1‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f (φ.symm p)‖ₑ)
      (volume.prod volume) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_const.add
      ((continuous_norm.comp continuous_fst).measurable.pow_const 2)).pow_const _)).mul
      ((continuous_particleKernelOp i f).comp φ.symm.continuous).measurable.eNorm).aemeasurable
  have hmeas_rhs : AEMeasurable (fun p : Vec3 × RestSpace i ↦ ‖f (φ.symm p)‖ₑ)
      (volume.prod volume) :=
    (f.continuous.comp φ.symm.continuous).measurable.eNorm.aemeasurable
  calc ∫⁻ ω : ConfSpace N,
          ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f ω‖ₑ
      ≤ ∫⁻ ω : ConfSpace N,
          ENNReal.ofReal ((1 + ‖ω i‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f ω‖ₑ := by
        refine lintegral_mono fun ω ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_)
          zero_le
        have hnorm : ‖ω i‖ ≤ ‖ω‖ := PiLp.norm_apply_le ω i
        have hsq : 1 + ‖ω i‖ ^ 2 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith [norm_nonneg (ω i), norm_nonneg ω]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    _ = ∫⁻ p : Vec3 × RestSpace i,
          ENNReal.ofReal ((1 + ‖p.1‖ ^ 2) ^ (s / 2)) *
            ‖particleKernelOp i f (φ.symm p)‖ₑ ∂(volume.prod volume) := by
        rw [← hmp.lintegral_comp_emb φ.symm.measurableEmbedding]
        exact lintegral_congr fun p ↦ by
          dsimp only [Function.comp_apply]; rw [splitHomeomorph_symm_apply_self]
    _ = ∫⁻ ω₂ : RestSpace i, ∫⁻ ω₁ : Vec3,
          ENNReal.ofReal ((1 + ‖ω₁‖ ^ 2) ^ (-(-s) / 2)) *
            ‖coulombKernelOp (fun η : Vec3 ↦ f (φ.symm (η, ω₂))) ω₁‖ₑ := by
        rw [lintegral_prod_symm _ hmeas_lhs]
        refine lintegral_congr fun ω₂ ↦ lintegral_congr fun ω₁ ↦ ?_
        have hfn : (fun η : Vec3 ↦ f (CoulombEigenfunction.updateParticle (φ.symm (ω₁, ω₂)) i η)) =
            fun η : Vec3 ↦ f (φ.symm (η, ω₂)) :=
          funext fun η ↦ by rw [updateParticle_splitHomeomorph_symm]
        rw [neg_neg, particleKernelOp_def, splitHomeomorph_symm_apply_self, hfn]
    _ ≤ ∫⁻ ω₂ : RestSpace i,
          ENNReal.ofReal (kappa (-s)) * ∫⁻ η : Vec3, ‖f (φ.symm (η, ω₂))‖ₑ :=
        lintegral_mono fun ω₂ ↦ lintegral_weight_mul_enorm_coulombKernelOp_le hϑ
          (f.continuous.comp (φ.symm.continuous.comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    _ = ENNReal.ofReal (kappa (-s)) *
          ∫⁻ ω₂ : RestSpace i, ∫⁻ η : Vec3, ‖f (φ.symm (η, ω₂))‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (kappa (-s)) * ∫⁻ ω : ConfSpace N, ‖f ω‖ₑ := by
        rw [← lintegral_prod_symm _ hmeas_rhs,
          ← hmp.lintegral_comp_emb φ.symm.measurableEmbedding]

/-- For every electron index `i`, smoothness index `s < -1`, and Schwartz function
`f : 𝓢(ConfSpace N, ℂ)`, `particleKernelOp i f` belongs to `L¹(barronMeasure (ConfSpace N) s)`. -/
theorem memLp_particleKernelOp {N : ℕ} (i : Fin N) {s : ℝ} (hs : s < -1)
    (f : 𝓢(ConfSpace N, ℂ)) :
    MemLp (particleKernelOp i f) 1 (barronMeasure (ConfSpace N) s) := by
  rw [memLp_one_barronMeasure_iff]
  refine ⟨(continuous_particleKernelOp i f).aestronglyMeasurable,
    ((continuous_barronWeight s).mul (continuous_particleKernelOp i f).norm).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ ω : ConfSpace N, ‖barronWeight s ω * ‖particleKernelOp i f ω‖‖ₑ =
      ∫⁻ ω : ConfSpace N,
        ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f ω‖ₑ :=
    lintegral_congr fun ω ↦ by
      rw [barronWeight_def, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_mul (by positivity), ofReal_norm]
  rw [heq]
  exact lt_of_le_of_lt (lintegral_weight_mul_enorm_particleKernelOp_le i hs f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.integrable (μ := volume)).2)

/-- Weighted `L¹` bound for the single-electron kernel operator `particleKernelOp i`:
for `s < -1` and every Schwartz function `f : 𝓢(ConfSpace N, ℂ)`,
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp i f ω‖ ≤ kappa (-s) * ∫ ω, ‖f ω‖`. -/
theorem particleKernelOp_weightedL1_bound {N : ℕ} (i : Fin N) {s : ℝ} (hs : s < -1)
    (f : 𝓢(ConfSpace N, ℂ)) :
    ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp i f ω‖ ≤
      kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ := by
  have hϑ : 1 < -s := by linarith
  have hint : Integrable (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp i f ω‖) volume :=
    (memLp_one_barronMeasure_iff.mp (memLp_particleKernelOp i hs f)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])
  have hrhs_nn : 0 ≤ kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ :=
    mul_nonneg (kappa_pos hϑ).le (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_mul (kappa_pos hϑ).le,
    ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := volume)).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  calc ∫⁻ ω : ConfSpace N,
          ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp i f ω‖)
      = ∫⁻ ω : ConfSpace N,
          ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (s / 2)) * ‖particleKernelOp i f ω‖ₑ :=
        lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    _ ≤ ENNReal.ofReal (kappa (-s)) * ∫⁻ ω : ConfSpace N, ‖f ω‖ₑ :=
        lintegral_weight_mul_enorm_particleKernelOp_le i hs f
    _ = ENNReal.ofReal (kappa (-s)) * ∫⁻ ω : ConfSpace N, ENNReal.ofReal ‖f ω‖ := by
        congr 1; exact lintegral_congr fun ω ↦ (ofReal_norm (f ω)).symm

/-- Bundled `WeightedL1` norm estimate for `particleKernelOp i` on Schwartz functions. -/
theorem norm_toLp_particleKernelOp_le {N : ℕ} (i : Fin N) {s : ℝ} (hs : s < -1)
    (f : 𝓢(ConfSpace N, ℂ)) :
    ‖(memLp_particleKernelOp i hs f).toLp (particleKernelOp i f)‖ ≤
      kappa (-s) * ‖schwartzToWeightedL1 (ConfSpace N) 0 f‖ := by
  rw [weightedL1_norm_eq_integral_raw, norm_schwartzToWeightedL1]
  have hlhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖((memLp_particleKernelOp i hs f).toLp (particleKernelOp i f) : ConfSpace N → ℂ) ω‖ =
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp i f ω‖ :=
    integral_congr_ae ((ae_barronMeasure_iff.mp (memLp_particleKernelOp i hs f).coeFn_toLp).mono
      fun _ hω ↦ by dsimp only; rw [hω])
  have hrhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖f ω‖ =
      ∫ ω : ConfSpace N, ‖f ω‖ := by simp
  rw [hlhs, hrhs]
  exact particleKernelOp_weightedL1_bound i hs f

/-! ### Nuclear Shift Operators `\tau_i(a)` -/

/-- Multiplication by the shifted nuclear Coulomb potential `‖x i - a‖⁻¹`. -/
def shiftedParticlePotMul {N : ℕ} (i : Fin N) (a : Vec3) (u : ConfSpace N → ℂ)
    (x : ConfSpace N) : ℂ :=
  ((‖x i - a‖⁻¹ : ℝ) : ℂ) * u x

/-- Unfolding lemma for `shiftedParticlePotMul`. -/
theorem shiftedParticlePotMul_def {N : ℕ} (i : Fin N) (a : Vec3) (u : ConfSpace N → ℂ)
    (x : ConfSpace N) :
    shiftedParticlePotMul i a u x = ((‖x i - a‖⁻¹ : ℝ) : ℂ) * u x := by
  rw [shiftedParticlePotMul]

/-- Frequency-space phase modulation operator `τ_i(a) f ω = exp (-I * ⟪ω i, a⟫) * f ω`. -/
def phaseShift {N : ℕ} (i : Fin N) (a : Vec3) (f : ConfSpace N → ℂ) (ω : ConfSpace N) : ℂ :=
  Complex.exp (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ)) * f ω

/-- Unfolding lemma for `phaseShift`. -/
theorem phaseShift_def {N : ℕ} (i : Fin N) (a : Vec3) (f : ConfSpace N → ℂ)
    (ω : ConfSpace N) :
    phaseShift i a f ω = Complex.exp (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ)) * f ω := by
  rw [phaseShift]

private lemma iteratedDeriv_cexp_neg_I_mul_real (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ (-Complex.I) ^ n * Complex.exp (-Complex.I * (t : ℂ)) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        ((-Complex.I) * Complex.exp (-Complex.I * (t : ℂ))) t := by simpa [mul_comm] using hlin.cexp
    rw [(h1.const_mul ((-Complex.I) ^ n)).deriv, pow_succ]; ring

private lemma hasTemperateGrowth_phaseFactor {N : ℕ} (i : Fin N) (a : Vec3) :
    Function.HasTemperateGrowth
      (fun ω : ConfSpace N ↦ Complex.exp (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ))) := by
  have hg : Function.HasTemperateGrowth (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))) :=
    ⟨(Complex.contDiff_exp.restrict_scalars (𝕜' := ℂ) ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff), fun n ↦ ⟨0, 1, fun t ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_neg_I_mul_real,
          norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_exp,
          show (-Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero, pow_zero, mul_one]⟩⟩
  let L : ConfSpace N →L[ℝ] ℝ :=
    (innerSL ℝ a).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ Vec3) i)
  rw [show (fun ω : ConfSpace N ↦ Complex.exp (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ))) =
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))) ∘ L by
    ext ω; simp [Function.comp_apply, L, real_inner_comm]]
  exact hg.comp L.hasTemperateGrowth

/-- The phase-shift operator `τ_i(a)` as a continuous linear map on `𝓢(ConfSpace N, ℂ)`. -/
def phaseShiftSchwartz {N : ℕ} (i : Fin N) (a : Vec3) :
    𝓢(ConfSpace N, ℂ) →L[ℂ] 𝓢(ConfSpace N, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun ω : ConfSpace N ↦ Complex.exp (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ)))

/-- Pointwise evaluation of `phaseShiftSchwartz`. -/
@[simp]
theorem phaseShiftSchwartz_apply {N : ℕ} (i : Fin N) (a : Vec3)
    (f : 𝓢(ConfSpace N, ℂ)) (ω : ConfSpace N) :
    phaseShiftSchwartz i a f ω = phaseShift i a f ω := by
  rw [phaseShiftSchwartz, phaseShift_def]
  simpa [smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseFactor i a) f ω

/-- The phase-shift operator `phaseShift i a` preserves pointwise norms. -/
theorem norm_phaseShift {N : ℕ} (i : Fin N) (a : Vec3) (f : ConfSpace N → ℂ)
    (ω : ConfSpace N) :
    ‖phaseShift i a f ω‖ = ‖f ω‖ := by
  rw [phaseShift_def, norm_mul, Complex.norm_exp,
    show (-Complex.I * (⟪ω i, a⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

private lemma inner_updateParticle_zero {N : ℕ} (i : Fin N) (a : Vec3) (ω : ConfSpace N) :
    ⟪ω, CoulombEigenfunction.updateParticle 0 i a⟫_ℝ = ⟪ω i, a⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [real_inner_comm]
  · intro k _ hki; simp [hki]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For every electron index `i`, nuclear position `a`, and Schwartz function
`u : 𝓢(ConfSpace N, ℂ)`, `shiftedParticlePotMul i a u` is integrable on `ConfSpace N`. -/
theorem integrable_shiftedParticlePotMul {N : ℕ} (i : Fin N) (a : Vec3)
    (u : 𝓢(ConfSpace N, ℂ)) :
    Integrable (shiftedParticlePotMul i a u) volume := by
  let s : ConfSpace N := CoulombEigenfunction.updateParticle 0 i a
  let uShift : 𝓢(ConfSpace N, ℂ) := shiftSchwartz s u
  have hEq : shiftedParticlePotMul i a u =
      fun x : ConfSpace N ↦ particlePotMul i uShift (x - s) := funext fun x ↦ by
    rw [shiftedParticlePotMul_def, particlePotMul_def, show uShift (x - s) = u (x - s + s) from
      shiftSchwartz_apply s u (x - s), sub_add_cancel]
    simp [s]
  rw [hEq]
  exact (integrable_particlePotMul i uShift).comp_sub_right s

/-- Fourier representation of multiplication by the shifted Coulomb potential `‖x i - a‖⁻¹`:
`unitaryFourier (shiftedParticlePotMul i a u) ω =
  phaseShift i a (particleKernelOp i (phaseShift i (-a) (unitaryFourier u))) ω`. -/
theorem unitaryFourier_shiftedParticlePotMul {N : ℕ} (i : Fin N) (a : Vec3)
    (u : 𝓢(ConfSpace N, ℂ)) (ω : ConfSpace N) :
    unitaryFourier (shiftedParticlePotMul i a u) ω =
      phaseShift i a (particleKernelOp i (phaseShift i (-a) (unitaryFourier u))) ω := by
  let s : ConfSpace N := CoulombEigenfunction.updateParticle 0 i a
  let uShift : 𝓢(ConfSpace N, ℂ) := shiftSchwartz s u
  have hEq : shiftedParticlePotMul i a u =
      fun x : ConfSpace N ↦ particlePotMul i uShift (x - s) := funext fun x ↦ by
    rw [shiftedParticlePotMul_def, particlePotMul_def, show uShift (x - s) = u (x - s + s) from
      shiftSchwartz_apply s u (x - s), sub_add_cancel]
    simp [s]
  have huf_shift : unitaryFourier uShift = phaseShift i (-a) (unitaryFourier u) := funext fun ξ ↦ by
    have hu_fn : (uShift : ConfSpace N → ℂ) = fun y : ConfSpace N ↦ u (y - (-s)) :=
      funext fun y ↦ by
        rw [show uShift y = u (y + s) from shiftSchwartz_apply s u y, sub_neg_eq_add]
    rw [hu_fn, unitaryFourier_comp_sub u (-s) ξ, phaseShift_def, inner_neg_right,
      inner_updateParticle_zero, inner_neg_right]
  rw [hEq, unitaryFourier_comp_sub _ s ω, unitaryFourier_particlePotMul i uShift ω, huf_shift,
    phaseShift_def, inner_updateParticle_zero]

/-! ### Pairwise Orthogonal Transformations `Q_{ij}` -/

/-- Multiplication by the electron–electron Coulomb repulsion factor `‖x i - x j‖⁻¹`. -/
def pairPotMul {N : ℕ} (i j : Fin N) (u : ConfSpace N → ℂ) (x : ConfSpace N) : ℂ :=
  ((‖x i - x j‖⁻¹ : ℝ) : ℂ) * u x

/-- Unfolding lemma for `pairPotMul`. -/
theorem pairPotMul_def {N : ℕ} (i j : Fin N) (u : ConfSpace N → ℂ) (x : ConfSpace N) :
    pairPotMul i j u x = ((‖x i - x j‖⁻¹ : ℝ) : ℂ) * u x := by
  rw [pairPotMul]

/-- Orthogonal coordinate rotation `Q_{ij}` on `ConfSpace N` mapping
`x i ↦ (x i - x j) / √2`, `x j ↦ (x i + x j) / √2`, and fixing all other coordinates. -/
def pairOrthoEquiv {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ConfSpace N ≃ₗᵢ[ℝ] ConfSpace N where
  toFun x := WithLp.toLp 2 fun k ↦
    if k = i then (Real.sqrt 2)⁻¹ • (x i - x j)
    else if k = j then (Real.sqrt 2)⁻¹ • (x i + x j)
    else x k
  invFun y := WithLp.toLp 2 fun k ↦
    if k = i then (Real.sqrt 2)⁻¹ • (y i + y j)
    else if k = j then (Real.sqrt 2)⁻¹ • (y j - y i)
    else y k
  map_add' _ _ := by ext k a; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp <;> ring
  map_smul' _ _ := by
    ext k a; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp <;> ring
  left_inv x := by
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt zero_le_two]
    ext k a; by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij.symm, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x k a - x j a) + (Real.sqrt 2)⁻¹ * (x k a + x j a))
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x k a) := by ring
        _ = x k a := by rw [hinv]; ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x i a + x k a) -
                (Real.sqrt 2)⁻¹ * (x i a - x k a))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x k a) := by ring
          _ = x k a := by rw [hinv]; ring
      · simp [hki, hkj]
  right_inv y := by
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt zero_le_two]
    ext k a; by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij.symm, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (y k a + y j a) - (Real.sqrt 2)⁻¹ * (y j a - y k a))
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * y k a) := by ring
        _ = y k a := by rw [hinv]; ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (y i a + y k a) +
                (Real.sqrt 2)⁻¹ * (y k a - y i a))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * y k a) := by ring
          _ = y k a := by rw [hinv]; ring
      · simp [hki, hkj]
  norm_map' x := by
    let y : ConfSpace N := WithLp.toLp 2 fun k ↦
      if k = i then (Real.sqrt 2)⁻¹ • (x i - x j)
      else if k = j then (Real.sqrt 2)⁻¹ • (x i + x j)
      else x k
    have hsq_eq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.add_sum_erase Finset.univ (fun k ↦ ‖y k‖ ^ 2) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ ‖x k‖ ^ 2) (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ ‖y k‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ ‖x k‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ‖y k‖ ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, ‖x k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [y, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
      have hpair : ‖y i‖ ^ 2 + ‖y j‖ ^ 2 = ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
        rw [show y i = (Real.sqrt 2)⁻¹ • (x i - x j) by simp [y],
          show y j = (Real.sqrt 2)⁻¹ • (x i + x j) by simp [y, hij.symm], norm_smul, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
        linarith [parallelogram_law_with_norm (𝕜 := ℝ) (x i) (x j)]
      linarith
    change ‖y‖ = ‖x‖; nlinarith [norm_nonneg x, norm_nonneg y]

section PairOrthoAPI

variable {N : ℕ} {i j : Fin N}

/-- Evaluation of `pairOrthoEquiv hij` at coordinate `i`. -/
@[simp]
theorem pairOrthoEquiv_apply_left (hij : i ≠ j) (x : ConfSpace N) :
    pairOrthoEquiv hij x i = (Real.sqrt 2)⁻¹ • (x i - x j) := by
  change (if i = i then _ else _) = _; simp

/-- Evaluation of `pairOrthoEquiv hij` at coordinate `j`. -/
@[simp]
theorem pairOrthoEquiv_apply_right (hij : i ≠ j) (x : ConfSpace N) :
    pairOrthoEquiv hij x j = (Real.sqrt 2)⁻¹ • (x i + x j) := by
  change (if j = i then _ else if j = j then _ else _) = _; simp [hij.symm]

/-- Evaluation of `pairOrthoEquiv hij` at a coordinate distinct from `i` and `j`. -/
@[simp]
theorem pairOrthoEquiv_apply_of_ne {k : Fin N} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (x : ConfSpace N) : pairOrthoEquiv hij x k = x k := by
  change (if k = i then _ else if k = j then _ else x k) = x k; simp [hki, hkj]

/-- Evaluation of `(pairOrthoEquiv hij).symm` at coordinate `i`. -/
@[simp]
theorem pairOrthoEquiv_symm_apply_left (hij : i ≠ j) (y : ConfSpace N) :
    (pairOrthoEquiv hij).symm y i = (Real.sqrt 2)⁻¹ • (y i + y j) := by
  change (if i = i then _ else _) = _; simp

/-- Evaluation of `(pairOrthoEquiv hij).symm` at coordinate `j`. -/
@[simp]
theorem pairOrthoEquiv_symm_apply_right (hij : i ≠ j) (y : ConfSpace N) :
    (pairOrthoEquiv hij).symm y j = (Real.sqrt 2)⁻¹ • (y j - y i) := by
  change (if j = i then _ else if j = j then _ else _) = _; simp [hij.symm]

/-- Evaluation of `(pairOrthoEquiv hij).symm` at a coordinate distinct from `i` and `j`. -/
@[simp]
theorem pairOrthoEquiv_symm_apply_of_ne {k : Fin N} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (y : ConfSpace N) : (pairOrthoEquiv hij).symm y k = y k := by
  change (if k = i then _ else if k = j then _ else y k) = y k; simp [hki, hkj]

/-- Operator conjugation identity relating `pairPotMul i j` to `particlePotMul j` via
`pairOrthoEquiv hij`. -/
theorem pairPotMul_eq_conj (hij : i ≠ j) (u : ConfSpace N → ℂ) (x : ConfSpace N) :
    pairPotMul i j u x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        particlePotMul j (u ∘ pairOrthoEquiv hij) ((pairOrthoEquiv hij).symm x) := by
  rw [pairPotMul_def, particlePotMul_def, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply, pairOrthoEquiv_symm_apply_right, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_sub_rev, mul_inv, inv_inv, ← mul_assoc]
  congr 1; norm_cast
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]

/-- For distinct electron indices `i ≠ j` and any Schwartz function `u : 𝓢(ConfSpace N, ℂ)`,
`pairPotMul i j u` is integrable on `ConfSpace N`. -/
theorem integrable_pairPotMul (hij : i ≠ j) (u : 𝓢(ConfSpace N, ℂ)) :
    Integrable (pairPotMul i j u) volume := by
  let uQ : 𝓢(ConfSpace N, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pairOrthoEquiv hij).toContinuousLinearEquiv u
  rw [show pairPotMul i j u = fun x : ConfSpace N ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * particlePotMul j uQ ((pairOrthoEquiv hij).symm x) from
    funext (pairPotMul_eq_conj hij u)]
  exact (((pairOrthoEquiv hij).symm.measurePreserving.integrable_comp_emb
    (pairOrthoEquiv hij).symm.toHomeomorph.measurableEmbedding).mpr
    (integrable_particlePotMul j uQ)).const_mul _

/-- Fourier representation of pairwise electron repulsion `pairPotMul i j`:
`unitaryFourier (pairPotMul i j u) ω =
  (√2)⁻¹ * particleKernelOp j (unitaryFourier u ∘ pairOrthoEquiv hij)
    ((pairOrthoEquiv hij).symm ω)`. -/
theorem unitaryFourier_pairPotMul (hij : i ≠ j) (u : 𝓢(ConfSpace N, ℂ)) (ω : ConfSpace N) :
    unitaryFourier (pairPotMul i j u) ω =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        particleKernelOp j (unitaryFourier u ∘ pairOrthoEquiv hij)
          ((pairOrthoEquiv hij).symm ω) := by
  let uQ : 𝓢(ConfSpace N, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pairOrthoEquiv hij).toContinuousLinearEquiv u
  have huf_uQ : unitaryFourier uQ = unitaryFourier u ∘ pairOrthoEquiv hij :=
    funext fun η ↦ unitaryFourier_comp_linearIsometry (pairOrthoEquiv hij) u η
  rw [show pairPotMul i j u = fun x : ConfSpace N ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((particlePotMul j uQ) ∘ (pairOrthoEquiv hij).symm) x from
      funext (pairPotMul_eq_conj hij u),
    unitaryFourier_const_mul,
    unitaryFourier_comp_linearIsometry (pairOrthoEquiv hij).symm (particlePotMul j uQ) ω,
    unitaryFourier_particlePotMul j uQ ((pairOrthoEquiv hij).symm ω), huf_uQ]

end PairOrthoAPI

/-! ### Total Multi-Particle Operator `\mathcal{K}` -/

/-- The total momentum-space multi-particle Coulomb interaction operator `\mathcal{K}` on
`ConfSpace N`. -/
def multiCoulombKernelOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (f : ConfSpace N → ℂ) (ω : ConfSpace N) : ℂ :=
  -∑ i : Fin N, ∑ ν : Fin K,
      (Z ν : ℂ) * phaseShift i (a ν) (particleKernelOp i (phaseShift i (-a ν) f)) ω +
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin N, ∑ j : Fin N,
        if hij : i < j then
          particleKernelOp j (f ∘ pairOrthoEquiv (ne_of_lt hij))
            ((pairOrthoEquiv (ne_of_lt hij)).symm ω)
        else 0

/-- Unfolding lemma for `multiCoulombKernelOp`. -/
theorem multiCoulombKernelOp_def {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (f : ConfSpace N → ℂ) (ω : ConfSpace N) :
    multiCoulombKernelOp a Z f ω =
      -∑ i : Fin N, ∑ ν : Fin K,
          (Z ν : ℂ) * phaseShift i (a ν) (particleKernelOp i (phaseShift i (-a ν) f)) ω +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑ i : Fin N, ∑ j : Fin N,
            if hij : i < j then
              particleKernelOp j (f ∘ pairOrthoEquiv (ne_of_lt hij))
                ((pairOrthoEquiv (ne_of_lt hij)).symm ω)
            else 0 := by
  rw [multiCoulombKernelOp]

/-- The explicit `s`-independent constant `N * ∑ ν, |Z ν| + (√2)⁻¹ * (N * (N - 1) / 2)`
bounding the weighted `L¹` operator norm of `multiCoulombKernelOp` relative to `kappa (-s)`. -/
def multiCoulombConst (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) : ℝ :=
  (N : ℝ) * (∑ ν : Fin K, |Z ν|) + (Real.sqrt 2)⁻¹ * ((N : ℝ) * ((N : ℝ) - 1) / 2)

/-- Unfolding lemma for `multiCoulombConst`. -/
theorem multiCoulombConst_def (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) :
    multiCoulombConst N Z =
      (N : ℝ) * (∑ ν : Fin K, |Z ν|) + (Real.sqrt 2)⁻¹ * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
  rw [multiCoulombConst]

/-- Nonnegativity of `multiCoulombConst N Z` for all `N : ℕ` and nuclear charges `Z`. -/
theorem multiCoulombConst_nonneg (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) :
    0 ≤ multiCoulombConst N Z := by
  rw [multiCoulombConst_def]
  have hsum : 0 ≤ ∑ ν : Fin K, |Z ν| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpair : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rcases N with _ | n
    · simp
    · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  positivity

private lemma sum_ite_lt_one (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hsplit : ∀ i j : Fin N, (if i ≠ j then (1 : ℝ) else 0) =
      (if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h <;>
      simp [*, ne_of_lt, ne_of_gt, not_lt.mpr (le_of_lt _)]
  have hrow : ∀ i : Fin N, (∑ j : Fin N, if i ≠ j then (1 : ℝ) else 0) = (N : ℝ) - 1 := fun i ↦ by
    have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin N ↦ if i ≠ j then (1 : ℝ) else 0)
      (Finset.mem_univ i),
      show ∑ j ∈ Finset.univ.erase i, (if i ≠ j then (1 : ℝ) else 0) =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) from
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
    simp
  have hdouble : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (1 : ℝ) else 0) =
      2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0 := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin N ↦ if j < i then (1 : ℝ) else 0)]; ring
  have htot : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (1 : ℝ) else 0) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma coulombPotential_mul_eq_sums {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : ConfSpace N → ℂ) (x : ConfSpace N) :
    (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x =
      -(∑ i : Fin N, ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) +
        ∑ i : Fin N, ∑ j : Fin N, if i < j then pairPotMul i j u x else 0 := by
  rw [CoulombEigenfunction.coulombPotential_def, Finset.sum_comm]
  push_cast; rw [add_mul, neg_mul]
  congr 1
  · congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [shiftedParticlePotMul_def, div_eq_mul_inv, Complex.ofReal_inv, mul_assoc]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [pairPotMul_def]

/-- For any nuclear configuration `(a, Z)` and Schwartz function `u : 𝓢(ConfSpace N, ℂ)`,
the product `x ↦ coulombPotential a Z x * u x` is integrable on `ConfSpace N`. -/
theorem integrable_coulombPotential_mul_schwartz {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : 𝓢(ConfSpace N, ℂ)) :
    Integrable (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x) volume := by
  rw [show (fun x : ConfSpace N ↦ (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x) =
      fun x : ConfSpace N ↦
        -(∑ i : Fin N, ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) +
          ∑ i : Fin N, ∑ j : Fin N, if i < j then pairPotMul i j u x else 0 from
    funext (coulombPotential_mul_eq_sums a Z u)]
  have hnuc : Integrable (fun x : ConfSpace N ↦
      ∑ i : Fin N, ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun ν _ ↦
        (integrable_shiftedParticlePotMul i (a ν) u).const_mul (Z ν : ℂ)
  have hpair : Integrable (fun x : ConfSpace N ↦
      ∑ i : Fin N, ∑ j : Fin N, if i < j then pairPotMul i j u x else 0) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ by
        by_cases hij : i < j
        · simpa [hij] using integrable_pairPotMul (ne_of_lt hij) u
        · simp [hij]
  exact hnuc.neg.add hpair

/-- Fourier representation of multiplication by the full multi-center Coulomb potential:
`unitaryFourier (fun x ↦ coulombPotential a Z x * u x) ω =
  multiCoulombKernelOp a Z (unitaryFourier u) ω`. -/
theorem unitaryFourier_coulombPotential_mul {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : 𝓢(ConfSpace N, ℂ)) (ω : ConfSpace N) :
    unitaryFourier (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x) ω =
      multiCoulombKernelOp a Z (unitaryFourier u) ω := by
  have hnuc_i : ∀ i : Fin N, Integrable
      (fun x : ConfSpace N ↦ ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) volume :=
    fun i ↦ integrable_finsetSum Finset.univ fun ν _ ↦
      (integrable_shiftedParticlePotMul i (a ν) u).const_mul (Z ν : ℂ)
  have hnuc_neg : Integrable (fun x : ConfSpace N ↦
      -∑ i : Fin N, ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hnuc_i i).neg
  have hpair_ij : ∀ i j : Fin N, Integrable
      (fun x : ConfSpace N ↦ if i < j then pairPotMul i j u x else 0) volume := fun i j ↦ by
    by_cases hij : i < j
    · simpa [hij] using integrable_pairPotMul (ne_of_lt hij) u
    · simp [hij]
  have hpair_i : ∀ i : Fin N, Integrable
      (fun x : ConfSpace N ↦ ∑ j : Fin N, if i < j then pairPotMul i j u x else 0) volume :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hpair_ij i j
  rw [show (fun x : ConfSpace N ↦ (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x) =
      fun x : ConfSpace N ↦
        -(∑ i : Fin N, ∑ ν : Fin K, (Z ν : ℂ) * shiftedParticlePotMul i (a ν) u x) +
          ∑ i : Fin N, ∑ j : Fin N, if i < j then pairPotMul i j u x else 0 from
      funext (coulombPotential_mul_eq_sums a Z u),
    unitaryFourier_add hnuc_neg (integrable_finsetSum Finset.univ fun i _ ↦ hpair_i i),
    unitaryFourier_neg, unitaryFourier_finsetSum Finset.univ _ (fun i _ ↦ hnuc_i i),
    unitaryFourier_finsetSum Finset.univ _ (fun i _ ↦ hpair_i i), multiCoulombKernelOp_def]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitaryFourier_finsetSum Finset.univ _
      (fun ν _ ↦ (integrable_shiftedParticlePotMul i (a ν) u).const_mul (Z ν : ℂ))]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [unitaryFourier_const_mul, unitaryFourier_shiftedParticlePotMul]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitaryFourier_finsetSum Finset.univ _ (fun j _ ↦ hpair_ij i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ↓reduceDIte]
      exact unitaryFourier_pairPotMul (ne_of_lt hij) u ω
    · simp [hij, unitaryFourier_zero]

/-- For every Schwartz function `f : 𝓢(ConfSpace N, ℂ)`, `multiCoulombKernelOp a Z f` is
continuous on `ConfSpace N`. -/
theorem continuous_multiCoulombKernelOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (f : 𝓢(ConfSpace N, ℂ)) :
    Continuous (multiCoulombKernelOp a Z f) := by
  let u : 𝓢(ConfSpace N, ℂ) := unitaryFourierInvSchwartzCLM (ConfSpace N) f
  have huf : unitaryFourier u = (f : ConfSpace N → ℂ) := funext fun ω ↦ by
    rw [← unitaryFourierSchwartzCLM_apply]; simp [u]
  rw [show multiCoulombKernelOp a Z f = unitaryFourier (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) * u x) from
    funext fun ω ↦ by rw [unitaryFourier_coulombPotential_mul a Z u ω, huf]]
  exact continuous_unitaryFourier (integrable_coulombPotential_mul_schwartz a Z u)

private lemma weighted_pair_term_integrable_and_le {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    Integrable (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖particleKernelOp j (f ∘ pairOrthoEquiv hij) ((pairOrthoEquiv hij).symm ω)‖) volume ∧
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖particleKernelOp j (f ∘ pairOrthoEquiv hij) ((pairOrthoEquiv hij).symm ω)‖ ≤
        kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ := by
  let Q := pairOrthoEquiv hij
  let fQ : 𝓢(ConfSpace N, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Q.toContinuousLinearEquiv f
  have hbase_int : Integrable (fun y : ConfSpace N ↦
      (1 + ‖y‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j fQ y‖) volume :=
    (memLp_one_barronMeasure_iff.mp (memLp_particleKernelOp j hs fQ)).2.congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [barronWeight_def])
  have hcomp_eq : (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j (f ∘ Q) (Q.symm ω)‖) =
      (fun y : ConfSpace N ↦ (1 + ‖y‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j fQ y‖) ∘ Q.symm :=
    funext fun ω ↦ by simp [Function.comp_apply, fQ, Q.symm.norm_map]
  refine ⟨by rw [hcomp_eq]; exact (Q.symm.measurePreserving.integrable_comp_emb
      Q.symm.toHomeomorph.measurableEmbedding).mpr hbase_int, ?_⟩
  have h1 : ∫ ω : ConfSpace N,
        (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j (f ∘ Q) (Q.symm ω)‖ =
      ∫ y : ConfSpace N, (1 + ‖y‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j fQ y‖ := by
    rw [hcomp_eq]
    exact Q.symm.measurePreserving.integral_comp Q.symm.toHomeomorph.measurableEmbedding
      (fun y : ConfSpace N ↦ (1 + ‖y‖ ^ 2) ^ (s / 2) * ‖particleKernelOp j fQ y‖)
  have h2 : ∫ y : ConfSpace N, ‖fQ y‖ = ∫ ω : ConfSpace N, ‖f ω‖ :=
    Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding (fun ω ↦ ‖f ω‖)
  rw [h1, ← h2]
  exact particleKernelOp_weightedL1_bound j hs fQ

private lemma weighted_multiCoulomb_integrable_and_le {N K : ℕ} (a : Fin K → Vec3)
    (Z : Fin K → ℝ) {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    Integrable (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖) volume ∧
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖ ≤
        multiCoulombConst N Z * kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ := by
  let gNuc : Fin N → Fin K → ConfSpace N → ℝ := fun i ν ω ↦
    |Z ν| * ((1 + ‖ω‖ ^ 2) ^ (s / 2) *
      ‖particleKernelOp i (phaseShiftSchwartz i (-a ν) f) ω‖)
  let gPair : Fin N → Fin N → ConfSpace N → ℝ := fun i j ω ↦
    if hij : i < j then
      (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖particleKernelOp j (f ∘ pairOrthoEquiv (ne_of_lt hij))
          ((pairOrthoEquiv (ne_of_lt hij)).symm ω)‖
    else 0
  have hgNuc_int : ∀ i : Fin N, ∀ ν : Fin K, Integrable (gNuc i ν) volume := fun i ν ↦
    ((memLp_one_barronMeasure_iff.mp
      (memLp_particleKernelOp i hs (phaseShiftSchwartz i (-a ν) f))).2.const_mul |Z ν|).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [gNuc]; rw [barronWeight_def])
  have hgNuc_le : ∀ i : Fin N, ∀ ν : Fin K,
      ∫ ω : ConfSpace N, gNuc i ν ω ≤ |Z ν| * (kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖) :=
    fun i ν ↦ by
      dsimp only [gNuc]; rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h2 : ∫ ω : ConfSpace N, ‖phaseShiftSchwartz i (-a ν) f ω‖ =
          ∫ ω : ConfSpace N, ‖f ω‖ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [phaseShiftSchwartz_apply, norm_phaseShift])
      rw [← h2]
      exact particleKernelOp_weightedL1_bound i hs (phaseShiftSchwartz i (-a ν) f)
  have hgPair_int : ∀ i j : Fin N, Integrable (gPair i j) volume := fun i j ↦ by
    dsimp only [gPair]; split_ifs with hij
    · exact (weighted_pair_term_integrable_and_le (ne_of_lt hij) hs f).1
    · exact integrable_zero (ConfSpace N) ℝ volume
  have hgPair_le : ∀ i j : Fin N,
      ∫ ω : ConfSpace N, gPair i j ω ≤
        if i < j then kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ else 0 := fun i j ↦ by
    dsimp only [gPair]; split_ifs with hij
    · exact (weighted_pair_term_integrable_and_le (ne_of_lt hij) hs f).2
    · simp
  let dom : ConfSpace N → ℝ := fun ω ↦
    (∑ i : Fin N, ∑ ν : Fin K, gNuc i ν ω) +
      (Real.sqrt 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, gPair i j ω
  have hnuc_sum_int := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun ν _ ↦ hgNuc_int i ν
  have hpair_sum_int := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hgPair_int i j
  have hdom_int : Integrable dom volume := hnuc_sum_int.add (hpair_sum_int.const_mul _)
  have hpt : ∀ ω : ConfSpace N,
      (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖ ≤ dom ω := fun ω ↦ by
    have hnorm : ‖multiCoulombKernelOp a Z f ω‖ ≤
        (∑ i : Fin N, ∑ ν : Fin K,
          |Z ν| * ‖particleKernelOp i (phaseShiftSchwartz i (-a ν) f) ω‖) +
          (Real.sqrt 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            if hij : i < j then
              ‖particleKernelOp j (f ∘ pairOrthoEquiv (ne_of_lt hij))
                ((pairOrthoEquiv (ne_of_lt hij)).symm ω)‖
            else 0 := by
      rw [multiCoulombKernelOp_def]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_neg]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ν _ ↦ ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_phaseShift,
          show phaseShift i (-a ν) (f : ConfSpace N → ℂ) =
            (phaseShiftSchwartz i (-a ν) f : ConfSpace N → ℂ) from
            funext fun η ↦ (phaseShiftSchwartz_apply i (-a ν) f η).symm]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp)))
          (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) ?_
    dsimp only [dom, gNuc, gPair]
    rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm ((1 + ‖ω‖ ^ 2) ^ (s / 2)), mul_assoc,
      Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ν _ ↦ by linarith)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp)
        (by positivity))
  have hcont_w : Continuous (fun ω : ConfSpace N ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2)) := by
    rw [show (fun ω : ConfSpace N ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2)) = barronWeight s from
      funext fun ω ↦ (barronWeight_def s ω).symm]
    exact continuous_barronWeight s
  have hint : Integrable (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖) volume :=
    hdom_int.mono' (hcont_w.mul (continuous_multiCoulombKernelOp a Z f).norm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  have hdom_eq : ∫ ω : ConfSpace N, dom ω =
      (∑ i : Fin N, ∑ ν : Fin K, ∫ ω : ConfSpace N, gNuc i ν ω) +
        (Real.sqrt 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∫ ω : ConfSpace N, gPair i j ω := by
    dsimp only [dom]
    rw [integral_add hnuc_sum_int (hpair_sum_int.const_mul _), integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ fun ν _ ↦ hgNuc_int i ν),
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hgPair_int i j)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun ν _ ↦ hgNuc_int i ν
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ hgPair_int i j
  refine ⟨hint, ?_⟩
  set B : ℝ := kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖
  calc ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖
      ≤ ∫ ω : ConfSpace N, dom ω := integral_mono hint hdom_int hpt
    _ = (∑ i : Fin N, ∑ ν : Fin K, ∫ ω : ConfSpace N, gNuc i ν ω) +
          (Real.sqrt 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∫ ω : ConfSpace N, gPair i j ω := hdom_eq
    _ ≤ (∑ i : Fin N, ∑ ν : Fin K, |Z ν| * B) +
          (Real.sqrt 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then B else 0 :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ν _ ↦ hgNuc_le i ν)
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hgPair_le i j) (by positivity))
    _ = ((N : ℝ) * (∑ ν : Fin K, |Z ν|)) * B +
          (Real.sqrt 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) * B) := by
        congr 1
        · simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        · congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = multiCoulombConst N Z * kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ := by
        rw [sum_ite_lt_one N, multiCoulombConst_def]; dsimp only [B]; ring

/-- For every nuclear configuration `(a, Z)`, smoothness index `s < -1`, and Schwartz function
`f : 𝓢(ConfSpace N, ℂ)`, `multiCoulombKernelOp a Z f` belongs to
`L¹(barronMeasure (ConfSpace N) s)`. -/
theorem memLp_multiCoulombKernelOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    MemLp (multiCoulombKernelOp a Z f) 1 (barronMeasure (ConfSpace N) s) := by
  rw [memLp_one_barronMeasure_iff]
  exact ⟨(continuous_multiCoulombKernelOp a Z f).aestronglyMeasurable,
    (weighted_multiCoulomb_integrable_and_le a Z hs f).1.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])⟩

/-- Weighted `L¹` bound for the total multi-particle Coulomb kernel operator:
for `s < -1` and every Schwartz function `f : 𝓢(ConfSpace N, ℂ)`,
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖ ≤
  multiCoulombConst N Z * kappa (-s) * ∫ ω, ‖f ω‖`. -/
theorem multiCoulombKernelOp_weightedL1_bound {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖ ≤
      multiCoulombConst N Z * kappa (-s) * ∫ ω : ConfSpace N, ‖f ω‖ :=
  (weighted_multiCoulomb_integrable_and_le a Z hs f).2

/-- Bundled `WeightedL1` norm estimate for `multiCoulombKernelOp a Z` on Schwartz functions. -/
theorem norm_toLp_multiCoulombKernelOp_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {s : ℝ} (hs : s < -1) (f : 𝓢(ConfSpace N, ℂ)) :
    ‖(memLp_multiCoulombKernelOp a Z hs f).toLp (multiCoulombKernelOp a Z f)‖ ≤
      multiCoulombConst N Z * kappa (-s) * ‖schwartzToWeightedL1 (ConfSpace N) 0 f‖ := by
  rw [weightedL1_norm_eq_integral_raw, norm_schwartzToWeightedL1]
  have hlhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖((memLp_multiCoulombKernelOp a Z hs f).toLp
          (multiCoulombKernelOp a Z f) : ConfSpace N → ℂ) ω‖ =
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖multiCoulombKernelOp a Z f ω‖ :=
    integral_congr_ae
      ((ae_barronMeasure_iff.mp (memLp_multiCoulombKernelOp a Z hs f).coeFn_toLp).mono
        fun _ hω ↦ by dsimp only; rw [hω])
  have hrhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖f ω‖ =
      ∫ ω : ConfSpace N, ‖f ω‖ := by simp
  rw [hlhs, hrhs]
  exact multiCoulombKernelOp_weightedL1_bound a Z hs f

end Papers.arxiv_2502_17950

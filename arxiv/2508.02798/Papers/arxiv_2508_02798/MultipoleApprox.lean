module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai A. Shirokov, Andrei V. Vasin, "On
   harmonic approximation of Lipschitz functions on compacts in $\mathbb{R}^d$",
   arXiv:2508.02798, https://arxiv.org/abs/2508.02798v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.VitushkinMultipole
public import Papers.arxiv_2508_02798.Preliminaries

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Local Two-Term Multipole Approximants and Near- and Far-Field Bounds

This module formalizes Section 3.4 and the single-cube near-field and far-field multipole
estimates of Section 3.5 in Shirokov and Vasin (`arXiv:2508.02798`):
- **Local multipole approximant** (`localMultipoleApprox`, `AP_RD.tex:631`): the degree-$\le 1$
  truncation $F_Q(t)$ of the far-field Taylor series of the Vitushkin localization $V_{\phi_Q} f$
  with pole at the hole-ball center $c_{B_Q}$.
- **Harmonicity off the pole** (`harmonicOnNhd_localMultipoleApprox`, `AP_RD.tex:629`): for
  $d \ge 3$, $F_Q$ is harmonic on $\mathbb{R}^d \setminus \{c_{B_Q}\}$.
- **Near-field bound** (`exists_norm_localMultipoleApprox_dyadicBump_le`, `AP_RD.tex:636-640`,
  `698`): $|F_Q(t)| \le C \|f\|_\omega \omega(2^{-j})$ whenever
  $\|t - c_{B_Q}\| \ge c_{\mathrm{lin}} 2^{-j}$.
- **Far-field remainder bound** (`exists_norm_vitushkinLocalization_sub_localMultipoleApprox_le`,
  `AP_RD.tex:717-746`): for $\|t - c_{B_Q}\| > 8 d \sqrt{d} \, 2^{-j}$,
  $|V_{\phi_Q} f(t) - F_Q(t)| \le C_d \|f\|_\omega \omega(2^{-j})
  (4 d \sqrt{d} \, 2^{-j} / \|t - c_{B_Q}\|)^d$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Set Topology

namespace Papers.arxiv_2508_02798

/-! ### Definition and Harmonicity of the Local Two-Term Multipole Approximant -/

/-- The local two-term multipole approximant $F_Q(t)$ (`AP_RD.tex:631`) of
`PotentialTheory.vitushkinLocalization d ψ f` with pole at $c_B \in \mathbb{R}^d$, obtained by
truncating the multipole expansion `\eqref{etay}` at multi-index degree $|\alpha| \le 1$. -/
@[expose] def localMultipoleApprox (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_B t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PotentialTheory.vitushkinCoeff d ψ f c_B 0 * TauCeti.newtonianKernel d (t - c_B) +
    ∑ i : Fin d,
      PotentialTheory.vitushkinCoeff d ψ f c_B (Pi.single i 1) *
        PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
          (TauCeti.newtonianKernel d) (t - c_B)

/-- Definitional unfolding of `localMultipoleApprox`. -/
theorem localMultipoleApprox_def (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_B t : EuclideanSpace ℝ (Fin d)) :
    localMultipoleApprox d ψ f c_B t =
      PotentialTheory.vitushkinCoeff d ψ f c_B 0 * TauCeti.newtonianKernel d (t - c_B) +
        ∑ i : Fin d,
          PotentialTheory.vitushkinCoeff d ψ f c_B (Pi.single i 1) *
            PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
              (TauCeti.newtonianKernel d) (t - c_B) :=
  rfl

private lemma euclideanPartialDeriv_single_one_newtonianKernel_eq (d : ℕ) (hd : d ≠ 2)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    PotentialTheory.euclideanPartialDeriv (Pi.single i 1) (TauCeti.newtonianKernel d) x =
      -(((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (⟪EuclideanSpace.basisFun (Fin d) ℝ i, x⟫_ℝ * ‖x‖ ^ (-(d : ℝ)))) := by
  have hsingle : (Pi.single i 1 : MultiIndex d) = Pi.single i 1 + 0 := by simp
  have hcd : ContDiffAt ℝ (((0 : MultiIndex d).degree + 1 : ℕ) : WithTop ℕ∞)
      (TauCeti.newtonianKernel d) x :=
    (TauCeti.contDiffAt_newtonianKernel d hx).of_le (by norm_num)
  rw [hsingle, PotentialTheory.euclideanPartialDeriv_single_add i 0 hcd]
  have h0 : PotentialTheory.euclideanPartialDeriv (0 : MultiIndex d) (TauCeti.newtonianKernel d) =
      TauCeti.newtonianKernel d := by
    ext y; exact PotentialTheory.euclideanPartialDeriv_zero _ y
  rw [h0, ← EuclideanSpace.basisFun_apply,
    TauCeti.fderiv_newtonianKernel_apply d hd x (EuclideanSpace.basisFun (Fin d) ℝ i),
    real_inner_comm]
  ring

private lemma harmonicOnNhd_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (hg : ∀ i ∈ s, InnerProductSpace.HarmonicOnNhd (g i) U) :
    InnerProductSpace.HarmonicOnNhd (fun t ↦ ∑ i ∈ s, g i t) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hadd : (fun t ↦ ∑ k ∈ insert i s, g k t) = g i + fun t ↦ ∑ k ∈ s, g k t := by
      ext t; exact Finset.sum_insert hi
    rw [hadd]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma harmonicOnNhd_euclideanPartialDeriv_single_one_newtonianKernel_sub
    (d : ℕ) (hd : d ≠ 2) (i : Fin d) (c_B : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.HarmonicOnNhd
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
          (TauCeti.newtonianKernel d) (t - c_B))
      ({c_B}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let c₀ : ℝ :=
    -(((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    rw [finrank_euclideanSpace_fin]
  have hbase : InnerProductSpace.HarmonicOnNhd
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪b i, y⟫_ℝ * ‖y‖ ^ (-(d : ℝ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa using hy
    simpa [hfin] using TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank (b i) hy0
  have hshift : InnerProductSpace.HarmonicOnNhd
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        ⟪b i, t + (-c_B)⟫_ℝ * ‖t + (-c_B)‖ ^ (-(d : ℝ)))
      ({c_B}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    have hpre : ((fun t : EuclideanSpace ℝ (Fin d) ↦ t + (-c_B)) ⁻¹'
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) = ({c_B}ᶜ : Set _) := by
      ext t
      simp
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_add_right_iff (-c_B)).mpr hbase
  intro t ht
  have hfun :
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
          (TauCeti.newtonianKernel d) (z - c_B)) =ᶠ[𝓝 t]
      c₀ • (fun z : EuclideanSpace ℝ (Fin d) ↦
        ⟪b i, z + (-c_B)⟫_ℝ * ‖z + (-c_B)‖ ^ (-(d : ℝ))) := by
    filter_upwards [(isOpen_compl_singleton (x := c_B)).mem_nhds ht] with z hz
    have hz_ne : z - c_B ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [euclideanPartialDeriv_single_one_newtonianKernel_eq d hd i hz_ne]
    simp only [Pi.smul_apply, smul_eq_mul, c₀, b, sub_eq_add_neg]
    ring
  exact (harmonicAt_congr_nhds hfun).mpr (hshift.const_smul (c := c₀) t ht)

/-- For $d \ge 3$, the local two-term multipole approximant `localMultipoleApprox d ψ f c_B` is
harmonic on $\mathbb{R}^d \setminus \{c_B\}$ (`AP_RD.tex:629`). -/
theorem harmonicOnNhd_localMultipoleApprox {d : ℕ} (hd : 3 ≤ d)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℝ) (c_B : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.HarmonicOnNhd (localMultipoleApprox d ψ f c_B)
      ({c_B}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
  have h0 : InnerProductSpace.HarmonicOnNhd
      (fun t ↦ PotentialTheory.vitushkinCoeff d ψ f c_B 0 *
        TauCeti.newtonianKernel d (t - c_B)) ({c_B}ᶜ) :=
    (TauCeti.harmonicOnNhd_newtonianKernel_sub d c_B).const_smul
      (c := PotentialTheory.vitushkinCoeff d ψ f c_B 0)
  have h1 : InnerProductSpace.HarmonicOnNhd
      (fun t ↦ ∑ i : Fin d,
        PotentialTheory.vitushkinCoeff d ψ f c_B (Pi.single i 1) *
          PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)) ({c_B}ᶜ) := by
    refine harmonicOnNhd_finset_sum Finset.univ _ ({c_B}ᶜ) fun i _ ↦ ?_
    exact (harmonicOnNhd_euclideanPartialDeriv_single_one_newtonianKernel_sub
      d (by omega) i c_B).const_smul
      (c := PotentialTheory.vitushkinCoeff d ψ f c_B (Pi.single i 1))
  have heq : localMultipoleApprox d ψ f c_B =
      (fun t ↦ PotentialTheory.vitushkinCoeff d ψ f c_B 0 *
        TauCeti.newtonianKernel d (t - c_B)) +
      (fun t ↦ ∑ i : Fin d,
        PotentialTheory.vitushkinCoeff d ψ f c_B (Pi.single i 1) *
          PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)) := rfl
  rw [heq]
  exact h0.add h1

/-! ### Near-Field Bound on the Local Two-Term Multipole Approximant -/

/-- **Near-field bound on $F_Q$** (`AP_RD.tex:636-640`, `698`): for $d \ge 3$ and
$c_{\mathrm{lin}} > 0$, there exists $C > 0$ depending only on $(d, c_{\mathrm{lin}})$ such that
$|F_Q(t)| \le C \|f\|_\omega \omega(2^{-j})$ whenever $c_B \in Q_{j, a}$ and
$\|t - c_B\| \ge c_{\mathrm{lin}} 2^{-j}$. -/
theorem exists_norm_localMultipoleApprox_dyadicBump_le (d : ℕ) (hd : 3 ≤ d)
    {c_lin : ℝ} (hc_lin : 0 < c_lin) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 4 f → HasCompactSupport f →
        Metric.IsModulusLipschitz ω f →
      ∀ (j : ℕ) (a : Fin d → ℤ) (c_B t : EuclideanSpace ℝ (Fin d)),
        c_B ∈ Metric.gridCube j a →
        c_lin * 2⁻¹ ^ j ≤ ‖t - c_B‖ →
        |localMultipoleApprox d (PotentialTheory.dyadicBump j a) f c_B t| ≤
          C_F * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) := by
  obtain ⟨C_coeff, hC_coeff, hcoeff_bound⟩ :=
    PotentialTheory.exists_norm_vitushkinCoeff_dyadicBump_le d hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_d : 0 < ω_d := TauCeti.volume_real_unitBall_pos d
  let cG0 : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * ω_d)⁻¹
  let cG1 : ℝ := ((d : ℝ) * ω_d)⁻¹
  have hcG0 : 0 < cG0 := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  have hcG1 : 0 < cG1 := by positivity
  let R₁ : ℝ := 2 * Real.sqrt d
  have hR₁ : 0 < R₁ := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    positivity
  let C_F : ℝ :=
    C_coeff * (R₁ ^ (d - 2) * (cG0 * c_lin ^ (2 - (d : ℝ))) +
      (d : ℝ) * (R₁ ^ (d - 1) * (cG1 * c_lin ^ (1 - (d : ℝ))))) + 1
  refine ⟨C_F, by positivity, fun ω hω f hf hcf hf_lip j a c_B t hc_B ht ↦ ?_⟩
  let ℓ : ℝ := 2⁻¹ ^ j
  have hℓ : 0 < ℓ := by positivity
  have htc_pos : 0 < ‖t - c_B‖ := lt_of_lt_of_le (by positivity) ht
  have htc : t - c_B ≠ 0 := norm_ne_zero_iff.mp htc_pos.ne'
  let L_val : ℝ := Metric.modulusLipSeminorm ω f
  have hL : 0 ≤ L_val := Metric.modulusLipSeminorm_nonneg ω f
  have hωℓ : 0 ≤ ω ℓ := hω.nonneg hℓ.le
  have hterm0 :
      |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B 0 *
          TauCeti.newtonianKernel d (t - c_B)| ≤
        (C_coeff * (R₁ ^ (d - 2) * (cG0 * c_lin ^ (2 - (d : ℝ))))) * L_val * ω ℓ := by
    have hc0 := hcoeff_bound ω hω f hf hcf hf_lip j a c_B hc_B 0
    simp only [MultiIndex.degree_zero, MultiIndex.factorial_zero, Nat.cast_one, div_one,
      Nat.zero_add] at hc0
    have hk0 : |TauCeti.newtonianKernel d (t - c_B)| ≤ cG0 * (c_lin * ℓ) ^ (2 - (d : ℝ)) := by
      rw [TauCeti.newtonianKernel_def, abs_mul,
        abs_of_nonneg hcG0.le,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine mul_le_mul_of_nonneg_left ?_ hcG0.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)
    have hpow_cancel : ℓ ^ (d - 2) * (c_lin * ℓ) ^ (2 - (d : ℝ)) = c_lin ^ (2 - (d : ℝ)) := by
      rw [Real.mul_rpow hc_lin.le hℓ.le, ← Real.rpow_natCast ℓ (d - 2),
        Nat.cast_sub (by omega), Nat.cast_ofNat, ← mul_assoc, mul_comm (ℓ ^ ((d : ℝ) - 2)),
        mul_assoc, ← Real.rpow_add hℓ]
      have hexp : ((d : ℝ) - 2) + (2 - (d : ℝ)) = 0 := by ring
      rw [hexp, Real.rpow_zero, mul_one]
    rw [abs_mul]
    calc
      |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B 0| *
          |TauCeti.newtonianKernel d (t - c_B)|
          ≤ (C_coeff * L_val * ω ℓ * (R₁ * ℓ) ^ (d - 2)) *
              (cG0 * (c_lin * ℓ) ^ (2 - (d : ℝ))) :=
            mul_le_mul hc0 hk0 (abs_nonneg _) (by positivity)
      _ = (C_coeff * (R₁ ^ (d - 2) * (cG0 * (ℓ ^ (d - 2) * (c_lin * ℓ) ^ (2 - (d : ℝ)))))) *
            L_val * ω ℓ := by
            rw [mul_pow]; ring
      _ = (C_coeff * (R₁ ^ (d - 2) * (cG0 * c_lin ^ (2 - (d : ℝ))))) * L_val * ω ℓ := by
            rw [hpow_cancel]
  have hterm1 (i : Fin d) :
      |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B (Pi.single i 1) *
          PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)| ≤
        (C_coeff * (R₁ ^ (d - 1) * (cG1 * c_lin ^ (1 - (d : ℝ))))) * L_val * ω ℓ := by
    let α₁ : MultiIndex d := Pi.single i 1
    have hc1 := hcoeff_bound ω hω f hf hcf hf_lip j a c_B hc_B α₁
    have hdeg1 : α₁.degree = 1 := by simp [α₁]
    have hfac1 : α₁.factorial = 1 := by simp [α₁]
    have hexp_eq : α₁.degree + d - 2 = d - 1 := by omega
    rw [hexp_eq, hfac1] at hc1
    simp only [Nat.cast_one, div_one] at hc1
    have hk1 :
        |PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)| ≤
          cG1 * (c_lin * ℓ) ^ (1 - (d : ℝ)) := by
      have hfd_le :
          ‖fderiv ℝ (TauCeti.newtonianKernel d) (t - c_B)
              (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ≤
            cG1 * ‖t - c_B‖ ^ (1 - (d : ℝ)) := by
        calc
          ‖fderiv ℝ (TauCeti.newtonianKernel d) (t - c_B)
              (EuclideanSpace.basisFun (Fin d) ℝ i)‖
              ≤ ‖fderiv ℝ (TauCeti.newtonianKernel d) (t - c_B)‖ *
                  ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ = cG1 * ‖t - c_B‖ ^ (1 - (d : ℝ)) := by
                rw [TauCeti.norm_fderiv_newtonianKernel d (by omega) htc]
                simp [cG1, ω_d]
      have hsingle : (Pi.single i 1 : MultiIndex d) = Pi.single i 1 + 0 := by simp
      have h0 : PotentialTheory.euclideanPartialDeriv (0 : MultiIndex d)
          (TauCeti.newtonianKernel d) = TauCeti.newtonianKernel d := by
        ext y; exact PotentialTheory.euclideanPartialDeriv_zero _ y
      have hcd : ContDiffAt ℝ (((0 : MultiIndex d).degree + 1 : ℕ) : WithTop ℕ∞)
          (TauCeti.newtonianKernel d) (t - c_B) :=
        (TauCeti.contDiffAt_newtonianKernel d htc).of_le (by norm_num)
      rw [hsingle, PotentialTheory.euclideanPartialDeriv_single_add i 0 hcd, h0,
        ← EuclideanSpace.basisFun_apply, ← Real.norm_eq_abs]
      refine hfd_le.trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)) hcG1.le
    have hpow_cancel : ℓ ^ (d - 1) * (c_lin * ℓ) ^ (1 - (d : ℝ)) = c_lin ^ (1 - (d : ℝ)) := by
      rw [Real.mul_rpow hc_lin.le hℓ.le, ← Real.rpow_natCast ℓ (d - 1),
        Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, mul_comm (ℓ ^ ((d : ℝ) - 1)),
        mul_assoc, ← Real.rpow_add hℓ]
      have hexp : ((d : ℝ) - 1) + (1 - (d : ℝ)) = 0 := by ring
      rw [hexp, Real.rpow_zero, mul_one]
    rw [abs_mul]
    calc
      |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B α₁| *
          |PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)|
          ≤ (C_coeff * L_val * ω ℓ * (R₁ * ℓ) ^ (d - 1)) *
              (cG1 * (c_lin * ℓ) ^ (1 - (d : ℝ))) :=
            mul_le_mul hc1 hk1 (abs_nonneg _) (by positivity)
      _ = (C_coeff * (R₁ ^ (d - 1) * (cG1 * (ℓ ^ (d - 1) * (c_lin * ℓ) ^ (1 - (d : ℝ)))))) *
            L_val * ω ℓ := by
            rw [mul_pow]; ring
      _ = (C_coeff * (R₁ ^ (d - 1) * (cG1 * c_lin ^ (1 - (d : ℝ))))) * L_val * ω ℓ := by
            rw [hpow_cancel]
  rw [localMultipoleApprox_def]
  calc
    |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B 0 *
        TauCeti.newtonianKernel d (t - c_B) +
      ∑ i : Fin d,
        PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B (Pi.single i 1) *
          PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
            (TauCeti.newtonianKernel d) (t - c_B)|
        ≤ |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B 0 *
            TauCeti.newtonianKernel d (t - c_B)| +
          ∑ i : Fin d,
            |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B
                (Pi.single i 1) *
              PotentialTheory.euclideanPartialDeriv (Pi.single i 1)
                (TauCeti.newtonianKernel d) (t - c_B)| :=
          (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ (C_coeff * (R₁ ^ (d - 2) * (cG0 * c_lin ^ (2 - (d : ℝ))))) * L_val * ω ℓ +
          ∑ _i : Fin d,
            (C_coeff * (R₁ ^ (d - 1) * (cG1 * c_lin ^ (1 - (d : ℝ))))) * L_val * ω ℓ :=
          add_le_add hterm0 (Finset.sum_le_sum fun i _ ↦ hterm1 i)
    _ ≤ C_F * L_val * ω ℓ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C_F]
          have : 0 ≤ L_val * ω ℓ := mul_nonneg hL hωℓ
          nlinarith

/-! ### Far-Field Multipole Remainder Bound -/

section FarFieldRemainder

private def lowDegMultiIndexFinset (d : ℕ) : Finset (MultiIndex d) :=
  insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i 1)

private lemma mem_lowDegMultiIndexFinset_iff {d : ℕ} (α : MultiIndex d) :
    α ∈ lowDegMultiIndexFinset d ↔ α.degree ≤ 1 := by
  simp only [lowDegMultiIndexFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩) <;> simp
  · intro hdeg
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
    · left
      ext i
      have hle : α i ≤ 0 := h0 ▸ MultiIndex.apply_le_degree α i
      exact Nat.eq_zero_of_le_zero hle
    · right
      have hex : ∃ i : Fin d, α i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum : α.degree = 0 := by
          rw [MultiIndex.degree_def]
          exact Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hαi_le : α i ≤ 1 := h1 ▸ MultiIndex.apply_le_degree α i
      have hαi_eq : α i = 1 := by omega
      ext k
      by_cases hki : k = i
      · subst hki; simp [hαi_eq]
      · simp only [Pi.single_eq_of_ne hki]
        have hsum := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
        have hle_sum : α k ≤ ∑ m ∈ Finset.univ.erase i, α m :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
        rw [← MultiIndex.degree_def] at hsum
        omega

private lemma sum_lowDegMultiIndexFinset_eq_localMultipoleApprox {d : ℕ}
    (ψ f : EuclideanSpace ℝ (Fin d) → ℝ) (c_B t : EuclideanSpace ℝ (Fin d)) :
    (∑ α ∈ lowDegMultiIndexFinset d,
      PotentialTheory.vitushkinCoeff d ψ f c_B α *
        PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c_B)) =
      localMultipoleApprox d ψ f c_B t := by
  have hzero : PotentialTheory.euclideanPartialDeriv (0 : MultiIndex d)
      (TauCeti.newtonianKernel d) (t - c_B) = TauCeti.newtonianKernel d (t - c_B) :=
    PotentialTheory.euclideanPartialDeriv_zero _ _
  have hnot : (0 : MultiIndex d) ∉
      Finset.univ.image (fun i : Fin d ↦ (Pi.single i 1 : MultiIndex d)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hdeg := congrArg MultiIndex.degree hi
    simp at hdeg
  have hinj : Set.InjOn (fun i : Fin d ↦ (Pi.single i 1 : MultiIndex d))
      (Finset.univ : Finset (Fin d)) := by
    intro i _ j _ hij
    by_contra hne
    have hval : (Pi.single i 1 : MultiIndex d) i = (Pi.single j 1 : MultiIndex d) i :=
      congrArg (fun α : MultiIndex d ↦ α i) hij
    simp [Pi.single_eq_of_ne hne] at hval
  rw [lowDegMultiIndexFinset, Finset.sum_insert hnot, Finset.sum_image hinj, hzero,
    localMultipoleApprox_def]

/-- **Far-field multipole remainder bound** (`AP_RD.tex:717-746`): for $d \ge 3$, there exists a
dimensional constant $C_d > 0$ such that for any continuity modulus $\omega$, any
$\omega$-Lipschitz $f \in C^4_c(\mathbb{R}^d)$, any dyadic cube $Q_{j, a}$, any anchor
$c_B \in Q_{j, a}$, and any point $t \in \mathbb{R}^d$ with
$\|t - c_B\| > 8 d \sqrt{d} \, 2^{-j}$,
$$|V_{\phi_{j, a}} f(t) - F_{Q_{j, a}}(t)| \le C_d \|f\|_\omega \, \omega(2^{-j})
  \left(\frac{4 d \sqrt{d} \, 2^{-j}}{\|t - c_B\|}\right)^d.$$ -/
theorem exists_norm_vitushkinLocalization_sub_localMultipoleApprox_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 4 f → HasCompactSupport f →
        Metric.IsModulusLipschitz ω f →
      ∀ (j : ℕ) (a : Fin d → ℤ) (c_B t : EuclideanSpace ℝ (Fin d)),
        c_B ∈ Metric.gridCube j a →
        8 * (d : ℝ) * Real.sqrt d * 2⁻¹ ^ j < ‖t - c_B‖ →
        |PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f c_B t| ≤
          C_rem * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) *
            (4 * (d : ℝ) * Real.sqrt d * 2⁻¹ ^ j / ‖t - c_B‖) ^ d := by
  obtain ⟨C_coeff, hC_coeff, hcoeff_bound⟩ :=
    PotentialTheory.exists_norm_vitushkinCoeff_dyadicBump_le d hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_d : 0 < ω_d := TauCeti.volume_real_unitBall_pos d
  let cG : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * ω_d)⁻¹
  have hcG : 0 < cG := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  let C_rem : ℝ := C_coeff * cG * (2 : ℝ) ^ (d - 2) * 4 * (2 : ℝ) ^ d + 1
  refine ⟨C_rem, by positivity, fun ω hω f hf hcf hf_lip j a c_B t hc_B ht ↦ ?_⟩
  let ℓ : ℝ := 2⁻¹ ^ j
  have hℓ : 0 < ℓ := by positivity
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have htc_pos : 0 < ‖t - c_B‖ := lt_of_le_of_lt (by positivity) ht
  have htc : t - c_B ≠ 0 := norm_ne_zero_iff.mp htc_pos.ne'
  let R : ℝ := 2 * Real.sqrt d * ℓ
  have hR : 0 ≤ R := by positivity
  have hsupp : tsupport (PotentialTheory.dyadicBump j a) ⊆ Metric.closedBall c_B R := by
    intro y hy
    rw [mem_closedBall]
    exact Metric.dist_le_two_mul_sqrt_mul_of_mem_dilatedGridCube
      (subset_closure (interior_subset
        (PotentialTheory.tsupport_dyadicBump_subset_interior_dilatedGridCube j a hy)))
      (subset_closure hc_B)
  have ht_far : 2 * (d : ℝ) * R < ‖t - c_B‖ := by
    calc
      2 * (d : ℝ) * R = 4 * (d : ℝ) * Real.sqrt d * ℓ := by dsimp [R]; ring
      _ < 8 * (d : ℝ) * Real.sqrt d * ℓ := by nlinarith
      _ < ‖t - c_B‖ := ht
  let term : MultiIndex d → ℝ := fun α ↦
    PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B α *
      PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c_B)
  have hsum_all : HasSum term
      (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t) :=
    PotentialTheory.hasSum_vitushkinLocalization_taylor hd
      (PotentialTheory.contDiff_dyadicBump (k := 1) j a).continuous
      (PotentialTheory.hasCompactSupport_dyadicBump j a)
      (hf.of_le (by norm_num)) hR hsupp ht_far
  have hsum_tail : HasSum (fun α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d} ↦ term α.1)
      (PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
        localMultipoleApprox d (PotentialTheory.dyadicBump j a) f c_B t) := by
    have heq_sub :
        PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t =
          (∑ α ∈ lowDegMultiIndexFinset d, term α) +
            ∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d}, term α.1 := by
      rw [← hsum_all.tsum_eq]
      exact (hsum_all.summable.sum_add_tsum_subtype_compl (lowDegMultiIndexFinset d)).symm
    rw [sum_lowDegMultiIndexFinset_eq_localMultipoleApprox] at heq_sub
    have htsum_eq :
        (∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d}, term α.1) =
          PotentialTheory.vitushkinLocalization d (PotentialTheory.dyadicBump j a) f t -
            localMultipoleApprox d (PotentialTheory.dyadicBump j a) f c_B t := by
      linarith
    rw [← htsum_eq]
    exact (hsum_all.summable.subtype _).hasSum
  let q : ℝ := 4 * (d : ℝ) * Real.sqrt d * ℓ / ‖t - c_B‖
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q < 1 / 2 := by
    dsimp [q, ℓ]
    rw [div_lt_div_iff₀ htc_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [ht]
  let L_val : ℝ := Metric.modulusLipSeminorm ω f
  have hL : 0 ≤ L_val := Metric.modulusLipSeminorm_nonneg ω f
  have hωℓ : 0 ≤ ω ℓ := hω.nonneg hℓ.le
  let M_maj : ℝ := C_coeff * cG * (2 : ℝ) ^ (d - 2) * L_val * ω ℓ * 4 * q ^ d
  have hmaj_sum : HasSum
      (fun α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d} ↦
        M_maj * (1 / 2 : ℝ) ^ α.1.degree)
      (M_maj * ∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
        (1 / 2 : ℝ) ^ α.1.degree) := by
    have hs_all : Summable (fun α : MultiIndex d ↦ (1 / 2 : ℝ) ^ α.degree) :=
      PotentialTheory.summable_multiIndex_geom_degree (by norm_num) (by norm_num)
    exact (hs_all.subtype _).hasSum.mul_left M_maj
  have hterm_le : ∀ α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
      ‖term α.1‖ ≤ M_maj * (1 / 2 : ℝ) ^ α.1.degree := by
    rintro ⟨α, hα_not⟩
    have hdeg_ge : 2 ≤ α.degree := by
      have hnot_le : ¬ α.degree ≤ 1 := by rwa [mem_lowDegMultiIndexFinset_iff] at hα_not
      omega
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, MultiIndex.degree_zero] at hdeg_ge
      omega
    have hc := hcoeff_bound ω hω f hf hcf hf_lip j a c_B hc_B α
    have hk := PotentialTheory.norm_euclideanPartialDeriv_newtonianKernel_le hd htc α
    have hfac_pos : (0 : ℝ) < (α.factorial : ℝ) := Nat.cast_pos.mpr (MultiIndex.factorial_pos α)
    have hq_eq : (2 * Real.sqrt d * ℓ) * (2 * (d : ℝ) / ‖t - c_B‖) = q := by
      dsimp [q]; ring
    have hq_pow_split : q ^ (α.degree + d - 2) ≤ 4 * q ^ d * (1 / 2 : ℝ) ^ α.degree := by
      have hexp : α.degree + d - 2 = d + (α.degree - 2) := by omega
      rw [hexp, pow_add]
      have hsub_le : q ^ (α.degree - 2) ≤ (1 / 2 : ℝ) ^ (α.degree - 2) :=
        pow_le_pow_left₀ hq0 hq_half.le _
      have hhalf_eq : (1 / 2 : ℝ) ^ (α.degree - 2) = 4 * (1 / 2 : ℝ) ^ α.degree := by
        have h1 : α.degree = (α.degree - 2) + 2 := by omega
        conv_rhs => rw [h1, pow_add]
        ring
      calc
        q ^ d * q ^ (α.degree - 2) ≤ q ^ d * (4 * (1 / 2 : ℝ) ^ α.degree) :=
          mul_le_mul_of_nonneg_left (hsub_le.trans_eq hhalf_eq) (pow_nonneg hq0 d)
        _ = 4 * q ^ d * (1 / 2 : ℝ) ^ α.degree := by ring
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    calc
      |PotentialTheory.vitushkinCoeff d (PotentialTheory.dyadicBump j a) f c_B α| *
          ‖PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c_B)‖
          ≤ ((C_coeff / (α.factorial : ℝ)) * L_val * ω ℓ * R ^ (α.degree + d - 2)) *
              (cG * ((2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
                (2 * (d : ℝ) / ‖t - c_B‖) ^ (α.degree + d - 2))) :=
            mul_le_mul hc hk (norm_nonneg _) (by positivity)
      _ = C_coeff * cG * (2 : ℝ) ^ (d - 2) * L_val * ω ℓ * q ^ (α.degree + d - 2) := by
            have hfac_cancel :
                (C_coeff / (α.factorial : ℝ)) * (α.factorial : ℝ) = C_coeff :=
              div_mul_cancel₀ C_coeff hfac_pos.ne'
            have hR_prod :
                R ^ (α.degree + d - 2) * (2 * (d : ℝ) / ‖t - c_B‖) ^ (α.degree + d - 2) =
                  q ^ (α.degree + d - 2) := by
              rw [← mul_pow, hq_eq]
            calc
              ((C_coeff / (α.factorial : ℝ)) * L_val * ω ℓ * R ^ (α.degree + d - 2)) *
                  (cG * ((2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
                    (2 * (d : ℝ) / ‖t - c_B‖) ^ (α.degree + d - 2)))
                  = ((C_coeff / (α.factorial : ℝ)) * (α.factorial : ℝ)) * cG *
                      (2 : ℝ) ^ (d - 2) * L_val * ω ℓ *
                      (R ^ (α.degree + d - 2) *
                        (2 * (d : ℝ) / ‖t - c_B‖) ^ (α.degree + d - 2)) := by
                      ring
              _ = C_coeff * cG * (2 : ℝ) ^ (d - 2) * L_val * ω ℓ * q ^ (α.degree + d - 2) := by
                      rw [hfac_cancel, hR_prod]
      _ ≤ C_coeff * cG * (2 : ℝ) ^ (d - 2) * L_val * ω ℓ *
            (4 * q ^ d * (1 / 2 : ℝ) ^ α.degree) := by
            gcongr
      _ = M_maj * (1 / 2 : ℝ) ^ α.degree := by
            dsimp [M_maj]; ring
  have htsum_sub_le :
      (∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
        (1 / 2 : ℝ) ^ α.1.degree) ≤ (2 : ℝ) ^ d := by
    have hs_all : Summable (fun α : MultiIndex d ↦ (1 / 2 : ℝ) ^ α.degree) :=
      PotentialTheory.summable_multiIndex_geom_degree (by norm_num) (by norm_num)
    have hle :
        (∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
          (1 / 2 : ℝ) ^ α.1.degree) ≤
          ∑' α : MultiIndex d, (1 / 2 : ℝ) ^ α.degree :=
      hs_all.tsum_subtype_le (f := fun α : MultiIndex d ↦ (1 / 2 : ℝ) ^ α.degree)
        {α : MultiIndex d | α ∉ lowDegMultiIndexFinset d} (fun _ ↦ by positivity)
    have heq : (∑' α : MultiIndex d, (1 / 2 : ℝ) ^ α.degree) = (2 : ℝ) ^ d := by
      rw [(PotentialTheory.hasSum_multiIndex_geom_degree (d := d)
        (by norm_num) (by norm_num)).tsum_eq]
      norm_num
    exact hle.trans_eq heq
  have hnorm_sum : Summable fun α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d} ↦
      ‖term α.1‖ :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [← Real.norm_eq_abs, ← hsum_tail.tsum_eq]
  calc
    ‖∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d}, term α.1‖
        ≤ ∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d}, ‖term α.1‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
          M_maj * (1 / 2 : ℝ) ^ α.1.degree :=
        hnorm_sum.tsum_le_tsum hterm_le hmaj_sum.summable
    _ = M_maj * ∑' α : {α : MultiIndex d // α ∉ lowDegMultiIndexFinset d},
          (1 / 2 : ℝ) ^ α.1.degree :=
        tsum_mul_left
    _ ≤ M_maj * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left htsum_sub_le (by positivity)
    _ ≤ C_rem * L_val * ω ℓ * q ^ d := by
          dsimp [M_maj, C_rem]
          have : 0 ≤ L_val * ω ℓ * q ^ d := by positivity
          nlinarith

end FarFieldRemainder

end Papers.arxiv_2508_02798

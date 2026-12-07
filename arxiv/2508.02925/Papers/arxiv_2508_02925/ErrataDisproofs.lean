module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02925.LognormalRPDE

/-!
# Source Discrepancy Counterexample and Sharp Repair (`arXiv:2508.02925`)

This module formalizes a compiling counterexample and exact repair for the inter-level tolerance
ratio prefactor in `problem_MLQMC.tex` (Section 3.3, line 279):

- For the deterministic adaptive mesh-size function
  $h_k(\mathbf{x}) = \mathrm{TOL}_k^{1/p} \rho_0(\mathbf{x})^{-1/(p+d)} / Z_0^{1/p}$ with
  $Z_0 = \int_{\mathcal{D}} \rho_0(\mathbf{x})^{d/(p+d)}\,\mathrm{d}\mathbf{x}$ and inter-level
  ratio $C := \mathrm{TOL}_{k-1} / \mathrm{TOL}_k = 2$ (where $\mathrm{TOL}_k = 2^{-k-2}$), we have
  $h_k(\mathbf{x})^p - h_{k-1}(\mathbf{x})^p =
  \mathrm{TOL}_k (1 - C) \rho_0(\mathbf{x})^{-p/(p+d)} / Z_0 =
  -\mathrm{TOL}_k \rho_0(\mathbf{x})^{-p/(p+d)} / Z_0$ (and $h_{k-1}^p - h_k^p$ has prefactor
  $\mathrm{TOL}_k (C - 1) = +\mathrm{TOL}_k$).
- Line 279 of `problem_MLQMC.tex` writes the prefactor as $\mathrm{TOL}_k (C^{-1} - 1) =
  -\frac{1}{2}\mathrm{TOL}_k$, which is off by a factor of $2$ (arising from inverting the ratio
  definition $C = \mathrm{TOL}_{k-1}/\mathrm{TOL}_k = 2$).

## Main declarations

- `Papers.arxiv_2508_02925.integral_rho_mul_adaptiveMeshFunction_sub_eq`:
  exact repaired identity with prefactor $\mathrm{TOL}_k (1 - C)$.
- `Papers.arxiv_2508_02925.integral_rho_mul_adaptiveMeshFunction_sub_symm_eq`:
  exact repaired identity for $h_{k-1}^p - h_k^p$ with prefactor $\mathrm{TOL}_k (C - 1)$.
- `Papers.arxiv_2508_02925.disproof_adaptiveMesh_level_diff_inv_ratio_prefactor`:
  concrete compiling disproof on the 2-D slit domain $\mathcal{D} = (-1, 1) \times (-1, 0)$ with
  $p = 1$, $d = 2$, $\mathrm{TOL}_k = 2^{-k-2}$, and $C = 2$.

## Source correspondence

- `problem_MLQMC.tex`: line 279 (Section 3.3).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory Set

namespace Papers.arxiv_2508_02925

private lemma adaptiveMeshFunction_rpow_p {d : ℕ} {tolk p dReal Z₀ : ℝ}
    (htolk : 0 ≤ tolk) (hp : 0 < p) (hZ₀ : 0 < Z₀)
    {ρ₀ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hρ₀ : 0 < ρ₀ x) :
    (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p =
      (tolk / Z₀) * ρ₀ x ^ (-(p / (p + dReal))) := by
  rw [adaptiveMeshFunction_def,
    Real.mul_rpow (Real.rpow_nonneg htolk _)
      (div_nonneg (Real.rpow_nonneg hρ₀.le _) (Real.rpow_nonneg hZ₀.le _)),
    Real.div_rpow (Real.rpow_nonneg hρ₀.le _) (Real.rpow_nonneg hZ₀.le _),
    ← Real.rpow_mul htolk, ← Real.rpow_mul hρ₀.le, ← Real.rpow_mul hZ₀.le,
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one]
  have he : -(1 / (p + dReal)) * p = -(p / (p + dReal)) := by ring
  rw [he]
  ring

/-- **Repaired Inter-Level Adaptive Mesh Difference Identity**: when
$\mathrm{TOL}_{k-1} = C \cdot \mathrm{TOL}_k$,
$\int_{\mathcal{D}} \rho(\mathbf{x})\,(h_k(\mathbf{x})^p - h_{k-1}(\mathbf{x})^p)\,
\mathrm{d}\mathbf{x} = \mathrm{TOL}_k (1 - C) \int_{\mathcal{D}} \rho(\mathbf{x})\,
\frac{\rho_0(\mathbf{x})^{-p/(p+d)}}{Z_0}\,\mathrm{d}\mathbf{x}$. -/
theorem integral_rho_mul_adaptiveMeshFunction_sub_eq
    {d : ℕ} {D : Set (Fin d → ℝ)} (hD : MeasurableSet D)
    {tolk C p dReal Z₀ : ℝ} (htolk : 0 ≤ tolk) (hC : 0 ≤ C) (hp : 0 < p)
    (hZ₀ : 0 < Z₀) {ρ ρ₀ : (Fin d → ℝ) → ℝ} (hρ₀ : ∀ x ∈ D, 0 < ρ₀ x) :
    ∫ x in D, ρ x * ((adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p) =
      tolk * (1 - C) * ∫ x in D, ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀) := by
  have hcongr :
      (∫ x in D, ρ x * ((adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p)) =
      ∫ x in D, (tolk * (1 - C)) * (ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [adaptiveMeshFunction_rpow_p htolk hp hZ₀ (hρ₀ x hx),
      adaptiveMeshFunction_rpow_p (mul_nonneg hC htolk) hp hZ₀ (hρ₀ x hx)]
    ring
  rw [hcongr, integral_const_mul]

/-- **Repaired Sign-Convention Variant** for
$Q_k - Q_{k-1} = (Q - Q_{k-1}) - (Q - Q_k) \simeq
\int_{\mathcal{D}} \rho(\mathbf{x})\,(h_{k-1}(\mathbf{x})^p - h_k(\mathbf{x})^p)\,
\mathrm{d}\mathbf{x}$: the exact prefactor is $\mathrm{TOL}_k (C - 1)$. -/
theorem integral_rho_mul_adaptiveMeshFunction_sub_symm_eq
    {d : ℕ} {D : Set (Fin d → ℝ)} (hD : MeasurableSet D)
    {tolk C p dReal Z₀ : ℝ} (htolk : 0 ≤ tolk) (hC : 0 ≤ C) (hp : 0 < p)
    (hZ₀ : 0 < Z₀) {ρ ρ₀ : (Fin d → ℝ) → ℝ} (hρ₀ : ∀ x ∈ D, 0 < ρ₀ x) :
    ∫ x in D, ρ x * ((adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p) =
      tolk * (C - 1) * ∫ x in D, ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀) := by
  have hcongr :
      (∫ x in D, ρ x * ((adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p)) =
      ∫ x in D, (tolk * (C - 1)) * (ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [adaptiveMeshFunction_rpow_p htolk hp hZ₀ (hρ₀ x hx),
      adaptiveMeshFunction_rpow_p (mul_nonneg hC htolk) hp hZ₀ (hρ₀ x hx)]
    ring
  rw [hcongr, integral_const_mul]

/-- **Compiling Counterexample (`problem_MLQMC.tex`, line 279)**: on the 2-D slit domain
$\mathcal{D} = (-1, 1) \times (-1, 0)$ with bilinear $Q_1$ elements ($p = 1$, $d = 2$),
$\mathrm{TOL}_k = 2^{-k-2}$, $C = \mathrm{TOL}_{k-1}/\mathrm{TOL}_k = 2$, and constant error
densities $\rho = \rho_0 \equiv 1$, the stated prefactor $\mathrm{TOL}_k (C^{-1} - 1)$ disagrees
with $\int_{\mathcal{D}} \rho(h_k^p - h_{k-1}^p)\,\mathrm{d}\mathbf{x}$ (and with
$\int_{\mathcal{D}} \rho(h_{k-1}^p - h_k^p)\,\mathrm{d}\mathbf{x}$) for every $k \ge 1$. -/
theorem disproof_adaptiveMesh_level_diff_inv_ratio_prefactor (k : ℕ) :
    let D : Set (Fin 2 → ℝ) :=
      Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Ioo (-1 : ℝ) 1 else Set.Ioo (-1 : ℝ) 0
    let p : ℝ := 1
    let dReal : ℝ := 2
    let tolk : ℝ := (2 : ℝ) ^ (-(k : ℤ) - 2)
    let tolkPrev : ℝ := (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ) - 2)
    let C : ℝ := 2
    let ρ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let ρ₀ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let Z₀ : ℝ := ∫ x in D, ρ₀ x ^ (dReal / (p + dReal))
    (1 ≤ k → tolkPrev / tolk = C) ∧
    (∫ x in D, ρ x * ((adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p)) ≠
      tolk * (C⁻¹ - 1) * ∫ x in D, ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀) ∧
    (∫ x in D, ρ x * ((adaptiveMeshFunction (C * tolk) p dReal Z₀ ρ₀ x) ^ p -
        (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ p)) ≠
      tolk * (C⁻¹ - 1) * ∫ x in D, ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀) := by
  intro D p dReal tolk tolkPrev C ρ ρ₀ Z₀
  have hD : MeasurableSet D :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  have hvolD : volume.real D = 2 := by
    rw [Measure.real]
    dsimp only [D]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Ioo]
    norm_num
  have hZ₀_eq : Z₀ = 2 := by
    simp only [Z₀, ρ₀, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, hvolD]
  have htolk_pos : 0 < tolk := zpow_pos zero_lt_two _
  have hInt_eq : (∫ x in D, ρ x * (ρ₀ x ^ (-(p / (p + dReal))) / Z₀)) = 1 := by
    simp only [ρ, ρ₀, Real.one_rpow, one_mul, setIntegral_const, smul_eq_mul, hvolD, hZ₀_eq]
    norm_num
  refine ⟨fun hk ↦ ?_, ?_, ?_⟩
  · have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk
    simp only [tolkPrev, tolk, C, hcast]
    rw [← zpow_sub₀ two_ne_zero]
    have hexp : -((k : ℤ) - 1) - 2 - (-(k : ℤ) - 2) = 1 := by ring
    rw [hexp, zpow_one]
  · rw [integral_rho_mul_adaptiveMeshFunction_sub_eq hD htolk_pos.le (by norm_num [C])
      (by norm_num [p]) (by norm_num [hZ₀_eq]) (fun _ _ ↦ by norm_num [ρ₀]),
      hInt_eq, mul_one, mul_one]
    dsimp only [C]
    intro heq
    linarith
  · rw [integral_rho_mul_adaptiveMeshFunction_sub_symm_eq hD htolk_pos.le (by norm_num [C])
      (by norm_num [p]) (by norm_num [hZ₀_eq]) (fun _ _ ↦ by norm_num [ρ₀]),
      hInt_eq, mul_one, mul_one]
    dsimp only [C]
    intro heq
    linarith

end Papers.arxiv_2508_02925

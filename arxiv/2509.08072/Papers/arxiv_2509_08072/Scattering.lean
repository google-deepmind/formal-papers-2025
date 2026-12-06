module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.ForceBootstrap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Large-Time Asymptotic Scattering for Classical Vlasov Solutions (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) forward-free-flow scattering theory for classical solutions
of the short-range relativistic and non-relativistic Vlasov equations with repaired
$(1 + t)^{-(\alpha - 1)}$ $L^1$ convergence rate.

## Main declarations

- Interpolated scattering wave operator (`(4.5)`):
  `interpScatteringWaveOp`, `contDiff_interpScatteringWaveOp`, `fderiv_interpScatteringWaveOp`,
  `norm_fderiv_interpScatteringWaveOp_sub_id_le`,
  `norm_fderiv_interpScatteringWaveOp_sub_id_le_half`, `bijective_interpScatteringWaveOp`,
  `abs_det_fderiv_interpScatteringWaveOp_ge`, `integrable_comp_interpScatteringWaveOp`,
  `integral_comp_interpScatteringWaveOp_le`.
- Uniform inverse wave-operator convergence and pointwise scattering:
  `norm_finiteWaveOpInv_sub_limitingWaveOpInv_le`, `tendstoUniformly_finiteWaveOpInv_atTop`,
  `continuous_limitingWaveOp`, `tendsto_charFlow_scattering_atTop`,
  `tendsto_scatteredDist_pointwise`.
- Repaired Theorem 1.2 (Section 4.2):
  `scatteringRateConst`, `scatteringRateConst_pos`, `scatteringProfile_nonneg`,
  `integrable_scatteringProfile`, `integrable_scatteredDist`,
  `integral_abs_scatteredDist_sub_scatteringProfile_le`,
  `integral_abs_scatteredDist_sub_scatteringProfile_le_alpha`,
  `scattering_of_isClassicalVlasovSol`, `scattering_of_isSmallInitialData`.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Theorem 1.2: large-time scattering of characteristics and distributions along the
  forward free flow.
- Section 4.2 (`(4.5)`): interpolated wave-operator
  method for the $L^1$ scattering convergence estimate.

## Formalization notes

In Theorem 1.2, the source displays an $O((1 + t)^{-\alpha})$ $L^1$ convergence
rate inherited from eq. `(3.10)`; because
the sharp decay of $\|\mathcal{W}_c(t) - \mathcal{W}_c^+\|_{L^\infty}$ under
$(1 + t)^{-(\alpha + 1)}$ force decay is $O((1 + t)^{-(\alpha - 1)})$, Theorem 1.2 is formalized
with the repaired rate $(1 + t)^{-(\alpha - 1)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Interpolated Scattering Wave Operator $\mathcal{W}_c^\theta(t)$ -/

section InterpWaveOperator

/-- Linear interpolation
$\mathcal{W}_c^\theta(t) = \theta \mathcal{W}_c^+ + (1 - \theta) \mathcal{W}_c(t)$
between the finite-time and limiting classical wave operators. -/
@[expose, nolint defsWithUnderscore]
def interpScatteringWaveOp (c : WithTop ℝ) (E : ℝ → E3 → E3) (t θ : ℝ)
    (z : E3 × E3) : E3 × E3 :=
  θ • limitingWaveOp c E z + (1 - θ) • finiteWaveOp c E t z

lemma interpScatteringWaveOp_def (c : WithTop ℝ) (E : ℝ → E3 → E3) (t θ : ℝ) :
    interpScatteringWaveOp c E t θ =
      fun z ↦ θ • limitingWaveOp c E z + (1 - θ) • finiteWaveOp c E t z := rfl

@[simp, grind =] lemma interpScatteringWaveOp_apply (c : WithTop ℝ) (E : ℝ → E3 → E3)
    (t θ : ℝ) (z : E3 × E3) :
    interpScatteringWaveOp c E t θ z =
      θ • limitingWaveOp c E z + (1 - θ) • finiteWaveOp c E t z := rfl

@[grind =] lemma interpScatteringWaveOp_zero (c : WithTop ℝ) (E : ℝ → E3 → E3) (t : ℝ)
    (z : E3 × E3) :
    interpScatteringWaveOp c E t 0 z = finiteWaveOp c E t z := by simp

@[grind =] lemma interpScatteringWaveOp_one (c : WithTop ℝ) (E : ℝ → E3 → E3) (t : ℝ)
    (z : E3 × E3) :
    interpScatteringWaveOp c E t 1 z = limitingWaveOp c E z := by simp

/-- Phase-space $C^1$ regularity (`ContDiff ℝ 1`) of `interpScatteringWaveOp c E t θ` for
$1 \le c$ and $1 < \alpha$. -/
theorem contDiff_interpScatteringWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E)
    (t θ : ℝ) :
    ContDiff ℝ 1 (interpScatteringWaveOp c E t θ) := by
  rw [interpScatteringWaveOp_def]
  exact ((contDiff_limitingWaveOp hc hα hE).const_smul θ).add
    ((contDiff_finiteWaveOp hE.isCompactBoundedForceField c t).const_smul (1 - θ))

/-- Explicit Fréchet derivative of `interpScatteringWaveOp c E t θ` as the affine combination of
$D\mathcal{W}_c^+$ and $D\mathcal{W}_c(t)$. -/
theorem fderiv_interpScatteringWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E)
    (t θ : ℝ) (z : E3 × E3) :
    fderiv ℝ (interpScatteringWaveOp c E t θ) z =
      θ • fderiv ℝ (limitingWaveOp c E) z + (1 - θ) • fderiv ℝ (finiteWaveOp c E t) z := by
  have hd1 := ((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero z).hasFDerivAt
  have hd2 := ((contDiff_finiteWaveOp hE.isCompactBoundedForceField c t).differentiable
    one_ne_zero z).hasFDerivAt
  exact ((hd1.const_smul θ).add (hd2.const_smul (1 - θ))).fderiv

/-- Uniform Jacobian perturbation bound for `interpScatteringWaveOp c E t θ` when
$\theta \in [0, 1]$, $t \ge 0$, $1 \le c$, $1 < \alpha$, and $\eta_0 \le \alpha$:
$\|D_{(x, p)}\mathcal{W}_c^\theta(t)(z) - I\| \le C_W(\alpha)\,\eta_0$. -/
theorem norm_fderiv_interpScatteringWaveOp_sub_id_le {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (z : E3 × E3) :
    ‖fderiv ℝ (interpScatteringWaveOp c E t θ) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤
      waveOpDerivConst α * η₀ := by
  let Z := E3 × E3
  rw [fderiv_interpScatteringWaveOp hc hα hE t θ z]
  have hsplit : θ • fderiv ℝ (limitingWaveOp c E) z +
        (1 - θ) • fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ Z =
      θ • (fderiv ℝ (limitingWaveOp c E) z - ContinuousLinearMap.id ℝ Z) +
        (1 - θ) • (fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ Z) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, add_sub_cancel, one_smul]
  rw [hsplit]
  have h1 := norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hE z
  have h2 := norm_fderiv_finiteWaveOp_sub_id_le hc hα hη hE ht z
  calc ‖θ • (fderiv ℝ (limitingWaveOp c E) z - ContinuousLinearMap.id ℝ Z) +
          (1 - θ) • (fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ Z)‖
      ≤ ‖θ • (fderiv ℝ (limitingWaveOp c E) z - ContinuousLinearMap.id ℝ Z)‖ +
          ‖(1 - θ) • (fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ Z)‖ :=
        norm_add_le _ _
    _ = θ * ‖fderiv ℝ (limitingWaveOp c E) z - ContinuousLinearMap.id ℝ Z‖ +
          (1 - θ) * ‖fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ Z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1,
          Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
    _ ≤ θ * (waveOpDerivConst α * η₀) + (1 - θ) * (waveOpDerivConst α * η₀) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hθ.1)
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ.2))
    _ = waveOpDerivConst α * η₀ := by ring

/-- Smallness specialization $\|D_{(x, p)}\mathcal{W}_c^\theta(t)(z) - I\| \le 1/2$ under
`waveOpDerivConst α * η₀ ≤ 1 / 2`. -/
theorem norm_fderiv_interpScatteringWaveOp_sub_id_le_half {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (z : E3 × E3) :
    ‖fderiv ℝ (interpScatteringWaveOp c E t θ) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤
      1 / 2 :=
  (norm_fderiv_interpScatteringWaveOp_sub_id_le hc hα hη hE ht hθ z).trans hsmall

private lemma bijective_of_fderiv_sub_id_le_half {Φ : (E3 × E3) → (E3 × E3)}
    (hΦ : ContDiff ℝ 1 Φ)
    (hbound : ∀ z, ‖fderiv ℝ Φ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2) :
    Function.Bijective Φ := by
  let Z := E3 × E3
  let R : Z → Z := fun w ↦ Φ w - w
  have hR_cd : ContDiff ℝ 1 R := hΦ.sub contDiff_id
  have hR_lip : LipschitzWith (1 / 2 : ℝ≥0) R := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (fun w ↦ hR_cd.differentiable one_ne_zero w) fun w ↦ ?_
    have hfd : fderiv ℝ R w = fderiv ℝ Φ w - ContinuousLinearMap.id ℝ Z :=
      ((hΦ.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, hfd]; norm_num
    exact hbound w
  constructor
  · intro w₁ w₂ hw
    have hR_eq : R w₁ - R w₂ = -(w₁ - w₂) := by simp only [R, hw]; abel
    have hnorm : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := calc
      ‖w₁ - w₂‖ = ‖R w₁ - R w₂‖ := by rw [hR_eq, norm_neg]
      _ ≤ (1 / 2 : ℝ≥0) * ‖w₁ - w₂‖ := by simpa [dist_eq_norm] using hR_lip.dist_le_mul w₁ w₂
      _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w₁ - w₂)]))
  · intro z
    let T : Z → Z := fun w ↦ z - R w
    have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      have hsub : T w₁ - T w₂ = -(R w₁ - R w₂) := by simp only [T]; abel
      rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]; exact hR_lip.dist_le_mul w₁ w₂
    refine ⟨hT_contr.fixedPoint T, ?_⟩
    have hfix : z - R (hT_contr.fixedPoint T) = hT_contr.fixedPoint T :=
      hT_contr.fixedPoint_isFixedPt
    dsimp only [R] at hfix
    calc Φ (hT_contr.fixedPoint T)
        = (hT_contr.fixedPoint T - (z - (Φ (hT_contr.fixedPoint T) -
            hT_contr.fixedPoint T))) + z := by abel
      _ = z := by rw [hfix]; simp

/-- Global bijectivity of `interpScatteringWaveOp c E t θ` on $\mathbb{R}^3 \times \mathbb{R}^3$
for $\theta \in [0, 1]$, $t \ge 0$, $1 \le c$, $1 < \alpha$, $\eta_0 \le \alpha$, and
`waveOpDerivConst α * η₀ ≤ 1 / 2`. -/
theorem bijective_interpScatteringWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Function.Bijective (interpScatteringWaveOp c E t θ) :=
  bijective_of_fderiv_sub_id_le_half (contDiff_interpScatteringWaveOp hc hα hE t θ)
    (norm_fderiv_interpScatteringWaveOp_sub_id_le_half hc hα hη hsmall hE ht hθ)

private lemma abs_det_clm_le (M : (E3 × E3) →L[ℝ] (E3 × E3)) :
    |LinearMap.det ((M : (E3 × E3) →L[ℝ] (E3 × E3)) : (E3 × E3) →ₗ[ℝ] (E3 × E3))| ≤
      720 * ‖M‖ ^ 6 := by
  let Z := E3 × E3
  let bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let bZ := bE.prod bE
  let A := LinearMap.toMatrix bZ bZ ((M : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)
  rw [← LinearMap.det_toMatrix bZ]
  change |Matrix.det A| ≤ 720 * ‖M‖ ^ 6
  have hbZ_norm : ∀ j : Fin 3 ⊕ Fin 3, ‖bZ j‖ ≤ 1 := fun j ↦ by
    rcases j with k | k
    · rw [show bZ (Sum.inl k) = (bE k, 0) by simp [bZ], Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _)]
      exact le_of_eq ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 k)
    · rw [show bZ (Sum.inr k) = (0, bE k) by simp [bZ], Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg _)]
      exact le_of_eq ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 k)
  have hrepr_le : ∀ (v : Z) (i : Fin 3 ⊕ Fin 3), |bZ.repr v i| ≤ ‖v‖ := fun v i ↦ by
    rcases i with k | k
    · have hk : bZ.repr v (Sum.inl k) = v.1 k := by simp [bZ, bE]
      rw [hk]; exact (PiLp.norm_apply_le v.1 k).trans (norm_fst_le v)
    · have hk : bZ.repr v (Sum.inr k) = v.2 k := by simp [bZ, bE]
      rw [hk]; exact (PiLp.norm_apply_le v.2 k).trans (norm_snd_le v)
  have hA_le : ∀ i j : Fin 3 ⊕ Fin 3, |A i j| ≤ ‖M‖ := fun i j ↦ by
    rw [show A i j = bZ.repr (M (bZ j)) i from LinearMap.toMatrix_apply bZ bZ _ i j]
    calc |bZ.repr (M (bZ j)) i| ≤ ‖M (bZ j)‖ := hrepr_le _ i
      _ ≤ ‖M‖ * ‖bZ j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left (hbZ_norm j) (norm_nonneg M)
      _ = ‖M‖ := mul_one _
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin 3 ⊕ Fin 3), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 3 ⊕ Fin 3), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 3 ⊕ Fin 3), ‖M‖ ^ 6 := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, Finset.abs_prod]
        calc ∏ i : Fin 3 ⊕ Fin 3, |A (σ i) i|
            ≤ ∏ _i : Fin 3 ⊕ Fin 3, ‖M‖ := by gcongr with i; exact hA_le (σ i) i
          _ = ‖M‖ ^ 6 := by simp
    _ = 720 * ‖M‖ ^ 6 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
          Fintype.card_fin]
        norm_num

private lemma abs_det_ge_of_sub_id_le_half {L : (E3 × E3) →L[ℝ] (E3 × E3)}
    (hL : ‖L - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2) :
    (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((L : (E3 × E3) →L[ℝ] (E3 × E3)) : (E3 × E3) →ₗ[ℝ] (E3 × E3))| := by
  let Z := E3 × E3
  have hinj : Function.Injective (L : Z →ₗ[ℝ] Z) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnorm : ‖x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := calc
      ‖x‖ = ‖(ContinuousLinearMap.id ℝ Z - L) x‖ := by
          simp only [sub_apply, ContinuousLinearMap.id_apply]
          change ‖x‖ = ‖x - (L : Z →ₗ[ℝ] Z) x‖
          rw [hx, sub_zero]
      _ ≤ ‖ContinuousLinearMap.id ℝ Z - L‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖L - ContinuousLinearMap.id ℝ Z‖ * ‖x‖ := by rw [norm_sub_rev]
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    exact norm_eq_zero.mp (by linarith [norm_nonneg x])
  have hbij : Function.Bijective (L : Z →ₗ[ℝ] Z) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Z ≃ₗ[ℝ] Z := LinearEquiv.ofBijective (L : Z →ₗ[ℝ] Z) hbij
  let L_inv : Z →L[ℝ] Z := e.symm.toLinearMap.toContinuousLinearMap
  have hcomp : (L : Z →ₗ[ℝ] Z) ∘ₗ (L_inv : Z →ₗ[ℝ] Z) = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change L (e.symm x) = x
    exact e.apply_symm_apply x
  have hL_inv_norm : ‖L_inv‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x ↦ ?_
    have hLx : L (L_inv x) = x := LinearMap.congr_fun hcomp x
    have hstep : ‖L_inv x‖ ≤ ‖x‖ + (1 / 2 : ℝ) * ‖L_inv x‖ := by
      have hid : L_inv x = x + (ContinuousLinearMap.id ℝ Z - L) (L_inv x) := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, hLx]; abel
      calc ‖L_inv x‖ = ‖x + (ContinuousLinearMap.id ℝ Z - L) (L_inv x)‖ := by conv_lhs => rw [hid]
        _ ≤ ‖x‖ + ‖(ContinuousLinearMap.id ℝ Z - L) (L_inv x)‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖ContinuousLinearMap.id ℝ Z - L‖ * ‖L_inv x‖ :=
            add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
        _ = ‖x‖ + ‖L - ContinuousLinearMap.id ℝ Z‖ * ‖L_inv x‖ := by rw [norm_sub_rev]
        _ ≤ ‖x‖ + (1 / 2) * ‖L_inv x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    linarith
  have hdet_mul : |LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| *
      |LinearMap.det ((L_inv : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp, hcomp, LinearMap.det_id, abs_one]
  have hdet_inv_le : |LinearMap.det ((L_inv : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| ≤ 720 * 64 :=
    (abs_det_clm_le L_inv).trans <| by
      calc 720 * ‖L_inv‖ ^ 6 ≤ 720 * (2 : ℝ) ^ 6 := by gcongr
        _ = 720 * 64 := by norm_num
  rw [← one_div, div_le_iff₀ (by positivity)]
  calc 1 = |LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| *
        |LinearMap.det ((L_inv : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| := hdet_mul.symm
    _ ≤ |LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| * (720 * 64) :=
        mul_le_mul_of_nonneg_left hdet_inv_le (abs_nonneg _)

/-- Uniform lower bound $|\det D_{(x, p)}\mathcal{W}_c^\theta(t)(z)| \ge (720 \cdot 64)^{-1}$ on
the Jacobian determinant of the interpolated scattering wave operator. -/
theorem abs_det_fderiv_interpScatteringWaveOp_ge {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (z : E3 × E3) :
    (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((fderiv ℝ (interpScatteringWaveOp c E t θ) z :
        (E3 × E3) →L[ℝ] (E3 × E3)) : (E3 × E3) →ₗ[ℝ] (E3 × E3))| :=
  abs_det_ge_of_sub_id_le_half
    (norm_fderiv_interpScatteringWaveOp_sub_id_le_half hc hα hη hsmall hE ht hθ z)

private lemma jac_interpScatteringWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {h : E3 × E3 → ℝ} (hh_int : Integrable h volume) :
    Integrable (fun w : E3 × E3 ↦ |(fderiv ℝ (interpScatteringWaveOp c E t θ) w).det| •
        h (interpScatteringWaveOp c E t θ w)) volume ∧
      ∫ z : E3 × E3, h z = ∫ w : E3 × E3,
        |(fderiv ℝ (interpScatteringWaveOp c E t θ) w).det| •
          h (interpScatteringWaveOp c E t θ w) := by
  let Z := E3 × E3
  let Φ := interpScatteringWaveOp c E t θ
  have hΦ_cd := contDiff_interpScatteringWaveOp hc hα hE t θ
  have hΦ_bij := bijective_interpScatteringWaveOp hc hα hη hsmall hE ht hθ
  have hΦ_img : Φ '' Set.univ = Set.univ := Set.image_univ.trans hΦ_bij.2.range_eq
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure E3) (volume : Measure E3)
  have hdiff : ∀ w ∈ (Set.univ : Set Z), HasFDerivWithinAt Φ (fderiv ℝ Φ w) Set.univ w :=
    fun w _ ↦ (hΦ_cd.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ]
    refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := (volume : Measure Z))
      MeasurableSet.univ hdiff hΦ_bij.1.injOn h).mp ?_
    rwa [hΦ_img, integrableOn_univ]
  · have heq := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure Z))
      MeasurableSet.univ hdiff hΦ_bij.1.injOn h
    rwa [hΦ_img, setIntegral_univ, setIntegral_univ] at heq

private lemma comp_interpScatteringWaveOp_le_jac {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {h : E3 × E3 → ℝ} (hh_nn : ∀ z : E3 × E3, 0 ≤ h z)
    (w : E3 × E3) :
    h (interpScatteringWaveOp c E t θ w) ≤
      (720 * 64 : ℝ) * (|(fderiv ℝ (interpScatteringWaveOp c E t θ) w).det| •
        h (interpScatteringWaveOp c E t θ w)) := by
  let Φ := interpScatteringWaveOp c E t θ
  have hdet := abs_det_fderiv_interpScatteringWaveOp_ge hc hα hη hsmall hE ht hθ w
  rw [smul_eq_mul]
  calc h (Φ w) = (720 * 64 : ℝ) * ((720 * 64 : ℝ)⁻¹ * h (Φ w)) := by ring
    _ ≤ (720 * 64 : ℝ) * (|(fderiv ℝ Φ w).det| * h (Φ w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdet (hh_nn (Φ w))) (by norm_num)

/-- Pullback integrability of nonnegative measurable phase-space functions under
`interpScatteringWaveOp c E t θ`. -/
theorem integrable_comp_interpScatteringWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {h : E3 × E3 → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ z : E3 × E3, 0 ≤ h z) (hh_int : Integrable h volume) :
    Integrable (h ∘ interpScatteringWaveOp c E t θ) volume := by
  have hjac := (jac_interpScatteringWaveOp hc hα hη hsmall hE ht hθ hh_int).1
  have hmeas : Measurable (h ∘ interpScatteringWaveOp c E t θ) :=
    hh_meas.comp (contDiff_interpScatteringWaveOp hc hα hE t θ).continuous.measurable
  refine (hjac.const_mul (720 * 64 : ℝ)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (hh_nn _)]
  exact comp_interpScatteringWaveOp_le_jac hc hα hη hsmall hE ht hθ hh_nn w

/-- Change-of-variables $L^1$ upper bound
$\iint_{\mathbb{R}^6} h\bigl(\mathcal{W}_c^\theta(t)(w)\bigr)\,dw \le
720 \cdot 64 \iint_{\mathbb{R}^6} h(z)\,dz$ for nonnegative measurable $h \in L^1$. -/
theorem integral_comp_interpScatteringWaveOp_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {h : E3 × E3 → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ z : E3 × E3, 0 ≤ h z) (hh_int : Integrable h volume) :
    ∫ w : E3 × E3, h (interpScatteringWaveOp c E t θ w) ≤ 720 * 64 * ∫ z : E3 × E3, h z := by
  obtain ⟨hjac_int, hcov⟩ := jac_interpScatteringWaveOp hc hα hη hsmall hE ht hθ hh_int
  have hcomp_int := integrable_comp_interpScatteringWaveOp hc hα hη hsmall hE ht hθ
    hh_meas hh_nn hh_int
  calc ∫ w : E3 × E3, h (interpScatteringWaveOp c E t θ w)
      ≤ ∫ w : E3 × E3, (720 * 64 : ℝ) *
          (|(fderiv ℝ (interpScatteringWaveOp c E t θ) w).det| •
            h (interpScatteringWaveOp c E t θ w)) :=
        integral_mono hcomp_int (hjac_int.const_mul (720 * 64 : ℝ))
          (comp_interpScatteringWaveOp_le_jac hc hα hη hsmall hE ht hθ hh_nn)
    _ = 720 * 64 * ∫ w : E3 × E3, |(fderiv ℝ (interpScatteringWaveOp c E t θ) w).det| •
          h (interpScatteringWaveOp c E t θ w) := integral_const_mul _ _
    _ = 720 * 64 * ∫ z : E3 × E3, h z := by rw [← hcov]

end InterpWaveOperator

/-! ### 2. Uniform Inverse Convergence and Pointwise Scattering -/

section PointwiseScattering

/-- Uniform $(1 + t)^{-(\alpha - 1)}$ convergence rate of the inverse finite-time wave operator
$\mathcal{W}_c(t)^{-1}$ to $(\mathcal{W}_c^+)^{-1}$ for $t \ge 0$. -/
theorem norm_finiteWaveOpInv_sub_limitingWaveOpInv_le {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    (z : E3 × E3) :
    ‖finiteWaveOpInv c E t z - limitingWaveOpInv c E z‖ ≤
      2 * (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by
  let Z := E3 × E3
  let u := finiteWaveOpInv c E t z
  let v := limitingWaveOpInv c E z
  let R : Z → Z := fun w ↦ limitingWaveOp c E w - w
  have hR_cd : ContDiff ℝ 1 R := (contDiff_limitingWaveOp hc hα hE).sub contDiff_id
  have hR_lip : ‖R u - R v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hR_cd.differentiable one_ne_zero w) (fun w _ ↦ ?_) (mem_univ v) (mem_univ u)
    have hfd : fderiv ℝ R w = fderiv ℝ (limitingWaveOp c E) w - ContinuousLinearMap.id ℝ Z :=
      (((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero w).hasFDerivAt.sub
        (hasFDerivAt_id w)).fderiv
    rw [hfd]
    exact (norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hE w).trans hsmall
  have hdiff_eq : u - v = (limitingWaveOp c E u - finiteWaveOp c E t u) - (R u - R v) := by
    have hu : finiteWaveOp c E t u = z :=
      finiteWaveOp_finiteWaveOpInv hE.isCompactBoundedForceField c t z
    have hv : limitingWaveOp c E v = z :=
      limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE z
    dsimp only [R]; rw [hu, ← hv]; abel
  have hnorm_uv :
      ‖u - v‖ ≤ ‖finiteWaveOp c E t u - limitingWaveOp c E u‖ + (1 / 2 : ℝ) * ‖u - v‖ :=
    calc ‖u - v‖ = ‖(limitingWaveOp c E u - finiteWaveOp c E t u) - (R u - R v)‖ := by
          rw [hdiff_eq]
      _ ≤ ‖limitingWaveOp c E u - finiteWaveOp c E t u‖ + ‖R u - R v‖ := norm_sub_le _ _
      _ ≤ ‖finiteWaveOp c E t u - limitingWaveOp c E u‖ + (1 / 2 : ℝ) * ‖u - v‖ := by
          rw [norm_sub_rev]; exact add_le_add le_rfl hR_lip
  have hle : ‖u - v‖ ≤ 2 * ‖finiteWaveOp c E t u - limitingWaveOp c E u‖ := by linarith
  exact (hle.trans (mul_le_mul_of_nonneg_left
    (norm_finiteWaveOp_sub_limitingWaveOp_le hα hE c ht u) zero_le_two)).trans_eq (by ring)

/-- Uniform convergence $\mathcal{W}_c(t)^{-1} \to (\mathcal{W}_c^+)^{-1}$ on
$\mathbb{R}^3 \times \mathbb{R}^3$ as $t \to \infty$. -/
theorem tendstoUniformly_finiteWaveOpInv_atTop {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) :
    TendstoUniformly (finiteWaveOpInv c E) (limitingWaveOpInv c E) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let C := 2 * (4 / (α - 1) + 1 / α) * η₀
  have htend : Tendsto (fun t : ℝ ↦ C * (1 + t) ^ (-(α - 1))) atTop (𝓝 0) := by
    simpa [C] using ((tendsto_rpow_neg_atTop hα1).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).const_mul C
  filter_upwards [(tendsto_order.mp htend).2 ε hε, eventually_ge_atTop (0 : ℝ)] with t htε ht0 z
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_finiteWaveOpInv_sub_limitingWaveOpInv_le hc hα hη hsmall hE ht0 z).trans_lt htε

/-- Continuity of the limiting classical wave operator $\mathcal{W}_c^+$ on
$\mathbb{R}^3 \times \mathbb{R}^3$ for $1 < \alpha$ and every `c : WithTop ℝ`. -/
theorem continuous_limitingWaveOp {α η₀ : ℝ} (hα : 1 < α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) :
    Continuous (limitingWaveOp c E) :=
  (tendsto_finiteWaveOp_atTop hα hE c).continuous
    (Eventually.of_forall fun t ↦
      (contDiff_finiteWaveOp hE.isCompactBoundedForceField c t).continuous).frequently

/-- Pointwise convergence of the forward-free-translated characteristic flow
$(\mathcal{X}_c(t, 0, x, p) - t v_c(\mathcal{P}_c(t, 0, x, p)), \mathcal{P}_c(t, 0, x, p)) \to
\mathcal{W}_c^+(x, p)$ as $t \to \infty$. -/
theorem tendsto_charFlow_scattering_atTop {α η₀ : ℝ} (hα : 1 < α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) (x p : E3) :
    Tendsto (fun t ↦ (charX c E t 0 x p -
      t • KineticTransport.relativisticVelocity c (charP c E t 0 x p),
      charP c E t 0 x p)) atTop (𝓝 (limitingWaveOp c E (x, p))) := by
  simpa only [finiteWaveOp_apply, freeFlowInv_apply, charX_apply, charP_apply] using
    (tendsto_finiteWaveOp_atTop hα hE c).tendsto_at (x, p)

private lemma continuous_uncurry_of_isClassicalVlasovSol {c : WithTop ℝ} {β : ℝ} {w : E3 → ℝ}
    {f₀ : E3 → E3 → ℝ} {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f) :
    Continuous (Function.uncurry f₀) := by
  rw [show Function.uncurry f₀ = fun z : E3 × E3 ↦ f 0 z.1 z.2 from
    funext fun z ↦ (hf.init_eq z.1 z.2).symm]
  exact continuousOn_univ.mp <| hf.contDiffOn.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨le_rfl, mem_univ _⟩

/-- Pointwise convergence $f_c(t, x + t v_c(p), p) \to f_c^+(x, p)$ as $t \to \infty$ for every
classical Vlasov solution whose self-consistent force field satisfies `IsDecayingForceField`. -/
theorem tendsto_scatteredDist_pointwise {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ β : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {w : E3 → ℝ} {f₀ : E3 → E3 → ℝ} {f : ℝ → E3 → E3 → ℝ}
    (hf : IsClassicalVlasovSol c β w f₀ f)
    (hE : IsDecayingForceField α η₀ (selfForceField β w f)) (x p : E3) :
    Tendsto (fun t ↦ f t (x + t • KineticTransport.relativisticVelocity c p) p)
      atTop (𝓝 (scatteringProfile c (selfForceField β w f) f₀ (x, p))) := by
  have hcont := continuous_uncurry_of_isClassicalVlasovSol hf
  have hlim := ((hcont.tendsto (limitingWaveOpInv c (selfForceField β w f) (x, p))).comp
    ((tendstoUniformly_finiteWaveOpInv_atTop hc hα hη hsmall hE).tendsto_at (x, p)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [finiteWaveOpInv_apply, freeFlow_apply]
  dsimp only
  rw [← charX_apply, ← charP_apply, ← eq_charFlow_of_isClassicalVlasovSol hf ht]

end PointwiseScattering

/-! ### 3. Repaired $L^1$ Scattering Theorem -/

section ScatteringTheorem

/-- Explicit $\alpha$-dependent constant
$2 \cdot 720 \cdot 64 \cdot \bigl(\frac{4}{\alpha - 1} + \frac{1}{\alpha}\bigr)$
in the $L^1$ scattering convergence bound for $1 < \alpha$. -/
@[expose, nolint defsWithUnderscore] def scatteringRateConst (α : ℝ) : ℝ :=
  2 * (720 * 64) * (4 / (α - 1) + 1 / α)

lemma scatteringRateConst_def :
    scatteringRateConst = fun α ↦ 2 * (720 * 64) * (4 / (α - 1) + 1 / α) := rfl

@[simp, grind =] lemma scatteringRateConst_apply (α : ℝ) :
    scatteringRateConst α = 2 * (720 * 64) * (4 / (α - 1) + 1 / α) := rfl

/-- Strict positivity `0 < scatteringRateConst α` for `1 < α`. -/
lemma scatteringRateConst_pos {α : ℝ} (hα : 1 < α) : 0 < scatteringRateConst α := by
  rw [scatteringRateConst_apply]; have hα1 : 0 < α - 1 := sub_pos.mpr hα; positivity

/-- Nonnegativity of `scatteringProfile c E f₀` when `f₀` is everywhere nonnegative. -/
theorem scatteringProfile_nonneg (c : WithTop ℝ) (E : ℝ → E3 → E3) {f₀ : E3 → E3 → ℝ}
    (hf₀_nn : ∀ x p : E3, 0 ≤ f₀ x p) (z : E3 × E3) :
    0 ≤ scatteringProfile c E f₀ z :=
  hf₀_nn _ _

private def limitingWaveOpInvMeasurableEquiv {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) : (E3 × E3) ≃ᵐ (E3 × E3) where
  toFun := limitingWaveOpInv c E
  invFun := limitingWaveOp c E
  left_inv := limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE
  right_inv := limitingWaveOpInv_limitingWaveOp hc hα hη hsmall hE
  measurable_toFun := (contDiff_limitingWaveOpInv hc hα hη hsmall hE).continuous.measurable
  measurable_invFun := (contDiff_limitingWaveOp hc hα hE).continuous.measurable

/-- Global $L^1(\mathbb{R}^6)$ integrability of `scatteringProfile c E f₀` whenever
$f^0 \in L^1(\mathbb{R}^6)$, $1 \le c$, $1 < \alpha$, $\eta_0 \le \alpha$, and
$C_W(\alpha)\,\eta_0 \le 1/2$. -/
theorem integrable_scatteringProfile {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀_int : Integrable (Function.uncurry f₀) volume) :
    Integrable (scatteringProfile c E f₀) volume := by
  have hcomp : scatteringProfile c E f₀ = (Function.uncurry f₀) ∘ limitingWaveOpInv c E := by
    ext z; rfl
  rw [hcomp]
  exact ((measurePreserving_limitingWaveOpInv hc hα hη hsmall hE).integrable_comp_emb
    (limitingWaveOpInvMeasurableEquiv hc hα hη hsmall hE).measurableEmbedding).mpr hf₀_int

/-- Global $L^1(\mathbb{R}^6)$ integrability of the forward-free-translated classical Vlasov
solution $(x, p) \mapsto f_c(t, x + t v_c(p), p)$ for $t \ge 0$. -/
theorem integrable_scatteredDist {c : WithTop ℝ} {β : ℝ} {w : E3 → ℝ}
    {f₀ : E3 → E3 → ℝ} {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    (hf₀_int : Integrable (Function.uncurry f₀) volume) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : E3 × E3 ↦
      f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2) volume := by
  have heq : (fun z : E3 × E3 ↦
      f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2) =
      fun z : E3 × E3 ↦ Function.uncurry f₀
        (finiteWaveOpInv c (selfForceField β w f) t z) := by
    ext z
    dsimp only [Function.uncurry]
    rw [eq_charFlow_of_isClassicalVlasovSol hf ht, finiteWaveOpInv_apply, freeFlow_apply,
      charX_apply, charP_apply]
  rw [heq]
  exact (integrable_comp_finiteWaveOpInv_iff hf.isCompactBoundedForceField c t
    (Function.uncurry f₀)).mpr hf₀_int

private lemma grad_comp_finiteWaveOpInv_integrable_and_le {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    {f₀ : E3 → E3 → ℝ} (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_grad_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume) :
    Integrable (fun y : E3 × E3 ↦
        ‖fderiv ℝ (fun z : E3 × E3 ↦ Function.uncurry f₀ (finiteWaveOpInv c E t z)) y‖) volume ∧
      ∫ y : E3 × E3,
          ‖fderiv ℝ (fun z : E3 × E3 ↦ Function.uncurry f₀ (finiteWaveOpInv c E t z)) y‖ ≤
        2 * ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  let Z := E3 × E3
  let g : Z → ℝ := fun z ↦ Function.uncurry f₀ (finiteWaveOpInv c E t z)
  have hE_cb := hE.isCompactBoundedForceField
  have hg_cd : ContDiff ℝ 1 g := hf₀_cd.comp (contDiff_finiteWaveOpInv hE_cb c t)
  have hpt : ∀ y : Z, ‖fderiv ℝ g y‖ ≤
      2 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t y)‖ := fun y ↦ by
    have hfd := fderiv_comp y (hf₀_cd.differentiable one_ne_zero _)
      ((contDiff_finiteWaveOpInv hE_cb c t).differentiable one_ne_zero y)
    change fderiv ℝ g y = _ at hfd
    rw [hfd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (norm_fderiv_finiteWaveOpInv_le hc hα hη hsmall hE ht y)
        (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hrhs_int : Integrable
      (fun y : Z ↦ 2 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t y)‖) volume :=
    (integrable_comp_finiteWaveOpInv_iff hE_cb c t
      (fun q : Z ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)).mpr hf₀_grad_int |>.const_mul 2
  have hg_int : Integrable (fun y : Z ↦ ‖fderiv ℝ g y‖) volume :=
    hrhs_int.mono' (hg_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt y)
  refine ⟨hg_int, ?_⟩
  calc ∫ y : Z, ‖fderiv ℝ g y‖
      ≤ ∫ y : Z, 2 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t y)‖ :=
        integral_mono hg_int hrhs_int hpt
    _ = 2 * ∫ y : Z, ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t y)‖ :=
        integral_const_mul _ _
    _ = 2 * ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [integral_comp_finiteWaveOpInv hE_cb c t
          (fun q : Z ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)]

private lemma abs_sub_waveOp_le_ftc {α η₀ : ℝ} (hα : 1 < α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ)
    {t : ℝ} (ht : 0 ≤ t) {g : E3 × E3 → ℝ} (hg_cd : ContDiff ℝ 1 g) (w : E3 × E3) :
    |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)| ≤
      (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
        ∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (interpScatteringWaveOp c E t θ w)‖ := by
  let Z := E3 × E3
  let γ : ℝ → Z := fun θ ↦ interpScatteringWaveOp c E t θ w
  let v := limitingWaveOp c E w - finiteWaveOp c E t w
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ v θ := fun θ ↦ by
    have h1 := (hasDerivAt_id θ).smul_const (limitingWaveOp c E w)
    have h2 := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul_const
      (finiteWaveOp c E t w)
    refine (h1.add h2).congr_deriv ?_
    simp only [one_smul, zero_sub, neg_smul, v]; abel
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hcomp_deriv : ∀ θ : ℝ, HasDerivAt (fun θ' ↦ g (γ θ')) (fderiv ℝ g (γ θ) v) θ := fun θ ↦
    (hg_cd.differentiable one_ne_zero (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)
  have hderiv_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ g (γ θ) v) :=
    ((hg_cd.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hcomp_deriv θ) (hderiv_cont.intervalIntegrable 0 1)
  rw [show γ 1 = limitingWaveOp c E w from interpScatteringWaveOp_one c E t w,
    show γ 0 = finiteWaveOp c E t w from interpScatteringWaveOp_zero c E t w] at hftc
  have hG_int_θ : IntervalIntegrable (fun θ ↦ ‖fderiv ℝ g (γ θ)‖) volume 0 1 :=
    ((hg_cd.continuous_fderiv one_ne_zero).norm.comp hγ_cont).intervalIntegrable 0 1
  have hv_le : ‖v‖ ≤ (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by
    rw [show ‖v‖ = ‖finiteWaveOp c E t w - limitingWaveOp c E w‖ from norm_sub_rev _ _]
    exact norm_finiteWaveOp_sub_limitingWaveOp_le hα hE c ht w
  calc |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)|
      = ‖∫ θ in (0 : ℝ)..1, fderiv ℝ g (γ θ) v‖ := by rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (γ θ)‖ * ‖v‖ :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun θ _ ↦ ContinuousLinearMap.le_opNorm _ _)
          (hG_int_θ.mul_const ‖v‖)
    _ = (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (γ θ)‖) * ‖v‖ := intervalIntegral.integral_mul_const _ _
    _ ≤ (∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (γ θ)‖) *
          ((4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1))) :=
        mul_le_mul_of_nonneg_left hv_le (intervalIntegral.integral_nonneg zero_le_one
          fun _ _ ↦ norm_nonneg _)
    _ = (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (γ θ)‖ := by ring

/-- Repaired $L^1(\mathbb{R}^6)$ scattering convergence estimate for classical Vlasov solutions
whose self-consistent force field obeys `IsDecayingForceField α η₀`:
$\|f_c(t, x + t v_c(p), p) - f_c^+(x, p)\|_{L^1_{x, p}} \le
C_{\mathrm{scat}}(\alpha)\,\eta_0\,(1 + t)^{-(\alpha - 1)}\,\|D_{(x, p)} f^0\|_{L^1_{x, p}}$
for all $t \ge 0$. -/
theorem integral_abs_scatteredDist_sub_scatteringProfile_le {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ β : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {w : E3 → ℝ} {f₀ : E3 → E3 → ℝ}
    (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (Function.uncurry f₀) volume)
    (hf₀_grad_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    (hE : IsDecayingForceField α η₀ (selfForceField β w f)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : E3 × E3,
      |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
        scatteringProfile c (selfForceField β w f) f₀ z| ≤
      scatteringRateConst α * η₀ * (1 + t) ^ (-(α - 1)) *
        ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  let Z := E3 × E3
  let E := selfForceField β w f
  have hE_cb := hE.isCompactBoundedForceField
  let g : Z → ℝ := fun z ↦ Function.uncurry f₀ (finiteWaveOpInv c E t z)
  have hg_cd : ContDiff ℝ 1 g := hf₀_cd.comp (contDiff_finiteWaveOpInv hE_cb c t)
  have heq_f : ∀ z : Z,
      f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 = g z := fun z ↦ by
    dsimp only [g, Function.uncurry]
    rw [eq_charFlow_of_isClassicalVlasovSol hf ht, finiteWaveOpInv_apply, freeFlow_apply,
      charX_apply, charP_apply]
  have heq_sub : (fun z : Z ↦ |g z - scatteringProfile c E f₀ z|) ∘ limitingWaveOp c E =
      fun w : Z ↦ |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)| := by
    ext w
    dsimp only [Function.comp_apply, scatteringProfile_apply, g, Function.uncurry]
    rw [limitingWaveOpInv_limitingWaveOp hc hα hη hsmall hE w,
      finiteWaveOpInv_finiteWaveOp hE_cb c t w]
  have hcov_W : ∫ z : Z, |g z - scatteringProfile c E f₀ z| =
      ∫ w : Z, |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)| := by
    have heq := (measurePreserving_limitingWaveOp hc hα hη hsmall hE).integral_comp'
      (f := (limitingWaveOpInvMeasurableEquiv hc hα hη hsmall hE).symm)
      (fun z : Z ↦ |g z - scatteringProfile c E f₀ z|)
    change ∫ x : Z, ((fun z : Z ↦ |g z - scatteringProfile c E f₀ z|) ∘
      limitingWaveOp c E) x = _ at heq
    rw [← heq, heq_sub]
  let G : ℝ → Z → ℝ := fun θ w ↦ ‖fderiv ℝ g (interpScatteringWaveOp c E t θ w)‖
  have hG_cont : Continuous (Function.uncurry G) :=
    (hg_cd.continuous_fderiv one_ne_zero).norm.comp <|
      (continuous_fst.smul
          ((contDiff_limitingWaveOp hc hα hE).continuous.comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).smul
          ((contDiff_finiteWaveOp hE_cb c t).continuous.comp continuous_snd))
  obtain ⟨hgrad_g_int, hgrad_g_L1⟩ :=
    grad_comp_finiteWaveOpInv_integrable_and_le hc hα hη hsmall hE ht hf₀_cd hf₀_grad_int
  have hG_slice_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ w : Z, G θ w ≤ 2 * (720 * 64) * ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
    fun θ hθ ↦ (integral_comp_interpScatteringWaveOp_le hc hα hη hsmall hE ht hθ
      (hg_cd.continuous_fderiv one_ne_zero).norm.measurable (fun _ ↦ norm_nonneg _)
      hgrad_g_int).trans ((mul_le_mul_of_nonneg_left hgrad_g_L1 (by norm_num)).trans_eq (by ring))
  have hG_prod_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    rw [integrable_prod_iff hG_cont.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ hθ ↦
        integrable_comp_interpScatteringWaveOp hc hα hη hsmall hE ht (Set.Ioc_subset_Icc_self hθ)
          (hg_cd.continuous_fderiv one_ne_zero).norm.measurable (fun _ ↦ norm_nonneg _)
          hgrad_g_int), ?_⟩
    have hconst_int : Integrable
        (fun _ : ℝ ↦ 2 * (720 * 64) * ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst_int.mono' hG_cont.aestronglyMeasurable.norm.integral_prod_right'
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ hθ ↦ ?_))
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (fun x : Z ↦ ‖G θ x‖) = G θ from funext fun _ ↦ Real.norm_of_nonneg (norm_nonneg _)]
    exact hG_slice_le θ (Set.Ioc_subset_Icc_self hθ)
  have hsub_int : Integrable (fun w : Z ↦
      |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)|) volume := by
    rw [← heq_sub]
    exact ((measurePreserving_limitingWaveOp hc hα hη hsmall hE).integrable_comp_emb
      (limitingWaveOpInvMeasurableEquiv hc hα hη hsmall hE).symm.measurableEmbedding).mpr
      ((integrable_comp_finiteWaveOpInv_iff hE_cb c t (Function.uncurry f₀)).mpr hf₀_int |>.sub
        (integrable_scatteringProfile hc hα hη hsmall hE hf₀_int)).abs
  have houter_int : Integrable (fun w : Z ↦ ∫ θ in (0 : ℝ)..1, G θ w) volume := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hG_prod_int.integral_prod_right
  have hconst_le : ∫ θ in (0 : ℝ)..1, ∫ w : Z, G θ w ≤
      2 * (720 * 64) * ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
    (intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        hG_prod_int.integral_prod_left)
      intervalIntegrable_const hG_slice_le).trans_eq (by simp [intervalIntegral.integral_const])
  have hrate_nn : 0 ≤ (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hα0 : 0 < α := by linarith
    have hη0 : 0 ≤ η₀ := hE.nonneg
    positivity
  simp_rw [heq_f]
  rw [show (fun z : Z ↦ |g z - scatteringProfile c (selfForceField β w f) f₀ z|) =
      fun z : Z ↦ |g z - scatteringProfile c E f₀ z| from rfl, hcov_W]
  calc ∫ w : Z, |g (limitingWaveOp c E w) - g (finiteWaveOp c E t w)|
      ≤ ∫ w : Z, (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ θ in (0 : ℝ)..1, G θ w :=
        integral_mono hsub_int (houter_int.const_mul _)
          (abs_sub_waveOp_le_ftc hα hE c ht hg_cd)
    _ = (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ w : Z, ∫ θ in (0 : ℝ)..1, G θ w := integral_const_mul _ _
    _ = (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ θ in (0 : ℝ)..1, ∫ w : Z, G θ w := by
        rw [← MeasureTheory.intervalIntegral_integral_swap (a := (0 : ℝ)) (b := 1)
          (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hG_prod_int)]
    _ ≤ (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) *
          (2 * (720 * 64) * ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖) :=
        mul_le_mul_of_nonneg_left hconst_le hrate_nn
    _ = scatteringRateConst α * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ q : Z, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [scatteringRateConst_apply]; ring

/-- Purely $\alpha$-dependent $L^1(\mathbb{R}^6)$ scattering convergence estimate obtained by
substituting $\eta_0 \le \alpha$ into `integral_abs_scatteredDist_sub_scatteringProfile_le`. -/
theorem integral_abs_scatteredDist_sub_scatteringProfile_le_alpha {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) {α η₀ β : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {w : E3 → ℝ} {f₀ : E3 → E3 → ℝ}
    (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (Function.uncurry f₀) volume)
    (hf₀_grad_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    (hE : IsDecayingForceField α η₀ (selfForceField β w f)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : E3 × E3,
      |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
        scatteringProfile c (selfForceField β w f) f₀ z| ≤
      scatteringRateConst α * α * (1 + t) ^ (-(α - 1)) *
        ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have h1 := integral_abs_scatteredDist_sub_scatteringProfile_le hc hα hη hsmall hf₀_cd hf₀_int
    hf₀_grad_int hf hE ht
  have hrate_nn : 0 ≤ scatteringRateConst α := (scatteringRateConst_pos hα).le
  have hpow_nn : 0 ≤ (1 + t) ^ (-(α - 1)) := Real.rpow_nonneg (by linarith) _
  have hint_nn : 0 ≤ ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hη hrate_nn) hpow_nn) hint_nn)

/-- Repaired scattering theorem for classical Vlasov solutions with a dispersively decaying
self-consistent force field: constructs the continuous limiting wave operator $\mathcal{W}_c^+$
and nonnegative $L^1$ scattering state $f_c^+$, establishes pointwise convergence of the
translated characteristics and distribution function, and proves the repaired
$O((1 + t)^{-(\alpha - 1)})$ $L^1(\mathbb{R}^6)$ convergence estimate. -/
theorem scattering_of_isClassicalVlasovSol {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ β : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {w : E3 → ℝ} {f₀ : E3 → E3 → ℝ}
    (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_nn : ∀ x p : E3, 0 ≤ f₀ x p)
    (hf₀_int : Integrable (Function.uncurry f₀) volume)
    (hf₀_grad_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    (hE : IsDecayingForceField α η₀ (selfForceField β w f)) :
    (∀ z : E3 × E3, 0 ≤ scatteringProfile c (selfForceField β w f) f₀ z) ∧
    Integrable (scatteringProfile c (selfForceField β w f) f₀) volume ∧
    Continuous (limitingWaveOp c (selfForceField β w f)) ∧
    (∀ x p : E3, Tendsto (fun t ↦ (charX c (selfForceField β w f) t 0 x p -
      t • KineticTransport.relativisticVelocity c (charP c (selfForceField β w f) t 0 x p),
      charP c (selfForceField β w f) t 0 x p))
      atTop (𝓝 (limitingWaveOp c (selfForceField β w f) (x, p)))) ∧
    (∀ x p : E3, Tendsto (fun t ↦ f t (x + t • KineticTransport.relativisticVelocity c p) p)
      atTop (𝓝 (scatteringProfile c (selfForceField β w f) f₀ (x, p)))) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∫ z : E3 × E3,
        |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          scatteringProfile c (selfForceField β w f) f₀ z| ≤
      scatteringRateConst α * η₀ * (1 + t) ^ (-(α - 1)) *
        ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) :=
  ⟨scatteringProfile_nonneg c (selfForceField β w f) hf₀_nn,
   integrable_scatteringProfile hc hα hη hsmall hE hf₀_int,
   continuous_limitingWaveOp hα hE c,
   tendsto_charFlow_scattering_atTop hα hE c,
   tendsto_scatteredDist_pointwise hc hα hη hsmall hf hE,
   fun _ ht ↦ integral_abs_scatteredDist_sub_scatteringProfile_le hc hα hη hsmall hf₀_cd hf₀_int
     hf₀_grad_int hf hE ht⟩

/-- Specialization of `scattering_of_isClassicalVlasovSol` deriving all initial-data regularity
and $L^1$ integrability hypotheses automatically from `IsSmallInitialData s η f₀` ($s > 3$). -/
theorem scattering_of_isSmallInitialData {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ s η β : ℝ} (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {w : E3 → ℝ} {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    (hE : IsDecayingForceField α η₀ (selfForceField β w f)) :
    (∀ z : E3 × E3, 0 ≤ scatteringProfile c (selfForceField β w f) f₀ z) ∧
    Integrable (scatteringProfile c (selfForceField β w f) f₀) volume ∧
    Continuous (limitingWaveOp c (selfForceField β w f)) ∧
    (∀ x p : E3, Tendsto (fun t ↦ (charX c (selfForceField β w f) t 0 x p -
      t • KineticTransport.relativisticVelocity c (charP c (selfForceField β w f) t 0 x p),
      charP c (selfForceField β w f) t 0 x p))
      atTop (𝓝 (limitingWaveOp c (selfForceField β w f) (x, p)))) ∧
    (∀ x p : E3, Tendsto (fun t ↦ f t (x + t • KineticTransport.relativisticVelocity c p) p)
      atTop (𝓝 (scatteringProfile c (selfForceField β w f) f₀ (x, p)))) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∫ z : E3 × E3,
        |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          scatteringProfile c (selfForceField β w f) f₀ z| ≤
      scatteringRateConst α * η₀ * (1 + t) ^ (-(α - 1)) *
        ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) := by
  have hη_nn := hf₀.nonneg
  have hf₀_int : Integrable (Function.uncurry f₀) volume :=
    (integral_le_jb_prod_five hs hf₀.contDiff.continuous.aestronglyMeasurable fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hf₀.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).1
  have hf₀_grad_int :
      Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume :=
    (integral_le_jb_prod_five hs
      (hf₀.contDiff.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      fun q ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hf₀.norm_fderiv_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
            (by norm_num : (-9 : ℝ) ≤ -5))
          (mul_nonneg hη_nn
            (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq (by ring))).1
  exact scattering_of_isClassicalVlasovSol hc hα hη hsmall hf₀.contDiff hf₀.init_nonneg hf₀_int
    hf₀_grad_int hf hE

end ScatteringTheorem

end Papers.arxiv_2509_08072

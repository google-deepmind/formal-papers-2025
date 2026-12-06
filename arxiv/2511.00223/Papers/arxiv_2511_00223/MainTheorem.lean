module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.LinearizedGauss
public import Papers.arxiv_2511_00223.PiecewiseDuality

/-!
# Global Strain-Curvature Duality for Doubly Periodic Surfaces

Unit-cell horizontal displacement increments, double periodicity of the Darboux rotation scalar,
the global $C^2$ and piecewise-$C^2$ strain-curvature duality theorems
$E_{11}\chi_{22} - 2E_{12}\chi_{12} + E_{22}\chi_{11} = 0$, and surface-level Poisson's ratio
and principal-axis bending corollaries.

## Main declarations

- **Unit-cell horizontal displacement increments**:
  `Papers.arxiv_2511_00223.isDoublyPeriodic_darbouxRot`,
  `Papers.arxiv_2511_00223.dispU_shift_x_sub`,
  `Papers.arxiv_2511_00223.dispU_shift_y_sub`,
  `Papers.arxiv_2511_00223.dispV_shift_x_sub`,
  `Papers.arxiv_2511_00223.dispV_shift_y_sub`.
- **Strain-curvature duality theorem (globally $C^2$ and piecewise-$C^2$)**:
  `Papers.arxiv_2511_00223.strainCurvatureForm_eq_zero_of_isometric`,
  `Papers.arxiv_2511_00223.effective_strain_curvature_orthogonality`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_effectiveStrainMatrix_eq_zero`,
  `Papers.arxiv_2511_00223.rawEffective_strain_curvature_weighted_orthogonality`,
  `Papers.arxiv_2511_00223.rawEffective_strain_curvature_orthogonality_of_eq_periods`,
  and their piecewise-$C^2$ counterparts (re-exported from `PiecewiseDuality`)
  `Papers.arxiv_2511_00223.piecewise_strainCurvatureForm_eq_zero_of_isometric`,
  `Papers.arxiv_2511_00223.piecewise_effective_strain_curvature_orthogonality`,
  `Papers.arxiv_2511_00223.piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero`,
  `Papers.arxiv_2511_00223.piecewise_rawEffective_strain_curvature_weighted_orthogonality`,
  `Papers.arxiv_2511_00223.piecewise_rawEffective_strain_curvature_orthogonality_of_eq_periods`.
- **Surface-level Poisson's ratio and principal-axis corollaries**:
  `Papers.arxiv_2511_00223.surface_poissonRatio_duality_of_shearless`,
  `Papers.arxiv_2511_00223.surface_principal_strain_duality`,
  `Papers.arxiv_2511_00223.surface_auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.surface_anauxetic_principal_curvatures_pos`,
  and their piecewise-$C^2$ counterparts
  `Papers.arxiv_2511_00223.piecewise_surface_poissonRatio_duality_of_shearless`,
  `Papers.arxiv_2511_00223.piecewise_surface_principal_strain_duality`,
  `Papers.arxiv_2511_00223.piecewise_surface_auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.piecewise_surface_anauxetic_principal_curvatures_pos`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`):
- Section 1 (`main.tex` lines 94 and 141–149, Theorem 1 for smooth, curved-crease, and origami
  surfaces):
  `Papers.arxiv_2511_00223.strainCurvatureForm_eq_zero_of_isometric`,
  `Papers.arxiv_2511_00223.effective_strain_curvature_orthogonality`,
  `Papers.arxiv_2511_00223.piecewise_strainCurvatureForm_eq_zero_of_isometric`,
  `Papers.arxiv_2511_00223.piecewise_effective_strain_curvature_orthogonality`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_effectiveStrainMatrix_eq_zero`,
  `Papers.arxiv_2511_00223.rawEffective_strain_curvature_weighted_orthogonality`,
  `Papers.arxiv_2511_00223.rawEffective_strain_curvature_orthogonality_of_eq_periods`.
- Section 2 (`main.tex` lines 152–164, Poisson's ratios):
  `Papers.arxiv_2511_00223.surface_poissonRatio_duality_of_shearless`,
  `Papers.arxiv_2511_00223.piecewise_surface_poissonRatio_duality_of_shearless`.
- Section 3 (`main.tex` lines 206–212, Example 5):
  `Papers.arxiv_2511_00223.surface_principal_strain_duality`,
  `Papers.arxiv_2511_00223.surface_auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.surface_anauxetic_principal_curvatures_pos`,
  `Papers.arxiv_2511_00223.piecewise_surface_principal_strain_duality`,
  `Papers.arxiv_2511_00223.piecewise_surface_auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.piecewise_surface_anauxetic_principal_curvatures_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus and partial-derivative helpers -/

private lemma contDiff_partialX {m n : ℕ} {g : ℝ² → ℝ} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialX g) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_partials_of_isOpen isOpen_univ hg.contDiffOn (by exact_mod_cast hmn)).1

private lemma contDiff_partialY {m n : ℕ} {g : ℝ² → ℝ} (hg : ContDiff ℝ n g)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialY g) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_partials_of_isOpen isOpen_univ hg.contDiffOn (by exact_mod_cast hmn)).2

private lemma diff_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} (hg : ContDiff ℝ 1 g) : Differentiable ℝ g := hg.differentiable one_ne_zero

private lemma diff_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} (hg : ContDiff ℝ 2 g) : Differentiable ℝ g := hg.differentiable (by norm_num)

private lemma partialX_mul {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialX (fun q ↦ a q * b q) p = partialX a p * b p + a p * partialX b p := by
  rw [partialX_def, partialX_def, partialX_def, (ha.hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma partialY_mul {a b : ℝ² → ℝ} {p : ℝ²}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialY (fun q ↦ a q * b q) p = partialY a p * b p + a p * partialY b p := by
  rw [partialY_def, partialY_def, partialY_def, (ha.hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma partialX_ux_eq {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hf : ContDiff ℝ 2 f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx) :
    partialX (dispU dx) = fun q ↦ -(partialX f q * partialX (dispW dx) q) := by
  funext q
  obtain ⟨h11, _, _⟩ :=
    (isIsometricDeflection_iff_partials (diff_c2 hf) (diff_c2 hdx)).mp hiso q
  linarith

private lemma partialY_vy_eq {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hf : ContDiff ℝ 2 f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx) :
    partialY (dispV dx) = fun q ↦ -(partialY f q * partialY (dispW dx) q) := by
  funext q
  obtain ⟨_, h22, _⟩ :=
    (isIsometricDeflection_iff_partials (diff_c2 hf) (diff_c2 hdx)).mp hiso q
  linarith

/-! ### Unit-cell horizontal displacement increments and periodicity of Darboux rotation -/

private lemma partialX_comp_add (g : ℝ² → ℝ) (a p : ℝ²) :
    partialX (fun q ↦ g (q + a)) p = partialX g (p + a) := by
  rw [partialX_def, partialX_def, fderiv_comp_add_right]

private lemma partialY_comp_add (g : ℝ² → ℝ) (a p : ℝ²) :
    partialY (fun q ↦ g (q + a)) p = partialY g (p + a) := by
  rw [partialY_def, partialY_def, fderiv_comp_add_right]

private lemma partialX_shift_sub {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (a p : ℝ²) :
    partialX (fun q ↦ g (q + a) - g q) p = partialX g (p + a) - partialX g p := by
  have hd : DifferentiableAt ℝ (fun q ↦ g (q + a)) p :=
    ((hg (p + a)).hasFDerivAt.comp p
      (differentiableAt_fun_id.fun_add (differentiableAt_const a)).hasFDerivAt).differentiableAt
  rw [partialX_sub hd (hg p), partialX_comp_add]

private lemma partialY_shift_sub {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (a p : ℝ²) :
    partialY (fun q ↦ g (q + a) - g q) p = partialY g (p + a) - partialY g p := by
  have hd : DifferentiableAt ℝ (fun q ↦ g (q + a)) p :=
    ((hg (p + a)).hasFDerivAt.comp p
      (differentiableAt_fun_id.fun_add (differentiableAt_const a)).hasFDerivAt).differentiableAt
  rw [partialY_sub hd (hg p), partialY_comp_add]

private lemma differentiable_shift_sub {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (a : ℝ²) :
    Differentiable ℝ (fun q ↦ g (q + a) - g q) :=
  (hg.comp (differentiable_id.add_const a)).sub hg

private lemma slice_x_hasDerivAt {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (p : ℝ²) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (p + s • e0)) (partialX g (p + t • e0)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • e0) e0 t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e0).const_add p
  rw [partialX_def, ← e0_def]; exact (hg (p + t • e0)).hasFDerivAt.comp_hasDerivAt t hline

private lemma slice_y_hasDerivAt {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (p : ℝ²) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (p + s • e1)) (partialY g (p + t • e1)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • e1) e1 t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e1).const_add p
  rw [partialY_def, ← e1_def]; exact (hg (p + t • e1)).hasFDerivAt.comp_hasDerivAt t hline

private lemma shift_x_eq_mul_of_partialX_const {g : ℝ² → ℝ} (hg : Differentiable ℝ g)
    {a : ℝ} (ha : ∀ q : ℝ², partialX g q = a) (p : ℝ²) (c : ℝ) :
    g (p + c • e0) - g p = a * c := by
  let F : ℝ → ℝ := fun s ↦ g (p + s • e0) - a * s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have hd := (slice_x_hasDerivAt hg p s).sub ((hasDerivAt_id' s).const_mul a)
    rwa [ha (p + s • e0), mul_one, sub_self] at hd
  have hF_const := is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) c 0
  have h0 : F 0 = g p := by simp [F]
  have hc : F c = g (p + c • e0) - a * c := rfl
  linarith

private lemma shift_y_eq_mul_of_partialY_const {g : ℝ² → ℝ} (hg : Differentiable ℝ g)
    {b : ℝ} (hb : ∀ q : ℝ², partialY g q = b) (p : ℝ²) (c : ℝ) :
    g (p + c • e1) - g p = b * c := by
  let F : ℝ → ℝ := fun s ↦ g (p + s • e1) - b * s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have hd := (slice_y_hasDerivAt hg p s).sub ((hasDerivAt_id' s).const_mul b)
    rwa [hb (p + s • e1), mul_one, sub_self] at hd
  have hF_const := is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) c 0
  have h0 : F 0 = g p := by simp [F]
  have hc : F c = g (p + c • e1) - b * c := rfl
  linarith

private lemma const_of_partials_zero {g : ℝ² → ℝ} (hg : Differentiable ℝ g)
    (hx : ∀ q : ℝ², partialX g q = 0) (hy : ∀ q : ℝ², partialY g q = 0) (p q : ℝ²) :
    g p = g q := by
  refine is_const_of_fderiv_eq_zero hg (fun r ↦ ?_) p q
  ext v; rw [zero_apply, fderiv_apply_eq_partials, hx r, hy r]; ring

private lemma shift_sub_const_of_partials_inv {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (a : ℝ²)
    (hx : ∀ q : ℝ², partialX g (q + a) = partialX g q)
    (hy : ∀ q : ℝ², partialY g (q + a) = partialY g q) (p : ℝ²) :
    g (p + a) - g p = g a - g 0 := by
  have h := const_of_partials_zero (differentiable_shift_sub hg a)
    (fun q ↦ by rw [partialX_shift_sub hg a q, hx q, sub_self])
    (fun q ↦ by rw [partialY_shift_sub hg a q, hy q, sub_self]) p 0
  simpa only [zero_add] using h

private lemma pt_L1_zero (L₁ : ℝ) : (L₁ • e0 : ℝ²) = pt L₁ 0 := by
  rw [← zero_add (L₁ • e0), ← pt_zero_zero, pt_add_smul_e0, zero_add]

private lemma pt_zero_L2 (L₂ : ℝ) : (L₂ • e1 : ℝ²) = pt 0 L₂ := by
  rw [← zero_add (L₂ • e1), ← pt_zero_zero, pt_add_smul_e1, zero_add]

private lemma darbouxRot_partials_periodic {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) :
    IsDoublyPeriodic L₁ L₂ (partialX (darbouxRot f dx)) ∧
      IsDoublyPeriodic L₁ L₂ (partialY (darbouxRot f dx)) := by
  refine ⟨?_, ?_⟩
  · rw [show partialX (darbouxRot f dx) = fun p ↦
        partialXX f p * partialY (dispW dx) p - partialXY f p * partialX (dispW dx) p from
      funext (partialX_darbouxRot hf hdx hiso)]
    exact (hper_f.partialXX.mul hper_w.partialY).sub (hper_f.partialXY.mul hper_w.partialX)
  · rw [show partialY (darbouxRot f dx) = fun p ↦
        partialXY f p * partialY (dispW dx) p - partialYY f p * partialX (dispW dx) p from
      funext (partialY_darbouxRot hf hdx hiso)]
    exact (hper_f.partialXY.mul hper_w.partialY).sub (hper_f.partialYY.mul hper_w.partialX)

private lemma darbouxRot_shift_x {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₂ : 0 < L₂) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    darbouxRot f dx (p + L₁ • e0) = darbouxRot f dx p := by
  have ⟨hPx_per, hPy_per⟩ := darbouxRot_partials_periodic hf hper_f hdx hiso hper_w
  let α : ℝ := darbouxRot f dx (L₁ • e0) - darbouxRot f dx 0
  have hα : ∀ q : ℝ², darbouxRot f dx (q + L₁ • e0) - darbouxRot f dx q = α :=
    shift_sub_const_of_partials_inv (diff_c1 (contDiff_darbouxRot hf hdx)) (L₁ • e0)
      hPx_per.shift_x hPy_per.shift_x
  have hu := diff_c2 (contDiff_dispU hdx)
  have hux_per : IsDoublyPeriodic L₁ L₂ (partialX (dispU dx)) := by
    rw [partialX_ux_eq hf hdx hiso]; exact (hper_f.partialX.mul hper_w.partialX).neg
  have hfw_per := hper_f.partialX.mul hper_w.partialY
  let g₁ : ℝ² → ℝ := fun q ↦ dispU dx (q + L₁ • e0) - dispU dx q
  let g₂ : ℝ² → ℝ := fun q ↦ dispU dx (q + L₂ • e1) - dispU dx q
  have hg₂_shift := shift_x_eq_mul_of_partialX_const (a := 0)
    (differentiable_shift_sub hu (L₂ • e1))
    (fun q ↦ by rw [partialX_shift_sub hu, hux_per.shift_y, sub_self]) p L₁
  have hg₁_shift := shift_y_eq_mul_of_partialY_const (b := α)
    (differentiable_shift_sub hu (L₁ • e0)) (fun q ↦ by
      rw [partialY_shift_sub hu]
      linarith [darbouxRot_def f dx (q + L₁ • e0), darbouxRot_def f dx q, hα q,
        hfw_per.shift_x q]) p L₂
  have hcomm : g₁ (p + L₂ • e1) - g₁ p = g₂ (p + L₁ • e0) - g₂ p := by
    dsimp only [g₁, g₂]; rw [add_right_comm p (L₂ • e1) (L₁ • e0)]; ring
  have hα0 : α = 0 :=
    (mul_eq_zero.mp (by linarith [hg₂_shift, hg₁_shift, hcomm])).resolve_right hL₂.ne'
  linarith [hα p]

private lemma darbouxRot_shift_y {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    darbouxRot f dx (p + L₂ • e1) = darbouxRot f dx p := by
  have ⟨hPx_per, hPy_per⟩ := darbouxRot_partials_periodic hf hper_f hdx hiso hper_w
  let β : ℝ := darbouxRot f dx (L₂ • e1) - darbouxRot f dx 0
  have hβ : ∀ q : ℝ², darbouxRot f dx (q + L₂ • e1) - darbouxRot f dx q = β :=
    shift_sub_const_of_partials_inv (diff_c1 (contDiff_darbouxRot hf hdx)) (L₂ • e1)
      hPx_per.shift_y hPy_per.shift_y
  have hv := diff_c2 (contDiff_dispV hdx)
  have hvy_per : IsDoublyPeriodic L₁ L₂ (partialY (dispV dx)) := by
    rw [partialY_vy_eq hf hdx hiso]; exact (hper_f.partialY.mul hper_w.partialY).neg
  have hfw_per := hper_f.partialY.mul hper_w.partialX
  let h₁ : ℝ² → ℝ := fun q ↦ dispV dx (q + L₁ • e0) - dispV dx q
  let h₂ : ℝ² → ℝ := fun q ↦ dispV dx (q + L₂ • e1) - dispV dx q
  have hh₁_shift := shift_y_eq_mul_of_partialY_const (b := 0)
    (differentiable_shift_sub hv (L₁ • e0))
    (fun q ↦ by rw [partialY_shift_sub hv, hvy_per.shift_x, sub_self]) p L₂
  have hh₂_shift := shift_x_eq_mul_of_partialX_const (a := -β)
    (differentiable_shift_sub hv (L₂ • e1)) (fun q ↦ by
      rw [partialX_shift_sub hv]
      linarith [darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso (q + L₂ • e1),
        darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso q, hβ q, hfw_per.shift_y q]) p L₁
  have hcomm : h₂ (p + L₁ • e0) - h₂ p = h₁ (p + L₂ • e1) - h₁ p := by
    dsimp only [h₁, h₂]; rw [add_right_comm p (L₁ • e0) (L₂ • e1)]; ring
  have hneg : -β = 0 :=
    (mul_eq_zero.mp (by linarith [hh₁_shift, hh₂_shift, hcomm])).resolve_right hL₁.ne'
  linarith [hβ p]

/-- For a `C²` doubly periodic surface `f` and a `C²` infinitesimal isometric deflection `dx`
with doubly periodic vertical component `dispW dx`, the Darboux rotation scalar `darbouxRot f dx`
is `(L₁, L₂)`-doubly periodic. -/
theorem isDoublyPeriodic_darbouxRot {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) :
    IsDoublyPeriodic L₁ L₂ (darbouxRot f dx) :=
  (isDoublyPeriodic_iff L₁ L₂ (darbouxRot f dx)).mpr
    ⟨darbouxRot_shift_x hL₂ hf hper_f hdx hiso hper_w,
      darbouxRot_shift_y hL₁ hf hper_f hdx hiso hper_w⟩

/-- Constancy of unit-cell `x`-increments of `dispU dx` across `ℝ²` when `f` and `dispW dx` are
doubly periodic with positive period `L₂`. -/
theorem dispU_shift_x_sub {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₂ : 0 < L₂) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    dispU dx (p + L₁ • e0) - dispU dx p = dispU dx (pt L₁ 0) - dispU dx 0 := by
  have hux_per : IsDoublyPeriodic L₁ L₂ (partialX (dispU dx)) := by
    rw [partialX_ux_eq hf hdx hiso]; exact (hper_f.partialX.mul hper_w.partialX).neg
  have hfw_per := hper_f.partialX.mul hper_w.partialY
  have h := shift_sub_const_of_partials_inv (diff_c2 (contDiff_dispU hdx)) (L₁ • e0)
    hux_per.shift_x (fun q ↦ by
      have hP := darbouxRot_shift_x hL₂ hf hper_f hdx hiso hper_w q
      rw [darbouxRot_def, darbouxRot_def] at hP; linarith [hfw_per.shift_x q]) p
  exact h.trans (by rw [pt_L1_zero])

/-- Constancy of unit-cell `y`-increments of `dispU dx` across `ℝ²` when `f` and `dispW dx` are
doubly periodic with positive period `L₁`. -/
theorem dispU_shift_y_sub {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    dispU dx (p + L₂ • e1) - dispU dx p = dispU dx (pt 0 L₂) - dispU dx 0 := by
  have hux_per : IsDoublyPeriodic L₁ L₂ (partialX (dispU dx)) := by
    rw [partialX_ux_eq hf hdx hiso]; exact (hper_f.partialX.mul hper_w.partialX).neg
  have hfw_per := hper_f.partialX.mul hper_w.partialY
  have h := shift_sub_const_of_partials_inv (diff_c2 (contDiff_dispU hdx)) (L₂ • e1)
    hux_per.shift_y (fun q ↦ by
      have hP := darbouxRot_shift_y hL₁ hf hper_f hdx hiso hper_w q
      rw [darbouxRot_def, darbouxRot_def] at hP; linarith [hfw_per.shift_y q]) p
  exact h.trans (by rw [pt_zero_L2])

/-- Constancy of unit-cell `x`-increments of `dispV dx` across `ℝ²` when `f` and `dispW dx` are
doubly periodic with positive period `L₂`. -/
theorem dispV_shift_x_sub {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₂ : 0 < L₂) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    dispV dx (p + L₁ • e0) - dispV dx p = dispV dx (pt L₁ 0) - dispV dx 0 := by
  have hvy_per : IsDoublyPeriodic L₁ L₂ (partialY (dispV dx)) := by
    rw [partialY_vy_eq hf hdx hiso]; exact (hper_f.partialY.mul hper_w.partialY).neg
  have hfw_per := hper_f.partialY.mul hper_w.partialX
  have h := shift_sub_const_of_partials_inv (diff_c2 (contDiff_dispV hdx)) (L₁ • e0)
    (fun q ↦ by
      have hP := darbouxRot_shift_x hL₂ hf hper_f hdx hiso hper_w q
      rw [darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso (q + L₁ • e0),
        darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso q] at hP
      linarith [hfw_per.shift_x q]) hvy_per.shift_x p
  exact h.trans (by rw [pt_L1_zero])

/-- Constancy of unit-cell `y`-increments of `dispV dx` across `ℝ²` when `f` and `dispW dx` are
doubly periodic with positive period `L₁`. -/
theorem dispV_shift_y_sub {f : ℝ² → ℝ} {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx : ContDiff ℝ 2 dx) (hiso : IsIsometricDeflection f dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) (p : ℝ²) :
    dispV dx (p + L₂ • e1) - dispV dx p = dispV dx (pt 0 L₂) - dispV dx 0 := by
  have hvy_per : IsDoublyPeriodic L₁ L₂ (partialY (dispV dx)) := by
    rw [partialY_vy_eq hf hdx hiso]; exact (hper_f.partialY.mul hper_w.partialY).neg
  have hfw_per := hper_f.partialY.mul hper_w.partialX
  have h := shift_sub_const_of_partials_inv (diff_c2 (contDiff_dispV hdx)) (L₂ • e1)
    (fun q ↦ by
      have hP := darbouxRot_shift_y hL₁ hf hper_f hdx hiso hper_w q
      rw [darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso (q + L₂ • e1),
        darbouxRot_eq_neg (diff_c2 hf) (diff_c2 hdx) hiso q] at hP
      linarith [hfw_per.shift_y q]) hvy_per.shift_y p
  exact h.trans (by rw [pt_zero_L2])

/-! ### Global strain-curvature duality theorem (unconditional `C²` proof) -/


private lemma slice_pt_x_hasDerivAt {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (pt t y)) (partialX g (pt x y)) x := by
  rw [show (fun t : ℝ ↦ g (pt t y)) = fun t ↦ g (pt 0 y + t • e0) from
    funext fun t ↦ by rw [pt_add_smul_e0, zero_add]]
  simpa only [pt_add_smul_e0, zero_add] using slice_x_hasDerivAt hg (pt 0 y) x

private lemma slice_pt_y_hasDerivAt {g : ℝ² → ℝ} (hg : Differentiable ℝ g) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (pt x t)) (partialY g (pt x y)) y := by
  rw [show (fun t : ℝ ↦ g (pt x t)) = fun t ↦ g (pt x 0 + t • e1) from
    funext fun t ↦ by rw [pt_add_smul_e1, zero_add]]
  simpa only [pt_add_smul_e1, zero_add] using slice_y_hasDerivAt hg (pt x 0) y

private lemma intervalIntegrable_pt_x {g : ℝ² → ℝ} (hg : Continuous g) (a b y : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ g (pt x y)) MeasureTheory.volume a b :=
  (hg.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))).intervalIntegrable a b

private lemma intervalIntegrable_pt_y {g : ℝ² → ℝ} (hg : Continuous g) (x a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ g (pt x y)) MeasureTheory.volume a b :=
  (hg.comp (continuous_pt.comp (continuous_const.prodMk continuous_id))).intervalIntegrable a b

private lemma integrableOn_uIoc_pt {g : ℝ² → ℝ} (hg : Continuous g) (L₁ L₂ : ℝ) :
    MeasureTheory.IntegrableOn (Function.uncurry fun x y ↦ g (pt x y))
      (Set.uIoc 0 L₁ ×ˢ Set.uIoc 0 L₂) :=
  ((hg.comp continuous_pt).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma integrableOn_Ioc_pt {g : ℝ² → ℝ} (hg : Continuous g) (L₁ L₂ : ℝ) :
    MeasureTheory.IntegrableOn (fun q : ℝ × ℝ ↦ g (pt q.1 q.2))
      (Set.Ioc 0 L₁ ×ˢ Set.Ioc 0 L₂) :=
  ((hg.comp continuous_pt).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private def cellInt (L₁ L₂ : ℝ) (g : ℝ² → ℝ) : ℝ :=
  ∫ q in Set.Ioc 0 L₁ ×ˢ Set.Ioc 0 L₂, g (pt q.1 q.2)

private lemma cellInt_add {L₁ L₂ : ℝ} {f g : ℝ² → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cellInt L₁ L₂ (fun p ↦ f p + g p) = cellInt L₁ L₂ f + cellInt L₁ L₂ g :=
  MeasureTheory.integral_add (integrableOn_Ioc_pt hf L₁ L₂) (integrableOn_Ioc_pt hg L₁ L₂)

private lemma cellInt_sub {L₁ L₂ : ℝ} {f g : ℝ² → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cellInt L₁ L₂ (fun p ↦ f p - g p) = cellInt L₁ L₂ f - cellInt L₁ L₂ g :=
  MeasureTheory.integral_sub (integrableOn_Ioc_pt hf L₁ L₂) (integrableOn_Ioc_pt hg L₁ L₂)

private lemma cellInt_neg {L₁ L₂ : ℝ} {g : ℝ² → ℝ} :
    cellInt L₁ L₂ (fun p ↦ -g p) = -cellInt L₁ L₂ g :=
  MeasureTheory.integral_neg _

private lemma cellInt_const_mul {L₁ L₂ c : ℝ} {g : ℝ² → ℝ} :
    cellInt L₁ L₂ (fun p ↦ c * g p) = c * cellInt L₁ L₂ g :=
  MeasureTheory.integral_const_mul c _

private lemma cellInt_eq_double {g : ℝ² → ℝ} (hg : Continuous g) {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    cellInt L₁ L₂ g = ∫ x in (0)..L₁, ∫ y in (0)..L₂, g (pt x y) := by
  have hint : MeasureTheory.IntegrableOn (fun q : ℝ × ℝ ↦ g (pt q.1 q.2))
      (Set.Ioc 0 L₁ ×ˢ Set.Ioc 0 L₂) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]; exact integrableOn_Ioc_pt hg L₁ L₂
  dsimp only [cellInt]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ ↦ g (pt q.1 q.2)) hint]
  simp_rw [← intervalIntegral.integral_of_le hL₂]; rw [← intervalIntegral.integral_of_le hL₁]

private lemma cellInt_partialX_eq_sub_mul {g : ℝ² → ℝ} (hg : ContDiff ℝ 1 g)
    {L₁ L₂ c : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hc : ∀ p : ℝ², g (p + L₁ • e0) - g p = c) :
    cellInt L₁ L₂ (partialX g) = L₂ * c := by
  have hgx := (contDiff_partialX hg le_rfl).continuous
  rw [cellInt_eq_double hgx hL₁ hL₂,
    MeasureTheory.intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_pt hgx L₁ L₂)]
  have hinner : ∀ y : ℝ, ∫ x in (0)..L₁, partialX g (pt x y) = c := fun y ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ slice_pt_x_hasDerivAt (diff_c1 hg) x y) (intervalIntegrable_pt_x hgx 0 L₁ y)]
    have hshift := hc (pt 0 y); rwa [pt_add_smul_e0, zero_add] at hshift
  simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma cellInt_partialY_eq_sub_mul {g : ℝ² → ℝ} (hg : ContDiff ℝ 1 g)
    {L₁ L₂ c : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hc : ∀ p : ℝ², g (p + L₂ • e1) - g p = c) :
    cellInt L₁ L₂ (partialY g) = L₁ * c := by
  have hgy := (contDiff_partialY hg le_rfl).continuous
  rw [cellInt_eq_double hgy hL₁ hL₂]
  have hinner : ∀ x : ℝ, ∫ y in (0)..L₂, partialY g (pt x y) = c := fun x ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ slice_pt_y_hasDerivAt (diff_c1 hg) x y) (intervalIntegrable_pt_y hgy x 0 L₂)]
    have hshift := hc (pt x 0); rwa [pt_add_smul_e1, zero_add] at hshift
  simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma cellInt_partialX_mul_periodic_eq_zero {A w : ℝ² → ℝ}
    (hA : ContDiff ℝ 1 A) (hw : ContDiff ℝ 1 w) {L₁ L₂ c : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hw_per : IsDoublyPeriodic L₁ L₂ w)
    (hA_shift : ∀ y : ℝ, A (pt L₁ y) - A (pt 0 y) = c * partialY w (pt 0 y)) :
    cellInt L₁ L₂ (partialX A) = 0 := by
  have hAx := (contDiff_partialX hA le_rfl).continuous
  have hwy := (contDiff_partialY hw le_rfl).continuous
  rw [cellInt_eq_double hAx hL₁ hL₂,
    MeasureTheory.intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_pt hAx L₁ L₂)]
  have hinner : ∀ y : ℝ, ∫ x in (0)..L₁, partialX A (pt x y) = c * partialY w (pt 0 y) :=
    fun y ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ slice_pt_x_hasDerivAt (diff_c1 hA) x y) (intervalIntegrable_pt_x hAx 0 L₁ y),
        hA_shift y]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ slice_pt_y_hasDerivAt (diff_c1 hw) 0 y) (intervalIntegrable_pt_y hwy 0 0 L₂)]
  have hper : w (pt 0 L₂) = w (pt 0 0) := by simpa only [zero_add] using hw_per.shift_y_pt 0 0
  rw [hper, sub_self, mul_zero]

private lemma cellInt_partialY_mul_periodic_eq_zero {B w : ℝ² → ℝ}
    (hB : ContDiff ℝ 1 B) (hw : ContDiff ℝ 1 w) {L₁ L₂ c : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hw_per : IsDoublyPeriodic L₁ L₂ w)
    (hB_shift : ∀ x : ℝ, B (pt x L₂) - B (pt x 0) = c * partialX w (pt x 0)) :
    cellInt L₁ L₂ (partialY B) = 0 := by
  have hBy := (contDiff_partialY hB le_rfl).continuous
  have hwx := (contDiff_partialX hw le_rfl).continuous
  rw [cellInt_eq_double hBy hL₁ hL₂]
  have hinner : ∀ x : ℝ, ∫ y in (0)..L₂, partialY B (pt x y) = c * partialX w (pt x 0) :=
    fun x ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ slice_pt_y_hasDerivAt (diff_c1 hB) x y) (intervalIntegrable_pt_y hBy x 0 L₂),
        hB_shift x]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ slice_pt_x_hasDerivAt (diff_c1 hw) x 0) (intervalIntegrable_pt_x hwx 0 L₁ 0)]
  have hper : w (pt L₁ 0) = w (pt 0 0) := by simpa only [zero_add] using hw_per.shift_x_pt 0 0
  rw [hper, sub_self, mul_zero]

/-- **Strain-curvature duality (isometric-deflection form, `C²` regularity)**: if a `C²`
`(L₁, L₂)`-doubly periodic surface `f` (`L₁, L₂ > 0`) admits a `C²` isometric deflection `dx_m`
with doubly periodic vertical component `dispW dx_m` and a `C²` isometric deflection `dx_b` with
effective curvatures `(χ₁₁, χ₂₂, χ₁₂)`, then
`E₁₁ χ₂₂ - 2 E₁₂ χ₁₂ + E₂₂ χ₁₁ = 0`. -/
theorem strainCurvatureForm_eq_zero_of_isometric {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hiso_m : IsIsometricDeflection f dx_m)
    (hper_wm : IsDoublyPeriodic L₁ L₂ (dispW dx_m))
    (hdx_b : ContDiff ℝ 2 dx_b) (hiso_b : IsIsometricDeflection f dx_b)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    effectiveStrain11 f dx_m L₁ * χ₂₂ - 2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
      effectiveStrain22 f dx_m L₂ * χ₁₁ = 0 := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt : ℝ² → ℝ := fun p ↦ dispW dx_b p - q p
  let wm : ℝ² → ℝ := dispW dx_m
  let Pm : ℝ² → ℝ := darbouxRot f dx_m
  let Pb : ℝ² → ℝ := darbouxRot f dx_b
  let H : ℝ² → ℝ := fun p ↦ partialX f p * partialY q p - partialY f p * partialX q p
  let Pbt : ℝ² → ℝ := fun p ↦ Pb p - H p
  have hq_c2 : ContDiff ℝ 2 q := contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  have hwt_c2 : ContDiff ℝ 2 wt := (contDiff_dispW hdx_b).sub hq_c2
  have hwt_per : IsDoublyPeriodic L₁ L₂ wt := (hasEffectiveCurvature_iff _ _ _ _ _ _).mp hcurv
  have hPm_c1 : ContDiff ℝ 1 Pm := contDiff_darbouxRot hf hdx_m
  have hPm_per : IsDoublyPeriodic L₁ L₂ Pm :=
    isDoublyPeriodic_darbouxRot hL₁ hL₂ hf hper_f hdx_m hiso_m hper_wm
  have hPb_c1 : ContDiff ℝ 1 Pb := contDiff_darbouxRot hf hdx_b
  have hfx_c1 := contDiff_partialX hf le_rfl
  have hfy_c1 := contDiff_partialY hf le_rfl
  have hqx_c1 := contDiff_partialX hq_c2 le_rfl
  have hqy_c1 := contDiff_partialY hq_c2 le_rfl
  have hH_c1 : ContDiff ℝ 1 H := (hfx_c1.mul hqy_c1).sub (hfy_c1.mul hqx_c1)
  have hPbt_c1 : ContDiff ℝ 1 Pbt := hPb_c1.sub hH_c1
  have hwb_split_x : ∀ p : ℝ², partialX (dispW dx_b) p - partialX q p = partialX wt p := fun p ↦
    (partialX_sub (diff_c2 (contDiff_dispW hdx_b) p) (diff_c2 hq_c2 p)).symm
  have hwb_split_y : ∀ p : ℝ², partialY (dispW dx_b) p - partialY q p = partialY wt p := fun p ↦
    (partialY_sub (diff_c2 (contDiff_dispW hdx_b) p) (diff_c2 hq_c2 p)).symm
  have hPbt_x : ∀ p : ℝ², partialX Pbt p =
      (partialXX f p * partialY wt p - partialXY f p * partialX wt p) -
        (χ₁₂ * partialX f p - χ₁₁ * partialY f p) := fun p ↦ by
    have hH_x : partialX H p =
        (partialXX f p * partialY q p + partialX f p * partialXY q p) -
          (partialXY f p * partialX q p + partialY f p * partialXX q p) := by
      dsimp only [H]
      rw [partialX_sub ((diff_c1 hfx_c1 p).fun_mul (diff_c1 hqy_c1 p))
          ((diff_c1 hfy_c1 p).fun_mul (diff_c1 hqx_c1 p)),
        partialX_mul (diff_c1 hfx_c1 p) (diff_c1 hqy_c1 p),
        partialX_mul (diff_c1 hfy_c1 p) (diff_c1 hqx_c1 p),
        ← partialXX_def, ← partialXX_def, partialX_partialY_eq_partialXY hq_c2.contDiffAt,
        partialX_partialY_eq_partialXY hf.contDiffAt]
    rw [show Pbt = fun r ↦ Pb r - H r from rfl,
      partialX_sub (diff_c1 hPb_c1 p) (diff_c1 hH_c1 p),
      partialX_darbouxRot hf hdx_b hiso_b p, hH_x,
      partialXX_quadraticDisplacement, partialXY_quadraticDisplacement]
    linear_combination partialXX f p * hwb_split_y p - partialXY f p * hwb_split_x p
  have hPbt_y : ∀ p : ℝ², partialY Pbt p =
      (partialXY f p * partialY wt p - partialYY f p * partialX wt p) -
        (χ₂₂ * partialX f p - χ₁₂ * partialY f p) := fun p ↦ by
    have hH_y : partialY H p =
        (partialXY f p * partialY q p + partialX f p * partialYY q p) -
          (partialYY f p * partialX q p + partialY f p * partialXY q p) := by
      dsimp only [H]
      rw [partialY_sub ((diff_c1 hfx_c1 p).fun_mul (diff_c1 hqy_c1 p))
          ((diff_c1 hfy_c1 p).fun_mul (diff_c1 hqx_c1 p)),
        partialY_mul (diff_c1 hfx_c1 p) (diff_c1 hqy_c1 p),
        partialY_mul (diff_c1 hfy_c1 p) (diff_c1 hqx_c1 p),
        ← partialYY_def, ← partialYY_def, ← partialXY_def, ← partialXY_def]
    rw [show Pbt = fun r ↦ Pb r - H r from rfl,
      partialY_sub (diff_c1 hPb_c1 p) (diff_c1 hH_c1 p),
      partialY_darbouxRot hf hdx_b hiso_b p, hH_y,
      partialXY_quadraticDisplacement, partialYY_quadraticDisplacement]
    linear_combination partialXY f p * hwb_split_y p - partialYY f p * hwb_split_x p
  have hPbt_x_per : IsDoublyPeriodic L₁ L₂ (partialX Pbt) := by
    rw [show partialX Pbt = fun p ↦
        (partialXX f p * partialY wt p - partialXY f p * partialX wt p) -
          (χ₁₂ * partialX f p - χ₁₁ * partialY f p) from funext hPbt_x]
    exact ((hper_f.partialXX.mul hwt_per.partialY).sub
      (hper_f.partialXY.mul hwt_per.partialX)).sub
      ((hper_f.partialX.const_mul χ₁₂).sub (hper_f.partialY.const_mul χ₁₁))
  have hPbt_y_per : IsDoublyPeriodic L₁ L₂ (partialY Pbt) := by
    rw [show partialY Pbt = fun p ↦
        (partialXY f p * partialY wt p - partialYY f p * partialX wt p) -
          (χ₂₂ * partialX f p - χ₁₂ * partialY f p) from funext hPbt_y]
    exact ((hper_f.partialXY.mul hwt_per.partialY).sub
      (hper_f.partialYY.mul hwt_per.partialX)).sub
      ((hper_f.partialX.const_mul χ₂₂).sub (hper_f.partialY.const_mul χ₁₂))
  let c₁ : ℝ := Pbt (L₁ • e0) - Pbt 0
  let c₂ : ℝ := Pbt (L₂ • e1) - Pbt 0
  have hc₁ : ∀ p : ℝ², Pbt (p + L₁ • e0) - Pbt p = c₁ :=
    shift_sub_const_of_partials_inv (diff_c1 hPbt_c1) (L₁ • e0)
      hPbt_x_per.shift_x hPbt_y_per.shift_x
  have hc₂ : ∀ p : ℝ², Pbt (p + L₂ • e1) - Pbt p = c₂ :=
    shift_sub_const_of_partials_inv (diff_c1 hPbt_c1) (L₂ • e1)
      hPbt_x_per.shift_y hPbt_y_per.shift_y
  have hwmx_c1 := contDiff_partialX (contDiff_dispW hdx_m) le_rfl
  have hwmy_c1 := contDiff_partialY (contDiff_dispW hdx_m) le_rfl
  have hwtx_c1 := contDiff_partialX hwt_c2 le_rfl
  have hwty_c1 := contDiff_partialY hwt_c2 le_rfl
  let A : ℝ² → ℝ := fun r ↦ Pbt r * partialY wm r
  let B : ℝ² → ℝ := fun r ↦ Pbt r * partialX wm r
  let C : ℝ² → ℝ := fun r ↦ Pm r * partialY wt r
  let D : ℝ² → ℝ := fun r ↦ Pm r * partialX wt r
  have hA_c1 : ContDiff ℝ 1 A := hPbt_c1.mul hwmy_c1
  have hB_c1 : ContDiff ℝ 1 B := hPbt_c1.mul hwmx_c1
  have hC_c1 : ContDiff ℝ 1 C := hPm_c1.mul hwty_c1
  have hD_c1 : ContDiff ℝ 1 D := hPm_c1.mul hwtx_c1
  have hdiv_id : ∀ p : ℝ²,
      χ₂₂ * partialX (dispU dx_m) p - χ₁₂ * (partialY (dispU dx_m) p + partialX (dispV dx_m) p) +
        χ₁₁ * partialY (dispV dx_m) p =
      -partialX A p + partialY B p + partialX C p - partialY D p := fun p ↦ by
    have hAx : partialX A p = partialX Pbt p * partialY wm p + Pbt p * partialXY wm p := by
      dsimp only [A]
      rw [partialX_mul (diff_c1 hPbt_c1 p) (diff_c1 hwmy_c1 p),
        partialX_partialY_eq_partialXY (contDiff_dispW hdx_m).contDiffAt]
    have hBy : partialY B p = partialY Pbt p * partialX wm p + Pbt p * partialXY wm p := by
      dsimp only [B]; rw [partialY_mul (diff_c1 hPbt_c1 p) (diff_c1 hwmx_c1 p), ← partialXY_def]
    have hCx : partialX C p = partialX Pm p * partialY wt p + Pm p * partialXY wt p := by
      dsimp only [C]
      rw [partialX_mul (diff_c1 hPm_c1 p) (diff_c1 hwty_c1 p),
        partialX_partialY_eq_partialXY hwt_c2.contDiffAt]
    have hDy : partialY D p = partialY Pm p * partialX wt p + Pm p * partialXY wt p := by
      dsimp only [D]; rw [partialY_mul (diff_c1 hPm_c1 p) (diff_c1 hwtx_c1 p), ← partialXY_def]
    obtain ⟨hm11, hm22, hm12⟩ :=
      (isIsometricDeflection_iff_partials (diff_c2 hf) (diff_c2 hdx_m)).mp hiso_m p
    rw [hAx, hBy, hCx, hDy, hPbt_x p, hPbt_y p,
      partialX_darbouxRot hf hdx_m hiso_m p, partialY_darbouxRot hf hdx_m hiso_m p]
    linear_combination χ₂₂ * hm11 - χ₁₂ * hm12 + χ₁₁ * hm22
  have hRHS_A : cellInt L₁ L₂ (partialX A) = 0 := by
    refine cellInt_partialX_mul_periodic_eq_zero hA_c1 ((contDiff_dispW hdx_m).of_le (by norm_num))
      (c := c₁) hL₁.le hL₂.le hper_wm fun y ↦ ?_
    have hpt : pt L₁ y = pt 0 y + L₁ • e0 := by rw [pt_add_smul_e0, zero_add]
    have hwy : partialY wm (pt L₁ y) = partialY wm (pt 0 y) := by
      rw [hpt, hper_wm.partialY.shift_x]
    dsimp only [A]; rw [hwy]
    linear_combination partialY wm (pt 0 y) * (by rw [hpt]; exact hc₁ (pt 0 y) :
      Pbt (pt L₁ y) - Pbt (pt 0 y) = c₁)
  have hRHS_B : cellInt L₁ L₂ (partialY B) = 0 := by
    refine cellInt_partialY_mul_periodic_eq_zero hB_c1 ((contDiff_dispW hdx_m).of_le (by norm_num))
      (c := c₂) hL₁.le hL₂.le hper_wm fun x ↦ ?_
    have hpt : pt x L₂ = pt x 0 + L₂ • e1 := by rw [pt_add_smul_e1, zero_add]
    have hwx : partialX wm (pt x L₂) = partialX wm (pt x 0) := by
      rw [hpt, hper_wm.partialX.shift_y]
    dsimp only [B]; rw [hwx]
    linear_combination partialX wm (pt x 0) * (by rw [hpt]; exact hc₂ (pt x 0) :
      Pbt (pt x L₂) - Pbt (pt x 0) = c₂)
  have hRHS_C : cellInt L₁ L₂ (partialX C) = 0 := by
    refine cellInt_partialX_mul_periodic_eq_zero hC_c1 (hwt_c2.of_le (by norm_num))
      (c := 0) hL₁.le hL₂.le hwt_per fun y ↦ ?_
    have hpt : pt L₁ y = pt 0 y + L₁ • e0 := by rw [pt_add_smul_e0, zero_add]
    dsimp only [C]; rw [hpt, hPm_per.shift_x, hwt_per.partialY.shift_x, sub_self, zero_mul]
  have hRHS_D : cellInt L₁ L₂ (partialY D) = 0 := by
    refine cellInt_partialY_mul_periodic_eq_zero hD_c1 (hwt_c2.of_le (by norm_num))
      (c := 0) hL₁.le hL₂.le hwt_per fun x ↦ ?_
    have hpt : pt x L₂ = pt x 0 + L₂ • e1 := by rw [pt_add_smul_e1, zero_add]
    dsimp only [D]; rw [hpt, hPm_per.shift_y, hwt_per.partialX.shift_y, sub_self, zero_mul]
  have humx := (contDiff_partialX (contDiff_dispU hdx_m) le_rfl).continuous
  have humy := (contDiff_partialY (contDiff_dispU hdx_m) le_rfl).continuous
  have hvmx := (contDiff_partialX (contDiff_dispV hdx_m) le_rfl).continuous
  have hvmy := (contDiff_partialY (contDiff_dispV hdx_m) le_rfl).continuous
  have hAx_c := (contDiff_partialX hA_c1 le_rfl).continuous
  have hBy_c := (contDiff_partialY hB_c1 le_rfl).continuous
  have hCx_c := (contDiff_partialX hC_c1 le_rfl).continuous
  have hDy_c := (contDiff_partialY hD_c1 le_rfl).continuous
  have hLHS_int : cellInt L₁ L₂ (fun p ↦
      χ₂₂ * partialX (dispU dx_m) p -
        χ₁₂ * (partialY (dispU dx_m) p + partialX (dispV dx_m) p) +
        χ₁₁ * partialY (dispV dx_m) p) =
      L₁ * L₂ * (effectiveStrain11 f dx_m L₁ * χ₂₂ -
        2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
        effectiveStrain22 f dx_m L₂ * χ₁₁) := by
    rw [cellInt_add ((humx.const_mul χ₂₂).fun_sub ((humy.fun_add hvmx).const_mul χ₁₂))
        (hvmy.const_mul χ₁₁),
      cellInt_sub (humx.const_mul χ₂₂) ((humy.fun_add hvmx).const_mul χ₁₂),
      cellInt_const_mul, cellInt_const_mul, cellInt_const_mul, cellInt_add humy hvmx,
      cellInt_partialX_eq_sub_mul ((contDiff_dispU hdx_m).of_le (by norm_num)) hL₁.le hL₂.le
        (dispU_shift_x_sub hL₂ hf hper_f hdx_m hiso_m hper_wm),
      cellInt_partialY_eq_sub_mul ((contDiff_dispU hdx_m).of_le (by norm_num)) hL₁.le hL₂.le
        (dispU_shift_y_sub hL₁ hf hper_f hdx_m hiso_m hper_wm),
      cellInt_partialX_eq_sub_mul ((contDiff_dispV hdx_m).of_le (by norm_num)) hL₁.le hL₂.le
        (dispV_shift_x_sub hL₂ hf hper_f hdx_m hiso_m hper_wm),
      cellInt_partialY_eq_sub_mul ((contDiff_dispV hdx_m).of_le (by norm_num)) hL₁.le hL₂.le
        (dispV_shift_y_sub hL₁ hf hper_f hdx_m hiso_m hper_wm),
      effectiveStrain11_eq hper_f hL₁, effectiveStrain22_eq hper_f hL₂,
      effectiveStrain12_eq hper_f hL₁ hL₂]
    field_simp [hL₁.ne', hL₂.ne']
  have hRHS_int : cellInt L₁ L₂ (fun p ↦
      -partialX A p + partialY B p + partialX C p - partialY D p) = 0 := by
    rw [cellInt_sub ((hAx_c.fun_neg.fun_add hBy_c).fun_add hCx_c) hDy_c,
      cellInt_add (hAx_c.fun_neg.fun_add hBy_c) hCx_c,
      cellInt_add hAx_c.fun_neg hBy_c, cellInt_neg, hRHS_A, hRHS_B, hRHS_C, hRHS_D]; ring
  have h_eq : cellInt L₁ L₂ (fun p ↦
      χ₂₂ * partialX (dispU dx_m) p -
        χ₁₂ * (partialY (dispU dx_m) p + partialX (dispV dx_m) p) +
        χ₁₁ * partialY (dispV dx_m) p) =
      cellInt L₁ L₂ (fun p ↦ -partialX A p + partialY B p + partialX C p - partialY D p) := by
    dsimp only [cellInt]; congr 1; funext q; exact hdiv_id (pt q.1 q.2)
  rw [hLHS_int, hRHS_int] at h_eq
  exact (mul_eq_zero.mp h_eq).resolve_left (mul_ne_zero hL₁.ne' hL₂.ne')

/-- **Strain-curvature duality (effective mode form)**: if a `C²` doubly periodic surface `f`
with positive periods `L₁, L₂` admits a `C²` effective membrane mode `dx_m` and a `C²` effective
flexure mode `dx_b` of curvatures `(χ₁₁, χ₂₂, χ₁₂)`, then
`E₁₁ χ₂₂ - 2 E₁₂ χ₁₂ + E₂₂ χ₁₁ = 0`. -/
theorem effective_strain_curvature_orthogonality {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    effectiveStrain11 f dx_m L₁ * χ₂₂ - 2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
      effectiveStrain22 f dx_m L₂ * χ₁₁ = 0 := by
  obtain ⟨hiso_m, hper_wm, _⟩ := (isEffectiveMembraneMode_iff f L₁ L₂ dx_m).mp hmem
  obtain ⟨hiso_b, hcurv, _⟩ := (isEffectiveFlexureMode_iff f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂).mp hflex
  exact strainCurvatureForm_eq_zero_of_isometric hL₁ hL₂ hf hper_f hdx_m hiso_m hper_wm
    hdx_b hiso_b hcurv

/-- Matrix-pairing form of strain-curvature duality:
`strainCurvatureForm (effectiveStrainMatrix f dx_m L₁ L₂) (curvatureMatrix χ₁₁ χ₂₂ χ₁₂) = 0`. -/
theorem strainCurvatureForm_effectiveStrainMatrix_eq_zero {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    strainCurvatureForm (effectiveStrainMatrix f dx_m L₁ L₂)
      (curvatureMatrix χ₁₁ χ₂₂ χ₁₂) = 0 := by
  rw [effectiveStrainMatrix_def, curvatureMatrix_def, strainCurvatureForm_symm2x2]
  exact effective_strain_curvature_orthogonality hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex

/-- Weighted raw-strain form of strain-curvature duality on rectangular unit cells
`[0, L₁] × [0, L₂]`. -/
theorem rawEffective_strain_curvature_weighted_orthogonality {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    (rawEffectiveStrain11 f dx_m L₁ / L₁ ^ 2) * χ₂₂ -
      2 * (rawEffectiveStrain12 f dx_m L₁ L₂ / (L₁ * L₂)) * χ₁₂ +
      (rawEffectiveStrain22 f dx_m L₂ / L₂ ^ 2) * χ₁₁ = 0 := by
  have h := effective_strain_curvature_orthogonality hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex
  rw [rawEffectiveStrain11_eq_mul hper_f hL₁ dx_m, rawEffectiveStrain22_eq_mul hper_f hL₂ dx_m,
    rawEffectiveStrain12_eq_mul hper_f hL₁ hL₂ dx_m]
  have hl1 := hL₁.ne'; have hl2 := hL₂.ne'; field_simp [hl1, hl2]; linarith

/-- Unnormalized raw-strain form of strain-curvature duality on square unit cells
`[0, L] × [0, L]`. -/
theorem rawEffective_strain_curvature_orthogonality_of_eq_periods {f : ℝ² → ℝ} {L : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L L f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L L dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L L dx_b χ₁₁ χ₂₂ χ₁₂) :
    rawEffectiveStrain11 f dx_m L * χ₂₂ - 2 * rawEffectiveStrain12 f dx_m L L * χ₁₂ +
      rawEffectiveStrain22 f dx_m L * χ₁₁ = 0 := by
  have h := rawEffective_strain_curvature_weighted_orthogonality
    hL hL hf hper_f hdx_m hmem hdx_b hflex
  have hl := hL.ne'
  have hmul := congrArg (fun t : ℝ ↦ L ^ 2 * t) h
  have hnorm : L ^ 2 * ((rawEffectiveStrain11 f dx_m L / L ^ 2) * χ₂₂ -
      2 * (rawEffectiveStrain12 f dx_m L L / (L * L)) * χ₁₂ +
      (rawEffectiveStrain22 f dx_m L / L ^ 2) * χ₁₁) =
      rawEffectiveStrain11 f dx_m L * χ₂₂ - 2 * rawEffectiveStrain12 f dx_m L L * χ₁₂ +
        rawEffectiveStrain22 f dx_m L * χ₁₁ := by field_simp [hl]
  linarith [hmul, hnorm]

/-! ### Surface-level Poisson's ratio and principal-axis corollaries -/

/-- For a `C²` doubly periodic surface admitting a shearless effective membrane mode
(`effectiveStrain12 f dx_m L₁ L₂ = 0`, `effectiveStrain11 f dx_m L₁ ≠ 0`) and an effective flexure
mode with `χ₁₁ ≠ 0`, the ratio of effective axial strains is equal and opposite to the ratio of
effective normal curvatures, and `inPlanePoissonRatio = -outOfPlanePoissonRatio`. -/
theorem surface_poissonRatio_duality_of_shearless {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂)
    (hE12 : effectiveStrain12 f dx_m L₁ L₂ = 0)
    (hE11 : effectiveStrain11 f dx_m L₁ ≠ 0) (hχ11 : χ₁₁ ≠ 0) :
    effectiveStrain22 f dx_m L₂ / effectiveStrain11 f dx_m L₁ = -(χ₂₂ / χ₁₁) ∧
      inPlanePoissonRatio (effectiveStrain11 f dx_m L₁) (effectiveStrain22 f dx_m L₂) =
        -outOfPlanePoissonRatio χ₁₁ χ₂₂ :=
  poissonRatio_duality_of_shearless
    (effective_strain_curvature_orthogonality hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex)
    hE12 hE11 hχ11

/-- Generalized Poisson's ratio duality in principal strain axes for a `C²` doubly periodic surface:
there exists a planar rotation `rotMat θ` diagonalizing `effectiveStrainMatrix f dx_m L₁ L₂` in
which the rotated strain and curvature tensors satisfy `E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0` and
the opposite-ratio identity whenever `E' 0 0 ≠ 0` and `χ' 0 0 ≠ 0`. -/
theorem surface_principal_strain_duality {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    ∃ θ : ℝ,
      let E' := (rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ
      let χ' := (rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ
      (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧
        E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0 ∧
        (E' 0 0 ≠ 0 → χ' 0 0 ≠ 0 → E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0)) :=
  principal_strain_duality
    (effectiveStrainMatrix_isSymm f dx_m L₁ L₂) (curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂)
    (strainCurvatureForm_effectiveStrainMatrix_eq_zero hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex)

/-- Auxetic periodic shells bend anticlastically: if a `C²` doubly periodic surface admits an
auxetic effective membrane mode (`0 < (effectiveStrainMatrix f dx_m L₁ L₂).det`) and an effective
flexure mode of curvatures `(χ₁₁, χ₂₂, χ₁₂)`, then `(curvatureMatrix χ₁₁ χ₂₂ χ₁₂).det < 0`. -/
theorem surface_auxetic_det_curvature_neg {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂)
    (haux : 0 < (effectiveStrainMatrix f dx_m L₁ L₂).det) :
    (curvatureMatrix χ₁₁ χ₂₂ χ₁₂).det < 0 := by
  have hχ_ne : curvatureMatrix χ₁₁ χ₂₂ χ₁₂ ≠ 0 := by
    obtain ⟨_, _, hne⟩ := (isEffectiveFlexureMode_iff f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂).mp hflex
    intro hzero; rcases hne with h11 | h22 | h12
    · exact h11 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 0) hzero)
    · exact h22 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 1 1) hzero)
    · exact h12 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 1) hzero)
  exact auxetic_det_curvature_neg
    (effectiveStrainMatrix_isSymm f dx_m L₁ L₂) (curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂)
    (strainCurvatureForm_effectiveStrainMatrix_eq_zero hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex)
    haux hχ_ne

/-- Anauxetic periodic shells bend synclastically along the principal strain directions: if a `C²`
doubly periodic surface admits an anauxetic effective membrane mode
(`(effectiveStrainMatrix f dx_m L₁ L₂).det < 0`) and an effective flexure mode, then in principal
strain axes `rotMat θ`, the principal normal curvatures satisfy `0 ≤ χ' 0 0 * χ' 1 1`, and
`0 < χ' 0 0 * χ' 1 1` whenever at least one of `χ' 0 0`, `χ' 1 1` is nonzero. -/
theorem surface_anauxetic_principal_curvatures_pos {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂)
    (hanaux : (effectiveStrainMatrix f dx_m L₁ L₂).det < 0) :
    ∃ θ : ℝ,
      let E' := (rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ
      let χ' := (rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ
      (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧ E' 0 0 * E' 1 1 < 0 ∧ 0 ≤ χ' 0 0 * χ' 1 1 ∧
        ((χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0) → 0 < χ' 0 0 * χ' 1 1) := by
  have hE := effectiveStrainMatrix_isSymm f dx_m L₁ L₂
  have hχ := curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂
  have hdual := strainCurvatureForm_effectiveStrainMatrix_eq_zero
    hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex
  obtain ⟨θ, h01, h10⟩ := exists_rotMat_diag hE
  refine ⟨θ, ?_⟩; dsimp only
  have hQ := rotMat_transpose_mul_self θ
  have hE'_prod :
      ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 < 0 := by
    have hdet :
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ).det =
          ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
            ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 := by
      rw [Matrix.det_fin_two, h01]; ring
    linarith [det_conj_of_orth hQ (E := effectiveStrainMatrix f dx_m L₁ L₂)]
  have hdual' :
      ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
          ((rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ) 1 1 +
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 *
          ((rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ) 0 0 = 0 := by
    have h := strainCurvatureForm_conj_of_orth hE hχ hQ
    rw [hdual] at h; rw [strainCurvatureForm_def, h01] at h; linarith
  exact ⟨⟨h01, h10⟩, hE'_prod, anauxetic_principal_curvatures_nonneg hE'_prod hdual',
    fun hne ↦ anauxetic_principal_curvatures_pos hE'_prod hdual' hne⟩

end

end Papers.arxiv_2511_00223

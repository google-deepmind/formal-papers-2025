module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.DiskSVD.Transform
public import PaperLib.Analysis.RadonTransform.GaussianInversion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Domains, Discretizations, Weight Functions, and Convolutional Radon Operators

This module defines the continuous and discrete objects of Richard Huber's
*A Novel Interpretation of the Radon Transform's Ray- and Pixel-Driven Discretizations under
Balanced Resolutions* (`arXiv:2501.11451v1`), Sections 1–2.

## Main declarations

- `sinoDomain`, `sinoMeasure`, `unitDir`, `unitPerp`, `radonFun`, `backprojFun`:
  the sinogram domain $\mathcal{S} = [0, \pi) \times (-1, 1)$, unit direction vectors
  $\vartheta_\phi, \vartheta_\phi^\perp$, and point-level continuous Radon transform and
  backprojection on $\Omega = B(0, 1) \subset \mathbb{R}^2$.
- `Discretization`: spatial, angular, and detector grid parameters
  $\delta = (\delta_x, \delta_\phi, \delta_s)$ with pixels $X_{ij}$, $\Phi_q$, $S_p$
  and basis functions $u_{ij} = \chi_{X_{ij}} - \frac{1}{2}\chi_{\partial X_{ij}}$.
- `sBar`, `sUnder`, `kappa`, `rayWeight`, `pixelWeight`: Definition 1 weight functions
  $\omega_\delta^{\mathrm{rd}}$ and $\omega_\delta^{\mathrm{pd}}$.
- `convRadonFun`, `rayRadonFun`, `pixelRadonFun`, `convBackprojFun`, `rayBackprojFun`,
  `pixelBackprojFun`: Definition 2 point-level convolutional forward and backprojection
  operators.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators

/-- The sinogram domain $\mathcal{S} = [0, \pi) \times (-1, 1) \subset \mathbb{R}^2$. -/
noncomputable def sinoDomain : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) Real.pi ×ˢ Ioo (-1 : ℝ) 1

lemma sinoDomain_def :
    sinoDomain = Ico (0 : ℝ) Real.pi ×ˢ Ioo (-1 : ℝ) 1 := by rfl

@[simp]
theorem mem_sinoDomain_iff {p : ℝ × ℝ} :
    p ∈ sinoDomain ↔ (0 ≤ p.1 ∧ p.1 < Real.pi) ∧ (-1 < p.2 ∧ p.2 < 1) := by
  simp [sinoDomain_def, mem_prod, mem_Ico, mem_Ioo]

theorem measurableSet_sinoDomain : MeasurableSet sinoDomain := by
  rw [sinoDomain_def]; exact measurableSet_Ico.prod measurableSet_Ioo

/-- Lebesgue measure restricted to the sinogram domain $\mathcal{S}$. -/
noncomputable def sinoMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict sinoDomain

lemma sinoMeasure_def :
    sinoMeasure = (volume : Measure (ℝ × ℝ)).restrict sinoDomain := by rfl

theorem sinoMeasure_univ :
    sinoMeasure univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [sinoMeasure_def, Measure.restrict_apply_univ, sinoDomain_def, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero]
  rw [show (1 : ℝ) - (-1) = 2 by ring, ← ENNReal.ofReal_mul Real.pi_pos.le]
  ring_nf

instance instIsFiniteMeasureSinoMeasure : IsFiniteMeasure sinoMeasure :=
  ⟨by rw [sinoMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem sinoMeasure_real_univ : sinoMeasure.real univ = 2 * Real.pi := by
  rw [Measure.real, sinoMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- The unit direction vector $\vartheta_\phi = (\cos \phi, \sin \phi) \in \mathbb{R}^2$. -/
noncomputable def unitDir (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (unitCircleMap φ).1

lemma unitDir_def (φ : ℝ) : unitDir φ = (unitCircleMap φ).1 := by rfl

@[simp]
theorem unitDir_ofLp_zero (φ : ℝ) : (unitDir φ).ofLp 0 = Real.cos φ := by
  rw [unitDir_def]; exact unitCircleMap_ofLp_zero φ

@[simp]
theorem unitDir_ofLp_one (φ : ℝ) : (unitDir φ).ofLp 1 = Real.sin φ := by
  rw [unitDir_def]; exact unitCircleMap_ofLp_one φ

@[simp]
theorem norm_unitDir (φ : ℝ) : ‖unitDir φ‖ = 1 := by
  rw [unitDir_def]; exact mem_sphere_zero_iff_norm.mp (unitCircleMap φ).2

/-- The counterclockwise rotated unit vector $\vartheta_\phi^\perp = (-\sin \phi, \cos \phi)$. -/
noncomputable def unitPerp (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  perpUnit2 (unitDir φ)

lemma unitPerp_def (φ : ℝ) : unitPerp φ = perpUnit2 (unitDir φ) := by rfl

@[simp]
theorem unitPerp_ofLp_zero (φ : ℝ) : (unitPerp φ).ofLp 0 = -Real.sin φ := by
  simp [unitPerp_def, perpUnit2_ofLp_zero]

@[simp]
theorem unitPerp_ofLp_one (φ : ℝ) : (unitPerp φ).ofLp 1 = Real.cos φ := by
  simp [unitPerp_def, perpUnit2_ofLp_one]

@[simp]
theorem norm_unitPerp (φ : ℝ) : ‖unitPerp φ‖ = 1 := by
  rw [unitPerp_def, norm_perpUnit2, norm_unitDir]

theorem inner_eq_coord (x : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    ⟪x, unitDir φ⟫_ℝ = x.ofLp 0 * Real.cos φ + x.ofLp 1 * Real.sin φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem abs_inner_unitDir_le_norm (x : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    |⟪x, unitDir φ⟫_ℝ| ≤ ‖x‖ := by
  calc |⟪x, unitDir φ⟫_ℝ| ≤ ‖x‖ * ‖unitDir φ‖ := abs_real_inner_le_norm x (unitDir φ)
    _ = ‖x‖ := by simp

theorem norm_unitDir_sub_le (φ₁ φ₂ : ℝ) :
    ‖unitDir φ₁ - unitDir φ₂‖ ≤ |φ₁ - φ₂| := by
  have hsq : ‖unitDir φ₁ - unitDir φ₂‖ ^ 2 ≤ |φ₁ - φ₂| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, unitDir_ofLp_zero, unitDir_ofLp_one,
      Real.norm_eq_abs, sq_abs]
    have htrig : (Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2 =
        4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
      have hc := Real.cos_sub_cos φ₁ φ₂
      have hs := Real.sin_sub_sin φ₁ φ₂
      have hpy := Real.sin_sq_add_cos_sq ((φ₁ + φ₂) / 2)
      rw [hc, hs]
      calc (-2 * Real.sin ((φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 2)) ^ 2 +
            (2 * Real.sin ((φ₁ - φ₂) / 2) * Real.cos ((φ₁ + φ₂) / 2)) ^ 2
          = 4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 *
              (Real.sin ((φ₁ + φ₂) / 2) ^ 2 + Real.cos ((φ₁ + φ₂) / 2) ^ 2) := by ring
        _ = 4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by rw [hpy, mul_one]
    rw [htrig]
    have habs : |Real.sin ((φ₁ - φ₂) / 2)| ≤ |(φ₁ - φ₂) / 2| := Real.abs_sin_le_abs
    have hsq2 : Real.sin ((φ₁ - φ₂) / 2) ^ 2 ≤ ((φ₁ - φ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((φ₁ - φ₂) / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((φ₁ - φ₂) / 2))]) habs
    have h4 : 4 * ((φ₁ - φ₂) / 2) ^ 2 = |φ₁ - φ₂| ^ 2 := by rw [sq_abs]; ring
    linarith
  nlinarith [norm_nonneg (unitDir φ₁ - unitDir φ₂), abs_nonneg (φ₁ - φ₂)]

/-- Point-level continuous Radon transform on the unit disk $\Omega = B(0, 1)$,
$[\mathcal{R} f](\phi, s) = \int_{-\sqrt{1-s^2}}^{\sqrt{1-s^2}}
f(s\vartheta_\phi + t\vartheta_\phi^\perp)\,dt$. -/
noncomputable def radonFun (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℝ × ℝ) : ℝ :=
  radonDiskFun f (unitCircleMap p.1) p.2

lemma radonFun_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    radonFun f = fun p ↦ radonDiskFun f (unitCircleMap p.1) p.2 := by rfl

@[simp]
theorem radonFun_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFun f (φ, s) = radonDiskFun f (unitCircleMap φ) s := by rfl

theorem radonFun_eq_intervalIntegral (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    radonFun f (φ, s) =
      ∫ t in (-Real.sqrt (1 - s ^ 2))..(Real.sqrt (1 - s ^ 2)),
        f (s • unitDir φ + t • unitPerp φ) := by
  simpa [radonFun_apply, unitDir_def, unitPerp_def] using
    radonDiskFun_eq_intervalIntegral f (unitCircleMap φ) hs

/-- Point-level continuous backprojection $[\mathcal{R}^* g](x) =
\int_0^\pi g(\phi, x \cdot \vartheta_\phi)\,d\phi$. -/
noncomputable def backprojFun (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ φ in Ico (0 : ℝ) Real.pi, g (φ, ⟪x, unitDir φ⟫_ℝ)

lemma backprojFun_def (g : ℝ × ℝ → ℝ) :
    backprojFun g = fun x ↦ ∫ φ in Ico (0 : ℝ) Real.pi, g (φ, ⟪x, unitDir φ⟫_ℝ) := by rfl

@[simp]
theorem backprojFun_apply (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    backprojFun g x = ∫ φ in Ico (0 : ℝ) Real.pi, g (φ, ⟪x, unitDir φ⟫_ℝ) := by rfl

theorem backprojFun_eq_intervalIntegral (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    backprojFun g x = ∫ φ in (0 : ℝ)..Real.pi, g (φ, ⟪x, unitDir φ⟫_ℝ) := by
  rw [backprojFun_apply, intervalIntegral.integral_of_le Real.pi_pos.le,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]

/-- A discretization grid $\delta = (\delta_x, \delta_\phi, \delta_s)$ for the spatial domain
$[-1, 1]^2 \supset \Omega$ and the sinogram domain $\mathcal{S} = [0, \pi) \times (-1, 1)$. -/
structure Discretization where
  /-- Number of spatial pixels per coordinate axis ($N_x \in \mathbb{N}_+$). -/
  Nx : ℕ
  /-- Positivity of $N_x$. -/
  hNx : 0 < Nx
  /-- Number of detector pixels ($N_s \in \mathbb{N}_+$). -/
  Ns : ℕ
  /-- Positivity of $N_s$. -/
  hNs : 0 < Ns
  /-- Number of projection angles ($N_\phi \in \mathbb{N}_+$). -/
  Nphi : ℕ
  /-- Positivity of $N_\phi$. -/
  hNphi : 0 < Nphi
  /-- Strictly increasing projection angles $\phi_0 < \dots < \phi_{N_\phi - 1} \in [0, \pi)$. -/
  phi : Fin Nphi → ℝ
  /-- Strict monotonicity of the projection angles. -/
  hphi_strictMono : StrictMono phi
  /-- Lower bound $0 \le \phi_q$. -/
  hphi_nonneg : ∀ q, 0 ≤ phi q
  /-- Upper bound $\phi_q < \pi$. -/
  hphi_lt_pi : ∀ q, phi q < Real.pi

namespace Discretization

/-- Spatial pixel width $\delta_x = 2 / N_x$. -/
noncomputable def δx (d : Discretization) : ℝ := 2 / (d.Nx : ℝ)

lemma δx_def (d : Discretization) : d.δx = 2 / (d.Nx : ℝ) := by rfl

theorem δx_pos (d : Discretization) : 0 < d.δx := by
  rw [δx_def]; exact div_pos two_pos (Nat.cast_pos.mpr d.hNx)

theorem δx_ne_zero (d : Discretization) : d.δx ≠ 0 := d.δx_pos.ne'

theorem Nx_mul_δx (d : Discretization) : (d.Nx : ℝ) * d.δx = 2 := by
  rw [δx_def]; exact mul_div_cancel₀ 2 (Nat.cast_ne_zero.mpr d.hNx.ne')

/-- Detector pixel width $\delta_s = 2 / N_s$. -/
noncomputable def δs (d : Discretization) : ℝ := 2 / (d.Ns : ℝ)

lemma δs_def (d : Discretization) : d.δs = 2 / (d.Ns : ℝ) := by rfl

theorem δs_pos (d : Discretization) : 0 < d.δs := by
  rw [δs_def]; exact div_pos two_pos (Nat.cast_pos.mpr d.hNs)

theorem δs_ne_zero (d : Discretization) : d.δs ≠ 0 := d.δs_pos.ne'

theorem Ns_mul_δs (d : Discretization) : (d.Ns : ℝ) * d.δs = 2 := by
  rw [δs_def]; exact mul_div_cancel₀ 2 (Nat.cast_ne_zero.mpr d.hNs.ne')

/-- Spatial pixel center $x_{ij} = ((i + 1/2)\delta_x - 1, (j + 1/2)\delta_x - 1)$. -/
noncomputable def pixelCenter (d : Discretization) (i j : Fin d.Nx) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((i : ℝ) + 1 / 2) * d.δx - 1, ((j : ℝ) + 1 / 2) * d.δx - 1]

lemma pixelCenter_def (d : Discretization) (i j : Fin d.Nx) :
    d.pixelCenter i j =
      WithLp.toLp 2 ![((i : ℝ) + 1 / 2) * d.δx - 1, ((j : ℝ) + 1 / 2) * d.δx - 1] := by rfl

@[simp]
theorem pixelCenter_ofLp_zero (d : Discretization) (i j : Fin d.Nx) :
    (d.pixelCenter i j).ofLp 0 = ((i : ℝ) + 1 / 2) * d.δx - 1 := by rfl

@[simp]
theorem pixelCenter_ofLp_one (d : Discretization) (i j : Fin d.Nx) :
    (d.pixelCenter i j).ofLp 1 = ((j : ℝ) + 1 / 2) * d.δx - 1 := by rfl

/-- Closed spatial pixel $X_{ij} = x_{ij} + [-\delta_x / 2, \delta_x / 2]^2$. -/
noncomputable def pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| ≤ d.δx / 2 ∧
       |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| ≤ d.δx / 2}

lemma pixelSquare_def (d : Discretization) (i j : Fin d.Nx) :
    d.pixelSquare i j =
      {x | |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| ≤ d.δx / 2 ∧
           |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| ≤ d.δx / 2} := by rfl

@[simp]
theorem mem_pixelSquare_iff (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ d.pixelSquare i j ↔
      |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| ≤ d.δx / 2 ∧
      |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| ≤ d.δx / 2 := by
  rw [pixelSquare_def d]; exact Iff.rfl

/-- Open interior of the spatial pixel $X_{ij}$. -/
noncomputable def pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| < d.δx / 2 ∧
       |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| < d.δx / 2}

lemma pixelOpenSquare_def (d : Discretization) (i j : Fin d.Nx) :
    d.pixelOpenSquare i j =
      {x | |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| < d.δx / 2 ∧
           |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| < d.δx / 2} := by rfl

@[simp]
theorem mem_pixelOpenSquare_iff (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ d.pixelOpenSquare i j ↔
      |x.ofLp 0 - (d.pixelCenter i j).ofLp 0| < d.δx / 2 ∧
      |x.ofLp 1 - (d.pixelCenter i j).ofLp 1| < d.δx / 2 := by
  rw [pixelOpenSquare_def d]; exact Iff.rfl

/-- Pixel basis function $u_{ij} = \chi_{X_{ij}} - \frac{1}{2}\chi_{\partial X_{ij}}$. -/
noncomputable def pixelBasis (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x -
    (1 / 2 : ℝ) * (frontier (d.pixelSquare i j)).indicator (fun _ ↦ (1 : ℝ)) x

lemma pixelBasis_def (d : Discretization) (i j : Fin d.Nx) :
    d.pixelBasis i j = fun x ↦
      (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x -
        (1 / 2 : ℝ) * (frontier (d.pixelSquare i j)).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

@[simp]
theorem pixelBasis_apply (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d.pixelBasis i j x =
      (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x -
        (1 / 2 : ℝ) * (frontier (d.pixelSquare i j)).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Linear combination $f_\delta = \sum_{i,j} c_{ij} u_{ij} \in U_\delta$. -/
noncomputable def pixelFunc (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, c i j * d.pixelBasis i j x

lemma pixelFunc_def (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ) :
    d.pixelFunc c = fun x ↦ ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, c i j * d.pixelBasis i j x := by rfl

@[simp]
theorem pixelFunc_apply (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d.pixelFunc c x = ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, c i j * d.pixelBasis i j x := by rfl

/-- The finite-dimensional pixel space $U_\delta = \mathrm{span}\{u_{ij}\}$. -/
noncomputable def discreteImageSpace (d : Discretization) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Submodule.span ℝ (Set.range fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelBasis ij.1 ij.2)

lemma discreteImageSpace_def (d : Discretization) :
    d.discreteImageSpace =
      Submodule.span ℝ (Set.range fun ij : Fin d.Nx × Fin d.Nx ↦ d.pixelBasis ij.1 ij.2) := by rfl

/-- Left endpoint $\frac{\phi_{q-1} + \phi_q}{2}$ of the unwrapped angular pixel $\Phi_q$. -/
noncomputable def angleLeft (d : Discretization) (q : Fin d.Nphi) : ℝ :=
  if h : q.1 = 0 then
    (d.phi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩ - Real.pi + d.phi q) / 2
  else
    (d.phi ⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) q.2⟩ +
      d.phi q) / 2

lemma angleLeft_def (d : Discretization) (q : Fin d.Nphi) :
    d.angleLeft q =
      if h : q.1 = 0 then
        (d.phi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩ - Real.pi + d.phi q) / 2
      else
        (d.phi ⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) q.2⟩ +
          d.phi q) / 2 := by rfl

/-- Right endpoint $\frac{\phi_{q+1} + \phi_q}{2}$ of the unwrapped angular pixel $\Phi_q$. -/
noncomputable def angleRight (d : Discretization) (q : Fin d.Nphi) : ℝ :=
  if h : q.1 + 1 < d.Nphi then
    (d.phi ⟨q.1 + 1, h⟩ + d.phi q) / 2
  else
    (d.phi ⟨0, d.hNphi⟩ + Real.pi + d.phi q) / 2

lemma angleRight_def (d : Discretization) (q : Fin d.Nphi) :
    d.angleRight q =
      if h : q.1 + 1 < d.Nphi then
        (d.phi ⟨q.1 + 1, h⟩ + d.phi q) / 2
      else
        (d.phi ⟨0, d.hNphi⟩ + Real.pi + d.phi q) / 2 := by rfl

/-- Width $|\Phi_q| = \frac{\phi_{q+1} - \phi_{q-1}}{2}$ of the $q$-th angular pixel. -/
noncomputable def angleWidth (d : Discretization) (q : Fin d.Nphi) : ℝ :=
  d.angleRight q - d.angleLeft q

lemma angleWidth_def (d : Discretization) (q : Fin d.Nphi) :
    d.angleWidth q = d.angleRight q - d.angleLeft q := by rfl

/-- Angular resolution $\delta_\phi = \max_{q \in [N_\phi]} |\Phi_q|$. -/
noncomputable def δphi (d : Discretization) : ℝ :=
  Finset.univ.sup' ⟨⟨0, d.hNphi⟩, Finset.mem_univ _⟩ d.angleWidth

lemma δphi_def (d : Discretization) :
    d.δphi = Finset.univ.sup' ⟨⟨0, d.hNphi⟩, Finset.mem_univ _⟩ d.angleWidth := by rfl

theorem angleWidth_le_δphi (d : Discretization) (q : Fin d.Nphi) :
    d.angleWidth q ≤ d.δphi := by
  rw [δphi_def]; exact Finset.le_sup' d.angleWidth (Finset.mem_univ q)

/-- $\pi$-periodic wrap mapping $(-\pi, 2\pi)$ into $[0, \pi)$. -/
noncomputable def wrapPi (θ : ℝ) : ℝ :=
  if θ < 0 then θ + Real.pi else if Real.pi ≤ θ then θ - Real.pi else θ

lemma wrapPi_def (θ : ℝ) :
    wrapPi θ = if θ < 0 then θ + Real.pi else if Real.pi ≤ θ then θ - Real.pi else θ := by rfl

/-- The unwrapped angular interval $\left[\frac{\phi_{q-1}+\phi_q}{2},
\frac{\phi_{q+1}+\phi_q}{2}\right)$. -/
noncomputable def rawAnglePixel (d : Discretization) (q : Fin d.Nphi) : Set ℝ :=
  Ico (d.angleLeft q) (d.angleRight q)

lemma rawAnglePixel_def (d : Discretization) (q : Fin d.Nphi) :
    d.rawAnglePixel q = Ico (d.angleLeft q) (d.angleRight q) := by rfl

/-- The $\pi$-periodically projected angular pixel $\Phi_q \subseteq [0, \pi)$. -/
noncomputable def anglePixel (d : Discretization) (q : Fin d.Nphi) : Set ℝ :=
  wrapPi '' d.rawAnglePixel q

lemma anglePixel_def (d : Discretization) (q : Fin d.Nphi) :
    d.anglePixel q = wrapPi '' d.rawAnglePixel q := by rfl

/-- Detector pixel center $s_p = (p + 1/2)\delta_s - 1$. -/
noncomputable def detCenter (d : Discretization) (p : Fin d.Ns) : ℝ :=
  ((p : ℝ) + 1 / 2) * d.δs - 1

lemma detCenter_def (d : Discretization) (p : Fin d.Ns) :
    d.detCenter p = ((p : ℝ) + 1 / 2) * d.δs - 1 := by rfl

/-- Detector pixel $S_p = [s_p - \delta_s / 2, s_p + \delta_s / 2)$. -/
noncomputable def detPixel (d : Discretization) (p : Fin d.Ns) : Set ℝ :=
  Ico (d.detCenter p - d.δs / 2) (d.detCenter p + d.δs / 2)

lemma detPixel_def (d : Discretization) (p : Fin d.Ns) :
    d.detPixel p = Ico (d.detCenter p - d.δs / 2) (d.detCenter p + d.δs / 2) := by rfl

/-- Discrete sinogram space $V_\delta = \mathrm{span}\{\chi_{\Phi_q \times S_p}\}$. -/
noncomputable def discreteSinoSpace (d : Discretization) :
    Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun qp : Fin d.Nphi × Fin d.Ns ↦
    (d.anglePixel qp.1 ×ˢ d.detPixel qp.2).indicator (fun _ ↦ (1 : ℝ)))

lemma discreteSinoSpace_def (d : Discretization) :
    d.discreteSinoSpace =
      Submodule.span ℝ (Set.range fun qp : Fin d.Nphi × Fin d.Ns ↦
        (d.anglePixel qp.1 ×ˢ d.detPixel qp.2).indicator (fun _ ↦ (1 : ℝ))) := by rfl

end Discretization

/-! ### Definition 1: Ray-driven and pixel-driven weight functions -/

/-- Upper support radius $\overline{s}(\phi) = \frac{\delta_x}{2}(|\cos \phi| + |\sin \phi|)$. -/
noncomputable def sBar (d : Discretization) (φ : ℝ) : ℝ :=
  (d.δx / 2) * (|Real.cos φ| + |Real.sin φ|)

lemma sBar_def (d : Discretization) (φ : ℝ) :
    sBar d φ = (d.δx / 2) * (|Real.cos φ| + |Real.sin φ|) := by rfl

/-- Inner plateau radius $\underline{s}(\phi) = \frac{\delta_x}{2}||\cos \phi| - |\sin \phi||$. -/
noncomputable def sUnder (d : Discretization) (φ : ℝ) : ℝ :=
  (d.δx / 2) * |(|Real.cos φ| - |Real.sin φ|)|

lemma sUnder_def (d : Discretization) (φ : ℝ) :
    sUnder d φ = (d.δx / 2) * |(|Real.cos φ| - |Real.sin φ|)| := by rfl

/-- Peak chord-length factor $\kappa(\phi) = \min\{1/|\cos \phi|, 1/|\sin \phi|\}
= (\max(|\cos \phi|, |\sin \phi|))^{-1}$. -/
noncomputable def kappa (φ : ℝ) : ℝ :=
  (max |Real.cos φ| |Real.sin φ|)⁻¹

lemma kappa_def (φ : ℝ) :
    kappa φ = (max |Real.cos φ| |Real.sin φ|)⁻¹ := by rfl

theorem kappa_eq_min_inv {φ : ℝ} (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0) :
    kappa φ = min (|Real.cos φ|⁻¹) (|Real.sin φ|⁻¹) := by
  rw [kappa_def]
  have hc' : 0 < |Real.cos φ| := abs_pos.mpr hc
  have hs' : 0 < |Real.sin φ| := abs_pos.mpr hs
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ hc' h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ hs' h)]

/-- Ray-driven weight function $\omega_\delta^{\mathrm{rd}}(\phi, t)$ (Definition 1, eq. (4)). -/
noncomputable def rayWeight (d : Discretization) (φ t : ℝ) : ℝ :=
  (1 / d.δx) *
    if sUnder d φ ≤ |t| ∧ |t| < sBar d φ then
      (sBar d φ - |t|) / (d.δx * |Real.cos φ * Real.sin φ|)
    else if |t| < sUnder d φ then
      kappa φ
    else if (φ = 0 ∨ φ = Real.pi / 2) ∧ |t| = sBar d φ then
      1 / 2
    else
      0

lemma rayWeight_def (d : Discretization) (φ t : ℝ) :
    rayWeight d φ t =
      (1 / d.δx) *
        (if sUnder d φ ≤ |t| ∧ |t| < sBar d φ then
          (sBar d φ - |t|) / (d.δx * |Real.cos φ * Real.sin φ|)
        else if |t| < sUnder d φ then
          kappa φ
        else if (φ = 0 ∨ φ = Real.pi / 2) ∧ |t| = sBar d φ then
          1 / 2
        else
          0) := by rfl

/-- Pixel-driven weight function $\omega_\delta^{\mathrm{pd}}(t) =
\frac{1}{\delta_s^2}\max\{\delta_s - |t|, 0\}$ (Definition 1, eq. (5)). -/
noncomputable def pixelWeight (d : Discretization) (t : ℝ) : ℝ :=
  (1 / d.δs ^ 2) * max (d.δs - |t|) 0

lemma pixelWeight_def (d : Discretization) (t : ℝ) :
    pixelWeight d t = (1 / d.δs ^ 2) * max (d.δs - |t|) 0 := by rfl

@[simp]
theorem pixelWeight_neg (d : Discretization) (t : ℝ) :
    pixelWeight d (-t) = pixelWeight d t := by
  simp [pixelWeight_def d]

theorem pixelWeight_nonneg (d : Discretization) (t : ℝ) :
    0 ≤ pixelWeight d t := by
  rw [pixelWeight_def d]; exact mul_nonneg (by positivity) (le_max_right _ _)

theorem pixelWeight_eq_zero_of_le_abs (d : Discretization) {t : ℝ} (ht : d.δs ≤ |t|) :
    pixelWeight d t = 0 := by
  rw [pixelWeight_def d, max_eq_right (by linarith), mul_zero]

/-! ### Definition 2: Convolutional Radon transform and backprojection (point-level) -/

/-- Point-level convolutional Radon transform $[\mathcal{R}_\omega f](\phi, s)$
(Definition 2, eq. (6)). -/
noncomputable def convRadonFun (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) : ℝ :=
  ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
    (d.anglePixel q ×ˢ d.detPixel p).indicator (fun _ ↦ (1 : ℝ)) ps *
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ x in d.pixelSquare i j, f x ∂diskMeasure

lemma convRadonFun_def (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    convRadonFun d ω f = fun ps ↦
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        (d.anglePixel q ×ˢ d.detPixel p).indicator (fun _ ↦ (1 : ℝ)) ps *
          ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
            ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
              ∫ x in d.pixelSquare i j, f x ∂diskMeasure := by rfl

@[simp]
theorem convRadonFun_apply (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) :
    convRadonFun d ω f ps =
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        (d.anglePixel q ×ˢ d.detPixel p).indicator (fun _ ↦ (1 : ℝ)) ps *
          ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
            ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
              ∫ x in d.pixelSquare i j, f x ∂diskMeasure := by rfl

/-- Point-level ray-driven Radon transform $\mathcal{R}_\delta^{\mathrm{rd}}$. -/
noncomputable def rayRadonFun (d : Discretization)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) : ℝ :=
  convRadonFun d (rayWeight d) f ps

lemma rayRadonFun_def (d : Discretization) :
    rayRadonFun d = convRadonFun d (rayWeight d) := by rfl

/-- Point-level pixel-driven Radon transform $\mathcal{R}_\delta^{\mathrm{pd}}$. -/
noncomputable def pixelRadonFun (d : Discretization)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ps : ℝ × ℝ) : ℝ :=
  convRadonFun d (fun _ t ↦ pixelWeight d t) f ps

lemma pixelRadonFun_def (d : Discretization) :
    pixelRadonFun d = convRadonFun d (fun _ t ↦ pixelWeight d t) := by rfl

/-- Point-level convolutional backprojection $[\mathcal{R}_\omega^* g](x)$
(Definition 2, eq. (7)). -/
noncomputable def convBackprojFun (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
    (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x *
      ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure

lemma convBackprojFun_def (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) :
    convBackprojFun d ω g = fun x ↦
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x *
          ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
            ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
              ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure := by rfl

@[simp]
theorem convBackprojFun_apply (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convBackprojFun d ω g x =
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x *
          ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
            ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
              ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure := by rfl

/-- Point-level ray-driven backprojection $(\mathcal{R}_\delta^{\mathrm{rd}})^*$. -/
noncomputable def rayBackprojFun (d : Discretization)
    (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  convBackprojFun d (rayWeight d) g x

lemma rayBackprojFun_def (d : Discretization) :
    rayBackprojFun d = convBackprojFun d (rayWeight d) := by rfl

/-- Point-level pixel-driven backprojection $(\mathcal{R}_\delta^{\mathrm{pd}})^*$. -/
noncomputable def pixelBackprojFun (d : Discretization)
    (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  convBackprojFun d (fun _ t ↦ pixelWeight d t) g x

lemma pixelBackprojFun_def (d : Discretization) :
    pixelBackprojFun d = convBackprojFun d (fun _ t ↦ pixelWeight d t) := by rfl

end Papers.arxiv_2501_11451

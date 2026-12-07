module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.KirchhoffIntegral

/-!
# Rotated Spherical Coordinate Reduction

Formalizes the field-point-aligned rotated spherical coordinate reduction of Section 2.3,
reusing `RotatedSphereFrame`, `rotatedUnitVec`, `rotatedSpherePoint`,
`rotatedDist`, and `geomFactorF0`--`geomFactorF3` from `Papers.arxiv_2506_04809.Defs`:
1. Latitude-circle distance invariance $R(\psi) = \sqrt{\rho^2 + a^2 - 2\rho a \cos\psi}$
   (`dispDist_rotatedSpherePoint`) and geometric inner-product decompositions
   (`inner_unitDir_rotatedUnitVec_eq_f0`, `inner_unitDir_obsNormal_eq`,
   `inner_obsNormal_rotatedUnitVec_eq`, Eqs. (16a)-(16c), `Manuscript.tex:567-611`).
2. Azimuthal Fourier moments (`azimuthalMoment0`, `azimuthalMomentC`, `azimuthalMomentS`),
   reduced 1D elevation integrals (`kirchhoffReducedIntegral`, `kirchhoffNormalReducedIntegral`),
   and literal outer-derivative formulations (`kirchhoffReducedOuterDeriv`,
   `kirchhoffNormalReducedOuterDeriv`) for Eq. (14) (`Manuscript.tex:479-499`) and
   Eq. (15) (`Manuscript.tex:501-563`).
3. Exact azimuthal reduction identities `kirchhoffIntegrand_azimuthal_eq` and
   `kirchhoffNormalIntegrand_azimuthal_eq`.

## Formalization notes

None for Section 2.3; see `README.md` (`## Formalization Notes`) for discrepancies in Section 2.2
and Algorithms 4--5.
-/

public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2506_04809

/-! ### Field-point-aligned orthonormal frame and distance invariance along $\gamma$ -/

/-- Non-degenerate benchmark instantiation at field radius $\rho = 2$ outside a sphere of radius
$a = 1$ (Section 3, line 786): $R(\psi) > 0$ for every elevation angle $\psi \in \mathbb{R}$. -/
theorem standardRotatedSphereFrame_benchmark_dist (ψ : ℝ) :
    0 < rotatedDist 1 (standardRotatedSphereFrame 2).ρ ψ := by
  rw [rotatedDist_def, standardRotatedSphereFrame_ρ]
  apply Real.sqrt_pos.mpr
  have hcos : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  linarith

private lemma inner_rotatedUnitVec_self {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    inner ℝ (rotatedUnitVec F ψ γ) (rotatedUnitVec F ψ γ) = 1 := by
  have he11 : inner ℝ F.e₁ F.e₁ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₁, one_pow]
  have he22 : inner ℝ F.e₂ F.e₂ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₂, one_pow]
  have he33 : inner ℝ F.e₃ F.e₃ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₃, one_pow]
  have he21 : inner ℝ F.e₂ F.e₁ = 0 := by rw [real_inner_comm, F.inner_e₁_e₂]
  have he31 : inner ℝ F.e₃ F.e₁ = 0 := by rw [real_inner_comm, F.inner_e₁_e₃]
  have he32 : inner ℝ F.e₃ F.e₂ = 0 := by rw [real_inner_comm, F.inner_e₂_e₃]
  simp only [rotatedUnitVec_def, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, he11, he22, he33, F.inner_e₁_e₂, F.inner_e₁_e₃, F.inner_e₂_e₃,
    he21, he31, he32]
  linear_combination Real.sin ψ ^ 2 * Real.cos_sq_add_sin_sq γ + Real.cos_sq_add_sin_sq ψ

/-- Every point `rotatedUnitVec F ψ γ` lies on the unit sphere $\mathbb{S}^2$. -/
theorem norm_rotatedUnitVec {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    ‖rotatedUnitVec F ψ γ‖ = 1 := by
  have hsq : ‖rotatedUnitVec F ψ γ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_rotatedUnitVec_self]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Inner product of $\mathbf{e}_3$ with $\hat{\mathbf{u}}(\psi, \gamma)$ equals $\cos\psi$. -/
theorem inner_e₃_rotatedUnitVec {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    inner ℝ F.e₃ (rotatedUnitVec F ψ γ) = Real.cos ψ := by
  have he31 : inner ℝ F.e₃ F.e₁ = 0 := by rw [real_inner_comm, F.inner_e₁_e₃]
  have he32 : inner ℝ F.e₃ F.e₂ = 0 := by rw [real_inner_comm, F.inner_e₂_e₃]
  have he33 : inner ℝ F.e₃ F.e₃ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e₃, one_pow]
  simp only [rotatedUnitVec_def, inner_add_right, inner_smul_right, he31, he32, he33]
  ring

/-- Distance invariance along latitude circles: for any azimuthal angle $\gamma \in \mathbb{R}$,
$\|\mathbf{x} - \mathbf{x}_1(\psi, \gamma)\| = \sqrt{\rho^2 + a^2 - 2\rho a\cos\psi}$ is
independent of $\gamma$ (Eq. (14), `Manuscript.tex:479-499`). -/
theorem dispDist_rotatedSpherePoint {x : E3} (F : RotatedSphereFrame x) (a ψ γ : ℝ) :
    dispDist x (rotatedSpherePoint F a ψ γ) = rotatedDist a F.ρ ψ := by
  rw [dispDist_apply, rotatedDist_def, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have hx : x - rotatedSpherePoint F a ψ γ = F.ρ • F.e₃ - rotatedSpherePoint F a ψ γ :=
    congrArg (· - rotatedSpherePoint F a ψ γ) F.x_eq
  rw [hx, rotatedSpherePoint_def, norm_sub_sq_real, norm_smul, norm_smul,
    F.norm_e₃, norm_rotatedUnitVec, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_e₃_rotatedUnitVec]
  ring

/-! ### Geometric direction factors $f_0, f_1, f_2, f_3$ and azimuthal Fourier moments -/

/-- Exact identity $\hat{\mathbf{r}}\cdot\hat{\mathbf{n}}_1 = f_0(\psi)$ in rotated spherical
coordinates (Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
theorem inner_unitDir_rotatedUnitVec_eq_f0 {x : E3} (F : RotatedSphereFrame x) (a ψ γ : ℝ) :
    inner ℝ (unitDir x (rotatedSpherePoint F a ψ γ)) (rotatedUnitVec F ψ γ) =
      geomFactorF0 a F.ρ ψ := by
  rw [unitDir_apply, ← dispDist_apply, dispDist_rotatedSpherePoint, geomFactorF0_def,
    inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
  congr 1
  have hx : x - rotatedSpherePoint F a ψ γ = F.ρ • F.e₃ - rotatedSpherePoint F a ψ γ :=
    congrArg (· - rotatedSpherePoint F a ψ γ) F.x_eq
  rw [hx, rotatedSpherePoint_def, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, inner_e₃_rotatedUnitVec, inner_rotatedUnitVec_self]
  ring

/-- Exact decomposition of $\hat{\mathbf{r}}\cdot\hat{\mathbf{n}}$ in rotated spherical
coordinates: $\hat{\mathbf{r}}\cdot\hat{\mathbf{n}} = -(f_1\cos\gamma + f_2\sin\gamma + f_3)$,
where $n_x = \hat{\mathbf{n}}\cdot\mathbf{e}_1$, $n_y = \hat{\mathbf{n}}\cdot\mathbf{e}_2$,
$n_z = \hat{\mathbf{n}}\cdot\mathbf{e}_3$. -/
theorem inner_unitDir_obsNormal_eq {x : E3} (F : RotatedSphereFrame x) (a ψ γ : ℝ) (n : E3) :
    inner ℝ (unitDir x (rotatedSpherePoint F a ψ γ)) n =
      -(geomFactorF1 a F.ρ (inner ℝ n F.e₁) ψ * Real.cos γ +
        geomFactorF2 a F.ρ (inner ℝ n F.e₂) ψ * Real.sin γ +
        geomFactorF3 a F.ρ (inner ℝ n F.e₃) ψ) := by
  rw [unitDir_apply, ← dispDist_apply, dispDist_rotatedSpherePoint,
    geomFactorF1_def, geomFactorF2_def, geomFactorF3_def, inner_smul_left, RCLike.conj_to_real]
  have hx : x - rotatedSpherePoint F a ψ γ = F.ρ • F.e₃ - rotatedSpherePoint F a ψ γ :=
    congrArg (· - rotatedSpherePoint F a ψ γ) F.x_eq
  rw [hx, rotatedSpherePoint_def, rotatedUnitVec_def, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm F.e₁ n, real_inner_comm F.e₂ n, real_inner_comm F.e₃ n]
  ring

/-- Exact decomposition of $\hat{\mathbf{n}}\cdot\hat{\mathbf{n}}_1$ in rotated spherical
coordinates: $n_x\sin\psi\cos\gamma + n_y\sin\psi\sin\gamma + n_z\cos\psi$. -/
theorem inner_obsNormal_rotatedUnitVec_eq {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) (n : E3) :
    inner ℝ n (rotatedUnitVec F ψ γ) =
      inner ℝ n F.e₁ * Real.sin ψ * Real.cos γ +
        inner ℝ n F.e₂ * Real.sin ψ * Real.sin γ +
        inner ℝ n F.e₃ * Real.cos ψ := by
  rw [rotatedUnitVec_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right]
  ring

/-- Zeroth azimuthal Fourier moment $Q_0(\psi, \tau) = \int_0^{2\pi} g(\psi, \gamma, \tau)\,d\gamma$
(Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
def azimuthalMoment0 (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) : ℝ :=
  ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ

theorem azimuthalMoment0_def (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) :
    azimuthalMoment0 g ψ τ = ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ := by rfl

/-- Cosine azimuthal Fourier moment $Q_C(\psi, \tau) = \int_0^{2\pi} g(\psi, \gamma, \tau)
\cos\gamma\,d\gamma$ (Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
def azimuthalMomentC (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) : ℝ :=
  ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.cos γ

theorem azimuthalMomentC_def (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) :
    azimuthalMomentC g ψ τ = ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.cos γ := by rfl

/-- Sine azimuthal Fourier moment $Q_S(\psi, \tau) = \int_0^{2\pi} g(\psi, \gamma, \tau)
\sin\gamma\,d\gamma$ (Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
def azimuthalMomentS (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) : ℝ :=
  ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.sin γ

theorem azimuthalMomentS_def (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ) :
    azimuthalMomentS g ψ τ = ∫ γ in (0 : ℝ)..(2 * Real.pi), g ψ γ τ * Real.sin γ := by rfl

/-! ### Reduced 1D elevation integrals (Eqs. (14)-(15), `Manuscript.tex:479-563`) -/

/-- Reduced 1D elevation integral for the acoustic pressure $p(\mathbf{x}, t)$ in rotated
spherical coordinates (Eq. (14), `Manuscript.tex:479-499`). -/
def kirchhoffReducedIntegral (a c ρ : ℝ) (P₀ dP₀dt N₀ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (a ^ 2 / (4 * Real.pi)) *
    ∫ ψ in (0 : ℝ)..Real.pi,
      (let R := rotatedDist a ρ ψ
       let τ := t - R / c
       let f₀ := geomFactorF0 a ρ ψ
       (f₀ / (R * c) * dP₀dt ψ τ + f₀ / R ^ 2 * P₀ ψ τ - N₀ ψ τ / R) * Real.sin ψ)

theorem kirchhoffReducedIntegral_def (a c ρ : ℝ) (P₀ dP₀dt N₀ : ℝ → ℝ → ℝ) (t : ℝ) :
    kirchhoffReducedIntegral a c ρ P₀ dP₀dt N₀ t =
      (a ^ 2 / (4 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (let R := rotatedDist a ρ ψ
           let τ := t - R / c
           let f₀ := geomFactorF0 a ρ ψ
           (f₀ / (R * c) * dP₀dt ψ τ + f₀ / R ^ 2 * P₀ ψ τ - N₀ ψ τ / R) * Real.sin ψ) := by rfl

/-- Reduced 1D elevation integral for the normal derivative $\partial p(\mathbf{x}, t)/\partial n$
in rotated spherical coordinates (Eq. (15), `Manuscript.tex:501-563`). -/
def kirchhoffNormalReducedIntegral (a c ρ nx ny nz : ℝ)
    (P₀ P_C P_S dP₀dt dP_Cdt dP_Sdt d2P₀dt2 d2P_Cdt2 d2P_Sdt2
     N₀ N_C N_S dN₀dt dN_Cdt dN_Sdt : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (a ^ 2 / (4 * Real.pi)) *
    ∫ ψ in (0 : ℝ)..Real.pi,
      (let R := rotatedDist a ρ ψ; let τ := t - R / c
       let f₀ := geomFactorF0 a ρ ψ; let f₁ := geomFactorF1 a ρ nx ψ
       let f₂ := geomFactorF2 a ρ ny ψ; let f₃ := geomFactorF3 a ρ nz ψ
       let d2Plin := f₁ * d2P_Cdt2 ψ τ + f₂ * d2P_Sdt2 ψ τ + f₃ * d2P₀dt2 ψ τ
       let dPlin := f₁ * dP_Cdt ψ τ + f₂ * dP_Sdt ψ τ + f₃ * dP₀dt ψ τ
       let Plin := f₁ * P_C ψ τ + f₂ * P_S ψ τ + f₃ * P₀ ψ τ
       let dPn := nx * Real.sin ψ * dP_Cdt ψ τ + ny * Real.sin ψ * dP_Sdt ψ τ +
         nz * Real.cos ψ * dP₀dt ψ τ
       let Pn := nx * Real.sin ψ * P_C ψ τ + ny * Real.sin ψ * P_S ψ τ +
         nz * Real.cos ψ * P₀ ψ τ
       let dNlin := f₁ * dN_Cdt ψ τ + f₂ * dN_Sdt ψ τ + f₃ * dN₀dt ψ τ
       let Nlin := f₁ * N_C ψ τ + f₂ * N_S ψ τ + f₃ * N₀ ψ τ
       (f₀ / (R * c ^ 2) * d2Plin + 1 / (R ^ 2 * c) * dPn + 3 * f₀ / (R ^ 2 * c) * dPlin +
         1 / R ^ 3 * Pn + 3 * f₀ / R ^ 3 * Plin - 1 / (R * c) * dNlin -
         1 / R ^ 2 * Nlin) * Real.sin ψ)

theorem kirchhoffNormalReducedIntegral_def (a c ρ nx ny nz : ℝ)
    (P₀ P_C P_S dP₀dt dP_Cdt dP_Sdt d2P₀dt2 d2P_Cdt2 d2P_Sdt2
     N₀ N_C N_S dN₀dt dN_Cdt dN_Sdt : ℝ → ℝ → ℝ) (t : ℝ) :
    kirchhoffNormalReducedIntegral a c ρ nx ny nz
        P₀ P_C P_S dP₀dt dP_Cdt dP_Sdt d2P₀dt2 d2P_Cdt2 d2P_Sdt2
        N₀ N_C N_S dN₀dt dN_Cdt dN_Sdt t =
      (a ^ 2 / (4 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (let R := rotatedDist a ρ ψ; let τ := t - R / c
           let f₀ := geomFactorF0 a ρ ψ; let f₁ := geomFactorF1 a ρ nx ψ
           let f₂ := geomFactorF2 a ρ ny ψ; let f₃ := geomFactorF3 a ρ nz ψ
           let d2Plin := f₁ * d2P_Cdt2 ψ τ + f₂ * d2P_Sdt2 ψ τ + f₃ * d2P₀dt2 ψ τ
           let dPlin := f₁ * dP_Cdt ψ τ + f₂ * dP_Sdt ψ τ + f₃ * dP₀dt ψ τ
           let Plin := f₁ * P_C ψ τ + f₂ * P_S ψ τ + f₃ * P₀ ψ τ
           let dPn := nx * Real.sin ψ * dP_Cdt ψ τ + ny * Real.sin ψ * dP_Sdt ψ τ +
             nz * Real.cos ψ * dP₀dt ψ τ
           let Pn := nx * Real.sin ψ * P_C ψ τ + ny * Real.sin ψ * P_S ψ τ +
             nz * Real.cos ψ * P₀ ψ τ
           let dNlin := f₁ * dN_Cdt ψ τ + f₂ * dN_Sdt ψ τ + f₃ * dN₀dt ψ τ
           let Nlin := f₁ * N_C ψ τ + f₂ * N_S ψ τ + f₃ * N₀ ψ τ
           (f₀ / (R * c ^ 2) * d2Plin + 1 / (R ^ 2 * c) * dPn + 3 * f₀ / (R ^ 2 * c) * dPlin +
             1 / R ^ 3 * Pn + 3 * f₀ / R ^ 3 * Plin - 1 / (R * c) * dNlin -
             1 / R ^ 2 * Nlin) * Real.sin ψ) := by rfl

/-- Reduced 1D elevation integral for the acoustic pressure $p(\mathbf{x}, t)$ with the outer
temporal derivative $\partial / \partial t$ matching Eq. (14) (`Manuscript.tex:479-499`). -/
def kirchhoffReducedOuterDeriv (a c ρ : ℝ) (P₀ N₀ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (a ^ 2 / (4 * Real.pi)) *
    (deriv (fun s : ℝ ↦
        ∫ ψ in (0 : ℝ)..Real.pi,
          (geomFactorF0 a ρ ψ / (rotatedDist a ρ ψ * c)) *
            P₀ ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ) t +
      (∫ ψ in (0 : ℝ)..Real.pi,
        (geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2 * P₀ ψ (t - rotatedDist a ρ ψ / c) -
          N₀ ψ (t - rotatedDist a ρ ψ / c) / rotatedDist a ρ ψ) * Real.sin ψ))

theorem kirchhoffReducedOuterDeriv_def (a c ρ : ℝ) (P₀ N₀ : ℝ → ℝ → ℝ) (t : ℝ) :
    kirchhoffReducedOuterDeriv a c ρ P₀ N₀ t =
      (a ^ 2 / (4 * Real.pi)) *
        (deriv (fun s : ℝ ↦
            ∫ ψ in (0 : ℝ)..Real.pi,
              (geomFactorF0 a ρ ψ / (rotatedDist a ρ ψ * c)) *
                P₀ ψ (s - rotatedDist a ρ ψ / c) * Real.sin ψ) t +
          (∫ ψ in (0 : ℝ)..Real.pi,
            (geomFactorF0 a ρ ψ / rotatedDist a ρ ψ ^ 2 * P₀ ψ (t - rotatedDist a ρ ψ / c) -
              N₀ ψ (t - rotatedDist a ρ ψ / c) / rotatedDist a ρ ψ) * Real.sin ψ)) := by rfl

/-- Reduced 1D elevation integral for $\partial p(\mathbf{x}, t)/\partial n$ with outer
temporal derivatives $\partial^2 / \partial t^2$ and $\partial / \partial t$ matching all seven
terms of Eq. (15) (`Manuscript.tex:501-563`). -/
def kirchhoffNormalReducedOuterDeriv (a c ρ nx ny nz : ℝ)
    (P₀ P_C P_S N₀ N_C N_S : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let Plin (ψ τ : ℝ) := geomFactorF1 a ρ nx ψ * P_C ψ τ + geomFactorF2 a ρ ny ψ * P_S ψ τ +
    geomFactorF3 a ρ nz ψ * P₀ ψ τ
  let Pn (ψ τ : ℝ) := nx * Real.sin ψ * P_C ψ τ + ny * Real.sin ψ * P_S ψ τ +
    nz * Real.cos ψ * P₀ ψ τ
  let Nlin (ψ τ : ℝ) := geomFactorF1 a ρ nx ψ * N_C ψ τ + geomFactorF2 a ρ ny ψ * N_S ψ τ +
    geomFactorF3 a ρ nz ψ * N₀ ψ τ
  let R := rotatedDist a ρ
  let f₀ := geomFactorF0 a ρ
  (a ^ 2 / (4 * Real.pi)) *
    (iteratedDeriv 2 (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
        f₀ ψ / (R ψ * c ^ 2) * Plin ψ (s - R ψ / c) * Real.sin ψ) t +
      deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
        1 / (R ψ ^ 2 * c) * Pn ψ (s - R ψ / c) * Real.sin ψ) t +
      deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
        3 * f₀ ψ / (R ψ ^ 2 * c) * Plin ψ (s - R ψ / c) * Real.sin ψ) t +
      (∫ ψ in (0 : ℝ)..Real.pi, 1 / R ψ ^ 3 * Pn ψ (t - R ψ / c) * Real.sin ψ) +
      (∫ ψ in (0 : ℝ)..Real.pi, 3 * f₀ ψ / R ψ ^ 3 * Plin ψ (t - R ψ / c) * Real.sin ψ) -
      deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
        1 / (R ψ * c) * Nlin ψ (s - R ψ / c) * Real.sin ψ) t -
      (∫ ψ in (0 : ℝ)..Real.pi, 1 / R ψ ^ 2 * Nlin ψ (t - R ψ / c) * Real.sin ψ))

theorem kirchhoffNormalReducedOuterDeriv_def (a c ρ nx ny nz : ℝ)
    (P₀ P_C P_S N₀ N_C N_S : ℝ → ℝ → ℝ) (t : ℝ) :
    kirchhoffNormalReducedOuterDeriv a c ρ nx ny nz P₀ P_C P_S N₀ N_C N_S t =
      let Plin (ψ τ : ℝ) := geomFactorF1 a ρ nx ψ * P_C ψ τ + geomFactorF2 a ρ ny ψ * P_S ψ τ +
        geomFactorF3 a ρ nz ψ * P₀ ψ τ
      let Pn (ψ τ : ℝ) := nx * Real.sin ψ * P_C ψ τ + ny * Real.sin ψ * P_S ψ τ +
        nz * Real.cos ψ * P₀ ψ τ
      let Nlin (ψ τ : ℝ) := geomFactorF1 a ρ nx ψ * N_C ψ τ + geomFactorF2 a ρ ny ψ * N_S ψ τ +
        geomFactorF3 a ρ nz ψ * N₀ ψ τ
      let R := rotatedDist a ρ
      let f₀ := geomFactorF0 a ρ
      (a ^ 2 / (4 * Real.pi)) *
        (iteratedDeriv 2 (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
            f₀ ψ / (R ψ * c ^ 2) * Plin ψ (s - R ψ / c) * Real.sin ψ) t +
          deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
            1 / (R ψ ^ 2 * c) * Pn ψ (s - R ψ / c) * Real.sin ψ) t +
          deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
            3 * f₀ ψ / (R ψ ^ 2 * c) * Plin ψ (s - R ψ / c) * Real.sin ψ) t +
          (∫ ψ in (0 : ℝ)..Real.pi, 1 / R ψ ^ 3 * Pn ψ (t - R ψ / c) * Real.sin ψ) +
          (∫ ψ in (0 : ℝ)..Real.pi, 3 * f₀ ψ / R ψ ^ 3 * Plin ψ (t - R ψ / c) * Real.sin ψ) -
          deriv (fun s : ℝ ↦ ∫ ψ in (0 : ℝ)..Real.pi,
            1 / (R ψ * c) * Nlin ψ (s - R ψ / c) * Real.sin ψ) t -
          (∫ ψ in (0 : ℝ)..Real.pi, 1 / R ψ ^ 2 * Nlin ψ (t - R ψ / c) * Real.sin ψ)) := by rfl

/-- Azimuthal reduction theorem for the Kirchhoff--Helmholtz pressure integrand: integrating
`kirchhoffIntegrand` over $\gamma \in [0, 2\pi]$ at fixed elevation $\psi$ yields the exact
integrand of Eq. (14) (`Manuscript.tex:479-499`) in terms of $P_0, \dot{P}_0, N_0$. -/
theorem kirchhoffIntegrand_azimuthal_eq {x : E3} (F : RotatedSphereFrame x) (a c ψ t : ℝ)
    {p dpdt dpdn : E3 → ℝ → ℝ}
    {pRot dpdtRot dpdnRot : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ γ, p (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      pRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hdp : ∀ γ, dpdt (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hdpn : ∀ γ, dpdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hintP : IntervalIntegrable (fun γ ↦ pRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdP : IntervalIntegrable (fun γ ↦ dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintN : IntervalIntegrable (fun γ ↦ dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi)) :
    (∫ γ in (0 : ℝ)..(2 * Real.pi),
      kirchhoffIntegrand c p dpdt dpdn (rotatedUnitVec F ψ γ) x
        (rotatedSpherePoint F a ψ γ) t) =
      let R := rotatedDist a F.ρ ψ
      let τ := t - R / c
      let f₀ := geomFactorF0 a F.ρ ψ
      f₀ / (R * c) * azimuthalMoment0 dpdtRot ψ τ +
        f₀ / R ^ 2 * azimuthalMoment0 pRot ψ τ -
        azimuthalMoment0 dpdnRot ψ τ / R := by
  dsimp only
  set R : ℝ := rotatedDist a F.ρ ψ
  set τ : ℝ := t - R / c
  set f₀ : ℝ := geomFactorF0 a F.ρ ψ
  have hcongr : (fun γ : ℝ ↦
      kirchhoffIntegrand c p dpdt dpdn (rotatedUnitVec F ψ γ) x
        (rotatedSpherePoint F a ψ γ) t) =
      fun γ : ℝ ↦
        (f₀ / (R * c)) * dpdtRot ψ γ τ + (f₀ / R ^ 2) * pRot ψ γ τ -
          (1 / R) * dpdnRot ψ γ τ := by
    ext γ
    rw [kirchhoffIntegrand_def, retardedTime_apply, ← dispDist_apply, dispDist_rotatedSpherePoint,
      inner_unitDir_rotatedUnitVec_eq_f0]
    change f₀ * (dpdt (rotatedSpherePoint F a ψ γ) τ / (R * c) +
        p (rotatedSpherePoint F a ψ γ) τ / R ^ 2) -
      dpdn (rotatedSpherePoint F a ψ γ) τ / R = _
    rw [hp γ, hdp γ, hdpn γ]
    ring
  rw [hcongr,
    intervalIntegral.integral_sub
      ((hintdP.const_mul _).add (hintP.const_mul _))
      (hintN.const_mul _),
    intervalIntegral.integral_add (hintdP.const_mul _) (hintP.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    azimuthalMoment0_def, azimuthalMoment0_def, azimuthalMoment0_def]
  ring

private lemma intervalIntegrable_azimuthal_linComb (c₀ c₁ c₂ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (h₀ : IntervalIntegrable (fun γ ↦ g ψ γ τ) MeasureTheory.volume 0 (2 * Real.pi))
    (h₁ : IntervalIntegrable (fun γ ↦ g ψ γ τ * Real.cos γ) MeasureTheory.volume 0 (2 * Real.pi))
    (h₂ : IntervalIntegrable (fun γ ↦ g ψ γ τ * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    IntervalIntegrable
      (fun γ ↦ c₀ * g ψ γ τ + c₁ * (g ψ γ τ * Real.cos γ) + c₂ * (g ψ γ τ * Real.sin γ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((h₀.const_mul c₀).add (h₁.const_mul c₁)).add (h₂.const_mul c₂)

private lemma intervalIntegral_azimuthal_linComb (c₀ c₁ c₂ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (ψ τ : ℝ)
    (h₀ : IntervalIntegrable (fun γ ↦ g ψ γ τ) MeasureTheory.volume 0 (2 * Real.pi))
    (h₁ : IntervalIntegrable (fun γ ↦ g ψ γ τ * Real.cos γ) MeasureTheory.volume 0 (2 * Real.pi))
    (h₂ : IntervalIntegrable (fun γ ↦ g ψ γ τ * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    ∫ γ in (0 : ℝ)..(2 * Real.pi),
        (c₀ * g ψ γ τ + c₁ * (g ψ γ τ * Real.cos γ) + c₂ * (g ψ γ τ * Real.sin γ)) =
      c₀ * azimuthalMoment0 g ψ τ + c₁ * azimuthalMomentC g ψ τ +
        c₂ * azimuthalMomentS g ψ τ := by
  rw [azimuthalMoment0_def, azimuthalMomentC_def, azimuthalMomentS_def,
    intervalIntegral.integral_add ((h₀.const_mul _).add (h₁.const_mul _)) (h₂.const_mul _),
    intervalIntegral.integral_add (h₀.const_mul _) (h₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Azimuthal reduction theorem for the Kirchhoff--Helmholtz normal-derivative integrand:
integrating `kirchhoffNormalIntegrand` over $\gamma \in [0, 2\pi]$ at fixed elevation $\psi$ yields
the exact integrand of Eq. (15) (`Manuscript.tex:501-563`) in terms of the azimuthal Fourier
moments $P_0, P_C, P_S, \dot{P}_0, \dot{P}_C, \dot{P}_S, \ddot{P}_0, \ddot{P}_C, \ddot{P}_S, N_0,
N_C, N_S, \dot{N}_0, \dot{N}_C, \dot{N}_S$. -/
theorem kirchhoffNormalIntegrand_azimuthal_eq {x : E3} (F : RotatedSphereFrame x) (a c ψ t : ℝ)
    (n : E3) {p dpdt d2pdt2 dpdn d2pdtdn : E3 → ℝ → ℝ}
    {pRot dpdtRot d2pdt2Rot dpdnRot d2pdtdnRot : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ γ, p (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      pRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hdp : ∀ γ, dpdt (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hd2p : ∀ γ, d2pdt2 (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      d2pdt2Rot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hdpn : ∀ γ, dpdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hd2pdn : ∀ γ, d2pdtdn (rotatedSpherePoint F a ψ γ) (t - rotatedDist a F.ρ ψ / c) =
      d2pdtdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
    (hintP0 : IntervalIntegrable (fun γ ↦ pRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintPC : IntervalIntegrable (fun γ ↦ pRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.cos γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintPS : IntervalIntegrable (fun γ ↦ pRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdP0 : IntervalIntegrable (fun γ ↦ dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdPC : IntervalIntegrable (fun γ ↦ dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.cos γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdPS : IntervalIntegrable (fun γ ↦ dpdtRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintd2P0 : IntervalIntegrable (fun γ ↦ d2pdt2Rot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintd2PC : IntervalIntegrable
      (fun γ ↦ d2pdt2Rot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.cos γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintd2PS : IntervalIntegrable
      (fun γ ↦ d2pdt2Rot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintN0 : IntervalIntegrable (fun γ ↦ dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintNC : IntervalIntegrable (fun γ ↦ dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.cos γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintNS : IntervalIntegrable (fun γ ↦ dpdnRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdN0 : IntervalIntegrable (fun γ ↦ d2pdtdnRot ψ γ (t - rotatedDist a F.ρ ψ / c))
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdNC : IntervalIntegrable
      (fun γ ↦ d2pdtdnRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.cos γ)
      MeasureTheory.volume 0 (2 * Real.pi))
    (hintdNS : IntervalIntegrable
      (fun γ ↦ d2pdtdnRot ψ γ (t - rotatedDist a F.ρ ψ / c) * Real.sin γ)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    (∫ γ in (0 : ℝ)..(2 * Real.pi),
      kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (rotatedUnitVec F ψ γ) n x
        (rotatedSpherePoint F a ψ γ) t) =
      let R := rotatedDist a F.ρ ψ; let τ := t - R / c
      let nx := inner ℝ n F.e₁; let ny := inner ℝ n F.e₂; let nz := inner ℝ n F.e₃
      let f₀ := geomFactorF0 a F.ρ ψ; let f₁ := geomFactorF1 a F.ρ nx ψ
      let f₂ := geomFactorF2 a F.ρ ny ψ; let f₃ := geomFactorF3 a F.ρ nz ψ
      let P₀ := azimuthalMoment0 pRot; let P_C := azimuthalMomentC pRot
      let P_S := azimuthalMomentS pRot
      let dP₀dt := azimuthalMoment0 dpdtRot; let dP_Cdt := azimuthalMomentC dpdtRot
      let dP_Sdt := azimuthalMomentS dpdtRot
      let d2P₀dt2 := azimuthalMoment0 d2pdt2Rot; let d2P_Cdt2 := azimuthalMomentC d2pdt2Rot
      let d2P_Sdt2 := azimuthalMomentS d2pdt2Rot
      let N₀ := azimuthalMoment0 dpdnRot; let N_C := azimuthalMomentC dpdnRot
      let N_S := azimuthalMomentS dpdnRot
      let dN₀dt := azimuthalMoment0 d2pdtdnRot; let dN_Cdt := azimuthalMomentC d2pdtdnRot
      let dN_Sdt := azimuthalMomentS d2pdtdnRot
      let d2Plin := f₁ * d2P_Cdt2 ψ τ + f₂ * d2P_Sdt2 ψ τ + f₃ * d2P₀dt2 ψ τ
      let dPlin := f₁ * dP_Cdt ψ τ + f₂ * dP_Sdt ψ τ + f₃ * dP₀dt ψ τ
      let Plin := f₁ * P_C ψ τ + f₂ * P_S ψ τ + f₃ * P₀ ψ τ
      let dPn := nx * Real.sin ψ * dP_Cdt ψ τ + ny * Real.sin ψ * dP_Sdt ψ τ +
        nz * Real.cos ψ * dP₀dt ψ τ
      let Pn := nx * Real.sin ψ * P_C ψ τ + ny * Real.sin ψ * P_S ψ τ +
        nz * Real.cos ψ * P₀ ψ τ
      let dNlin := f₁ * dN_Cdt ψ τ + f₂ * dN_Sdt ψ τ + f₃ * dN₀dt ψ τ
      let Nlin := f₁ * N_C ψ τ + f₂ * N_S ψ τ + f₃ * N₀ ψ τ
      f₀ / (R * c ^ 2) * d2Plin + 1 / (R ^ 2 * c) * dPn + 3 * f₀ / (R ^ 2 * c) * dPlin +
        1 / R ^ 3 * Pn + 3 * f₀ / R ^ 3 * Plin - 1 / (R * c) * dNlin -
        1 / R ^ 2 * Nlin := by
  dsimp only
  set R : ℝ := rotatedDist a F.ρ ψ; set τ : ℝ := t - R / c
  set nx : ℝ := inner ℝ n F.e₁; set ny : ℝ := inner ℝ n F.e₂; set nz : ℝ := inner ℝ n F.e₃
  set f₀ : ℝ := geomFactorF0 a F.ρ ψ; set f₁ : ℝ := geomFactorF1 a F.ρ nx ψ
  set f₂ : ℝ := geomFactorF2 a F.ρ ny ψ; set f₃ : ℝ := geomFactorF3 a F.ρ nz ψ
  have hcongr : (fun γ : ℝ ↦
      kirchhoffNormalIntegrand c p dpdt d2pdt2 dpdn d2pdtdn (rotatedUnitVec F ψ γ) n x
        (rotatedSpherePoint F a ψ γ) t) =
      fun γ : ℝ ↦
        ((f₀ * f₃ / (R * c ^ 2)) * d2pdt2Rot ψ γ τ +
          (f₀ * f₁ / (R * c ^ 2)) * (d2pdt2Rot ψ γ τ * Real.cos γ) +
          (f₀ * f₂ / (R * c ^ 2)) * (d2pdt2Rot ψ γ τ * Real.sin γ)) +
        (((nz * Real.cos ψ + 3 * f₀ * f₃) / (R ^ 2 * c)) * dpdtRot ψ γ τ +
          ((nx * Real.sin ψ + 3 * f₀ * f₁) / (R ^ 2 * c)) * (dpdtRot ψ γ τ * Real.cos γ) +
          ((ny * Real.sin ψ + 3 * f₀ * f₂) / (R ^ 2 * c)) * (dpdtRot ψ γ τ * Real.sin γ)) +
        (((nz * Real.cos ψ + 3 * f₀ * f₃) / R ^ 3) * pRot ψ γ τ +
          ((nx * Real.sin ψ + 3 * f₀ * f₁) / R ^ 3) * (pRot ψ γ τ * Real.cos γ) +
          ((ny * Real.sin ψ + 3 * f₀ * f₂) / R ^ 3) * (pRot ψ γ τ * Real.sin γ)) +
        ((-f₃ / (R * c)) * d2pdtdnRot ψ γ τ + (-f₁ / (R * c)) * (d2pdtdnRot ψ γ τ * Real.cos γ) +
          (-f₂ / (R * c)) * (d2pdtdnRot ψ γ τ * Real.sin γ)) +
        ((-f₃ / R ^ 2) * dpdnRot ψ γ τ + (-f₁ / R ^ 2) * (dpdnRot ψ γ τ * Real.cos γ) +
          (-f₂ / R ^ 2) * (dpdnRot ψ γ τ * Real.sin γ)) := by
    ext γ
    rw [kirchhoffNormalIntegrand_def, retardedTime_apply, ← dispDist_apply,
      dispDist_rotatedSpherePoint, inner_unitDir_rotatedUnitVec_eq_f0,
      inner_unitDir_obsNormal_eq, inner_obsNormal_rotatedUnitVec_eq]
    change (dpdt (rotatedSpherePoint F a ψ γ) τ / (R ^ 2 * c) +
          p (rotatedSpherePoint F a ψ γ) τ / R ^ 3) *
        (nx * Real.sin ψ * Real.cos γ + ny * Real.sin ψ * Real.sin γ + nz * Real.cos ψ) -
      (d2pdt2 (rotatedSpherePoint F a ψ γ) τ / (R * c ^ 2) +
          3 * dpdt (rotatedSpherePoint F a ψ γ) τ / (R ^ 2 * c) +
          3 * p (rotatedSpherePoint F a ψ γ) τ / R ^ 3) *
        (f₀ * -(f₁ * Real.cos γ + f₂ * Real.sin γ + f₃)) +
      (dpdn (rotatedSpherePoint F a ψ γ) τ / R ^ 2 +
          d2pdtdn (rotatedSpherePoint F a ψ γ) τ / (R * c)) *
        -(f₁ * Real.cos γ + f₂ * Real.sin γ + f₃) = _
    rw [hp γ, hdp γ, hd2p γ, hdpn γ, hd2pdn γ]; ring
  have hB1 := intervalIntegrable_azimuthal_linComb (f₀ * f₃ / (R * c ^ 2))
    (f₀ * f₁ / (R * c ^ 2)) (f₀ * f₂ / (R * c ^ 2)) d2pdt2Rot ψ τ hintd2P0 hintd2PC hintd2PS
  have hB2 := intervalIntegrable_azimuthal_linComb ((nz * Real.cos ψ + 3 * f₀ * f₃) / (R ^ 2 * c))
    ((nx * Real.sin ψ + 3 * f₀ * f₁) / (R ^ 2 * c))
    ((ny * Real.sin ψ + 3 * f₀ * f₂) / (R ^ 2 * c)) dpdtRot ψ τ hintdP0 hintdPC hintdPS
  have hB3 := intervalIntegrable_azimuthal_linComb ((nz * Real.cos ψ + 3 * f₀ * f₃) / R ^ 3)
    ((nx * Real.sin ψ + 3 * f₀ * f₁) / R ^ 3) ((ny * Real.sin ψ + 3 * f₀ * f₂) / R ^ 3)
    pRot ψ τ hintP0 hintPC hintPS
  have hB4 := intervalIntegrable_azimuthal_linComb (-f₃ / (R * c)) (-f₁ / (R * c)) (-f₂ / (R * c))
    d2pdtdnRot ψ τ hintdN0 hintdNC hintdNS
  have hB5 := intervalIntegrable_azimuthal_linComb (-f₃ / R ^ 2) (-f₁ / R ^ 2) (-f₂ / R ^ 2)
    dpdnRot ψ τ hintN0 hintNC hintNS
  rw [hcongr, intervalIntegral.integral_add (((hB1.add hB2).add hB3).add hB4) hB5,
    intervalIntegral.integral_add ((hB1.add hB2).add hB3) hB4,
    intervalIntegral.integral_add (hB1.add hB2) hB3, intervalIntegral.integral_add hB1 hB2,
    intervalIntegral_azimuthal_linComb _ _ _ d2pdt2Rot ψ τ hintd2P0 hintd2PC hintd2PS,
    intervalIntegral_azimuthal_linComb _ _ _ dpdtRot ψ τ hintdP0 hintdPC hintdPS,
    intervalIntegral_azimuthal_linComb _ _ _ pRot ψ τ hintP0 hintPC hintPS,
    intervalIntegral_azimuthal_linComb _ _ _ d2pdtdnRot ψ τ hintdN0 hintdNC hintdNS,
    intervalIntegral_azimuthal_linComb _ _ _ dpdnRot ψ τ hintN0 hintNC hintNS]
  ring

end Papers.arxiv_2506_04809

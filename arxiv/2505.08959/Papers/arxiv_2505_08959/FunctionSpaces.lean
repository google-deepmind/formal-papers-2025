module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Sobolev.HDiv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Tangential Divergence-Free Subspace, Embedding into $H_{\mathrm{div}}$, and Resistivity

Hilbert spaces, orthogonal projections, smooth compactly supported azimuthal toroidal fields, and
coercive resistivity operators on open $\Omega \subseteq \mathbb{R}^3$, reusing the shared
divergence graph space `SobolevDiv.HDiv` from `PaperLib.Analysis.Sobolev.HDiv`:
1. **Divergence-free normal-trace-free space $H_L(\Omega)$**: orthogonal complement `HL` of the
   $W^{1,2}(\Omega)$ gradient range, with `inclHL`, `projHL`, `projHLAmbient`, and the isometric
   embedding `HL.toHdiv : HL Ω →ₗᵢ[ℝ] SobolevDiv.HDiv volume Ω` into
   `SobolevDiv.hDiv0Submodule volume Ω`.
2. **Azimuthal toroidal fields**: smooth divergence-free `toroidalHL` in balls $B(c, R) \subseteq
   \Omega$, proving nontriviality and infinite-dimensionality of $H_L(\Omega)$.
3. **Admissible resistivities $\eta \in L^\infty_+(\Omega)$**: `mulResistivity`,
   `projResistivityOp`, Loewner monotonicity, coercivity, and `projResistivityEquiv`.

## Main declarations

- `HL`, `inclHL`, `projHL`, `projHLAmbient`, `mem_HL_iff`, `adjoint_inclHL`, `adjoint_projHL`,
  `projHL_gradient_eq_zero`, `HL.toHdiv`, `HL.field_toHdiv`, `HL.div_toHdiv`,
  `HL.toHdiv_mem_hDiv0Submodule`, `HL.inner_toHdiv_eq_setIntegral`,
  `HL.integral_inner_gradient_eq_zero_of_contDiff`.
- `toroidalCutoff`, `toroidalVec`, `toroidalHL`, `nontrivial_HL_of_nonempty`,
  `not_finiteDimensional_HL_of_nonempty`.
- `IsAdmissibleResistivity`, `mulResistivity`, `projResistivityOp`,
  `le_inner_projResistivityOp_self`, `projResistivityOp_mono`, `isUnit_projResistivityOp`,
  `projResistivityEquiv`.

## Source correspondence

- Equations (200), (204) (`Main_02.tex`): `SobolevDiv.HDiv` (imported from
  `PaperLib.Analysis.Sobolev.HDiv`), `SobolevDiv.HDiv.inner_eq`,
  `SobolevDiv.HDiv.norm_sq_eq`.
- Equations (208), (213) (`Main_02.tex`): `HL`, `mem_HL_iff`, `HL.toHdiv`,
  `HL.toHdiv_mem_hDiv0Submodule`, `HL.integral_inner_gradient_eq_zero_of_contDiff`.
- `\label{pro_ope_subsec}`, Equations (292)–(297), (312), `\label{prj_ar}` (`Main_02.tex`):
  `projHL`, `inner_projHL_left`, `eq_projHL_iff`, `norm_sub_projHL_le`,
  `projHL_gradient_eq_zero`.
- `\label{prop:eta_pos}` (`Main_02.tex`): `IsAdmissibleResistivity`, `projResistivityOp`,
  `le_inner_projResistivityOp_self`, `isUnit_projResistivityOp`, `projResistivityEquiv`.

## Formalization Notes

None.
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProduct NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2505_08959

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Divergence-Free Normal-Trace-Free Space $H_L(\Omega)$ and Projections -/

section HLSpaceExplicit
variable (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
/-- Closed subspace $H_L(\Omega) \subseteq L^2(\Omega; \mathbb{R}^3)$ orthogonal to all
$W^{1,2}(\Omega)$ weak gradients. -/
def HL : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :=
  (LinearMap.range (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) :
    TauCeti.W1p volume Ω 2 →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))))ᗮ
theorem HL_def : HL Ω = (LinearMap.range (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω)
    (p := 2) : TauCeti.W1p volume Ω 2 →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))))ᗮ := by rfl
/-- The subspace $H_L(\Omega)$ is closed in $L^2(\Omega; \mathbb{R}^3)$. -/
theorem isClosed_HL :
    IsClosed (HL Ω : Set (Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)))) :=
  HL_def Ω ▸ Submodule.isClosed_orthogonal _
/-- `HL` is a complete real Hilbert space. -/
instance instCompleteSpaceHL : CompleteSpace (HL Ω) := (isClosed_HL Ω).completeSpace_coe
/-- `HL` admits an orthogonal projection in $L^2(\Omega; \mathbb{R}^3)$. -/
instance instHasOrthogonalProjectionHL : (HL Ω).HasOrthogonalProjection := inferInstance
/-- Continuous linear isometric inclusion of $H_L(\Omega)$ into $L^2(\Omega; \mathbb{R}^3)$. -/
def inclHL : HL Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) :=
  (HL Ω).subtypeL
theorem inclHL_def : inclHL Ω = (HL Ω).subtypeL := by rfl
@[simp, grind =] theorem inclHL_apply (u : HL Ω) :
    inclHL Ω u = (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) := by rfl
/-- `inclHL` preserves norms. -/
theorem norm_inclHL_apply (u : HL Ω) : ‖inclHL Ω u‖ = ‖u‖ := by simp
/-- `inclHL` preserves inner products. -/
theorem inner_inclHL_inclHL (u v : HL Ω) : ⟪inclHL Ω u, inclHL Ω v⟫_ℝ = ⟪u, v⟫_ℝ := by simp
/-- Orthogonal projection $\mathcal{P}_\Omega : L^2(\Omega; \mathbb{R}^3) \to H_L(\Omega)$. -/
def projHL : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ] HL Ω :=
  (HL Ω).orthogonalProjectionOnto
theorem projHL_def : projHL Ω = (HL Ω).orthogonalProjectionOnto := by rfl
/-- Ambient self-adjoint orthogonal projection onto $H_L(\Omega)$ on $L^2(\Omega; \mathbb{R}^3)$. -/
def projHLAmbient :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) := (HL Ω).starProjection
theorem projHLAmbient_def : projHLAmbient Ω = (HL Ω).starProjection := by rfl
/-- `projHLAmbient` factors as `inclHL` composed with `projHL`. -/
theorem projHLAmbient_eq_inclHL_comp_projHL : projHLAmbient Ω = (inclHL Ω).comp (projHL Ω) := by rfl
@[simp, grind =] theorem coe_projHL_apply
    (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :
    (projHL Ω w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) =
      projHLAmbient Ω w := by rfl
/-- The Hilbert-space adjoint of `inclHL` is `projHL`. -/
theorem adjoint_inclHL : (inclHL Ω)† = projHL Ω := (HL Ω).adjoint_subtypeL
/-- The Hilbert-space adjoint of `projHL` is `inclHL`. -/
theorem adjoint_projHL : (projHL Ω)† = inclHL Ω := (HL Ω).adjoint_orthogonalProjectionOnto
/-- `projHLAmbient` is self-adjoint on $L^2(\Omega; \mathbb{R}^3)$. -/
theorem isSelfAdjoint_projHLAmbient : IsSelfAdjoint (projHLAmbient Ω) :=
  isSelfAdjoint_starProjection (HL Ω)
@[simp] theorem projHL_coe (u : HL Ω) :
    projHL Ω (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) = u :=
  (HL Ω).orthogonalProjectionOnto_mem_subspace_eq_self u
/-- Projecting an included element of $H_L(\Omega)$ recovers the element itself. -/
@[grind =] theorem projHL_inclHL (u : HL Ω) : projHL Ω (inclHL Ω u) = u := projHL_coe Ω u
/-- The operator norm of `projHL` is at most $1$. -/
theorem norm_projHL_le_one : ‖projHL Ω‖ ≤ 1 := (HL Ω).orthogonalProjectionOnto_norm_le
/-- `projHL` is norm non-increasing on $L^2(\Omega; \mathbb{R}^3)$. -/
theorem norm_projHL_apply_le
    (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :
    ‖projHL Ω w‖ ≤ ‖w‖ := (HL Ω).norm_orthogonalProjectionOnto_apply_le w
/-- Pairing identity $\langle \mathcal{P}_\Omega w, u \rangle = \langle w, u \rangle$ on $H_L$. -/
theorem inner_projHL_left
    (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) (u : HL Ω) :
    ⟪projHL Ω w, u⟫_ℝ = ⟪w, inclHL Ω u⟫_ℝ :=
  (HL Ω).inner_orthogonalProjectionOnto_eq_of_mem_right u w
/-- Pairing identity $\langle u, \mathcal{P}_\Omega w \rangle = \langle u, w \rangle$ on $H_L$. -/
theorem inner_projHL_right
    (u : HL Ω) (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :
    ⟪u, projHL Ω w⟫_ℝ = ⟪inclHL Ω u, w⟫_ℝ :=
  (HL Ω).inner_orthogonalProjectionOnto_eq_of_mem_left u w
/-- Best-approximation bound $\|w - \mathcal{P}_\Omega w\|_{L^2} \le \|w - u\|_{L^2}$ on $H_L$. -/
theorem norm_sub_projHL_le
    (w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) (u : HL Ω) :
    ‖w - inclHL Ω (projHL Ω w)‖ ≤ ‖w - inclHL Ω u‖ := by
  have hb : BddBelow (Set.range fun x : HL Ω ↦ ‖w - (x : Lp Vec3 2 _)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  simpa only [projHLAmbient_def, inclHL_apply, coe_projHL_apply] using
    ((HL Ω).starProjection_minimal w).le.trans (ciInf_le hb u)
/-- `projHL` annihilates every $W^{1,2}(\Omega)$ weak gradient $\nabla \psi$. -/
@[simp] theorem projHL_gradient_eq_zero (ψ : TauCeti.W1p volume Ω 2) :
    projHL Ω (TauCeti.W1p.gradient ψ) = 0 := by
  rw [projHL_def]; apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  rw [HL_def]; exact Submodule.le_orthogonal_orthogonal _ ⟨ψ, TauCeti.W1p.gradientL_apply ψ⟩
/-- `projHLAmbient` annihilates every $W^{1,2}(\Omega)$ weak gradient. -/
@[simp] theorem projHLAmbient_gradient_eq_zero (ψ : TauCeti.W1p volume Ω 2) :
    projHLAmbient Ω (TauCeti.W1p.gradient ψ) = 0 := by
  rw [projHLAmbient_eq_inclHL_comp_projHL, ContinuousLinearMap.comp_apply,
    projHL_gradient_eq_zero, map_zero]
end HLSpaceExplicit

section HLSpaceImplicit
variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
/-- Characterization of $H_L(\Omega)$ by orthogonality to every $W^{1,2}(\Omega)$ weak gradient. -/
theorem mem_HL_iff {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))} :
    u ∈ HL Ω ↔ ∀ ψ : TauCeti.W1p volume Ω 2, ⟪u, TauCeti.W1p.gradient ψ⟫_ℝ = 0 := by
  rw [HL_def, Submodule.mem_orthogonal']
  refine ⟨fun h ψ ↦ h (TauCeti.W1p.gradient ψ) ⟨ψ, TauCeti.W1p.gradientL_apply ψ⟩, ?_⟩
  rintro h _ ⟨ψ, rfl⟩; rw [ContinuousLinearMap.coe_coe, TauCeti.W1p.gradientL_apply]; exact h ψ
/-- Symmetric inner-product form of `mem_HL_iff`. -/
theorem mem_HL_iff' {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))} :
    u ∈ HL Ω ↔ ∀ ψ : TauCeti.W1p volume Ω 2, ⟪TauCeti.W1p.gradient ψ, u⟫_ℝ = 0 :=
  mem_HL_iff.trans (forall_congr' fun _ ↦ by rw [real_inner_comm])
/-- Elements of $H_L(\Omega)$ are orthogonal to all $W^{1,2}(\Omega)$ weak gradients. -/
theorem inner_inclHL_gradient_eq_zero (u : HL Ω) (ψ : TauCeti.W1p volume Ω 2) :
    ⟪inclHL Ω u, TauCeti.W1p.gradient ψ⟫_ℝ = 0 := mem_HL_iff.mp u.2 ψ
/-- Symmetric form of `inner_inclHL_gradient_eq_zero`. -/
theorem inner_gradient_inclHL_eq_zero (ψ : TauCeti.W1p volume Ω 2) (u : HL Ω) :
    ⟪TauCeti.W1p.gradient ψ, inclHL Ω u⟫_ℝ = 0 := mem_HL_iff'.mp u.2 ψ
/-- Uniqueness characterization of $\mathcal{P}_\Omega w$ by $L^2(\Omega)$ test pairings. -/
theorem eq_projHL_iff {w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))}
    {u : HL Ω} : u = projHL Ω w ↔ ∀ v : HL Ω, ⟪inclHL Ω u, inclHL Ω v⟫_ℝ = ⟪w, inclHL Ω v⟫_ℝ :=
  ⟨by rintro rfl v; exact inner_projHL_left Ω w v,
    fun h ↦ ext_inner_right ℝ fun v ↦ by rw [inner_projHL_left, ← inner_inclHL_inclHL, h v]⟩
/-- Every $u \in H_L(\Omega)$ has vanishing distributional divergence on $\Omega$. -/
theorem HL.integral_inner_gradient_testFunction_eq_zero (u : HL Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in SetLike.coe Ω, ⟪(inclHL Ω u) x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ = 0 := by
  obtain ⟨ψ, -, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := Ω) (p := 2) (φ.contDiff.of_le (by simp)).contDiffOn
    (TauCeti.memLp_testFunction (mu := volume) 2 φ)
    (TauCeti.memLp_gradient_testFunction (mu := volume) 2 φ)
  have horth : ⟪inclHL Ω u, TauCeti.W1p.gradient ψ⟫_ℝ = 0 := inner_inclHL_gradient_eq_zero u ψ
  rw [L2.inner_def] at horth; rw [← horth]; refine integral_congr_ae ?_
  filter_upwards [hgrad] with _ hx using by rw [hx]
private def toHdivAux (Ω : Opens Vec3) (u : HL Ω) : SobolevDiv.HDiv volume Ω :=
  SobolevDiv.HDiv.mkOfTest (inclHL Ω u) 0 fun φ ↦ by
    have h1 := HL.integral_inner_gradient_testFunction_eq_zero u φ
    have h2 : ∫ x in SetLike.coe Ω,
        (0 : Lp ℝ 2 (volume.restrict (SetLike.coe Ω))) x * (φ : Vec3 → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (SetLike.coe Ω))] with _ hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [h1, h2, add_zero]
private theorem fieldL_toHdivAux (u : HL Ω) :
    SobolevDiv.HDiv.fieldL (toHdivAux Ω u) = inclHL Ω u :=
  SobolevDiv.HDiv.field_mkOfTest (inclHL Ω u) 0 _
private theorem divL_toHdivAux (u : HL Ω) : SobolevDiv.HDiv.divL (toHdivAux Ω u) = 0 :=
  SobolevDiv.HDiv.div_mkOfTest (inclHL Ω u) 0 _
private theorem toHdivAux_add (u v : HL Ω) :
    toHdivAux Ω (u + v) = toHdivAux Ω u + toHdivAux Ω v :=
  SobolevDiv.HDiv.ext_field <|
    (fieldL_toHdivAux (u + v)).trans <| by
      rw [map_add, ← fieldL_toHdivAux u, ← fieldL_toHdivAux v, ← (SobolevDiv.HDiv.fieldL).map_add]
private theorem toHdivAux_smul (c : ℝ) (u : HL Ω) : toHdivAux Ω (c • u) = c • toHdivAux Ω u :=
  SobolevDiv.HDiv.ext_field <|
    (fieldL_toHdivAux (c • u)).trans <| by
      rw [map_smul, ← fieldL_toHdivAux u, ← (SobolevDiv.HDiv.fieldL).map_smul]
private theorem norm_toHdivAux (u : HL Ω) : ‖toHdivAux Ω u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [SobolevDiv.HDiv.norm_sq_eq]
  change ‖SobolevDiv.HDiv.fieldL (toHdivAux Ω u)‖ ^ 2 +
    ‖SobolevDiv.HDiv.divL (toHdivAux Ω u)‖ ^ 2 = ‖u‖ ^ 2
  rw [fieldL_toHdivAux, divL_toHdivAux, norm_zero, norm_inclHL_apply]
  ring
variable (Ω) in
/-- Linear isometric embedding of $H_L(\Omega)$ into $H_{\mathrm{div}}(\Omega)$
(`SobolevDiv.HDiv volume Ω`). -/
def HL.toHdiv : HL Ω →ₗᵢ[ℝ] SobolevDiv.HDiv volume Ω :=
  ⟨⟨⟨toHdivAux Ω, toHdivAux_add⟩, toHdivAux_smul⟩, norm_toHdivAux⟩
variable (Ω) in
@[simp] theorem HL.field_toHdiv (u : HL Ω) :
    SobolevDiv.HDiv.field (HL.toHdiv Ω u) = inclHL Ω u :=
  fieldL_toHdivAux u
variable (Ω) in
@[simp] theorem HL.div_toHdiv (u : HL Ω) : SobolevDiv.HDiv.div (HL.toHdiv Ω u) = 0 :=
  divL_toHdivAux u
/-- Every element of $H_L(\Omega)$ embeds into the vanishing-normal-trace subspace
`SobolevDiv.hDiv0Submodule volume Ω` ($H_0(\mathrm{div}, \Omega)$). -/
theorem HL.toHdiv_mem_hDiv0Submodule (u : HL Ω) :
    HL.toHdiv Ω u ∈ SobolevDiv.hDiv0Submodule volume Ω :=
  SobolevDiv.mem_hDiv0Submodule_iff.mpr fun ψ ↦ by
    rw [HL.field_toHdiv, HL.div_toHdiv, inner_inclHL_gradient_eq_zero, inner_zero_left, add_zero]
/-- On $H_L(\Omega)$, the $H_{\mathrm{div}}$ inner product equals the $L^2$ integral product. -/
theorem HL.inner_toHdiv_eq_setIntegral (u v : HL Ω) : ⟪HL.toHdiv Ω u, HL.toHdiv Ω v⟫_ℝ =
    ∫ x in SetLike.coe Ω, ⟪(inclHL Ω u) x, (inclHL Ω v) x⟫_ℝ := by
  rw [(HL.toHdiv Ω).inner_map_map, ← inner_inclHL_inclHL Ω, L2.inner_def]
/-- Weak Green identity on bounded open $\Omega \subseteq \mathbb{R}^3$ for $C^1(\mathbb{R}^3)$
scalar potentials. -/
theorem HL.integral_inner_gradient_eq_zero_of_contDiff (hΩ : Bornology.IsBounded (SetLike.coe Ω))
    (u : HL Ω) {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in SetLike.coe Ω, ⟪(inclHL Ω u) x, ∇ ψ x⟫_ℝ = 0 := by
  obtain ⟨v, -, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hψ.contDiffOn
    hΩ.isCompact_closure subset_closure (Set.subset_univ _)
  have horth : ⟪inclHL Ω u, TauCeti.W1p.gradient v⟫_ℝ = 0 := inner_inclHL_gradient_eq_zero u v
  rw [L2.inner_def] at horth; rw [← horth]; refine integral_congr_ae ?_
  filter_upwards [hgrad] with _ hx using by rw [hx]
end HLSpaceImplicit

/-! ### Section 2: Smooth Azimuthal Toroidal Fields in $H_L(\Omega)$ and Infinite-Dimensionality -/

section ToroidalFields
private def radialBump1D (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  ⟨(R / 4) ^ 2, (3 * R / 4) ^ 2, by positivity, by nlinarith⟩
/-- Smooth radial bump cutoff $x \mapsto b(\|x - c\|^2)$ supported in $B(c, R)$ for $R > 0$. -/
def toroidalCutoff (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if hR : 0 < R then radialBump1D R hR (‖x - c‖ ^ 2) else 0
theorem toroidalCutoff_def (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalCutoff c R x = if hR : 0 < R then
      (⟨(R / 4) ^ 2, (3 * R / 4) ^ 2, by positivity, by nlinarith⟩ : ContDiffBump (0 : ℝ))
        (‖x - c‖ ^ 2) else 0 := by rfl
/-- Smooth azimuthal toroidal field $x \mapsto (-(x_1 - c_1)\,\chi(x), (x_0 - c_0)\,\chi(x), 0)$. -/
def toroidalVec (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(x 1 - c 1) * toroidalCutoff c R x, (x 0 - c 0) * toroidalCutoff c R x, 0]
theorem toroidalVec_def (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalVec c R x = WithLp.toLp 2
      ![-(x 1 - c 1) * toroidalCutoff c R x, (x 0 - c 0) * toroidalCutoff c R x, 0] := by rfl

section ToroidalProps
variable (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
@[simp] theorem toroidalVec_apply_zero :
    toroidalVec c R x 0 = -(x 1 - c 1) * toroidalCutoff c R x := by rfl
@[simp] theorem toroidalVec_apply_one :
    toroidalVec c R x 1 = (x 0 - c 0) * toroidalCutoff c R x := by rfl
@[simp] theorem toroidalVec_apply_two : toroidalVec c R x 2 = 0 := by rfl
/-- `toroidalCutoff` is infinitely smooth on $\mathbb{R}^3$. -/
theorem contDiff_toroidalCutoff : ContDiff ℝ ∞ (toroidalCutoff c R) := by
  by_cases hR : 0 < R
  · have heq : toroidalCutoff c R = fun y ↦ radialBump1D R hR ⟪y - c, y - c⟫_ℝ :=
      funext fun _ ↦ by simp only [toroidalCutoff, hR, ↓reduceDIte, real_inner_self_eq_norm_sq]
    exact heq ▸ (radialBump1D R hR).contDiff.comp
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  · exact (funext fun _ ↦ by simp only [toroidalCutoff, hR, ↓reduceDIte]; rfl :
      toroidalCutoff c R = 0) ▸ contDiff_const
/-- `toroidalCutoff` is continuous on $\mathbb{R}^3$. -/
theorem continuous_toroidalCutoff : Continuous (toroidalCutoff c R) :=
  (contDiff_toroidalCutoff c R).continuous
/-- `toroidalCutoff` is pointwise nonnegative. -/
theorem toroidalCutoff_nonneg : 0 ≤ toroidalCutoff c R x := by
  dsimp only [toroidalCutoff]; split_ifs with hR
  · exact (radialBump1D R hR).nonneg
  · exact le_rfl
/-- `toroidalCutoff` is pointwise bounded above by $1$. -/
theorem toroidalCutoff_le_one : toroidalCutoff c R x ≤ 1 := by
  dsimp only [toroidalCutoff]; split_ifs with hR
  · exact (radialBump1D R hR).le_one
  · exact zero_le_one
/-- `toroidalVec` is infinitely smooth on $\mathbb{R}^3$. -/
theorem contDiff_toroidalVec : ContDiff ℝ ∞ (toroidalVec c R) := by
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun y i ↦
    ![-(y 1 - c 1) * toroidalCutoff c R y, (y 0 - c 0) * toroidalCutoff c R y, 0] i)
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.sub contDiff_const).neg).mul
      (contDiff_toroidalCutoff c R)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.sub contDiff_const).mul
      (contDiff_toroidalCutoff c R)
  · exact contDiff_const
/-- `toroidalVec` is continuous on $\mathbb{R}^3$. -/
theorem continuous_toroidalVec : Continuous (toroidalVec c R) :=
  (contDiff_toroidalVec c R).continuous
end ToroidalProps

/-- For $R > 0$ and $\|x - c\| \le R / 4$, `toroidalCutoff` equals $1$. -/
theorem toroidalCutoff_eq_one_of_norm_sub_le {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x - c‖ ≤ R / 4) : toroidalCutoff c R x = 1 := by
  simp only [toroidalCutoff, hR, ↓reduceDIte]; apply (radialBump1D R hR).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2
/-- For $\|x - c\| \ge 3 R / 4$, `toroidalCutoff` vanishes. -/
theorem toroidalCutoff_eq_zero_of_le_norm_sub {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 3 * R / 4 ≤ ‖x - c‖) : toroidalCutoff c R x = 0 := by
  dsimp only [toroidalCutoff]; split_ifs with hR
  · apply (radialBump1D R hR).zero_of_le_dist
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  · rfl
/-- At $c = 0$, `toroidalCutoff` is invariant under every linear isometry. -/
theorem toroidalCutoff_zero_isometry (R : ℝ)
    (L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : toroidalCutoff 0 R (L x) = toroidalCutoff 0 R x := by
  simp [toroidalCutoff]
/-- Coaxial $z$-axis form of `toroidalVec` when $c_0 = 0$ and $c_1 = 0$. -/
theorem toroidalVec_of_coord_zero {c : EuclideanSpace ℝ (Fin 3)} (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : toroidalVec c R x =
      WithLp.toLp 2 ![-x 1 * toroidalCutoff c R x, x 0 * toroidalCutoff c R x, 0] := by
  simp [toroidalVec_def, hc0, hc1]
@[simp] theorem toroidalVec_zero_center (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalVec 0 R x =
      WithLp.toLp 2 ![-x 1 * toroidalCutoff 0 R x, x 0 * toroidalCutoff 0 R x, 0] :=
  toroidalVec_of_coord_zero rfl rfl R x

private lemma tsupport_toroidalVec_subset_closedBall {c : Vec3} {R : ℝ} :
    tsupport (toroidalVec c R) ⊆ Metric.closedBall c (3 * R / 4) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot; rw [mem_closedBall_iff_norm, not_le] at hnot
  have h0 : toroidalCutoff c R x = 0 := toroidalCutoff_eq_zero_of_le_norm_sub hnot.le
  exact hx (by ext i; fin_cases i <;> simp [toroidalVec_def, h0])
/-- The topological support of `toroidalVec` is contained in $B(c, R)$. -/
theorem tsupport_toroidalVec_subset_ball (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    tsupport (toroidalVec c R) ⊆ Metric.ball c R := by
  by_cases hR : 0 < R
  · exact tsupport_toroidalVec_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  · have hzero : toroidalVec c R = 0 := by
      ext x i; fin_cases i <;> simp [toroidalVec_def, toroidalCutoff, hR]
    simp [hzero]
/-- `toroidalVec` has compact support on $\mathbb{R}^3$. -/
theorem hasCompactSupport_toroidalVec (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    HasCompactSupport (toroidalVec c R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (3 * R / 4))
    ((subset_tsupport _).trans tsupport_toroidalVec_subset_closedBall)

private def toroidalTestFunction (Ω : Opens Vec3) (c : Vec3) (R : ℝ)
    (hsub : Metric.ball c R ⊆ SetLike.coe Ω) : 𝓓(Ω, Vec3) :=
  ⟨toroidalVec c R, contDiff_toroidalVec c R, hasCompactSupport_toroidalVec c R,
    (tsupport_toroidalVec_subset_ball c R).trans hsub⟩
private lemma norm_sub_sq_eq_coords (x c : Vec3) :
    ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]
private lemma deriv_comp_shifted_sq {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (a b : ℝ) :
    deriv (fun t : ℝ ↦ φ ((a + t) ^ 2 + b)) 0 = deriv φ (a ^ 2 + b) * (2 * a) := by
  have ha : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have ht : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 2 + b) (2 * a) 0 := by
    convert (ha.mul ha).add_const b using 1
    · ext t; simp [sq]
    · ring
  exact ((by ring : (a + 0) ^ 2 + b = a ^ 2 + b) ▸
    (hφ.differentiableAt.hasDerivAt.comp (0 : ℝ) ht)).deriv

private lemma divergenceCLM_toroidalTestFunction_eq_zero (Ω : Opens Vec3) (c : Vec3) (R : ℝ)
    (hR : 0 < R) (hsub : Metric.ball c R ⊆ SetLike.coe Ω) :
    TestFunction.divergenceCLM (toroidalTestFunction Ω c R hsub) = 0 := by
  ext x; let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [TestFunction.divergenceCLM_apply_eq_sum b, Fin.sum_univ_three]
  let φ : ℝ → ℝ := radialBump1D R hR
  have hφ : Differentiable ℝ φ := ((radialBump1D R hR).contDiff (n := ⊤)).differentiable (by simp)
  have hcut : ∀ y : Vec3, toroidalCutoff c R y = φ (‖y - c‖ ^ 2) :=
    fun _ ↦ by simp only [toroidalCutoff, hR, ↓reduceDIte, φ]
  have hb_repr : ∀ (y : Vec3) (i : Fin 3), b.repr y i = y i := fun _ _ ↦ by simp [b]
  have hd0 : lineDeriv ℝ (fun y ↦ b.repr (toroidalTestFunction Ω c R hsub y) 0) x (b 0) =
      -(x 1 - c 1) * (deriv φ (‖x - c‖ ^ 2) * (2 * (x 0 - c 0))) := by
    change deriv (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 0)) 0) 0 = _
    have hfun : (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 0)) 0) = fun t : ℝ ↦
        -(x 1 - c 1) * φ ((x 0 - c 0 + t) ^ 2 + ((x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2)) := by
      ext t; rw [hb_repr, toroidalVec_apply_zero, hcut, norm_sub_sq_eq_coords]
      have hx0 : (x + t • b 0) 0 - c 0 = x 0 - c 0 + t := by simp [b]; ring
      rw [hx0, show (x + t • b 0) 1 = x 1 by simp [b], show (x + t • b 0) 2 = x 2 by simp [b],
        add_assoc]
    rw [hfun, deriv_const_mul_field, deriv_comp_shifted_sq hφ, ← add_assoc, ← norm_sub_sq_eq_coords]
  have hd1 : lineDeriv ℝ (fun y ↦ b.repr (toroidalTestFunction Ω c R hsub y) 1) x (b 1) =
      (x 0 - c 0) * (deriv φ (‖x - c‖ ^ 2) * (2 * (x 1 - c 1))) := by
    change deriv (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 1)) 1) 0 = _
    have hfun : (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 1)) 1) = fun t : ℝ ↦
        (x 0 - c 0) * φ ((x 1 - c 1 + t) ^ 2 + ((x 0 - c 0) ^ 2 + (x 2 - c 2) ^ 2)) := by
      ext t; rw [hb_repr, toroidalVec_apply_one, hcut, norm_sub_sq_eq_coords]
      have hx1 : (x + t • b 1) 1 - c 1 = x 1 - c 1 + t := by simp [b]; ring
      rw [show (x + t • b 1) 0 = x 0 by simp [b], hx1, show (x + t • b 1) 2 = x 2 by simp [b]]
      congr 2; ring
    rw [hfun, deriv_const_mul_field, deriv_comp_shifted_sq hφ,
      show (x 1 - c 1) ^ 2 + ((x 0 - c 0) ^ 2 + (x 2 - c 2) ^ 2) = ‖x - c‖ ^ 2 by
        rw [norm_sub_sq_eq_coords]; ring]
  have hd2 : lineDeriv ℝ (fun y ↦ b.repr (toroidalTestFunction Ω c R hsub y) 2) x (b 2) = 0 := by
    change deriv (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 2)) 2) 0 = 0
    rw [show (fun t : ℝ ↦ b.repr (toroidalVec c R (x + t • b 2)) 2) = fun _ ↦ 0 by
      ext t; rw [hb_repr, toroidalVec_apply_two], deriv_const]
  rw [hd0, hd1, hd2]; change _ = (0 : ℝ); ring

private lemma memLp_toroidalVec (Ω : Opens Vec3) (c : Vec3) (R : ℝ) :
    MemLp (toroidalVec c R) 2 (volume.restrict (SetLike.coe Ω)) :=
  (continuous_toroidalVec c R).memLp_of_hasCompactSupport (hasCompactSupport_toroidalVec c R)

/-- The $L^2(\Omega)$ class of `toroidalVec` supported in $B(c, R) \subseteq \Omega$ ($R > 0$),
bundled in $H_L(\Omega)$. -/
def toroidalHL (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (hR : 0 < R) (hsub : Metric.ball c R ⊆ SetLike.coe Ω) : HL Ω :=
  ⟨(memLp_toroidalVec Ω c R).toLp (toroidalVec c R), by
    rw [mem_HL_iff']; intro ψ; let Φ : 𝓓(Ω, Vec3) := toroidalTestFunction Ω c R hsub
    have hw := (TauCeti.W1p.hasWeakFDerivOn ψ).integral_divergenceCLM_smul_eq_neg_integral Φ
    have h0 : ∫ x, (0 : 𝓓(Ω, ℝ)) x • TauCeti.W1p.value ψ x ∂volume = 0 := by simp
    rw [divergenceCLM_toroidalTestFunction_eq_zero Ω c R hR hsub, h0] at hw
    have hw' : ∫ x, ⟪TauCeti.W1p.gradient ψ x, Φ x⟫_ℝ ∂volume = 0 := by
      simpa only [innerSL_apply_apply] using neg_eq_zero.mp hw.symm
    have hset : ∫ x in SetLike.coe Ω, ⟪TauCeti.W1p.gradient ψ x, toroidalVec c R x⟫_ℝ = 0 := by
      rw [← hw']; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hΦ0 : toroidalVec c R x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (Φ.tsupport_subset hmem)
      change ⟪TauCeti.W1p.gradient ψ x, toroidalVec c R x⟫_ℝ = 0; rw [hΦ0, inner_zero_right]
    rw [L2.inner_def, ← hset]; refine integral_congr_ae ?_
    filter_upwards [(memLp_toroidalVec Ω c R).coeFn_toLp] with _ hx using by rw [hx]⟩
/-- Almost-everywhere evaluation formula for `toroidalHL`. -/
theorem coeFn_inclHL_toroidalHL (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hR : 0 < R) (hsub : Metric.ball c R ⊆ SetLike.coe Ω) :
    (inclHL Ω (toroidalHL Ω c R hR hsub) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict (SetLike.coe Ω)] toroidalVec c R := (memLp_toroidalVec Ω c R).coeFn_toLp
/-- Every azimuthal toroidal field `toroidalHL` with $R > 0$ is nonzero. -/
theorem toroidalHL_ne_zero (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hR : 0 < R) (hsub : Metric.ball c R ⊆ SetLike.coe Ω) :
    toroidalHL Ω c R hR hsub ≠ 0 := by
  intro hzero
  have hae : toroidalVec c R =ᵐ[volume.restrict (SetLike.coe Ω)] 0 := by
    have h1 := (coeFn_inclHL_toroidalHL Ω c R hR hsub).symm; rw [hzero, map_zero] at h1
    exact h1.trans (Lp.coeFn_zero Vec3 2 (volume.restrict (SetLike.coe Ω)))
  let x₀ : Vec3 := c + WithLp.toLp 2 ![R / 8, 0, 0]
  have hx₀_norm : ‖x₀ - c‖ = R / 8 := by
    rw [add_sub_cancel_left, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  have hx₀_mem : x₀ ∈ SetLike.coe Ω := hsub (by rw [mem_ball_iff_norm, hx₀_norm]; linarith)
  have hx₀_cut : toroidalCutoff c R x₀ = 1 :=
    toroidalCutoff_eq_one_of_norm_sub_le hR (by rw [hx₀_norm]; linarith)
  have hx₀_ne : toroidalVec c R x₀ ≠ 0 := fun hv0 ↦ by
    have h1 : toroidalVec c R x₀ 1 = 0 := by simp [hv0]
    rw [toroidalVec_apply_one, hx₀_cut, mul_one] at h1
    linarith [show x₀ 0 - c 0 = R / 8 by simp [x₀]]
  have hU_open : IsOpen (SetLike.coe Ω ∩ {x | toroidalVec c R x ≠ 0}) :=
    Ω.isOpen.inter (isOpen_ne_fun (continuous_toroidalVec c R) continuous_const)
  have hU_pos := IsOpen.measure_pos volume hU_open ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hae' := ae_iff.mp hae
  rw [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm] at hae'; exact hU_pos.ne' hae'
/-- Azimuthal toroidal fields supported on disjoint open balls are orthogonal in $H_L(\Omega)$. -/
theorem inner_toroidalHL_eq_zero_of_disjoint {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3)} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hsub₁ : Metric.ball c₁ R₁ ⊆ SetLike.coe Ω) (hsub₂ : Metric.ball c₂ R₂ ⊆ SetLike.coe Ω)
    (hdisj : Disjoint (Metric.ball c₁ R₁) (Metric.ball c₂ R₂)) :
    ⟪toroidalHL Ω c₁ R₁ hR₁ hsub₁, toroidalHL Ω c₂ R₂ hR₂ hsub₂⟫_ℝ = 0 := by
  rw [← inner_inclHL_inclHL Ω, L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_inclHL_toroidalHL Ω c₁ R₁ hR₁ hsub₁,
    coeFn_inclHL_toroidalHL Ω c₂ R₂ hR₂ hsub₂] with x hx₁ hx₂
  rw [hx₁, hx₂]; by_cases h1 : x ∈ Metric.ball c₁ R₁
  · simp [image_eq_zero_of_notMem_tsupport fun ht ↦
      Set.disjoint_left.mp hdisj h1 (tsupport_toroidalVec_subset_ball c₂ R₂ ht)]
  · simp [image_eq_zero_of_notMem_tsupport fun ht ↦ h1 (tsupport_toroidalVec_subset_ball c₁ R₁ ht)]
/-- For every nonempty open domain $\Omega \subseteq \mathbb{R}^3$, $H_L(\Omega)$ is nontrivial. -/
theorem nontrivial_HL_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : (SetLike.coe Ω).Nonempty) : Nontrivial (HL Ω) := by
  obtain ⟨x₀, hx₀⟩ := hΩ; obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  exact ⟨⟨toroidalHL Ω x₀ R hR hsub, 0, toroidalHL_ne_zero Ω x₀ R hR hsub⟩⟩
/-- On any nonempty open $\Omega \subseteq \mathbb{R}^3$, $H_L(\Omega)$ is infinite-dimensional. -/
theorem not_finiteDimensional_HL_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : (SetLike.coe Ω).Nonempty) : ¬ FiniteDimensional ℝ (HL Ω) := by
  intro _; obtain ⟨x₀, hx₀⟩ := hΩ; obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let e₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [e₀]
  let t : ℕ → ℝ := fun n ↦ (R / ((n : ℝ) + 2) + R / ((n : ℝ) + 1)) / 2
  let r : ℕ → ℝ := fun n ↦ (R / ((n : ℝ) + 1) - R / ((n : ℝ) + 2)) / 4
  let c : ℕ → Vec3 := fun n ↦ x₀ + t n • e₀
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp only [r]; linarith [div_lt_div_of_pos_left hR (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)]
  have hball_sub : ∀ n : ℕ, Metric.ball (c n) (r n) ⊆ SetLike.coe Ω := fun n y hy ↦ by
    apply hsub; rw [mem_ball_iff_norm] at hy ⊢
    have htn_nonneg : 0 ≤ t n := by dsimp only [t]; positivity
    have hc_norm : ‖c n - x₀‖ = t n := by
      simp only [c, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg htn_nonneg]
    have hsum : t n + r n < R / ((n : ℝ) + 1) := by
      have hrp := hr_pos n; dsimp only [t, r] at hrp ⊢; linarith
    have hle_R : R / ((n : ℝ) + 1) ≤ R :=
      div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖y - x₀‖ = ‖(y - c n) + (c n - x₀)‖ := by abel_nf
      _ ≤ ‖y - c n‖ + ‖c n - x₀‖ := norm_add_le _ _
      _ < R := by linarith [hc_norm]
  have hsep :
      ∀ {m n : ℕ}, m < n → Disjoint (Metric.ball (c m) (r m)) (Metric.ball (c n) (r n)) := by
    intro m n hmn; refine Metric.ball_disjoint_ball ?_; have hmn_nat : m + 2 ≤ n + 1 := by omega
    have hdiv_le : R / ((n : ℝ) + 1) ≤ R / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast hmn_nat)
    have htm_gt : R / ((m : ℝ) + 2) < t m - r m := by
      have hrm := hr_pos m; dsimp only [t, r] at hrm ⊢; linarith
    have htn_lt : t n + r n < R / ((n : ℝ) + 1) := by
      have hrn := hr_pos n; dsimp only [t, r] at hrn ⊢; linarith
    have hdiff_pos : 0 < t m - t n := by linarith [hr_pos m, hr_pos n]
    have hdist : dist (c m) (c n) = t m - t n := by
      rw [dist_eq_norm, show c m - c n = (t m - t n) • e₀ by
        dsimp only [c]; rw [add_sub_add_left_eq_sub, ← sub_smul],
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hdiff_pos.le]
    linarith
  let f : ℕ → HL Ω := fun n ↦ toroidalHL Ω (c n) (r n) (hr_pos n) (hball_sub n)
  have hf_ne : ∀ n : ℕ, f n ≠ 0 := fun n ↦ toroidalHL_ne_zero Ω (c n) (r n) (hr_pos n) (hball_sub n)
  have hf_ortho : Pairwise fun m n ↦ ⟪f m, f n⟫_ℝ = 0 := fun m n hmn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact inner_toroidalHL_eq_zero_of_disjoint (hr_pos m) (hr_pos n) _ _ (hsep hlt)
    · rw [real_inner_comm]
      exact inner_toroidalHL_eq_zero_of_disjoint (hr_pos n) (hr_pos m) _ _ (hsep hgt)
  let _ : Finite ℕ := (linearIndependent_of_ne_zero_of_inner_eq_zero hf_ne hf_ortho).finite
  exact _root_.not_finite ℕ
end ToroidalFields

/-! ### Section 3: Admissible Resistivity $L^\infty_+(\Omega)$ and Compressed Operators -/

section ResistivityImplicit
variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
/-- Scalar resistivity $\eta \in L^\infty_+(\Omega)$: essentially bounded and uniformly positive. -/
def IsAdmissibleResistivity (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  MemLp η ⊤ (volume.restrict (SetLike.coe Ω)) ∧
    ∃ η₀ > 0, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), η₀ ≤ η x
@[simp, grind =] theorem isAdmissibleResistivity_iff {η : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsAdmissibleResistivity Ω η ↔ MemLp η ⊤ (volume.restrict (SetLike.coe Ω)) ∧
      ∃ η₀ > 0, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), η₀ ≤ η x := Iff.rfl
/-- An admissible resistivity on $\Omega$ belongs to $L^\infty(\Omega)$. -/
theorem IsAdmissibleResistivity.memLp {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : IsAdmissibleResistivity Ω η) : MemLp η ⊤ (volume.restrict (SetLike.coe Ω)) := hη.1
/-- Every strictly positive constant $c > 0$ defines an admissible resistivity on $\Omega$. -/
theorem isAdmissibleResistivity_const (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {c : ℝ}
    (hc : 0 < c) : IsAdmissibleResistivity Ω (fun _ ↦ c) :=
  ⟨memLp_top_const c, c, hc, ae_of_all _ fun _ ↦ le_rfl⟩
/-- Any $\eta \in L^\infty(\Omega)$ is bounded almost everywhere by its essential supremum norm. -/
theorem ae_le_essSup_of_memLp_top {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      ‖η x‖ ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe Ω))).toReal := by
  filter_upwards [ae_le_essSup (f := fun x ↦ ‖η x‖ₑ) (μ := volume.restrict (SetLike.coe Ω))]
    with _ hx
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hη.eLpNorm_ne_top (hx.trans eLpNormEssSup_le_eLpNorm_top)
end ResistivityImplicit

section ResistivityExplicit
variable (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
/-- Pointwise multiplication operator $u \mapsto \eta \cdot u$ on $L^2(\Omega; \mathbb{R}^3)$. -/
def mulResistivity (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω)) :=
  (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).holderL
      (volume.restrict (SetLike.coe Ω)) ⊤ 2 2 (hη.toLp η)
theorem mulResistivity_def (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    mulResistivity Ω η hη = (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).holderL
        (volume.restrict (SetLike.coe Ω)) ⊤ 2 2 (hη.toLp η) := by rfl
/-- Almost-everywhere pointwise action of `mulResistivity`. -/
theorem coeFn_mulResistivity (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω)))
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :
    (mulResistivity Ω η hη u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict (SetLike.coe Ω)] fun x ↦ η x • u x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec3 →L[ℝ] Vec3).coeFn_holder
    (r := 2) (hη.toLp η) u, hη.coeFn_toLp] with _ hx hηx
  simpa only [mulResistivity_def, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, hηx] using hx
/-- Integral formula for the $L^2(\Omega)$ inner product of `mulResistivity`. -/
theorem inner_mulResistivity_eq (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω)))
    (u v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) :
    ⟪mulResistivity Ω η hη u, v⟫_ℝ = ∫ x in SetLike.coe Ω, η x * ⟪u x, v x⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulResistivity Ω η hη u] with _ hx using by rw [hx, real_inner_smul_left]
/-- `mulResistivity` is self-adjoint on $L^2(\Omega; \mathbb{R}^3)$. -/
theorem isSelfAdjoint_mulResistivity (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) : IsSelfAdjoint (mulResistivity Ω η hη) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪mulResistivity Ω η hη u, v⟫_ℝ = ⟪u, mulResistivity Ω η hη v⟫_ℝ
  rw [real_inner_comm (mulResistivity Ω η hη v) u, inner_mulResistivity_eq, inner_mulResistivity_eq]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])
/-- Operator norm bound $\|u \mapsto \eta u\| \le \|\eta\|_{L^\infty(\Omega)}$. -/
theorem norm_mulResistivity_le (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    ‖mulResistivity Ω η hη‖ ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe Ω))).toReal := by
  refine opNorm_le_bound _ ENNReal.toReal_nonneg fun u ↦ ?_
  have heq : mulResistivity Ω η hη u = hη.toLp η • u := by
    apply Lp.ext; filter_upwards [coeFn_mulResistivity Ω η hη u,
      Lp.coeFn_lpSMul (r := 2) (hη.toLp η) u, hη.coeFn_toLp] with _ h1 h2 h3
    simp [h1, h2, h3]
  rw [heq, ← Lp.norm_toLp η hη]; exact Lp.norm_smul_le (hη.toLp η) u
@[simp] theorem mulResistivity_const (c : ℝ) :
    mulResistivity Ω (fun _ ↦ c) (memLp_top_const c) = c • ContinuousLinearMap.id ℝ
      (Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))) := by
  ext1 u; apply Lp.ext; filter_upwards [coeFn_mulResistivity Ω (fun _ ↦ c) (memLp_top_const c) u,
    Lp.coeFn_smul c u] with _ h1 h2 using by simp [h1, h2]
/-- `mulResistivity` is additive in the scalar symbol. -/
theorem mulResistivity_add {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe Ω)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe Ω)))
    (hαβ : MemLp (α + β) ⊤ (volume.restrict (SetLike.coe Ω))) :
    mulResistivity Ω (α + β) hαβ = mulResistivity Ω α hα + mulResistivity Ω β hβ := by
  ext1 u; apply Lp.ext; filter_upwards [coeFn_mulResistivity Ω (α + β) hαβ u,
    Lp.coeFn_add (mulResistivity Ω α hα u) (mulResistivity Ω β hβ u),
    coeFn_mulResistivity Ω α hα u, coeFn_mulResistivity Ω β hβ u] with x hsum hadd ha hb
  change mulResistivity Ω (α + β) hαβ u x = (mulResistivity Ω α hα u + mulResistivity Ω β hβ u) x
  rw [hsum, hadd, Pi.add_apply, Pi.add_apply, ha, hb, add_smul]
/-- `mulResistivity` preserves subtraction in the scalar symbol. -/
theorem mulResistivity_sub {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe Ω)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe Ω)))
    (hαβ : MemLp (α - β) ⊤ (volume.restrict (SetLike.coe Ω))) :
    mulResistivity Ω (α - β) hαβ = mulResistivity Ω α hα - mulResistivity Ω β hβ := by
  ext1 u; apply Lp.ext; filter_upwards [coeFn_mulResistivity Ω (α - β) hαβ u,
    Lp.coeFn_sub (mulResistivity Ω α hα u) (mulResistivity Ω β hβ u),
    coeFn_mulResistivity Ω α hα u, coeFn_mulResistivity Ω β hβ u] with x hdiff hsub ha hb
  change mulResistivity Ω (α - β) hαβ u x = (mulResistivity Ω α hα u - mulResistivity Ω β hβ u) x
  rw [hdiff, hsub, Pi.sub_apply, Pi.sub_apply, ha, hb, sub_smul]
/-- Compressed resistivity operator $\mathcal{P}_\Omega \eta \mathcal{P}_\Omega$ on $H_L$. -/
def projResistivityOp (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) : HL Ω →L[ℝ] HL Ω :=
  (projHL Ω).comp ((mulResistivity Ω η hη).comp (inclHL Ω))
theorem projResistivityOp_def (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    projResistivityOp Ω η hη = (projHL Ω).comp ((mulResistivity Ω η hη).comp (inclHL Ω)) := by rfl
@[simp, grind =] theorem projResistivityOp_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) (u : HL Ω) :
    projResistivityOp Ω η hη u = projHL Ω (mulResistivity Ω η hη (inclHL Ω u)) := by rfl
/-- Integral representation of the $H_L(\Omega)$ inner product of `projResistivityOp`. -/
theorem inner_projResistivityOp_eq (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) (u v : HL Ω) :
    ⟪projResistivityOp Ω η hη u, v⟫_ℝ =
      ∫ x in SetLike.coe Ω, η x * ⟪(inclHL Ω u) x, (inclHL Ω v) x⟫_ℝ := by
  rw [projResistivityOp_apply, inner_projHL_left, inner_mulResistivity_eq]
/-- `projResistivityOp` is self-adjoint on $H_L(\Omega)$. -/
theorem isSelfAdjoint_projResistivityOp (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    IsSelfAdjoint (projResistivityOp Ω η hη) := by
  rw [projResistivityOp_def, ← adjoint_inclHL]
  exact (isSelfAdjoint_mulResistivity Ω η hη).adjoint_conj (inclHL Ω)
/-- Operator norm bound $\|\mathcal{P}_\Omega \eta \mathcal{P}_\Omega\| \le \|\eta\|_{L^\infty}$. -/
theorem norm_projResistivityOp_le (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) :
    ‖projResistivityOp Ω η hη‖ ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe Ω))).toReal := by
  refine opNorm_le_bound _ ENNReal.toReal_nonneg fun u ↦ ?_
  calc ‖projResistivityOp Ω η hη u‖
      ≤ ‖mulResistivity Ω η hη (inclHL Ω u)‖ := norm_projHL_apply_le Ω _
    _ ≤ ‖mulResistivity Ω η hη‖ * ‖inclHL Ω u‖ := le_opNorm _ _
    _ ≤ (eLpNorm η ⊤ (volume.restrict (SetLike.coe Ω))).toReal * ‖u‖ := by
        rw [norm_inclHL_apply]; gcongr; exact norm_mulResistivity_le Ω η hη
@[simp] theorem projResistivityOp_const (c : ℝ) :
    projResistivityOp Ω (fun _ ↦ c) (memLp_top_const c) =
      c • ContinuousLinearMap.id ℝ (HL Ω) := by ext u; simp [projResistivityOp_def]
/-- `projResistivityOp` is additive in the resistivity profile. -/
theorem projResistivityOp_add {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe Ω)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe Ω)))
    (hαβ : MemLp (α + β) ⊤ (volume.restrict (SetLike.coe Ω))) :
    projResistivityOp Ω (α + β) hαβ = projResistivityOp Ω α hα + projResistivityOp Ω β hβ := by
  ext u; simp [projResistivityOp_def, mulResistivity_add Ω hα hβ hαβ]
/-- `projResistivityOp` preserves subtraction in the resistivity profile. -/
theorem projResistivityOp_sub {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe Ω)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe Ω)))
    (hαβ : MemLp (α - β) ⊤ (volume.restrict (SetLike.coe Ω))) :
    projResistivityOp Ω (α - β) hαβ = projResistivityOp Ω α hα - projResistivityOp Ω β hβ := by
  ext u; simp [projResistivityOp_def, mulResistivity_sub Ω hα hβ hαβ]
end ResistivityExplicit

section ResistivityOrder
variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
/-- Lower quadratic-form bound (coercivity when $\eta_0 > 0$) of `projResistivityOp`. -/
theorem le_inner_projResistivityOp_self
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω))) {η₀ : ℝ}
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), η₀ ≤ η x) (u : HL Ω) :
    η₀ * ‖u‖ ^ 2 ≤ ⟪projResistivityOp Ω η hη u, u⟫_ℝ := by
  rw [← norm_inclHL_apply Ω u, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul,
    inner_projResistivityOp_eq]
  have hint_lhs : Integrable (fun x ↦ η₀ * ⟪(inclHL Ω u) x, (inclHL Ω u) x⟫_ℝ)
      (volume.restrict (SetLike.coe Ω)) :=
    (L2.integrable_inner (inclHL Ω u) (inclHL Ω u)).const_mul η₀
  have hint_rhs : Integrable (fun x ↦ η x * ⟪(inclHL Ω u) x, (inclHL Ω u) x⟫_ℝ)
      (volume.restrict (SetLike.coe Ω)) := by
    refine (L2.integrable_inner (mulResistivity Ω η hη (inclHL Ω u)) (inclHL Ω u)).congr ?_
    filter_upwards [coeFn_mulResistivity Ω η hη (inclHL Ω u)] with _ hx using
      by rw [hx, real_inner_smul_left]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hη₀] with _ hx using mul_le_mul_of_nonneg_right hx real_inner_self_nonneg
/-- Nonnegativity almost everywhere of $\eta$ makes `projResistivityOp` a positive operator. -/
theorem isPositive_projResistivityOp_of_ae_nonneg
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : MemLp η ⊤ (volume.restrict (SetLike.coe Ω)))
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), 0 ≤ η x) :
    (projResistivityOp Ω η hη).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr ⟨isSelfAdjoint_projResistivityOp Ω η hη,
    fun u ↦ by simpa using le_inner_projResistivityOp_self hη hη₀ u⟩
/-- Almost-everywhere order $\alpha \le \beta$ implies Loewner order of `projResistivityOp`. -/
theorem projResistivityOp_mono {α β : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe Ω)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe Ω)))
    (hαβ : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), α x ≤ β x) :
    projResistivityOp Ω α hα ≤ projResistivityOp Ω β hβ := by
  rw [ContinuousLinearMap.le_def, ← projResistivityOp_sub Ω hβ hα (hβ.sub hα)]
  exact isPositive_projResistivityOp_of_ae_nonneg (hβ.sub hα)
    (hαβ.mono fun _ hx ↦ sub_nonneg.mpr hx)
/-- Every admissible $\eta \in L^\infty_+(\Omega)$ yields an invertible `projResistivityOp`. -/
theorem isUnit_projResistivityOp {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : IsAdmissibleResistivity Ω η) : IsUnit (projResistivityOp Ω η hη.memLp) := by
  obtain ⟨η₀, hη₀_pos, hη₀_le⟩ := hη.2; let c₀ : ℝ≥0 := ⟨η₀, hη₀_pos.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (projResistivityOp Ω η hη.memLp)
    (c := c₀) (by exact_mod_cast hη₀_pos) fun u ↦ ?_
  have hcoerc := le_inner_projResistivityOp_self hη.memLp hη₀_le u
  change ‖u‖ ^ 2 * η₀ ≤ ‖⟪projResistivityOp Ω η hη.memLp u, u⟫_ℝ‖
  rw [mul_comm, Real.norm_eq_abs]; exact hcoerc.trans (le_abs_self _)
end ResistivityOrder

section ResistivityEquiv
variable (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
/-- Continuous linear equivalence on $H_L(\Omega)$ induced by $\eta \in L^\infty_+(\Omega)$. -/
def projResistivityEquiv (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity Ω η) :
    HL Ω ≃L[ℝ] HL Ω := ContinuousLinearEquiv.ofUnit (isUnit_projResistivityOp hη).unit
theorem projResistivityEquiv_def (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity Ω η) : projResistivityEquiv Ω η hη =
      ContinuousLinearEquiv.ofUnit (isUnit_projResistivityOp hη).unit := by rfl
@[simp, grind =] theorem projResistivityEquiv_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity Ω η) (u : HL Ω) :
    projResistivityEquiv Ω η hη u = projResistivityOp Ω η hη.memLp u := by
  change ((isUnit_projResistivityOp hη).unit : HL Ω →L[ℝ] HL Ω) u = _; rw [IsUnit.unit_spec]
/-- Coercing `projResistivityEquiv` to a continuous linear map recovers `projResistivityOp`. -/
theorem coe_projResistivityEquiv (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity Ω η) :
    (projResistivityEquiv Ω η hη : HL Ω →L[ℝ] HL Ω) = projResistivityOp Ω η hη.memLp :=
  ContinuousLinearMap.ext fun u ↦ projResistivityEquiv_apply Ω η hη u
/-- Left-inverse identity for `(projResistivityEquiv Ω η hη).symm` on `projResistivityOp`. -/
theorem projResistivityEquiv_symm_apply_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity Ω η) (u : HL Ω) :
    (projResistivityEquiv Ω η hη).symm (projResistivityOp Ω η hη.memLp u) = u := by
  rw [← projResistivityEquiv_apply Ω η hη u]; exact (projResistivityEquiv Ω η hη).symm_apply_apply u
/-- Right-inverse identity for `projResistivityOp` on `(projResistivityEquiv Ω η hη).symm`. -/
theorem projResistivityEquiv_apply_symm_apply (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity Ω η) (u : HL Ω) :
    projResistivityOp Ω η hη.memLp ((projResistivityEquiv Ω η hη).symm u) = u := by
  rw [← projResistivityEquiv_apply Ω η hη]; exact (projResistivityEquiv Ω η hη).apply_symm_apply u
end ResistivityEquiv
end Papers.arxiv_2505_08959
end

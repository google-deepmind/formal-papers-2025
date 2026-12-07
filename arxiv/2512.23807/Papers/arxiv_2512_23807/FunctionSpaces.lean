module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBounds
public import Papers.arxiv_2512_23807.SpectralModes

import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Space-Time Sobolev Spaces $H^1(Q)$, $H^{1,1}_{0;0,}(Q)$, and $H^{1,1}_{0;,0}(Q)$

This module formalizes the spatial and space-time function spaces on the cylinder
$Q = \Omega \times (0, T) \subseteq \mathbb{R}^{d+1}$ from Section 2 (`zank:sec:FS`) of
`arXiv:2512.23807v2`:

1. **Space-time coordinates and carriers (`cylCoord`, `cylSpacePart`, `cylTimePart`,
   `spaceTimeCylinder`, `L2Spatial`, `H10Spatial`, `L2Cylinder`, `L2VecCylinder`, `H1Cylinder`,
   `H2Cylinder`)**: built directly on `EuclideanSpace ℝ (Fin (d + 1))`, `MeasureTheory.Lp`,
   `TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.Wkp`.
2. **Differential projections (`cylVal`, `cylGradX`, `cylDt`)**: value $u \in L^2(Q)$, spatial
   weak gradient $\nabla_x u \in L^2(Q)^d$, and weak time derivative $\partial_t u \in L^2(Q)$.
3. **Anisotropic trace subspaces (`HasZeroLateralTrace`, `HasZeroInitTrace`, `HasZeroTermTrace`,
   `h11InitZeroSubmodule`, `h11TermZeroSubmodule`)**: the closed subspaces
   $H^{1,1}_{0;0,}(Q) = H^1_{0,}(0, T; L^2(\Omega)) \cap L^2(0, T; H^1_0(\Omega)) \subset H^1(Q)$
   and $H^{1,1}_{0;,0}(Q) = H^1_{,0}(0, T; L^2(\Omega)) \cap L^2(0, T; H^1_0(\Omega))
   \subset H^1(Q)$.

## Main declarations

* `Papers.«arxiv-2512.23807».cylCoord`, `Papers.«arxiv-2512.23807».cylSpacePart`,
  `Papers.«arxiv-2512.23807».cylTimePart`, `Papers.«arxiv-2512.23807».spaceTimeCylinder`,
  `Papers.«arxiv-2512.23807».L2Spatial`, `Papers.«arxiv-2512.23807».H10Spatial`,
  `Papers.«arxiv-2512.23807».L2Cylinder`, `Papers.«arxiv-2512.23807».L2VecCylinder`,
  `Papers.«arxiv-2512.23807».H1Cylinder`, `Papers.«arxiv-2512.23807».H2Cylinder`: canonical
  spatial and space-time carriers.
* `Papers.«arxiv-2512.23807».cylVal`, `Papers.«arxiv-2512.23807».cylGradX`,
  `Papers.«arxiv-2512.23807».cylDt`: differential projections on $H^1(Q)$.
* `Papers.«arxiv-2512.23807».HasZeroLateralTrace`, `Papers.«arxiv-2512.23807».HasZeroInitTrace`,
  `Papers.«arxiv-2512.23807».HasZeroTermTrace`,
  `Papers.«arxiv-2512.23807».h11InitZeroSubmodule`,
  `Papers.«arxiv-2512.23807».h11TermZeroSubmodule`: initial-zero and terminal-zero space-time
  Sobolev submodules $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 2, `zank:sec:FS` (lines 102–118): `L2Spatial`, `H10Spatial`, `L2Cylinder`,
  `L2VecCylinder`, `H1Cylinder`, `H2Cylinder`, `HasZeroLateralTrace`, `HasZeroInitTrace`,
  `HasZeroTermTrace`, `h11InitZeroSubmodule`, `h11TermZeroSubmodule`.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

section CylinderCarriers

variable {d : ℕ}

/-- Embeds spatial coordinates $x \in \mathbb{R}^d$ and time $t \in \mathbb{R}$ as a space-time
point $(x, t) \in \mathbb{R}^{d+1}$. -/
def cylCoord (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

/-- Extracts the spatial coordinate $x \in \mathbb{R}^d$ of $p \in \mathbb{R}^{d+1}$. -/
def cylSpacePart (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init p.ofLp)

/-- Extracts the temporal coordinate $t \in \mathbb{R}$ of $p \in \mathbb{R}^{d+1}$. -/
def cylTimePart (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  p.ofLp (Fin.last d)

@[simp]
theorem cylSpacePart_cylCoord (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cylSpacePart (cylCoord x t) = x := by
  ext i
  simp [cylSpacePart, cylCoord, Fin.init_snoc]

@[simp]
theorem cylTimePart_cylCoord (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cylTimePart (cylCoord x t) = t := by
  simp [cylTimePart, cylCoord]

@[simp]
theorem cylCoord_cylSpacePart_cylTimePart (p : EuclideanSpace ℝ (Fin (d + 1))) :
    cylCoord (cylSpacePart p) (cylTimePart p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [cylCoord, cylTimePart]
  · simp [cylCoord, cylSpacePart, Fin.snoc_castSucc, Fin.init_def]

@[simp]
theorem cylCoord_ofLp_last (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (cylCoord x t).ofLp (Fin.last d) = t := by
  simp [cylCoord]

@[simp]
theorem cylCoord_ofLp_castSucc (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    (cylCoord x t).ofLp (Fin.castSucc j) = x.ofLp j := by
  simp [cylCoord, Fin.snoc_castSucc]

@[simp]
theorem cylSpacePart_ofLp (p : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    (cylSpacePart p).ofLp j = p.ofLp (Fin.castSucc j) := by
  simp [cylSpacePart, Fin.init_def]

theorem cylTimePart_eq (p : EuclideanSpace ℝ (Fin (d + 1))) :
    cylTimePart p = p.ofLp (Fin.last d) := by
  rw [cylTimePart]

/-- Continuous linear map extracting the spatial gradient vector in $\mathbb{R}^d$ from a
space-time gradient vector in $\mathbb{R}^{d+1}$. -/
def spatialGradProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := cylSpacePart
      map_add' := fun p q ↦ by ext i; simp [cylSpacePart, Fin.init_def]
      map_smul' := fun c p ↦ by ext i; simp [cylSpacePart, Fin.init_def] }
    1 fun p ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ i : Fin d, ((cylSpacePart p).ofLp i) ^ 2 ≤ ∑ i : Fin (d + 1), (p.ofLp i) ^ 2
      have hlhs : ∑ i : Fin d, ((cylSpacePart p).ofLp i) ^ 2 =
          ∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [cylSpacePart, Fin.init_def]
      rw [hlhs]
      calc ∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2
          ≤ (∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2) + (p.ofLp (Fin.last d)) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = ∑ i : Fin (d + 1), (p.ofLp i) ^ 2 :=
            (Fin.sum_univ_castSucc (fun i : Fin (d + 1) ↦ (p.ofLp i) ^ 2)).symm

/-- Continuous linear map extracting the temporal derivative component from a space-time gradient
vector in $\mathbb{R}^{d+1}$. -/
def temporalDerivProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last d)

@[simp]
theorem spatialGradProjCLM_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    spatialGradProjCLM d p = cylSpacePart p := by
  rw [spatialGradProjCLM]
  rfl

@[simp]
theorem temporalDerivProjCLM_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    temporalDerivProjCLM d p = cylTimePart p := by
  rw [temporalDerivProjCLM]
  rfl

/-- The open space-time cylinder $Q = \Omega \times (0, T) \subseteq \mathbb{R}^{d+1}$. -/
def spaceTimeCylinder (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := {p | cylSpacePart p ∈ Omega ∧ cylTimePart p ∈ Ioo 0 T}
  is_open' := (Omega.isOpen.preimage (spatialGradProjCLM d).continuous).inter
    (isOpen_Ioo.preimage (temporalDerivProjCLM d).continuous)

@[simp]
theorem mem_spaceTimeCylinder_iff (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    p ∈ spaceTimeCylinder Omega T ↔ cylSpacePart p ∈ Omega ∧ cylTimePart p ∈ Ioo 0 T := by
  rw [spaceTimeCylinder]
  rfl

theorem cylCoord_mem_spaceTimeCylinder_iff (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cylCoord x t ∈ spaceTimeCylinder Omega T ↔ x ∈ Omega ∧ t ∈ Ioo 0 T := by
  simp

/-- Measure-preserving equivalence between $\mathbb{R}^d \times \mathbb{R}$ (with product
Lebesgue measure) and $\mathbb{R}^{d+1}$ sending $(x, t) \mapsto \mathrm{cylCoord}(x, t)$. -/
def cylCoordMeasurableEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    ((MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm)).trans
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))

theorem cylCoordMeasurableEquiv_apply (d : ℕ) (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    cylCoordMeasurableEquiv d q = cylCoord q.1 q.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [cylCoordMeasurableEquiv, cylCoord, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · simp [cylCoordMeasurableEquiv, cylCoord, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl

theorem measurePreserving_cylCoordMeasurableEquiv (d : ℕ) :
    MeasurePreserving (cylCoordMeasurableEquiv d) volume volume := by
  unfold cylCoordMeasurableEquiv
  refine (PiLp.volume_preserving_toLp (Fin (d + 1))).comp ?_
  refine ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm).comp ?_
  refine (Measure.measurePreserving_swap).comp ?_
  exact ((PiLp.volume_preserving_toLp (Fin d)).symm).prod (MeasurePreserving.id volume)

/-- Spatial Lebesgue space $L^2(\Omega)$. -/
abbrev L2Spatial (Omega : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))

/-- Homogeneous Dirichlet spatial Sobolev space $H^1_0(\Omega) = W^{1,2}_0(\Omega)$. -/
abbrev H10Spatial (Omega : Opens (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.W1p0 volume Omega 2

/-- Space-time Lebesgue space $L^2(Q)$ on $Q = \Omega \times (0, T) \subseteq \mathbb{R}^{d+1}$. -/
abbrev L2Cylinder (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :=
  Lp ℝ 2 (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))

/-- Vector-valued space-time Lebesgue space $L^2(Q)^d$ on $Q = \Omega \times (0, T)$. -/
abbrev L2VecCylinder (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :=
  Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))

/-- First-order space-time Sobolev space $H^1(Q) = W^{1,2}(Q)$. -/
abbrev H1Cylinder (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :=
  TauCeti.W1p volume (spaceTimeCylinder Omega T) 2

/-- Second-order space-time Sobolev space $H^2(Q) = W^{2,2}(Q)$. -/
abbrev H2Cylinder (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :=
  TauCeti.Wkp volume (spaceTimeCylinder Omega T) 2 2

variable {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- The $L^2(Q)$ value component of $u \in H^1(Q)$. -/
def cylVal (u : H1Cylinder Omega T) : L2Cylinder Omega T :=
  W1p.value u

theorem cylVal_def (u : H1Cylinder Omega T) : cylVal u = W1p.value u := by
  rw [cylVal]

@[simp]
theorem cylVal_zero : cylVal (0 : H1Cylinder Omega T) = 0 := by
  rw [cylVal_def, ← W1p.valueL_apply, map_zero]

@[simp]
theorem cylVal_add (u v : H1Cylinder Omega T) : cylVal (u + v) = cylVal u + cylVal v := by
  rw [cylVal_def, cylVal_def, cylVal_def, ← W1p.valueL_apply, ← W1p.valueL_apply,
    ← W1p.valueL_apply, map_add]

@[simp]
theorem cylVal_neg (u : H1Cylinder Omega T) : cylVal (-u) = -cylVal u := by
  rw [cylVal_def, cylVal_def, ← W1p.valueL_apply, ← W1p.valueL_apply, map_neg]

@[simp]
theorem cylVal_sub (u v : H1Cylinder Omega T) : cylVal (u - v) = cylVal u - cylVal v := by
  rw [cylVal_def, cylVal_def, cylVal_def, ← W1p.valueL_apply, ← W1p.valueL_apply,
    ← W1p.valueL_apply, map_sub]

@[simp]
theorem cylVal_smul (c : ℝ) (u : H1Cylinder Omega T) : cylVal (c • u) = c • cylVal u := by
  rw [cylVal_def, cylVal_def, ← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]

/-- The spatial weak gradient $\nabla_x u \in L^2(Q)^d$ of $u \in H^1(Q)$. -/
def cylGradX (u : H1Cylinder Omega T) : L2VecCylinder Omega T :=
  (spatialGradProjCLM d).compLpL 2 _ (W1p.gradient u)

theorem cylGradX_def (u : H1Cylinder Omega T) :
    cylGradX u = (spatialGradProjCLM d).compLpL 2 _ (W1p.gradient u) := by
  rw [cylGradX]

@[simp]
theorem cylGradX_zero : cylGradX (0 : H1Cylinder Omega T) = 0 := by
  rw [cylGradX_def, ← W1p.gradientL_apply, map_zero, map_zero]

@[simp]
theorem cylGradX_add (u v : H1Cylinder Omega T) : cylGradX (u + v) = cylGradX u + cylGradX v := by
  rw [cylGradX_def, cylGradX_def, cylGradX_def, W1p.gradient_add, map_add]

@[simp]
theorem cylGradX_neg (u : H1Cylinder Omega T) : cylGradX (-u) = -cylGradX u := by
  rw [cylGradX_def, cylGradX_def, W1p.gradient_neg, map_neg]

@[simp]
theorem cylGradX_sub (u v : H1Cylinder Omega T) : cylGradX (u - v) = cylGradX u - cylGradX v := by
  rw [cylGradX_def, cylGradX_def, cylGradX_def, W1p.gradient_sub, map_sub]

@[simp]
theorem cylGradX_smul (c : ℝ) (u : H1Cylinder Omega T) : cylGradX (c • u) = c • cylGradX u := by
  rw [cylGradX_def, cylGradX_def, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul, map_smul]

/-- The weak time derivative $\partial_t u \in L^2(Q)$ of $u \in H^1(Q)$. -/
def cylDt (u : H1Cylinder Omega T) : L2Cylinder Omega T :=
  (temporalDerivProjCLM d).compLpL 2 _ (W1p.gradient u)

theorem cylDt_def (u : H1Cylinder Omega T) :
    cylDt u = (temporalDerivProjCLM d).compLpL 2 _ (W1p.gradient u) := by
  rw [cylDt]

@[simp]
theorem cylDt_zero : cylDt (0 : H1Cylinder Omega T) = 0 := by
  rw [cylDt_def, ← W1p.gradientL_apply, map_zero, map_zero]

@[simp]
theorem cylDt_add (u v : H1Cylinder Omega T) : cylDt (u + v) = cylDt u + cylDt v := by
  rw [cylDt_def, cylDt_def, cylDt_def, W1p.gradient_add, map_add]

@[simp]
theorem cylDt_neg (u : H1Cylinder Omega T) : cylDt (-u) = -cylDt u := by
  rw [cylDt_def, cylDt_def, W1p.gradient_neg, map_neg]

@[simp]
theorem cylDt_sub (u v : H1Cylinder Omega T) : cylDt (u - v) = cylDt u - cylDt v := by
  rw [cylDt_def, cylDt_def, cylDt_def, W1p.gradient_sub, map_sub]

@[simp]
theorem cylDt_smul (c : ℝ) (u : H1Cylinder Omega T) : cylDt (c • u) = c • cylDt u := by
  rw [cylDt_def, cylDt_def, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul, map_smul]

theorem cylGradX_apply_ae (u : H1Cylinder Omega T) :
    (cylGradX u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ cylSpacePart (W1p.gradient u p) := by
  rw [cylGradX_def]
  exact (spatialGradProjCLM d).coeFn_compLpL (W1p.gradient u)

theorem cylDt_apply_ae (u : H1Cylinder Omega T) :
    (cylDt u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ cylTimePart (W1p.gradient u p) := by
  rw [cylDt_def]
  exact (temporalDerivProjCLM d).coeFn_compLpL (W1p.gradient u)

/-- A function in $H^1(Q)$ vanishes in $H^1(Q)$ iff its value, spatial gradient, and time
derivative all vanish in $L^2$. -/
theorem eq_zero_of_cylVal_cylGradX_cylDt_eq_zero {u : H1Cylinder Omega T}
    (hval : cylVal u = 0) (hgrad : cylGradX u = 0) (hdt : cylDt u = 0) : u = 0 := by
  apply Subtype.ext
  apply Lp.ext
  have h1 : (W1p.value u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] 0 := by
    rw [← cylVal_def, hval]
    exact Lp.coeFn_zero _ _ _
  have h2 : (W1p.gradient u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] 0 := by
    have hgx : (fun p ↦ cylSpacePart (W1p.gradient u p)) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set _)] 0 := by
      refine (cylGradX_apply_ae u).symm.trans ?_
      rw [hgrad]
      exact Lp.coeFn_zero _ _ _
    have hdt' : (fun p ↦ cylTimePart (W1p.gradient u p)) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set _)] 0 := by
      refine (cylDt_apply_ae u).symm.trans ?_
      rw [hdt]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hgx, hdt'] with p hp1 hp2
    rw [← cylCoord_cylSpacePart_cylTimePart (W1p.gradient u p), hp1, hp2]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [cylCoord]
  have h0 := Lp.coeFn_zero (Sobolev1Jet (EuclideanSpace ℝ (Fin (d + 1)))) 2
    (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  filter_upwards [Sobolev1JetLp.value_apply_ae u.1, Sobolev1JetLp.gradient_apply_ae u.1,
    h1, h2, h0] with p hpv hpg hp1 hp2 hp0
  have hv_coe : Sobolev1JetLp.value u.1 = W1p.value u := (W1p.value_coe u).symm
  have hg_coe : Sobolev1JetLp.gradient u.1 = W1p.gradient u := (W1p.gradient_coe u).symm
  have hp0' : (u.1 : EuclideanSpace ℝ (Fin (d + 1)) →
      Sobolev1Jet (EuclideanSpace ℝ (Fin (d + 1)))) p =
      ((0 : H1Cylinder Omega T).1 : EuclideanSpace ℝ (Fin (d + 1)) →
        Sobolev1Jet (EuclideanSpace ℝ (Fin (d + 1)))) p := by
    rw [show ((0 : H1Cylinder Omega T).1 : EuclideanSpace ℝ (Fin (d + 1)) →
        Sobolev1Jet (EuclideanSpace ℝ (Fin (d + 1)))) p = 0 from hp0]
    refine (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (d + 1)))).injective ?_
    ext1
    · simpa [hv_coe, hp1] using hpv.symm
    · simpa [hg_coe, hp2] using hpg.symm
  exact hp0'

end CylinderCarriers

/-! ### Lateral Dirichlet, Initial, and Terminal Trace Subspaces -/

section AnisotropicSpaces

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Transporting a set integral over $Q = \Omega \times (0, T) \subseteq \mathbb{R}^{d+1}$ to
product Lebesgue measure `(volume.restrict Ω).prod (volume.restrict (Ioo 0 T))` along `cylCoord`. -/
theorem setIntegral_spaceTimeCylinder_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin (d + 1)) → E) :
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))), f p =
      ∫ q, f (cylCoord q.1 q.2)
        ∂parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩
    simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).setIntegral_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding f
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [← hmp, hpre, parabolicCylinderMeasure_def, Measure.prod_restrict]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [cylCoordMeasurableEquiv_apply]

/-- Homogeneous Dirichlet lateral boundary condition $u(\cdot, t) \in H^1_0(\Omega)$ for almost
every $t \in (0, T)$. -/
def HasZeroLateralTrace (u : H1Cylinder Omega T) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    ∃ ψ : H10Spatial Omega,
      (fun x ↦ cylVal u (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.value (ψ : W1p volume Omega 2)) ∧
      (fun x ↦ cylGradX u (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (W1p.gradient (ψ : W1p volume Omega 2))

private lemma slice_ae_of_cyl_ae {E : Type*}
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → E}
    (h : f =ᵐ[volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x ↦ f (cylCoord x t)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ g (cylCoord x t) := by
  have h1 : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2)) =ᵐ[
      parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T]
      fun q ↦ g (cylCoord q.1 q.2) := by
    rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
    refine (ae_restrict_iff' (Omega.isOpen.measurableSet.prod measurableSet_Ioo)).2 ?_
    have hae_cyl : ∀ᵐ p : EuclideanSpace ℝ (Fin (d + 1)),
        p ∈ (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) → f p = g p :=
      (ae_restrict_iff' (spaceTimeCylinder Omega T).isOpen.measurableSet).1 h
    have hcomp :=
      (measurePreserving_cylCoordMeasurableEquiv d).quasiMeasurePreserving.ae hae_cyl
    filter_upwards [hcomp] with q hq hqmem
    rw [← cylCoordMeasurableEquiv_apply]
    refine hq ?_
    simpa [cylCoordMeasurableEquiv_apply] using hqmem
  exact (Measure.ae_ae_eq_curry_of_prod
    ((measurePreserving_swap_parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d)))
      T).quasiMeasurePreserving.ae_eq_comp h1)).mono fun _ ht ↦ ht

theorem hasZeroLateralTrace_zero : HasZeroLateralTrace (0 : H1Cylinder Omega T) := by
  have hv0 : (cylVal (0 : H1Cylinder Omega T) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    rw [cylVal_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hg0 : (cylGradX (0 : H1Cylinder Omega T) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    rw [cylGradX_zero]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _
  filter_upwards [slice_ae_of_cyl_ae hv0, slice_ae_of_cyl_ae hg0] with t hv hg
  refine ⟨0, ?_, ?_⟩
  · refine hv.trans ?_
    rw [ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))).symm
  · refine hg.trans ?_
    rw [ZeroMemClass.coe_zero, ← W1p.gradientL_apply, map_zero]
    exact (Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))).symm

theorem HasZeroLateralTrace.add {u v : H1Cylinder Omega T}
    (hu : HasZeroLateralTrace u) (hv : HasZeroLateralTrace v) :
    HasZeroLateralTrace (u + v) := by
  have hva : (cylVal (u + v) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ cylVal u p + cylVal v p := by
    rw [cylVal_add]
    exact Lp.coeFn_add (cylVal u) (cylVal v)
  have hga : (cylGradX (u + v) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ cylGradX u p + cylGradX v p := by
    rw [cylGradX_add]
    exact Lp.coeFn_add (cylGradX u) (cylGradX v)
  filter_upwards [hu, hv, slice_ae_of_cyl_ae hva, slice_ae_of_cyl_ae hga] with
    t ⟨ψu, hvu, hgu⟩ ⟨ψv, hvv, hgv⟩ hval hgrad
  refine ⟨ψu + ψv, ?_, ?_⟩
  · filter_upwards [hval, hvu, hvv, Lp.coeFn_add (W1p.value (ψu : W1p volume Omega 2))
      (W1p.value (ψv : W1p volume Omega 2))] with x hx1 hx2 hx3 hx4
    have hsum : W1p.value ((ψu + ψv : H10Spatial Omega) : W1p volume Omega 2) =
        W1p.value (ψu : W1p volume Omega 2) + W1p.value (ψv : W1p volume Omega 2) := by
      rw [Submodule.coe_add, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    rw [hx1, hx2, hx3, hsum, hx4, Pi.add_apply]
  · filter_upwards [hgrad, hgu, hgv, Lp.coeFn_add (W1p.gradient (ψu : W1p volume Omega 2))
      (W1p.gradient (ψv : W1p volume Omega 2))] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, Submodule.coe_add, W1p.gradient_add, hx4, Pi.add_apply]

theorem HasZeroLateralTrace.smul (c : ℝ) {u : H1Cylinder Omega T}
    (hu : HasZeroLateralTrace u) : HasZeroLateralTrace (c • u) := by
  have hva : (cylVal (c • u) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c • cylVal u p := by
    rw [cylVal_smul]
    exact Lp.coeFn_smul c (cylVal u)
  have hga : (cylGradX (c • u) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c • cylGradX u p := by
    rw [cylGradX_smul]
    exact Lp.coeFn_smul c (cylGradX u)
  filter_upwards [hu, slice_ae_of_cyl_ae hva, slice_ae_of_cyl_ae hga] with
    t ⟨ψu, hvu, hgu⟩ hval hgrad
  refine ⟨c • ψu, ?_, ?_⟩
  · filter_upwards [hval, hvu,
      Lp.coeFn_smul c (W1p.value (ψu : W1p volume Omega 2))] with x hx1 hx2 hx3
    have hsm : W1p.value ((c • ψu : H10Spatial Omega) : W1p volume Omega 2) =
        c • W1p.value (ψu : W1p volume Omega 2) := by
      rw [Submodule.coe_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [hx1, hx2, hsm, hx3, Pi.smul_apply]
  · filter_upwards [hgrad, hgu,
      Lp.coeFn_smul c (W1p.gradient (ψu : W1p volume Omega 2))] with x hx1 hx2 hx3
    have hsm : W1p.gradient ((c • ψu : H10Spatial Omega) : W1p volume Omega 2) =
        c • W1p.gradient (ψu : W1p volume Omega 2) := by
      rw [Submodule.coe_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    rw [hx1, hx2, hsm, hx3, Pi.smul_apply]

/-- Homogeneous initial condition $u(\cdot, 0) = 0$ in the distributional Bochner sense on
$Q = \Omega \times (0, T)$: testing against $\psi(x) \eta(t)$ with $\eta \in C^1(\mathbb{R})$ and
$\eta(T) = 0$ produces no initial boundary term at $t = 0$. -/
def HasZeroInitTrace (u : H1Cylinder Omega T) : Prop :=
  ∀ (ψ : L2Spatial Omega) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0

/-- Homogeneous terminal condition $w(\cdot, T) = 0$ in the distributional Bochner sense on
$Q = \Omega \times (0, T)$: testing against $\psi(x) \eta(t)$ with $\eta \in C^1(\mathbb{R})$ and
$\eta(0) = 0$ produces no terminal boundary term at $t = T$. -/
def HasZeroTermTrace (w : H1Cylinder Omega T) : Prop :=
  ∀ (ψ : L2Spatial Omega) (η : ℝ → ℝ), ContDiff ℝ 1 η → η 0 = 0 →
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (cylVal w p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt w p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0

private lemma memLp_cylSpacePart (ψ : L2Spatial Omega) :
    MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ (cylSpacePart p)) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hcomp : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ (cylSpacePart p)) =
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1) ∘ (cylCoordMeasurableEquiv d).symm := by
    ext p
    have hsymm : (cylCoordMeasurableEquiv d).symm p = (cylSpacePart p, cylTimePart p) := by
      apply (cylCoordMeasurableEquiv d).injective
      rw [MeasurableEquiv.apply_symm_apply, cylCoordMeasurableEquiv_apply,
        cylCoord_cylSpacePart_cylTimePart]
    simp [hsymm]
  rw [hcomp]
  have hmp_prod : QuasiMeasurePreserving Prod.fst
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [parabolicCylinderMeasure_def]
    exact Measure.quasiMeasurePreserving_fst
  have hae_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1)
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) :=
    (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving hmp_prod
  have hmp_cyl : MeasurePreserving (cylCoordMeasurableEquiv d).symm
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
    have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
      ext ⟨x, t⟩
      simp [cylCoordMeasurableEquiv_apply]
    have h1 := ((measurePreserving_cylCoordMeasurableEquiv d).symm).restrict_preimage_emb
      (cylCoordMeasurableEquiv d).symm.measurableEmbedding
      ((Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T)
    have hpre2 : (cylCoordMeasurableEquiv d).symm ⁻¹'
        ((Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T) =
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      ext p
      simp only [Set.mem_preimage]
      rw [← hpre, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
    rw [hpre2] at h1
    rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
    exact h1
  rw [MemLp]
  · rw [eLpNorm_comp_measurePreserving hae_m hmp_cyl,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
    · simp only [ENNReal.toReal_ofNat]
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (‖ψ q.1‖ₑ) ^ (2 : ℝ)) =
          fun q ↦ (‖ψ q.1‖ₑ) ^ (2 : ℕ) := by
        ext q; norm_cast
      rw [heq, parabolicCylinderMeasure_def, lintegral_prod]
      · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        have hψ_fin : ∫⁻ x, (‖ψ x‖ₑ) ^ (2 : ℕ)
            ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
          have h := Lp.memLp ψ
          rw [MemLp,
            eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top] at h
          · simpa using h
          · exact Lp.aestronglyMeasurable ψ
        rw [lintegral_mul_const'' _ ((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2)]
        exact ENNReal.mul_lt_top hψ_fin ENNReal.ofReal_lt_top
      · exact ((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
    · exact hae_m

theorem integrableOn_cyl_mul_test (f : L2Cylinder Omega T) (ψ : L2Spatial Omega)
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ f p * ζ (cylTimePart p) * ψ (cylSpacePart p))
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume := by
  let μ := volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hf : MemLp (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) 2 μ := Lp.memLp f
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ f p * ψ (cylSpacePart p)) μ :=
    hf.integrable_mul (memLp_cylSpacePart ψ)
  rw [IntegrableOn]
  have heq : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      f p * ζ (cylTimePart p) * ψ (cylSpacePart p)) =
      fun p ↦ ζ (cylTimePart p) * (f p * ψ (cylSpacePart p)) := by ext p; ring
  rw [heq]
  have hbdd : ∀ᵐ p ∂μ,
      ‖ζ (cylTimePart p)‖ ≤ sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T)) := by
    filter_upwards [ae_restrict_mem (spaceTimeCylinder Omega T).isOpen.measurableSet] with p hp
    have hp' := (mem_spaceTimeCylinder_iff Omega T p).1 hp
    have ht : cylTimePart p ∈ Icc (min 0 T) (max 0 T) :=
      ⟨(min_le_left 0 T).trans hp'.2.1.le, hp'.2.2.le.trans (le_max_right 0 T)⟩
    exact le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ ht)
  exact hprod.bdd_mul
    (hζ.comp (temporalDerivProjCLM d).continuous).aestronglyMeasurable hbdd

theorem hasZeroInitTrace_zero : HasZeroInitTrace (0 : H1Cylinder Omega T) := by
  intro ψ η _ _
  have h0 : (0 : L2Cylinder Omega T) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 :=
    Lp.coeFn_zero ℝ 2 _
  have h1 : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (0 : H1Cylinder Omega T) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (0 : H1Cylinder Omega T) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    rw [cylVal_zero, cylDt_zero]
    filter_upwards [h0] with p hp
    rw [show (0 : L2Cylinder Omega T) p = 0 from hp]
    ring
  rw [integral_congr_ae h1, integral_zero]

theorem HasZeroInitTrace.add {u v : H1Cylinder Omega T}
    (hu : HasZeroInitTrace u) (hv : HasZeroInitTrace v) :
    HasZeroInitTrace (u + v) := by
  intro ψ η hη hηT
  have hη1 : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hη0 : Continuous η := hη.continuous
  have hi_u := (integrableOn_cyl_mul_test (cylVal u) ψ (deriv η) hη1).add
    (integrableOn_cyl_mul_test (cylDt u) ψ η hη0)
  have hi_v := (integrableOn_cyl_mul_test (cylVal v) ψ (deriv η) hη1).add
    (integrableOn_cyl_mul_test (cylDt v) ψ η hη0)
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (u + v) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (u + v) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) +
        (cylVal v p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
          cylDt v p * η (cylTimePart p) * ψ (cylSpacePart p)) := by
    rw [cylVal_add, cylDt_add]
    filter_upwards [Lp.coeFn_add (cylVal u) (cylVal v),
      Lp.coeFn_add (cylDt u) (cylDt v)] with p hp1 hp2
    simp only [Pi.add_apply, hp1, hp2]
    ring
  rw [integral_congr_ae hae]
  have hadd := integral_add hi_u hi_v
  simp only [Pi.add_apply] at hadd
  rw [hadd, hu ψ η hη hηT, hv ψ η hη hηT, add_zero]

theorem HasZeroInitTrace.smul (c : ℝ) {u : H1Cylinder Omega T}
    (hu : HasZeroInitTrace u) : HasZeroInitTrace (c • u) := by
  intro ψ η hη hηT
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (c • u) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (c • u) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c * (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) := by
    rw [cylVal_smul, cylDt_smul]
    filter_upwards [Lp.coeFn_smul c (cylVal u),
      Lp.coeFn_smul c (cylDt u)] with p hp1 hp2
    simp only [Pi.smul_apply, smul_eq_mul, hp1, hp2]
    ring
  rw [integral_congr_ae hae, integral_const_mul, hu ψ η hη hηT, mul_zero]

theorem hasZeroTermTrace_zero : HasZeroTermTrace (0 : H1Cylinder Omega T) := by
  intro ψ η _ _
  have h0 : (0 : L2Cylinder Omega T) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 :=
    Lp.coeFn_zero ℝ 2 _
  have h1 : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (0 : H1Cylinder Omega T) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (0 : H1Cylinder Omega T) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    rw [cylVal_zero, cylDt_zero]
    filter_upwards [h0] with p hp
    rw [show (0 : L2Cylinder Omega T) p = 0 from hp]
    ring
  rw [integral_congr_ae h1, integral_zero]

theorem HasZeroTermTrace.add {u v : H1Cylinder Omega T}
    (hu : HasZeroTermTrace u) (hv : HasZeroTermTrace v) :
    HasZeroTermTrace (u + v) := by
  intro ψ η hη hη0
  have hη1 : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hηc : Continuous η := hη.continuous
  have hi_u := (integrableOn_cyl_mul_test (cylVal u) ψ (deriv η) hη1).add
    (integrableOn_cyl_mul_test (cylDt u) ψ η hηc)
  have hi_v := (integrableOn_cyl_mul_test (cylVal v) ψ (deriv η) hη1).add
    (integrableOn_cyl_mul_test (cylDt v) ψ η hηc)
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (u + v) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (u + v) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) +
        (cylVal v p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
          cylDt v p * η (cylTimePart p) * ψ (cylSpacePart p)) := by
    rw [cylVal_add, cylDt_add]
    filter_upwards [Lp.coeFn_add (cylVal u) (cylVal v),
      Lp.coeFn_add (cylDt u) (cylDt v)] with p hp1 hp2
    simp only [Pi.add_apply, hp1, hp2]
    ring
  rw [integral_congr_ae hae]
  have hadd := integral_add hi_u hi_v
  simp only [Pi.add_apply] at hadd
  rw [hadd, hu ψ η hη hη0, hv ψ η hη hη0, add_zero]

theorem HasZeroTermTrace.smul (c : ℝ) {u : H1Cylinder Omega T}
    (hu : HasZeroTermTrace u) : HasZeroTermTrace (c • u) := by
  intro ψ η hη hη0
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (c • u) p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt (c • u) p * η (cylTimePart p) * ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c * (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
        cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) := by
    rw [cylVal_smul, cylDt_smul]
    filter_upwards [Lp.coeFn_smul c (cylVal u),
      Lp.coeFn_smul c (cylDt u)] with p hp1 hp2
    simp only [Pi.smul_apply, smul_eq_mul, hp1, hp2]
    ring
  rw [integral_congr_ae hae, integral_const_mul, hu ψ η hη hη0, mul_zero]

/-- The subspace $H^{1,1}_{0;0,}(Q) = H^1_{0,}(0, T; L^2(\Omega)) \cap L^2(0, T; H^1_0(\Omega))
\subset H^1(Q)$ of functions satisfying homogeneous lateral Dirichlet boundary conditions on
$\partial\Omega \times [0, T]$ and homogeneous initial condition at $t = 0$. -/
def h11InitZeroSubmodule (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Submodule ℝ (H1Cylinder Omega T) where
  carrier := {u | HasZeroLateralTrace u ∧ HasZeroInitTrace u}
  zero_mem' := ⟨hasZeroLateralTrace_zero, hasZeroInitTrace_zero⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' c _ hu := ⟨hu.1.smul c, hu.2.smul c⟩

/-- The subspace $H^{1,1}_{0;,0}(Q) = H^1_{,0}(0, T; L^2(\Omega)) \cap L^2(0, T; H^1_0(\Omega))
\subset H^1(Q)$ of functions satisfying homogeneous lateral Dirichlet boundary conditions on
$\partial\Omega \times [0, T]$ and homogeneous terminal condition at $t = T$. -/
def h11TermZeroSubmodule (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Submodule ℝ (H1Cylinder Omega T) where
  carrier := {w | HasZeroLateralTrace w ∧ HasZeroTermTrace w}
  zero_mem' := ⟨hasZeroLateralTrace_zero, hasZeroTermTrace_zero⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' c _ hu := ⟨hu.1.smul c, hu.2.smul c⟩

@[simp]
theorem hasZeroLateralTrace_iff (u : H1Cylinder Omega T) :
    HasZeroLateralTrace u ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∃ ψ : H10Spatial Omega,
          (fun x ↦ cylVal u (cylCoord x t)) =ᵐ[
            volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
            (W1p.value (ψ : W1p volume Omega 2)) ∧
          (fun x ↦ cylGradX u (cylCoord x t)) =ᵐ[
            volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
            (W1p.gradient (ψ : W1p volume Omega 2)) :=
  Iff.rfl

@[simp]
theorem hasZeroInitTrace_iff (u : H1Cylinder Omega T) :
    HasZeroInitTrace u ↔
      ∀ (ψ : L2Spatial Omega) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
        ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          (cylVal u p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
            cylDt u p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0 :=
  Iff.rfl

@[simp]
theorem hasZeroTermTrace_iff (w : H1Cylinder Omega T) :
    HasZeroTermTrace w ↔
      ∀ (ψ : L2Spatial Omega) (η : ℝ → ℝ), ContDiff ℝ 1 η → η 0 = 0 →
        ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          (cylVal w p * deriv η (cylTimePart p) * ψ (cylSpacePart p) +
            cylDt w p * η (cylTimePart p) * ψ (cylSpacePart p)) = 0 :=
  Iff.rfl

@[simp]
theorem mem_h11InitZeroSubmodule_iff (u : H1Cylinder Omega T) :
    u ∈ h11InitZeroSubmodule Omega T ↔ HasZeroLateralTrace u ∧ HasZeroInitTrace u :=
  Iff.rfl

@[simp]
theorem mem_h11TermZeroSubmodule_iff (w : H1Cylinder Omega T) :
    w ∈ h11TermZeroSubmodule Omega T ↔ HasZeroLateralTrace w ∧ HasZeroTermTrace w :=
  Iff.rfl

end AnisotropicSpaces

end Papers.arxiv_2512_23807

end

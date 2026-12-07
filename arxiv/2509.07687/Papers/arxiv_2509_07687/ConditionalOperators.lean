module

/- Source paper attribution (adapted work):
   Adapted from: Sebastian Schaffer and Lukas Exl, "Physics-informed low-rank neural
   operators with application to parametric elliptic PDEs", arXiv:2509.07687 (v1),
   https://arxiv.org/abs/2509.07687v1. Copyright (c) 2025 Sebastian Schaffer and Lukas Exl;
   "For the purpose of Open Access, the authors have applied a CC BY public copyright
   license to any Author Accepted Manuscript (AAM) version arising from this submission."
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_07687.Architecture
public import Papers.arxiv_2509_07687.EllipticPDE
public import Papers.arxiv_2509_07687.Training

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Conditional Low-Rank Neural Operators and Parametric Elliptic PDE Pipelines

Formalizes the conditional low-rank neural operators for parametric Screened Poisson (`Section 4.3`)
and high-dimensional parametric Darcy flow (`Section 4.4`), the end-to-end 64-mode B-spline Darcy
ellipticity and weak-solvability pipeline, and the end-to-end physics-informed penalty zero-loss
and joint intended-domain non-vacuity theorems from Sebastian Schaffer and Lukas Exl,
*Physics-informed low-rank neural operators with application to parametric elliptic PDEs*
(`arXiv:2509.07687v1`).

## Main declarations

* **Parameter-augmented coordinates & Screened-Poisson PILNO (`Section 4.3`)**: `snocEuclid`,
  `initEuclid`, `contDiff_snocEuclid_uncurry`, `scaleScreening`, `scaleScreening_mem_Icc`,
  `screenedCondKernel`, `screenedCondKernel_symm`, `isSymm_screenedCondKernel_matrix`,
  `posSemidef_screenedCondKernel_matrix`, `encodeScreenedPILNO`, `decodeScreenedPILNO`,
  `evalScreenedPILNO`, `evalScreenedPILNOScalar`, `evalScreenedPILNO_eq_encode_decode`,
  `contDiff_decodeScreenedPILNO_uncurry_tanh`, `contDiff_evalScreenedPILNOScalar_tanh`,
  `screenedPoissonOp_evalScreenedPILNOScalar`, `screenedPoissonPILNOArch`,
  `screenedPoissonPILNO_symmParamCount_eq`, `screenedPoissonPILNOArch_spec`.
* **Pointwise-coefficient Darcy low-rank kernel & PILNO (`Section 4.4`)**: `darcyCondKernel`,
  `darcyCondKernel_self_symm`, `exists_nonsymm_darcyCondKernel_affine`,
  `exists_darcyCondKernel_ne_symm`, `encodeDarcyPILNO`, `decodeDarcyPILNO`, `evalDarcyPILNO`,
  `evalDarcyPILNOScalar`, `evalDarcyPILNO_eq_encode_decode`, `contDiff_evalDarcyPILNOScalar_tanh`,
  `contDiff_evalDarcyPILNOScalar_darcyAffineConductivity`, `darcyOp_evalDarcyPILNOScalar`,
  `darcyPILNOArch`, `darcyPILNO_asymParamCount_eq`, `darcyPILNOArch_spec`.
* **64-mode B-spline parametric Darcy solvability pipeline (`Section 4.4`)**: `DarcyBSplineIdx`,
  `card_darcyBSplineIdx`, `darcyBSplineConductivity`, `darcyBSplineSource`,
  `closedBox_half_eq_closedUnitBox2D`, `memLp_darcyBSplineSource`,
  `darcyBSplineConductivity_mem_Icc`, `uniformlyEllipticOn_darcyBSplineConductivity`,
  `darcyBSplineSolutionOp`, `existsUnique_weakDarcy_bspline_Icc`,
  `darcyBSplineConductivity_mem_Ioo_darcy`, `exists_uniformlyEllipticOn_darcyBSplineConductivity`,
  `existsUnique_weakDarcy_bspline`, `darcySampleBeta`, `darcyBSplineConductivity_darcySampleBeta`,
  and the exterior equidistant ghost-knot counterparts `darcyGhostBSplineConductivity`,
  `darcyGhostBSplineSource`, `existsUnique_weakDarcy_ghostBSpline`,
  `darcyGhostBSplineConductivity_darcySampleBeta`, `darcyGhostBSpline_pipeline_spec`.
* **Parametric penalty zero-loss & joint non-vacuity (`Sections 3–4`)**: `paramBatchPDELoss`,
  `paramBatchPILoss`, `paramBatchPDELoss_sinScreenedPoissonSol`,
  `batchBoundaryLoss_sinScreenedPoissonSol`, `paramBatchPILoss_sinScreenedPoissonSol`,
  `isMinOn_paramBatchPILoss_sinScreenedPoissonSol`, `poissonTestBatch_zero_loss`,
  `screenedPoissonTestBatch_zero_loss`, `pilno_paper_joint_nonvacuity`.

## Source correspondence
From `main_arxiv.tex` (`arXiv:2509.07687v1`):
* **Section 4.3 (`lines 393–414`)**: `scaleScreening`, `screenedCondKernel`,
  `encodeScreenedPILNO`–`screenedPoissonPILNOArch_spec`, `screenedPoissonTestBatch_zero_loss`.
* **Section 4.4 (`lines 416–454`)**: `darcyCondKernel`–`darcyPILNOArch_spec`,
  `DarcyBSplineIdx`–`darcyGhostBSpline_pipeline_spec`.
* **Sections 3.1–3.3 & 4.1–4.4 (lines 242–454)**: `paramBatchPDELoss`–`poissonTestBatch_zero_loss`,
  `pilno_paper_joint_nonvacuity`.

## Formalization notes
* **Section 4.3 (`line 402`)**: Augmenting `x ∈ ℝ²` with `s / 30` gives symmetric kernel subnetwork
  dimensions `[3, 50, 50, 50, 200]` (`15500` parameters per layer vs. `15450` in Section 4.2) and
  `147971` total symmetric parameters (`screenedPoissonPILNO_symmParamCount_eq`).
* **Section 4.4 (`lines 433–437`)**: Unshared factors `ψ_t, φ_t` on `(x, c(x)) ∈ ℝ³` give `256471`
  total asymmetric parameters (`darcyPILNO_asymParamCount_eq`). On finite `DarcyBSplineIdx`,
  `β_i ∈ (1 / 5, 1)` automatically yields strict uniform ellipticity bounds
  `1 / 5 < min_i β_i ≤ max_i β_i < 1` (`existsUnique_weakDarcy_bspline` and
  `existsUnique_weakDarcy_ghostBSpline`).
-/

public section
namespace Papers.arxiv_2509_07687
open NeuralNetwork
open scoped ContDiff Matrix Topology

/-! ### 1. Parameter-Augmented Euclidean Embedding and Conditional Screened-Poisson PILNO -/
section AugmentedEuclidean
variable {d : ℕ}
/-- Parameter-augmented Euclidean embedding `(x, p) ↦ (x₁, ..., x_d, p) ∈ ℝ^{d+1}`. -/
def snocEuclid (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp x) p)
lemma snocEuclid_def (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    snocEuclid x p = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp x) p)  := by rfl
@[simp, grind =] lemma snocEuclid_castSucc (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) (i : Fin d) :
    snocEuclid x p i.castSucc = x i := Fin.snoc_castSucc (α := fun _ ↦ ℝ) p (WithLp.ofLp x) i
@[simp, grind =] lemma snocEuclid_last (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    snocEuclid x p (Fin.last d) = p := Fin.snoc_last (α := fun _ ↦ ℝ) p (WithLp.ofLp x)
/-- Spatial projection `ℝ^{d+1} → ℝ^d` dropping the final parameter coordinate (`Fin.init`). -/
def initEuclid (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init (WithLp.ofLp z))
lemma initEuclid_def (z : EuclideanSpace ℝ (Fin (d + 1))) :
    initEuclid z = WithLp.toLp 2 (Fin.init (WithLp.ofLp z))  := by rfl
@[simp, grind =] lemma initEuclid_apply (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    initEuclid z i = z i.castSucc  := by rfl
@[simp, grind =] theorem initEuclid_snocEuclid (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    initEuclid (snocEuclid x p) = x := by ext i; simp
@[simp, grind =] theorem snocEuclid_initEuclid_last (z : EuclideanSpace ℝ (Fin (d + 1))) :
    snocEuclid (initEuclid z) (z (Fin.last d)) = z := by
  ext j; refine j.lastCases ?_ fun i ↦ ?_ <;> simp
/-- Euclidean norm-squared decomposition `‖snocEuclid x p‖² = ‖x‖² + p²`. -/
theorem norm_sq_snocEuclid (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    ‖snocEuclid x p‖ ^ 2 = ‖x‖ ^ 2 + p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]
/-- Joint `C^k` smoothness (including `k = ⊤`) of `(x, p) ↦ snocEuclid x p` on `ℝ^d × ℝ`. -/
theorem contDiff_snocEuclid_uncurry {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun xp : EuclideanSpace ℝ (Fin d) × ℝ ↦ snocEuclid xp.1 xp.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j ↦ ?_)
  refine j.lastCases ?_ fun i ↦ ?_
  · have hlast : (fun xp : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp xp.1) xp.2 (Fin.last d)) = Prod.snd :=
      funext fun xp ↦ Fin.snoc_last (α := fun _ ↦ ℝ) xp.2 (WithLp.ofLp xp.1)
    rw [hlast]; exact contDiff_snd
  · have hcast : (fun xp : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp xp.1) xp.2 i.castSucc) = fun xp ↦ xp.1.ofLp i :=
      funext fun xp ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) xp.2 (WithLp.ofLp xp.1) i
    rw [hcast]; exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
/-- Composition rule for `ContDiff` maps into `snocEuclid`. -/
theorem contDiff_snocEuclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : WithTop ℕ∞}
    {g : E → EuclideanSpace ℝ (Fin d)} {h : E → ℝ} (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) :
    ContDiff ℝ k (fun z ↦ snocEuclid (g z) (h z)) :=
  contDiff_snocEuclid_uncurry.comp (hg.prodMk hh)
end AugmentedEuclidean

section ScreenedPoissonPILNO
variable {d d_in d_out S R T N : ℕ}
/-- Normalized screening coordinate `s ↦ s / 30` (`Section 4.3`, line 402). -/
noncomputable def scaleScreening (s : ℝ) : ℝ := s / 30
lemma scaleScreening_def (s : ℝ) : scaleScreening s = s / 30  := by rfl
@[simp, grind =] theorem scaleScreening_zero : scaleScreening 0 = 0 := by
  rw [scaleScreening_def]; norm_num
@[simp, grind =] theorem scaleScreening_fifteen : scaleScreening 15 = 1 / 2 := by
  rw [scaleScreening_def]; norm_num
@[simp, grind =] theorem scaleScreening_thirty : scaleScreening 30 = 1 := by
  rw [scaleScreening_def]; norm_num
/-- Exact interval characterization `scaleScreening s ∈ [0, 1] ↔ s ∈ [0, 30]`. -/
theorem scaleScreening_mem_Icc_iff {s : ℝ} :
    scaleScreening s ∈ Set.Icc (0 : ℝ) 1 ↔ s ∈ Set.Icc (0 : ℝ) 30 := by
  rw [scaleScreening_def, Set.mem_Icc, Set.mem_Icc]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
/-- Every screening parameter `s ∈ [0, 30]` maps into `[0, 1]` under `scaleScreening`. -/
theorem scaleScreening_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 30) :
    scaleScreening s ∈ Set.Icc (0 : ℝ) 1 := scaleScreening_mem_Icc_iff.mpr hs
/-- Smoothness (`ContDiff ℝ k`) of `scaleScreening`. -/
theorem contDiff_scaleScreening {k : WithTop ℕ∞} : ContDiff ℝ k scaleScreening := by
  rw [funext scaleScreening_def]; exact contDiff_id.div_const 30

/-- Conditional symmetric low-rank kernel `k(x, y, s) = φ(x, s / 30)ᵀ φ(y, s / 30)`
(`Section 4.3`, line 402). -/
noncomputable def screenedCondKernel (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ) (s : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  symmLowRankKernel (fun z ↦ φ (snocEuclid z (scaleScreening s))) x y
lemma screenedCondKernel_def (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ) (s : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : screenedCondKernel φ s x y =
      symmLowRankKernel (fun z ↦ φ (snocEuclid z (scaleScreening s))) x y  := by rfl
@[simp, grind =] lemma screenedCondKernel_apply (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (s : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : screenedCondKernel φ s x y =
      dotProduct (φ (snocEuclid x (scaleScreening s))) (φ (snocEuclid y (scaleScreening s))) := by
  rw [screenedCondKernel_def, symmLowRankKernel_apply]
/-- Spatial symmetry of `screenedCondKernel φ s` for every screening parameter `s : ℝ`. -/
theorem screenedCondKernel_symm (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ) (s : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : screenedCondKernel φ s x y = screenedCondKernel φ s y x := by
  rw [screenedCondKernel_def, screenedCondKernel_def, symmLowRankKernel_symm]
/-- Symmetry of the `screenedCondKernel φ s` Gram matrix on any point cloud `X : Fin N → ℝ^d`. -/
theorem isSymm_screenedCondKernel_matrix (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ) (s : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ screenedCondKernel φ s (X i) (X j)).IsSymm :=
  isSymm_symmLowRankKernel_matrix (fun z ↦ φ (snocEuclid z (scaleScreening s))) X
/-- Positive semidefiniteness of the `screenedCondKernel φ s` Gram matrix on `X : Fin N → ℝ^d`. -/
theorem posSemidef_screenedCondKernel_matrix (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ screenedCondKernel φ s (X i) (X j)).PosSemidef :=
  posSemidef_symmLowRankKernel_matrix (fun z ↦ φ (snocEuclid z (scaleScreening s))) X

/-- Conditional Screened-Poisson PILNO encoder on `i ↦ (X_i, s / 30)` (`Section 4.3`). -/
noncomputable def encodeScreenedPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) : Matrix (Fin R) (Fin S) ℝ :=
  encodePILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (scaleScreening s))
    (fun z ↦ f (initEuclid z))
lemma encodeScreenedPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) : encodeScreenedPILNO arch σ ε volΩ s X f =
      encodePILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (scaleScreening s))
        (fun z ↦ f (initEuclid z))  := by rfl
/-- Conditional Screened-Poisson PILNO decoder evaluating `arch` at `(y, s / 30)`. -/
noncomputable def decodeScreenedPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (s : ℝ) (Z : Matrix (Fin R) (Fin S) ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  decodePointPILNO arch σ Z (snocEuclid y (scaleScreening s))
lemma decodeScreenedPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ) (s : ℝ)
    (Z : Matrix (Fin R) (Fin S) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    decodeScreenedPILNO arch σ s Z y =
      decodePointPILNO arch σ Z (snocEuclid y (scaleScreening s))  := by rfl
/-- End-to-end conditional Screened-Poisson PILNO operator at target point `y ∈ ℝ^d`. -/
noncomputable def evalScreenedPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  evalPILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (scaleScreening s))
    (fun z ↦ f (initEuclid z)) (snocEuclid y (scaleScreening s))
lemma evalScreenedPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ s : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : evalScreenedPILNO arch σ ε volΩ s X f y =
      evalPILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (scaleScreening s))
        (fun z ↦ f (initEuclid z)) (snocEuclid y (scaleScreening s))  := by rfl
/-- Scalar-output conditional Screened-Poisson PILNO prediction (`d_out = 1`). -/
noncomputable def evalScreenedPILNOScalar (arch : PILNOArch (d + 1) d_in 1 S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalScreenedPILNO arch σ ε volΩ s X f y 0
lemma evalScreenedPILNOScalar_def (arch : PILNOArch (d + 1) d_in 1 S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalScreenedPILNOScalar arch σ ε volΩ s X f y =
      evalScreenedPILNO arch σ ε volΩ s X f y 0 := by rfl
/-- Encoder–decoder factorization of the conditional Screened-Poisson PILNO operator. -/
theorem evalScreenedPILNO_eq_encode_decode (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalScreenedPILNO arch σ ε volΩ s X f y =
      decodeScreenedPILNO arch σ s (encodeScreenedPILNO arch σ ε volΩ s X f) y := by
  rw [evalScreenedPILNO_def arch, decodeScreenedPILNO_def arch, encodeScreenedPILNO_def arch,
    evalPILNO_eq_encode_decode]
@[simp, grind =] theorem evalScreenedPILNOScalar_apply (arch : PILNOArch (d + 1) d_in 1 S R T)
    (σ : ℝ → ℝ) (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalScreenedPILNOScalar arch σ ε volΩ s X f y =
      decodeScreenedPILNO arch σ s (encodeScreenedPILNO arch σ ε volΩ s X f) y 0 := by
  rw [evalScreenedPILNOScalar_def, evalScreenedPILNO_eq_encode_decode]
/-- Joint `C^∞` smoothness in `(y, s)` of `(y, s) ↦ decodeScreenedPILNO arch Real.tanh s Z y`. -/
theorem contDiff_decodeScreenedPILNO_uncurry_tanh (arch : PILNOArch (d + 1) d_in d_out S R T)
    (Z : Matrix (Fin R) (Fin S) ℝ) : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ decodeScreenedPILNO arch Real.tanh p.2 Z p.1) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      decodeScreenedPILNO arch Real.tanh p.2 Z p.1) =
      fun p ↦ decodePointPILNO arch Real.tanh Z (snocEuclid p.1 (scaleScreening p.2)) :=
    funext fun p ↦ decodeScreenedPILNO_def arch Real.tanh p.2 Z p.1
  rw [heq]; exact (contDiff_decodePointPILNO_tanh arch Z).comp
    (contDiff_snocEuclid contDiff_fst (contDiff_scaleScreening.comp contDiff_snd))
/-- Spatial `C^∞` smoothness in `y` of `evalScreenedPILNO` with `Real.tanh` activation. -/
theorem contDiff_evalScreenedPILNO_tanh (arch : PILNOArch (d + 1) d_in d_out S R T) (ε volΩ s : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ evalScreenedPILNO arch Real.tanh ε volΩ s X f y) := by
  rw [funext (evalScreenedPILNO_eq_encode_decode arch Real.tanh ε volΩ s X f)]
  exact (contDiff_decodeScreenedPILNO_uncurry_tanh arch _).comp (contDiff_id.prodMk contDiff_const)
/-- Spatial `C^∞` smoothness in `y` of `evalScreenedPILNOScalar` with `Real.tanh` activation. -/
theorem contDiff_evalScreenedPILNOScalar_tanh (arch : PILNOArch (d + 1) d_in 1 S R T)
    (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ evalScreenedPILNOScalar arch Real.tanh ε volΩ s X f y) := by
  rw [funext (evalScreenedPILNOScalar_def arch Real.tanh ε volΩ s X f)]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (contDiff_evalScreenedPILNO_tanh arch ε volΩ s X f)
/-- Target-point differential-operator decoupling for `screenedPoissonOp s`. -/
theorem screenedPoissonOp_evalScreenedPILNOScalar (arch : PILNOArch (d + 1) d_in 1 S R T)
    (σ : ℝ → ℝ) (ε volΩ s : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    screenedPoissonOp s (evalScreenedPILNOScalar arch σ ε volΩ s X f) y =
      screenedPoissonOp s
        (fun z ↦ decodeScreenedPILNO arch σ s (encodeScreenedPILNO arch σ ε volΩ s X f) z 0) y := by
  rw [funext (evalScreenedPILNOScalar_apply arch σ ε volΩ s X f)]

private lemma chain_paramCount_eq_of_dims {m n : ℕ} {c₁ c₂ : ANNChain m n}
    (h : c₁.dims = c₂.dims) : c₁.paramCount = c₂.paramCount :=
  ANN.paramCount_eq_of_dims_eq (Φ₁ := ⟨m, n, c₁⟩) (Φ₂ := ⟨m, n, c₂⟩) h
/-- Concrete symmetric-kernel PILNO architecture for Section 4.3 Screened Poisson
(`d + 1 = 3`, `S = 50`, `R = 200`, `T = 7`, `φ_t` dimensions `[3, 50, 50, 50, 200]`). -/
def screenedPoissonPILNOArch : PILNOArch 3 1 1 50 200 7 :=
  PILNOArch.ofSymmetric
    (ANNChain.cons ⟨0, 0⟩ (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)))
    (fun _ ↦ unitLayerNorm 50)
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))
    (fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 3 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
        (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))))
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 10) (ANNChain.single ⟨0, 0⟩)))
/-- Every `arch : PILNOArch 3 1 1 50 200 7` matching the Section 4.3 subnetwork dimension tuples
has exact symmetric trainable parameter count `147971` (`5200 + 6 * 5200 + 7 * 15500 + 3071`). -/
theorem screenedPoissonPILNO_symmParamCount_eq (arch : PILNOArch 3 1 1 50 200 7)
    (hemb : arch.embedChain.dims = [1, 50, 50, 50])
    (hlat : ∀ t, (arch.latentChain t).dims = [50, 50, 50])
    (hphi : ∀ t, (arch.phiChain t).dims = [3, 50, 50, 50, 200])
    (hdec : arch.decoderChain.dims = [50, 50, 10, 1]) : arch.symmParamCount = 147971 := by
  have hemb_c := chain_paramCount_eq_of_dims (c₂ := screenedPoissonPILNOArch.embedChain) hemb
  have hlat_c := fun t ↦
    chain_paramCount_eq_of_dims (c₂ := screenedPoissonPILNOArch.latentChain t) (hlat t)
  have hphi_c := fun t ↦
    chain_paramCount_eq_of_dims (c₂ := screenedPoissonPILNOArch.phiChain t) (hphi t)
  have hdec_c := chain_paramCount_eq_of_dims (c₂ := screenedPoissonPILNOArch.decoderChain) hdec
  simp only [PILNOArch.symmParamCount_def, hemb_c, hlat_c, hphi_c, hdec_c,
    layerNormParamCount_eq]; rfl
/-- Architectural specification and exact parameter count (`147971`) of
`screenedPoissonPILNOArch`. -/
theorem screenedPoissonPILNOArch_spec :
    screenedPoissonPILNOArch.embedChain.HasPosDims ∧
      (∀ t, (screenedPoissonPILNOArch.latentChain t).HasPosDims) ∧
      (∀ t, (screenedPoissonPILNOArch.phiChain t).HasPosDims) ∧
      screenedPoissonPILNOArch.decoderChain.HasPosDims ∧
      screenedPoissonPILNOArch.psiChain = screenedPoissonPILNOArch.phiChain ∧
      screenedPoissonPILNOArch.symmParamCount = 147971 := by
  have hpos {m n : ℕ} {c : ANNChain m n} {l : List ℕ}
      (hl : c.dims = l) (hp : ∀ w ∈ l, 0 < w) : c.HasPosDims := by
    rw [ANNChain.hasPosDims_def, hl]; exact hp
  refine ⟨hpos (l := [1, 50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos (l := [50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos (l := [3, 50, 50, 50, 200]) rfl (by decide),
    hpos (l := [50, 50, 10, 1]) rfl (by decide), rfl,
    screenedPoissonPILNO_symmParamCount_eq screenedPoissonPILNOArch rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl⟩
end ScreenedPoissonPILNO

/-! ### 2. Pointwise-Coefficient Parametric Darcy-Flow Low-Rank Kernel and PILNO -/

section DarcyPILNO
variable {d d_in d_out S R T N : ℕ}
/-- Pointwise-coefficient conditional low-rank kernel `k(x, y, c) = ψ(x, c(x))ᵀ φ(y, c(y))`
(`Section 4.4`, line 433). -/
def darcyCondKernel (ψ φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lowRankKernel (fun z ↦ ψ (snocEuclid z (c z))) (fun z ↦ φ (snocEuclid z (c z))) x y
lemma darcyCondKernel_def (ψ φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    darcyCondKernel ψ φ c x y =
      lowRankKernel (fun z ↦ ψ (snocEuclid z (c z))) (fun z ↦ φ (snocEuclid z (c z))) x y  := by rfl
@[simp, grind =] lemma darcyCondKernel_apply (ψ φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    darcyCondKernel ψ φ c x y = dotProduct (ψ (snocEuclid x (c x))) (φ (snocEuclid y (c y))) := by
  rw [darcyCondKernel_def, lowRankKernel_apply]
/-- Sharing kernel factors (`ψ = φ`) forces `darcyCondKernel φ φ c` to be spatially symmetric. -/
theorem darcyCondKernel_self_symm (φ : EuclideanSpace ℝ (Fin (d + 1)) → Fin R → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    darcyCondKernel φ φ c x y = darcyCondKernel φ φ c y x := by
  rw [darcyCondKernel_def, darcyCondKernel_def, ← symmLowRankKernel_def, ← symmLowRankKernel_def,
    symmLowRankKernel_symm]
/-- Explicit non-symmetry witness on `darcyAffineConductivity` inside `closedUnitBox2D`. -/
theorem exists_nonsymm_darcyCondKernel_affine :
    ∃ ψ φ : EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ,
      ∃ x ∈ closedUnitBox2D, ∃ y ∈ closedUnitBox2D,
        darcyCondKernel ψ φ darcyAffineConductivity x y ≠
          darcyCondKernel ψ φ darcyAffineConductivity y x := by
  refine ⟨fun z _ ↦ z (0 : Fin 2).castSucc, fun z _ ↦ z (Fin.last 2),
    !₂[(0 : ℝ), 0], ?_, !₂[(1 / 4 : ℝ), 0], ?_, ?_⟩
  · rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
  · rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
  · simp only [darcyCondKernel_apply, dotProduct, Fin.sum_univ_one, snocEuclid_castSucc,
      snocEuclid_last, darcyAffineConductivity_apply, Matrix.cons_val_zero]; norm_num
/-- Strict expressivity separation for Darcy flow (`Section 4.4`, line 435): there exist rank-1
factors `ψ, φ` whose `darcyCondKernel` on `darcyAffineConductivity` is asymmetric on
`closedUnitBox2D` and therefore distinct from every shared-factor `darcyCondKernel φ' φ' c'`. -/
theorem exists_darcyCondKernel_ne_symm :
    ∃ ψ φ : EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ,
      (∃ x ∈ closedUnitBox2D, ∃ y ∈ closedUnitBox2D,
        darcyCondKernel ψ φ darcyAffineConductivity x y ≠
          darcyCondKernel ψ φ darcyAffineConductivity y x) ∧
      ∀ (R' : ℕ) (φ' : EuclideanSpace ℝ (Fin 3) → Fin R' → ℝ)
        (c' : EuclideanSpace ℝ (Fin 2) → ℝ),
        darcyCondKernel ψ φ darcyAffineConductivity ≠ darcyCondKernel φ' φ' c' := by
  obtain ⟨ψ, φ, x, hx, y, hy, hne⟩ := exists_nonsymm_darcyCondKernel_affine
  refine ⟨ψ, φ, ⟨x, hx, y, hy, hne⟩, fun R' φ' c' heq ↦ hne ?_⟩
  rw [congrFun (congrFun heq x) y, congrFun (congrFun heq y) x, darcyCondKernel_self_symm]

/-- Conditional Darcy PILNO encoder on `i ↦ (X_i, c(X_i))` (`Section 4.4`, lines 431–435). -/
noncomputable def encodeDarcyPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) : Matrix (Fin R) (Fin S) ℝ :=
  encodePILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (c (X i))) (fun z ↦ f (initEuclid z))
lemma encodeDarcyPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) : encodeDarcyPILNO arch σ ε volΩ c X f =
      encodePILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (c (X i)))
        (fun z ↦ f (initEuclid z))  := by rfl
/-- Conditional Darcy PILNO decoder evaluating `arch` at `(y, c(y))`. -/
def decodeDarcyPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (Z : Matrix (Fin R) (Fin S) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ := decodePointPILNO arch σ Z (snocEuclid y (c y))
lemma decodeDarcyPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (Z : Matrix (Fin R) (Fin S) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    decodeDarcyPILNO arch σ c Z y = decodePointPILNO arch σ Z (snocEuclid y (c y))  := by rfl
/-- End-to-end conditional Darcy PILNO operator at target point `y ∈ ℝ^d`. -/
noncomputable def evalDarcyPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d_out → ℝ :=
  evalPILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (c (X i)))
    (fun z ↦ f (initEuclid z)) (snocEuclid y (c y))
lemma evalDarcyPILNO_def (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalDarcyPILNO arch σ ε volΩ c X f y =
      evalPILNO arch σ ε volΩ (fun i ↦ snocEuclid (X i) (c (X i)))
        (fun z ↦ f (initEuclid z)) (snocEuclid y (c y)) := by rfl
/-- Scalar-output conditional Darcy PILNO prediction (`d_out = 1`). -/
noncomputable def evalDarcyPILNOScalar (arch : PILNOArch (d + 1) d_in 1 S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalDarcyPILNO arch σ ε volΩ c X f y 0
lemma evalDarcyPILNOScalar_def (arch : PILNOArch (d + 1) d_in 1 S R T) (σ : ℝ → ℝ) (ε volΩ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalDarcyPILNOScalar arch σ ε volΩ c X f y = evalDarcyPILNO arch σ ε volΩ c X f y 0  := by rfl
/-- Encoder–decoder factorization of the conditional Darcy PILNO operator. -/
theorem evalDarcyPILNO_eq_encode_decode (arch : PILNOArch (d + 1) d_in d_out S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    evalDarcyPILNO arch σ ε volΩ c X f y =
      decodeDarcyPILNO arch σ c (encodeDarcyPILNO arch σ ε volΩ c X f) y := by
  rw [evalDarcyPILNO_def arch, decodeDarcyPILNO_def arch, encodeDarcyPILNO_def arch,
    evalPILNO_eq_encode_decode]
@[simp, grind =] theorem evalDarcyPILNOScalar_apply (arch : PILNOArch (d + 1) d_in 1 S R T)
    (σ : ℝ → ℝ) (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : evalDarcyPILNOScalar arch σ ε volΩ c X f y =
      decodeDarcyPILNO arch σ c (encodeDarcyPILNO arch σ ε volΩ c X f) y 0 := by
  rw [evalDarcyPILNOScalar_def, evalDarcyPILNO_eq_encode_decode]
/-- Whenever `c` and `σ` are `C^k` smooth, `decodeDarcyPILNO arch σ c Z` is `C^k` smooth in `y`. -/
theorem contDiff_decodeDarcyPILNO (arch : PILNOArch (d + 1) d_in d_out S R T) {k : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ContDiff ℝ k c)
    (Z : Matrix (Fin R) (Fin S) ℝ) : ContDiff ℝ k (fun y ↦ decodeDarcyPILNO arch σ c Z y) := by
  rw [funext (decodeDarcyPILNO_def arch σ c Z)]
  exact (contDiff_decodePointPILNO arch hσ Z).comp (contDiff_snocEuclid contDiff_id hc)
/-- Whenever `c` is `C^∞` smooth, `y ↦ evalDarcyPILNOScalar arch Real.tanh ε volΩ c X f y` is
`C^∞` smooth. -/
theorem contDiff_evalDarcyPILNOScalar_tanh (arch : PILNOArch (d + 1) d_in 1 S R T) (ε volΩ : ℝ)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ContDiff ℝ ⊤ c)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ evalDarcyPILNOScalar arch Real.tanh ε volΩ c X f y) := by
  rw [funext (evalDarcyPILNOScalar_apply arch Real.tanh ε volΩ c X f)]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (contDiff_decodeDarcyPILNO arch contDiff_tanh hc _)
/-- Smoothness (`C^∞`) of `evalDarcyPILNOScalar` on `darcyAffineConductivity`. -/
theorem contDiff_evalDarcyPILNOScalar_darcyAffineConductivity (arch : PILNOArch 3 d_in 1 S R T)
    (ε volΩ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → Fin d_in → ℝ) : ContDiff ℝ ⊤
      (fun y ↦ evalDarcyPILNOScalar arch Real.tanh ε volΩ darcyAffineConductivity X f y) :=
  contDiff_evalDarcyPILNOScalar_tanh arch ε volΩ contDiff_darcyAffineConductivity X f
/-- Target-point differential-operator decoupling for `darcyOp c` on `evalDarcyPILNOScalar`. -/
theorem darcyOp_evalDarcyPILNOScalar (arch : PILNOArch (d + 1) d_in 1 S R T) (σ : ℝ → ℝ)
    (ε volΩ : ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → Fin d_in → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    darcyOp c (evalDarcyPILNOScalar arch σ ε volΩ c X f) y =
      darcyOp c
        (fun z ↦ decodeDarcyPILNO arch σ c (encodeDarcyPILNO arch σ ε volΩ c X f) z 0) y := by
  rw [funext (evalDarcyPILNOScalar_apply arch σ ε volΩ c X f)]

/-- Concrete asymmetric-kernel PILNO architecture for Section 4.4 Darcy flow
(`d + 1 = 3`, `S = 50`, `R = 200`, `T = 7`, unshared `ψ_t ≠ φ_t`, lines 435–437). -/
def darcyPILNOArch : PILNOArch 3 1 1 50 200 7 where
  embedChain :=
    ANNChain.cons ⟨0, 0⟩ (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩))
  latentLN := fun _ ↦ unitLayerNorm 50
  latentChain := fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)
  psiChain := fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 3 50)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, fun _ ↦ 1⟩)))
  phiChain := fun _ ↦ ANNChain.cons (⟨0, 0⟩ : AffineLayer 3 50)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50) (ANNChain.single ⟨0, 0⟩)))
  decoderChain := ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 50)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 50 10) (ANNChain.single ⟨0, 0⟩))
/-- Every `arch : PILNOArch 3 1 1 50 200 7` matching the Section 4.4 subnetwork dimension tuples
has exact asymmetric trainable parameter count `256471`. -/
theorem darcyPILNO_asymParamCount_eq (arch : PILNOArch 3 1 1 50 200 7)
    (hemb : arch.embedChain.dims = [1, 50, 50, 50])
    (hlat : ∀ t, (arch.latentChain t).dims = [50, 50, 50])
    (hpsi : ∀ t, (arch.psiChain t).dims = [3, 50, 50, 50, 200])
    (hphi : ∀ t, (arch.phiChain t).dims = [3, 50, 50, 50, 200])
    (hdec : arch.decoderChain.dims = [50, 50, 10, 1]) : arch.asymParamCount = 256471 := by
  have hemb_c := chain_paramCount_eq_of_dims (c₂ := darcyPILNOArch.embedChain) hemb
  have hlat_c := fun t ↦
    chain_paramCount_eq_of_dims (c₂ := darcyPILNOArch.latentChain t) (hlat t)
  have hpsi_c := fun t ↦ chain_paramCount_eq_of_dims (c₂ := darcyPILNOArch.psiChain t) (hpsi t)
  have hphi_c := fun t ↦ chain_paramCount_eq_of_dims (c₂ := darcyPILNOArch.phiChain t) (hphi t)
  have hdec_c := chain_paramCount_eq_of_dims (c₂ := darcyPILNOArch.decoderChain) hdec
  simp only [PILNOArch.asymParamCount_def, hemb_c, hlat_c, hpsi_c, hphi_c, hdec_c,
    layerNormParamCount_eq]; rfl
/-- Architectural specification of `darcyPILNOArch`: positive dimensions, unshared kernel factors
`ψ_t ≠ φ_t` at every layer `t : Fin 7`, and exact parameter count `256471`. -/
theorem darcyPILNOArch_spec :
    darcyPILNOArch.embedChain.HasPosDims ∧
      (∀ t, (darcyPILNOArch.latentChain t).HasPosDims) ∧
      (∀ t, (darcyPILNOArch.psiChain t).HasPosDims) ∧
      (∀ t, (darcyPILNOArch.phiChain t).HasPosDims) ∧
      darcyPILNOArch.decoderChain.HasPosDims ∧
      (∀ t, darcyPILNOArch.psiChain t ≠ darcyPILNOArch.phiChain t) ∧
      darcyPILNOArch.asymParamCount = 256471 := by
  have hpos {m n : ℕ} {c : ANNChain m n} {l : List ℕ}
      (hl : c.dims = l) (hp : ∀ w ∈ l, 0 < w) : c.HasPosDims := by
    rw [ANNChain.hasPosDims_def, hl]; exact hp
  refine ⟨hpos (l := [1, 50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos (l := [50, 50, 50]) rfl (by decide),
    fun _ ↦ hpos (l := [3, 50, 50, 50, 200]) rfl (by decide),
    fun _ ↦ hpos (l := [3, 50, 50, 50, 200]) rfl (by decide),
    hpos (l := [50, 50, 10, 1]) rfl (by decide), fun t heq ↦ ?_,
    darcyPILNO_asymParamCount_eq darcyPILNOArch rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl⟩
  have hval := congrFun (congrArg (fun c ↦ c.realize Real.tanh 0) heq) (0 : Fin 200)
  simp [darcyPILNOArch] at hval
end DarcyPILNO

/-! ### 3. End-to-End 64-Mode B-Spline Parametric Darcy Solvability Pipeline -/

section DarcyBSplinePipeline
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
/-- Index type `(Fin 2 → Fin (5 + 3))` of the Section 4.4 64-mode tensor-product B-spline basis. -/
abbrev DarcyBSplineIdx : Type := ∀ _ : Fin 2, Fin (5 + 3)
/-- The Section 4.4 Darcy B-spline index type `DarcyBSplineIdx` has cardinality `64`. -/
theorem card_darcyBSplineIdx : Fintype.card DarcyBSplineIdx = 64 :=
  section4_darcy_bspline_basis_card
/-- Section 4.4 64-mode B-spline Darcy diffusion coefficient `c(x)` on `[-1/2, 1/2]²`. -/
noncomputable def darcyBSplineConductivity (β : DarcyBSplineIdx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β x
lemma darcyBSplineConductivity_def (β : DarcyBSplineIdx → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyBSplineConductivity β x =
      evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β x  := by rfl
/-- Section 4.4 64-mode B-spline Darcy source function `f(x)` on `[-1/2, 1/2]²`. -/
noncomputable def darcyBSplineSource (C_f : DarcyBSplineIdx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f x
lemma darcyBSplineSource_def (C_f : DarcyBSplineIdx → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyBSplineSource C_f x =
      evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f x  := by rfl
/-- The B-spline box `closedBox (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)` equals `closedUnitBox2D`. -/
theorem closedBox_half_eq_closedUnitBox2D :
    closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = closedUnitBox2D := by
  ext x; simp only [mem_closedBox, mem_closedUnitBox2D_iff]
private lemma half_lt_half : ∀ _ : Fin 2, (-1 / 2 : ℝ) < (1 / 2 : ℝ) := fun _ ↦ by norm_num
/-- Borel measurability of `darcyBSplineConductivity β` on `ℝ²`. -/
theorem measurable_darcyBSplineConductivity (β : DarcyBSplineIdx → ℝ) :
    Measurable (darcyBSplineConductivity β) :=
  measurable_evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β
/-- Borel measurability of `darcyBSplineSource C_f` on `ℝ²`. -/
theorem measurable_darcyBSplineSource (C_f : DarcyBSplineIdx → ℝ) :
    Measurable (darcyBSplineSource C_f) :=
  measurable_evalBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f

/-- Every 64-mode B-spline source `darcyBSplineSource C_f` belongs to `L²(openUnitBox2D)`. -/
theorem memLp_darcyBSplineSource (C_f : DarcyBSplineIdx → ℝ) :
    MeasureTheory.MemLp (darcyBSplineSource C_f) 2
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr isBounded_openUnitBox2D.measure_lt_top.ne
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty C_f
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty C_f
  have hC : ∀ idx, C_f idx ∈ Set.Icc a b := fun idx ↦
    ⟨Finset.inf'_le C_f (Finset.mem_univ idx), Finset.le_sup' C_f (Finset.mem_univ idx)⟩
  refine MeasureTheory.MemLp.of_bound
    (measurable_darcyBSplineSource C_f).aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem openUnitBox2D.isOpen.measurableSet] with x hx
  have hx_box : x ∈ closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [closedBox_half_eq_closedUnitBox2D]; exact openUnitBox2D_subset_closedUnitBox2D hx
  simpa only [Real.norm_eq_abs, ← darcyBSplineSource_def] using
    abs_evalBSplineAnsatz_le_max (by decide : 1 ≤ 3) half_lt_half hC hx_box
/-- Closed-interval convex-hull bound for `darcyBSplineConductivity β` on `closedUnitBox2D`. -/
theorem darcyBSplineConductivity_mem_Icc {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedUnitBox2D) : darcyBSplineConductivity β x ∈ Set.Icc c_min c_max := by
  rw [darcyBSplineConductivity_def]; rw [← closedBox_half_eq_closedUnitBox2D] at hx
  exact evalBSplineAnsatz_mem_Icc (by decide : 1 ≤ 3) half_lt_half hβ hx
/-- Uniform ellipticity on `openUnitBox2D` of `darcyBSplineConductivity β x • 1` when
`0 < c_min ≤ c_max` and `β idx ∈ [c_min, c_max]`. -/
theorem uniformlyEllipticOn_darcyBSplineConductivity {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max) :
    TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ darcyBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c_min c_max :=
  uniformlyEllipticOn_darcyConductivity hc_min hc_le fun _ hx ↦
    darcyBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx)
/-- End-to-end 64-mode B-spline Darcy `H¹₀(openUnitBox2D)` weak solution operator. -/
noncomputable def darcyBSplineSolutionOp {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max)
    (C_f : DarcyBSplineIdx → ℝ) : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2 :=
  darcySolutionOp (measurable_darcyBSplineConductivity β).aestronglyMeasurable hc_min hc_le
    (fun _ hx ↦ darcyBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx))
    ((memLp_darcyBSplineSource C_f).toLp (darcyBSplineSource C_f))
/-- Unique weak solvability in `H¹₀(openUnitBox2D)` for any 64-mode B-spline conductivity `β` in
`[c_min, c_max]` (`0 < c_min ≤ c_max`) and any B-spline source tensor `C_f`. -/
theorem existsUnique_weakDarcy_bspline_Icc {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max)
    (C_f : DarcyBSplineIdx → ℝ) : ∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun x ↦ darcyBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((memLp_darcyBSplineSource C_f).toLp (darcyBSplineSource C_f)) u :=
  existsUnique_weakDarcy_openUnitBox2D
    (measurable_darcyBSplineConductivity β).aestronglyMeasurable hc_min hc_le
    (fun _ hx ↦ darcyBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx))
    ((memLp_darcyBSplineSource C_f).toLp (darcyBSplineSource C_f))

/-- **Section 4.4 Darcy diffusion-coefficient range theorem**: `∀ idx, β idx ∈ (1 / 5, 1)` keeps
`darcyBSplineConductivity β x ∈ (1 / 5, 1)` across all `x ∈ closedUnitBox2D`. -/
theorem darcyBSplineConductivity_mem_Ioo_darcy {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedUnitBox2D) : darcyBSplineConductivity β x ∈ Set.Ioo (1 / 5 : ℝ) 1 := by
  rw [darcyBSplineConductivity_def]; rw [← closedBox_half_eq_closedUnitBox2D] at hx
  exact evalBSplineAnsatz_mem_Ioo_darcy (by decide : 1 ≤ 3) half_lt_half hβ hx
/-- **Automatic uniform ellipticity for `β idx ∈ (1 / 5, 1)`**: finiteness and nonemptiness of
`DarcyBSplineIdx` yield strict uniform ellipticity constants `1 / 5 < c_min` and `c_max < 1`. -/
theorem exists_uniformlyEllipticOn_darcyBSplineConductivity {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) :
    ∃ c_min c_max : ℝ, 1 / 5 < c_min ∧ c_max < 1 ∧
      TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ darcyBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c_min c_max := by
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  let c_max : ℝ := Finset.univ.sup' Finset.univ_nonempty β
  have hmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun idx _ ↦ (hβ idx).1
  have hmax := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun idx _ ↦ (hβ idx).2
  have hIcc : ∀ idx, β idx ∈ Set.Icc c_min c_max := fun idx ↦
    ⟨Finset.inf'_le β (Finset.mem_univ idx), Finset.le_sup' β (Finset.mem_univ idx)⟩
  exact ⟨c_min, c_max, hmin, hmax, uniformlyEllipticOn_darcyBSplineConductivity (by linarith)
    ((hIcc (fun _ ↦ 0)).1.trans (hIcc (fun _ ↦ 0)).2) hIcc⟩
/-- **End-to-end Section 4.4 64-mode B-spline Darcy well-posedness theorem**: for every `β` with
`∀ idx, β idx ∈ (1 / 5, 1)` (line 437) and every source tensor `C_f : DarcyBSplineIdx → ℝ`,
`darcyBSplineConductivity β` maps `closedUnitBox2D` into `(1 / 5, 1)`, induces a uniformly elliptic
operator on `openUnitBox2D`, and admits a unique weak Dirichlet solution in `H¹₀(openUnitBox2D)`. -/
theorem existsUnique_weakDarcy_bspline {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) (C_f : DarcyBSplineIdx → ℝ) :
    (∀ x ∈ closedUnitBox2D, darcyBSplineConductivity β x ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∃ c_min c_max : ℝ, 1 / 5 < c_min ∧ c_max < 1 ∧
        TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ darcyBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c_min c_max) ∧
      ∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
        TauCeti.PDE.IsWeakSolutionDirichlet
          (fun x ↦ darcyBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((memLp_darcyBSplineSource C_f).toLp (darcyBSplineSource C_f)) u :=
  ⟨fun _ hx ↦ darcyBSplineConductivity_mem_Ioo_darcy hβ hx,
    exists_uniformlyEllipticOn_darcyBSplineConductivity hβ,
    existsUnique_weakDarcy_bspline_Icc (by norm_num) (by norm_num)
      (fun idx ↦ Set.Ioo_subset_Icc_self (hβ idx)) C_f⟩

/-- Concrete non-constant 64-mode B-spline coefficient tensor `darcySampleBeta` in `(1 / 5, 1)`. -/
noncomputable def darcySampleBeta : DarcyBSplineIdx → ℝ :=
  fun idx ↦ if idx = (fun _ ↦ Fin.last 7) then (4 / 5 : ℝ) else (2 / 5 : ℝ)
lemma darcySampleBeta_def (idx : DarcyBSplineIdx) : darcySampleBeta idx =
    if idx = (fun _ ↦ Fin.last 7) then (4 / 5 : ℝ) else (2 / 5 : ℝ)  := by rfl
/-- Exact interior (`0 ↦ 2 / 5`) and corner (`(1/2, 1/2) ↦ 4 / 5`) evaluation of
`darcyBSplineConductivity darcySampleBeta`, witnessing spatial non-constancy in `(1 / 5, 1)`. -/
theorem darcyBSplineConductivity_darcySampleBeta :
    (∀ idx, darcySampleBeta idx ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      darcyBSplineConductivity darcySampleBeta 0 = 2 / 5 ∧
      darcyBSplineConductivity darcySampleBeta !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] = 4 / 5 := by
  let k := BSpline.clampedUniformKnot 7 2 (-1 / 2) (1 / 2)
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot 7 2 (by norm_num)
  have hk2 : k 2 = -1 / 2 := BSpline.clampedUniformKnot_of_le 7 2 (-1 / 2) (1 / 2) le_rfl
  have hk7 : k 7 = 1 / 3 := by dsimp only [k]; rw [BSpline.clampedUniformKnot_def]; norm_num
  have hk8 : k 8 = 1 / 2 := BSpline.clampedUniformKnot_of_ge (by decide) (-1 / 2) (1 / 2) le_rfl
  have hu_zero : univariateBSpline 5 3 (-1 / 2) (1 / 2) (Fin.last 7) 0 = 0 := by
    rw [univariateBSpline_def]; change BSpline.clampedBasis k 2 7 7 0 = 0
    rw [BSpline.clampedBasis_eq_basis_of_lt k 2 7 7 (by rw [hk8]; norm_num)]
    exact BSpline.basis_eq_zero_of_lt hk_mono (by rw [hk7]; norm_num)
  have hu_half : ∀ i : Fin (5 + 3),
      univariateBSpline 5 3 (-1 / 2) (1 / 2) i (1 / 2) = if i = Fin.last 7 then 1 else 0 := by
    intro i; rw [univariateBSpline_def]; change BSpline.clampedBasis k 2 7 i.val (1 / 2) = _
    rw [← hk8, BSpline.clampedBasis_right (by rw [hk2, hk8]; norm_num) i.val]
    by_cases hi : i = Fin.last 7
    · rw [hi]; rfl
    · have hne : i.val ≠ 7 := fun hv ↦ hi (Fin.ext hv)
      rw [ite_eq_right hne, ite_eq_right hi]
  refine ⟨fun idx ↦ by rw [darcySampleBeta_def]; split_ifs <;> constructor <;> norm_num, ?_, ?_⟩
  · have h0_box : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      rw [closedBox_half_eq_closedUnitBox2D, mem_closedUnitBox2D_iff]; intro _; norm_num
    have hsum_eq : darcyBSplineConductivity darcySampleBeta 0 = evalBSplineAnsatz
        (fun _ : Fin 2 ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 2 / 5) 0 := by
      rw [darcyBSplineConductivity_def, evalBSplineAnsatz_def, evalBSplineAnsatz_def]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [darcySampleBeta_def]; split_ifs with hidx
      · subst hidx; have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0  := by rfl
        rw [tensorBSplineBasis_apply, Fin.prod_univ_two, h00, hu_zero, zero_mul, mul_zero, mul_zero]
      · rfl
    rw [hsum_eq, evalBSplineAnsatz_const (by decide : 1 ≤ 3) half_lt_half (2 / 5) h0_box]
  · rw [darcyBSplineConductivity_def, evalBSplineAnsatz_def,
      Finset.sum_eq_single (fun _ : Fin 2 ↦ Fin.last 7)]
    · have h0 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
      have h1 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
      have hl : univariateBSpline 5 3 (-1 / 2) (1 / 2) (Fin.last 7) (1 / 2) = 1 := by
        rw [hu_half]; simp only [↓reduceIte]
      rw [darcySampleBeta_def, tensorBSplineBasis_apply, Fin.prod_univ_two, h0, h1, hl, mul_one]
      simp only [↓reduceIte, mul_one]
    · intro idx _ hne
      have hex : ∃ j : Fin 2, idx j ≠ Fin.last 7 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hcoord : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) j = 1 / 2 := by
        fin_cases j <;> rfl
      rw [tensorBSplineBasis_apply,
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, hu_half, ite_eq_right hj]),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Section 4.4 64-mode exterior equidistant ghost-knot B-spline Darcy diffusion coefficient
`c(x)` on `[-1/2, 1/2]²` (`main_arxiv.tex:251, 437`). -/
noncomputable def darcyGhostBSplineConductivity (β : DarcyBSplineIdx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β x
lemma darcyGhostBSplineConductivity_def (β : DarcyBSplineIdx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    darcyGhostBSplineConductivity β x =
      evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β x  := by rfl
/-- Section 4.4 64-mode exterior equidistant ghost-knot B-spline Darcy source `f(x)`. -/
noncomputable def darcyGhostBSplineSource (C_f : DarcyBSplineIdx → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f x
lemma darcyGhostBSplineSource_def (C_f : DarcyBSplineIdx → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    darcyGhostBSplineSource C_f x =
      evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f x  := by rfl
/-- Borel measurability of `darcyGhostBSplineConductivity β` on `ℝ²`. -/
theorem measurable_darcyGhostBSplineConductivity (β : DarcyBSplineIdx → ℝ) :
    Measurable (darcyGhostBSplineConductivity β) :=
  measurable_evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) β
/-- Borel measurability of `darcyGhostBSplineSource C_f` on `ℝ²`. -/
theorem measurable_darcyGhostBSplineSource (C_f : DarcyBSplineIdx → ℝ) :
    Measurable (darcyGhostBSplineSource C_f) :=
  measurable_evalGhostBSplineAnsatz (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) C_f

/-- Every 64-mode ghost-knot B-spline source `darcyGhostBSplineSource C_f` lies in
`L²(openUnitBox2D)`. -/
theorem memLp_darcyGhostBSplineSource (C_f : DarcyBSplineIdx → ℝ) :
    MeasureTheory.MemLp (darcyGhostBSplineSource C_f) 2
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr isBounded_openUnitBox2D.measure_lt_top.ne
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty C_f
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty C_f
  have hC : ∀ idx, C_f idx ∈ Set.Icc a b := fun idx ↦
    ⟨Finset.inf'_le C_f (Finset.mem_univ idx), Finset.le_sup' C_f (Finset.mem_univ idx)⟩
  refine MeasureTheory.MemLp.of_bound
    (measurable_darcyGhostBSplineSource C_f).aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem openUnitBox2D.isOpen.measurableSet] with x hx
  have hx_box : x ∈ closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [closedBox_half_eq_closedUnitBox2D]; exact openUnitBox2D_subset_closedUnitBox2D hx
  simpa only [Real.norm_eq_abs, ← darcyGhostBSplineSource_def] using
    abs_evalGhostBSplineAnsatz_le_max (by decide : 2 ≤ 3) half_lt_half hC hx_box
/-- Closed-interval convex-hull bound for `darcyGhostBSplineConductivity β` on
`closedUnitBox2D`. -/
theorem darcyGhostBSplineConductivity_mem_Icc {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedUnitBox2D) : darcyGhostBSplineConductivity β x ∈ Set.Icc c_min c_max := by
  rw [darcyGhostBSplineConductivity_def]; rw [← closedBox_half_eq_closedUnitBox2D] at hx
  exact evalGhostBSplineAnsatz_mem_Icc (by decide : 2 ≤ 3) half_lt_half hβ hx
/-- Uniform ellipticity on `openUnitBox2D` of `darcyGhostBSplineConductivity β x • 1`. -/
theorem uniformlyEllipticOn_darcyGhostBSplineConductivity {β : DarcyBSplineIdx → ℝ}
    {c_min c_max : ℝ} (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max) :
    TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ darcyGhostBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      c_min c_max :=
  uniformlyEllipticOn_darcyConductivity hc_min hc_le fun _ hx ↦
    darcyGhostBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx)
/-- End-to-end 64-mode ghost-knot B-spline Darcy `H¹₀(openUnitBox2D)` weak solution operator. -/
noncomputable def darcyGhostBSplineSolutionOp {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max)
    (C_f : DarcyBSplineIdx → ℝ) : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2 :=
  darcySolutionOp (measurable_darcyGhostBSplineConductivity β).aestronglyMeasurable hc_min hc_le
    (fun _ hx ↦ darcyGhostBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx))
    ((memLp_darcyGhostBSplineSource C_f).toLp (darcyGhostBSplineSource C_f))
/-- Unique weak solvability in `H¹₀(openUnitBox2D)` for any 64-mode ghost-knot B-spline
conductivity `β` in `[c_min, c_max]` (`0 < c_min ≤ c_max`) and source tensor `C_f`. -/
theorem existsUnique_weakDarcy_ghostBSpline_Icc {β : DarcyBSplineIdx → ℝ} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max) (hβ : ∀ idx, β idx ∈ Set.Icc c_min c_max)
    (C_f : DarcyBSplineIdx → ℝ) : ∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun x ↦ darcyGhostBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        ((memLp_darcyGhostBSplineSource C_f).toLp (darcyGhostBSplineSource C_f)) u :=
  existsUnique_weakDarcy_openUnitBox2D
    (measurable_darcyGhostBSplineConductivity β).aestronglyMeasurable hc_min hc_le
    (fun _ hx ↦ darcyGhostBSplineConductivity_mem_Icc hβ (openUnitBox2D_subset_closedUnitBox2D hx))
    ((memLp_darcyGhostBSplineSource C_f).toLp (darcyGhostBSplineSource C_f))

/-- Strict range guarantee for `darcyGhostBSplineConductivity`: `β idx ∈ (1 / 5, 1)` keeps
`darcyGhostBSplineConductivity β x ∈ (1 / 5, 1)` across `closedUnitBox2D`. -/
theorem darcyGhostBSplineConductivity_mem_Ioo_darcy {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedUnitBox2D) : darcyGhostBSplineConductivity β x ∈ Set.Ioo (1 / 5 : ℝ) 1 := by
  rw [darcyGhostBSplineConductivity_def]; rw [← closedBox_half_eq_closedUnitBox2D] at hx
  exact evalGhostBSplineAnsatz_mem_Ioo_darcy (by decide : 2 ≤ 3) half_lt_half hβ hx
/-- Automatic uniform ellipticity for `darcyGhostBSplineConductivity` when `β idx ∈ (1 / 5, 1)`. -/
theorem exists_uniformlyEllipticOn_darcyGhostBSplineConductivity {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) :
    ∃ c_min c_max : ℝ, 1 / 5 < c_min ∧ c_max < 1 ∧
      TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ darcyGhostBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        c_min c_max := by
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  let c_max : ℝ := Finset.univ.sup' Finset.univ_nonempty β
  have hmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun idx _ ↦ (hβ idx).1
  have hmax := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun idx _ ↦ (hβ idx).2
  have hIcc : ∀ idx, β idx ∈ Set.Icc c_min c_max := fun idx ↦
    ⟨Finset.inf'_le β (Finset.mem_univ idx), Finset.le_sup' β (Finset.mem_univ idx)⟩
  exact ⟨c_min, c_max, hmin, hmax, uniformlyEllipticOn_darcyGhostBSplineConductivity
    (by linarith) ((hIcc (fun _ ↦ 0)).1.trans (hIcc (fun _ ↦ 0)).2) hIcc⟩
/-- **End-to-end Section 4.4 64-mode ghost-knot B-spline Darcy well-posedness theorem**. -/
theorem existsUnique_weakDarcy_ghostBSpline {β : DarcyBSplineIdx → ℝ}
    (hβ : ∀ idx, β idx ∈ Set.Ioo (1 / 5 : ℝ) 1) (C_f : DarcyBSplineIdx → ℝ) :
    (∀ x ∈ closedUnitBox2D, darcyGhostBSplineConductivity β x ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∃ c_min c_max : ℝ, 1 / 5 < c_min ∧ c_max < 1 ∧
        TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ darcyGhostBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          c_min c_max) ∧
      ∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
        TauCeti.PDE.IsWeakSolutionDirichlet
          (fun x ↦ darcyGhostBSplineConductivity β x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((memLp_darcyGhostBSplineSource C_f).toLp (darcyGhostBSplineSource C_f)) u :=
  ⟨fun _ hx ↦ darcyGhostBSplineConductivity_mem_Ioo_darcy hβ hx,
    exists_uniformlyEllipticOn_darcyGhostBSplineConductivity hβ,
    existsUnique_weakDarcy_ghostBSpline_Icc (by norm_num) (by norm_num)
      (fun idx ↦ Set.Ioo_subset_Icc_self (hβ idx)) C_f⟩

/-- Exact interior (`0 ↦ 2 / 5`) and corner (`(1 / 2, 1 / 2) ↦ 1 / 2`) evaluation of
`darcyGhostBSplineConductivity darcySampleBeta`, witnessing spatial non-constancy. -/
theorem darcyGhostBSplineConductivity_darcySampleBeta :
    (∀ idx, darcySampleBeta idx ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      darcyGhostBSplineConductivity darcySampleBeta 0 = 2 / 5 ∧
      darcyGhostBSplineConductivity darcySampleBeta !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] = 1 / 2 := by
  let k := ghostUniformKnot 5 3 (-1 / 2) (1 / 2)
  have hk_mono : Monotone k := monotone_ghostUniformKnot 5 3 (by norm_num)
  have hk7 : k 7 = 1 / 3 := by dsimp only [k]; rw [ghostUniformKnot_def]; norm_num
  have hk8 : k 8 = 1 / 2 := by dsimp only [k]; rw [ghostUniformKnot_def]; norm_num
  have hk9 : k 9 = 2 / 3 := by dsimp only [k]; rw [ghostUniformKnot_def]; norm_num
  have hk10 : k 10 = 5 / 6 := by dsimp only [k]; rw [ghostUniformKnot_def]; norm_num
  have hu_zero : ghostUnivariateBSpline 5 3 (-1 / 2) (1 / 2) (Fin.last 7) 0 = 0 := by
    rw [ghostUnivariateBSpline_def]; change BSpline.basis k 2 7 0 = 0
    exact BSpline.basis_eq_zero_of_lt hk_mono (by rw [hk7]; norm_num)
  have hu_half : ghostUnivariateBSpline 5 3 (-1 / 2) (1 / 2) (Fin.last 7) (1 / 2) = 1 / 2 := by
    rw [ghostUnivariateBSpline_def]; change BSpline.basis k 2 7 (1 / 2) = 1 / 2
    have hb0_7 : BSpline.basis k 0 7 (1 / 2) = 0 := by
      rw [BSpline.basis_zero_apply, hk7, hk8]; norm_num
    have hb0_8 : BSpline.basis k 0 8 (1 / 2) = 1 := by
      rw [BSpline.basis_zero_apply, hk8, hk9]; norm_num
    have hb0_9 : BSpline.basis k 0 9 (1 / 2) = 0 := by
      rw [BSpline.basis_zero_apply, hk9, hk10]; norm_num
    have hb1_7 : BSpline.basis k 1 7 (1 / 2) = 1 := by
      rw [BSpline.basis_succ_apply, hb0_7, hb0_8, hk7, hk8, hk9]; norm_num
    have hb1_8 : BSpline.basis k 1 8 (1 / 2) = 0 := by
      rw [BSpline.basis_succ_apply, hb0_8, hb0_9, hk8, hk9, hk10]; norm_num
    rw [BSpline.basis_succ_apply, hb1_7, hb1_8, hk7, hk8, hk9, hk10]; norm_num
  have hsplit : ∀ x ∈ closedUnitBox2D,
      darcyGhostBSplineConductivity darcySampleBeta x =
        2 / 5 + (2 / 5) *
          ghostTensorBSplineBasis (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)
            (fun _ ↦ Fin.last 7) x := fun x hx ↦ by
    have hx_box : x ∈ closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      rwa [closedBox_half_eq_closedUnitBox2D]
    have hconst := evalGhostBSplineAnsatz_const (r := fun _ : Fin 2 ↦ 5) (by decide : 2 ≤ 3)
      half_lt_half (2 / 5 : ℝ) hx_box
    rw [darcyGhostBSplineConductivity_def, evalGhostBSplineAnsatz_def]
    calc ∑ idx : DarcyBSplineIdx, darcySampleBeta idx *
            ghostTensorBSplineBasis (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) idx x
        = ∑ idx : DarcyBSplineIdx,
            ((2 / 5 : ℝ) *
                ghostTensorBSplineBasis (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) idx x +
              (if idx = (fun _ ↦ Fin.last 7) then (2 / 5 : ℝ) else 0) *
                ghostTensorBSplineBasis (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) idx x) := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [darcySampleBeta_def]; split_ifs <;> ring
      _ = (2 / 5 : ℝ) + (2 / 5 : ℝ) *
            ghostTensorBSplineBasis (fun _ ↦ 5) 3 (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)
              (fun _ ↦ Fin.last 7) x := by
          rw [Finset.sum_add_distrib, ← evalGhostBSplineAnsatz_def, hconst]
          simp [Finset.sum_ite_eq']
  refine ⟨fun idx ↦ by rw [darcySampleBeta_def]; split_ifs <;> constructor <;> norm_num, ?_, ?_⟩
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedUnitBox2D := by
      rw [mem_closedUnitBox2D_iff]; intro _; norm_num
    rw [hsplit 0 h0_mem, ghostTensorBSplineBasis_apply, Fin.prod_univ_two]
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h00, hu_zero, zero_mul, mul_zero, add_zero]
  · have hc_mem : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ closedUnitBox2D := by
      rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
    rw [hsplit !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] hc_mem, ghostTensorBSplineBasis_apply,
      Fin.prod_univ_two]
    have h0 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
    have h1 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
    rw [h0, h1, hu_half]; norm_num

/-- Non-degenerate 64-mode ghost-knot B-spline Darcy witness packaging cardinality, `(0.2, 1)`
positivity, spatial non-constancy, `L^∞` bound, and unique weak Dirichlet solvability. -/
theorem darcyGhostBSpline_pipeline_spec :
    Fintype.card DarcyBSplineIdx = 64 ∧ (∀ idx, darcySampleBeta idx ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∀ x ∈ closedUnitBox2D,
        darcyGhostBSplineConductivity darcySampleBeta x ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∃ x ∈ closedUnitBox2D, ∃ y ∈ closedUnitBox2D,
        darcyGhostBSplineConductivity darcySampleBeta x ≠
          darcyGhostBSplineConductivity darcySampleBeta y) ∧
      MeasureTheory.eLpNorm (darcyGhostBSplineConductivity darcySampleBeta) ⊤
          (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (4 / 5) ∧
      (∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
        TauCeti.PDE.IsWeakSolutionDirichlet
          (fun x ↦ darcyGhostBSplineConductivity darcySampleBeta x •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((memLp_darcyGhostBSplineSource darcySampleBeta).toLp
            (darcyGhostBSplineSource darcySampleBeta)) u) := by
  obtain ⟨hβ_Ioo, hβ_0, hβ_corner⟩ := darcyGhostBSplineConductivity_darcySampleBeta
  have hpipe := existsUnique_weakDarcy_ghostBSpline hβ_Ioo darcySampleBeta
  have hβ_Icc : ∀ idx, darcySampleBeta idx ∈ Set.Icc (2 / 5 : ℝ) (4 / 5) := fun idx ↦ by
    rw [darcySampleBeta_def]; split_ifs <;> constructor <;> norm_num
  have hlinf : MeasureTheory.eLpNorm (darcyGhostBSplineConductivity darcySampleBeta) ⊤
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal (4 / 5) := by
    have hsub : (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      rw [closedBox_half_eq_closedUnitBox2D]; exact openUnitBox2D_subset_closedUnitBox2D
    rw [← show max |(2 / 5 : ℝ)| |(4 / 5 : ℝ)| = 4 / 5 by norm_num,
      funext (darcyGhostBSplineConductivity_def darcySampleBeta)]
    exact eLpNorm_top_evalGhostBSplineAnsatz_le (by decide : 2 ≤ 3) half_lt_half hβ_Icc hsub
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedUnitBox2D := by
    rw [mem_closedUnitBox2D_iff]; intro _; norm_num
  have hc_mem : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ closedUnitBox2D := by
    rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
  exact ⟨card_darcyBSplineIdx, hβ_Ioo, hpipe.1,
    ⟨0, h0_mem, !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], hc_mem, by rw [hβ_0, hβ_corner]; norm_num⟩,
    hlinf, hpipe.2.2⟩
end DarcyBSplinePipeline

/-! ### 4. End-to-End Parametric Penalty Zero-Loss and Joint Intended-Domain Non-Vacuity -/

section ParametricPenaltyAndNonVacuity
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
variable {X : Type*} {p : ℕ} {M Mb : Fin p → ℕ}
/-- Parametric mini-batch PDE residual loss `J_PDE` where sample `i : Fin p` has its own
parameter-dependent differential operator `L i` (`Section 4.3` line 404; `Section 4.4` line 435). -/
noncomputable def paramBatchPDELoss (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) : ℝ :=
  (∑ i : Fin p, NeuralNetwork.physicsLoss (L i) (f i) (Y i) (u i)) / (p : ℝ)
lemma paramBatchPDELoss_def (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) : paramBatchPDELoss L f Y u =
      (∑ i : Fin p, NeuralNetwork.physicsLoss (L i) (f i) (Y i) (u i)) / (p : ℝ)  := by rfl
@[simp] theorem paramBatchPDELoss_const (L₀ : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) :
    paramBatchPDELoss (fun _ ↦ L₀) f Y u = batchPDELoss L₀ f Y u := by
  rw [paramBatchPDELoss_def, batchPDELoss_def]
/-- Nonnegativity of `paramBatchPDELoss`. -/
theorem paramBatchPDELoss_nonneg (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (u : Fin p → X → ℝ) : 0 ≤ paramBatchPDELoss L f Y u :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ NeuralNetwork.physicsLoss_nonneg (L i) (f i) (Y i) (u i))
    (Nat.cast_nonneg p)
/-- Parametric mini-batch physics-informed penalty objective `J_PI = J_PDE + λ J_B`. -/
noncomputable def paramBatchPILoss (lam : ℝ) (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) : ℝ :=
  paramBatchPDELoss L f Y u + lam * batchBoundaryLoss Y_bdry u
lemma paramBatchPILoss_def (lam : ℝ) (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    paramBatchPILoss lam L f Y Y_bdry u =
      paramBatchPDELoss L f Y u + lam * batchBoundaryLoss Y_bdry u  := by rfl
@[simp] theorem paramBatchPILoss_const (lam : ℝ) (L₀ : (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ)
    (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X) (u : Fin p → X → ℝ) :
    paramBatchPILoss lam (fun _ ↦ L₀) f Y Y_bdry u = batchPILoss lam L₀ f Y Y_bdry u := by
  rw [paramBatchPILoss_def, batchPILoss_def, paramBatchPDELoss_const]
/-- Nonnegativity of `paramBatchPILoss` whenever `0 ≤ lam`. -/
theorem paramBatchPILoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (L : Fin p → (X → ℝ) → X → ℝ)
    (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X) (Y_bdry : ∀ i, Fin (Mb i) → X)
    (u : Fin p → X → ℝ) : 0 ≤ paramBatchPILoss lam L f Y Y_bdry u :=
  add_nonneg (paramBatchPDELoss_nonneg L f Y u)
    (mul_nonneg hlam (batchBoundaryLoss_nonneg Y_bdry u))
/-- Global optimality (`IsMinOn ... Set.univ`) of exact parametric Dirichlet solutions under
`paramBatchPILoss` when `0 ≤ lam`. -/
theorem isMinOn_paramBatchPILoss_of_exact {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Fin p → (X → ℝ) → X → ℝ) (f : Fin p → X → ℝ) (Y : ∀ i, Fin (M i) → X)
    (Y_bdry : ∀ i, Fin (Mb i) → X) {u : Fin p → X → ℝ}
    (hpde : ∀ i m, L i (u i) (Y i m) = f i (Y i m)) (hbdry : ∀ i m, u i (Y_bdry i m) = 0) :
    IsMinOn (paramBatchPILoss lam L f Y Y_bdry) Set.univ u := by
  intro v _
  have hp0 : paramBatchPDELoss L f Y u = 0 := by
    rw [paramBatchPDELoss_def]
    simp [fun i ↦ NeuralNetwork.physicsLoss_eq_zero_of_exact (L i) (f i) (Y i) (hpde i)]
  have hb0 : batchBoundaryLoss Y_bdry u = 0 := by
    rw [batchBoundaryLoss_def]
    have hdir : ∀ i, NeuralNetwork.dirichletBoundaryLoss 0 (Y_bdry i) (u i) = 0 := fun i ↦ by
      rw [NeuralNetwork.dirichletBoundaryLoss_def]
      exact NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 (Y_bdry i) (hbdry i)
    simp [hdir]
  rw [paramBatchPILoss_def, hp0, hb0, mul_zero, add_zero]
  exact paramBatchPILoss_nonneg hlam L f Y Y_bdry v

/-- Exact interior PDE zero-loss for any batch of nonzero modes `k` and nonnegative `s`. -/
theorem paramBatchPDELoss_sinScreenedPoissonSol {k : Fin p → ℤ} (hk : ∀ i, k i ≠ 0)
    {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i) (Y : ∀ i, Fin (M i) → EuclideanSpace ℝ (Fin 2)) :
    paramBatchPDELoss (fun i ↦ screenedPoissonOp (s i)) (fun i ↦ sinModalSource (k i)) Y
      (fun i ↦ sinScreenedPoissonSol (k i) (s i)) = 0 := by
  rw [paramBatchPDELoss_def]
  have hpde : ∀ i, NeuralNetwork.physicsLoss (screenedPoissonOp (s i)) (sinModalSource (k i))
      (Y i) (sinScreenedPoissonSol (k i) (s i)) = 0 := fun i ↦
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ (Y i) fun m ↦
      screenedPoissonOp_sinScreenedPoissonSol (hk i) (hs i) (Y i m)
  simp [hpde]
/-- Exact homogeneous Dirichlet boundary zero-loss on `boundaryUnitBox2D` for even modes `k`. -/
theorem batchBoundaryLoss_sinScreenedPoissonSol {k : Fin p → ℤ} (hk : ∀ i, Even (k i))
    (s : Fin p → ℝ) {Y_bdry : ∀ i, Fin (Mb i) → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i m, Y_bdry i m ∈ boundaryUnitBox2D) :
    batchBoundaryLoss Y_bdry (fun i ↦ sinScreenedPoissonSol (k i) (s i)) = 0 := by
  rw [batchBoundaryLoss_def]
  have hb : ∀ i, NeuralNetwork.dirichletBoundaryLoss 0 (Y_bdry i)
      (sinScreenedPoissonSol (k i) (s i)) = 0 := fun i ↦ by
    rw [NeuralNetwork.dirichletBoundaryLoss_def]
    refine NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 (Y_bdry i) fun m ↦ ?_
    change sinScreenedPoissonSol (k i) (s i) (Y_bdry i m) = 0
    rw [sinScreenedPoissonSol_apply,
      (forall_mem_boundaryUnitBox2D_sinModalSource_eq_zero_iff (k i)).mpr (hk i)
        (Y_bdry i m) (hY i m), mul_zero]
  simp [hb]
/-- Exact total physics-informed penalty zero-loss along `penaltySchedule defaultInitialPenalty`
for any batch of even nonzero modes `k` and nonnegative screening parameters `s`. -/
theorem paramBatchPILoss_sinScreenedPoissonSol {k : Fin p → ℤ}
    (hk : ∀ i, Even (k i) ∧ k i ≠ 0) {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i)
    (Y : ∀ i, Fin (M i) → EuclideanSpace ℝ (Fin 2))
    {Y_bdry : ∀ i, Fin (Mb i) → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i m, Y_bdry i m ∈ boundaryUnitBox2D) (step : ℕ) :
    paramBatchPILoss (penaltySchedule defaultInitialPenalty step)
      (fun i ↦ screenedPoissonOp (s i)) (fun i ↦ sinModalSource (k i)) Y Y_bdry
      (fun i ↦ sinScreenedPoissonSol (k i) (s i)) = 0 := by
  rw [paramBatchPILoss_def, paramBatchPDELoss_sinScreenedPoissonSol (fun i ↦ (hk i).2) hs Y,
    batchBoundaryLoss_sinScreenedPoissonSol (fun i ↦ (hk i).1) s hY, mul_zero, add_zero]
/-- Global optimality (`IsMinOn ... Set.univ`) of `sinScreenedPoissonSol (k i) (s i)` for
`paramBatchPILoss` along `penaltySchedule defaultInitialPenalty` at every training stage `step`. -/
theorem isMinOn_paramBatchPILoss_sinScreenedPoissonSol {k : Fin p → ℤ}
    (hk : ∀ i, Even (k i) ∧ k i ≠ 0) {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i)
    (Y : ∀ i, Fin (M i) → EuclideanSpace ℝ (Fin 2))
    {Y_bdry : ∀ i, Fin (Mb i) → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i m, Y_bdry i m ∈ boundaryUnitBox2D) (step : ℕ) :
    IsMinOn (paramBatchPILoss (penaltySchedule defaultInitialPenalty step)
      (fun i ↦ screenedPoissonOp (s i)) (fun i ↦ sinModalSource (k i)) Y Y_bdry)
      Set.univ (fun i ↦ sinScreenedPoissonSol (k i) (s i)) :=
  isMinOn_paramBatchPILoss_of_exact (penaltySchedule_defaultInitialPenalty_pos step).le _ _ Y Y_bdry
    (fun i m ↦ screenedPoissonOp_sinScreenedPoissonSol (hk i).2 (hs i) (Y i m)) fun i m ↦ by
      rw [sinScreenedPoissonSol_apply,
        (forall_mem_boundaryUnitBox2D_sinModalSource_eq_zero_iff (k i)).mpr (hk i).1
          (Y_bdry i m) (hY i m), mul_zero]

/-- **Section 4.2 3-mode Poisson test-batch specialization (`k = ![2, 4, 6]`, line 380)**: exact
vanishing of `batchPDELoss`, `batchBoundaryLoss`, and `batchPILoss` plus global optimality. -/
theorem poissonTestBatch_zero_loss {M₃ Mb₃ : Fin 3 → ℕ}
    (Y : ∀ i, Fin (M₃ i) → EuclideanSpace ℝ (Fin 2))
    {Y_bdry : ∀ i, Fin (Mb₃ i) → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i m, Y_bdry i m ∈ boundaryUnitBox2D) (step : ℕ) :
    batchPDELoss poissonOp (fun i ↦ sinModalSource (![2, 4, 6] i)) Y
        (fun i ↦ sinPoissonSol (![2, 4, 6] i)) = 0 ∧
      batchBoundaryLoss Y_bdry (fun i ↦ sinPoissonSol (![2, 4, 6] i)) = 0 ∧
      batchPILoss (penaltySchedule defaultInitialPenalty step) poissonOp
        (fun i ↦ sinModalSource (![2, 4, 6] i)) Y Y_bdry
        (fun i ↦ sinPoissonSol (![2, 4, 6] i)) = 0 ∧
      IsMinOn (batchPILoss (penaltySchedule defaultInitialPenalty step) poissonOp
        (fun i ↦ sinModalSource (![2, 4, 6] i)) Y Y_bdry) Set.univ
        (fun i ↦ sinPoissonSol (![2, 4, 6] i)) := by
  have hk : ∀ i : Fin 3, Even (![(2 : ℤ), 4, 6] i) ∧ ![(2 : ℤ), 4, 6] i ≠ 0 := fun i ↦ by
    fin_cases i <;> first | exact ⟨⟨1, rfl⟩, by decide⟩ | exact ⟨⟨2, rfl⟩, by decide⟩ |
      exact ⟨⟨3, rfl⟩, by decide⟩
  have hsol : (fun i : Fin 3 ↦ sinScreenedPoissonSol (![(2 : ℤ), 4, 6] i) 0) =
      fun i ↦ sinPoissonSol (![(2 : ℤ), 4, 6] i) := funext fun _ ↦ sinScreenedPoissonSol_zero _
  have hop : (fun _ : Fin 3 ↦ screenedPoissonOp (d := 2) (0 : ℝ)) = fun _ ↦ poissonOp (d := 2) :=
    funext fun _ ↦ funext screenedPoissonOp_zero
  have hpde := paramBatchPDELoss_sinScreenedPoissonSol (fun i ↦ (hk i).2) (fun _ ↦ le_rfl) Y
  have hbdry := batchBoundaryLoss_sinScreenedPoissonSol (fun i ↦ (hk i).1) (fun _ ↦ (0 : ℝ)) hY
  have hpi := paramBatchPILoss_sinScreenedPoissonSol hk (fun _ ↦ le_rfl) Y hY step
  have hmin := isMinOn_paramBatchPILoss_sinScreenedPoissonSol hk (fun _ ↦ le_rfl) Y hY step
  rw [hsol, hop, paramBatchPDELoss_const] at hpde; rw [hsol] at hbdry
  rw [hsol, hop, paramBatchPILoss_const] at hpi
  rw [hsol, hop, funext (paramBatchPILoss_const _ _ _ _ _)] at hmin
  exact ⟨hpde, hbdry, hpi, hmin⟩
/-- **Section 4.3 3-parameter Screened-Poisson test-batch specialization (`s = ![0, 15, 30]`,
`k ≡ 2`, line 404)**: exact vanishing of `paramBatchPDELoss`, `batchBoundaryLoss`, and
`paramBatchPILoss` plus global optimality at every penalty-doubling stage `step`. -/
theorem screenedPoissonTestBatch_zero_loss {M₃ Mb₃ : Fin 3 → ℕ}
    (Y : ∀ i, Fin (M₃ i) → EuclideanSpace ℝ (Fin 2))
    {Y_bdry : ∀ i, Fin (Mb₃ i) → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i m, Y_bdry i m ∈ boundaryUnitBox2D) (step : ℕ) :
    paramBatchPDELoss (fun i ↦ screenedPoissonOp (![(0 : ℝ), 15, 30] i)) (fun _ ↦ sinModalSource 2)
        Y (fun i ↦ sinScreenedPoissonSol 2 (![(0 : ℝ), 15, 30] i)) = 0 ∧
      batchBoundaryLoss Y_bdry (fun i ↦ sinScreenedPoissonSol 2 (![(0 : ℝ), 15, 30] i)) = 0 ∧
      paramBatchPILoss (penaltySchedule defaultInitialPenalty step)
        (fun i ↦ screenedPoissonOp (![(0 : ℝ), 15, 30] i)) (fun _ ↦ sinModalSource 2) Y Y_bdry
        (fun i ↦ sinScreenedPoissonSol 2 (![(0 : ℝ), 15, 30] i)) = 0 ∧
      IsMinOn (paramBatchPILoss (penaltySchedule defaultInitialPenalty step)
        (fun i ↦ screenedPoissonOp (![(0 : ℝ), 15, 30] i)) (fun _ ↦ sinModalSource 2) Y Y_bdry)
        Set.univ (fun i ↦ sinScreenedPoissonSol 2 (![(0 : ℝ), 15, 30] i)) := by
  have hk : ∀ _ : Fin 3, Even (2 : ℤ) ∧ (2 : ℤ) ≠ 0 := fun _ ↦ ⟨⟨1, rfl⟩, by decide⟩
  have hs : ∀ i : Fin 3, 0 ≤ ![(0 : ℝ), 15, 30] i := fun i ↦ by fin_cases i <;> norm_num
  exact ⟨paramBatchPDELoss_sinScreenedPoissonSol (fun i ↦ (hk i).2) hs Y,
    batchBoundaryLoss_sinScreenedPoissonSol (fun i ↦ (hk i).1) _ hY,
    paramBatchPILoss_sinScreenedPoissonSol hk hs Y hY step,
    isMinOn_paramBatchPILoss_sinScreenedPoissonSol hk hs Y hY step⟩

private noncomputable def sampleSensors2D : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(0 : ℝ), 0], !₂[(1 / 4 : ℝ), 1 / 4]]
private noncomputable def sampleSensorVals : Fin 2 → ℝ :=
  fun i ↦ sinModalSource 2 (sampleSensors2D i)
private lemma sampleSensorVals_spec :
    0 < sensorVar sampleSensorVals ∧
      (welfordFin sampleSensorVals).mean = sensorMean sampleSensorVals ∧
      (welfordFin sampleSensorVals).m2 / 2 = sensorVar sampleSensorVals ∧
      sensorMean (standardizeSensor sampleSensorVals) = 0 ∧
      sensorVar (standardizeSensor sampleSensorVals) = 1 := by
  have hv0 : sampleSensorVals 0 = 0 := by
    change sinModalSource 2 !₂[(0 : ℝ), 0] = 0; rw [sinModalSource_apply]
    have hc : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [hc, mul_zero, Real.sin_zero, zero_mul]
  have hv1 : sampleSensorVals 1 = 1 := by
    change sinModalSource 2 !₂[(1 / 4 : ℝ), (1 / 4 : ℝ)] = 1; rw [sinModalSource_apply]
    have hc0 : (!₂[(1 / 4 : ℝ), (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 4 := rfl
    have hc1 : (!₂[(1 / 4 : ℝ), (1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 4 := rfl
    rw [hc0, hc1, show ((2 : ℤ) : ℝ) * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two, mul_one]
  have hvar : 0 < sensorVar sampleSensorVals := by
    rw [sensorVar_def, sensorM2_def, sensorMean_def, Fin.sum_univ_two, Fin.sum_univ_two, hv0, hv1]
    norm_num
  have hm2 : (welfordFin sampleSensorVals).m2 / 2 = sensorVar sampleSensorVals := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    exact welfordFin_m2_div (by decide : 0 < 2) sampleSensorVals
  exact ⟨hvar, welfordFin_mean (by decide) sampleSensorVals, hm2,
    sensorMean_standardizeSensor (by decide) sampleSensorVals,
    sensorVar_standardizeSensor (by decide) hvar⟩

/-- **Comprehensive joint intended-domain non-vacuity theorem**: witnesses simultaneously on
concrete non-degenerate 2D computational objects (`openUnitBox2D`, `closedUnitBox2D`,
`boundaryUnitBox2D`, nontrivial interior/boundary collocation clouds, Welford sensor scaling,
all four Section 4.1–4.4 PILNO architectures, the non-constant 64-mode B-spline conductivity
`darcySampleBeta`, the structured Darcy benchmark, and both `![2, 4, 6]` and `![0, 15, 30]`
eigenfunction batches) that every architectural, statistical, analytical, and Sobolev well-posedness
conclusion holds simultaneously without vacuity. -/
theorem pilno_paper_joint_nonvacuity :
    MeasureTheory.volume.real closedUnitBox2D = 1 ∧
      MeasureTheory.IsProbabilityMeasure (uniformMeasureOn closedUnitBox2D) ∧
      funcFittingPILNOArch.symmParamCount = 55071 ∧ poissonPILNOArch.symmParamCount = 147621 ∧
      poissonPILNOArch.symmParamCount ≠ 147623 ∧ screenedPoissonPILNOArch.symmParamCount = 147971 ∧
      darcyPILNOArch.asymParamCount = 256471 ∧
      (∀ t, darcyPILNOArch.psiChain t ≠ darcyPILNOArch.phiChain t) ∧
      (∃ (X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (f₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ),
        0 < sensorVar (fun i ↦ f₀ (X₀ i) 0) ∧
          (welfordFin (fun i ↦ f₀ (X₀ i) 0)).mean = sensorMean (fun i ↦ f₀ (X₀ i) 0) ∧
          (welfordFin (fun i ↦ f₀ (X₀ i) 0)).m2 / 2 = sensorVar (fun i ↦ f₀ (X₀ i) 0) ∧
          sensorMean (standardizeSensor (fun i ↦ f₀ (X₀ i) 0)) = 0 ∧
          sensorVar (standardizeSensor (fun i ↦ f₀ (X₀ i) 0)) = 1 ∧
          ContDiff ℝ ⊤ (fun y ↦ evalPILNOScalar funcFittingPILNOArch Real.tanh 1 1 X₀ f₀ y) ∧
          ContDiff ℝ ⊤ (fun y ↦ evalPILNOScalar poissonPILNOArch Real.tanh 1 1 X₀ f₀ y) ∧
          ContDiff ℝ ⊤
            (fun y ↦ evalScreenedPILNOScalar screenedPoissonPILNOArch Real.tanh 1 1 15 X₀ f₀ y) ∧
          ContDiff ℝ ⊤ (fun y ↦
            evalDarcyPILNOScalar darcyPILNOArch Real.tanh 1 1 darcyAffineConductivity X₀ f₀ y) ∧
          (∀ y : EuclideanSpace ℝ (Fin 2),
            evalPILNO poissonPILNOArch Real.tanh 1 1 X₀ f₀ y =
              poissonPILNOArch.decoderChain.realize Real.tanh fun s ↦
                ∑ i : Fin 2,
                  lowRankKernel
                    (fun x ↦ (poissonPILNOArch.psiChain ⟨6, by omega⟩).realize Real.tanh x.ofLp)
                    (fun x ↦ (poissonPILNOArch.phiChain ⟨6, by omega⟩).realize Real.tanh x.ofLp)
                    y (X₀ i) *
                  encodeLatentUpTo poissonPILNOArch Real.tanh 1 1 X₀ f₀ 6 le_rfl i s)) ∧
      Fintype.card DarcyBSplineIdx = 64 ∧ (∀ idx, darcySampleBeta idx ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∀ x ∈ closedUnitBox2D, darcyBSplineConductivity darcySampleBeta x ∈ Set.Ioo (1 / 5 : ℝ) 1) ∧
      (∃ x ∈ closedUnitBox2D, ∃ y ∈ closedUnitBox2D,
        darcyBSplineConductivity darcySampleBeta x ≠ darcyBSplineConductivity darcySampleBeta y) ∧
      MeasureTheory.eLpNorm (darcyBSplineConductivity darcySampleBeta) ⊤
          (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (4 / 5) ∧
      (∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
        TauCeti.PDE.IsWeakSolutionDirichlet
          (fun x ↦ darcyBSplineConductivity darcySampleBeta x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((memLp_darcyBSplineSource darcySampleBeta).toLp
            (darcyBSplineSource darcySampleBeta)) u) ∧
      (∃! u : TauCeti.W1p0 MeasureTheory.volume openUnitBox2D 2,
        TauCeti.PDE.IsWeakSolutionDirichlet
          (fun x ↦ darcyAffineConductivity x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (memLp_darcyStructuredSource.toLp darcyStructuredSource) u) ∧
      TauCeti.W1p.value (screenedPoissonSolutionOp 15 (by norm_num)
          ((memLp_sinModalSource 2).toLp (sinModalSource 2)) :
          TauCeti.W1p MeasureTheory.volume openUnitBox2D 2)
        =ᵐ[MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))]
          sinScreenedPoissonSol 2 15 ∧
      (∃ (Y₀ Yb₀ : ∀ _ : Fin 3, Fin 2 → EuclideanSpace ℝ (Fin 2)),
         (∀ i m, Y₀ i m ∈ openUnitBox2D) ∧ Y₀ 0 0 ≠ Y₀ 0 1 ∧
         (∀ i m, Yb₀ i m ∈ boundaryUnitBox2D) ∧ Yb₀ 0 0 ≠ Yb₀ 0 1 ∧
         (∀ step : ℕ,
           batchPILoss (penaltySchedule defaultInitialPenalty step) poissonOp
             (fun i ↦ sinModalSource (![2, 4, 6] i)) Y₀ Yb₀
             (fun i ↦ sinPoissonSol (![2, 4, 6] i)) = 0 ∧
           paramBatchPILoss (penaltySchedule defaultInitialPenalty step)
             (fun i ↦ screenedPoissonOp (![(0 : ℝ), 15, 30] i)) (fun _ ↦ sinModalSource 2) Y₀ Yb₀
             (fun i ↦ sinScreenedPoissonSol 2 (![(0 : ℝ), 15, 30] i)) = 0)) := by
  have hprob := isProbabilityMeasure_uniformMeasureOn
    (by rw [volume_closedUnitBox2D]; exact zero_lt_one)
    (by rw [volume_closedUnitBox2D]; exact ENNReal.one_ne_top)
  obtain ⟨hβ_Ioo, hβ_0, hβ_corner⟩ := darcyBSplineConductivity_darcySampleBeta
  have hdarcy_pipe := existsUnique_weakDarcy_bspline hβ_Ioo darcySampleBeta
  have hβ_Icc : ∀ idx, darcySampleBeta idx ∈ Set.Icc (2 / 5 : ℝ) (4 / 5) := fun idx ↦ by
    rw [darcySampleBeta_def]; split_ifs <;> constructor <;> norm_num
  have hlinf : MeasureTheory.eLpNorm (darcyBSplineConductivity darcySampleBeta) ⊤
      (MeasureTheory.volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal (4 / 5) := by
    have hsub : (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        closedBox (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      rw [closedBox_half_eq_closedUnitBox2D]; exact openUnitBox2D_subset_closedUnitBox2D
    rw [← show max |(2 / 5 : ℝ)| |(4 / 5 : ℝ)| = 4 / 5 by norm_num,
      funext (darcyBSplineConductivity_def darcySampleBeta)]
    exact eLpNorm_top_evalBSplineAnsatz_le (by decide : 1 ≤ 3) half_lt_half hβ_Icc hsub
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedUnitBox2D := by
    rw [mem_closedUnitBox2D_iff]; intro _; norm_num
  have hcorner_mem := (mem_boundaryUnitBox2D_iff.mp cornerHalfPoint_mem_boundaryUnitBox2D).1
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := sampleSensorVals_spec
  let f₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ sinModalSource 2 x
  let Y₀ : ∀ _ : Fin 3, Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ![!₂[(0 : ℝ), 0], !₂[(1 / 4 : ℝ), 0]]
  let Yb₀ : ∀ _ : Fin 3, Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ![!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], !₂[(-1 / 2 : ℝ), 0]]
  have hY₀ : ∀ i m, Y₀ i m ∈ openUnitBox2D := fun _ m ↦ by
    fin_cases m <;> (rw [mem_openUnitBox2D_iff, Fin.forall_fin_two]; norm_num [Y₀])
  have hYb₀ : ∀ i m, Yb₀ i m ∈ boundaryUnitBox2D := fun _ m ↦ by
    fin_cases m
    · exact cornerHalfPoint_mem_boundaryUnitBox2D
    · dsimp only [Yb₀]; rw [mem_boundaryUnitBox2D_iff]
      refine ⟨?_, Or.inl (by norm_num)⟩; rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
  have hY_ne : Y₀ 0 0 ≠ Y₀ 0 1 := fun heq ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq; norm_num [Y₀] at h
  have hYb_ne : Yb₀ 0 0 ≠ Yb₀ 0 1 := fun heq ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq; norm_num [Yb₀] at h
  exact ⟨volumeReal_closedUnitBox2D, hprob, funcFittingPILNOArch_symmParamCount,
    poissonPILNOArch_spec.2.2.2.2.2.1, poissonPILNOArch_spec.2.2.2.2.2.2,
    screenedPoissonPILNOArch_spec.2.2.2.2.2, darcyPILNOArch_spec.2.2.2.2.2.2,
    darcyPILNOArch_spec.2.2.2.2.2.1,
    ⟨sampleSensors2D, f₀, hw1, hw2, hw3, hw4, hw5,
      contDiff_evalPILNOScalar_tanh funcFittingPILNOArch 1 1 sampleSensors2D f₀,
      contDiff_evalPILNOScalar_tanh poissonPILNOArch 1 1 sampleSensors2D f₀,
      contDiff_evalScreenedPILNOScalar_tanh screenedPoissonPILNOArch 1 1 15 sampleSensors2D f₀,
      contDiff_evalDarcyPILNOScalar_darcyAffineConductivity darcyPILNOArch 1 1
        sampleSensors2D f₀,
      fun y ↦ evalPILNO_eq_decoder_kernel_sum poissonPILNOArch (by decide) Real.tanh 1 1
        sampleSensors2D f₀ y⟩,
    card_darcyBSplineIdx, hβ_Ioo, hdarcy_pipe.1,
    ⟨0, h0_mem, !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], hcorner_mem, by rw [hβ_0, hβ_corner]; norm_num⟩,
    hlinf, hdarcy_pipe.2.2, existsUnique_weakDarcy_structuredBenchmark,
    screenedPoissonSolutionOp_sinModalSource_ae_eq ⟨1, rfl⟩ (by decide) (by norm_num),
    ⟨Y₀, Yb₀, hY₀, hY_ne, hYb₀, hYb_ne, fun step ↦
      ⟨(poissonTestBatch_zero_loss Y₀ hYb₀ step).2.2.1,
       (screenedPoissonTestBatch_zero_loss Y₀ hYb₀ step).2.2.1⟩⟩⟩
end ParametricPenaltyAndNonVacuity

end Papers.arxiv_2509_07687

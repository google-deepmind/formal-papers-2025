module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.SemiLagrangian.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# RELift Core Spatial Grid Carriers, Operators, Objectives, and Rollouts

Core spatial grid carriers, restriction operators, semigroup and exponential propagators, Phase 1
and Phase 2 training objectives, autoregressive rollouts, and dataset storage compression scaling
for `arXiv:2509.12220` (`2026-03-13` revision) under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section II (`main.tex:296--465`, Eqs. (4)--(6)),
  Section IV (`main.tex:517--655`), and Section V (`main.tex:1040--1141`, storage compression).
-/

namespace Papers.arxiv_2509_12220

public section

open scoped NNReal

scoped instance instFactPosOfNeZero (n : ℕ) [NeZero n] : Fact (0 < n) :=
  ⟨Nat.pos_of_ne_zero (NeZero.ne n)⟩
scoped instance instFactMulPos {H W : ℕ} [Fact (0 < H)] [Fact (0 < W)] : Fact (0 < H * W) :=
  ⟨Nat.mul_pos Fact.out Fact.out⟩

/-- Spatial grid field on `Fin N` equipped (for `0 < N`) with the averaged $\ell_1$ norm
$\|v\|_{\ell_1(\mathbb{R}^N)} = N^{-1} \sum_{i=0}^{N-1} |v_i|$. -/
@[ext] structure AvgL1Grid (N : ℕ) where
  ofFn ::
  /-- Underlying coordinate function `Fin N → ℝ` of an `AvgL1Grid N`. -/
  toFn : Fin N → ℝ

namespace AvgL1Grid

instance instCoeFun (N : ℕ) : CoeFun (AvgL1Grid N) (fun _ ↦ Fin N → ℝ) := ⟨AvgL1Grid.toFn⟩
@[simp] theorem ofFn_apply {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : ofFn f i = f i := rfl
@[simp] theorem eta {N : ℕ} (v : AvgL1Grid N) : ofFn v.toFn = v := rfl
theorem ext_iff_apply {N : ℕ} {u v : AvgL1Grid N} : u = v ↔ ∀ i : Fin N, u i = v i :=
  ⟨fun h i ↦ congrArg (fun w : AvgL1Grid N ↦ w i) h, fun h ↦ AvgL1Grid.ext (funext h)⟩

instance instZero (N : ℕ) : Zero (AvgL1Grid N) := ⟨ofFn 0⟩
instance instAdd (N : ℕ) : Add (AvgL1Grid N) := ⟨fun u v ↦ ofFn (u.toFn + v.toFn)⟩
instance instNeg (N : ℕ) : Neg (AvgL1Grid N) := ⟨fun u ↦ ofFn (-u.toFn)⟩
instance instSub (N : ℕ) : Sub (AvgL1Grid N) := ⟨fun u v ↦ ofFn (u.toFn - v.toFn)⟩
instance instSMulNat (N : ℕ) : SMul ℕ (AvgL1Grid N) := ⟨fun n u ↦ ofFn (n • u.toFn)⟩
instance instSMulInt (N : ℕ) : SMul ℤ (AvgL1Grid N) := ⟨fun z u ↦ ofFn (z • u.toFn)⟩
instance instSMulReal (N : ℕ) : SMul ℝ (AvgL1Grid N) := ⟨fun c u ↦ ofFn (c • u.toFn)⟩

@[simp] theorem zero_apply {N : ℕ} (i : Fin N) : (0 : AvgL1Grid N) i = 0 := rfl
@[simp] theorem add_apply {N : ℕ} (u v : AvgL1Grid N) (i : Fin N) : (u + v) i = u i + v i := rfl
@[simp] theorem neg_apply {N : ℕ} (u : AvgL1Grid N) (i : Fin N) : (-u) i = -u i := rfl
@[simp] theorem sub_apply {N : ℕ} (u v : AvgL1Grid N) (i : Fin N) : (u - v) i = u i - v i := rfl
@[simp] theorem smul_apply {N : ℕ} (c : ℝ) (u : AvgL1Grid N) (i : Fin N) :
    (c • u) i = c * u i := rfl

instance instAddCommGroup (N : ℕ) : AddCommGroup (AvgL1Grid N) :=
  Function.Injective.addCommGroup toFn (fun _ _ ↦ AvgL1Grid.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule (N : ℕ) : Module ℝ (AvgL1Grid N) :=
  Function.Injective.module ℝ ⟨⟨toFn, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AvgL1Grid.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `AvgL1Grid N` and `Fin N → ℝ`. -/
@[expose] def linearEquivPi (N : ℕ) : AvgL1Grid N ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun := toFn; invFun := ofFn; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

instance instFiniteDimensional (N : ℕ) : FiniteDimensional ℝ (AvgL1Grid N) :=
  Module.Finite.equiv (linearEquivPi N).symm

noncomputable instance instNormedAddCommGroup (N : ℕ) [Fact (0 < N)] :
    NormedAddCommGroup (AvgL1Grid N) where
  norm v := (N : ℝ)⁻¹ * ∑ i : Fin N, |v i|
  dist u v := (N : ℝ)⁻¹ * ∑ i : Fin N, |u i - v i|
  dist_self u := by simp
  dist_comm u v := by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  dist_triangle u v w := by
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _
  eq_of_dist_eq_zero {u v} h := by
    rw [mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_pos.mpr Fact.out).ne')] at h; ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ abs_nonneg _).mp h i (Finset.mem_univ i)))
  dist_eq u v := by
    simp only [add_apply, neg_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm, sub_eq_neg_add]

@[simp, grind =] theorem norm_def {N : ℕ} [Fact (0 < N)] (v : AvgL1Grid N) :
    ‖v‖ = (N : ℝ)⁻¹ * ∑ i : Fin N, |v i| := rfl
theorem dist_eq {N : ℕ} [Fact (0 < N)] (u v : AvgL1Grid N) :
    dist u v = (N : ℝ)⁻¹ * ∑ i : Fin N, |u i - v i| := rfl

noncomputable instance instNormedSpace (N : ℕ) [Fact (0 < N)] : NormedSpace ℝ (AvgL1Grid N) where
  norm_smul_le c v := by
    simp only [norm_def, Real.norm_eq_abs, smul_apply, abs_mul, ← Finset.mul_sum]; linarith

/-- Linear equivalence between `AvgL1Grid N` and `PiLp 1 (fun _ : Fin N ↦ ℝ)`. -/
@[expose] def linearEquivPiLp1 (N : ℕ) : AvgL1Grid N ≃ₗ[ℝ] PiLp 1 (fun _ : Fin N ↦ ℝ) where
  toFun v := WithLp.toLp 1 v.toFn; invFun x := ofFn x.ofLp
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Continuous linear equivalence between `AvgL1Grid N` and `PiLp 1 (fun _ : Fin N ↦ ℝ)`. -/
@[expose] noncomputable def toPiLp1 (N : ℕ) [Fact (0 < N)] :
    AvgL1Grid N ≃L[ℝ] PiLp 1 (fun _ : Fin N ↦ ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((linearEquivPiLp1 N).toLinearMap.mkContinuous (N : ℝ) fun v ↦ by
      rw [PiLp.norm_eq_of_L1, norm_def, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_pos.mpr Fact.out).ne', one_mul]
      exact (Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _).le)
    ((linearEquivPiLp1 N).symm.toLinearMap.mkContinuous (N : ℝ)⁻¹ fun x ↦ by
      rw [norm_def, PiLp.norm_eq_of_L1]; exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun _ _ ↦ (Real.norm_eq_abs _).ge) (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem toPiLp1_apply {N : ℕ} [Fact (0 < N)] (v : AvgL1Grid N) (i : Fin N) :
    (toPiLp1 N v).ofLp i = v i := rfl
@[simp] theorem toPiLp1_symm_apply {N : ℕ} [Fact (0 < N)]
    (x : PiLp 1 (fun _ : Fin N ↦ ℝ)) (i : Fin N) :
    (toPiLp1 N).symm x i = x.ofLp i := rfl
theorem norm_eq_toPiLp1 {N : ℕ} [Fact (0 < N)] (v : AvgL1Grid N) :
    ‖v‖ = (N : ℝ)⁻¹ * ‖toPiLp1 N v‖ := by
  rw [norm_def v, PiLp.norm_eq_of_L1 (toPiLp1 N v)]
  simp only [toPiLp1_apply, Real.norm_eq_abs]

instance instCompleteSpace (N : ℕ) [Fact (0 < N)] : CompleteSpace (AvgL1Grid N) :=
  FiniteDimensional.completeSpace ℝ (AvgL1Grid N)
instance instProperSpace (N : ℕ) [Fact (0 < N)] : ProperSpace (AvgL1Grid N) :=
  FiniteDimensional.proper ℝ (AvgL1Grid N)
instance instSecondCountableTopology (N : ℕ) [Fact (0 < N)] :
    SecondCountableTopology (AvgL1Grid N) := (toPiLp1 N).toHomeomorph.secondCountableTopology
noncomputable instance instMeasurableSpace (N : ℕ) [Fact (0 < N)] :
    MeasurableSpace (AvgL1Grid N) := borel (AvgL1Grid N)
instance instBorelSpace (N : ℕ) [Fact (0 < N)] : BorelSpace (AvgL1Grid N) := ⟨rfl⟩

/-- Flatten a 2D $H \times W$ matrix into `AvgL1Grid (H * W)` via `finProdFinEquiv.symm`. -/
@[expose] def ofMatrix {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ) : AvgL1Grid (H * W) :=
  ofFn fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
theorem ofMatrix_def {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ) :
    ofMatrix M = ofFn fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
@[simp] theorem ofMatrix_apply {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ) (k : Fin (H * W)) :
    ofMatrix M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
theorem ofMatrix_finProdFinEquiv {H W : ℕ} (M : Matrix (Fin H) (Fin W) ℝ)
    (i : Fin H) (j : Fin W) : ofMatrix M (finProdFinEquiv (i, j)) = M i j := by
  rw [ofMatrix_apply, Equiv.symm_apply_apply]

/-- The averaged $\ell_1$ norm of a flattened $H \times W$ lattice field equals
$(H W)^{-1} \sum_{i=1}^H \sum_{j=1}^W |M_{ij}|$. -/
theorem norm_ofMatrix {H W : ℕ} [Fact (0 < H)] [Fact (0 < W)] (M : Matrix (Fin H) (Fin W) ℝ) :
    ‖ofMatrix M‖ = ((H : ℝ) * (W : ℝ))⁻¹ * ∑ i : Fin H, ∑ j : Fin W, |M i j| := by
  rw [norm_def, Nat.cast_mul]; congr 1
  rw [← finProdFinEquiv.sum_comp (fun k ↦ |ofMatrix M k|), Fintype.sum_prod_type]
  simp only [ofMatrix_finProdFinEquiv]

end AvgL1Grid

/-- Underlying linear map of spatial point-sampling along an injection `ι : Fin N_c ↪ Fin N_f`. -/
@[expose] def subsampleLM {N_c N_f : ℕ} (ι : Fin N_c ↪ Fin N_f) :
    AvgL1Grid N_f →ₗ[ℝ] AvgL1Grid N_c where
  toFun v := AvgL1Grid.ofFn fun i ↦ v (ι i); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Continuous linear spatial restriction operator `AvgL1Grid N_f →L[ℝ] AvgL1Grid N_c`. -/
@[expose] noncomputable def subsampleCLM {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (ι : Fin N_c ↪ Fin N_f) : AvgL1Grid N_f →L[ℝ] AvgL1Grid N_c :=
  (subsampleLM ι).mkContinuous ((N_f : ℝ) / (N_c : ℝ)) fun v ↦ by
    have hNc : (0 : ℝ) < N_c := Nat.cast_pos.mpr Fact.out
    have hNf : (0 : ℝ) < N_f := Nat.cast_pos.mpr Fact.out
    have hsub : ∑ i : Fin N_c, |v (ι i)| ≤ ∑ j : Fin N_f, |v j| := by
      rw [← Finset.sum_map Finset.univ ι (fun j ↦ |v j|)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    calc ‖subsampleLM ι v‖ = (N_c : ℝ)⁻¹ * ∑ i : Fin N_c, |v (ι i)| := rfl
      _ ≤ (N_c : ℝ)⁻¹ * ∑ j : Fin N_f, |v j| :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hNc.le)
      _ = ((N_f : ℝ) / (N_c : ℝ)) * ((N_f : ℝ)⁻¹ * ∑ j : Fin N_f, |v j|) := by field_simp

@[simp] theorem subsampleCLM_apply {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (ι : Fin N_c ↪ Fin N_f) (v : AvgL1Grid N_f) (i : Fin N_c) : subsampleCLM ι v i = v (ι i) := rfl

/-- Exact induced operator norm of spatial point-sampling between averaged $\ell_1$ spaces:
$\|P\| = N_f / N_c$. -/
theorem norm_subsampleCLM {N_c N_f : ℕ} [Fact (0 < N_c)] [Fact (0 < N_f)]
    (ι : Fin N_c ↪ Fin N_f) :
    ‖subsampleCLM ι‖ = (N_f : ℝ) / (N_c : ℝ) := by
  have hNc : (0 : ℝ) < N_c := Nat.cast_pos.mpr Fact.out
  have hNf : (0 : ℝ) < N_f := Nat.cast_pos.mpr Fact.out
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (div_nonneg hNf.le hNc.le) _
  · let i₀ : Fin N_c := ⟨0, Fact.out⟩
    let e : AvgL1Grid N_f := AvgL1Grid.ofFn fun j ↦ if j = ι i₀ then 1 else 0
    have he_norm : ‖e‖ = (N_f : ℝ)⁻¹ := by simp [e, AvgL1Grid.norm_def, apply_ite abs]
    have hPe_norm : ‖subsampleCLM ι e‖ = (N_c : ℝ)⁻¹ := by
      simp [e, AvgL1Grid.norm_def, ι.injective.eq_iff, apply_ite abs]
    have hbound := (subsampleCLM ι).le_opNorm e
    rw [he_norm, hPe_norm] at hbound
    rw [div_le_iff₀ hNc]
    calc
      (N_f : ℝ) = (N_c : ℝ)⁻¹ * (N_f : ℝ) * (N_c : ℝ) := by field_simp
      _ ≤ (‖subsampleCLM ι‖ * (N_f : ℝ)⁻¹) * (N_f : ℝ) * (N_c : ℝ) := by gcongr
      _ = ‖subsampleCLM ι‖ * (N_c : ℝ) := by field_simp

/-- Coordinate embedding for uniform $s$-stride decimation of an $(s H_c) \times (s W_c)$ grid. -/
@[expose] def stride2DEmb (s H_c W_c : ℕ) [Fact (0 < s)] :
    Fin (H_c * W_c) ↪ Fin ((s * H_c) * (s * W_c)) where
  toFun k := let p := finProdFinEquiv.symm k
    finProdFinEquiv (⟨s * p.1.1, Nat.mul_lt_mul_of_pos_left p.1.2 Fact.out⟩,
      ⟨s * p.2.1, Nat.mul_lt_mul_of_pos_left p.2.2 Fact.out⟩)
  inj' k₁ k₂ h := by
    have hs : 0 < s := Fact.out; have hp := finProdFinEquiv.injective h
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at hp
    exact finProdFinEquiv.symm.injective (Prod.ext
      (Fin.ext (Nat.mul_left_cancel hs hp.1)) (Fin.ext (Nat.mul_left_cancel hs hp.2)))

/-- Coordinate evaluation of `stride2DEmb`. -/
theorem stride2DEmb_apply (s H_c W_c : ℕ) [Fact (0 < s)] (k : Fin (H_c * W_c)) :
    stride2DEmb s H_c W_c k =
      finProdFinEquiv
        (⟨s * (finProdFinEquiv.symm k).1.1,
            Nat.mul_lt_mul_of_pos_left (finProdFinEquiv.symm k).1.2 Fact.out⟩,
         ⟨s * (finProdFinEquiv.symm k).2.1,
            Nat.mul_lt_mul_of_pos_left (finProdFinEquiv.symm k).2.2 Fact.out⟩) := rfl

/-- Uniform 2D $s$-stride spatial decimation operator on `AvgL1Grid`. -/
@[expose] noncomputable def spatialDecimation2D (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)] :
    AvgL1Grid ((s * H_c) * (s * W_c)) →L[ℝ] AvgL1Grid (H_c * W_c) :=
  subsampleCLM (stride2DEmb s H_c W_c)

/-- Action of `spatialDecimation2D` on a 2D matrix subsamples every $s$-th row and column. -/
theorem spatialDecimation2D_ofMatrix (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)]
    (M : Matrix (Fin (s * H_c)) (Fin (s * W_c)) ℝ) :
    spatialDecimation2D s H_c W_c (AvgL1Grid.ofMatrix M) =
      AvgL1Grid.ofMatrix (Matrix.of fun i j ↦
        M ⟨s * i.1, Nat.mul_lt_mul_of_pos_left i.2 Fact.out⟩
          ⟨s * j.1, Nat.mul_lt_mul_of_pos_left j.2 Fact.out⟩) := by
  ext k; simp [spatialDecimation2D, stride2DEmb]

/-- Exact induced operator norm of 2D uniform $s$-stride spatial decimation is $s^2$. -/
theorem norm_spatialDecimation2D (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)] :
    ‖spatialDecimation2D s H_c W_c‖ = (s : ℝ) ^ 2 := by
  have hHc : (0 : ℝ) < H_c := Nat.cast_pos.mpr Fact.out
  have hWc : (0 : ℝ) < W_c := Nat.cast_pos.mpr Fact.out
  rw [spatialDecimation2D, norm_subsampleCLM]; push_cast; field_simp

/-- Pointwise spatial sampling of `u : Ω → ℝ` at collocation nodes `pts : Fin N → Ω`. -/
@[expose] def gridSample {Ω : Type*} {N : ℕ} (pts : Fin N → Ω) (u : Ω → ℝ) : AvgL1Grid N :=
  AvgL1Grid.ofFn (fun i ↦ u (pts i))
@[simp] theorem gridSample_apply {Ω : Type*} {N : ℕ} (pts : Fin N → Ω) (u : Ω → ℝ) (i : Fin N) :
    gridSample pts u i = u (pts i) := rfl

/-- Uniform 0-based $H \times W$ collocation nodes on the unit square $[0, 1)^2$. -/
@[expose] noncomputable def unitSquareGridPts (H W : ℕ) : Fin (H * W) → ℝ × ℝ := fun k ↦
  let p := finProdFinEquiv.symm k
  (NumericalAnalysis.periodicGridNode 1 H p.1, NumericalAnalysis.periodicGridNode 1 W p.2)
@[simp] theorem unitSquareGridPts_apply (H W : ℕ) (k : Fin (H * W)) :
    unitSquareGridPts H W k =
      (NumericalAnalysis.periodicGridNode 1 H (finProdFinEquiv.symm k).1,
       NumericalAnalysis.periodicGridNode 1 W (finProdFinEquiv.symm k).2) := rfl

/-- Coarse-grid sampling at `unitSquareGridPts H_c W_c` coincides with $s$-stride decimation of
fine-grid sampling at `unitSquareGridPts (s * H_c) (s * W_c)` ($P u_f = u_c$). -/
theorem spatialDecimation2D_gridSample_unitSquareGridPts (s H_c W_c : ℕ)
    [Fact (0 < s)] [Fact (0 < H_c)] [Fact (0 < W_c)] (u : ℝ × ℝ → ℝ) :
    spatialDecimation2D s H_c W_c
        (gridSample (unitSquareGridPts (s * H_c) (s * W_c)) u) =
      gridSample (unitSquareGridPts H_c W_c) u := by
  ext k
  simp only [spatialDecimation2D, subsampleCLM_apply, gridSample_apply, unitSquareGridPts_apply,
    stride2DEmb_apply, Equiv.symm_apply_apply, NumericalAnalysis.periodicGridNode_apply]
  have hs : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fact.out : 0 < s)).ne'
  congr 1; refine Prod.ext ?_ ?_ <;> (push_cast; field_simp [hs])

/-- One-step linear evolution propagator $\exp(\Delta t \, L)$ on a real normed vector space `E`. -/
@[expose] noncomputable def expPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (dt : ℝ) : E →L[ℝ] E := NormedSpace.exp (dt • L)
theorem expPropagator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (dt : ℝ) : expPropagator L dt = NormedSpace.exp (dt • L) := rfl

/-- At zero time step, the operator-exponential propagator is the identity `1`. -/
@[simp, grind =]
theorem expPropagator_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : expPropagator L 0 = 1 := by
  rw [expPropagator_def, zero_smul, NormedSpace.exp_zero]

/-- Semigroup law for `expPropagator`: advancing by `dt₁ + dt₂` equals composing steps `dt₁`
and `dt₂`. -/
theorem expPropagator_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (dt₁ dt₂ : ℝ) :
    expPropagator L (dt₁ + dt₂) = expPropagator L dt₁ * expPropagator L dt₂ := by
  let instRat : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  rw [expPropagator_def, expPropagator_def, expPropagator_def, add_smul]
  exact @NormedSpace.exp_add_of_commute (E →L[ℝ] E) _ instRat _ _ _
    (((Commute.refl L).smul_left dt₁).smul_right dt₂)

/-- Strongly continuous semigroup on a Banach space `E` generated by a bounded operator `L` via
`TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded`. -/
@[expose] noncomputable def semigroupOfBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) : TauCeti.Semigroups.StronglyContinuousSemigroup E :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L

/-- For nonnegative time steps `0 ≤ dt`, `expPropagator L dt` agrees with
`(semigroupOfBounded L).realOperator dt`. -/
theorem expPropagator_eq_semigroupOfBounded_realOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {dt : ℝ} (hdt : 0 ≤ dt) :
    expPropagator L dt = (semigroupOfBounded L).realOperator dt :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg L hdt).symm

/-- The exponential-propagator orbit `t ↦ expPropagator L t u₀` is a classical solution of the
abstract Cauchy problem for `(semigroupOfBounded L).generator` with initial value `u₀`. -/
theorem isClassicalSolution_expPropagator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (u₀ : E) :
    TauCeti.Semigroups.IsClassicalSolution (semigroupOfBounded L).generator u₀
      (fun t ↦ expPropagator L t u₀) := by
  have hmem : u₀ ∈ (semigroupOfBounded L).domain := by
    rw [semigroupOfBounded,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_domain_eq_top]
    trivial
  have hsol := (semigroupOfBounded L).isClassicalSolution_realOperator ⟨u₀, hmem⟩
  rw [TauCeti.Semigroups.isClassicalSolution_iff] at hsol ⊢
  rcases hsol with ⟨h0, u', hu'_cont, hu'⟩
  have heq : ∀ s ∈ Set.Ici (0 : ℝ),
      expPropagator L s u₀ = (semigroupOfBounded L).realOperator s u₀ :=
    fun s hs ↦ congrArg (· u₀) (expPropagator_eq_semigroupOfBounded_realOperator L hs)
  refine ⟨(heq 0 le_rfl).trans h0, u', hu'_cont, fun t ht ↦ ?_⟩
  obtain ⟨hut, hderiv, heq'⟩ := hu' t ht
  have hut' : expPropagator L t u₀ ∈ (semigroupOfBounded L).generator.domain := by
    rwa [heq t ht]
  refine ⟨hut', hderiv.congr heq (heq t ht), ?_⟩
  have hsub : (⟨expPropagator L t u₀, hut'⟩ : (semigroupOfBounded L).generator.domain) =
      ⟨(semigroupOfBounded L).realOperator t u₀, hut⟩ :=
    Subtype.ext (heq t ht)
  rw [hsub]
  exact heq'

/-- For every real time `t`, the exponential-propagator orbit `s ↦ expPropagator L s u₀` is
differentiable at `t` with derivative `L (expPropagator L t u₀)`. -/
theorem hasDerivAt_expPropagator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (u₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expPropagator L s u₀) (L (expPropagator L t u₀)) t := by
  have h := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t u₀)
  rw [mul_apply_eq_comp, map_zero, add_zero] at h
  simp only [expPropagator_def]
  exact h

/-- Super-resolution reconstruction training objective over `K + 1` snapshots. -/
@[expose] noncomputable def phase1Loss {U_c U_f : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (u_c : Fin (K + 1) → U_c) (u_f : Fin (K + 1) → U_f) (N_θ : U_c → U_f) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin (K + 1), ‖u_f i - N_θ (u_c i)‖
theorem phase1Loss_def {U_c U_f : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (u_c : Fin (K + 1) → U_c) (u_f : Fin (K + 1) → U_f) (N_θ : U_c → U_f) :
    phase1Loss K u_c u_f N_θ = (K : ℝ)⁻¹ * ∑ i : Fin (K + 1), ‖u_f i - N_θ (u_c i)‖ := rfl

/-- The super-resolution reconstruction loss is always nonnegative. -/
theorem phase1Loss_nonneg {U_c U_f : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (u_c : Fin (K + 1) → U_c) (u_f : Fin (K + 1) → U_f) (N_θ : U_c → U_f) :
    0 ≤ phase1Loss K u_c u_f N_θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (u_f i - N_θ (u_c i)))

/-- For `0 < K` on a normed space `U_f`, `phase1Loss` vanishes if and only if `N_θ` reconstructs
every fine snapshot exactly from its paired coarse snapshot. -/
theorem phase1Loss_eq_zero_iff {U_c U_f : Type*} [NormedAddCommGroup U_f]
    {K : ℕ} (hK : 0 < K) (u_c : Fin (K + 1) → U_c) (u_f : Fin (K + 1) → U_f) (N_θ : U_c → U_f) :
    phase1Loss K u_c u_f N_θ = 0 ↔ ∀ i : Fin (K + 1), u_f i = N_θ (u_c i) := by
  have hKne : (K : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hK).ne'
  rw [phase1Loss_def, mul_eq_zero, or_iff_right hKne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp [sub_eq_zero]

/-- Concrete witness demonstrating that super-resolution lifting and one-step propagation do not
commute in general on `AvgL1Grid 2` and `AvgL1Grid 4`, including for semi-discrete exponential
propagators `expPropagator L_c dt` and `expPropagator L_f dt`. -/
theorem exists_lift_propagator_noncomm :
    ∃ (P_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2) (P_f : AvgL1Grid 4 →L[ℝ] AvgL1Grid 4)
      (N_θ : AvgL1Grid 2 → AvgL1Grid 4) (u_c : AvgL1Grid 2),
      N_θ (P_c u_c) ≠ P_f (N_θ u_c) := by
  let shift2 : AvgL1Grid 2 →ₗ[ℝ] AvgL1Grid 2 :=
    { toFun := fun w ↦ AvgL1Grid.ofFn ![w 1, w 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> rfl }
  let shift4 : AvgL1Grid 4 →ₗ[ℝ] AvgL1Grid 4 :=
    { toFun := fun v ↦ AvgL1Grid.ofFn ![v 1, v 2, v 3, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> rfl }
  refine ⟨shift2.toContinuousLinearMap, shift4.toContinuousLinearMap,
    fun w ↦ AvgL1Grid.ofFn ![w 0, w 0, w 1, w 1], AvgL1Grid.ofFn ![1, 0], ?_⟩
  intro h
  have h0 := congrArg (fun v : AvgL1Grid 4 ↦ v 0) h
  norm_num [shift2, shift4] at h0

/-- Witness demonstrating non-commutativity `(N_θ ∘ expPropagator L_c dt)[u_c] ≠
(expPropagator L_f dt ∘ N_θ)[u_c]` for semi-discrete generators `L_c = 0` and `L_f = id` at
`dt = 1` on `AvgL1Grid 2` and `AvgL1Grid 4`. -/
theorem exists_expPropagator_lift_noncomm :
    ∃ (L_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2) (L_f : AvgL1Grid 4 →L[ℝ] AvgL1Grid 4)
      (N_θ : AvgL1Grid 2 → AvgL1Grid 4) (u_c : AvgL1Grid 2),
      N_θ (expPropagator L_c 1 u_c) ≠ expPropagator L_f 1 (N_θ u_c) := by
  let L_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2 := 0
  let L_f : AvgL1Grid 4 →L[ℝ] AvgL1Grid 4 := ContinuousLinearMap.id ℝ (AvgL1Grid 4)
  let N_θ : AvgL1Grid 2 → AvgL1Grid 4 := fun w ↦ AvgL1Grid.ofFn ![w 0, w 0, w 1, w 1]
  let u_c : AvgL1Grid 2 := AvgL1Grid.ofFn ![1, 0]
  refine ⟨L_c, L_f, N_θ, u_c, ?_⟩
  have hc : expPropagator L_c 1 u_c = u_c := by
    simp [expPropagator_def, L_c]
  rw [hc]
  intro heq
  have h1 : N_θ u_c 0 = 1 := rfl
  have h0' : expPropagator L_f 1 (N_θ u_c) 0 = 1 := by rw [← heq]; exact h1
  have hpow : ∀ k : ℕ, L_f ^ k = L_f := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      change L_f ^ k * L_f = L_f
      rw [ih]; rfl
  have hhas : HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℝ)⁻¹ • L_f)
      (NormedSpace.exp L_f - (1 + L_f)) := by
    have h0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • L_f ^ n)) (NormedSpace.exp L_f) :=
      (NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℝ) L_f (Metric.mem_eball.mpr
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact ENNReal.coe_lt_top))).congr_fun
        fun n ↦ by simp [NormedSpace.expSeries_apply_eq]
    have h1 := (hasSum_nat_add_iff' 2 (f := fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • L_f ^ n))).mpr h0
    have hsum2 : (∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • L_f ^ i)) = 1 + L_f := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at h1
    exact h1.congr_fun fun n ↦ by rw [hpow (n + 2)]
  have hnorm_op : ‖NormedSpace.exp L_f - (1 + L_f)‖ ≤ 3 / 4 := by
    have hLf : ‖L_f‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hgeom : ∀ n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • L_f‖ ≤ (1 / 3 : ℝ) ^ n * (1 / 2) := by
      intro n
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hfac : 2 * 3 ^ n ≤ (n + 2).factorial := by
        induction n with
        | zero => decide
        | succ k ih => rw [Nat.factorial_succ, pow_succ]; nlinarith
      have hfacR : (2 : ℝ) * (3 : ℝ) ^ n ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast hfac
      have hinv : (((n + 2).factorial : ℝ))⁻¹ ≤ ((2 : ℝ) * (3 : ℝ) ^ n)⁻¹ :=
        inv_anti₀ (by positivity) hfacR
      calc
        (((n + 2).factorial : ℝ))⁻¹ * ‖L_f‖
            ≤ ((2 : ℝ) * (3 : ℝ) ^ n)⁻¹ * 1 := mul_le_mul hinv hLf (norm_nonneg _) (by positivity)
        _ = (1 / 3 : ℝ) ^ n * (1 / 2) := by rw [one_div_pow]; ring
    have hs2 : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * (1 / 2)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    refine (hhas.norm_le_of_bounded hs2.hasSum hgeom).trans ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hnu : ‖N_θ u_c‖ = 1 / 2 := by
    rw [AvgL1Grid.norm_def, Fin.sum_univ_four]
    simp [N_θ, u_c]; norm_num
  have hnorm : ‖expPropagator L_f 1 (N_θ u_c) - (2 : ℝ) • N_θ u_c‖ ≤ 3 / 8 := by
    have h12 : (1 + L_f) (N_θ u_c) = (2 : ℝ) • N_θ u_c := by
      ext i; simp [L_f]; ring
    have hsub : expPropagator L_f 1 (N_θ u_c) - (2 : ℝ) • N_θ u_c =
        (NormedSpace.exp L_f - (1 + L_f)) (N_θ u_c) := by
      rw [expPropagator_def, one_smul, sub_apply, h12]
    rw [hsub]
    calc
      ‖(NormedSpace.exp L_f - (1 + L_f)) (N_θ u_c)‖
          ≤ ‖NormedSpace.exp L_f - (1 + L_f)‖ * ‖N_θ u_c‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (3 / 4) * (1 / 2) := by rw [hnu]; exact mul_le_mul_of_nonneg_right hnorm_op (by norm_num)
      _ = 3 / 8 := by norm_num
  have hlhs : ‖expPropagator L_f 1 (N_θ u_c) - (2 : ℝ) • N_θ u_c‖ = 1 / 2 := by
    rw [← heq, show N_θ u_c - (2 : ℝ) • N_θ u_c = (-1 : ℝ) • N_θ u_c by ext i; simp; ring,
      norm_smul, norm_neg, norm_one, one_mul, hnu]
  linarith [hlhs, hnorm]

/-- Effective fine-grid one-step propagator `N_θ ∘ P_c ∘ P`. -/
@[expose] def effectivePropagator {U_f U_c : Type*} (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u : U_f) : U_f := N_θ (P_c (P u))
theorem effectivePropagator_def {U_f U_c : Type*} (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) : effectivePropagator N_θ P_c P = N_θ ∘ P_c ∘ P := rfl
@[simp, grind =] theorem effectivePropagator_apply {U_f U_c : Type*} (N_θ : U_c → U_f)
    (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    effectivePropagator N_θ P_c P u = N_θ (P_c (P u)) := rfl

/-- Composing a `C_P`-Lipschitz restriction `P`, an `L_c`-Lipschitz coarse propagator `P_c`,
and an `L_N`-Lipschitz neural lift `N_θ` yields an `(L_N * L_c * C_P)`-Lipschitz effective
fine-grid propagator. -/
theorem lipschitzWith_effectivePropagator {U_f U_c : Type*}
    [PseudoMetricSpace U_f] [PseudoMetricSpace U_c]
    {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c} {L_N L_c C_P : ℝ≥0}
    (hN : LipschitzWith L_N N_θ) (hc : LipschitzWith L_c P_c) (hP : LipschitzWith C_P P) :
    LipschitzWith (L_N * L_c * C_P) (effectivePropagator N_θ P_c P) := by
  rw [effectivePropagator_def, mul_assoc]; exact hN.comp (hc.comp hP)

/-- Fine-tuning training objective comparing `P_f` against `effectivePropagator N_θ P_c P`. -/
@[expose] noncomputable def phase2Loss {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u_f : Fin (K + 1) → U_f) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin (K + 1), ‖P_f (u_f i) - effectivePropagator N_θ P_c P (u_f i)‖
theorem phase2Loss_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u_f : Fin (K + 1) → U_f) :
    phase2Loss K P_f N_θ P_c P u_f =
      (K : ℝ)⁻¹ * ∑ i : Fin (K + 1), ‖P_f (u_f i) - effectivePropagator N_θ P_c P (u_f i)‖ := rfl

/-- The effective-propagator fine-tuning loss is always nonnegative. -/
theorem phase2Loss_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u_f : Fin (K + 1) → U_f) : 0 ≤ phase2Loss K P_f N_θ P_c P u_f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- For `0 < K` on a normed space `U_f`, `phase2Loss` vanishes if and only if the effective
propagator matches `P_f` on every training snapshot `u_f i`. -/
theorem phase2Loss_eq_zero_iff {U_f U_c : Type*} [NormedAddCommGroup U_f]
    {K : ℕ} (hK : 0 < K) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u_f : Fin (K + 1) → U_f) :
    phase2Loss K P_f N_θ P_c P u_f = 0 ↔
      ∀ i : Fin (K + 1), P_f (u_f i) = effectivePropagator N_θ P_c P (u_f i) := by
  have hKne : (K : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hK).ne'
  rw [phase2Loss_def, mul_eq_zero, or_iff_right hKne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp [sub_eq_zero]

/-- Autoregressive $m$-step rollout iterating `Φ` from initial state `u₀`. -/
@[expose] def rollout {U : Type*} (Φ : U → U) (u₀ : U) (m : ℕ) : U := Φ^[m] u₀
theorem rollout_def {U : Type*} (Φ : U → U) (u₀ : U) (m : ℕ) : rollout Φ u₀ m = Φ^[m] u₀ := rfl
@[simp, grind =] theorem rollout_zero {U : Type*} (Φ : U → U) (u₀ : U) : rollout Φ u₀ 0 = u₀ := rfl
@[simp, grind =] theorem rollout_succ {U : Type*} (Φ : U → U) (u₀ : U) (m : ℕ) :
    rollout Φ u₀ (m + 1) = Φ (rollout Φ u₀ m) := Function.iterate_succ_apply' Φ m u₀

/-- Rollout semigroup identity over horizon sums `m + n`. -/
theorem rollout_add {U : Type*} (Φ : U → U) (u₀ : U) (m n : ℕ) :
    rollout Φ u₀ (m + n) = rollout Φ (rollout Φ u₀ n) m :=
  Function.iterate_add_apply Φ m n u₀

/-- Dataset storage compression ratio comparing coarse trajectories plus weights against fine. -/
@[expose] noncomputable def storageRatio (M_param N_traj N_steps N_c N_f s : ℕ) : ℝ :=
  ((M_param : ℝ) + (N_traj : ℝ) * ((N_steps : ℝ) / (s : ℝ)) * (N_c : ℝ)) /
    ((N_traj : ℝ) * (N_steps : ℝ) * (N_f : ℝ))
theorem storageRatio_def (M_param N_traj N_steps N_c N_f s : ℕ) :
    storageRatio M_param N_traj N_steps N_c N_f s =
      ((M_param : ℝ) + (N_traj : ℝ) * ((N_steps : ℝ) / (s : ℝ)) * (N_c : ℝ)) /
        ((N_traj : ℝ) * (N_steps : ℝ) * (N_f : ℝ)) := rfl

/-- Additive decomposition of `storageRatio` into amortized model-parameter overhead plus the
asymptotic trajectory compression ratio $N_c / (N_f \, s)$. -/
theorem storageRatio_eq_add {M_param N_traj N_steps N_c N_f s : ℕ}
    (h_traj : 0 < N_traj) (h_steps : 0 < N_steps) (h_nf : 0 < N_f) (hs : 0 < s) :
    storageRatio M_param N_traj N_steps N_c N_f s =
      (M_param : ℝ) / ((N_traj : ℝ) * (N_steps : ℝ) * (N_f : ℝ)) +
        (N_c : ℝ) / ((N_f : ℝ) * (s : ℝ)) := by
  have h1 : (N_traj : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_traj).ne'
  have h2 : (N_steps : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_steps).ne'
  have h3 : (N_f : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_nf).ne'
  have h4 : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [storageRatio_def]; field_simp

/-- When positive `s` divides `N_steps` on a nonempty trajectory dataset, `storageRatio` coincides
with the integer coarse-frame count. -/
theorem storageRatio_of_dvd {M_param N_traj N_steps N_c N_f s : ℕ}
    (h_traj : 0 < N_traj) (h_steps : 0 < N_steps) (h_nf : 0 < N_f) (hs : 0 < s)
    (hdvd : s ∣ N_steps) :
    storageRatio M_param N_traj N_steps N_c N_f s =
      ((M_param : ℝ) + (N_traj : ℝ) * ((N_steps / s : ℕ) : ℝ) * (N_c : ℝ)) /
        ((N_traj : ℝ) * (N_steps : ℝ) * (N_f : ℝ)) := by
  rw [storageRatio_eq_add h_traj h_steps h_nf hs]
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := Nat.pos_of_mul_pos_left h_steps
  have h1 : (N_traj : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_traj).ne'
  have h2 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h3 : (N_f : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_nf).ne'
  have h4 : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [Nat.mul_div_cancel_left k hs]; push_cast; field_simp

/-- Pure trajectory storage compression identity: for `M_param = 0` and 2D spatial downsampling
factor `r` (`N_f = r^2 * N_c`), the storage ratio equals $1 / (r^2 s)$. -/
theorem storageRatio_zero_param_sq {N_traj N_steps N_c r s : ℕ}
    (h_traj : 0 < N_traj) (h_steps : 0 < N_steps) (h_nc : 0 < N_c) (hr : 0 < r) (hs : 0 < s) :
    storageRatio 0 N_traj N_steps N_c (r ^ 2 * N_c) s = 1 / ((r : ℝ) ^ 2 * (s : ℝ)) := by
  have h_nf : 0 < r ^ 2 * N_c := Nat.mul_pos (Nat.pow_pos hr) h_nc
  have hnc' : (N_c : ℝ) ≠ 0 := (Nat.cast_pos.mpr h_nc).ne'
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hs' : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [storageRatio_eq_add h_traj h_steps h_nf hs]; push_cast; field_simp; ring

/-- Specializing `storageRatio_zero_param_sq` to $4\times$ 2D spatial downsampling (`r = 4`)
yields the $1 / (16 s)$ scaling law. -/
theorem storageRatio_four_downsampling {N_traj N_steps N_c s : ℕ}
    (h_traj : 0 < N_traj) (h_steps : 0 < N_steps) (h_nc : 0 < N_c) (hs : 0 < s) :
    storageRatio 0 N_traj N_steps N_c (4 ^ 2 * N_c) s = 1 / (16 * (s : ℝ)) := by
  rw [storageRatio_zero_param_sq h_traj h_steps h_nc (by decide) hs]; norm_num

end

end Papers.arxiv_2509_12220

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.SDTODuality
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Smooth Lifts, Spurious Local Minima, Augmented Lagrangian, and LADMM

Formalization of `paperv2.tex` (`arXiv:2511.05258v1`,
Section 3.1 `sec.ladmm`, `L615–719`): `(P)` (`eq:UP`), `def.lift` on Mathlib/TauCeti Riemannian
manifolds and PSD-tensor lifts, `(LiftedP)` (`eq:R`) equivalence and spurious local minimum
counterexample, unipartite Burer–Monteiro reduction (`rmk.sdp`), `(C)`/`(L)`/`(AL)`, weak
duality and saddle-point optimality, LADMM steps (`algo.alm`), convexity of the `z`-subproblem,
exact fixed-point optimality, and closed-form quadratic `z`-updates for `exp.ref2`.

## Main declarations

- `(P)` (`eq:UP`): `IsUPOptimal`, `IsUPLocalMin` (in `Papers.arxiv_2511_05258`).
- `def.lift`: `IsSmoothLift`, `isSmoothLift_realLiftMap`, `isSmoothLift_hermLiftMap`.
- `(LiftedP)` & spurious min: `liftedObjective`, `IsSmoothLift.isMinOn_liftedObjective_iff`,
  `IsSmoothLift.isLocalMin_liftedObjective_of_isUPLocalMin`, `spuriousCostTensor`,
  `spuriousLiftPoint`, `spuriousLocalMin_counterexample`, `exists_compact_spuriousLocalMin`.
- `rmk.sdp`: `unipartiteRealFactorMat`, `unipartiteHermFactorMat`,
  `unipartiteSymmEquiv_realLiftMap_eq_sum_outerSelf`,
  `toMatrix_unipartiteSymmEquiv_realLiftMap_eq_mul_transpose`,
  `unipartiteHermEquiv_hermLiftMap_eq_sum_outerSelf`,
  `toMatrix_unipartiteHermEquiv_hermLiftMap_eq_mul_conjTranspose`.
- `(C)`, `(L)`, `(AL)`, LADMM, `exp.ref2`: `constrainedFeasible`, `IsConstrainedOptimal`,
  `Lagrangian`, `augLagrangian`, `IsLagrangianSaddlePoint`, `IsLADMMXStep`, `IsLADMMZStep`,
  `IsLADMMDualUpdate`, `IsLADMMNextStep`, `convexOn_augLagrangian_left`,
  `isLagrangianSaddlePoint_of_ladmm_fixedPoint`, `thresholdProgram_zStep_closedForm`,
  `thresholdProgram_zStep_maximallyMixed`.

## Formalization Notes

In `paperv2.tex` (`L645, L647`), `(C)` writes `min { f(y) | ... }` and `f(y) = ⟨c, y⟩` (reducing
`(C)` to `(SDTO)`), whereas `(L)` at `L660`, Eq. (9) at `L690`,
and `(SDTO)` at `L379` apply `f(z)` (resp. `⟨c, z⟩`) to `z`. Here `constrainedFeasible`,
`IsConstrainedOptimal`, `Lagrangian`, and `augLagrangian` align the objective as `f : Z → ℝ`.
-/

public section

open Bundle Manifold
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_2511_05258

/-! ### Unconstrained conic/set program `(P)` (`eq:UP`) -/

section ProgramUP
/-- Global optimality of `y ∈ Y` for minimizing `f : ℰ → ℝ` over `Y` (`paperv2.tex` `eq:UP`). -/
def IsUPOptimal {ℰ : Type*} (f : ℰ → ℝ) (Y : Set ℰ) (y : ℰ) : Prop := y ∈ Y ∧ IsMinOn f Y y
lemma isUPOptimal_def {ℰ : Type*} (f : ℰ → ℝ) (Y : Set ℰ) (y : ℰ) :
    IsUPOptimal f Y y = (y ∈ Y ∧ IsMinOn f Y y) := by rfl
@[simp, grind =] lemma isUPOptimal_iff {ℰ : Type*} {f : ℰ → ℝ} {Y : Set ℰ} {y : ℰ} :
    IsUPOptimal f Y y ↔ y ∈ Y ∧ ∀ y' ∈ Y, f y ≤ f y' := by rfl
/-- Local optimality of `y ∈ Y` for minimizing `f : ℰ → ℝ` over `Y` (`paperv2.tex` `eq:UP`). -/
def IsUPLocalMin {ℰ : Type*} [TopologicalSpace ℰ] (f : ℰ → ℝ) (Y : Set ℰ) (y : ℰ) : Prop :=
  y ∈ Y ∧ IsLocalMinOn f Y y
lemma isUPLocalMin_def {ℰ : Type*} [TopologicalSpace ℰ] (f : ℰ → ℝ) (Y : Set ℰ) (y : ℰ) :
    IsUPLocalMin f Y y = (y ∈ Y ∧ IsLocalMinOn f Y y) := by rfl
@[simp, grind =] lemma isUPLocalMin_iff {ℰ : Type*} [TopologicalSpace ℰ]
    {f : ℰ → ℝ} {Y : Set ℰ} {y : ℰ} :
    IsUPLocalMin f Y y ↔ y ∈ Y ∧ IsLocalMinOn f Y y := by rfl
/-- Every global minimum of `(P)` is a local minimum of `(P)`. -/
theorem IsUPOptimal.isUPLocalMin {ℰ : Type*} [TopologicalSpace ℰ] {f : ℰ → ℝ} {Y : Set ℰ} {y : ℰ}
    (h : IsUPOptimal f Y y) : IsUPLocalMin f Y y := ⟨h.1, h.2.isLocalMinOn⟩
/-- Metric-ball characterization of `IsUPLocalMin` in a pseudometric space. -/
theorem isUPLocalMin_iff_metric {ℰ : Type*} [PseudoMetricSpace ℰ]
    {f : ℰ → ℝ} {Y : Set ℰ} {y : ℰ} :
    IsUPLocalMin f Y y ↔ y ∈ Y ∧ ∃ δ > 0, ∀ y' ∈ Y, dist y' y < δ → f y ≤ f y' := by
  rw [isUPLocalMin_iff, IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
  simp only [Set.mem_inter_iff, Metric.mem_ball]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y' hy' hd ↦ h ⟨hd, hy'⟩⟩,
     fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y' ⟨hd, hy'⟩ ↦ h y' hy' hd⟩⟩
end ProgramUP

/-! ### Smooth lifts (`def.lift`), `(LiftedP)` (`eq:R`), and spurious local minima -/

section SmoothLiftAndLiftedP
section LiftDefs
variable {F M Ξ ℰ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ω M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [NormedAddCommGroup ℰ] [NormedSpace ℝ ℰ]
/-- A smooth lift of `Y ⊆ ℰ` is a Riemannian manifold `M` (`IsManifold 𝓘(ℝ, F) ω M` with
smooth Riemannian metric `IsContMDiffRiemannianBundle`) smoothly embedded via `embed : M → Ξ`
into `Ξ` together with a smooth map `Ψ : Ξ → ℰ` satisfying `(Ψ ∘ embed) '' univ = Y`
(`paperv2.tex` `def.lift`, `L626–629`). -/
def IsSmoothLift (embed : M → Ξ) (Ψ : Ξ → ℰ) (Y : Set ℰ) : Prop :=
  IsContMDiffRiemannianBundle 𝓘(ℝ, F) ω F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x) ∧
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Ξ) ω embed ∧ ContDiff ℝ ω Ψ ∧ (Ψ ∘ embed) '' Set.univ = Y
lemma isSmoothLift_def (embed : M → Ξ) (Ψ : Ξ → ℰ) (Y : Set ℰ) :
    IsSmoothLift (F := F) (M := M) embed Ψ Y =
      (IsContMDiffRiemannianBundle 𝓘(ℝ, F) ω F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x) ∧
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Ξ) ω embed ∧ ContDiff ℝ ω Ψ ∧ (Ψ ∘ embed) '' Set.univ = Y) := by
  rfl
@[simp, grind =] lemma isSmoothLift_iff {embed : M → Ξ} {Ψ : Ξ → ℰ} {Y : Set ℰ} :
    IsSmoothLift (F := F) (M := M) embed Ψ Y ↔
      IsContMDiffRiemannianBundle 𝓘(ℝ, F) ω F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x) ∧
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Ξ) ω embed ∧ ContDiff ℝ ω Ψ ∧ (Ψ ∘ embed) '' Set.univ = Y := by
  rfl
/-- The composite lift map `Ψ ∘ embed` of a smooth lift is continuous. -/
theorem IsSmoothLift.continuous_comp {embed : M → Ξ} {Ψ : Ξ → ℰ} {Y : Set ℰ}
    (h : IsSmoothLift (F := F) (M := M) embed Ψ Y) : Continuous (Ψ ∘ embed) :=
  h.2.2.1.continuous.comp h.2.1.continuous
/-- Every lifted point `Ψ (embed x)` lies in the target set `Y`. -/
theorem IsSmoothLift.mem_of {embed : M → Ξ} {Ψ : Ξ → ℰ} {Y : Set ℰ}
    (h : IsSmoothLift (F := F) (M := M) embed Ψ Y) (x : M) : Ψ (embed x) ∈ Y :=
  h.2.2.2 ▸ ⟨x, Set.mem_univ x, rfl⟩
/-- Every `y ∈ Y` admits a preimage `x : M` under `Ψ ∘ embed`. -/
theorem IsSmoothLift.exists_preimage {embed : M → Ξ} {Ψ : Ξ → ℰ} {Y : Set ℰ}
    (h : IsSmoothLift (F := F) (M := M) embed Ψ Y) {y : ℰ} (hy : y ∈ Y) :
    ∃ x : M, Ψ (embed x) = y := by
  rw [← h.2.2.2] at hy; rcases hy with ⟨x, _, hx⟩; exact ⟨x, hx⟩
end LiftDefs

/-- Real PSD tensor factorization `(RealLiftSpace d r, realLiftMap d r)` is a smooth lift of
`realPsdtCone d` whenever `r` is a compact factorization size (`paperv2.tex` `def.lift`, `L626`). -/
theorem isSmoothLift_realLiftMap {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (hr : IsCompactFactorizationSizeReal d r) :
    IsSmoothLift (F := RealLiftSpace d r) (M := RealLiftSpace d r)
      id (realLiftMap d r) (realPsdtCone d : Set (RealTensorSpace d)) :=
  ⟨IsContMDiffRiemannianBundle.vectorSpace (E := RealLiftSpace d r), contMDiff_id,
    contDiff_realLiftMap d r, by simpa using range_realLiftMap_eq_realPsdtCone hr⟩
/-- Complex Hermitian PSD tensor factorization `(HermLiftSpace d r, hermLiftMap d r)` is a smooth
lift of `hermPsdtCone d` whenever `r` is a compact factorization size (`def.lift`). -/
theorem isSmoothLift_hermLiftMap {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (hr : IsCompactFactorizationSizeHerm d r) :
    IsSmoothLift (F := HermLiftSpace d r) (M := HermLiftSpace d r)
      id (hermLiftMap d r) (hermPsdtCone d : Set (HermTensorSpace d)) :=
  ⟨IsContMDiffRiemannianBundle.vectorSpace (E := HermLiftSpace d r), contMDiff_id,
    contDiff_hermLiftMap d r, by simpa using range_hermLiftMap_eq_hermPsdtCone hr⟩
/-- Lifted objective `g x = f (Ψ (embed x))` for `(LiftedP)` (`paperv2.tex` `eq:R`, `L633`). -/
def liftedObjective {M Ξ ℰ : Type*} (f : ℰ → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ) (x : M) : ℝ :=
  f (Ψ (embed x))
lemma liftedObjective_def {M Ξ ℰ : Type*} (f : ℰ → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ) :
    liftedObjective f embed Ψ = fun x ↦ f (Ψ (embed x)) := by rfl
@[simp, grind =] lemma liftedObjective_apply {M Ξ ℰ : Type*}
    (f : ℰ → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ) (x : M) :
    liftedObjective f embed Ψ x = f (Ψ (embed x)) := by rfl

section LiftedEquiv
variable {F M Ξ ℰ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ω M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [NormedAddCommGroup ℰ] [NormedSpace ℝ ℰ]
  {f : ℰ → ℝ} {embed : M → Ξ} {Ψ : Ξ → ℰ} {Y : Set ℰ}
/-- Global optimality equivalence between `(LiftedP)` and `(P)`. -/
theorem IsSmoothLift.isMinOn_liftedObjective_iff
    (hLift : IsSmoothLift (F := F) (M := M) embed Ψ Y) (x : M) :
    IsMinOn (liftedObjective f embed Ψ) Set.univ x ↔ IsUPOptimal f Y (Ψ (embed x)) := by
  rw [isMinOn_univ_iff, isUPOptimal_iff]
  refine ⟨fun h ↦ ⟨hLift.mem_of x, fun y' hy' ↦ ?_⟩, fun ⟨_, hy⟩ x' ↦ hy _ (hLift.mem_of x')⟩
  obtain ⟨x', rfl⟩ := hLift.exists_preimage hy'; exact h x'
/-- Existence of a global minimizer for `(LiftedP)` is equivalent to existence for `(P)`. -/
theorem IsSmoothLift.exists_isMinOn_liftedObjective_iff
    (hLift : IsSmoothLift (F := F) (M := M) embed Ψ Y) :
    (∃ x : M, IsMinOn (liftedObjective f embed Ψ) Set.univ x) ↔ ∃ y : ℰ, IsUPOptimal f Y y := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Ψ (embed x), (hLift.isMinOn_liftedObjective_iff x).mp hx⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hLift.exists_preimage hy.1
  exact ⟨x, (hLift.isMinOn_liftedObjective_iff x).mpr hy⟩
/-- Exact equality of optimal `EReal` values between `(LiftedP)` and `(P)`. -/
theorem IsSmoothLift.sInf_liftedObjective_eq
    (hLift : IsSmoothLift (F := F) (M := M) embed Ψ Y) :
    sInf ((fun x ↦ (liftedObjective f embed Ψ x : EReal)) '' Set.univ) =
      sInf ((fun y ↦ (f y : EReal)) '' Y) := by
  congr 1; ext v; simp only [Set.mem_image, Set.mem_univ, true_and, liftedObjective_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Ψ (embed x), hLift.mem_of x, hx⟩, fun ⟨y, hy, hy'⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hLift.exists_preimage hy; exact ⟨x, hy'⟩
/-- Reverse local-min pullback: if `Ψ (embed x)` is a local minimum of `(P)` on `Y`, then `x` is
a local minimum of `(LiftedP)` on `M` (`paperv2.tex` `eq:R`). -/
theorem IsSmoothLift.isLocalMin_liftedObjective_of_isUPLocalMin
    (hLift : IsSmoothLift (F := F) (M := M) embed Ψ Y) {x : M}
    (hmin : IsUPLocalMin f Y (Ψ (embed x))) : IsLocalMin (liftedObjective f embed Ψ) x := by
  have hev : ∀ᶠ y in 𝓝[Y] (Ψ (embed x)), f (Ψ (embed x)) ≤ f y := hmin.2
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hLift.continuous_comp.continuousAt.eventually hev] with x' hx'
  exact hx' (hLift.mem_of x')
end LiftedEquiv

private def vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : Fin 2, EuclideanSpace ℝ (Fin (![2, 2] k))
  | 0 => u
  | 1 => v
private lemma inner_vec2_zero (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (vec2 u₁ v₁ 0) (vec2 u₂ v₂ 0) = inner ℝ u₁ u₂ := by rfl
private lemma inner_vec2_one (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (vec2 u₁ v₁ 1) (vec2 u₂ v₂ 1) = inner ℝ v₁ v₂ := by rfl
private lemma vec2_zero_apply (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin (![2, 2] 0)) :
    (vec2 u v 0).ofLp i = u.ofLp ⟨i.1, i.2⟩ := by rfl
private lemma vec2_one_apply (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin (![2, 2] 1)) :
    (vec2 u v 1).ofLp i = v.ofLp ⟨i.1, i.2⟩ := by rfl
private def mat2Pair (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ k : Fin 2, Matrix (Fin (![2, 2] k)) (Fin (![2, 2] k)) ℝ
  | 0 => A
  | 1 => B
private lemma mat2Pair_zero_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin (![2, 2] 0)) : mat2Pair A B 0 i j = A ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ := by rfl
private lemma mat2Pair_one_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin (![2, 2] 1)) : mat2Pair A B 1 i j = B ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ := by rfl
private noncomputable def e20 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
private noncomputable def e21 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
/-- Explicit symmetric cost tensor `C = (e_0 e_0ᵀ) ⊗ I_2 - 2 (e_1 e_1ᵀ) ⊗ (e_1 e_1ᵀ)` in
`RealTensorSpace ![2, 2]` exhibiting a spurious local minimum on the real tensor lift. -/
noncomputable def spuriousCostTensor : RealTensorSpace ![2, 2] :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.piKronecker
      (mat2Pair (Matrix.SymmFrobenius.outerSelf e20).toMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (by
      rw [← Matrix.isHermitian_iff_isSymm]; refine Matrix.IsHermitian.piKronecker fun k ↦ ?_
      fin_cases k
      · exact (Matrix.SymmFrobenius.outerSelf _).isHermitian_toMatrix
      · exact Matrix.isHermitian_one) -
    (2 : ℝ) • realProdTensor (vec2 e21 e21)
private lemma spuriousCostTensor_eq :
    spuriousCostTensor =
      realProdTensor (vec2 e20 e20) + realProdTensor (vec2 e20 e21) -
        (2 : ℝ) • realProdTensor (vec2 e21 e21) := by
  ext σ τ
  simp only [spuriousCostTensor, map_sub, map_add, map_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.piKronecker_apply,
    toMatrix_realProdTensor_apply, Fin.prod_univ_two, mat2Pair_zero_apply, mat2Pair_one_apply,
    vec2_zero_apply, vec2_one_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.one_apply, e20, e21, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul,
    Fin.ext_iff, Fin.val_zero, Fin.val_one]
  have hσ1 : (σ 1).1 = 0 ∨ (σ 1).1 = 1 := by have h := (σ 1).2; dsimp at h; omega
  have hτ1 : (τ 1).1 = 0 ∨ (τ 1).1 = 1 := by have h := (τ 1).2; dsimp at h; omega
  rcases hσ1 with hs | hs <;> rcases hτ1 with ht | ht <;> simp [hs, ht]
/-- Candidate point `x i = (e_0, 0)` in `RealLiftSpace ![2, 2] r`. -/
noncomputable def spuriousLiftPoint (r : ℕ) : RealLiftSpace ![2, 2] r :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (vec2 e20 0)
@[simp, grind =] lemma spuriousLiftPoint_apply_zero (r : ℕ) (i : Fin r) :
    spuriousLiftPoint r i 0 = EuclideanSpace.single (0 : Fin 2) 1 := by rfl
@[simp, grind =] lemma spuriousLiftPoint_apply_one (r : ℕ) (i : Fin r) :
    spuriousLiftPoint r i 1 = 0 := by rfl
private lemma inner_spuriousCostTensor_realProdTensor (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ spuriousCostTensor (realProdTensor (vec2 u v)) =
      (u.ofLp 0) ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) -
        2 * (u.ofLp 1) ^ 2 * (v.ofLp 1) ^ 2 := by
  rw [spuriousCostTensor_eq, inner_sub_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  simp only [inner_realProdTensor_realProdTensor, Fin.prod_univ_two, inner_vec2_zero,
    inner_vec2_one, e20, e21, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  ring
/-- Explicit spurious local minimum counterexample on `realLiftMap (![2, 2]) r` (`paperv2.tex`
`L635`, `rmk.sdp` `L639`): for any compact `r`, `(RealLiftSpace ![2, 2] r, realLiftMap ![2, 2] r)`
is a smooth lift of `realPsdtCone ![2, 2]`, `spuriousLiftPoint r` maps to `0`, minimizes
`y ↦ inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y)` within radius `1/4`, yet `0` is not
a local minimum of `Y ↦ inner ℝ spuriousCostTensor Y` on `realPsdtCone ![2, 2]`. -/
theorem spuriousLocalMin_counterexample {r : ℕ} (hr : IsCompactFactorizationSizeReal ![2, 2] r) :
    IsSmoothLift (F := RealLiftSpace ![2, 2] r) (M := RealLiftSpace ![2, 2] r)
      id (realLiftMap ![2, 2] r) (realPsdtCone ![2, 2] : Set (RealTensorSpace ![2, 2])) ∧
    realLiftMap ![2, 2] r (spuriousLiftPoint r) = 0 ∧
    (∀ y : RealLiftSpace ![2, 2] r, dist y (spuriousLiftPoint r) < 1 / 4 →
      inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r (spuriousLiftPoint r)) ≤
        inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y)) ∧
    IsLocalMin (fun y ↦ inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y))
      (spuriousLiftPoint r) ∧
    ¬ IsUPLocalMin (fun Y ↦ inner ℝ spuriousCostTensor Y)
      (realPsdtCone ![2, 2] : Set (RealTensorSpace ![2, 2]))
      (realLiftMap ![2, 2] r (spuriousLiftPoint r)) := by
  have hzero : realLiftMap ![2, 2] r (spuriousLiftPoint r) = 0 := by
    rw [realLiftMap_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_; ext σ τ
    simp [toMatrix_realProdTensor_apply, Fin.prod_univ_two, spuriousLiftPoint_apply_one]
  have hball : ∀ y : RealLiftSpace ![2, 2] r, dist y (spuriousLiftPoint r) < 1 / 4 →
      inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r (spuriousLiftPoint r)) ≤
        inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y) := by
    intro y hy; rw [hzero, inner_zero_right, realLiftMap_def, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    let u0 : EuclideanSpace ℝ (Fin 2) := y i 0
    let v0 : EuclideanSpace ℝ (Fin 2) := y i 1
    have hnorm_y0 : ‖u0 - e20‖ < 1 / 4 := by
      have h1 : ‖y.ofLp i - (spuriousLiftPoint r).ofLp i‖ ≤ ‖y - spuriousLiftPoint r‖ :=
        PiLp.norm_apply_le (y - spuriousLiftPoint r) i
      have h2 := PiLp.norm_apply_le (y.ofLp i - (spuriousLiftPoint r).ofLp i) 0
      have h3 : (y.ofLp i - (spuriousLiftPoint r).ofLp i).ofLp 0 = u0 - e20 := by
        change (y i).ofLp 0 - (spuriousLiftPoint r i).ofLp 0 = u0 - e20
        rw [spuriousLiftPoint_apply_zero]; rfl
      rw [← h3]; exact h2.trans_lt (h1.trans_lt (by simpa [dist_eq_norm] using hy))
    have h0_coord : |u0.ofLp 0 - 1| < 1 / 4 := by
      have h := PiLp.norm_apply_le (u0 - e20) (0 : Fin 2)
      simp only [WithLp.ofLp_sub, Pi.sub_apply, e20, PiLp.ofLp_single, Pi.single_apply,
        Real.norm_eq_abs] at h
      exact h.trans_lt hnorm_y0
    have h1_coord : |u0.ofLp 1| < 1 / 4 := by
      have h := PiLp.norm_apply_le (u0 - e20) (1 : Fin 2)
      simp only [WithLp.ofLp_sub, Pi.sub_apply, e20, PiLp.ofLp_single, Pi.single_apply,
        Real.norm_eq_abs] at h
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [hne] using h.trans_lt hnorm_y0
    have hgt : 3 / 4 < u0.ofLp 0 := by linarith [(abs_sub_lt_iff.mp h0_coord).2]
    have hlt1 := abs_lt.mp h1_coord
    have hcoeff : 0 ≤ (u0.ofLp 0) ^ 2 - 2 * (u0.ofLp 1) ^ 2 := by
      have hsq0 : (3 / 4 : ℝ) ^ 2 < (u0.ofLp 0) ^ 2 := by nlinarith
      have hsq1 : (u0.ofLp 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [hlt1.1, hlt1.2]
      linarith
    have hyi : realProdTensor (fun k ↦ y i k) = realProdTensor (vec2 u0 v0) := by
      congr 1; funext k; fin_cases k <;> rfl
    rw [hyi, inner_spuriousCostTensor_realProdTensor]
    nlinarith [sq_nonneg (v0.ofLp 0), sq_nonneg (v0.ofLp 1)]
  have hloc : IsLocalMin (fun y ↦ inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y))
      (spuriousLiftPoint r) := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    exact ⟨1 / 4, by norm_num, fun y hy ↦ hball y hy⟩
  have hnot : ¬ IsUPLocalMin (fun Y ↦ inner ℝ spuriousCostTensor Y)
      (realPsdtCone ![2, 2] : Set (RealTensorSpace ![2, 2]))
      (realLiftMap ![2, 2] r (spuriousLiftPoint r)) := by
    rw [hzero, isUPLocalMin_iff_metric]; rintro ⟨_, δ, hδ, hmin⟩
    let ray : RealTensorSpace ![2, 2] := realProdTensor (vec2 e21 e21)
    have hray_norm : ‖ray‖ = 1 := by
      have hsq : ‖ray‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        change inner ℝ (realProdTensor (vec2 e21 e21)) (realProdTensor (vec2 e21 e21)) = 1
        simp only [inner_realProdTensor_realProdTensor, Fin.prod_univ_two, inner_vec2_zero,
          inner_vec2_one, e21, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
          PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, one_pow, mul_one]
      nlinarith [norm_nonneg ray]
    let w : RealTensorSpace ![2, 2] := (δ / 2) • ray
    have hw_val := hmin w
      ((realPsdtCone ![2, 2]).smul_mem (realProdTensor_mem_realPsdtCone _) (by positivity))
      (by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hray_norm, mul_one]
          linarith)
    have hray_inner : inner ℝ spuriousCostTensor ray = -2 := by
      rw [inner_spuriousCostTensor_realProdTensor]; simp [e21]
    rw [inner_zero_right, inner_smul_right, hray_inner] at hw_val; linarith
  exact ⟨isSmoothLift_realLiftMap hr, hzero, hball, hloc, hnot⟩
/-- Existence of a compact factorization size `r` witnessing `spuriousLocalMin_counterexample`. -/
theorem exists_compact_spuriousLocalMin :
    ∃ r : ℕ, IsCompactFactorizationSizeReal ![2, 2] r ∧
      IsLocalMin (fun y ↦ inner ℝ spuriousCostTensor (realLiftMap ![2, 2] r y))
        (spuriousLiftPoint r) ∧
      ¬ IsUPLocalMin (fun Y ↦ inner ℝ spuriousCostTensor Y)
        (realPsdtCone ![2, 2] : Set (RealTensorSpace ![2, 2]))
        (realLiftMap ![2, 2] r (spuriousLiftPoint r)) :=
  let hr := isCompactFactorizationSizeReal_finrank (by decide : 0 < 2) ![2, 2]
  have h := spuriousLocalMin_counterexample hr
  ⟨_, hr, h.2.2.2.1, h.2.2.2.2⟩
end SmoothLiftAndLiftedP

/-! ### Unipartite (`m = 1`) Burer–Monteiro reduction (`rmk.sdp`) -/

section UnipartiteBM
/-- Factor matrix `U ∈ ℝ^{d₀ × r}` whose `i`-th column is `x i 0` (`paperv2.tex` `rmk.sdp`). -/
def unipartiteRealFactorMat {d : Fin 1 → ℕ} {r : ℕ} (x : RealLiftSpace d r) :
    Matrix (Fin (d 0)) (Fin r) ℝ := Matrix.of fun a i ↦ (x i 0).ofLp a
lemma unipartiteRealFactorMat_def {d : Fin 1 → ℕ} {r : ℕ} (x : RealLiftSpace d r) :
    unipartiteRealFactorMat x = Matrix.of fun a i ↦ (x i 0).ofLp a := by rfl
@[simp, grind =] lemma unipartiteRealFactorMat_apply {d : Fin 1 → ℕ} {r : ℕ}
    (x : RealLiftSpace d r) (a : Fin (d 0)) (i : Fin r) :
    unipartiteRealFactorMat x a i = (x i 0).ofLp a := by rfl
/-- Complex factor matrix `U ∈ ℂ^{d₀ × r}` whose `i`-th column is `x i 0` (`rmk.sdp`). -/
def unipartiteHermFactorMat {d : Fin 1 → ℕ} {r : ℕ} (x : HermLiftSpace d r) :
    Matrix (Fin (d 0)) (Fin r) ℂ := Matrix.of fun a i ↦ (x i 0).ofLp a
lemma unipartiteHermFactorMat_def {d : Fin 1 → ℕ} {r : ℕ} (x : HermLiftSpace d r) :
    unipartiteHermFactorMat x = Matrix.of fun a i ↦ (x i 0).ofLp a := by rfl
@[simp, grind =] lemma unipartiteHermFactorMat_apply {d : Fin 1 → ℕ} {r : ℕ}
    (x : HermLiftSpace d r) (a : Fin (d 0)) (i : Fin r) :
    unipartiteHermFactorMat x a i = (x i 0).ofLp a := by rfl
/-- Real unipartite (`m = 1`) outer-product sum reduction (`rmk.sdp`). -/
theorem unipartiteSymmEquiv_realLiftMap_eq_sum_outerSelf
    (d : Fin 1 → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    unipartiteSymmEquiv d (realLiftMap d r x) =
      ∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (x i 0) := by
  ext a b
  change (realLiftMap d r x).toMatrix ((unipartiteIdxEquiv d).symm a)
    ((unipartiteIdxEquiv d).symm b) = _
  simp only [realLiftMap_def, map_sum, Matrix.sum_apply, toMatrix_realProdTensor_apply,
    Fin.prod_univ_one, unipartiteIdxEquiv_symm_apply_zero,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
/-- Real unipartite (`m = 1`) Burer–Monteiro factorization `U * U.transpose` (`rmk.sdp`). -/
theorem toMatrix_unipartiteSymmEquiv_realLiftMap_eq_mul_transpose
    (d : Fin 1 → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    (unipartiteSymmEquiv d (realLiftMap d r x)).toMatrix =
      unipartiteRealFactorMat x * (unipartiteRealFactorMat x).transpose := by
  rw [unipartiteSymmEquiv_realLiftMap_eq_sum_outerSelf]; ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
/-- Hermitian unipartite (`m = 1`) outer-product sum reduction (`rmk.sdp`). -/
theorem unipartiteHermEquiv_hermLiftMap_eq_sum_outerSelf
    (d : Fin 1 → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    unipartiteHermEquiv d (hermLiftMap d r x) =
      ∑ i : Fin r, Matrix.HermFrobenius.outerSelf (x i 0) := by
  ext a b
  change (hermLiftMap d r x).toMatrix ((unipartiteIdxEquiv d).symm a)
    ((unipartiteIdxEquiv d).symm b) = _
  simp only [hermLiftMap_def, map_sum, Matrix.sum_apply, toMatrix_hermProdTensor_apply,
    Fin.prod_univ_one, unipartiteIdxEquiv_symm_apply_zero,
    Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply]
/-- Hermitian unipartite (`m = 1`) Burer–Monteiro factorization `U * U.conjTranspose` (`rmk.sdp`).
-/
theorem toMatrix_unipartiteHermEquiv_hermLiftMap_eq_mul_conjTranspose
    (d : Fin 1 → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    (unipartiteHermEquiv d (hermLiftMap d r x)).toMatrix =
      unipartiteHermFactorMat x * (unipartiteHermFactorMat x).conjTranspose := by
  rw [unipartiteHermEquiv_hermLiftMap_eq_sum_outerSelf]; ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.HermFrobenius.toMatrix_outerSelf,
    Matrix.vecMulVec_apply, RCLike.star_def]
end UnipartiteBM

/-! ### Constrained problem `(C)`, `(L)`, `(AL)`, duality, and LADMM (`algo.alm`) -/

section ConstrainedAndLADMM
variable {Z ℰ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ]

/-- Feasible set `{(z, y) | z ∈ 𝒵 ∧ y ∈ Y ∧ A z + a = y}` for `(C)` (`paperv2.tex` `L644–647`).
-/
def constrainedFeasible (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ) : Set (Z × ℰ) :=
  {zy | zy.1 ∈ 𝒵 ∧ zy.2 ∈ Y ∧ A zy.1 + a = zy.2}
lemma constrainedFeasible_def (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ) :
    constrainedFeasible 𝒵 Y A a = {zy | zy.1 ∈ 𝒵 ∧ zy.2 ∈ Y ∧ A zy.1 + a = zy.2} := by rfl
@[simp, grind =] lemma mem_constrainedFeasible_iff {𝒵 : Set Z} {Y : Set ℰ} {A : Z →L[ℝ] ℰ}
    {a : ℰ} {zy : Z × ℰ} :
    zy ∈ constrainedFeasible 𝒵 Y A a ↔ zy.1 ∈ 𝒵 ∧ zy.2 ∈ Y ∧ A zy.1 + a = zy.2 := by rfl
/-- Global optimality of `(z, y)` for `(C)` with `z`-aligned objective `f : Z → ℝ`
(`paperv2.tex` `L644–647`, `L660`). -/
def IsConstrainedOptimal (f : Z → ℝ) (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (zy : Z × ℰ) : Prop :=
  zy ∈ constrainedFeasible 𝒵 Y A a ∧ ∀ zy' ∈ constrainedFeasible 𝒵 Y A a, f zy.1 ≤ f zy'.1
lemma isConstrainedOptimal_def (f : Z → ℝ) (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (zy : Z × ℰ) : IsConstrainedOptimal f 𝒵 Y A a zy =
      (zy ∈ constrainedFeasible 𝒵 Y A a ∧
        ∀ zy' ∈ constrainedFeasible 𝒵 Y A a, f zy.1 ≤ f zy'.1) := by rfl
@[simp, grind =] lemma isConstrainedOptimal_iff {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {zy : Z × ℰ} : IsConstrainedOptimal f 𝒵 Y A a zy ↔
      zy ∈ constrainedFeasible 𝒵 Y A a ∧
        ∀ zy' ∈ constrainedFeasible 𝒵 Y A a, f zy.1 ≤ f zy'.1 := by rfl
/-- When `f z = inner ℝ P.cost z`, `(C)` reduces exactly to `(SDTO)` (`L647` / `L660` alignment). -/
theorem isConstrainedOptimal_conicTensorProgram_iff (P : ConicTensorProgram Z ℰ) (z : Z) :
    IsConstrainedOptimal (fun z ↦ inner ℝ P.cost z)
      (P.coneZ : Set Z) (P.coneT : Set ℰ) P.linMap P.offset (z, P.linMap z + P.offset) ↔
      P.IsPrimalOptimal z := by
  rw [isConstrainedOptimal_iff, ConicTensorProgram.isPrimalOptimal_iff]
  simp only [mem_constrainedFeasible_iff, ConicTensorProgram.mem_primalFeasible_iff, and_true]
  refine and_congr_right fun _ ↦ ⟨fun h z' hz' ↦ h (z', P.linMap z' + P.offset) ⟨hz'.1, hz'.2,
    rfl⟩, fun h zy' hzy' ↦ h zy'.1 ⟨hzy'.1, hzy'.2.2 ▸ hzy'.2.1⟩⟩
/-- Lagrangian `L(z, y, χ) = f z + ⟨A z + a - y, χ⟩` of `(C)` (`paperv2.tex` `eq.L`, `L660`). -/
def Lagrangian (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ) (z : Z) (y χ : ℰ) : ℝ :=
  f z + inner ℝ (A z + a - y) χ
lemma Lagrangian_def (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ) (z : Z) (y χ : ℰ) :
    Lagrangian f A a z y χ = f z + inner ℝ (A z + a - y) χ := by rfl
@[simp, grind =] lemma Lagrangian_apply (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ) (z : Z) (y χ : ℰ) :
    Lagrangian f A a z y χ = f z + inner ℝ (A z + a - y) χ := by rfl
/-- Augmented Lagrangian `L_ζ(z, y, χ) = L(z, y, χ) + (ζ / 2) ‖A z + a - y‖²` (`eq.AL`, `L665`).
-/
noncomputable def augLagrangian (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ)
    (z : Z) (y χ : ℰ) : ℝ := Lagrangian f A a z y χ + (ζ / 2) * ‖A z + a - y‖ ^ 2
lemma augLagrangian_def (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (y χ : ℰ) :
    augLagrangian f A a ζ z y χ = Lagrangian f A a z y χ + (ζ / 2) * ‖A z + a - y‖ ^ 2 := by rfl
@[simp, grind =] lemma augLagrangian_apply (f : Z → ℝ) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (ζ : ℝ) (z : Z) (y χ : ℰ) :
    augLagrangian f A a ζ z y χ = f z + inner ℝ (A z + a - y) χ + (ζ / 2) * ‖A z + a - y‖ ^ 2 := by
  rfl
/-- On any feasible `(z, y)` of `(C)`, `L(z, y, χ) = f z`. -/
theorem lagrangian_eq_of_mem_constrainedFeasible {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {zy : Z × ℰ} (hzy : zy ∈ constrainedFeasible 𝒵 Y A a) (χ : ℰ) :
    Lagrangian f A a zy.1 zy.2 χ = f zy.1 := by
  rw [Lagrangian_apply, hzy.2.2, sub_self, inner_zero_left, add_zero]
/-- On any feasible `(z, y)` of `(C)`, `L_ζ(z, y, χ) = f z`. -/
theorem augLagrangian_eq_of_mem_constrainedFeasible {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {zy : Z × ℰ} (hzy : zy ∈ constrainedFeasible 𝒵 Y A a) (ζ : ℝ)
    (χ : ℰ) : augLagrangian f A a ζ zy.1 zy.2 χ = f zy.1 := by
  rw [augLagrangian_def, lagrangian_eq_of_mem_constrainedFeasible hzy, hzy.2.2, sub_self,
    norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
/-- Weak duality for `(C)` and `(L)`. -/
theorem weak_duality_lagrangian {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {m : ℝ} {χ : ℰ} (hm : ∀ z ∈ 𝒵, ∀ y ∈ Y, m ≤ Lagrangian f A a z y χ)
    {zy : Z × ℰ} (hzy : zy ∈ constrainedFeasible 𝒵 Y A a) : m ≤ f zy.1 := by
  have h := hm zy.1 hzy.1 zy.2 hzy.2.1; rwa [lagrangian_eq_of_mem_constrainedFeasible hzy] at h
/-- `EReal` sup-inf weak duality for `(C)` and `(L)`. -/
theorem sSup_lagrangian_le_sInf_constrained (f : Z → ℝ) (𝒵 : Set Z) (Y : Set ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) :
    sSup {v : EReal | ∃ (m : ℝ) (χ : ℰ),
        v = (m : EReal) ∧ ∀ z ∈ 𝒵, ∀ y ∈ Y, m ≤ Lagrangian f A a z y χ} ≤
      sInf ((fun zy : Z × ℰ ↦ (f zy.1 : EReal)) '' constrainedFeasible 𝒵 Y A a) := by
  rw [sSup_le_iff]; rintro _ ⟨m, χ, rfl, hm⟩; rw [le_sInf_iff, Set.forall_mem_image]
  exact fun zy hzy ↦ EReal.coe_le_coe_iff.mpr (weak_duality_lagrangian hm hzy)
/-- Saddle-point predicate for `L(z, y, χ)` over `(z, y) ∈ 𝒵 × Y` and `χ ∈ ℰ`. -/
def IsLagrangianSaddlePoint (f : Z → ℝ) (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (z : Z) (y χ : ℰ) : Prop :=
  z ∈ 𝒵 ∧ y ∈ Y ∧ (∀ z' ∈ 𝒵, ∀ y' ∈ Y, Lagrangian f A a z y χ ≤ Lagrangian f A a z' y' χ) ∧
    (∀ χ' : ℰ, Lagrangian f A a z y χ' ≤ Lagrangian f A a z y χ)
lemma isLagrangianSaddlePoint_def (f : Z → ℝ) (𝒵 : Set Z) (Y : Set ℰ) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (z : Z) (y χ : ℰ) : IsLagrangianSaddlePoint f 𝒵 Y A a z y χ = (z ∈ 𝒵 ∧ y ∈ Y ∧
      (∀ z' ∈ 𝒵, ∀ y' ∈ Y, Lagrangian f A a z y χ ≤ Lagrangian f A a z' y' χ) ∧
      (∀ χ' : ℰ, Lagrangian f A a z y χ' ≤ Lagrangian f A a z y χ)) := by rfl
@[simp, grind =] lemma isLagrangianSaddlePoint_iff {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {z : Z} {y χ : ℰ} : IsLagrangianSaddlePoint f 𝒵 Y A a z y χ ↔
      z ∈ 𝒵 ∧ y ∈ Y ∧ (∀ z' ∈ 𝒵, ∀ y' ∈ Y, Lagrangian f A a z y χ ≤ Lagrangian f A a z' y' χ) ∧
        (∀ χ' : ℰ, Lagrangian f A a z y χ' ≤ Lagrangian f A a z y χ) := by rfl
/-- Any saddle point `(z, y, χ)` of `L` satisfies `A z + a = y`, hence is feasible for `(C)`. -/
theorem IsLagrangianSaddlePoint.mem_constrainedFeasible {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {z : Z} {y χ : ℰ}
    (hs : IsLagrangianSaddlePoint f 𝒵 Y A a z y χ) :
    (z, y) ∈ constrainedFeasible 𝒵 Y A a := by
  have hmax := hs.2.2.2 (χ + (A z + a - y))
  simp only [Lagrangian_apply, inner_add_right, real_inner_self_eq_norm_sq] at hmax
  have hnorm : ‖A z + a - y‖ ^ 2 ≤ 0 := by linarith
  exact ⟨hs.1, hs.2.1, sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (A z + a - y)]))⟩
/-- Any saddle point `(z, y, χ)` of `L` yields a globally optimal solution `(z, y)` of `(C)`. -/
theorem IsLagrangianSaddlePoint.isConstrainedOptimal {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {z : Z} {y χ : ℰ}
    (hs : IsLagrangianSaddlePoint f 𝒵 Y A a z y χ) :
    IsConstrainedOptimal f 𝒵 Y A a (z, y) := by
  have hfeas := hs.mem_constrainedFeasible
  refine ⟨hfeas, fun zy' hzy' ↦ ?_⟩
  have hle := hs.2.2.1 zy'.1 hzy'.1 zy'.2 hzy'.2.1
  rwa [lagrangian_eq_of_mem_constrainedFeasible hfeas,
    lagrangian_eq_of_mem_constrainedFeasible hzy'] at hle
/-- Every saddle point of `L` is also a saddle point of `L_ζ` whenever `0 ≤ ζ`. -/
theorem IsLagrangianSaddlePoint.augLagrangian_le {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} (hζ : 0 ≤ ζ) {z : Z} {y χ : ℰ}
    (hs : IsLagrangianSaddlePoint f 𝒵 Y A a z y χ) :
    (∀ z' ∈ 𝒵, ∀ y' ∈ Y, augLagrangian f A a ζ z y χ ≤ augLagrangian f A a ζ z' y' χ) ∧
    (∀ χ' : ℰ, augLagrangian f A a ζ z y χ' ≤ augLagrangian f A a ζ z y χ) := by
  have hfeas := hs.mem_constrainedFeasible
  refine ⟨fun z' hz' y' hy' ↦ ?_, fun χ' ↦ ?_⟩
  · have hpen : 0 ≤ (ζ / 2) * ‖A z' + a - y'‖ ^ 2 := by positivity
    rw [augLagrangian_eq_of_mem_constrainedFeasible hfeas, augLagrangian_def]
    have hL := hs.2.2.1 z' hz' y' hy'
    rw [lagrangian_eq_of_mem_constrainedFeasible hfeas] at hL; linarith
  · rw [augLagrangian_def, augLagrangian_def]; linarith [hs.2.2.2 χ']

section LADMMDefs
variable {M Ξ : Type*}
/-- Exact `x`-subproblem step of LADMM (`paperv2.tex` `eq.alm_subx`, `L685`). -/
def IsLADMMXStep (f : Z → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (x' : M) : Prop :=
  IsMinOn (fun x ↦ augLagrangian f A a ζ z (Ψ (embed x)) χ) Set.univ x'
lemma isLADMMXStep_def (f : Z → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (x' : M) :
    IsLADMMXStep f embed Ψ A a ζ z χ x' =
      IsMinOn (fun x ↦ augLagrangian f A a ζ z (Ψ (embed x)) χ) Set.univ x' := by rfl
@[simp, grind =] lemma isLADMMXStep_iff {f : Z → ℝ} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} {z : Z} {χ : ℰ} {x' : M} :
    IsLADMMXStep f embed Ψ A a ζ z χ x' ↔
      ∀ x : M, augLagrangian f A a ζ z (Ψ (embed x')) χ ≤
        augLagrangian f A a ζ z (Ψ (embed x)) χ := isMinOn_univ_iff
/-- Approximate `x`-subproblem step of LADMM with tolerance `ε ≥ 0` (`paperv2.tex` `L682`). -/
def IsLADMMApproxXStep (f : Z → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (ε : ℝ) (x' : M) : Prop :=
  0 ≤ ε ∧ ∀ x : M, augLagrangian f A a ζ z (Ψ (embed x')) χ ≤
    augLagrangian f A a ζ z (Ψ (embed x)) χ + ε
lemma isLADMMApproxXStep_def (f : Z → ℝ) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (ε : ℝ) (x' : M) :
    IsLADMMApproxXStep f embed Ψ A a ζ z χ ε x' = (0 ≤ ε ∧ ∀ x : M,
      augLagrangian f A a ζ z (Ψ (embed x')) χ ≤ augLagrangian f A a ζ z (Ψ (embed x)) χ + ε) := by
  rfl
@[simp, grind =] lemma isLADMMApproxXStep_iff {f : Z → ℝ} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} {z : Z} {χ : ℰ} {ε : ℝ} {x' : M} :
    IsLADMMApproxXStep f embed Ψ A a ζ z χ ε x' ↔ 0 ≤ ε ∧ ∀ x : M,
      augLagrangian f A a ζ z (Ψ (embed x')) χ ≤ augLagrangian f A a ζ z (Ψ (embed x)) χ + ε := by
  rfl
/-- Every exact LADMM `x`-step is a `0`-approximate LADMM `x`-step. -/
theorem IsLADMMXStep.isLADMMApproxXStep {f : Z → ℝ} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} {z : Z} {χ : ℰ} {x' : M}
    (hx : IsLADMMXStep f embed Ψ A a ζ z χ x') : IsLADMMApproxXStep f embed Ψ A a ζ z χ 0 x' :=
  ⟨le_rfl, fun x ↦ by simpa using isLADMMXStep_iff.mp hx x⟩
/-- Exact `z`-subproblem step of LADMM (`paperv2.tex` `eq.alm_subz`, `L690`). -/
def IsLADMMZStep (f : Z → ℝ) (𝒵 : Set Z) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (ζ : ℝ) (y χ : ℰ) (z' : Z) : Prop :=
  z' ∈ 𝒵 ∧ IsMinOn (fun z ↦ augLagrangian f A a ζ z y χ) 𝒵 z'
lemma isLADMMZStep_def (f : Z → ℝ) (𝒵 : Set Z) (A : Z →L[ℝ] ℰ) (a : ℰ)
    (ζ : ℝ) (y χ : ℰ) (z' : Z) : IsLADMMZStep f 𝒵 A a ζ y χ z' =
      (z' ∈ 𝒵 ∧ IsMinOn (fun z ↦ augLagrangian f A a ζ z y χ) 𝒵 z') := by rfl
@[simp, grind =] lemma isLADMMZStep_iff {f : Z → ℝ} {𝒵 : Set Z} {A : Z →L[ℝ] ℰ} {a : ℰ}
    {ζ : ℝ} {y χ : ℰ} {z' : Z} : IsLADMMZStep f 𝒵 A a ζ y χ z' ↔
      z' ∈ 𝒵 ∧ ∀ z ∈ 𝒵, augLagrangian f A a ζ z' y χ ≤ augLagrangian f A a ζ z y χ := by rfl
/-- Dual multiplier update of LADMM (`paperv2.tex` `algo.alm`, `L692`). -/
def IsLADMMDualUpdate (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z' : Z) (y' χ χ' : ℰ) : Prop :=
  χ' = χ + ζ • (A z' + a - y')
lemma isLADMMDualUpdate_def (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z' : Z) (y' χ χ' : ℰ) :
    IsLADMMDualUpdate A a ζ z' y' χ χ' = (χ' = χ + ζ • (A z' + a - y')) := by rfl
@[simp, grind =] lemma isLADMMDualUpdate_iff {A : Z →L[ℝ] ℰ} {a : ℰ}
    {ζ : ℝ} {z' : Z} {y' χ χ' : ℰ} :
    IsLADMMDualUpdate A a ζ z' y' χ χ' ↔ χ' = χ + ζ • (A z' + a - y') := by rfl
/-- Combined exact one-step LADMM transition (`paperv2.tex` `algo.alm`, `L685–692`). -/
def IsLADMMNextStep (f : Z → ℝ) (𝒵 : Set Z) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (z' : Z) (x' : M) (χ' : ℰ) : Prop :=
  IsLADMMXStep f embed Ψ A a ζ z χ x' ∧ IsLADMMZStep f 𝒵 A a ζ (Ψ (embed x')) χ z' ∧
    IsLADMMDualUpdate A a ζ z' (Ψ (embed x')) χ χ'
lemma isLADMMNextStep_def (f : Z → ℝ) (𝒵 : Set Z) (embed : M → Ξ) (Ψ : Ξ → ℰ)
    (A : Z →L[ℝ] ℰ) (a : ℰ) (ζ : ℝ) (z : Z) (χ : ℰ) (z' : Z) (x' : M) (χ' : ℰ) :
    IsLADMMNextStep f 𝒵 embed Ψ A a ζ z χ z' x' χ' = (IsLADMMXStep f embed Ψ A a ζ z χ x' ∧
      IsLADMMZStep f 𝒵 A a ζ (Ψ (embed x')) χ z' ∧
      IsLADMMDualUpdate A a ζ z' (Ψ (embed x')) χ χ') := by rfl
@[simp, grind =] lemma isLADMMNextStep_iff {f : Z → ℝ} {𝒵 : Set Z} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} {z : Z} {χ : ℰ} {z' : Z} {x' : M} {χ' : ℰ} :
    IsLADMMNextStep f 𝒵 embed Ψ A a ζ z χ z' x' χ' ↔ IsLADMMXStep f embed Ψ A a ζ z χ x' ∧
      IsLADMMZStep f 𝒵 A a ζ (Ψ (embed x')) χ z' ∧
      IsLADMMDualUpdate A a ζ z' (Ψ (embed x')) χ χ' := by rfl
/-- Any exact LADMM update decreases (or preserves) `L_ζ` when starting at `z ∈ 𝒵`. -/
theorem augLagrangian_next_le {f : Z → ℝ} {𝒵 : Set Z} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} {z : Z} (hz : z ∈ 𝒵) (x : M) {χ : ℰ}
    {z' : Z} {x' : M} {χ' : ℰ} (hstep : IsLADMMNextStep f 𝒵 embed Ψ A a ζ z χ z' x' χ') :
    augLagrangian f A a ζ z' (Ψ (embed x')) χ ≤ augLagrangian f A a ζ z (Ψ (embed x)) χ :=
  ((isLADMMZStep_iff.mp hstep.2.1).2 z hz).trans ((isLADMMXStep_iff.mp hstep.1) x)
end LADMMDefs

private lemma affine_comb {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : E →ₗ[ℝ] F) (c : F)
    (z₁ z₂ : E) {α β : ℝ} (hαβ : α + β = 1) :
    A (α • z₁ + β • z₂) + c = α • (A z₁ + c) + β • (A z₂ + c) := by
  rw [map_add, map_smul, map_smul]
  calc α • A z₁ + β • A z₂ + c
      = α • A z₁ + β • A z₂ + (α + β) • c := by rw [hαβ, one_smul]
    _ = α • (A z₁ + c) + β • (A z₂ + c) := by rw [add_smul, smul_add, smul_add]; abel
private lemma norm_sq_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {α β : ℝ} (hαβ : α + β = 1) :
    ‖α • u + β • v‖ ^ 2 = α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 - α * β * ‖u - v‖ ^ 2 := by
  have hcomm : inner ℝ v u = inner ℝ u v := (real_inner_comm v u).symm
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq (u - v)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hcomm]
  calc α * (α * inner ℝ u u + β * inner ℝ u v) + β * (α * inner ℝ u v + β * inner ℝ v v)
      = (α + β) * (α * inner ℝ u u + β * inner ℝ v v) -
          α * β * (inner ℝ u u - inner ℝ u v - (inner ℝ u v - inner ℝ v v)) := by ring
    _ = _ := by rw [hαβ, one_mul]
/-- Convexity of the `z`-subproblem `z ↦ augLagrangian f A a ζ z y χ` over a convex set `𝒵`
whenever `f` is convex on `𝒵` and `0 ≤ ζ`. -/
theorem convexOn_augLagrangian_left {f : Z → ℝ} {𝒵 : Set Z} {A : Z →L[ℝ] ℰ} {a : ℰ}
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hf : ConvexOn ℝ 𝒵 f) (y χ : ℰ) :
    ConvexOn ℝ 𝒵 (fun z ↦ augLagrangian f A a ζ z y χ) := by
  refine ⟨hf.1, fun z₁ hz₁ z₂ hz₂ α β hα hβ hαβ ↦ ?_⟩
  let r : Z → ℰ := fun z ↦ A z + (a - y)
  have hr : r (α • z₁ + β • z₂) = α • r z₁ + β • r z₂ := affine_comb A.toLinearMap (a - y) z₁ z₂ hαβ
  have hlin : inner ℝ (r (α • z₁ + β • z₂)) χ = α * inner ℝ (r z₁) χ + β * inner ℝ (r z₂) χ := by
    rw [hr, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hnorm_le : ‖r (α • z₁ + β • z₂)‖ ^ 2 ≤ α * ‖r z₁‖ ^ 2 + β * ‖r z₂‖ ^ 2 := by
    rw [hr, norm_sq_comb _ _ hαβ]; nlinarith [mul_nonneg hα hβ, sq_nonneg ‖r z₁ - r z₂‖]
  have hf_le := hf.2 hz₁ hz₂ hα hβ hαβ
  simp only [smul_eq_mul] at hf_le ⊢; simp only [augLagrangian_apply]
  have hr_eq (z : Z) : A z + a - y = r z := by simp only [r]; abel
  simp_rw [hr_eq]; nlinarith
/-- Strict convexity of the `z`-subproblem when `f` is convex on `𝒵`, `0 < ζ`, and `A` is
injective. -/
theorem strictConvexOn_augLagrangian_left {f : Z → ℝ} {𝒵 : Set Z} {A : Z →L[ℝ] ℰ} {a : ℰ}
    {ζ : ℝ} (hζ : 0 < ζ) (hA : Function.Injective A) (hf : ConvexOn ℝ 𝒵 f) (y χ : ℰ) :
    StrictConvexOn ℝ 𝒵 (fun z ↦ augLagrangian f A a ζ z y χ) := by
  refine ⟨hf.1, fun z₁ hz₁ z₂ hz₂ hne α β hα hβ hαβ ↦ ?_⟩
  let r : Z → ℰ := fun z ↦ A z + (a - y)
  have hr : r (α • z₁ + β • z₂) = α • r z₁ + β • r z₂ := affine_comb A.toLinearMap (a - y) z₁ z₂ hαβ
  have hlin : inner ℝ (r (α • z₁ + β • z₂)) χ = α * inner ℝ (r z₁) χ + β * inner ℝ (r z₂) χ := by
    rw [hr, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hrne : r z₁ - r z₂ ≠ 0 := fun h0 ↦ hne <| hA <| sub_eq_zero.mp <| by
    have : A z₁ - A z₂ = r z₁ - r z₂ := by simp only [r]; abel
    rwa [this]
  have hnorm_lt : ‖r (α • z₁ + β • z₂)‖ ^ 2 < α * ‖r z₁‖ ^ 2 + β * ‖r z₂‖ ^ 2 := by
    rw [hr, norm_sq_comb _ _ hαβ]
    linarith [mul_pos (mul_pos hα hβ) (sq_pos_of_pos (norm_pos_iff.mpr hrne))]
  have hf_le := hf.2 hz₁ hz₂ hα.le hβ.le hαβ
  simp only [smul_eq_mul] at hf_le ⊢; simp only [augLagrangian_apply]
  have hr_eq (z : Z) : A z + a - y = r z := by simp only [r]; abel
  simp_rw [hr_eq]; nlinarith
private lemma unaugment_min_of_convex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → ℝ) {S : Set E}
    (hS : Convex ℝ S) (hg : ConvexOn ℝ S g) (q : E → F)
    (hq : ∀ (x y : E) (α β : ℝ), α + β = 1 → q (α • x + β • y) = α • q x + β • q y)
    {ζ : ℝ} (hζ : 0 ≤ ζ) {x : E} (hx : x ∈ S) (hqx : q x = 0)
    (hmin : ∀ x' ∈ S, g x ≤ g x' + (ζ / 2) * ‖q x'‖ ^ 2) : ∀ x' ∈ S, g x ≤ g x' := by
  intro x' hx'; by_contra! hlt
  let δ := g x - g x'; have hδ : 0 < δ := sub_pos.mpr hlt
  let M := (ζ / 2) * ‖q x'‖ ^ 2; have hM : 0 ≤ M := by positivity
  let t := min (1 : ℝ) (δ / (2 * (M + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_leM : t ≤ δ / (2 * (M + 1)) := min_le_right _ _
  let xt := (1 - t) • x + t • x'
  have hxt_S : xt ∈ S := hS hx hx' (by linarith) ht_pos.le (by ring)
  have hqxt : q xt = t • q x' := by rw [hq x x' (1 - t) t (by ring), hqx, smul_zero, zero_add]
  have hnorm_xt : (ζ / 2) * ‖q xt‖ ^ 2 = t ^ 2 * M := by
    rw [hqxt, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]; dsimp [M]; ring
  have hgxt : g xt ≤ (1 - t) * g x + t * g x' := hg.2 hx hx' (by linarith) ht_pos.le (by ring)
  have hsub := hmin xt hxt_S
  have hM_bound : t * M ≤ δ / 2 := (mul_le_mul_of_nonneg_right ht_leM hM).trans <| by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  nlinarith
/-- Any fixed point `(z, x, χ)` of exact LADMM (for convex `𝒵`, `Y`, convex `f`, `0 < ζ`, and a
smooth lift `(embed, Ψ)` of `Y`) is a Lagrangian saddle point of `(L)`, hence globally optimal for
`(C)` (`paperv2.tex` `L703`). -/
theorem isLagrangianSaddlePoint_of_ladmm_fixedPoint
    {F M Ξ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ω M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {f : Z → ℝ} {𝒵 : Set Z} {Y : Set ℰ} {embed : M → Ξ} {Ψ : Ξ → ℰ}
    (h𝒵 : Convex ℝ 𝒵) (hY : Convex ℝ Y) (hf : ConvexOn ℝ 𝒵 f)
    (hLift : IsSmoothLift (F := F) (M := M) embed Ψ Y)
    {A : Z →L[ℝ] ℰ} {a : ℰ} {ζ : ℝ} (hζ : 0 < ζ) {z : Z} {x : M} {χ : ℰ}
    (hfix : IsLADMMNextStep f 𝒵 embed Ψ A a ζ z χ z x χ) :
    IsLagrangianSaddlePoint f 𝒵 Y A a z (Ψ (embed x)) χ ∧
      IsConstrainedOptimal f 𝒵 Y A a (z, Ψ (embed x)) := by
  rw [isLADMMNextStep_iff, isLADMMXStep_iff, isLADMMZStep_iff, isLADMMDualUpdate_iff] at hfix
  have heq_zero : A z + a - Ψ (embed x) = 0 := by
    have hsm : ζ • (A z + a - Ψ (embed x)) = 0 := by
      simpa using congrArg (· - χ) hfix.2.2.symm
    exact (smul_eq_zero.mp hsm).resolve_left hζ.ne'
  have hz_mem : z ∈ 𝒵 := hfix.2.1.1
  have hy_mem : Ψ (embed x) ∈ Y := hLift.mem_of x
  have hz_min : ∀ z' ∈ 𝒵,
      Lagrangian f A a z (Ψ (embed x)) χ ≤ Lagrangian f A a z' (Ψ (embed x)) χ := by
    refine unaugment_min_of_convex (fun z' ↦ Lagrangian f A a z' (Ψ (embed x)) χ) h𝒵
      ⟨h𝒵, fun u hu v hv α β hα hβ hαβ ↦ ?_⟩ (fun z' ↦ A z' + (a - Ψ (embed x)))
      (fun u v α β hαβ ↦ affine_comb A.toLinearMap _ u v hαβ) hζ.le hz_mem
      (by simpa [add_sub_assoc] using heq_zero) fun z' hz' ↦ ?_
    · have hc : A (α • u + β • v) + (a - Ψ (embed x)) =
          α • (A u + (a - Ψ (embed x))) + β • (A v + (a - Ψ (embed x))) :=
        affine_comb A.toLinearMap (a - Ψ (embed x)) u v hαβ
      have hfu := hf.2 hu hv hα hβ hαβ
      simp only [smul_eq_mul] at hfu ⊢
      simp only [Lagrangian_apply, add_sub_assoc, hc, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      linarith
    · have hzm := hfix.2.1.2 z' hz'
      simp only [augLagrangian_apply, Lagrangian_apply, heq_zero] at hzm ⊢
      have hsub : A z' + a - Ψ (embed x) = A z' + (a - Ψ (embed x)) := add_sub_assoc _ _ _
      rw [← hsub]; simpa using hzm
  have hy_min : ∀ y' ∈ Y,
      Lagrangian f A a z (Ψ (embed x)) χ ≤ Lagrangian f A a z y' χ := by
    have hy_aff : ∀ u v : ℰ, ∀ α β : ℝ, α + β = 1 →
        A z + a - (α • u + β • v) = α • (A z + a - u) + β • (A z + a - v) := by
      intro u v α β hαβ
      calc A z + a - (α • u + β • v)
          = (α + β) • (A z + a) - (α • u + β • v) := by rw [hαβ, one_smul]
        _ = α • (A z + a - u) + β • (A z + a - v) := by
          rw [add_smul]; simp only [smul_sub]; abel
    refine unaugment_min_of_convex (fun y' ↦ Lagrangian f A a z y' χ) hY
      ⟨hY, fun u _ v _ α β _ _ hαβ ↦ ?_⟩ (fun y' ↦ A z + a - y') hy_aff hζ.le hy_mem
      heq_zero fun y' hy' ↦ ?_
    · have hc := hy_aff u v α β hαβ
      have hf1 : f z = α * f z + β * f z := by linear_combination -f z * hαβ
      simp only [Lagrangian_apply, hc, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        smul_eq_mul]
      linarith
    · obtain ⟨x', rfl⟩ := hLift.exists_preimage hy'
      simpa [augLagrangian_apply, Lagrangian_apply, heq_zero] using hfix.1 x'
  have hsaddle : IsLagrangianSaddlePoint f 𝒵 Y A a z (Ψ (embed x)) χ := by
    refine ⟨hz_mem, hy_mem, fun z' hz' y' hy' ↦ ?_, fun χ' ↦ ?_⟩
    · have h1 := hz_min z' hz'; have h2 := hy_min y' hy'
      have hsep : Lagrangian f A a z' y' χ + Lagrangian f A a z (Ψ (embed x)) χ =
          Lagrangian f A a z' (Ψ (embed x)) χ + Lagrangian f A a z y' χ := by
        simp only [Lagrangian_apply, inner_sub_left, inner_add_left]; ring
      linarith
    · simp only [Lagrangian_apply, heq_zero, inner_zero_left, add_zero, le_rfl]
  exact ⟨hsaddle, hsaddle.isConstrainedOptimal⟩
end ConstrainedAndLADMM

/-! ### Closed-form univariate quadratic `z`-subproblem for `exp.ref2` (`L709–712`) -/

section ExampleRef2
variable {m : ℕ} {d : Fin m → ℕ}
/-- Quadratic leading coefficient `(ζ / 2) ‖I / d̄ - φ‖²` for `exp.ref2` (`L709–712`). -/
noncomputable def thresholdAugCoeffA (ζ : ℝ) (φ : HermTensorSpace d) : ℝ :=
  (ζ / 2) * ‖maximallyMixedState d - φ‖ ^ 2
lemma thresholdAugCoeffA_def (ζ : ℝ) (φ : HermTensorSpace d) :
    thresholdAugCoeffA ζ φ = (ζ / 2) * ‖maximallyMixedState d - φ‖ ^ 2 := by rfl
/-- Linear coefficient `1 + ⟨I / d̄ - φ, χ⟩ + ζ ⟨I / d̄ - φ, φ - y⟩` for `exp.ref2`. -/
noncomputable def thresholdAugCoeffB (ζ : ℝ) (φ y χ : HermTensorSpace d) : ℝ :=
  1 + inner ℝ (maximallyMixedState d - φ) χ + ζ * inner ℝ (maximallyMixedState d - φ) (φ - y)
lemma thresholdAugCoeffB_def (ζ : ℝ) (φ y χ : HermTensorSpace d) :
    thresholdAugCoeffB ζ φ y χ = 1 + inner ℝ (maximallyMixedState d - φ) χ +
      ζ * inner ℝ (maximallyMixedState d - φ) (φ - y) := by rfl
/-- Constant term `⟨φ - y, χ⟩ + (ζ / 2) ‖φ - y‖²` for `exp.ref2`. -/
noncomputable def thresholdAugConstC (ζ : ℝ) (φ y χ : HermTensorSpace d) : ℝ :=
  inner ℝ (φ - y) χ + (ζ / 2) * ‖φ - y‖ ^ 2
lemma thresholdAugConstC_def (ζ : ℝ) (φ y χ : HermTensorSpace d) :
    thresholdAugConstC ζ φ y χ = inner ℝ (φ - y) χ + (ζ / 2) * ‖φ - y‖ ^ 2 := by rfl
/-- Exact univariate quadratic expansion of the augmented Lagrangian of `thresholdProgram K φ` in
`z` (`paperv2.tex` `exp.ref2`, `L709–712`). -/
theorem augLagrangian_thresholdProgram_eq (K : ProperCone ℝ (HermTensorSpace d))
    (φ : HermTensorSpace d) (ζ z : ℝ) (y χ : HermTensorSpace d) :
    augLagrangian (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
      (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ z y χ =
      thresholdAugCoeffA ζ φ * z ^ 2 + thresholdAugCoeffB ζ φ y χ * z +
        thresholdAugConstC ζ φ y χ := by
  let u := maximallyMixedState d - φ; let v := φ - y
  have hcost : inner ℝ (thresholdProgram K φ).cost z = z := by
    change inner ℝ (1 : ℝ) z = z; simp
  have hres : (thresholdProgram K φ).linMap z + (thresholdProgram K φ).offset - y =
      z • u + v := by
    rw [thresholdProgram_linMap_apply]; change z • u + φ - y = z • u + (φ - y); abel
  have hnorm : ‖z • u + v‖ ^ 2 = z ^ 2 * ‖u‖ ^ 2 + 2 * z * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
      ← real_inner_self_eq_norm_sq v]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm v u]; ring
  rw [augLagrangian_apply, hcost, hres, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    hnorm, thresholdAugCoeffA_def, thresholdAugCoeffB_def, thresholdAugConstC_def]
  change z + (z * inner ℝ u χ + inner ℝ v χ) +
      (ζ / 2) * (z ^ 2 * ‖u‖ ^ 2 + 2 * z * inner ℝ u v + ‖v‖ ^ 2) =
    (ζ / 2 * ‖u‖ ^ 2) * z ^ 2 + (1 + inner ℝ u χ + ζ * inner ℝ u v) * z +
      (inner ℝ v χ + ζ / 2 * ‖v‖ ^ 2)
  ring
/-- Closed-form global argmin `z* = max 0 (-b / (2 * a))` for the `z`-subproblem of
`thresholdProgram K φ` over `[0, ∞)` when `0 < ζ` and `φ ≠ maximallyMixedState d` (`exp.ref2`).
-/
theorem thresholdProgram_zStep_closedForm (K : ProperCone ℝ (HermTensorSpace d))
    {φ : HermTensorSpace d} (hφ : φ ≠ maximallyMixedState d) {ζ : ℝ} (hζ : 0 < ζ)
    (y χ : HermTensorSpace d) :
    let a := thresholdAugCoeffA ζ φ; let b := thresholdAugCoeffB ζ φ y χ
    let zStar := max (0 : ℝ) (-b / (2 * a))
    0 < a ∧
      IsLADMMZStep (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
        ((thresholdProgram K φ).coneZ : Set ℝ)
        (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ y χ zStar ∧
      ∀ z' : ℝ, IsLADMMZStep (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
        ((thresholdProgram K φ).coneZ : Set ℝ)
        (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ y χ z' → z' = zStar := by
  intro a b zStar
  have ha_pos : 0 < a :=
    mul_pos (half_pos hζ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hφ.symm)))
  have hquad (z : ℝ) :
      augLagrangian (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
        (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ z y χ -
      augLagrangian (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
        (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ zStar y χ =
      a * (z ^ 2 - zStar ^ 2) + b * (z - zStar) := by
    rw [augLagrangian_thresholdProgram_eq, augLagrangian_thresholdProgram_eq]; dsimp [a, b]; ring
  have hb_pos_of (hneg : -b / (2 * a) < 0) : 0 < b :=
    have h := (div_neg_iff.mp hneg).elim (fun h ↦ absurd h.2 (by linarith)) (fun h ↦ h.1)
    by linarith
  have hdiff_nonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ a * (z ^ 2 - zStar ^ 2) + b * (z - zStar) := by
    intro z hz; rcases le_or_gt 0 (-b / (2 * a)) with hneg | hneg
    · have hzStar : zStar = -b / (2 * a) := max_eq_right hneg
      have hb_eq : b = -2 * a * zStar := by rw [hzStar]; field_simp [ha_pos.ne']
      rw [hb_eq]; nlinarith [mul_nonneg ha_pos.le (sq_nonneg (z - zStar))]
    · have hzStar : zStar = 0 := max_eq_left hneg.le
      rw [hzStar]; nlinarith [sq_nonneg z, hb_pos_of hneg]
  have hzStar_coneZ : zStar ∈ ((thresholdProgram K φ).coneZ : Set ℝ) :=
    show zStar ∈ ProperCone.positive ℝ ℝ from
      (ProperCone.mem_positive (R := ℝ)).mpr (le_max_left _ _)
  have hstep : IsLADMMZStep (fun z ↦ inner ℝ (thresholdProgram K φ).cost z)
      ((thresholdProgram K φ).coneZ : Set ℝ)
      (thresholdProgram K φ).linMap (thresholdProgram K φ).offset ζ y χ zStar := by
    rw [isLADMMZStep_iff]
    refine ⟨hzStar_coneZ, fun z hz ↦ ?_⟩
    rw [← sub_nonneg, hquad z]; exact hdiff_nonneg z ((ProperCone.mem_positive (R := ℝ)).mp hz)
  refine ⟨ha_pos, hstep, fun z' hz' ↦ ?_⟩
  rw [isLADMMZStep_iff] at hz' hstep
  have h0 : a * (z' ^ 2 - zStar ^ 2) + b * (z' - zStar) = 0 := by
    have h1 := hz'.2 zStar hzStar_coneZ; have h2 := hstep.2 z' hz'.1; linarith [hquad z']
  have hz'_nonneg : 0 ≤ z' := (ProperCone.mem_positive (R := ℝ)).mp hz'.1
  rcases le_or_gt 0 (-b / (2 * a)) with hneg | hneg
  · have hzStar : zStar = -b / (2 * a) := max_eq_right hneg
    have hb_eq : b = -2 * a * zStar := by rw [hzStar]; field_simp [ha_pos.ne']
    rw [hb_eq] at h0
    have hsq : a * (z' - zStar) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left ha_pos.ne'))
  · have hzStar : zStar = 0 := max_eq_left hneg.le
    rw [hzStar] at h0 ⊢; nlinarith [sq_nonneg z', hb_pos_of hneg]
/-- Degenerate boundary case of `exp.ref2` when `φ = maximallyMixedState d`: `a = 0`, `b = 1`,
and `z* = 0` is the unique minimizer over `[0, ∞)`. -/
theorem thresholdProgram_zStep_maximallyMixed (K : ProperCone ℝ (HermTensorSpace d))
    (ζ : ℝ) (y χ : HermTensorSpace d) :
    thresholdAugCoeffA ζ (maximallyMixedState d) = 0 ∧
      thresholdAugCoeffB ζ (maximallyMixedState d) y χ = 1 ∧
      IsLADMMZStep (fun z ↦ inner ℝ (thresholdProgram K (maximallyMixedState d)).cost z)
        ((thresholdProgram K (maximallyMixedState d)).coneZ : Set ℝ)
        (thresholdProgram K (maximallyMixedState d)).linMap
        (thresholdProgram K (maximallyMixedState d)).offset ζ y χ 0 ∧
      ∀ z' : ℝ,
        IsLADMMZStep (fun z ↦ inner ℝ (thresholdProgram K (maximallyMixedState d)).cost z)
          ((thresholdProgram K (maximallyMixedState d)).coneZ : Set ℝ)
          (thresholdProgram K (maximallyMixedState d)).linMap
          (thresholdProgram K (maximallyMixedState d)).offset ζ y χ z' → z' = 0 := by
  have ha0 : thresholdAugCoeffA ζ (maximallyMixedState d) = 0 := by simp [thresholdAugCoeffA]
  have hb1 : thresholdAugCoeffB ζ (maximallyMixedState d) y χ = 1 := by simp [thresholdAugCoeffB]
  have hval (z : ℝ) :
      augLagrangian (fun z ↦ inner ℝ (thresholdProgram K (maximallyMixedState d)).cost z)
        (thresholdProgram K (maximallyMixedState d)).linMap
        (thresholdProgram K (maximallyMixedState d)).offset ζ z y χ =
      z + thresholdAugConstC ζ (maximallyMixedState d) y χ := by
    rw [augLagrangian_thresholdProgram_eq, ha0, hb1]; ring
  have h0_coneZ : (0 : ℝ) ∈ ((thresholdProgram K (maximallyMixedState d)).coneZ : Set ℝ) :=
    show (0 : ℝ) ∈ ProperCone.positive ℝ ℝ from (ProperCone.mem_positive (R := ℝ)).mpr le_rfl
  refine ⟨ha0, hb1, isLADMMZStep_iff.mpr ⟨h0_coneZ, fun z hz ↦ ?_⟩, fun z' hz' ↦ ?_⟩
  · rw [hval, hval]; linarith [(ProperCone.mem_positive (R := ℝ)).mp hz]
  · have hle := (isLADMMZStep_iff.mp hz').2 0 h0_coneZ
    rw [hval, hval] at hle; linarith [(ProperCone.mem_positive (R := ℝ)).mp hz'.1]
end ExampleRef2

attribute [nolint defsWithUnderscore]
  IsUPOptimal IsUPLocalMin IsSmoothLift liftedObjective spuriousCostTensor spuriousLiftPoint
  unipartiteRealFactorMat unipartiteHermFactorMat constrainedFeasible IsConstrainedOptimal
  Lagrangian augLagrangian IsLagrangianSaddlePoint IsLADMMXStep IsLADMMApproxXStep
  IsLADMMZStep IsLADMMDualUpdate IsLADMMNextStep thresholdAugCoeffA thresholdAugCoeffB
  thresholdAugConstC

end Papers.arxiv_2511_05258

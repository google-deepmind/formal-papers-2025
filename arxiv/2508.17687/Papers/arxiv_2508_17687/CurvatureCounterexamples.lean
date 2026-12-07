module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Magueresse, Santiago Badia, "A
   convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
   nonlinear approximation spaces", arXiv:2508.17687 (v2), https://arxiv.org/abs/2508.17687v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2508_17687.SettingAndAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Literal-Statement Counterexamples for Notes 4 and 5 (`arXiv:2508.17687v2`)

Explicit counterexamples for the literal-statement adjustments in Notes 4 and 5 of
`Papers/arxiv_2508_17687/README.md`: `counterexample_literal_bounds_best_linear` /
`counterexample_literal_beta_max` (Note 4), and `counterexample_literal_energyNorm_bound` /
`counterexample_literal_curvature_criterion` (Note 5).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_17687

open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Private Euclidean and calculus helpers -/
section PrivateHelpers

private lemma norm_sq_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
private lemma norm_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl1, Real.sqrt_sq_eq_abs]
private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
private lemma innerSL_symm_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) :
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u v =
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v u :=
  real_inner_comm v u
private lemma innerSL_coercive_eucl2 (u : EuclideanSpace ℝ (Fin 2)) : (1 : ℝ) * ‖u‖ ^ 2 ≤
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u u := by
  change (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq, one_mul]
private lemma isCompact_Icc_eucl1 (a b : ℝ) :
    IsCompact {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} := by
  have himg : {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc a b := by
    ext ξ; refine ⟨fun hξ ↦ ⟨ξ 0, hξ, by ext i; fin_cases i; simp⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [himg]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
private lemma convex_Icc_eucl1 (a b : ℝ) :
    Convex ℝ {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))
private lemma nonempty_Icc_eucl1 {a b : ℝ} (hab : a ≤ b) :
    ({ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b}).Nonempty :=
  ⟨EuclideanSpace.single 0 a, by simp [hab]⟩
private lemma gramMinEig_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ϕ : XAmb → Fin 1 → U) (ξ : XAmb) : gramMinEig ϕ ξ = ‖ϕ ξ 0‖ ^ 2 := by
  have hM := Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)
  have hray : ∀ c : Fin 1 → ℝ, dotProduct c (gramMatrix ϕ ξ *ᵥ c) =
      (gramMatrix ϕ ξ) 0 0 * dotProduct c c := fun c ↦ by simp [dotProduct, mulVec]; ring
  rw [gramMinEig_def, le_antisymm (hM.minEigenvalue_le_maxEigenvalue.trans <|
      hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by rw [← gramMatrix_def, hray])
    (hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by rw [← gramMatrix_def, hray]),
    gramMatrix_apply, real_inner_self_eq_norm_sq]
private lemma stiffnessMaxEig_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin 1 → U) (ξ : XAmb) : stiffnessMaxEig a ϕ ξ = a (ϕ ξ 0) (ϕ ξ 0) := by
  have hM := isSymm_stiffnessMatrix ha_symm ϕ ξ
  have hray : ∀ c : Fin 1 → ℝ, dotProduct c (stiffnessMatrix a ϕ ξ *ᵥ c) =
      (stiffnessMatrix a ϕ ξ) 0 0 * dotProduct c c := fun c ↦ by simp [dotProduct, mulVec]; ring
  rw [stiffnessMaxEig_eq ha_symm, le_antisymm (hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      by rw [hray]) ((hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by rw [hray]).trans
      hM.minEigenvalue_le_maxEigenvalue), stiffnessMatrix_apply]
private lemma bestLinearParams_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin 1 → U}
    {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ) :
    bestLinearParams a ℓ ϕ ξ = WithLp.toLp 2 ![ℓ (ϕ ξ 0) / a (ϕ ξ 0) (ϕ ξ 0)] := by
  have ha_pos := lt_of_lt_of_le (mul_pos hα (gramMinEig_fin1 ϕ ξ ▸ hω)) (ha_coer (ϕ ξ 0))
  refine (eq_bestLinearParams_of_stiffnessCLM_eq_loadVec ha_symm hα ha_coer hω ?_).symm
  ext i; fin_cases i; simp only [stiffnessCLM_apply_coord, loadVec_apply, realisation_def,
    Fin.sum_univ_one, Matrix.cons_val_zero, map_smul, smul_apply, smul_eq_mul]
  exact div_mul_cancel₀ _ ha_pos.ne'
private lemma bestLinearParams_innerSL_fin1 (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    {ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2)}
    {ξ : EuclideanSpace ℝ (Fin 1)} (hω : 0 < gramMinEig ϕ ξ) :
    bestLinearParams (innerSL ℝ) ℓ ϕ ξ = WithLp.toLp 2 ![ℓ (ϕ ξ 0) / ‖ϕ ξ 0‖ ^ 2] := by
  rw [bestLinearParams_fin1 innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2 ℓ hω]
  change WithLp.toLp 2 ![ℓ (ϕ ξ 0) / ⟪ϕ ξ 0, ϕ ξ 0⟫_ℝ] = _; rw [real_inner_self_eq_norm_sq]
private lemma basisNorm_fin1 {U : Type*} [SeminormedAddCommGroup U] (φ : Fin 1 → U) :
    basisNorm φ = ‖φ 0‖ := by rw [basisNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
private lemma bestNonlinearSet_eq_zero {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) {nL : ℕ}
    (ϕ : EuclideanSpace ℝ (Fin 1) → Fin nL → U) {X : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X) (hω : ∀ ξ ∈ X, 0 < gramMinEig ϕ ξ)
    (hmin : ∀ ξ : EuclideanSpace ℝ (Fin 1), reducedEnergy a ℓ ϕ 0 ≤ reducedEnergy a ℓ ϕ ξ)
    (huniq : ∀ ξ ∈ X, reducedEnergy a ℓ ϕ ξ = reducedEnergy a ℓ ϕ 0 → ξ = 0) :
    bestNonlinearSet a ℓ ϕ X = {(0 : EuclideanSpace ℝ (Fin 1))} := by
  have hinf : discreteEnergyInf a ℓ ϕ X = reducedEnergy a ℓ ϕ 0 := by
    rw [discreteEnergyInf_eq_sInf_reducedEnergy ha_symm hα ha_coer ℓ ϕ hω]
    exact le_antisymm (csInf_le ⟨_, by rintro _ ⟨ξ, _, rfl⟩; exact hmin ξ⟩ ⟨0, h0, rfl⟩)
      (le_csInf (Set.Nonempty.image _ ⟨0, h0⟩) (by rintro _ ⟨ξ, _, rfl⟩; exact hmin ξ))
  ext ξ; rw [mem_bestNonlinearSet_iff, mem_singleton_iff, hinf]
  exact ⟨fun ⟨hξ, heq⟩ ↦ huniq ξ hξ heq, by rintro rfl; exact ⟨h0, rfl⟩⟩

end PrivateHelpers

/-! ### Note 4: Unsquared `‖ϕ‖_{U,2,∞}` in `κ_max` and `β_max` (`4.convergence.tex`) -/
section Note4

/-- Anisotropic bilinear form `a(u, v) = u 0 * v 0 + 100 * u 1 * v 1` (`α = 1`, `‖a‖ = 100`). -/
def note4Bilin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (100 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)
/-- Definitional unfolding of `note4Bilin`. -/
theorem note4Bilin_def :
    note4Bilin = (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
      (100 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) := by
  rfl
/-- Pointwise evaluation `note4Bilin u v = u 0 * v 0 + 100 * u 1 * v 1`. -/
@[simp, grind =] theorem note4Bilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    note4Bilin u v = u 0 * v 0 + 100 * u 1 * v 1 := by
  rw [note4Bilin_def]; simp; ring
/-- Load functional `ℓ(v) = v 0` on `EuclideanSpace ℝ (Fin 2)` for Note 4. -/
def note4Load : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
/-- Definitional unfolding of `note4Load`. -/
theorem note4Load_def : note4Load = EuclideanSpace.proj (𝕜 := ℝ) 0 := by rfl
/-- Pointwise evaluation `note4Load v = v 0`. -/
@[simp, grind =] theorem note4Load_apply (v : EuclideanSpace ℝ (Fin 2)) :
    note4Load v = v 0 := by rw [note4Load_def]; rfl
/-- Nonlinear parameter interval `X = {ξ ∈ ℝ^1 : ξ 0 ∈ [0, 1]}` for Note 4. -/
def note4ParamSet : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional unfolding of `note4ParamSet`. -/
theorem note4ParamSet_def :
    note4ParamSet = {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `note4ParamSet`. -/
@[simp, grind =] theorem mem_note4ParamSet_iff {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ note4ParamSet ↔ ξ 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- Scaled basis `ϕ(ξ) 0 = (1000, 1000 * ξ 0)` in `EuclideanSpace ℝ (Fin 2)` for Note 4. -/
def note4Basis (ξ : EuclideanSpace ℝ (Fin 1)) : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1000, 1000 * ξ 0]
/-- Definitional unfolding of `note4Basis`. -/
theorem note4Basis_def (ξ : EuclideanSpace ℝ (Fin 1)) :
    note4Basis ξ = fun _ ↦ WithLp.toLp 2 ![1000, 1000 * ξ 0] := by rfl
/-- Pointwise evaluation `note4Basis ξ k = (1000, 1000 * ξ 0)`. -/
@[simp, grind =] theorem note4Basis_apply (ξ : EuclideanSpace ℝ (Fin 1)) (k : Fin 1) :
    note4Basis ξ k = WithLp.toLp 2 ![1000, 1000 * ξ 0] := by rfl

private lemma norm_note4Bilin : ‖note4Bilin‖ = 100 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound note4Bilin (by norm_num) fun u ↦
      ContinuousLinearMap.opNorm_le_bound (note4Bilin u) (by positivity) fun v ↦ ?_
    rw [Real.norm_eq_abs, note4Bilin_apply]
    have hcs : (u 0 * v 0 + 100 * u 1 * v 1) ^ 2 ≤ (100 * ‖u‖ * ‖v‖) ^ 2 := by
      have h1 : (u 0 * v 0 + 100 * u 1 * v 1) ^ 2 ≤
          (u 0 ^ 2 + 100 * u 1 ^ 2) * (v 0 ^ 2 + 100 * v 1 ^ 2) := by
        nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
      have h2 := mul_le_mul
        (by linarith [sq_nonneg (u 0)] : u 0 ^ 2 + 100 * u 1 ^ 2 ≤ 100 * (u 0 ^ 2 + u 1 ^ 2))
        (by linarith [sq_nonneg (v 0)] : v 0 ^ 2 + 100 * v 1 ^ 2 ≤ 100 * (v 0 ^ 2 + v 1 ^ 2))
        (by positivity) (by positivity)
      rw [mul_pow, mul_pow, norm_sq_eucl2, norm_sq_eucl2]; nlinarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * ‖u‖ * ‖v‖)]
    exact Real.sqrt_le_sqrt hcs
  · have hnorm1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]; simp
    have hle := note4Bilin.le_opNorm₂ (EuclideanSpace.single (1 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1)
    rw [hnorm1, mul_one, mul_one, note4Bilin_apply] at hle
    simpa only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
      zero_add, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] using hle

private lemma norm_note4Load : ‖note4Load‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound note4Load zero_le_one fun v ↦ ?_) ?_
  · rw [Real.norm_eq_abs, note4Load_apply, one_mul, ← Real.sqrt_sq (abs_nonneg _),
      ← Real.sqrt_sq (norm_nonneg v), norm_sq_eucl2]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith [sq_nonneg (v 1)])
  · have hnorm0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]; simp
    have hle := note4Load.le_opNorm (EuclideanSpace.single (0 : Fin 2) 1)
    rw [hnorm0, mul_one, note4Load_apply] at hle
    simpa only [PiLp.single_apply, Fin.isValue, ↓reduceIte, norm_one] using hle

private lemma basisSupNorm_note4 :
    basisSupNorm note4Basis note4ParamSet = 1000 * Real.sqrt 2 := by
  have h1_mem : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ note4ParamSet := by simp
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      basisNorm (note4Basis ξ) = 1000 * Real.sqrt (1 + ξ 0 ^ 2) := fun ξ ↦ by
    rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]
    simp [show (1000 : ℝ) ^ 2 + (1000 * ξ 0) ^ 2 = 1000 ^ 2 * (1 + ξ 0 ^ 2) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1000 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
  have hub : ∀ y ∈ (fun ξ ↦ basisNorm (note4Basis ξ)) '' note4ParamSet,
      y ≤ 1000 * Real.sqrt 2 := by
    rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hval]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2])) (by norm_num)
  rw [basisSupNorm_def]
  exact le_antisymm (csSup_le ⟨_, _, h1_mem, rfl⟩ hub)
    (le_csSup ⟨1000 * Real.sqrt 2, hub⟩ ⟨WithLp.toLp 2 ![1], h1_mem, by
      dsimp only; rw [hval]; simp; norm_num⟩)

/-- Note 4 counterexample (`4.convergence.tex` lines 368, 376): with the unsquared
`κ_max^{lit} = (‖a‖ / α) * (‖ϕ‖_{U,2,∞} / ω_min)`, the literal second inequality of Lemma 7
for `‖w^best(ξ) - w^best(η)‖_2` fails (`< 1 / 5000 < 1 / 2000`). -/
theorem counterexample_literal_bounds_best_linear :
    let a := note4Bilin
    let ℓ := note4Load
    let X := note4ParamSet
    let ϕ := note4Basis
    let ξ : EuclideanSpace ℝ (Fin 1) := 0
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let κLit := (‖a‖ / 1) * (basisSupNorm ϕ X / (1000 ^ 2))
    (∀ u v : EuclideanSpace ℝ (Fin 2), a u v = a v u) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u) ∧
    ‖a‖ = 100 ∧ ‖ℓ‖ = 1 ∧ (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty) ∧
    (∀ ζ ∈ X, (1000 : ℝ) ^ 2 ≤ gramMinEig ϕ ζ) ∧
    basisSupNorm ϕ X = 1000 * Real.sqrt 2 ∧ ξ ∈ X ∧ η ∈ X ∧
    (1 + 2 * κLit) * (‖ℓ‖ / (1 * 1000 ^ 2)) * basisNorm (fun k ↦ ϕ ξ k - ϕ η k) <
      ‖bestLinearParams a ℓ ϕ ξ - bestLinearParams a ℓ ϕ η‖ := by
  dsimp only
  have ha_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), note4Bilin u v = note4Bilin v u :=
    fun u v ↦ by simp only [note4Bilin_apply]; ring
  have ha_coer : ∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ note4Bilin u u :=
    fun u ↦ by rw [norm_sq_eucl2, note4Bilin_apply]; nlinarith [sq_nonneg (u 1)]
  have hA1 : ∀ ζ : EuclideanSpace ℝ (Fin 1), (1000 : ℝ) ^ 2 ≤ gramMinEig note4Basis ζ :=
    fun ζ ↦ by rw [gramMinEig_fin1, norm_sq_eucl2]; simp; linarith [sq_nonneg (1000 * ζ 0)]
  have hw0 : bestLinearParams note4Bilin note4Load note4Basis 0 =
      WithLp.toLp 2 ![1 / 1000] := by
    rw [bestLinearParams_fin1 ha_symm zero_lt_one ha_coer note4Load
      (lt_of_lt_of_le (by norm_num) (hA1 0))]; ext i; fin_cases i; simp
  have hw1 : bestLinearParams note4Bilin note4Load note4Basis (WithLp.toLp 2 ![1 / 10]) =
      WithLp.toLp 2 ![1 / 2000] := by
    rw [bestLinearParams_fin1 ha_symm zero_lt_one ha_coer note4Load
      (lt_of_lt_of_le (by norm_num) (hA1 _))]; ext i; fin_cases i; simp; norm_num
  have hdiff_w : ‖bestLinearParams note4Bilin note4Load note4Basis 0 -
      bestLinearParams note4Bilin note4Load note4Basis (WithLp.toLp 2 ![1 / 10])‖ =
      1 / 2000 := by rw [hw0, hw1, norm_eucl1]; simp; norm_num
  have hdiff_phi : basisNorm (fun k ↦ note4Basis 0 k -
      note4Basis (WithLp.toLp 2 ![1 / 10]) k) = 100 := by
    rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]; simp; norm_num
  refine ⟨ha_symm, ha_coer, norm_note4Bilin, norm_note4Load,
    ⟨isCompact_Icc_eucl1 0 1, convex_Icc_eucl1 0 1, nonempty_Icc_eucl1 (by norm_num)⟩,
    fun ζ _ ↦ hA1 ζ, basisSupNorm_note4, by simp, by simp; norm_num, ?_⟩
  rw [norm_note4Bilin, norm_note4Load, basisSupNorm_note4, hdiff_phi, hdiff_w]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Note 4 secondary counterexample (`4.convergence.tex` line 188): the unsquared expression
`‖a‖ * ‖ϕ‖_{U,2,∞}` can be strictly smaller than `λ_max(A(0))` (`100 * 1000 √2 < 10^6`). -/
theorem counterexample_literal_beta_max :
    ‖note4Bilin‖ * basisSupNorm note4Basis note4ParamSet <
      stiffnessMaxEig note4Bilin note4Basis 0 := by
  have ha_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), note4Bilin u v = note4Bilin v u :=
    fun u v ↦ by simp only [note4Bilin_apply]; ring
  rw [norm_note4Bilin, basisSupNorm_note4, stiffnessMaxEig_fin1 ha_symm]; simp
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Note4

/-! ### Note 5: Energy-norm bound and Bregman-radius curvature criterion (`4.convergence.tex`) -/
section Note5

private lemma norm_innerSL_eucl1 :
    ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_) ?_
  · rw [one_mul, innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm u v
  · have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by rw [norm_eucl1]; simp
    have hle := (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ
      ).le_opNorm₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [h1, mul_one, mul_one, innerSL_apply_apply, real_inner_self_eq_norm_sq, h1] at hle
    simpa using hle

private lemma norm_innerSL_eucl2 :
    ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_) ?_
  · rw [one_mul, innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm u v
  · have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]; simp
    have hle := (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
      ).le_opNorm₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [h1, mul_one, mul_one, innerSL_apply_apply, real_inner_self_eq_norm_sq, h1] at hle
    simpa using hle

private lemma fderiv_proj_comp_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (η v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) η v = v 0 • g' (η 0) := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := η)
  have h := (hg (η 0)).hasFDerivAt.comp η hp
  have heq : (g ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0) := funext fun _ ↦ rfl
  rw [← heq, h.fderiv]; simp

private lemma fderiv_fderiv_proj_comp_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' g'' : ℝ → E} (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t) (η u v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0))) η u v =
      (u 0 * v 0) • g'' (η 0) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let S : E →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] E) :=
    { toFun := fun w ↦ p.smulRight w
      map_add' := fun x y ↦ by ext z; simp [smul_add]
      map_smul' := fun c x ↦ by ext z; simp [smul_comm (p z) c] }
  let SL : E →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] E) :=
    S.mkContinuous ‖p‖ fun w ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg p) (norm_nonneg w)) fun z ↦ by
        change ‖p z • w‖ ≤ ‖p‖ * ‖w‖ * ‖z‖
        rw [norm_smul, mul_assoc, mul_comm ‖w‖ ‖z‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (p.le_opNorm z) (norm_nonneg w)
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) = fun ζ ↦ SL (g' (ζ 0)) :=
    funext fun ζ ↦ ContinuousLinearMap.ext fun z ↦ by
      rw [fderiv_proj_comp_vec hg]; simp [SL, S, p]
  have h2 : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ SL (g' (ζ 0)))
      (SL.comp (p.smulRight (g'' (η 0)))) η := by
    have hp' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := η)
    have hp : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ g' (ζ 0))
        (p.smulRight (g'' (η 0))) η := by
      refine ((hg' (η 0)).hasFDerivAt.comp η hp').congr_fderiv ?_
      ext z; simp [p]
    exact SL.hasFDerivAt.comp η hp
  rw [h1, h2.fderiv]
  simp [SL, S, p, smul_smul]

private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![d₀, d₁]) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hfun : (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • e₀ + f₁ s • e₁ := by
    funext s; ext i; fin_cases i <;> simp [e₀, e₁]
  have hvec : WithLp.toLp 2 ![d₀, d₁] = d₀ • e₀ + d₁ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun, hvec]; exact (h₀.smul_const e₀).add (h₁.smul_const e₁)

private lemma contDiff_vec2 {f₀ f₁ : ℝ → ℝ} {m : WithTop ℕ∞}
    (h₀ : ContDiff ℝ m f₀) (h₁ : ContDiff ℝ m f₁) :
    ContDiff ℝ m (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  rw [show (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • e₀ + f₁ s • e₁ from by funext s; ext i; fin_cases i <;> simp [e₀, e₁]]
  exact (h₀.smul contDiff_const).add (h₁.smul contDiff_const)

/-- Note 5a counterexample (`4.convergence.tex` line 410): for `a = 4 • ⟪·, ·⟫` on `ℝ^1`
(`α = 4`, `‖a‖ = 4`), `α⁻¹ * ‖a‖ * ‖u‖ = 1 < 2 = ‖u‖_a`, disproving `‖·‖_a ≤ α⁻¹ ‖a‖ ‖·‖_U`. -/
theorem counterexample_literal_energyNorm_bound :
    let a : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (4 : ℝ) • innerSL ℝ
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    (∀ x y : EuclideanSpace ℝ (Fin 1), a x y = a y x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), (4 : ℝ) * ‖x‖ ^ 2 ≤ a x x) ∧
    ‖a‖ = 4 ∧ (4 : ℝ)⁻¹ * ‖a‖ * ‖u‖ < energyNorm a u := by
  dsimp only
  have hu : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by rw [norm_eucl1]; simp
  refine ⟨fun x y ↦ by
      rw [smul_apply, smul_apply, smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply,
        real_inner_comm],
    fun x ↦ by
      rw [smul_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul],
    ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_innerSL_eucl1, mul_one]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_innerSL_eucl1, mul_one, hu,
      energyNorm_def, smul_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hu,
      smul_eq_mul, show (4 : ℝ) * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Note 5b counterexample (`4.convergence.tex` lines 411–416): even with `a = innerSL ℝ`
(`α = ‖a‖ = 1`), `κLit = κ_max = 1`, `cLit = 4`, and `Λ_ψ★(1/50) = X`, the literal curvature
criterion using `ρ` instead of `‖ξ★ - ξ‖` (`√(2 ρ / μ)`) holds everywhere on `X`, yet `K^red`
fails to be directionally convex on `Λ_ψ★(1/50)`. -/
theorem counterexample_literal_curvature_criterion :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ha_coer : ∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u := fun u ↦ by
      dsimp only [a]; rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5)}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun ξ _ ↦ WithLp.toLp 2 ![Real.cos (6 * ξ 0), Real.sin (6 * ξ 0)]
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ρ : ℝ := 1 / 50
    let κLit := (‖a‖ / 1) * (basisSupNorm ϕ X / 1)
    let cLit := 2 * κLit * (1 + κLit) * ‖ℓ‖ / 1
    (∀ u v : EuclideanSpace ℝ (Fin 2), a u v = a v u) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u) ∧
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty) ∧
    (StrongConvexOn X 1 ψ ∧ ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ) ∧
    (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧ basisSupNorm ϕ X = 1 ∧
    (∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, basisNorm (fun k ↦ ϕ ζ₁ k - ϕ ζ₂ k) ≤ 6 * ‖ζ₁ - ζ₂‖) ∧
    (∀ ζ ∈ X, ∀ k : Fin 1, ContDiffAt ℝ 2 (fun η ↦ ϕ η k) ζ) ∧
    (∀ ζ ∈ X, ContDiffAt ℝ 2 (reducedRealisation a ℓ ϕ) ζ) ∧
    bestNonlinearSet a ℓ ϕ X = {0} ∧ bregmanBasin a ℓ ϕ X ψ ρ = X ∧
    sInf ((fun v ↦ energyNorm a (v - exactSolution zero_lt_one ha_coer ℓ)) ''
      approxSpace ϕ X) = 0 ∧
    (∀ ξ ∈ bregmanBasin a ℓ ϕ X ψ ρ, ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
      ∀ η ∈ segment ℝ ξ ξStar,
        (cLit * 6 * ρ + sInf ((fun v ↦
          energyNorm a (v - exactSolution zero_lt_one ha_coer ℓ)) ''
            approxSpace ϕ X)) *
          energyNorm a (fderiv ℝ (fderiv ℝ (reducedRealisation a ℓ ϕ)) η
            (ξStar - ξ) (ξStar - ξ)) ≤
          energyNorm a (fderiv ℝ (reducedRealisation a ℓ ϕ) η (ξStar - ξ)) ^ 2) ∧
    ¬ IsDirectionallyConvexOn a ℓ ϕ X ψ (bregmanBasin a ℓ ϕ X ψ ρ) := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5)}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ _ ↦ WithLp.toLp 2 ![Real.cos (6 * ξ 0), Real.sin (6 * ξ 0)]
  have hℓ_apply : ∀ v : EuclideanSpace ℝ (Fin 2), ℓ v = v 0 := fun _ ↦ rfl
  have hℓ_norm : ‖ℓ‖ = 1 := norm_note4Load
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 (-1 / 5) (1 / 5)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]; norm_num
  have hϕ_norm_sq : ∀ ζ : EuclideanSpace ℝ (Fin 1), ‖ϕ ζ 0‖ ^ 2 = 1 := fun ζ ↦ by
    rw [norm_sq_eucl2]; simp [ϕ, Real.cos_sq_add_sin_sq]
  have hA1 : ∀ ζ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ≤ gramMinEig ϕ ζ := fun ζ ↦ by
    rw [gramMinEig_fin1, hϕ_norm_sq]
  have hbasis_one : ∀ ζ : EuclideanSpace ℝ (Fin 1), basisNorm (ϕ ζ) = 1 := fun ζ ↦ by
    rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _), hϕ_norm_sq, Real.sqrt_one]
  have hbasisSup : basisSupNorm ϕ X = 1 := by
    rw [basisSupNorm_def]
    refine le_antisymm (csSup_le ⟨1, 0, h0_mem, hbasis_one 0⟩ ?_)
      (le_csSup ⟨1, by rintro _ ⟨ζ, _, rfl⟩; dsimp only; rw [hbasis_one]⟩
        ⟨0, h0_mem, hbasis_one 0⟩)
    rintro _ ⟨ζ, _, rfl⟩; dsimp only; rw [hbasis_one]
  have hϕ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, basisNorm (fun k ↦ ϕ ζ₁ k - ϕ ζ₂ k) ≤ 6 * ‖ζ₁ - ζ₂‖ :=
    fun ζ₁ _ ζ₂ _ ↦ by
      rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * ‖ζ₁ - ζ₂‖)]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_eucl2, mul_pow, norm_sq_eucl1, PiLp.sub_apply]
      simp only [PiLp.sub_apply, ϕ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsub_sq : (Real.cos (6 * ζ₁ 0) - Real.cos (6 * ζ₂ 0)) ^ 2 +
          (Real.sin (6 * ζ₁ 0) - Real.sin (6 * ζ₂ 0)) ^ 2 =
          4 * Real.sin ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2) ^ 2 := by
        have hcos := Real.cos_sub (6 * ζ₁ 0) (6 * ζ₂ 0)
        have hhalf := Real.cos_two_mul ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2)
        rw [show 2 * ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2) = 6 * ζ₁ 0 - 6 * ζ₂ 0 by ring] at hhalf
        have h1 := Real.cos_sq_add_sin_sq (6 * ζ₁ 0)
        have h2 := Real.cos_sq_add_sin_sq (6 * ζ₂ 0)
        have h3 := Real.cos_sq_add_sin_sq ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2)
        linarith
      have hsin_sq : Real.sin ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2) ^ 2 ≤
          ((6 * ζ₁ 0 - 6 * ζ₂ 0) / 2) ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
      rw [hsub_sq]; nlinarith
  have hw_eq : ∀ η : EuclideanSpace ℝ (Fin 1),
      bestLinearParams (innerSL ℝ) ℓ ϕ η = WithLp.toLp 2 ![Real.cos (6 * η 0)] := fun η ↦ by
    rw [bestLinearParams_innerSL_fin1 ℓ (lt_of_lt_of_le zero_lt_one (hA1 η)), hϕ_norm_sq]
    simp [hℓ_apply, ϕ]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![(1 + Real.cos (12 * t)) / 2, Real.sin (12 * t) / 2]
  let g' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-6 * Real.sin (12 * t), 6 * Real.cos (12 * t)]
  let g'' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-72 * Real.cos (12 * t), -72 * Real.sin (12 * t)]
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ 12 * s) 12 t := by
      simpa using (hasDerivAt_id t).const_mul 12
    have h0 : HasDerivAt (fun s : ℝ ↦ (1 + Real.cos (12 * s)) / 2) (-6 * Real.sin (12 * t)) t :=
      ((((Real.hasDerivAt_cos (12 * t)).comp t ht).const_add 1).div_const 2).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (12 * s) / 2) (6 * Real.cos (12 * t)) t :=
      (((Real.hasDerivAt_sin (12 * t)).comp t ht).div_const 2).congr_deriv (by ring)
    exact hasDerivAt_vec2 h0 h1
  have hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ 12 * s) 12 t := by
      simpa using (hasDerivAt_id t).const_mul 12
    have h0 : HasDerivAt (fun s : ℝ ↦ -6 * Real.sin (12 * s)) (-72 * Real.cos (12 * t)) t :=
      (((Real.hasDerivAt_sin (12 * t)).comp t ht).const_mul (-6 : ℝ)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ 6 * Real.cos (12 * s)) (-72 * Real.sin (12 * t)) t :=
      (((Real.hasDerivAt_cos (12 * t)).comp t ht).const_mul (6 : ℝ)).congr_deriv (by ring)
    exact hasDerivAt_vec2 h0 h1
  have hr_eq : reducedRealisation (innerSL ℝ) ℓ ϕ = fun η ↦ g (η 0) := by
    ext η i; rw [reducedRealisation_def, realisation_def, Fin.sum_univ_one, hw_eq]
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change Real.cos (6 * η 0) * Real.cos (6 * η 0) = (1 + Real.cos (12 * η 0)) / 2
      have h2 := Real.cos_two_mul (6 * η 0)
      rw [show 2 * (6 * η 0) = 12 * η 0 by ring] at h2; linarith
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change Real.cos (6 * η 0) * Real.sin (6 * η 0) = Real.sin (12 * η 0) / 2
      have h2 := Real.sin_two_mul (6 * η 0)
      rw [show 2 * (6 * η 0) = 12 * η 0 by ring] at h2; linarith
  have hKred_eq : ∀ η : EuclideanSpace ℝ (Fin 1),
      reducedEnergy (innerSL ℝ) ℓ ϕ η = -(1 / 2 : ℝ) * Real.cos (6 * η 0) ^ 2 := fun η ↦ by
    rw [reducedEnergy_eq_neg_half_inner innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2
      (lt_of_lt_of_le zero_lt_one (hA1 η)), hw_eq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one]
    simp [loadVec_apply, hℓ_apply, ϕ]; ring
  have hbest_eq : bestNonlinearSet (innerSL ℝ) ℓ ϕ X = {(0 : EuclideanSpace ℝ (Fin 1))} := by
    refine bestNonlinearSet_eq_zero innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2 ℓ ϕ
      h0_mem (fun ζ _ ↦ lt_of_lt_of_le zero_lt_one (hA1 ζ)) (fun ζ ↦ ?_) (fun ζ hζ heq ↦ ?_)
    · rw [hKred_eq, hKred_eq]
      simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_pow, mul_one]
      have hsq : Real.cos (6 * ζ 0) ^ 2 ≤ 1 := by
        linarith [Real.cos_sq_add_sin_sq (6 * ζ 0), sq_nonneg (Real.sin (6 * ζ 0))]
      linarith
    · rw [hKred_eq, hKred_eq] at heq; simp only [PiLp.zero_apply, mul_zero, Real.cos_zero,
        one_pow, mul_one] at heq
      have hsin_sq : Real.sin (6 * ζ 0) ^ 2 = 0 := by
        linarith [Real.cos_sq_add_sin_sq (6 * ζ 0)]
      have hsin : Real.sin (6 * ζ 0) = 0 := sq_eq_zero_iff.mp hsin_sq
      have hpi := Real.pi_gt_three
      have h6ζ := Real.strictMonoOn_sin.injOn
        (show 6 * ζ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
        (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
        (by simp [hsin])
      ext i; fin_cases i; change ζ 0 = 0; linarith
  have hbasin : bregmanBasin (innerSL ℝ) ℓ ϕ X
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (1 / 50) = X := by
    ext ξ; rw [mem_bregmanBasin_iff, bregmanDistBest_def, hbest_eq, Set.image_singleton,
      csInf_singleton, bregmanDivergence_half_norm_sq, zero_sub, norm_neg, norm_sq_eucl1]
    exact ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, by nlinarith [hξ.1, hξ.2]⟩⟩
  have huStar : exactSolution zero_lt_one innerSL_coercive_eucl2 ℓ = WithLp.toLp 2 ![1, 0] :=
    (eq_exactSolution zero_lt_one innerSL_coercive_eucl2 fun v ↦ by
      rw [innerSL_apply_apply, inner_eucl2]; simp [hℓ_apply]).symm
  have hsInf_zero : sInf ((fun v ↦ energyNorm (innerSL ℝ)
      (v - exactSolution zero_lt_one innerSL_coercive_eucl2 ℓ)) '' approxSpace ϕ X) = 0 := by
    have hu_mem : exactSolution zero_lt_one innerSL_coercive_eucl2 ℓ ∈ approxSpace ϕ X :=
      mem_approxSpace_iff.mpr ⟨WithLp.toLp 2 ![1], 0, h0_mem, by
        rw [huStar, realisation_def, Fin.sum_univ_one]; ext i; fin_cases i <;> simp [ϕ]⟩
    refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact energyNorm_nonneg _ _⟩
      ⟨exactSolution zero_lt_one innerSL_coercive_eucl2 ℓ, hu_mem, by simp⟩)
      (le_csInf ⟨0, exactSolution zero_lt_one innerSL_coercive_eucl2 ℓ, hu_mem, by simp⟩ ?_)
    rintro _ ⟨v, _, rfl⟩; exact energyNorm_nonneg _ _
  have henergy : ∀ x : EuclideanSpace ℝ (Fin 2), energyNorm (innerSL ℝ) x = ‖x‖ := fun x ↦ by
    rw [energyNorm_def]; change Real.sqrt ⟪x, x⟫_ℝ = ‖x‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  have hϕ_c2 : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 1) ↦ ϕ η 0) := by
    have hp : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact (contDiff_vec2 (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).comp hp
  have hr_c2 : ContDiff ℝ 2 (reducedRealisation (innerSL ℝ) ℓ ϕ) := by
    rw [hr_eq]
    have hp : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have hcos12 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.cos (12 * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hsin12 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sin (12 * t)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hg0 : ContDiff ℝ 2 (fun t : ℝ ↦ (1 + Real.cos (12 * t)) / 2) :=
      (contDiff_const.add hcos12).div_const 2
    have hg1 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sin (12 * t) / 2) :=
      hsin12.div_const 2
    exact (contDiff_vec2 hg0 hg1).comp hp
  refine ⟨innerSL_symm_eucl2, innerSL_coercive_eucl2,
    ⟨isCompact_Icc_eucl1 (-1 / 5) (1 / 5), hX_conv, nonempty_Icc_eucl1 (by norm_num)⟩,
    ⟨Optimization.strongConvexOn_half_norm_sq hX_conv,
      fun ζ _ ↦ (hasFDerivAt_half_norm_sq ζ).differentiableAt⟩,
    fun ζ _ ↦ hA1 ζ, hbasisSup, hϕ_lip,
    fun ζ _ k ↦ by fin_cases k; exact hϕ_c2.contDiffAt, fun ζ _ ↦ hr_c2.contDiffAt,
    hbest_eq, hbasin, hsInf_zero, ?_, ?_⟩
  · intro ξ hξ
    refine ⟨0, mem_bregmanProjBest_iff.mpr ⟨hbest_eq ▸ rfl, by
      rw [bregmanDistBest_def, hbest_eq, Set.image_singleton, csInf_singleton]⟩, fun η _ ↦ ?_⟩
    rw [hr_eq, fderiv_proj_comp_vec hg, fderiv_fderiv_proj_comp_vec hg hg', henergy, henergy,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, norm_innerSL_eucl2,
      hbasisSup, hℓ_norm, hsInf_zero]
    have hg'_sq : ‖g' (η 0)‖ ^ 2 = 36 := by
      rw [norm_sq_eucl2]; simp only [g', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith [Real.cos_sq_add_sin_sq (12 * η 0)]
    have hg''_norm : ‖g'' (η 0)‖ = 72 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]
      simp only [g'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (-72 * Real.cos (12 * η 0)) ^ 2 + (-72 * Real.sin (12 * η 0)) ^ 2 = 72 ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (12 * η 0)]
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hsq_eq : |(0 - ξ) 0 * (0 - ξ) 0| = (0 - ξ) 0 ^ 2 := by rw [← sq, abs_sq]
    rw [hg'_sq, hg''_norm, hsq_eq]; nlinarith [sq_nonneg ((0 - ξ) 0)]
  · intro hdc
    rw [isDirectionallyConvexOn_iff, hbasin] at hdc
    have hξ_mem : (WithLp.toLp 2 ![1 / 5] : EuclideanSpace ℝ (Fin 1)) ∈ X := by
      simp [X]; norm_num
    obtain ⟨ξStar, hξStar_proj, hconv⟩ := hdc (WithLp.toLp 2 ![1 / 5]) hξ_mem
    have hξStar0 : ξStar = 0 := by
      have hmem := (mem_bregmanProjBest_iff.mp hξStar_proj).1
      rw [hbest_eq, Set.mem_singleton_iff] at hmem; exact hmem
    subst hξStar0
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 5]
    have hp₁ : p₁ ∈ segment ℝ (WithLp.toLp 2 ![1 / 5]) (0 : EuclideanSpace ℝ (Fin 1)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i; fin_cases i; simp [p₁]; norm_num⟩
    have hp₂ : p₂ ∈ segment ℝ (WithLp.toLp 2 ![1 / 5]) (0 : EuclideanSpace ℝ (Fin 1)) :=
      left_mem_segment ℝ _ _
    have hmid := hconv.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpm : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = WithLp.toLp 2 ![3 / 20] := by
      ext i; fin_cases i; simp [p₁, p₂]; norm_num
    simp only [smul_eq_mul, hpm] at hmid
    rw [hKred_eq, hKred_eq, hKred_eq] at hmid
    simp only [p₁, p₂, Matrix.cons_val_fin_one] at hmid
    have hcos_sq (x : ℝ) : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
      linarith [Real.cos_two_mul x]
    rw [hcos_sq (6 * (3 / 20 : ℝ)), hcos_sq (6 * (1 / 10 : ℝ)), hcos_sq (6 * (1 / 5 : ℝ)),
      show 2 * (6 * (3 / 20 : ℝ)) = 9 / 5 by norm_num,
      show 2 * (6 * (1 / 10 : ℝ)) = 6 / 5 by norm_num,
      show 2 * (6 * (1 / 5 : ℝ)) = 12 / 5 by norm_num] at hmid
    have hsum : Real.cos (6 / 5 : ℝ) + Real.cos (12 / 5 : ℝ) =
        2 * Real.cos (9 / 5 : ℝ) * Real.cos (3 / 5 : ℝ) := by
      rw [show (6 / 5 : ℝ) = 9 / 5 - 3 / 5 by norm_num,
        show (12 / 5 : ℝ) = 9 / 5 + 3 / 5 by norm_num, Real.cos_sub, Real.cos_add]; ring
    have hpi_gt := Real.pi_gt_three; have hpi_lt := Real.pi_lt_d2
    have hcos95 : Real.cos (9 / 5 : ℝ) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hsin35 : 0 < Real.sin (3 / 5 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
    have hcos35 : Real.cos (3 / 5 : ℝ) < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (3 / 5 : ℝ), sq_pos_of_pos hsin35]
    nlinarith

end Note5

end Papers.arxiv_2508_17687

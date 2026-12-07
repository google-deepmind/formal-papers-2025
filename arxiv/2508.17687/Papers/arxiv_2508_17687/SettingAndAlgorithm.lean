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
public import Papers.arxiv_2508_17687.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.EuclideanLin
/-!
# Variational Setting, Envelope Theorem, Alternating Algorithm, and Linear Energy Decrease

Formalization of `arXiv:2508.17687v2`: energy-norm geometry (`2.setting.tex` §2.1), Lemma 1
consistency and minimum-norm solution,
Assumption 1 spectral bounds, `bestLinearParams`, reduced energy, and Envelope Theorem
(`2.setting.tex` `\label{assumption:spd}`), Algorithm 1 two-step
optimiser and mirror-descent normal-cone optimality (`3.algorithm.tex` `\label{alg:optimiser}`,
`4.convergence.tex` `\label{eq:def-prox}`), and Lemma 2 linear sufficient decrease plus the Remark
eigenvalue lower bound.
-/
public section
noncomputable section
namespace Papers.arxiv_2508_17687
open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Energy-norm Cauchy–Schwarz and triangle inequalities -/
section EnergyNormGeometry
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {a : U →L[ℝ] U →L[ℝ] ℝ}
/-- Bilinear Cauchy–Schwarz inequality `|a(u, v)| ≤ ‖u‖_a * ‖v‖_a` for symmetric PSD `a`. -/
theorem abs_bilin_le_energyNorm_mul (ha_symm : ∀ x y : U, a x y = a y x)
    (ha_psd : ∀ x : U, 0 ≤ a x x) (u v : U) : |a u v| ≤ energyNorm a u * energyNorm a v := by
  have hquad : ∀ t : ℝ, 0 ≤ a u u + 2 * t * a u v + t ^ 2 * a v v := fun t ↦ by
    have h := ha_psd (u + t • v); simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at h; rw [ha_symm v u] at h
    linarith [show a u u + t * a u v + t * (a u v + t * a v v) =
      a u u + 2 * t * a u v + t ^ 2 * a v v by ring]
  rcases eq_or_lt_of_le (ha_psd v) with hvv | hvv
  · have huv : a u v = 0 := by
      by_contra hne; have hq := hquad (-(a u u + 1) / (2 * a u v)); rw [← hvv] at hq
      linarith [show 2 * (-(a u u + 1) / (2 * a u v)) * a u v = -(a u u + 1) by field_simp [hne],
        show (-(a u u + 1) / (2 * a u v)) ^ 2 * 0 = (0 : ℝ) from mul_zero _]
    rw [huv, abs_zero]; exact mul_nonneg (energyNorm_nonneg a u) (energyNorm_nonneg a v)
  · have hmul := mul_le_mul_of_nonneg_right (hquad (-a u v / a v v)) hvv.le
    have hsimp : (a u u + 2 * (-a u v / a v v) * a u v + (-a u v / a v v) ^ 2 * a v v) * a v v =
        a u u * a v v - a u v ^ 2 := by field_simp [hvv.ne']; ring
    rw [← Real.sqrt_sq_eq_abs, energyNorm_def, energyNorm_def, ← Real.sqrt_mul (ha_psd u)]
    exact Real.sqrt_le_sqrt (by linarith)
/-- Triangle inequality `‖u + v‖_a ≤ ‖u‖_a + ‖v‖_a` for the energy seminorm. -/
theorem energyNorm_add_le (ha_symm : ∀ x y : U, a x y = a y x) (ha_psd : ∀ x : U, 0 ≤ a x x)
    (u v : U) : energyNorm a (u + v) ≤ energyNorm a u + energyNorm a v := by
  have hcs := (le_abs_self (a u v)).trans (abs_bilin_le_energyNorm_mul ha_symm ha_psd u v)
  have hexp : a (u + v) (u + v) = a u u + 2 * a u v + a v v := by
    simp only [map_add, add_apply]; linarith [ha_symm v u]
  have hsq : energyNorm a (u + v) ^ 2 ≤ (energyNorm a u + energyNorm a v) ^ 2 := by
    rw [energyNorm_sq (ha_psd (u + v)), hexp, add_sq, energyNorm_sq (ha_psd u),
      energyNorm_sq (ha_psd v)]; linarith
  nlinarith [energyNorm_nonneg a (u + v), energyNorm_nonneg a u, energyNorm_nonneg a v]
/-- Difference triangle inequality `‖u - v‖_a ≤ ‖u‖_a + ‖v‖_a` for the energy seminorm. -/
theorem energyNorm_sub_le (ha_symm : ∀ x y : U, a x y = a y x) (ha_psd : ∀ x : U, 0 ≤ a x x)
    (u v : U) : energyNorm a (u - v) ≤ energyNorm a u + energyNorm a v := by
  simpa only [sub_eq_add_neg, energyNorm_neg] using energyNorm_add_le ha_symm ha_psd u (-v)
end EnergyNormGeometry
/-! ### Bregman divergence nonnegativity and strong convexity (`3.algorithm.tex`:70) -/
section BregmanProperties
variable {XAmb : Type*} [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
/-- Nonnegativity (`3.algorithm.tex`:70) of `bregmanDivergence ψ η ξ` for `μ`-strongly convex `ψ`
with `0 ≤ μ` on `X`. -/
theorem bregmanDivergence_nonneg_of_strongConvexOn {X : Set XAmb} {ψ : XAmb → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hψ_sc : StrongConvexOn X μ ψ) {ξ η : XAmb} (hξ : ξ ∈ X) (hη : η ∈ X)
    (hψ_diff : DifferentiableAt ℝ ψ ξ) : 0 ≤ bregmanDivergence ψ η ξ :=
  (mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg ‖η - ξ‖)).trans
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hη hξ hψ_diff)
/-- Strong convexity (`3.algorithm.tex`:70) of `η ↦ D_ψ(η; ξ)` on `X` for fixed `ξ`. -/
theorem strongConvexOn_bregmanDivergence {X : Set XAmb} {ψ : XAmb → ℝ} {μ : ℝ}
    (hψ_sc : StrongConvexOn X μ ψ) (ξ : XAmb) :
    StrongConvexOn X μ (fun η ↦ bregmanDivergence ψ η ξ) := by
  have heq : (fun η ↦ bregmanDivergence ψ η ξ) =
      Optimization.bregmanProxObj ψ (0 : StrongDual ℝ XAmb) 1 ξ := by
    ext η; simp only [Optimization.bregmanProxObj_zero_left, one_mul]
  simpa only [heq, one_mul] using
    Optimization.strongConvexOn_bregmanProxObj (0 : StrongDual ℝ XAmb) ξ hψ_sc zero_le_one
end BregmanProperties
/-! ### Variational consistency, reduced energy, envelope theorem, and linear decrease -/
section VariationalAndLinear
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ}
section CoerciveOnly
variable (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
include hα ha_coer
/-- Kernel elements of `stiffnessCLM a ϕ ξ` have zero realisation under coercivity of `a`. -/
theorem realisation_eq_zero_of_stiffnessCLM_eq_zero {ϕ : XAmb → Fin nL → U} {ξ : XAmb}
    {w : EuclideanSpace ℝ (Fin nL)} (hw : stiffnessCLM a ϕ ξ w = 0) : realisation ϕ w ξ = 0 := by
  have hle := ha_coer (realisation ϕ w ξ); rw [← inner_stiffnessCLM_eq_bilin, hw, inner_zero_right]
    at hle; exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
    (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)
/-- Any two solutions `w₁, w₂` of `A(ξ) w = ℓ(ξ)` induce the same realisation in `U`. -/
theorem realisation_eq_of_stiffnessCLM_eq_loadVec {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U}
    {ξ : XAmb} {w₁ w₂ : EuclideanSpace ℝ (Fin nL)} (hw₁ : stiffnessCLM a ϕ ξ w₁ = loadVec ℓ ϕ ξ)
    (hw₂ : stiffnessCLM a ϕ ξ w₂ = loadVec ℓ ϕ ξ) : realisation ϕ w₁ ξ = realisation ϕ w₂ ξ := by
  simpa only [realisation_sub_left, sub_eq_zero] using realisation_eq_zero_of_stiffnessCLM_eq_zero
    hα ha_coer (w := w₁ - w₂) (by rw [map_sub, hw₁, hw₂, sub_self])
/-- Fiber stability estimate `‖R(w, ξ)‖_U ≤ ‖ℓ‖ / α` for any solution `w` of `A(ξ) w = ℓ(ξ)`. -/
theorem norm_realisation_le_of_stiffnessCLM_eq_loadVec {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U}
    {w : EuclideanSpace ℝ (Fin nL)} {ξ : XAmb} (hw : stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ) :
    ‖realisation ϕ w ξ‖ ≤ ‖ℓ‖ / α := by
  set u := realisation ϕ w ξ; rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0]; exact div_nonneg (norm_nonneg ℓ) hα.le
  · have h1 : α * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := (ha_coer u).trans <| by
      rw [← inner_stiffnessCLM_eq_bilin, hw, inner_loadVec_eq_linear]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm u)
    rw [le_div_iff₀' hα]; nlinarith
private lemma neg_sq_div_le_discreteEnergy (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    -(‖ℓ‖ ^ 2 / (2 * α)) ≤ discreteEnergy a ℓ ϕ w ξ := by
  set u := realisation ϕ w ξ; rw [discreteEnergy_def, ContinuousLinearMap.dirichletEnergy_def]
  have hℓ := (le_abs_self (ℓ u)).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm u)
  have hsq : 0 ≤ (α / 2) * (‖u‖ - ‖ℓ‖ / α) ^ 2 := mul_nonneg (half_pos hα).le (sq_nonneg _)
  linarith [ha_coer u, show (α / 2) * (‖u‖ - ‖ℓ‖ / α) ^ 2 =
    (1 / 2 : ℝ) * (α * ‖u‖ ^ 2) - ‖ℓ‖ * ‖u‖ + ‖ℓ‖ ^ 2 / (2 * α) by field_simp [hα.ne']; ring]
/-- Global infimum lower bound `K★ ≤ K(w, ξ)` for every `w` and `ξ ∈ X`. -/
theorem discreteEnergyInf_le_discreteEnergy (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    {X : Set XAmb} (w : EuclideanSpace ℝ (Fin nL)) {ξ : XAmb} (hξ : ξ ∈ X) :
    discreteEnergyInf a ℓ ϕ X ≤ discreteEnergy a ℓ ϕ w ξ := by
  rw [discreteEnergyInf_def]; refine csInf_le ⟨-(‖ℓ‖ ^ 2 / (2 * α)), ?_⟩ ⟨w, ξ, hξ, rfl⟩
  rintro _ ⟨w', ξ', _, rfl⟩; exact neg_sq_div_le_discreteEnergy hα ha_coer ℓ ϕ w' ξ'
/-- Global infimum lower bound `K★ ≤ K^red(ξ)` for every `ξ ∈ X`. -/
theorem discreteEnergyInf_le_reducedEnergy (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    {X : Set XAmb} {ξ : XAmb} (hξ : ξ ∈ X) : discreteEnergyInf a ℓ ϕ X ≤ reducedEnergy a ℓ ϕ ξ := by
  rw [reducedEnergy_def]; exact discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ _ hξ
end CoerciveOnly
/-- Upper bound `λ_max(G(ξ)) ≤ ‖ϕ(ξ)‖_{U, 2} ^ 2` on the largest Gram eigenvalue. -/
theorem gramMaxEig_le_basisNorm_sq (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    gramMaxEig ϕ ξ ≤ basisNorm (ϕ ξ) ^ 2 := by
  rcases isEmpty_or_nonempty (Fin nL) with hemp | hne
  · rw [gramMaxEig_def, Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    exact sq_nonneg _
  · rw [gramMaxEig_def]
    refine (Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).maxEigenvalue_le_of_forall_le_dotProduct
      fun c ↦ ?_
    rw [Matrix.dotProduct_mulVec_gramMass_self, LinearMap.id_apply, basisNorm_sq]
    have htri : ‖∑ i : Fin nL, c i • ϕ ξ i‖ ≤ ∑ i : Fin nL, |c i| * ‖ϕ ξ i‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans <|
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |c i|) (fun i ↦ ‖ϕ ξ i‖)).trans_eq ?_
    rw [mul_comm]; congr 1; simp [dotProduct, sq]
private lemma nonempty_fin_of_gramMinEig_pos {ϕ : XAmb → Fin nL → U} {ξ : XAmb}
    (hω : 0 < gramMinEig ϕ ξ) : Nonempty (Fin nL) := by
  by_contra! hemp; rw [gramMinEig_def, Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty,
    Real.sInf_empty] at hω; exact lt_irrefl 0 hω
/-- Spectral lower bound `α * ω(ξ) ≤ λ_min(A(ξ))` relating the Gram and stiffness eigenvalues. -/
theorem mul_gramMinEig_le_stiffnessMinEig (hα : 0 ≤ α) (ha_symm : ∀ x y : U, a x y = a y x)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    α * gramMinEig ϕ ξ ≤ stiffnessMinEig a ϕ ξ := by
  rcases isEmpty_or_nonempty (Fin nL) with hemp | hne
  · rw [gramMinEig_def, stiffnessMinEig_eq ha_symm, Matrix.IsSymm.minEigenvalue_def,
      Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Set.range_eq_empty, Real.sInf_empty,
      mul_zero]
  · rw [stiffnessMinEig_eq ha_symm, gramMinEig_def]
    refine (isSymm_stiffnessMatrix ha_symm ϕ ξ).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left
      ((Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)).minEigenvalue_mul_dotProduct_le c) hα
    rw [Matrix.dotProduct_mulVec_gramMass_self, LinearMap.id_apply, ← mul_assoc] at h1
    exact (h1.trans (ha_coer _)).trans_eq
      (by rw [stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]; rfl)
private lemma discreteEnergy_add_neg (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (η : XAmb) :
    discreteEnergy a ℓ ϕ w η + discreteEnergy a ℓ ϕ (-w) η =
      a (realisation ϕ w η) (realisation ϕ w η) := by
  have hneg : realisation ϕ (-w) η = -realisation ϕ w η := by
    simpa only [neg_one_smul] using realisation_smul_left ϕ (-1 : ℝ) w η
  rw [discreteEnergy_def, discreteEnergy_def, hneg, ContinuousLinearMap.dirichletEnergy_def,
    ContinuousLinearMap.dirichletEnergy_def]; simp only [map_neg, neg_apply, neg_neg]; ring
/-- Compactness of `X★ = bestNonlinearSet a ℓ ϕ X` when `X` is compact and `K^red` is continuous. -/
theorem isCompact_bestNonlinearSet [TopologicalSpace XAmb] (a : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) {X : Set XAmb} (hX_comp : IsCompact X)
    (hcont : ContinuousOn (reducedEnergy a ℓ ϕ) X) : IsCompact (bestNonlinearSet a ℓ ϕ X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  have hK : IsCompact {x : X | reducedEnergy a ℓ ϕ x.1 = discreteEnergyInf a ℓ ϕ X} :=
    (isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)).isCompact
  have himg : Subtype.val '' {x : X | reducedEnergy a ℓ ϕ x.1 = discreteEnergyInf a ℓ ϕ X} =
      bestNonlinearSet a ℓ ϕ X := by ext ξ; simp [mem_bestNonlinearSet_iff, and_comm]
  exact himg ▸ hK.image continuous_subtype_val
section SymmOnly
variable (ha_symm : ∀ x y : U, a x y = a y x)
include ha_symm
private lemma inner_stiffnessCLM_symm (ϕ : XAmb → Fin nL → U) (ξ : XAmb)
    (v w : EuclideanSpace ℝ (Fin nL)) :
    ⟪v, stiffnessCLM a ϕ ξ w⟫_ℝ = ⟪w, stiffnessCLM a ϕ ξ v⟫_ℝ := by
  rw [inner_stiffnessCLM_eq_bilin, inner_stiffnessCLM_eq_bilin, ha_symm]
private lemma discreteEnergy_quad_expansion (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    (v w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    discreteEnergy a ℓ ϕ v ξ - discreteEnergy a ℓ ϕ w ξ = (1 / 2 : ℝ) *
      ⟪v - w, stiffnessCLM a ϕ ξ (v - w)⟫_ℝ + ⟪v - w, stiffnessCLM a ϕ ξ w - loadVec ℓ ϕ ξ⟫_ℝ := by
  rw [discreteEnergy_eq_quad, discreteEnergy_eq_quad]; simp only [map_sub, inner_sub_left,
    inner_sub_right]; linarith [inner_stiffnessCLM_symm ha_symm ϕ ξ v w]
/-- Upper bound `λ_max(A(ξ)) ≤ ‖a‖ * ‖ϕ(ξ)‖_{U, 2} ^ 2` on the largest stiffness eigenvalue. -/
theorem stiffnessMaxEig_le_opNorm_mul_basisNorm_sq (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    stiffnessMaxEig a ϕ ξ ≤ ‖a‖ * basisNorm (ϕ ξ) ^ 2 := by
  rcases isEmpty_or_nonempty (Fin nL) with hemp | hne
  · rw [stiffnessMaxEig_eq ha_symm, Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty,
      Real.sSup_empty]; positivity
  · rw [stiffnessMaxEig_eq ha_symm]
    refine (isSymm_stiffnessMatrix ha_symm ϕ ξ).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have hc_nn : 0 ≤ dotProduct c c := by
      simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
    have h1 : dotProduct c (stiffnessMatrix a ϕ ξ *ᵥ c) ≤
        ‖a‖ * dotProduct c (Matrix.gramMass LinearMap.id (ϕ ξ) *ᵥ c) := by
      rw [stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
        Matrix.dotProduct_mulVec_gramMass_self, LinearMap.id_apply]
      have h := (le_abs_self _).trans (a.le_opNorm₂ (∑ i, c i • ϕ ξ i) (∑ i, c i • ϕ ξ i))
      change a (∑ i, c i • ϕ ξ i) (∑ i, c i • ϕ ξ i) ≤ _; linarith [sq ‖∑ i, c i • ϕ ξ i‖]
    have h2 := mul_le_mul_of_nonneg_left ((Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)
      ).dotProduct_mulVec_le_maxEigenvalue_mul c) (norm_nonneg a)
    rw [← gramMaxEig_def] at h2; rw [mul_assoc]; exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (gramMaxEig_le_basisNorm_sq ϕ ξ) hc_nn) (norm_nonneg a))
section LinearDeriv
variable (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb)
/-- Fréchet derivative of `v ↦ K(v, ξ)` in `w`, given by the Riesz dual of `A(ξ) w - ℓ(ξ)`. -/
theorem hasFDerivAt_discreteEnergy_linear : HasFDerivAt (fun v ↦ discreteEnergy a ℓ ϕ v ξ)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nL))
      (stiffnessCLM a ϕ ξ w - loadVec ℓ ϕ ξ)) w := by
  have h1 := hasFDerivAt_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin nL)) w
  have hquad := ((h1.inner ℝ (stiffnessCLM a ϕ ξ).hasFDerivAt).const_mul (1 / 2 : ℝ)).sub
    (h1.inner ℝ (hasFDerivAt_const (𝕜 := ℝ) (loadVec ℓ ϕ ξ) w))
  rw [show (fun v ↦ discreteEnergy a ℓ ϕ v ξ) = fun v ↦ (1 / 2 : ℝ) * ⟪v, stiffnessCLM a ϕ ξ v⟫_ℝ -
      ⟪v, loadVec ℓ ϕ ξ⟫_ℝ from funext fun v ↦ discreteEnergy_eq_quad a ℓ ϕ v ξ]
  refine hquad.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hsym : ⟪w, stiffnessCLM a ϕ ξ h⟫_ℝ = ⟪stiffnessCLM a ϕ ξ w, h⟫_ℝ := by
    rw [inner_stiffnessCLM_symm ha_symm, real_inner_comm]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, id_eq, fderivInnerCLM_apply, inner_zero_right,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, inner_sub_left]
  linarith [real_inner_comm h (stiffnessCLM a ϕ ξ w), real_inner_comm h (loadVec ℓ ϕ ξ)]
/-- Explicit formula for `fderiv ℝ (fun v ↦ K(v, ξ)) w` via `InnerProductSpace.toDual`. -/
theorem fderiv_discreteEnergy_linear : fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w =
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nL)) (stiffnessCLM a ϕ ξ w - loadVec ℓ ϕ ξ) :=
  (hasFDerivAt_discreteEnergy_linear ha_symm ℓ ϕ w ξ).fderiv
/-- Dual-norm isometry `‖∇_W K(w, ξ)‖_{2, *} = ‖r(w, ξ)‖_2`. -/
theorem norm_fderiv_discreteEnergy_linear :
    ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ = ‖linearResidual a ℓ ϕ w ξ‖ := by
  rw [fderiv_discreteEnergy_linear ha_symm, LinearIsometryEquiv.norm_map, linearResidual_def,
    norm_sub_rev]
end LinearDeriv
end SymmOnly
section SymmCoercive
variable (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
include ha_symm hα ha_coer
/-- Consistency of `A(ξ) w = ℓ(ξ)` without assuming linear independence of `ϕ(ξ)`. -/
theorem exists_stiffnessCLM_eq_loadVec (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) (ξ : XAmb) :
    ∃ w : EuclideanSpace ℝ (Fin nL), stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ := by
  let R := LinearMap.range (stiffnessCLM a ϕ ξ).toLinearMap
  suffices hmem : loadVec ℓ ϕ ξ ∈ R by rcases hmem with ⟨w, hw⟩; exact ⟨w, hw⟩
  rw [← R.orthogonal_orthogonal]; refine (Submodule.mem_orthogonal Rᗮ _).mpr fun z hz ↦ ?_
  have hTz : stiffnessCLM a ϕ ξ z = 0 := ext_inner_left ℝ fun v ↦ by
    rw [inner_zero_right, inner_stiffnessCLM_eq_bilin, ha_symm, ← inner_stiffnessCLM_eq_bilin,
      real_inner_comm]; exact (Submodule.mem_orthogonal R z).mp hz _ ⟨v, rfl⟩
  rw [inner_loadVec_eq_linear, realisation_eq_zero_of_stiffnessCLM_eq_zero hα ha_coer hTz, map_zero]
/-- Equivalence between global minimality of `w` for `v ↦ K(v, ξ)` and `A(ξ) w = ℓ(ξ)`. -/
theorem isMin_discreteEnergy_iff_stiffnessCLM_eq_loadVec (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (w : EuclideanSpace ℝ (Fin nL)) (ξ : XAmb) :
    (∀ v, discreteEnergy a ℓ ϕ w ξ ≤ discreteEnergy a ℓ ϕ v ξ) ↔
      stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ := by
  refine ⟨fun hmin ↦ sub_eq_zero.mp ((InnerProductSpace.toDual ℝ _).map_eq_zero_iff.mp <|
    IsLocalMin.hasFDerivAt_eq_zero (f := fun v ↦ discreteEnergy a ℓ ϕ v ξ)
      (Filter.Eventually.of_forall hmin) (hasFDerivAt_discreteEnergy_linear ha_symm ℓ ϕ w ξ)),
    fun hw v ↦ ?_⟩
  have hexp := discreteEnergy_quad_expansion ha_symm ℓ ϕ v w ξ
  rw [hw, sub_self, inner_zero_right, add_zero, inner_stiffnessCLM_eq_bilin] at hexp
  linarith [(isCoercive_of_coercive hα ha_coer).apply_self_nonneg (realisation ϕ (v - w) ξ)]
/-- Existence and uniqueness of the minimum-Euclidean-norm solution of `A(ξ) w = ℓ(ξ)`. -/
theorem existsUnique_minNorm_stiffnessCLM_eq_loadVec (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    (ξ : XAmb) : ∃! wStar : EuclideanSpace ℝ (Fin nL), stiffnessCLM a ϕ ξ wStar = loadVec ℓ ϕ ξ ∧
      ∀ w, stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ → ‖wStar‖ ≤ ‖w‖ := by
  obtain ⟨wp, hwp⟩ := exists_stiffnessCLM_eq_loadVec ha_symm hα ha_coer ℓ ϕ ξ
  let K := LinearMap.ker (stiffnessCLM a ϕ ξ).toLinearMap; let wStar := wp - K.starProjection wp
  have hwStar_sol : stiffnessCLM a ϕ ξ wStar = loadVec ℓ ϕ ξ := by
    rw [map_sub, hwp, show stiffnessCLM a ϕ ξ (K.starProjection wp) = 0 from
      Submodule.starProjection_apply_mem K wp, sub_zero]
  have hwStar_orth : wStar ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal wp
  have hpyth : ∀ w, stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ →
      ‖w‖ ^ 2 = ‖wStar‖ ^ 2 + ‖w - wStar‖ ^ 2 := fun w hw ↦ by
    have hmem : w - wStar ∈ K := by
      change stiffnessCLM a ϕ ξ (w - wStar) = 0; rw [map_sub, hw, hwStar_sol, sub_self]
    have horth := (real_inner_comm (w - wStar) wStar).trans
      ((Submodule.mem_orthogonal K wStar).mp hwStar_orth _ hmem)
    conv_lhs => rw [show w = wStar + (w - wStar) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  refine ⟨wStar, ⟨hwStar_sol, fun w hw ↦ by
    nlinarith [hpyth w hw, sq_nonneg ‖w - wStar‖, norm_nonneg wStar, norm_nonneg w]⟩,
    fun w ⟨hw_sol, hw_min⟩ ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [hpyth w hw_sol,
        pow_le_pow_left₀ (norm_nonneg w) (hw_min wStar hwStar_sol) 2]) (sq_nonneg _)⟩
/-- Conformity identity `K^red(ξ) = J(u★) + (1 / 2) * ‖R^red(ξ) - u★‖_a ^ 2`. -/
theorem reducedRealisation_eq_exact_add_half_energyNorm_sq [CompleteSpace U] (ℓ : StrongDual ℝ U)
    (ϕ : XAmb → Fin nL → U) (ξ : XAmb) : reducedEnergy a ℓ ϕ ξ =
      a.dirichletEnergy ℓ (exactSolution hα ha_coer ℓ) + (1 / 2 : ℝ) *
        energyNorm a (reducedRealisation a ℓ ϕ ξ - exactSolution hα ha_coer ℓ) ^ 2 := by
  rw [reducedEnergy_def, reducedRealisation_def]
  exact discreteEnergy_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer ℓ ϕ _ ξ
section FiberSPDPoint
variable {ϕ : XAmb → Fin nL → U} {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ)
include hω
/-- Positive definiteness of `stiffnessMatrix a ϕ ξ` whenever `gramMinEig ϕ ξ > 0`. -/
theorem posDef_stiffnessMatrix_of_gramMinEig_pos : (stiffnessMatrix a ϕ ξ).PosDef := by
  have := nonempty_fin_of_gramMinEig_pos hω; refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_stiffnessMatrix ha_symm ϕ ξ)) fun c hc ↦ ?_
  rw [star_trivial]; have hc_pos : 0 < dotProduct c c := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
  have hlam := lt_of_lt_of_le (mul_pos hα hω)
    (mul_gramMinEig_le_stiffnessMinEig hα.le ha_symm ha_coer ϕ ξ)
  have hray := (isSymm_stiffnessMatrix ha_symm ϕ ξ).minEigenvalue_mul_dotProduct_le c
  rw [← stiffnessMinEig_eq ha_symm] at hray; exact lt_of_lt_of_le (mul_pos hlam hc_pos) hray
/-- Nonsingularity (`IsUnit`) of `stiffnessMatrix a ϕ ξ` whenever `gramMinEig ϕ ξ > 0`. -/
theorem isUnit_stiffnessMatrix_of_gramMinEig_pos : IsUnit (stiffnessMatrix a ϕ ξ) := by
  have hpd := posDef_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hω
  refine Matrix.mulVec_injective_iff_isUnit.mp fun c d hcd ↦ ?_
  by_contra hne; have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hcd, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
private lemma det_stiffnessMatrix_ne_zero_of_gramMinEig_pos : (stiffnessMatrix a ϕ ξ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hω)).ne_zero
/-- Strict positivity `0 < λ_max(A(ξ))` when `gramMinEig ϕ ξ > 0`. -/
theorem stiffnessMaxEig_pos : 0 < stiffnessMaxEig a ϕ ξ := by
  have := nonempty_fin_of_gramMinEig_pos hω; rw [stiffnessMaxEig_eq ha_symm]
  exact (posDef_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hω).maxEigenvalue_pos
/-- Exact linear solve identity `A(ξ) w^best(ξ) = ℓ(ξ)` under positive Gram minimum eigenvalue. -/
theorem stiffnessCLM_bestLinearParams (ℓ : StrongDual ℝ U) :
    stiffnessCLM a ϕ ξ (bestLinearParams a ℓ ϕ ξ) = loadVec ℓ ϕ ξ := by
  rw [stiffnessCLM_def, bestLinearParams_def]
  exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
    (det_stiffnessMatrix_ne_zero_of_gramMinEig_pos ha_symm hα ha_coer hω) (loadVec ℓ ϕ ξ)
/-- Uniqueness of `bestLinearParams a ℓ ϕ ξ` as the solution of `A(ξ) w = ℓ(ξ)`. -/
theorem eq_bestLinearParams_of_stiffnessCLM_eq_loadVec {ℓ : StrongDual ℝ U}
    {w : EuclideanSpace ℝ (Fin nL)} (hw : stiffnessCLM a ϕ ξ w = loadVec ℓ ϕ ξ) :
    w = bestLinearParams a ℓ ϕ ξ := by
  let e := (stiffnessMatrix a ϕ ξ).toEuclideanCLE
    (det_stiffnessMatrix_ne_zero_of_gramMinEig_pos ha_symm hα ha_coer hω)
  have he : e w = loadVec ℓ ϕ ξ := by
    rw [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply, ← stiffnessCLM_def, hw]
  rw [← e.symm_apply_apply w, he, Matrix.toEuclideanCLE_symm_apply, ← Matrix.toEuclideanCLM_apply,
    bestLinearParams_def]
/-- Euclidean operator-norm bound `‖A(ξ)⁻¹‖_{2 → 2} ≤ λ_min(A(ξ))⁻¹`. -/
theorem opNorm_inv_stiffnessMatrix_le :
    ‖Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹‖ ≤
      (stiffnessMinEig a ϕ ξ)⁻¹ := by
  have hlam := lt_of_lt_of_le (mul_pos hα hω)
    (mul_gramMinEig_le_stiffnessMinEig hα.le ha_symm ha_coer ϕ ξ)
  have hdet := det_stiffnessMatrix_ne_zero_of_gramMinEig_pos ha_symm hα ha_coer hω
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun y ↦ ?_
  set x := Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹ y
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [← hx0]; positivity
  · have h1 := (isSymm_stiffnessMatrix ha_symm ϕ ξ).minEigenvalue_mul_dotProduct_le x.ofLp
    rw [← stiffnessMinEig_eq ha_symm, ← Matrix.inner_toEuclideanCLM,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet y,
      show dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]] at h1
    have hray := h1.trans (real_inner_le_norm x y); rw [← inv_mul_cancel_left₀ hlam.ne' ‖x‖]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hlam.le)
/-- Coercivity-Gram operator-norm bound `‖A(ξ)⁻¹‖_{2 → 2} ≤ (α * ω(ξ))⁻¹`. -/
theorem opNorm_inv_stiffnessMatrix_le_inv_mul :
    ‖Matrix.toEuclideanCLM (n := Fin nL) (𝕜 := ℝ) (stiffnessMatrix a ϕ ξ)⁻¹‖ ≤
      (α * gramMinEig ϕ ξ)⁻¹ := (opNorm_inv_stiffnessMatrix_le ha_symm hα ha_coer hω).trans <|
  inv_anti₀ (mul_pos hα hω) (mul_gramMinEig_le_stiffnessMinEig hα.le ha_symm ha_coer ϕ ξ)
/-- Fiber quadratic gap `K(w, ξ) - K^red(ξ) = (1 / 2) * ⟪w - w^best(ξ), A(ξ) (w - w^best(ξ))⟫_2`. -/
theorem discreteEnergy_sub_reducedEnergy_eq (ℓ : StrongDual ℝ U) (w : EuclideanSpace ℝ (Fin nL)) :
    discreteEnergy a ℓ ϕ w ξ - reducedEnergy a ℓ ϕ ξ = (1 / 2 : ℝ) *
      ⟪w - bestLinearParams a ℓ ϕ ξ, stiffnessCLM a ϕ ξ (w - bestLinearParams a ℓ ϕ ξ)⟫_ℝ := by
  rw [reducedEnergy_def, discreteEnergy_quad_expansion ha_symm ℓ ϕ w (bestLinearParams a ℓ ϕ ξ) ξ,
    stiffnessCLM_bestLinearParams ha_symm hα ha_coer hω ℓ, sub_self, inner_zero_right, add_zero]
/-- Fiber optimality inequality `K^red(ξ) ≤ K(w, ξ)` for every `w`. -/
theorem reducedEnergy_le_discreteEnergy (ℓ : StrongDual ℝ U) (w : EuclideanSpace ℝ (Fin nL)) :
    reducedEnergy a ℓ ϕ ξ ≤ discreteEnergy a ℓ ϕ w ξ := by
  have hgap := discreteEnergy_sub_reducedEnergy_eq ha_symm hα ha_coer hω ℓ w
  rw [inner_stiffnessCLM_eq_bilin] at hgap
  linarith [(isCoercive_of_coercive hα ha_coer).apply_self_nonneg
    (realisation ϕ (w - bestLinearParams a ℓ ϕ ξ) ξ)]
/-- Explicit quadratic-form representation `K^red(ξ) = -(1 / 2) * ⟪ℓ(ξ), w^best(ξ)⟫_2`. -/
theorem reducedEnergy_eq_neg_half_inner (ℓ : StrongDual ℝ U) :
    reducedEnergy a ℓ ϕ ξ = -(1 / 2 : ℝ) * ⟪loadVec ℓ ϕ ξ, bestLinearParams a ℓ ϕ ξ⟫_ℝ := by
  rw [reducedEnergy_def, discreteEnergy_eq_quad,
    stiffnessCLM_bestLinearParams ha_symm hα ha_coer hω ℓ, real_inner_comm (loadVec ℓ ϕ ξ)]; ring
/-- Stationarity `∇_W K(w^best(ξ), ξ) = 0` at the best linear parameters. -/
theorem fderiv_discreteEnergy_linear_bestLinearParams (ℓ : StrongDual ℝ U) :
    fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) (bestLinearParams a ℓ ϕ ξ) = 0 := by
  rw [fderiv_discreteEnergy_linear ha_symm, stiffnessCLM_bestLinearParams ha_symm hα ha_coer hω ℓ,
    sub_self, map_zero]
/-- Sufficient energy decrease for the Cauchy steepest-descent linear update. -/
theorem discreteEnergy_steepestDescentUpdate_le (ℓ : StrongDual ℝ U)
    (w : EuclideanSpace ℝ (Fin nL)) :
    discreteEnergy a ℓ ϕ (steepestDescentUpdate a ℓ ϕ w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * (stiffnessMaxEig a ϕ ξ)⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ^ 2 := by
  rw [norm_fderiv_discreteEnergy_linear ha_symm]; set r := linearResidual a ℓ ϕ w ξ with hr_def
  by_cases hr : r = 0
  · rw [steepestDescentUpdate_def, ← hr_def, hr, smul_zero, add_zero, norm_zero]; ring_nf; rfl
  · have hr_sq : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    have hpd := posDef_stiffnessMatrix_of_gramMinEig_pos ha_symm hα ha_coer hω
    have hAr_pos : 0 < ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ := by
      rw [stiffnessCLM_def, Matrix.inner_toEuclideanCLM]; simpa only [star_trivial] using
        hpd.dotProduct_mulVec_pos (fun h0 ↦ hr (WithLp.ofLp_injective 2 h0))
    have hAr_le : ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ ≤ stiffnessMaxEig a ϕ ξ * ‖r‖ ^ 2 := by
      rw [stiffnessCLM_def, Matrix.inner_toEuclideanCLM, stiffnessMaxEig_eq ha_symm,
        EuclideanSpace.real_norm_sq_eq]; exact ((isSymm_stiffnessMatrix ha_symm ϕ ξ
          ).dotProduct_mulVec_le_maxEigenvalue_mul r.ofLp).trans_eq (by simp [dotProduct, sq])
    have hlam_pos := stiffnessMaxEig_pos ha_symm hα ha_coer hω
    have hexp := discreteEnergy_quad_expansion ha_symm ℓ ϕ (steepestDescentUpdate a ℓ ϕ w ξ) w ξ
    rw [show steepestDescentUpdate a ℓ ϕ w ξ - w = steepestDescentStep a ℓ ϕ w ξ • r by
        rw [steepestDescentUpdate_def, ← hr_def, add_sub_cancel_left],
      show stiffnessCLM a ϕ ξ w - loadVec ℓ ϕ ξ = -r by rw [hr_def, linearResidual_def]; abel,
      map_smul, inner_smul_left, inner_smul_right, inner_neg_right, inner_smul_left, conj_trivial,
      show steepestDescentStep a ℓ ϕ w ξ = ‖r‖ ^ 2 / ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ by
        rw [steepestDescentStep_def, ← hr_def, real_inner_self_eq_norm_sq],
      real_inner_self_eq_norm_sq] at hexp
    have hident : discreteEnergy a ℓ ϕ (steepestDescentUpdate a ℓ ϕ w ξ) ξ -
        discreteEnergy a ℓ ϕ w ξ = -(1 / 2 : ℝ) * (‖r‖ ^ 4 / ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ) := by
      rw [hexp]; field_simp [hAr_pos.ne']; ring
    linarith [show (stiffnessMaxEig a ϕ ξ)⁻¹ * ‖r‖ ^ 2 ≤ ‖r‖ ^ 4 / ⟪r, stiffnessCLM a ϕ ξ r⟫_ℝ by
      rw [show (stiffnessMaxEig a ϕ ξ)⁻¹ * ‖r‖ ^ 2 = ‖r‖ ^ 4 / (stiffnessMaxEig a ϕ ξ * ‖r‖ ^ 2) by
        field_simp [hlam_pos.ne', hr_sq.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hAr_pos hAr_le]
/-- Sufficient energy decrease for the exact full linear solve. -/
theorem discreteEnergy_fullLinearUpdate_le (ℓ : StrongDual ℝ U) (w : EuclideanSpace ℝ (Fin nL)) :
    discreteEnergy a ℓ ϕ (fullLinearUpdate a ℓ ϕ w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * (stiffnessMaxEig a ϕ ξ)⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ^ 2 := by
  rw [fullLinearUpdate_def, ← reducedEnergy_def]
  exact (reducedEnergy_le_discreteEnergy ha_symm hα ha_coer hω ℓ _).trans
    (discreteEnergy_steepestDescentUpdate_le ha_symm hα ha_coer hω ℓ w)
/-- Any linear-decrease constant `β > 0` at `ξ` satisfies `stiffnessMinEig a ϕ ξ ≤ β`. -/
theorem stiffnessMinEig_le_of_linear_decrease (ℓ : StrongDual ℝ U)
    {updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL)} {β : ℝ} (hβ : 0 < β)
    (hdec : ∀ w, discreteEnergy a ℓ ϕ (updateLin w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * β⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ^ 2) :
    stiffnessMinEig a ϕ ξ ≤ β := by
  have := nonempty_fin_of_gramMinEig_pos hω
  obtain ⟨v, hv1, heig⟩ :=
    (isSymm_stiffnessMatrix ha_symm ϕ ξ).exists_unit_eigenvector_minEigenvalue
  set lamMin := stiffnessMinEig a ϕ ξ; rw [← stiffnessMinEig_eq ha_symm ϕ ξ] at *
  have hlam_pos : 0 < lamMin := lt_of_lt_of_le (mul_pos hα hω)
    (by simpa only [lamMin, stiffnessMinEig_eq ha_symm] using
      mul_gramMinEig_le_stiffnessMinEig hα.le ha_symm ha_coer ϕ ξ)
  let u : EuclideanSpace ℝ (Fin nL) := WithLp.toLp 2 v; let w := bestLinearParams a ℓ ϕ ξ + u
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simpa only [dotProduct, sq] using hv1
  have hAu : stiffnessCLM a ϕ ξ u = lamMin • u := by
    ext i; rw [stiffnessCLM_def, Matrix.toEuclideanCLM_apply_apply]; exact congrFun heig i
  have hgap := discreteEnergy_sub_reducedEnergy_eq ha_symm hα ha_coer hω ℓ w
  rw [show w - bestLinearParams a ℓ ϕ ξ = u from add_sub_cancel_left _ _, hAu, inner_smul_right,
    real_inner_self_eq_norm_sq, hu_sq, mul_one] at hgap
  have hgrad_sq : ‖fderiv ℝ (fun z ↦ discreteEnergy a ℓ ϕ z ξ) w‖ ^ 2 = lamMin ^ 2 := by
    rw [fderiv_discreteEnergy_linear ha_symm, LinearIsometryEquiv.norm_map,
      show stiffnessCLM a ϕ ξ w - loadVec ℓ ϕ ξ = lamMin • u by
        simp only [w, map_add, stiffnessCLM_bestLinearParams ha_symm hα ha_coer hω ℓ, hAu,
          add_sub_cancel_left], norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow, hu_sq, mul_one]
  have hd := hdec w; rw [hgrad_sq] at hd
  have hopt := reducedEnergy_le_discreteEnergy ha_symm hα ha_coer hω ℓ (updateLin w ξ)
  simpa only [mul_inv_cancel_left₀ hβ.ne', mul_one] using
    mul_le_mul_of_nonneg_left (show β⁻¹ * lamMin ≤ 1 by nlinarith) hβ.le
/-- Lower bound `α * ω(ξ) ≤ β` for any linear-decrease constant `β > 0`. -/
theorem mul_gramMinEig_le_of_linear_decrease (ℓ : StrongDual ℝ U)
    {updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL)} {β : ℝ} (hβ : 0 < β)
    (hdec : ∀ w, discreteEnergy a ℓ ϕ (updateLin w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * β⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξ) w‖ ^ 2) :
    α * gramMinEig ϕ ξ ≤ β := (mul_gramMinEig_le_stiffnessMinEig hα.le ha_symm ha_coer ϕ ξ).trans
  (stiffnessMinEig_le_of_linear_decrease ha_symm hα ha_coer hω ℓ hβ hdec)
end FiberSPDPoint
/-- Reduction of `K★ = inf_{w ∈ W, ξ ∈ X} K(w, ξ)` to `inf_{ξ ∈ X} K^red(ξ)`. -/
theorem discreteEnergyInf_eq_sInf_reducedEnergy (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
    {X : Set XAmb} (hω : ∀ ξ ∈ X, 0 < gramMinEig ϕ ξ) :
    discreteEnergyInf a ℓ ϕ X = sInf (reducedEnergy a ℓ ϕ '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · rw [discreteEnergyInf_def]; simp
  · obtain ⟨ξ₀, hξ₀⟩ := hX_ne
    refine le_antisymm (le_csInf ⟨reducedEnergy a ℓ ϕ ξ₀, ξ₀, hξ₀, rfl⟩ ?_) ?_
    · rintro _ ⟨ξ, hξ, rfl⟩; exact discreteEnergyInf_le_reducedEnergy hα ha_coer ℓ ϕ hξ
    · have hT_bdd : BddBelow (reducedEnergy a ℓ ϕ '' X) := ⟨-(‖ℓ‖ ^ 2 / (2 * α)), by
        rintro _ ⟨η, _, rfl⟩; rw [reducedEnergy_def]
        exact neg_sq_div_le_discreteEnergy hα ha_coer ℓ ϕ _ η⟩
      rw [discreteEnergyInf_def]; refine le_csInf ⟨discreteEnergy a ℓ ϕ 0 ξ₀, 0, ξ₀, hξ₀, rfl⟩ ?_
      rintro _ ⟨w, ξ, hξ, rfl⟩; exact (csInf_le hT_bdd ⟨ξ, hξ, rfl⟩).trans
        (reducedEnergy_le_discreteEnergy ha_symm hα ha_coer (hω ξ hξ) ℓ w)
/-- Existence of global reduced-energy minimisers (`X★ ≠ ∅`) on a nonempty compact set `X`. -/
theorem nonempty_bestNonlinearSet [TopologicalSpace XAmb] {X : Set XAmb} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U}
    (hω : ∀ ξ ∈ X, 0 < gramMinEig ϕ ξ) (hcont : ContinuousOn (reducedEnergy a ℓ ϕ) X) :
    (bestNonlinearSet a ℓ ϕ X).Nonempty := by
  obtain ⟨ξStar, hξStar, hmin⟩ := hX_comp.exists_isMinOn hX_ne hcont
  refine ⟨ξStar, mem_bestNonlinearSet_iff.mpr ⟨hξStar, ?_⟩⟩
  rw [discreteEnergyInf_eq_sInf_reducedEnergy ha_symm hα ha_coer ℓ ϕ hω]
  exact le_antisymm (le_csInf (hX_ne.image _) (by rintro _ ⟨η, hη, rfl⟩; exact hmin hη))
    (csInf_le (hX_comp.image_of_continuousOn hcont).bddBelow ⟨ξStar, hξStar, rfl⟩)
end SymmCoercive
section EnvelopeCalculus
variable [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
/-- Differentiability of `η ↦ ℓ(η)_j` by odd polarization without differentiating `ϕ` into `U`. -/
theorem differentiableAt_loadVec_coord {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ξ : XAmb}
    (hK_diff : ∀ w : EuclideanSpace ℝ (Fin nL), DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ)
    (j : Fin nL) : DifferentiableAt ℝ (fun η ↦ loadVec ℓ ϕ η j) ξ := by
  let ej : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single j 1
  rw [show (fun η ↦ loadVec ℓ ϕ η j) =
      fun η ↦ (1 / 2 : ℝ) * (discreteEnergy a ℓ ϕ (-ej) η - discreteEnergy a ℓ ϕ ej η) by
    ext η; have hneg_ej : realisation ϕ (-ej) η = -ϕ η j := by
      simpa only [ej, neg_one_smul, realisation_single_left, one_smul] using
        realisation_smul_left ϕ (-1 : ℝ) ej η
    rw [loadVec_apply, discreteEnergy_def, discreteEnergy_def, hneg_ej,
      show realisation ϕ ej η = ϕ η j by simp [ej, realisation_single_left],
      ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def]
    simp only [map_neg, neg_apply, neg_neg]; ring]
  exact ((hK_diff (-ej)).sub (hK_diff ej)).const_mul (1 / 2 : ℝ)
/-- Differentiability of `η ↦ A(η)_{i, j}` by quadratic polarization without differentiating `ϕ`. -/
theorem differentiableAt_stiffnessMatrix_entry (ha_symm : ∀ x y : U, a x y = a y x)
    {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ξ : XAmb}
    (hK_diff : ∀ w : EuclideanSpace ℝ (Fin nL), DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ)
    (i j : Fin nL) : DifferentiableAt ℝ (fun η ↦ stiffnessMatrix a ϕ η i j) ξ := by
  let ei : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin nL) := EuclideanSpace.single j 1
  let s (w : EuclideanSpace ℝ (Fin nL)) (η : XAmb) :=
    discreteEnergy a ℓ ϕ w η + discreteEnergy a ℓ ϕ (-w) η
  have hs_diff : ∀ w, DifferentiableAt ℝ (s w) ξ := fun w ↦ (hK_diff w).add (hK_diff (-w))
  rw [show (fun η ↦ stiffnessMatrix a ϕ η i j) =
      fun η ↦ (1 / 2 : ℝ) * (s (ei + ej) η - s ei η - s ej η) by
    ext η; simp only [s, ei, ej, discreteEnergy_add_neg, realisation_add_left,
      realisation_single_left, one_smul, stiffnessMatrix_apply, map_add, add_apply]
    linarith [ha_symm (ϕ η i) (ϕ η j)]]
  exact (((hs_diff (ei + ej)).sub (hs_diff ei)).sub (hs_diff ej)).const_mul (1 / 2 : ℝ)
private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → XAmb → ℝ) {ξ : XAmb}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) ξ) : DifferentiableAt ℝ (fun η ↦ ∏ i ∈ s, f i η) ξ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simpa only [Finset.prod_insert hk] using
      (hf k (Finset.mem_insert_self k s)).fun_mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma differentiableAt_matrix_det {M : XAmb → Matrix (Fin nL) (Fin nL) ℝ} {ξ : XAmb}
    (hM : ∀ i j : Fin nL, DifferentiableAt ℝ (fun η ↦ M η i j) ξ) :
    DifferentiableAt ℝ (fun η ↦ (M η).det) ξ := by
  rw [show (fun η ↦ (M η).det) = fun η ↦ ∑ σ : Equiv.Perm (Fin nL),
    (Equiv.Perm.sign σ : ℝ) * ∏ k, M η (σ k) k by ext η; simp [Matrix.det_apply']]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_finset_prod Finset.univ
    (fun k η ↦ M η (σ k) k) fun k _ ↦ hM (σ k) k).const_mul _
private lemma hasFDerivAt_zero_of_inner_vanish {u v : XAmb → EuclideanSpace ℝ (Fin nL)} {ξ : XAmb}
    (hu : DifferentiableAt ℝ u ξ) (hv : DifferentiableAt ℝ v ξ) (hu0 : u ξ = 0) (hv0 : v ξ = 0) :
    HasFDerivAt (fun η ↦ ⟪u η, v η⟫_ℝ) (0 : XAmb →L[ℝ] ℝ) ξ := by
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin nL))) ↦ by
    simpa [hu0, hv0] using (differentiableAt_euclidean.mp hu i).hasFDerivAt.mul
      (differentiableAt_euclidean.mp hv i).hasFDerivAt
  rw [Finset.sum_const_zero] at hsum; refine hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ by simp [Finset.sum_apply, Pi.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])
section EnvelopeSymmCoercive
variable (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
include ha_symm hα ha_coer
section EnvelopePoint
variable {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ)
  (hK_diff : ∀ w : EuclideanSpace ℝ (Fin nL), DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ)
include hω hK_diff
/-- Differentiability of `bestLinearParams a ℓ ϕ` at `ξ` via Cramer's rule. -/
theorem differentiableAt_bestLinearParams : DifferentiableAt ℝ (bestLinearParams a ℓ ϕ) ξ := by
  rw [differentiableAt_euclidean]; intro i
  have hA := differentiableAt_stiffnessMatrix_entry ha_symm hK_diff
  have hdet_ne := det_stiffnessMatrix_ne_zero_of_gramMinEig_pos ha_symm hα ha_coer hω
  have hadj_diff : ∀ j : Fin nL,
      DifferentiableAt ℝ (fun η ↦ (stiffnessMatrix a ϕ η).adjugate i j) ξ := fun j ↦ by
    rw [show (fun η ↦ (stiffnessMatrix a ϕ η).adjugate i j) = fun η ↦ ((stiffnessMatrix a ϕ η
      ).updateRow j (Pi.single i 1)).det from funext fun _ ↦ Matrix.adjugate_apply _ i j]
    refine differentiableAt_matrix_det fun r s ↦ ?_; by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]; exact hA r s
  rw [show (fun η ↦ bestLinearParams a ℓ ϕ η i) = fun η ↦ ∑ j : Fin nL,
      ((stiffnessMatrix a ϕ η).det)⁻¹ * (stiffnessMatrix a ϕ η).adjugate i j * loadVec ℓ ϕ η j by
    ext η; rw [bestLinearParams_def, Matrix.toEuclideanCLM_apply_apply]; exact Finset.sum_congr rfl
      fun j _ ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]]
  exact DifferentiableAt.fun_sum fun j _ ↦ (((differentiableAt_matrix_det hA).inv hdet_ne).fun_mul
    (hadj_diff j)).fun_mul (differentiableAt_loadVec_coord hK_diff j)
/-- Envelope theorem: `K^red` has Fréchet derivative `∇_X K(w^best(ξ), ξ)` at `ξ`. -/
theorem hasFDerivAt_reducedEnergy : HasFDerivAt (reducedEnergy a ℓ ϕ)
    (fderiv ℝ (discreteEnergy a ℓ ϕ (bestLinearParams a ℓ ϕ ξ)) ξ) ξ := by
  let wStar := bestLinearParams a ℓ ϕ ξ; let Δw η := bestLinearParams a ℓ ϕ η - wStar
  let q₁ η := stiffnessCLM a ϕ η (Δw η); let q₂ η := stiffnessCLM a ϕ η wStar - loadVec ℓ ϕ η
  have hΔw_diff :=
    (differentiableAt_bestLinearParams ha_symm hα ha_coer hω hK_diff).sub_const wStar
  have hΔw0 : Δw ξ = 0 := sub_self wStar
  have hA := differentiableAt_stiffnessMatrix_entry ha_symm hK_diff
  have hq₁_diff : DifferentiableAt ℝ q₁ ξ := differentiableAt_euclidean.mpr fun i ↦ by
    rw [show (fun η ↦ q₁ η i) = fun η ↦ ∑ j : Fin nL, stiffnessMatrix a ϕ η i j * Δw η j by
      ext η; dsimp only [q₁]; rw [stiffnessCLM_def, Matrix.toEuclideanCLM_apply_apply]]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (hA i j).fun_mul (differentiableAt_euclidean.mp hΔw_diff j)
  have hq₂_diff : DifferentiableAt ℝ q₂ ξ := differentiableAt_euclidean.mpr fun i ↦ by
    rw [show (fun η ↦ q₂ η i) = fun η ↦ (∑ j : Fin nL, stiffnessMatrix a ϕ η i j * wStar j) -
      loadVec ℓ ϕ η i by ext η; dsimp only [q₂]; rw [PiLp.sub_apply, stiffnessCLM_def,
        Matrix.toEuclideanCLM_apply_apply]]
    exact (DifferentiableAt.fun_sum fun j _ ↦ (hA i j).mul_const (wStar j)).sub
      (differentiableAt_loadVec_coord hK_diff i)
  have hrem1 := (hasFDerivAt_zero_of_inner_vanish hΔw_diff hq₁_diff hΔw0
    (by simp [q₁, hΔw0])).const_mul (1 / 2 : ℝ)
  have hrem2 := hasFDerivAt_zero_of_inner_vanish hΔw_diff hq₂_diff hΔw0
    (sub_eq_zero.mpr (stiffnessCLM_bestLinearParams ha_symm hα ha_coer hω ℓ))
  simpa only [smul_zero, add_zero] using
    (((hK_diff wStar).hasFDerivAt.add hrem1).add hrem2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by
        simp only [Pi.add_apply]; rw [reducedEnergy_def]
        change discreteEnergy a ℓ ϕ (bestLinearParams a ℓ ϕ η) η = discreteEnergy a ℓ ϕ wStar η +
          (1 / 2 : ℝ) * ⟪Δw η, q₁ η⟫_ℝ + ⟪Δw η, q₂ η⟫_ℝ
        linarith [discreteEnergy_quad_expansion ha_symm ℓ ϕ (bestLinearParams a ℓ ϕ η) wStar η])
/-- Envelope identity `∇K^red(ξ) = ∇_X K(w^best(ξ), ξ)`. -/
theorem fderiv_reducedEnergy_eq : fderiv ℝ (reducedEnergy a ℓ ϕ) ξ =
    fderiv ℝ (discreteEnergy a ℓ ϕ (bestLinearParams a ℓ ϕ ξ)) ξ :=
  (hasFDerivAt_reducedEnergy ha_symm hα ha_coer hω hK_diff).fderiv
end EnvelopePoint
/-- Nonemptiness of `Π_ψ★(ξ) = bregmanProjBest a ℓ ϕ X ψ ξ` under compactness and continuity. -/
theorem nonempty_bregmanProjBest {X : Set XAmb} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U} (hω : ∀ η ∈ X, 0 < gramMinEig ϕ η)
    (hK_cont : ContinuousOn (reducedEnergy a ℓ ϕ) X) {ψ : XAmb → ℝ} (hψ_cont : ContinuousOn ψ X)
    (ξ : XAmb) : (bregmanProjBest a ℓ ϕ X ψ ξ).Nonempty := by
  let XStar := bestNonlinearSet a ℓ ϕ X
  have hXStar_ne := nonempty_bestNonlinearSet ha_symm hα ha_coer hX_comp hX_ne ℓ hω hK_cont
  have hXStar_comp := isCompact_bestNonlinearSet a ℓ ϕ hX_comp hK_cont
  have hsub : XStar ⊆ X := fun η hη ↦ ((mem_bestNonlinearSet_iff (a := a)).mp hη).1
  have hD_cont : ContinuousOn (fun η ↦ bregmanDivergence ψ η ξ) XStar := by
    rw [show (fun η ↦ bregmanDivergence ψ η ξ) =
      Optimization.bregmanProxObj ψ (0 : StrongDual ℝ XAmb) 1 ξ by
        ext η; simp only [Optimization.bregmanProxObj_zero_left, one_mul]]
    exact Optimization.continuousOn_bregmanProxObj (0 : StrongDual ℝ XAmb) 1 ξ (hψ_cont.mono hsub)
  obtain ⟨ξStar, hξStar, hmin⟩ := hXStar_comp.exists_isMinOn hXStar_ne hD_cont
  refine ⟨ξStar, mem_bregmanProjBest_iff.mpr ⟨hξStar, ?_⟩⟩; rw [bregmanDistBest_def]
  exact le_antisymm (le_csInf ⟨bregmanDivergence ψ ξStar ξ, ξStar, hξStar, rfl⟩
      (by rintro _ ⟨η, hη, rfl⟩; exact hmin hη))
    (csInf_le (hXStar_comp.image_of_continuousOn hD_cont).bddBelow ⟨ξStar, hξStar, rfl⟩)
/-- Equivalence `δ_ψ★(ξ) = 0 ↔ ξ ∈ X★` (`4.convergence.tex`:267) on compact `X` for strongly
convex `ψ`. -/
theorem bregmanDistBest_eq_zero_iff {X : Set XAmb} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin nL → U} (hω : ∀ η ∈ X, 0 < gramMinEig ϕ η)
    (hK_cont : ContinuousOn (reducedEnergy a ℓ ϕ) X) {ψ : XAmb → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ η ∈ X, DifferentiableAt ℝ ψ η)
    {ξ : XAmb} (hξ : ξ ∈ X) :
    bregmanDistBest a ℓ ϕ X ψ ξ = 0 ↔ ξ ∈ bestNonlinearSet a ℓ ϕ X := by
  have hψ_cont : ContinuousOn ψ X := fun η hη ↦ (hψ_diff η hη).continuousAt.continuousWithinAt
  have hnn : ∀ η ∈ bestNonlinearSet a ℓ ϕ X, 0 ≤ bregmanDivergence ψ η ξ := fun η hη ↦
    bregmanDivergence_nonneg_of_strongConvexOn hμ.le hψ_sc hξ
      ((mem_bestNonlinearSet_iff (a := a)).mp hη).1 (hψ_diff ξ hξ)
  refine ⟨fun h0 ↦ ?_, fun hbest ↦ ?_⟩
  · obtain ⟨ξStar, hξStar⟩ := nonempty_bregmanProjBest ha_symm hα ha_coer hX_comp hX_ne ℓ hω
      hK_cont hψ_cont ξ
    obtain ⟨hξStar_best, hD_eq⟩ := mem_bregmanProjBest_iff.mp hξStar
    have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc
      ((mem_bestNonlinearSet_iff (a := a)).mp hξStar_best).1 hξ (hψ_diff ξ hξ)
    rw [hD_eq, h0] at hquad
    have hnorm0 : ‖ξStar - ξ‖ = 0 := sq_eq_zero_iff.mp <| le_antisymm
      (nonpos_of_mul_nonpos_right hquad (half_pos hμ)) (sq_nonneg _)
    rwa [← sub_eq_zero.mp (norm_eq_zero.mp hnorm0)]
  · have hle : bregmanDistBest a ℓ ϕ X ψ ξ ≤ bregmanDivergence ψ ξ ξ := by
      rw [bregmanDistBest_def]
      exact csInf_le ⟨0, by rintro _ ⟨η, hη, rfl⟩; exact hnn η hη⟩ ⟨ξ, hbest, rfl⟩
    have hself : bregmanDivergence ψ ξ ξ = 0 := by simp
    rw [hself] at hle
    exact le_antisymm hle (by
      rw [bregmanDistBest_def]
      exact le_csInf ⟨_, ξ, hbest, rfl⟩ (by rintro _ ⟨η, hη, rfl⟩; exact hnn η hη))
end EnvelopeSymmCoercive
end EnvelopeCalculus
end VariationalAndLinear
/-! ### Two-step alternating algorithm and mirror-descent optimality -/
section AlgorithmAndMirrorDescent
/-- Tracked iterate record for the two-step alternating minimiser. -/
structure OptimiserIterate (XAmb : Type*) (nL : ℕ) where
  /-- Current linear parameter vector `w_k`. -/
  wCur : EuclideanSpace ℝ (Fin nL)
  /-- Current nonlinear parameter `ξ_k`. -/
  ξCur : XAmb
  /-- Linear parameter vector `w_min` achieving the lowest observed discrete energy. -/
  wMin : EuclideanSpace ℝ (Fin nL)
  /-- Nonlinear parameter `ξ_min` achieving the lowest observed discrete energy. -/
  ξMin : XAmb
  /-- Lowest discrete energy value `K_min` observed so far. -/
  energyMin : ℝ
  /-- Boolean flag indicating whether an early-stopping threshold has terminated the loop. -/
  halted : Bool
section TwoStepAlgorithm
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [SeminormedAddCommGroup XAmb] (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
section EpochLoop
variable (updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
  (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb)
/-- Single epoch body of the two-step alternating minimiser with early-stopping thresholds. -/
def optimiserEpochStep (εX εK γk : ℝ) (it : OptimiserIterate XAmb nL) : OptimiserIterate XAmb nL :=
  if it.halted then it else
    let ξ' := updateNonlin it.wCur it.ξCur γk; let w' := updateLin it.wCur ξ'
    let k' := discreteEnergy a ℓ ϕ w' ξ'
    let stop := if ‖ξ' - it.ξCur‖ ≤ εX ∨ |k' - discreteEnergy a ℓ ϕ it.wCur it.ξCur| ≤ εK
      then true else false
    if k' < it.energyMin then ⟨w', ξ', w', ξ', k', stop⟩
    else ⟨w', ξ', it.wMin, it.ξMin, it.energyMin, stop⟩
/-- Definitional unfolding of `optimiserEpochStep`. -/
theorem optimiserEpochStep_def (εX εK γk : ℝ) (it : OptimiserIterate XAmb nL) :
    optimiserEpochStep a ℓ ϕ updateLin updateNonlin εX εK γk it = if it.halted then it else
      let ξ' := updateNonlin it.wCur it.ξCur γk; let w' := updateLin it.wCur ξ'
      let k' := discreteEnergy a ℓ ϕ w' ξ'
      let stop := if ‖ξ' - it.ξCur‖ ≤ εX ∨ |k' - discreteEnergy a ℓ ϕ it.wCur it.ξCur| ≤ εK
        then true else false
      if k' < it.energyMin then ⟨w', ξ', w', ξ', k', stop⟩
      else ⟨w', ξ', it.wMin, it.ξMin, it.energyMin, stop⟩ := by rfl
section RunEpochs
variable (γ : ℕ → ℝ) (εX εK : ℝ) (init : OptimiserIterate XAmb nL)
/-- Execution of `E` epochs `k = 0, ..., E - 1` of the two-step alternating minimiser. -/
def runOptimiserEpochs : ℕ → OptimiserIterate XAmb nL
  | 0 => init
  | k + 1 => optimiserEpochStep a ℓ ϕ updateLin updateNonlin εX εK (γ k) (runOptimiserEpochs k)
/-- Zero-epoch base case for `runOptimiserEpochs`. -/
@[simp, grind =] theorem runOptimiserEpochs_zero :
    runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK init 0 = init := by rfl
/-- Successor-epoch recursion step for `runOptimiserEpochs`. -/
@[simp, grind =] theorem runOptimiserEpochs_succ (k : ℕ) :
    runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK init (k + 1) =
      optimiserEpochStep a ℓ ϕ updateLin updateNonlin εX εK (γ k)
        (runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK init k) := by rfl
private lemma runOptimiserEpochs_energyMin_invariant
    (hinit : init.energyMin = discreteEnergy a ℓ ϕ init.wMin init.ξMin) (epochs : ℕ) :
    let out := runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK init epochs
    out.energyMin = discreteEnergy a ℓ ϕ out.wMin out.ξMin ∧ out.energyMin ≤ init.energyMin := by
  induction epochs with
  | zero => exact ⟨hinit, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨heq, hle⟩; dsimp only; rw [runOptimiserEpochs_succ, optimiserEpochStep_def]
    set prev := runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK init k
    by_cases hhalt : prev.halted = true
    · simp only [hhalt, ↓reduceIte]; exact ⟨heq, hle⟩
    · simp only [hhalt]
      by_cases hlt : discreteEnergy a ℓ ϕ (updateLin prev.wCur
          (updateNonlin prev.wCur prev.ξCur (γ k)))
          (updateNonlin prev.wCur prev.ξCur (γ k)) < prev.energyMin
      · simp only [hlt, ↓reduceIte]; exact ⟨by rfl, hlt.le.trans hle⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨heq, hle⟩
end RunEpochs
end EpochLoop
section RunTwoStep
variable (updateLin updateFinal : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
  (updateNonlin : EuclideanSpace ℝ (Fin nL) → XAmb → ℝ → XAmb) (γ : ℕ → ℝ) (εX εK : ℝ)
  (epochs : ℕ) (wInit : EuclideanSpace ℝ (Fin nL)) (ξInit : XAmb)
/-- Complete two-step alternating minimiser with initial/final linear solves and early stopping. -/
def runTwoStepOptimiser : EuclideanSpace ℝ (Fin nL) × XAmb :=
  let w₀ := updateLin wInit ξInit
  let out := runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK
    ⟨w₀, ξInit, w₀, ξInit, discreteEnergy a ℓ ϕ w₀ ξInit, false⟩ epochs
  (updateFinal out.wMin out.ξMin, out.ξMin)
/-- Definitional unfolding of `runTwoStepOptimiser`. -/
theorem runTwoStepOptimiser_def :
    runTwoStepOptimiser a ℓ ϕ updateLin updateFinal updateNonlin γ εX εK epochs wInit ξInit =
      let w₀ := updateLin wInit ξInit
      let out := runOptimiserEpochs a ℓ ϕ updateLin updateNonlin γ εX εK
        ⟨w₀, ξInit, w₀, ξInit, discreteEnergy a ℓ ϕ w₀ ξInit, false⟩ epochs
      (updateFinal out.wMin out.ξMin, out.ξMin) := by rfl
/-- Worst-case discrete-energy guarantee for `runTwoStepOptimiser`. -/
theorem discreteEnergy_runTwoStepOptimiser_le
    (hFinal : ∀ w ξ, discreteEnergy a ℓ ϕ (updateFinal w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ) :
    let out :=
      runTwoStepOptimiser a ℓ ϕ updateLin updateFinal updateNonlin γ εX εK epochs wInit ξInit
    discreteEnergy a ℓ ϕ out.1 out.2 ≤ discreteEnergy a ℓ ϕ (updateLin wInit ξInit) ξInit := by
  dsimp only; rw [runTwoStepOptimiser_def]; dsimp only
  obtain ⟨heq, hle⟩ := runOptimiserEpochs_energyMin_invariant a ℓ ϕ updateLin updateNonlin γ εX εK
    ⟨updateLin wInit ξInit, ξInit, updateLin wInit ξInit, ξInit,
      discreteEnergy a ℓ ϕ (updateLin wInit ξInit) ξInit, false⟩ rfl epochs
  exact (hFinal _ _).trans (heq ▸ hle)
/-- Worst-case energy-norm guarantee (`3.algorithm.tex` lines 10–11) for `runTwoStepOptimiser`:
`‖R(out) - u★‖_a ≤ ‖R(w₀, ξ₀) - u★‖_a`. -/
theorem energyNorm_runTwoStepOptimiser_sub_exactSolution_le [CompleteSpace U]
    {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
    (hFinal : ∀ w ξ, discreteEnergy a ℓ ϕ (updateFinal w ξ) ξ ≤ discreteEnergy a ℓ ϕ w ξ) :
    let out :=
      runTwoStepOptimiser a ℓ ϕ updateLin updateFinal updateNonlin γ εX εK epochs wInit ξInit
    energyNorm a (realisation ϕ out.1 out.2 - exactSolution hα ha_coer ℓ) ≤
      energyNorm a
        (realisation ϕ (updateLin wInit ξInit) ξInit - exactSolution hα ha_coer ℓ) := by
  intro out
  have hK := discreteEnergy_runTwoStepOptimiser_le a ℓ ϕ updateLin updateFinal updateNonlin γ εX εK
    epochs wInit ξInit hFinal
  dsimp only at hK
  rw [discreteEnergy_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer,
    discreteEnergy_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer] at hK
  have hsq : energyNorm a (realisation ϕ out.1 out.2 - exactSolution hα ha_coer ℓ) ^ 2 ≤
      energyNorm a (realisation ϕ (updateLin wInit ξInit) ξInit -
        exactSolution hα ha_coer ℓ) ^ 2 := by linarith only [hK]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (energyNorm_nonneg a _), abs_of_nonneg (energyNorm_nonneg a _)] at habs
end RunTwoStep
end TwoStepAlgorithm
section MirrorDescentProperties
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb] {ψ : XAmb → ℝ} {X : Set XAmb} {μ : ℝ}
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
  (w : EuclideanSpace ℝ (Fin nL))
/-- Feasibility `mirrorDescentStep ψ X a ℓ ϕ w ξ γ ∈ X` on a compact set `X`. -/
theorem mirrorDescentStep_mem (hX_comp : IsCompact X) (hψ_diff : ∀ η ∈ X, DifferentiableAt ℝ ψ η)
    {ξ : XAmb} (hξ : ξ ∈ X) (γ : ℝ) : mirrorDescentStep ψ X a ℓ ϕ w ξ γ ∈ X := by
  rw [mirrorDescentStep_def]; exact Optimization.bregmanProx_mem _ 1 ξ hX_comp ⟨ξ, hξ⟩
    fun η hη ↦ (hψ_diff η hη).continuousAt.continuousWithinAt
/-- Optimality `mirrorDescentStep ψ X a ℓ ϕ w ξ γ ∈ mirrorProxSet ψ X a ℓ ϕ w ξ γ`. -/
theorem mirrorDescentStep_mem_mirrorProxSet (hX_comp : IsCompact X)
    (hψ_diff : ∀ η ∈ X, DifferentiableAt ℝ ψ η) {ξ : XAmb} (hξ : ξ ∈ X) (γ : ℝ) :
    mirrorDescentStep ψ X a ℓ ϕ w ξ γ ∈ mirrorProxSet ψ X a ℓ ϕ w ξ γ := by
  rw [mirrorProxSet_def]; refine ⟨mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ, ?_⟩
  rw [mirrorDescentStep_def]; exact Optimization.isMinOn_bregmanProx _ 1 ξ hX_comp ⟨ξ, hξ⟩
    fun η hη ↦ (hψ_diff η hη).continuousAt.continuousWithinAt
/-- Uniqueness `mirrorProxSet = {mirrorDescentStep}` under strong convexity on compact `X`. -/
theorem mirrorProxSet_eq_singleton (hX_comp : IsCompact X) (hμ : 0 < μ)
    (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ η ∈ X, DifferentiableAt ℝ ψ η) {ξ : XAmb}
    (hξ : ξ ∈ X) (γ : ℝ) : mirrorProxSet ψ X a ℓ ϕ w ξ γ = {mirrorDescentStep ψ X a ℓ ϕ w ξ γ} := by
  ext η; simp only [Set.mem_singleton_iff]
  refine ⟨fun hη ↦ ?_, fun h ↦ h ▸ mirrorDescentStep_mem_mirrorProxSet a ℓ ϕ w hX_comp hψ_diff hξ γ⟩
  rw [mirrorProxSet_def] at hη; rw [mirrorDescentStep_def]
  exact (Optimization.bregmanProx_eq_of_isMinOn hψ_sc hμ zero_lt_one hη.1 hη.2).symm
/-- First-order normal-cone characterization of `η ∈ mirrorProxSet ψ X a ℓ ϕ w ξ γ` for `η ∈ X`. -/
theorem mem_mirrorProxSet_iff_frechetNormalCone (hψ_conv : ConvexOn ℝ X ψ) (ξ : XAmb) (γ : ℝ)
    {η : XAmb} (hη : η ∈ X) (hψ_diff : DifferentiableAt ℝ ψ η) : η ∈ mirrorProxSet ψ X a ℓ ϕ w ξ γ ↔
      -(γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) - fderiv ℝ ψ η + fderiv ℝ ψ ξ ∈
        VariationalAnalysis.frechetNormalCone X η := by
  rw [mirrorProxSet_def, Set.mem_sep_iff, and_iff_right hη,
    Optimization.isMinOn_bregmanProxObj_iff_variational hψ_conv zero_le_one hη
      hψ_diff.hasFDerivAt.hasFDerivWithinAt,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hψ_conv.1 hη]
  refine forall₂_congr fun z _ ↦ ?_
  simp only [add_apply, sub_apply, neg_apply, one_mul]; constructor <;> intro h <;> linarith
/-- Direct normal-cone inclusion for `mirrorDescentStep ψ X a ℓ ϕ w ξ γ`. -/
theorem mirrorDescentStep_mem_frechetNormalCone (hX_comp : IsCompact X) (hμ : 0 < μ)
    (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ η ∈ X, DifferentiableAt ℝ ψ η) {ξ : XAmb}
    (hξ : ξ ∈ X) (γ : ℝ) : let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ;
    -(γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) - fderiv ℝ ψ ξNext + fderiv ℝ ψ ξ ∈
      VariationalAnalysis.frechetNormalCone X ξNext := by
  dsimp only; have hmem := mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ
  exact (mem_mirrorProxSet_iff_frechetNormalCone a ℓ ϕ w (hψ_sc.convexOn fun _ ↦ by positivity)
    ξ γ hmem (hψ_diff _ hmem)).mp (mirrorDescentStep_mem_mirrorProxSet a ℓ ϕ w hX_comp hψ_diff hξ γ)
end MirrorDescentProperties
section EuclideanProjectedGradient
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [InnerProductSpace ℝ XAmb] [CompleteSpace XAmb]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U)
  (w : EuclideanSpace ℝ (Fin nL))
/-- Euclidean specialization of `mirrorProxSet` when `ψ(z) = (1 / 2) * ‖z‖ ^ 2`. -/
theorem mem_mirrorProxSet_half_norm_sq_iff (X : Set XAmb) (ξ : XAmb) (γ : ℝ) (η : XAmb) :
    η ∈ mirrorProxSet (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X a ℓ ϕ w ξ γ ↔
      η ∈ X ∧ IsMinOn (fun z : XAmb ↦ ‖z - (ξ - γ • (InnerProductSpace.toDual ℝ XAmb).symm
        (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ))‖ ^ 2) X η := by
  rw [mirrorProxSet_def, Set.mem_sep_iff]; refine and_congr_right fun _ ↦ ?_
  have hv : γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ = innerSL ℝ
      (γ • (InnerProductSpace.toDual ℝ XAmb).symm (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ)) := by
    ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left, conj_trivial,
      InnerProductSpace.toDual_symm_apply]
  rw [hv, Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff zero_lt_one, inv_one, one_smul]
/-- Unconstrained Euclidean gradient-step reduction when the step remains inside convex `X`. -/
theorem mirrorDescentStep_half_norm_sq_eq_of_mem {X : Set XAmb} (hX_conv : Convex ℝ X) (ξ : XAmb)
    (γ : ℝ) (hmem : ξ - γ • (InnerProductSpace.toDual ℝ XAmb).symm
      (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) ∈ X) :
    mirrorDescentStep (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X a ℓ ϕ w ξ γ =
      ξ - γ • (InnerProductSpace.toDual ℝ XAmb).symm (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) := by
  set ξUncon := ξ - γ • (InnerProductSpace.toDual ℝ XAmb).symm (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ)
  have hprox : ξUncon ∈ mirrorProxSet (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X a ℓ ϕ w ξ γ :=
    (mem_mirrorProxSet_half_norm_sq_iff a ℓ ϕ w X ξ γ ξUncon).mpr
      ⟨hmem, fun z _ ↦ by change ‖ξUncon - ξUncon‖ ^ 2 ≤ ‖z - ξUncon‖ ^ 2; simp⟩
  rw [mirrorProxSet_def] at hprox; rw [mirrorDescentStep_def]
  exact Optimization.bregmanProx_eq_of_isMinOn
    (Optimization.strongConvexOn_half_norm_sq hX_conv) zero_lt_one zero_lt_one hprox.1 hprox.2
/-- Effective gradient mapping equals `fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ` on interior steps. -/
theorem gradientMap_eq_fderiv_of_mem {X : Set XAmb} (hX_conv : Convex ℝ X) (ξ : XAmb) {γ : ℝ}
    (hγ : γ ≠ 0) (hmem : ξ - γ • (InnerProductSpace.toDual ℝ XAmb).symm
      (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) ∈ X) :
    gradientMap (mirrorDescentStep (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X a ℓ ϕ) w ξ γ =
      fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ := by
  rw [gradientMap_def, mirrorDescentStep_half_norm_sq_eq_of_mem a ℓ ϕ w hX_conv ξ γ hmem,
    sub_sub_cancel, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hγ, one_smul]
end EuclideanProjectedGradient
end AlgorithmAndMirrorDescent
end Papers.arxiv_2508_17687

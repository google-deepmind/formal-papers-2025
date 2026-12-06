module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón, "Reciprocal
   relationship between detectability and observability in a non-uniform setting",
   arXiv:2512.13589v1, https://arxiv.org/abs/2512.13589. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Basic Carriers, Gramians, Adjoint/Dual Systems, and System Properties

State-space carriers, Euclidean L2 norm and Loewner bridges, propagators, Gramians, adjoint/dual
systems, and system properties for Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship
between detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`,
`JDE-observability.tex`), proved under standard Lean axioms.

## Main declarations

* `eucApply`, `eucApply_def`, `norm_transpose`, `norm_eucApply_le`, `norm_mul_le`,
  `norm_toLp_mulVec_le`: Euclidean $L^2$ matrix action and operator-norm inequalities.
* `transitionMatrix`, `transitionMatrix_def`, `stateSolution`, `adjointMatrix`, `dualMatrix`:
  linear ODE transition matrices, variation-of-constants trajectories, and adjoint/dual systems.
* `controllabilityGramianW`, `controllabilityGramianW_def`, `controllabilityGramianK`,
  `controllabilityGramianK_def`, `observabilityGramianM`, `observabilityGramianM_def`,
  `observabilityGramianN`, `observabilityGramianN_def`, `observabilityGramianM_eq_mul_N`,
  `observabilityGramianM_mono_right`, `observabilityGramianN_mono_left`: controllability and
  observability Gramians, symmetry, positivity, monotonicity, and adjoint/dual Gramian identities.
* `MapsBoundedToBounded`, `mapsBoundedToBounded_def`, `IsPosOnNonneg`, `isStateControllableAt_def`,
  `IsStateControllableAt`, `IsControllableAt`, `IsCompletelyControllable`, `HasUCCBoundW`,
  `HasUCCBoundK`, `IsUCC`, `HasNUCCBoundW`, `HasNUCCBoundK`, `IsNUCC`, `HasBoundedNUCCBoundW`,
  `HasBoundedNUCCBoundK`, `IsStateObservableOn`, `IsObservableOn`, `IsCompletelyObservable`,
  `IsTotallyObservable`, `HasUCOBoundM`, `HasUCOBoundN`, `IsUCO`, `HasNUCOBoundM`,
  `HasNUCOBoundN`, `IsNUCO`, `HasBoundedNUCOBoundM`, `HasBoundedNUCOBoundN`,
  `HasKalmanCondition`, `HasUniformBoundedGrowth`, `HasNonUniformBoundedGrowthWith`,
  `hasNonUniformBoundedGrowthWith_def`, `HasNonUniformBoundedGrowth`, `HasLiteralNonUniformKalman`,
  `HasNonUniformKalman`, `IsNUESForwardWith`, `isNUESForwardWith_def`, `IsNUESForward`,
  `IsNUESBackwardWith`, `isNUESBackwardWith_def`, `IsNUESBackward`, `IsNUESBackwardNonnegWith`,
  `isNUESBackwardNonnegWith_def`, `IsNUEDWith`, `IsNUED`, `IsNUEStabWith`, `IsNUEStab`: uniform
  and non-uniform controllability, observability, growth, stability, detectability, and
  stabilizability predicates.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "R2R" => ℝ → ℝ
local notation "Iₙ" => (1 : Matrix _ _ ℝ)
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Loew[" lo "," G "," hi "]" => ((lo) • Iₙ ≤ (G) ∧ (G) ≤ (hi) • Iₙ)
local notation "LE[" c "," f "," t "," s "," G "," d "," g "]" =>
  Loew[Real.exp (-2 * (c) * (t)) * (f) (s), G, Real.exp (2 * (d) * (t)) * (g) (s)]
local notation "E2[" c "," a "," s "," b "," d "]" => (c) * exp ((a) * (s)) * exp ((b) * (d))
local notation "NUESC[" M "," b "," p "," q "]" => 1 ≤ (M) ∧ 0 < (b) ∧ (p) ∧ (q)

section L2NormBridges
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]
theorem norm_transpose [DecidableEq m] (M : Mat[m,n]) : ‖Mᵀ‖ = ‖M‖ := by
  simp only [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
theorem norm_mul_le [DecidableEq m] (M : Mat[l,m]) (N : Mat[m,n]) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ :=
  Matrix.l2_opNorm_mul M N
theorem norm_toLp_mulVec_le (M : Mat[m,n]) (x : EucS[n]) :
    ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
end L2NormBridges
/-- Action of a rectangular real matrix `M : Matrix m n ℝ` on `EuclideanSpace ℝ n`. -/
@[nolint defsWithUnderscore]
def eucApply {m n : Type*} [Fintype n] (M : Mat[m,n]) (x : EucS[n]) : EucS[m] :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)
theorem norm_eucApply_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Mat[m,n])
    (x : EucS[n]) : ‖eucApply M x‖ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
section EucApplyBasic
open Matrix
local notation "eA" => eucApply
variable {m n : Type*} [Fintype n] (M N : Mat[m,n]) (x y : EucS[n]) (c : ℝ)
theorem eucApply_def : eA M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by rfl
@[simp] theorem ofLp_eucApply : (eA M x).ofLp = M *ᵥ x.ofLp := by rfl
@[simp] theorem eucApply_apply (i : m) : eA M x i = (M *ᵥ x.ofLp) i := by rfl
@[simp] theorem eucApply_zero_left : eA (0 : Mat[m,n]) x = 0 := congrArg _ (zero_mulVec _)
@[simp] theorem eucApply_zero_right : eA M 0 = 0 := congrArg _ (mulVec_zero M)
@[simp] theorem eucApply_add_left : eA (M + N) x = eA M x + eA N x := congrArg _ (add_mulVec _ _ _)
@[simp] theorem eucApply_add_right : eA M (x + y) = eA M x + eA M y := congrArg _ (mulVec_add _ _ _)
@[simp] theorem eucApply_sub_left : eA (M - N) x = eA M x - eA N x := congrArg _ (sub_mulVec _ _ _)
@[simp] theorem eucApply_sub_right : eA M (x - y) = eA M x - eA M y := congrArg _ (mulVec_sub _ _ _)
@[simp] theorem eucApply_neg_left : eA (-M) x = -eA M x := congrArg _ (neg_mulVec _ _)
@[simp] theorem eucApply_neg_right : eA M (-x) = -eA M x := congrArg _ (mulVec_neg _ _)
@[simp] theorem eucApply_smul_left : eA (c • M) x = c • eA M x := congrArg _ (smul_mulVec _ _ _)
@[simp] theorem eucApply_smul_right : eA M (c • x) = c • eA M x := congrArg _ (mulVec_smul _ _ _)
theorem continuous_eucApply : Continuous (fun p : Mat[m,n] × EucS[n] ↦ eA p.1 p.2) := by
  let f : Mat[m,n] × EucS[n] → (n → ℝ) := fun p ↦ p.2.ofLp
  have hf : Continuous f := (PiLp.continuous_ofLp 2 fun _ : n ↦ ℝ).comp continuous_snd
  exact (PiLp.continuous_toLp 2 fun _ : m ↦ ℝ).comp
    (continuous_pi fun i ↦ by change Continuous fun p ↦ ∑ j, p.1 i j * f p j; fun_prop)
variable {l : Type*} [Fintype m]
theorem eucApply_mul (P : Mat[l,m]) (Q : Mat[m,n]) (z : EucS[n]) :
    eA (P * Q) z = eA P (eA Q z) := congrArg _ (mulVec_mulVec z.ofLp P Q).symm
theorem inner_eucApply_transpose (z : EucS[m]) : ⟪eA M x, z⟫ = ⟪x, eA Mᵀ z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_eucApply, dotProduct,
    mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem norm_eucApply_sq_eq_dotProduct : ‖eA M x‖ ^ 2 = x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, inner_eucApply_transpose,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_eucApply, ofLp_eucApply,
    mulVec_mulVec, dotProduct_comm]
end EucApplyBasic
private theorem isHermitian_iff_isSymm {n : Type*} (M : Mat[n,n]) : M.IsHermitian ↔ M.IsSymm := by
  simp [Matrix.IsHermitian, Matrix.IsSymm]
private theorem norm_sq_eq_dotProduct {n : Type*} [Fintype n] (v : EucS[n]) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
section LoewnerQuadForm
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem toEuclideanCLM_apply_eq_eucApply (M : Mat[n,n]) (x : EucS[n]) : Euc[M] x = eucApply M x :=
  by ext i; exact congrFun (Matrix.ofLp_toEuclideanCLM M x) i
@[simp] theorem eucApply_one (x : EucS[n]) : eucApply (1 : Mat[n,n]) x = x :=
  congrArg _ (Matrix.one_mulVec x.ofLp)
theorem smul_one_le_iff_forall_inner {M : Mat[n,n]} (hM : M.IsSymm) (c : ℝ) :
    c • Iₙ ≤ M ↔ ∀ v : EucS[n], c * ‖v‖ ^ 2 ≤ ⟪v, Euc[M] v⟫ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [(isHermitian_iff_isSymm _).mpr (hM.sub (Matrix.isSymm_one.smul c)), true_and,
    star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  refine ⟨fun h v ↦ by rw [Matrix.inner_toEuclideanCLM, norm_sq_eq_dotProduct]; exact h v.ofLp,
    fun h x ↦ ?_⟩
  have hx := h (WithLp.toLp 2 x); rwa [Matrix.inner_toEuclideanCLM, norm_sq_eq_dotProduct] at hx
theorem smul_one_le_iff_forall_norm_eq_one {M : Mat[n,n]} (hM : M.IsSymm) (c : ℝ) :
    c • Iₙ ≤ M ↔ ∀ v : EucS[n], ‖v‖ = 1 → c ≤ ⟪v, Euc[M] v⟫ := by
  rw [smul_one_le_iff_forall_inner hM]; refine ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v = 0; · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := h (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  exact (mul_le_mul_of_nonneg_right h1 (sq_pos_of_pos hn).le).trans_eq (by field_simp [hn.ne'])
theorem le_smul_one_iff_forall_inner {M : Mat[n,n]} (hM : M.IsSymm) (c : ℝ) :
    M ≤ c • Iₙ ↔ ∀ v : EucS[n], ⟪v, Euc[M] v⟫ ≤ c * ‖v‖ ^ 2 := by
  rw [show (M ≤ c • Iₙ) ↔ (-c) • Iₙ ≤ -M by simp [Matrix.le_iff, neg_smul],
    smul_one_le_iff_forall_inner hM.neg (-c)]
  simp only [map_neg, neg_apply, inner_neg_right, neg_mul, neg_le_neg_iff]
theorem le_smul_one_iff_forall_norm_eq_one {M : Mat[n,n]} (hM : M.IsSymm) (c : ℝ) :
    M ≤ c • Iₙ ↔ ∀ v : EucS[n], ‖v‖ = 1 → ⟪v, Euc[M] v⟫ ≤ c := by
  rw [show (M ≤ c • Iₙ) ↔ (-c) • Iₙ ≤ -M by simp [Matrix.le_iff, neg_smul],
    smul_one_le_iff_forall_norm_eq_one hM.neg (-c)]
  simp only [map_neg, neg_apply, inner_neg_right, neg_le_neg_iff]
theorem posDef_iff_forall_inner_pos {M : Mat[n,n]} (hM : M.IsSymm) :
    M.PosDef ↔ ∀ v : EucS[n], v ≠ 0 → 0 < ⟪v, Euc[M] v⟫ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [(isHermitian_iff_isSymm M).mpr hM, true_and, star_trivial]
  exact ⟨fun h v hv ↦ by rw [Matrix.inner_toEuclideanCLM]; exact h (by simpa using hv),
    fun h x hx ↦ by simpa only [Matrix.inner_toEuclideanCLM] using h (WithLp.toLp 2 x) (by simpa)⟩
theorem norm_le_of_posSemidef_of_le_smul_one {M : Mat[n,n]} (h0 : 0 ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hle : M ≤ c • Iₙ) : ‖M‖ ≤ c := by
  have hsymm := (isHermitian_iff_isSymm M).mp (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian
  have hlow := (smul_one_le_iff_forall_inner hsymm 0).mp (by simpa using h0)
  have hhigh := (le_smul_one_iff_forall_norm_eq_one hsymm c).mp hle
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M
  have hTs : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫ := fun x y ↦ by
    rw [show T y = eucApply Mᵀ y by rw [hsymm.eq, ← toEuclideanCLM_apply_eq_eucApply],
      ← inner_eucApply_transpose, ← toEuclideanCLM_apply_eq_eucApply]
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℝ) M]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun u hu ↦ ?_
  by_cases hTu : T u = 0; · rw [hTu, norm_zero]; exact hc
  have hpos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
  let v : EucS[n] := ‖T u‖⁻¹ • T u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hqp : 0 ≤ ⟪u - v, T (u - v)⟫ := by simpa [T] using hlow (u - v)
  simp only [map_sub, inner_sub_left, inner_sub_right] at hqp
  have hvu : ⟪v, T u⟫ = ⟪u, T v⟫ := by rw [hTs v u, real_inner_comm]
  have huv_eq : ⟪u, T v⟫ = ‖T u‖ := by
    rw [hTs u v]; simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
  linarith [hhigh u hu, hhigh v hv]
theorem inner_toEuclideanCLM_le_norm_mul_sq (M : Mat[n,n]) (v : EucS[n]) :
    ⟪v, Euc[M] v⟫ ≤ ‖M‖ * ‖v‖ ^ 2 :=
  (show ⟪v, Euc[M] v⟫ ≤ ‖v‖ * ‖eucApply M v‖ by
    rw [← toEuclideanCLM_apply_eq_eucApply]; exact real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_eucApply_le M v) (norm_nonneg v)).trans_eq (by ring))
end LoewnerQuadForm
section IntervalIntegralCS
local notation "IInt[" h "," a "," b "]" => IntervalIntegrable h volume a b
theorem sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : R2R}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s * g s) ^ 2 ≤ (∫ s in a..b, (f s) ^ 2) * (∫ s in a..b, (g s) ^ 2) := by
  have hfi : IInt[fun s ↦ f s ^ 2, a, b] := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hgi : IInt[fun s ↦ g s ^ 2, a, b] := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfgi : IInt[fun s ↦ f s * g s, a, b] := (hf.mul hg).intervalIntegrable_of_Icc hab
  set A := ∫ s in a..b, (g s) ^ 2; set B := ∫ s in a..b, f s * g s; set C := ∫ s in a..b, (f s) ^ 2
  have hA0 : 0 ≤ A := integral_nonneg hab fun s _ ↦ sq_nonneg (g s)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := fun r ↦ by
    have h1 : 0 ≤ ∫ s in a..b, (f s - r * g s) ^ 2 := integral_nonneg hab fun s _ ↦ sq_nonneg _
    rw [show (fun s ↦ (f s - r * g s) ^ 2) = fun s ↦
          (f s) ^ 2 - (2 * r) * (f s * g s) + r ^ 2 * (g s) ^ 2 by ext s; ring,
      integral_add (hfi.sub (hfgi.const_mul (2 * r))) (hgi.const_mul (r ^ 2)),
      integral_sub hfi (hfgi.const_mul (2 * r)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1; linarith
  by_cases hA : A = 0
  · by_contra h; have hB : B ≠ 0 := fun h0 ↦ h (by simp [h0, hA])
    have hq := hquad ((C + 1) / (2 * B))
    rw [hA, mul_zero, add_zero, show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [hB]] at hq
    linarith
  · have hq := mul_nonneg (hquad (B / A)) (lt_of_le_of_ne hA0 (Ne.symm hA)).le
    linarith [show (C - 2 * (B / A) * B + (B / A) ^ 2 * A) * A = C * A - B ^ 2 by field_simp; ring]
theorem intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {f g : R2R}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ s in a..b, f s * g s ≤ sqrt (∫ s in a..b, (f s) ^ 2) * sqrt (∫ s in a..b, (g s) ^ 2) := by
  rw [← sqrt_mul (integral_nonneg hab fun s _ ↦ sq_nonneg (f s))]
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm ▸
    sqrt_le_sqrt (sq_intervalIntegral_mul_le hab hf hg))
end IntervalIntegralCS
/-- The plant state transition matrix $\Phi_A(t, s)$ of $\dot{x}(t) = A(t)x(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def transitionMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Mat[n,n]) (t s : ℝ) : Mat[n,n] := TauCeti.linearPropagator A t s
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
section TransitionAndSolution
open TauCeti
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
theorem transitionMatrix_def (A : ℝ → Mat[n,n]) (t s : ℝ) :
    Φ[A,t,s] = linearPropagator A t s := by rfl
private noncomputable abbrev eucProp (A : ℝ → Mat[n,n]) :=
  linearPropagator fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (A s)
theorem transitionMatrix_sub_transitionMatrix {A₁ A₂ : ℝ → Mat[n,n]} (hA₁ : Continuous A₁)
    (hA₂ : Continuous A₂) (t s₀ : ℝ) :
    Φ[A₂,t,s₀] - Φ[A₁,t,s₀] = ∫ s in s₀..t, Φ[A₁,t,s] * (A₂ s - A₁ s) * Φ[A₂,s,s₀] :=
  linearPropagator_sub_linearPropagator hA₁ hA₂ t s₀
/-- Variation-of-constants state trajectory of $\dot{x}(t) = A(t)x(t) + B(t)u(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateSolution (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (t t₀ : ℝ) (x₀ : EucS[n])
    (u : ℝ → EucS[p]) : EucS[n] :=
  eucApply Φ[A,t,t₀] x₀ + ∫ τ in t₀..t, eucApply (Φ[A,t,τ] * B τ) (u τ)
theorem stateSolution_def (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (t t₀ : ℝ) (x₀ : EucS[n])
    (u : ℝ → EucS[p]) : stateSolution A B t t₀ x₀ u =
      eucApply Φ[A,t,t₀] x₀ + ∫ τ in t₀..t, eucApply (Φ[A,t,τ] * B τ) (u τ) := by rfl
@[simp] theorem stateSolution_zero_input (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (t t₀ : ℝ)
    (x₀ : EucS[n]) : stateSolution A B t t₀ x₀ 0 = eucApply Φ[A,t,t₀] x₀ := by simp [stateSolution]
theorem stateSolution_sub_stateSolution (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (t t₀ : ℝ)
    (x₁ x₀ : EucS[n]) (u : ℝ → EucS[p]) :
    stateSolution A B t t₀ x₁ u - stateSolution A B t t₀ x₀ u = eucApply Φ[A,t,t₀] (x₁ - x₀) := by
  rw [stateSolution_def, stateSolution_def, add_sub_add_right_eq_sub, ← eucApply_sub_right]
variable {A : ℝ → Mat[n,n]} (hA : Continuous A)
include hA
@[simp] theorem transitionMatrix_self (t : ℝ) : Φ[A,t,t] = 1 := linearPropagator_self hA t
theorem transitionMatrix_mul_transitionMatrix (t u s : ℝ) : Φ[A,t,u] * Φ[A,u,s] = Φ[A,t,s] :=
  linearPropagator_mul_linearPropagator hA t u s
theorem transitionMatrix_mul_swap (t s : ℝ) : Φ[A,t,s] * Φ[A,s,t] = 1 :=
  linearPropagator_mul_swap hA t s
theorem isUnit_transitionMatrix (t s : ℝ) : IsUnit Φ[A,t,s] := isUnit_linearPropagator hA t s
theorem continuous_transitionMatrix : Continuous (fun q : ℝ × ℝ ↦ Φ[A,q.1,q.2]) :=
  continuous_linearPropagator hA
theorem hasDerivAt_transitionMatrix_left (t s : ℝ) :
    HasDerivAt (fun τ ↦ Φ[A,τ,s]) (A t * Φ[A,t,s]) t := hasDerivAt_linearPropagator_left hA t s
theorem hasDerivAt_transitionMatrix_right (t s : ℝ) :
    HasDerivAt (fun σ ↦ Φ[A,t,σ]) (-(Φ[A,t,s] * A s)) s := hasDerivAt_linearPropagator_right hA t s
theorem eq_transitionMatrix_mul {Y : ℝ → Mat[n,n]} (hY : ∀ t, HasDerivAt Y (A t * Y t) t)
    (t s : ℝ) : Y t = Φ[A,t,s] * Y s := eq_linearPropagator_mul hA hY t s
theorem det_transitionMatrix (t s : ℝ) : Φ[A,t,s].det = exp (∫ τ in s..t, (A τ).trace) := by
  simpa [transitionMatrix_self hA s] using Matrix.det_eq_exp_integral_trace_mul ordConnected_univ
    hA.continuousOn (fun τ _ ↦ (hasDerivAt_transitionMatrix_left hA τ s).hasDerivWithinAt)
    (t₀ := s) (t := t) trivial trivial
theorem det_transitionMatrix_pos (t s : ℝ) : 0 < Φ[A,t,s].det :=
  (det_transitionMatrix hA t s).symm ▸ exp_pos _
private theorem toEuclideanCLM_transitionMatrix (t s : ℝ) : Euc[Φ[A,t,s]] = eucProp A t s := by
  let e := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)
  let L : Mat[n,n] →L[ℝ] (EucS[n] →L[ℝ] EucS[n]) := e.toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hLA : Continuous (fun τ ↦ L (A τ)) := L.continuous.comp hA
  have hd : ∀ τ, HasDerivAt (fun r ↦ L Φ[A,r,s]) (L (A τ) * L Φ[A,τ,s]) τ := fun τ ↦
    (L.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_transitionMatrix_left hA τ s)).congr_deriv
      (_root_.map_mul e (A τ) Φ[A,τ,s])
  have h0 : L Φ[A,s,s] = 1 := by simp [L, e, transitionMatrix_self hA]
  simpa [L, e, h0] using eq_linearPropagator_mul hLA hd t s
@[simp] theorem stateSolution_self (B : ℝ → Mat[n,p]) (t₀ : ℝ) (x₀ : EucS[n]) (u : ℝ → EucS[p]) :
    stateSolution A B t₀ t₀ x₀ u = x₀ := by simp [stateSolution, transitionMatrix_self hA]
private theorem stateSolution_eq_eucProp (B : ℝ → Mat[n,p]) (t t₀ : ℝ) (x₀ : EucS[n])
    (u : ℝ → EucS[p]) : stateSolution A B t t₀ x₀ u =
      eucProp A t t₀ x₀ + ∫ τ in t₀..t, eucProp A t τ (eucApply (B τ) (u τ)) := by
  rw [stateSolution_def, ← toEuclideanCLM_apply_eq_eucApply, toEuclideanCLM_transitionMatrix hA]
  exact congrArg _ (integral_congr fun τ _ ↦ by
    rw [eucApply_mul, ← toEuclideanCLM_apply_eq_eucApply, toEuclideanCLM_transitionMatrix hA])
private theorem cont_toEucCLM : Continuous (fun s ↦ Euc[A s]) :=
  (Matrix.continuous_toEuclideanCLM (ι := n) (𝕜 := ℝ)).comp hA
theorem hasDerivAt_stateSolution {B : ℝ → Mat[n,p]} (hB : Continuous B) {u : ℝ → EucS[p]}
    (hu : Continuous u) (t₀ : ℝ) (x₀ : EucS[n]) (t : ℝ) :
    HasDerivAt (fun τ ↦ stateSolution A B τ t₀ x₀ u)
      (eucApply (A t) (stateSolution A B t t₀ x₀ u) + eucApply (B t) (u t)) t := by
  have hf : Continuous (fun s ↦ eucApply (B s) (u s)) := continuous_eucApply.comp (hB.prodMk hu)
  have hd := hasDerivAt_linearPropagator_apply_add_integral (cont_toEucCLM hA) hf t₀ x₀ t
  rw [funext fun τ ↦ stateSolution_eq_eucProp hA B τ t₀ x₀ u]; convert hd using 1
  rw [stateSolution_eq_eucProp hA B t t₀ x₀ u, ← toEuclideanCLM_apply_eq_eucApply]
theorem eq_stateSolution_of_hasDerivAt {B : ℝ → Mat[n,p]} (hB : Continuous B) {u : ℝ → EucS[p]}
    (hu : Continuous u) {x : ℝ → EucS[n]} {t₀ : ℝ} {x₀ : EucS[n]} (hx₀ : x t₀ = x₀)
    (hx : ∀ t, HasDerivAt x (eucApply (A t) (x t) + eucApply (B t) (u t)) t) (t : ℝ) :
    x t = stateSolution A B t t₀ x₀ u := by
  have hf : Continuous (fun s ↦ eucApply (B s) (u s)) := continuous_eucApply.comp (hB.prodMk hu)
  rw [stateSolution_eq_eucProp hA B t t₀ x₀ u]
  exact eq_linearPropagator_apply_add_integral (cont_toEucCLM hA) hf hx₀
    (fun s ↦ by simpa only [toEuclideanCLM_apply_eq_eucApply] using hx s) t
end TransitionAndSolution
section AdjointAndDualDefs
variable {m n : Type*} (A : ℝ → Mat[m,n]) (t : ℝ)
/-- Adjoint matrix path $A^a(t) = -A(t)^T$. -/
@[nolint defsWithUnderscore]
def adjointMatrix : Mat[n,m] := -(A t)ᵀ
theorem adjointMatrix_def : adjointMatrix A = fun s ↦ -(A s)ᵀ := by rfl
@[simp] theorem adjointMatrix_apply : adjointMatrix A t = -(A t)ᵀ := by rfl
@[simp] theorem adjointMatrix_adjointMatrix : adjointMatrix (adjointMatrix A) = A := by
  ext; simp [adjointMatrix]
theorem continuous_adjointMatrix {A : ℝ → Mat[m,n]} (hA : Continuous A) :
    Continuous (adjointMatrix A) := by rw [adjointMatrix_def]; fun_prop
/-- Dual (time-reversed transposed) matrix path $A^d(t) = A(-t)^T$. -/
@[nolint defsWithUnderscore]
def dualMatrix : Mat[n,m] := (A (-t))ᵀ
theorem dualMatrix_def : dualMatrix A = fun s ↦ (A (-s))ᵀ := by rfl
@[simp] theorem dualMatrix_apply : dualMatrix A t = (A (-t))ᵀ := by rfl
@[simp] theorem dualMatrix_dualMatrix : dualMatrix (dualMatrix A) = A := by ext; simp [dualMatrix]
theorem continuous_dualMatrix {A : ℝ → Mat[m,n]} (hA : Continuous A) : Continuous (dualMatrix A) :=
  by rw [dualMatrix_def]; fun_prop
end AdjointAndDualDefs
local notation "gW[" A "," B "," c "," s "]" => Φ[A,c,s] * (B) (s) * ((B) (s))ᵀ * Φ[A,c,s]ᵀ
local notation "gM[" A "," C "," c "," s "]" => Φ[A,s,c]ᵀ * ((C) (s))ᵀ * (C) (s) * Φ[A,s,c]
section GramianDefs
variable {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
variable (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (C : ℝ → Mat[m,n]) (a b : ℝ)
/-- Controllability Gramian $W(a, b) = \int_a^b \Phi_A(a, s)B(s)B(s)^T\Phi_A(a, s)^T\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def controllabilityGramianW : Mat[n,n] := ∫ s in a..b, gW[A,B,a,s]
/-- Controllability Gramian $K(a, b) = \int_a^b \Phi_A(b, s)B(s)B(s)^T\Phi_A(b, s)^T\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def controllabilityGramianK : Mat[n,n] := ∫ s in a..b, gW[A,B,b,s]
/-- Observability Gramian $M(a, b) = \int_a^b \Phi_A(s, a)^TC(s)^TC(s)\Phi_A(s, a)\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def observabilityGramianM : Mat[n,n] := ∫ s in a..b, gM[A,C,a,s]
/-- Observability Gramian $N(a, b) = \int_a^b \Phi_A(s, b)^TC(s)^TC(s)\Phi_A(s, b)\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def observabilityGramianN : Mat[n,n] := ∫ s in a..b, gM[A,C,b,s]
end GramianDefs
local notation "W[" A "," B "," a "," b "]" => controllabilityGramianW A B a b
local notation "K[" A "," B "," a "," b "]" => controllabilityGramianK A B a b
local notation "M[" A "," C "," a "," b "]" => observabilityGramianM A C a b
local notation "N[" A "," C "," a "," b "]" => observabilityGramianN A C a b
local notation "sol[" A "," B "," t "," t₀ "," x "," u "]" => stateSolution A B t t₀ x u
section GramianCore
variable {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
private noncomputable def transposeCLM : Mat[n,n] →L[ℝ] Mat[n,n] :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
private noncomputable def conjMatrixCLM (P : Mat[n,n]) : Mat[n,n] →L[ℝ] Mat[n,n] :=
  LinearMap.toContinuousLinearMap ⟨⟨fun X ↦ P * X * Pᵀ, fun X Y ↦ by
    rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ ↦ by simp⟩
private noncomputable def quadFormCLM (v : EucS[n]) : Mat[n,n] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun X ↦ ⟪v, Euc[X] v⟫, fun _ _ ↦ by
    simp [map_add, inner_add_right]⟩, fun _ _ ↦ by simp [map_smul, inner_smul_right]⟩
omit [DecidableEq n] in
private theorem nonneg_conj {M : Mat[n,n]} (hM : 0 ≤ M) (P : Mat[n,n]) : 0 ≤ P * M * Pᵀ := by
  rw [Matrix.nonneg_iff_posSemidef]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp hM).mul_mul_conjTranspose_same P
section GramianBasicAPI
variable (A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (C : ℝ → Mat[m,n]) (a b : ℝ)
theorem controllabilityGramianW_def : W[A,B,a,b] = ∫ s in a..b, gW[A,B,a,s] := by rfl
theorem controllabilityGramianK_def : K[A,B,a,b] = ∫ s in a..b, gW[A,B,b,s] := by rfl
theorem observabilityGramianM_def : M[A,C,a,b] = ∫ s in a..b, gM[A,C,a,s] := by rfl
theorem observabilityGramianN_def : N[A,C,a,b] = ∫ s in a..b, gM[A,C,b,s] := by rfl
@[simp] theorem controllabilityGramianW_self : W[A,B,a,a] = 0 := by simp [controllabilityGramianW]
@[simp] theorem controllabilityGramianK_self : K[A,B,a,a] = 0 := by simp [controllabilityGramianK]
@[simp] theorem observabilityGramianM_self : M[A,C,a,a] = 0 := by simp [observabilityGramianM]
@[simp] theorem observabilityGramianN_self : N[A,C,a,a] = 0 := by simp [observabilityGramianN]
end GramianBasicAPI
variable {A : ℝ → Mat[n,n]} (hA : Continuous A)
include hA
theorem transitionMatrix_adjointMatrix (t τ : ℝ) : Φ[adjointMatrix A,t,τ] = Φ[A,τ,t]ᵀ := by
  let T := transposeCLM (n := n)
  have hd : ∀ s, HasDerivAt (fun r ↦ T Φ[A,τ,r]) (adjointMatrix A s * T Φ[A,τ,s]) s := fun s ↦
    (T.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transitionMatrix_right hA τ s)).congr_deriv
      (by simp [T, transposeCLM, adjointMatrix, Matrix.transpose_neg, Matrix.transpose_mul])
  have heq := eq_transitionMatrix_mul (continuous_adjointMatrix hA) hd t τ
  have h0 : T Φ[A,τ,τ] = 1 := by simp [T, transposeCLM, transitionMatrix_self hA]
  rw [h0, mul_one] at heq; exact heq.symm
theorem transitionMatrix_dualMatrix (t τ : ℝ) : Φ[dualMatrix A,t,τ] = Φ[A,-τ,-t]ᵀ := by
  let T := transposeCLM (n := n)
  have hd : ∀ s, HasDerivAt (fun r ↦ T Φ[A,-τ,-r]) (dualMatrix A s * T Φ[A,-τ,-s]) s := fun s ↦
    (T.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_transitionMatrix_right hA (-τ) (-s)).scomp s
      (hasDerivAt_id s).neg)).congr_deriv
      (by simp [T, transposeCLM, dualMatrix, Matrix.transpose_mul])
  have heq := eq_transitionMatrix_mul (continuous_dualMatrix hA) hd t τ
  have h0 : T Φ[A,-τ,-τ] = 1 := by simp [T, transposeCLM, transitionMatrix_self hA]
  rw [h0, mul_one] at heq; exact heq.symm
theorem observabilityGramianM_eq_adjoint_W (C : ℝ → Mat[m,n]) (a b : ℝ) :
    M[A,C,a,b] = W[adjointMatrix A,adjointMatrix C,a,b] := integral_congr fun s _ ↦ by
  rw [transitionMatrix_adjointMatrix hA a s]; simp [adjointMatrix, Matrix.mul_assoc]
theorem observabilityGramianM_eq_dual_K (C : ℝ → Mat[m,n]) (t σ : ℝ) :
    M[A,C,t,t+σ] = K[dualMatrix A,dualMatrix C,-t-σ,-t] := by
  rw [show -t - σ = -(t + σ) by ring, observabilityGramianM_def, controllabilityGramianK_def,
    ← integral_comp_neg]; exact integral_congr fun s _ ↦ by
      rw [transitionMatrix_dualMatrix hA (-t) (-s)]; simp [dualMatrix, Matrix.mul_assoc]
theorem observabilityGramianN_eq_adjoint_K (C : ℝ → Mat[m,n]) (a b : ℝ) :
    N[A,C,a,b] = K[adjointMatrix A,adjointMatrix C,a,b] := integral_congr fun s _ ↦ by
  rw [transitionMatrix_adjointMatrix hA b s]; simp [adjointMatrix, Matrix.mul_assoc]
theorem observabilityGramianN_eq_dual_W (C : ℝ → Mat[m,n]) (t σ : ℝ) :
    N[A,C,t,t+σ] = W[dualMatrix A,dualMatrix C,-t-σ,-t] := by
  rw [show -t - σ = -(t + σ) by ring, observabilityGramianN_def, controllabilityGramianW_def,
    ← integral_comp_neg]; exact integral_congr fun s _ ↦ by
      rw [transitionMatrix_dualMatrix hA (-(t + σ)) (-s)]; simp [dualMatrix, Matrix.mul_assoc]
private theorem gramianW_int {B : ℝ → Mat[n,p]} (hB : Continuous B) (c a b : ℝ) :
    IntervalIntegrable (fun s ↦ gW[A,B,c,s]) volume a b := by
  have hΦ : Continuous (fun s ↦ Φ[A,c,s]) :=
    (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  exact (by fun_prop : Continuous _).intervalIntegrable a b
section GramianWK
variable {B : ℝ → Mat[n,p]} (hB : Continuous B)
include hB
theorem mul_controllabilityGramianW_mul_transpose (c a b : ℝ) :
    Φ[A,c,a] * W[A,B,a,b] * Φ[A,c,a]ᵀ = ∫ s in a..b, gW[A,B,c,s] := by
  refine ((conjMatrixCLM Φ[A,c,a]).intervalIntegral_comp_comm (gramianW_int hA hB a a b)).symm.trans
    (integral_congr fun s _ ↦ ?_)
  dsimp [conjMatrixCLM]; have hc := transitionMatrix_mul_transitionMatrix hA c a s
  have ht : Φ[A,a,s]ᵀ * Φ[A,c,a]ᵀ = Φ[A,c,s]ᵀ := by rw [← Matrix.transpose_mul, hc]
  calc Φ[A,c,a] * gW[A,B,a,s] * Φ[A,c,a]ᵀ
      = (Φ[A,c,a] * Φ[A,a,s]) * B s * (B s)ᵀ * (Φ[A,a,s]ᵀ * Φ[A,c,a]ᵀ) := by simp [Matrix.mul_assoc]
    _ = gW[A,B,c,s] := by rw [hc, ht]
theorem controllabilityGramianK_eq_mul_W (a b : ℝ) :
    K[A,B,a,b] = Φ[A,b,a] * W[A,B,a,b] * Φ[A,b,a]ᵀ :=
  (mul_controllabilityGramianW_mul_transpose hA hB b a b).symm
theorem controllabilityGramianW_eq_mul_K (a b : ℝ) :
    W[A,B,a,b] = Φ[A,a,b] * K[A,B,a,b] * Φ[A,a,b]ᵀ := by
  rw [controllabilityGramianK_eq_mul_W hA hB a b]; have hs := transitionMatrix_mul_swap hA a b
  have hsT : Φ[A,b,a]ᵀ * Φ[A,a,b]ᵀ = 1 := by rw [← Matrix.transpose_mul, hs, Matrix.transpose_one]
  calc W[A,B,a,b] = (Φ[A,a,b] * Φ[A,b,a]) * W[A,B,a,b] * (Φ[A,b,a]ᵀ * Φ[A,a,b]ᵀ) := by
        rw [hs, hsT]; simp
    _ = Φ[A,a,b] * (Φ[A,b,a] * W[A,B,a,b] * Φ[A,b,a]ᵀ) * Φ[A,a,b]ᵀ := by simp [Matrix.mul_assoc]
theorem inner_controllabilityGramianW (a b : ℝ) (v : EucS[n]) :
    ⟪v, Euc[W[A,B,a,b]] v⟫ = ∫ s in a..b, ‖eucApply ((B s)ᵀ * Φ[A,a,s]ᵀ) v‖ ^ 2 :=
  ((quadFormCLM v).intervalIntegral_comp_comm (gramianW_int hA hB a a b)).symm.trans <|
    integral_congr fun s _ ↦ by
      dsimp [quadFormCLM]; rw [norm_eucApply_sq_eq_dotProduct, Matrix.inner_toEuclideanCLM]
      congr 2; simp [Matrix.transpose_mul, Matrix.mul_assoc]
theorem inner_controllabilityGramianK (a b : ℝ) (v : EucS[n]) :
    ⟪v, Euc[K[A,B,a,b]] v⟫ = ∫ s in a..b, ‖eucApply ((B s)ᵀ * Φ[A,b,s]ᵀ) v‖ ^ 2 :=
  ((quadFormCLM v).intervalIntegral_comp_comm (gramianW_int hA hB b a b)).symm.trans <|
    integral_congr fun s _ ↦ by
      dsimp [quadFormCLM]; rw [norm_eucApply_sq_eq_dotProduct, Matrix.inner_toEuclideanCLM]
      congr 2; simp [Matrix.transpose_mul, Matrix.mul_assoc]
theorem isSymm_controllabilityGramianW (a b : ℝ) : W[A,B,a,b].IsSymm := by
  rw [Matrix.IsSymm, controllabilityGramianW_def]
  exact ((transposeCLM (n := n)).intervalIntegral_comp_comm (gramianW_int hA hB a a b)).symm.trans
    (integral_congr fun s _ ↦ by simp [transposeCLM, Matrix.transpose_mul, Matrix.mul_assoc])
theorem isSymm_controllabilityGramianK (a b : ℝ) : K[A,B,a,b].IsSymm := by
  rw [Matrix.IsSymm, controllabilityGramianK_eq_mul_W hA hB a b]
  simp [Matrix.transpose_mul, (isSymm_controllabilityGramianW hA hB a b).eq, Matrix.mul_assoc]
theorem posSemidef_controllabilityGramianW {a b : ℝ} (hab : a ≤ b) : 0 ≤ W[A,B,a,b] := by
  rw [← zero_smul ℝ Iₙ, smul_one_le_iff_forall_inner (isSymm_controllabilityGramianW hA hB a b) 0]
  intro x; rw [zero_mul, inner_controllabilityGramianW hA hB a b x]
  exact integral_nonneg hab fun s _ ↦ sq_nonneg _
local notation "psdW" => posSemidef_controllabilityGramianW
theorem posSemidef_controllabilityGramianK {a b : ℝ} (hab : a ≤ b) : 0 ≤ K[A,B,a,b] :=
  controllabilityGramianK_eq_mul_W hA hB a b ▸ nonneg_conj (psdW hA hB hab) _
theorem controllabilityGramianW_mono_right (a : ℝ) {b b' : ℝ} (hbb' : b ≤ b') :
    W[A,B,a,b] ≤ W[A,B,a,b'] := by
  have hadj : W[A,B,a,b'] = W[A,B,a,b] + Φ[A,a,b] * W[A,B,b,b'] * Φ[A,a,b]ᵀ := by
    rw [mul_controllabilityGramianW_mul_transpose hA hB a b b', controllabilityGramianW_def,
      controllabilityGramianW_def,
      integral_add_adjacent_intervals (gramianW_int hA hB a a b) (gramianW_int hA hB a b b')]
  rw [Matrix.le_iff, hadj, add_sub_cancel_left]
  exact Matrix.nonneg_iff_posSemidef.mp (nonneg_conj (psdW hA hB hbb') _)
theorem controllabilityGramianK_mono_left {a' a : ℝ} (haa' : a' ≤ a) (b : ℝ) :
    K[A,B,a,b] ≤ K[A,B,a',b] := by
  have hadj : K[A,B,a',b] = Φ[A,b,a'] * W[A,B,a',a] * Φ[A,b,a']ᵀ + K[A,B,a,b] := by
    rw [mul_controllabilityGramianW_mul_transpose hA hB b a' a, controllabilityGramianK_def,
      controllabilityGramianK_def,
      integral_add_adjacent_intervals (gramianW_int hA hB b a' a) (gramianW_int hA hB b a b)]
  rw [Matrix.le_iff, hadj, add_sub_cancel_right]
  exact Matrix.nonneg_iff_posSemidef.mp (nonneg_conj (psdW hA hB haa') _)
end GramianWK
local notation "cAdj" => continuous_adjointMatrix
local notation "eqMW" => observabilityGramianM_eq_adjoint_W
local notation "eqNK" => observabilityGramianN_eq_adjoint_K
variable {C : ℝ → Mat[m,n]} (hC : Continuous C)
include hC
theorem transpose_mul_observabilityGramianM_mul (c a b : ℝ) :
    Φ[A,a,c]ᵀ * M[A,C,a,b] * Φ[A,a,c] = ∫ s in a..b, gM[A,C,c,s] := by
  rw [eqMW hA C a b, ← transitionMatrix_adjointMatrix hA c a, ← Matrix.transpose_transpose Φ[A,a,c],
    ← transitionMatrix_adjointMatrix hA c a,
    mul_controllabilityGramianW_mul_transpose (cAdj hA) (cAdj hC) c a b]
  exact integral_congr fun s _ ↦ by
    rw [transitionMatrix_adjointMatrix hA c s]; simp [adjointMatrix, Matrix.mul_assoc]
theorem observabilityGramianN_eq_mul_M (a b : ℝ) : N[A,C,a,b] = Φ[A,a,b]ᵀ * M[A,C,a,b] * Φ[A,a,b] :=
  (transpose_mul_observabilityGramianM_mul hA hC b a b).symm
theorem observabilityGramianM_eq_mul_N (a b : ℝ) : M[A,C,a,b] = Φ[A,b,a]ᵀ * N[A,C,a,b] * Φ[A,b,a] :=
  by rw [eqMW hA C a b, eqNK hA C a b, controllabilityGramianW_eq_mul_K (cAdj hA) (cAdj hC) a b,
       transitionMatrix_adjointMatrix hA a b, Matrix.transpose_transpose]
theorem inner_observabilityGramianM (a b : ℝ) (v : EucS[n]) :
    ⟪v, Euc[M[A,C,a,b]] v⟫ = ∫ s in a..b, ‖eucApply (C s * Φ[A,s,a]) v‖ ^ 2 := by
  rw [eqMW hA C a b, inner_controllabilityGramianW (cAdj hA) (cAdj hC) a b v]
  exact integral_congr fun s _ ↦ by
    rw [transitionMatrix_adjointMatrix hA a s]; simp [adjointMatrix, norm_neg]
theorem inner_observabilityGramianN (a b : ℝ) (v : EucS[n]) :
    ⟪v, Euc[N[A,C,a,b]] v⟫ = ∫ s in a..b, ‖eucApply (C s * Φ[A,s,b]) v‖ ^ 2 := by
  rw [eqNK hA C a b, inner_controllabilityGramianK (cAdj hA) (cAdj hC) a b v]
  exact integral_congr fun s _ ↦ by
    rw [transitionMatrix_adjointMatrix hA b s]; simp [adjointMatrix, norm_neg]
theorem isSymm_observabilityGramianM (a b : ℝ) : M[A,C,a,b].IsSymm :=
  eqMW hA C a b ▸ isSymm_controllabilityGramianW (cAdj hA) (cAdj hC) a b
theorem isSymm_observabilityGramianN (a b : ℝ) : N[A,C,a,b].IsSymm :=
  eqNK hA C a b ▸ isSymm_controllabilityGramianK (cAdj hA) (cAdj hC) a b
theorem posSemidef_observabilityGramianM {a b : ℝ} (hab : a ≤ b) : 0 ≤ M[A,C,a,b] :=
  eqMW hA C a b ▸ posSemidef_controllabilityGramianW (cAdj hA) (cAdj hC) hab
theorem posSemidef_observabilityGramianN {a b : ℝ} (hab : a ≤ b) : 0 ≤ N[A,C,a,b] :=
  eqNK hA C a b ▸ posSemidef_controllabilityGramianK (cAdj hA) (cAdj hC) hab
theorem observabilityGramianM_mono_right (a : ℝ) {b b' : ℝ} (hbb' : b ≤ b') :
    M[A,C,a,b] ≤ M[A,C,a,b'] := by
  simpa only [eqMW hA C] using controllabilityGramianW_mono_right (cAdj hA) (cAdj hC) a hbb'
theorem observabilityGramianN_mono_left {a' a : ℝ} (haa' : a' ≤ a) (b : ℝ) :
    N[A,C,a,b] ≤ N[A,C,a',b] := by
  simpa only [eqNK hA C] using controllabilityGramianK_mono_left (cAdj hA) (cAdj hC) haa' b
end GramianCore
section SystemProperties
section ClassB
variable (f : R2R)
/-- Class $\mathcal{B}$ condition: $f$ is bounded on every compact interval $[0, R]$. -/
@[nolint defsWithUnderscore]
def MapsBoundedToBounded : Prop := ∀ R ≥ 0, ∃ M : ℝ, ∀ r ∈ Icc 0 R, |f r| ≤ M
local notation "MBB" => MapsBoundedToBounded
theorem mapsBoundedToBounded_def : MBB f = ∀ R ≥ 0, ∃ M, ∀ r ∈ Icc 0 R, |f r| ≤ M := by rfl
@[simp] theorem mapsBoundedToBounded_iff : MBB f ↔ ∀ R ≥ 0, ∃ M, ∀ r ∈ Icc 0 R, |f r| ≤ M := by rfl
/-- Strict positivity on $[0, +\infty)$: $f(r) > 0$ for every $r \ge 0$. -/
@[nolint defsWithUnderscore]
abbrev IsPosOnNonneg : Prop := ∀ r ≥ 0, 0 < f r
theorem isPosOnNonneg_def : IsPosOnNonneg f = ∀ r ≥ 0, 0 < f r := by rfl
theorem isPosOnNonneg_iff : IsPosOnNonneg f ↔ ∀ r ≥ 0, 0 < f r := by rfl
end ClassB
local notation "MBB" => MapsBoundedToBounded
local notation "PNN" => IsPosOnNonneg
variable {n p m : Type*} [Fintype n] [DecidableEq n]
variable (V A : ℝ → Mat[n,n]) (B : ℝ → Mat[n,p]) (C : ℝ → Mat[m,n])
variable (L : ℝ → Mat[n,m]) (F : ℝ → Mat[p,n]) (t s₀ σ d₀ k₀ a η M β δ : ℝ) (x : EucS[n])
section WithFintypeP
variable [Fintype p]
/-- Controllability of a single initial state $x$ at initial time $t$. -/
@[nolint defsWithUnderscore]
def IsStateControllableAt : Prop := ∃ s > t, ∃ u, ContinuousOn u (Icc t s) ∧ sol[A,B,s,t,x,u] = 0
local notation "P_SCA" => IsStateControllableAt
theorem isStateControllableAt_def :
    P_SCA A B t x = (∃ s > t, ∃ u, ContinuousOn u (Icc t s) ∧ sol[A,B,s,t,x,u] = 0) := by rfl
@[simp] theorem isStateControllableAt_iff :
    P_SCA A B t x ↔ ∃ s > t, ∃ u, ContinuousOn u (Icc t s) ∧ sol[A,B,s,t,x,u] = 0 := by rfl
/-- Controllability of every state $x \in \mathbb{R}^n$ at initial time $t$. -/
@[nolint defsWithUnderscore]
def IsControllableAt : Prop := ∀ y, P_SCA A B t y
theorem isControllableAt_def : IsControllableAt A B t = ∀ y, P_SCA A B t y := by rfl
@[simp] theorem isControllableAt_iff : IsControllableAt A B t ↔ ∀ y, P_SCA A B t y := by rfl
/-- Complete controllability (CC) on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsCompletelyControllable : Prop := ∀ r : ℝ, IsControllableAt A B r
theorem isCompletelyControllable_def :
    IsCompletelyControllable A B = ∀ r, IsControllableAt A B r := by rfl
@[simp] theorem isCompletelyControllable_iff :
    IsCompletelyControllable A B ↔ ∀ r, IsControllableAt A B r := by rfl
/-- Uniform two-sided scalar Loewner bounds on $W(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasUCCBoundW : Prop := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,W[A,B,r,r+σ],d]
theorem hasUCCBoundW_def :
    HasUCCBoundW A B σ = (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,W[A,B,r,r+σ],d]) := by rfl
@[simp] theorem hasUCCBoundW_iff :
    HasUCCBoundW A B σ ↔ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,W[A,B,r,r+σ],d] := by rfl
/-- Uniform two-sided scalar Loewner bounds on $K(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasUCCBoundK : Prop := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,K[A,B,r,r+σ],d]
theorem hasUCCBoundK_def :
    HasUCCBoundK A B σ = (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,K[A,B,r,r+σ],d]) := by rfl
@[simp] theorem hasUCCBoundK_iff :
    HasUCCBoundK A B σ ↔ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,K[A,B,r,r+σ],d] := by rfl
/-- Uniform complete controllability (UCC) on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsUCC : Prop := ∃ s > 0, HasUCCBoundW A B s ∧ HasUCCBoundK A B s
theorem isUCC_def : IsUCC A B = (∃ s > 0, HasUCCBoundW A B s ∧ HasUCCBoundK A B s) := by rfl
@[simp] theorem isUCC_iff : IsUCC A B ↔ ∃ s > 0, HasUCCBoundW A B s ∧ HasUCCBoundK A B s := by rfl
/-- Non-uniform two-sided Loewner bounds on $W(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasNUCCBoundW : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, PNN f ∧ PNN g ∧
  ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,W[A,B,r,r+s],d,g]
theorem hasNUCCBoundW_def : HasNUCCBoundW A B = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,W[A,B,r,r+s],d,g]) := by rfl
@[simp] theorem hasNUCCBoundW_iff : HasNUCCBoundW A B ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,W[A,B,r,r+s],d,g] := by rfl
/-- Non-uniform two-sided Loewner bounds on $K(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasNUCCBoundK : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, PNN f ∧ PNN g ∧
  ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,K[A,B,r,r+s],d,g]
theorem hasNUCCBoundK_def : HasNUCCBoundK A B = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,K[A,B,r,r+s],d,g]) := by rfl
@[simp] theorem hasNUCCBoundK_iff : HasNUCCBoundK A B ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,r,s,K[A,B,r,r+s],d,g] := by rfl
/-- Non-uniform complete controllability (NUCC) on $\mathbb{R}$ with shared $\sigma_0(t)$. -/
@[nolint defsWithUnderscore]
def IsNUCC : Prop := ∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧ ∃ f g u v : R2R,
  PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,r,s,W[A,B,r,r+s],d,u] ∧ LE[e,g,r,s,K[A,B,r,r+s],k,v]
theorem isNUCC_def : IsNUCC A B = (∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧ ∃ f g u v : R2R,
  PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,r,s,W[A,B,r,r+s],d,u] ∧ LE[e,g,r,s,K[A,B,r,r+s],k,v]) := by rfl
@[simp] theorem isNUCC_iff : IsNUCC A B ↔ ∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧
  ∃ f g u v : R2R, PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,r,s,W[A,B,r,r+s],d,u] ∧ LE[e,g,r,s,K[A,B,r,r+s],k,v] := by rfl
theorem isNUCC_iff_hasNUCCBoundW_and_hasNUCCBoundK :
    IsNUCC A B ↔ HasNUCCBoundW A B ∧ HasNUCCBoundK A B :=
  ⟨fun ⟨c, d, e, k, p, q, p', q', f, g, u, v, a, b, a', b', h⟩ ↦
    ⟨⟨c, d, p, q, f, u, a, a', fun r ↦ let ⟨s, w, m⟩ := h r; ⟨s, w, fun z hz ↦ (m z hz).1⟩⟩,
     ⟨e, k, p', q', g, v, b, b', fun r ↦ let ⟨s, w, m⟩ := h r; ⟨s, w, fun z hz ↦ (m z hz).2⟩⟩⟩,
   fun ⟨⟨c, d, p, q, f, u, a, a', hW⟩, ⟨e, k, p', q', g, v, b, b', hK⟩⟩ ↦
    ⟨c, d, e, k, p, q, p', q', f, g, u, v, a, b, a', b', fun r ↦
      let ⟨s₁, h₁, t₁⟩ := hW r; let ⟨s₂, _, t₂⟩ := hK r
      ⟨max s₁ s₂, lt_max_of_lt_left h₁, fun z hz ↦
        ⟨t₁ z ((le_max_left _ _).trans hz), t₂ z ((le_max_right _ _).trans hz)⟩⟩⟩⟩
/-- Uniform-horizon non-uniform Loewner bounds on $W(t, t + \sigma)$ ($\sigma \ge \bar{\sigma}$). -/
@[nolint defsWithUnderscore]
def HasBoundedNUCCBoundW : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,W[A,B,r,r+s],d,g]
theorem hasBoundedNUCCBoundW_def : HasBoundedNUCCBoundW A B d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,W[A,B,r,r+s],d,g]) := by rfl
@[simp] theorem hasBoundedNUCCBoundW_iff : HasBoundedNUCCBoundW A B d₀ ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,W[A,B,r,r+s],d,g] := by rfl
/-- Uniform-horizon non-uniform Loewner bounds on $K(t, t + \sigma)$ ($\sigma \ge \bar{\sigma}$). -/
@[nolint defsWithUnderscore]
def HasBoundedNUCCBoundK : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,K[A,B,r,r+s],d,g]
theorem hasBoundedNUCCBoundK_def : HasBoundedNUCCBoundK A B d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,K[A,B,r,r+s],d,g]) := by rfl
@[simp] theorem hasBoundedNUCCBoundK_iff : HasBoundedNUCCBoundK A B d₀ ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,r,s,K[A,B,r,r+s],d,g] := by rfl
/-- Observability of a single initial state $x$ on $[t, s_0]$ from input-output data. -/
@[nolint defsWithUnderscore]
def IsStateObservableOn : Prop := ∀ u, ContinuousOn u (Icc t s₀) → ∀ y,
  (∀ r ∈ Icc t s₀, eucApply (C r) sol[A,B,r,t,y,u] = eucApply (C r) sol[A,B,r,t,x,u]) → y = x
local notation "P_SO" => IsStateObservableOn
theorem isStateObservableOn_def : P_SO A B C t s₀ x = (∀ u, ContinuousOn u (Icc t s₀) → ∀ y,
  (∀ r ∈ Icc t s₀, eucApply (C r) sol[A,B,r,t,y,u] = eucApply (C r) sol[A,B,r,t,x,u]) →
    y = x) := by rfl
@[simp] theorem isStateObservableOn_iff : P_SO A B C t s₀ x ↔ ∀ u, ContinuousOn u (Icc t s₀) →
  ∀ y, (∀ r ∈ Icc t s₀, eucApply (C r) sol[A,B,r,t,y,u] = eucApply (C r) sol[A,B,r,t,x,u]) →
    y = x := by rfl
/-- Observability of the control system on $[t, s_0]$. -/
@[nolint defsWithUnderscore]
def IsObservableOn : Prop := ∀ y, P_SO A B C t s₀ y
theorem isObservableOn_def : IsObservableOn A B C t s₀ = ∀ y, P_SO A B C t s₀ y := by rfl
@[simp] theorem isObservableOn_iff : IsObservableOn A B C t s₀ ↔ ∀ y, P_SO A B C t s₀ y := by rfl
theorem isObservableOn_iff_forall_Icc_eq_zero : IsObservableOn A B C t s₀ ↔
    ∀ v : EucS[n], (∀ r ∈ Icc t s₀, eucApply (C r * Φ[A,r,t]) v = 0) → v = 0 := by
  refine ⟨fun h v hv ↦ h 0 0 continuousOn_const v fun r hr ↦ ?_, fun h y u _ z hout ↦ ?_⟩
  · simpa [stateSolution_zero_input, eucApply_mul] using hv r hr
  · exact sub_eq_zero.mp <| h (z - y) fun r hr ↦ by
      rw [eucApply_mul, ← stateSolution_sub_stateSolution A B r t z y u, eucApply_sub_right,
        hout r hr, sub_self]
/-- Complete observability (CO) in Kalman's sense. -/
@[nolint defsWithUnderscore]
def IsCompletelyObservable : Prop := ∀ r : ℝ, ∃ s > r, IsObservableOn A B C r s
theorem isCompletelyObservable_def :
    IsCompletelyObservable A B C = ∀ r, ∃ s > r, IsObservableOn A B C r s := by rfl
@[simp] theorem isCompletelyObservable_iff :
    IsCompletelyObservable A B C ↔ ∀ r, ∃ s > r, IsObservableOn A B C r s := by rfl
/-- Total observability on every nondegenerate compact interval $[t_0, t_f]$ ($t_0 < t_f$). -/
@[nolint defsWithUnderscore]
def IsTotallyObservable : Prop := ∀ r s : ℝ, r < s → IsObservableOn A B C r s
theorem isTotallyObservable_def :
    IsTotallyObservable A B C = ∀ r s, r < s → IsObservableOn A B C r s := by rfl
@[simp] theorem isTotallyObservable_iff :
    IsTotallyObservable A B C ↔ ∀ r s, r < s → IsObservableOn A B C r s := by rfl
end WithFintypeP
section WithFintypeM
variable [Fintype m]
/-- Uniform two-sided scalar Loewner bounds on $M(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasUCOBoundM : Prop := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,M[A,C,r,r+σ],d]
theorem hasUCOBoundM_def :
    HasUCOBoundM A C σ = (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,M[A,C,r,r+σ],d]) := by rfl
@[simp] theorem hasUCOBoundM_iff :
    HasUCOBoundM A C σ ↔ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,M[A,C,r,r+σ],d] := by rfl
/-- Uniform two-sided scalar Loewner bounds on $N(t, t + \sigma)$. -/
@[nolint defsWithUnderscore]
def HasUCOBoundN : Prop := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,N[A,C,r,r+σ],d]
theorem hasUCOBoundN_def :
    HasUCOBoundN A C σ = (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,N[A,C,r,r+σ],d]) := by rfl
@[simp] theorem hasUCOBoundN_iff :
    HasUCOBoundN A C σ ↔ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ r, Loew[c,N[A,C,r,r+σ],d] := by rfl
/-- Uniform complete observability (UCO) on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsUCO : Prop := ∃ s > 0, HasUCOBoundM A C s ∧ HasUCOBoundN A C s
theorem isUCO_def : IsUCO A C = (∃ s > 0, HasUCOBoundM A C s ∧ HasUCOBoundN A C s) := by rfl
@[simp] theorem isUCO_iff : IsUCO A C ↔ ∃ s > 0, HasUCOBoundM A C s ∧ HasUCOBoundN A C s := by rfl
/-- Non-uniform two-sided Loewner bounds on $M(t, t + \sigma)$ on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def HasNUCOBoundM : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, PNN f ∧ PNN g ∧
  ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,M[A,C,r,r+s],d,g]
theorem hasNUCOBoundM_def : HasNUCOBoundM A C = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,M[A,C,r,r+s],d,g]) := by rfl
@[simp] theorem hasNUCOBoundM_iff : HasNUCOBoundM A C ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,M[A,C,r,r+s],d,g] := by rfl
/-- Non-uniform two-sided Loewner bounds on $N(t, t + \sigma)$ on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def HasNUCOBoundN : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R, PNN f ∧ PNN g ∧
  ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,N[A,C,r,r+s],d,g]
theorem hasNUCOBoundN_def : HasNUCOBoundN A C = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,N[A,C,r,r+s],d,g]) := by rfl
@[simp] theorem hasNUCOBoundN_iff : HasNUCOBoundN A C ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∃ q > 0, ∀ s ≥ q, LE[c,f,|r|,s,N[A,C,r,r+s],d,g] := by rfl
/-- Non-uniform complete observability (NUCO) on $\mathbb{R}$ with shared $\sigma_0(t)$. -/
@[nolint defsWithUnderscore]
def IsNUCO : Prop := ∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧ ∃ f g u v : R2R,
  PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,|r|,s,M[A,C,r,r+s],d,u] ∧ LE[e,g,|r|,s,N[A,C,r,r+s],k,v]
theorem isNUCO_def : IsNUCO A C = (∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧ ∃ f g u v : R2R,
  PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,|r|,s,M[A,C,r,r+s],d,u] ∧ LE[e,g,|r|,s,N[A,C,r,r+s],k,v]) := by rfl
@[simp] theorem isNUCO_iff : IsNUCO A C ↔ ∃ c d e k : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ k ∧
  ∃ f g u v : R2R, PNN f ∧ PNN g ∧ PNN u ∧ PNN v ∧ ∀ r, ∃ q > 0, ∀ s ≥ q,
    LE[c,f,|r|,s,M[A,C,r,r+s],d,u] ∧ LE[e,g,|r|,s,N[A,C,r,r+s],k,v] := by rfl
theorem isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN :
    IsNUCO A C ↔ HasNUCOBoundM A C ∧ HasNUCOBoundN A C :=
  ⟨fun ⟨c, d, e, k, p, q, p', q', f, g, u, v, a, b, a', b', h⟩ ↦
    ⟨⟨c, d, p, q, f, u, a, a', fun r ↦ let ⟨s, w, m⟩ := h r; ⟨s, w, fun z hz ↦ (m z hz).1⟩⟩,
     ⟨e, k, p', q', g, v, b, b', fun r ↦ let ⟨s, w, m⟩ := h r; ⟨s, w, fun z hz ↦ (m z hz).2⟩⟩⟩,
   fun ⟨⟨c, d, p, q, f, u, a, a', hM⟩, ⟨e, k, p', q', g, v, b, b', hN⟩⟩ ↦
    ⟨c, d, e, k, p, q, p', q', f, g, u, v, a, b, a', b', fun r ↦
      let ⟨s₁, h₁, t₁⟩ := hM r; let ⟨s₂, _, t₂⟩ := hN r
      ⟨max s₁ s₂, lt_max_of_lt_left h₁, fun z hz ↦
        ⟨t₁ z ((le_max_left _ _).trans hz), t₂ z ((le_max_right _ _).trans hz)⟩⟩⟩⟩
/-- Uniform-horizon non-uniform Loewner bounds on $M(t, t + \sigma)$ ($\sigma \ge \bar{\sigma}$). -/
@[nolint defsWithUnderscore]
def HasBoundedNUCOBoundM : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,M[A,C,r,r+s],d,g]
theorem hasBoundedNUCOBoundM_def : HasBoundedNUCOBoundM A C d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,M[A,C,r,r+s],d,g]) := by rfl
@[simp] theorem hasBoundedNUCOBoundM_iff : HasBoundedNUCOBoundM A C d₀ ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,M[A,C,r,r+s],d,g] := by rfl
/-- Uniform-horizon non-uniform Loewner bounds on $N(t, t + \sigma)$ ($\sigma \ge \bar{\sigma}$). -/
@[nolint defsWithUnderscore]
def HasBoundedNUCOBoundN : Prop := ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∃ f g : R2R,
  PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,N[A,C,r,r+s],d,g]
theorem hasBoundedNUCOBoundN_def : HasBoundedNUCOBoundN A C d₀ = (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,N[A,C,r,r+s],d,g]) := by rfl
@[simp] theorem hasBoundedNUCOBoundN_iff : HasBoundedNUCOBoundN A C d₀ ↔ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
  ∃ f g : R2R, PNN f ∧ PNN g ∧ ∀ r, ∀ s ≥ d₀, LE[c,f,|r|,s,N[A,C,r,r+s],d,g] := by rfl
end WithFintypeM
/-- Uniform Kalman condition $\|\Phi_A(t, s)\| \le \alpha(|t - s|)$ ($\alpha \in \mathcal{B}$). -/
@[nolint defsWithUnderscore]
def HasKalmanCondition : Prop := ∃ f : R2R, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ f |r-s|
theorem hasKalmanCondition_def : HasKalmanCondition A =
    (∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ f |r - s|) := by rfl
@[simp] theorem hasKalmanCondition_iff : HasKalmanCondition A ↔
    ∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ f |r - s| := by rfl
/-- Uniform bounded growth $\|\Phi_A(t, s)\| \le K e^{\beta |t - s|}$ ($K > 1$, $\beta > 0$). -/
@[nolint defsWithUnderscore]
def HasUniformBoundedGrowth : Prop :=
  ∃ K b : ℝ, 1 < K ∧ 0 < b ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ K * exp (b * |r - s|)
theorem hasUniformBoundedGrowth_def : HasUniformBoundedGrowth A =
    (∃ K b : ℝ, 1 < K ∧ 0 < b ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ K * exp (b * |r - s|)) := by rfl
@[simp] theorem hasUniformBoundedGrowth_iff : HasUniformBoundedGrowth A ↔
    ∃ K b : ℝ, 1 < K ∧ 0 < b ∧ ∀ r s, ‖Φ[A,r,s]‖ ≤ K * exp (b * |r - s|) := by rfl
/-- Non-uniform bounded growth on $\mathbb{R}$ with explicit parameters $(k_0, a, \eta)$. -/
@[nolint defsWithUnderscore]
def HasNonUniformBoundedGrowthWith : Prop :=
  0 < k₀ ∧ 0 < a ∧ 0 < η ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ E2[k₀,η,|τ|,a,|r-τ|]
local notation "P_BGW" => HasNonUniformBoundedGrowthWith
theorem hasNonUniformBoundedGrowthWith_def :
    P_BGW A k₀ a η = (0 < k₀ ∧ 0 < a ∧ 0 < η ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ E2[k₀,η,|τ|,a,|r-τ|]) := by rfl
@[simp] theorem hasNonUniformBoundedGrowthWith_iff :
    P_BGW A k₀ a η ↔ 0 < k₀ ∧ 0 < a ∧ 0 < η ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ E2[k₀,η,|τ|,a,|r-τ|] := by rfl
/-- Non-uniform bounded growth on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def HasNonUniformBoundedGrowth : Prop := ∃ k c e : ℝ, P_BGW A k c e
theorem hasNonUniformBoundedGrowth_def :
    HasNonUniformBoundedGrowth A = ∃ k c e, P_BGW A k c e := by rfl
@[simp] theorem hasNonUniformBoundedGrowth_iff :
    HasNonUniformBoundedGrowth A ↔ ∃ k c e, P_BGW A k c e := by rfl
/-- Literal non-uniform Kalman condition with bare exponent $\tau$. -/
@[nolint defsWithUnderscore]
def HasLiteralNonUniformKalman : Prop :=
  ∃ ν > 0, ∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * τ) * f |r - τ|
theorem hasLiteralNonUniformKalman_def : HasLiteralNonUniformKalman A =
  (∃ ν > 0, ∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * τ) * f |r - τ|) := by rfl
@[simp] theorem hasLiteralNonUniformKalman_iff : HasLiteralNonUniformKalman A ↔
  ∃ ν > 0, ∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * τ) * f |r - τ| := by rfl
/-- Two-sided non-uniform Kalman condition on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def HasNonUniformKalman : Prop :=
  ∃ ν > 0, ∃ f, (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * |τ|) * f |r - τ|
theorem hasNonUniformKalman_def : HasNonUniformKalman A = (∃ ν > 0, ∃ f,
  (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * |τ|) * f |r - τ|) := by rfl
@[simp] theorem hasNonUniformKalman_iff : HasNonUniformKalman A ↔ ∃ ν > 0, ∃ f,
  (∀ r ≥ 0, 0 < f r) ∧ MBB f ∧ ∀ r τ, ‖Φ[A,r,τ]‖ ≤ exp (ν * |τ|) * f |r - τ| := by rfl
/-- Non-uniform exponential stability (NUES) forward with constants $(M, \beta, \delta)$. -/
@[nolint defsWithUnderscore]
def IsNUESForwardWith : Prop := NUESC[M,β,0 ≤ δ,∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,-β,r-s]]
local notation "P_FW" => IsNUESForwardWith
theorem isNUESForwardWith_def :
    P_FW V M β δ = NUESC[M,β,0 ≤ δ,∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,-β,r-s]] := by rfl
@[simp] theorem isNUESForwardWith_iff :
    P_FW V M β δ ↔ NUESC[M,β,0 ≤ δ,∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,-β,r-s]] := by rfl
/-- Non-uniform exponential stability (NUES) forward on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsNUESForward : Prop := ∃ m₀ b d : ℝ, P_FW V m₀ b d
theorem isNUESForward_def : IsNUESForward V = ∃ m₀ b d : ℝ, P_FW V m₀ b d := by rfl
@[simp] theorem isNUESForward_iff : IsNUESForward V ↔ ∃ m₀ b d : ℝ, P_FW V m₀ b d := by rfl
/-- Non-uniform exponential stability (NUES) backward with strict $\delta > 0$. -/
@[nolint defsWithUnderscore]
def IsNUESBackwardWith : Prop := NUESC[M,β,0 < δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]]
local notation "P_BW" => IsNUESBackwardWith
theorem isNUESBackwardWith_def :
    P_BW V M β δ = NUESC[M,β,0 < δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]] := by rfl
@[simp] theorem isNUESBackwardWith_iff :
    P_BW V M β δ ↔ NUESC[M,β,0 < δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]] := by rfl
/-- Non-uniform exponential stability (NUES) backward on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsNUESBackward : Prop := ∃ m₀ b d : ℝ, P_BW V m₀ b d
theorem isNUESBackward_def : IsNUESBackward V = ∃ m₀ b d : ℝ, P_BW V m₀ b d := by rfl
@[simp] theorem isNUESBackward_iff : IsNUESBackward V ↔ ∃ m₀ b d : ℝ, P_BW V m₀ b d := by rfl
/-- Non-uniform exponential stability (NUES) backward with $\delta \ge 0$. -/
@[nolint defsWithUnderscore]
def IsNUESBackwardNonnegWith : Prop :=
  NUESC[M,β,0 ≤ δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]]
local notation "P_BW0" => IsNUESBackwardNonnegWith
theorem isNUESBackwardNonnegWith_def :
    P_BW0 V M β δ = NUESC[M,β,0 ≤ δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]] := by rfl
@[simp] theorem isNUESBackwardNonnegWith_iff :
    P_BW0 V M β δ ↔ NUESC[M,β,0 ≤ δ,∀ s r, r ≤ s → ‖Φ[V,r,s]‖ ≤ E2[M,δ,|s|,β,r-s]] := by rfl
theorem isNUESBackward_iff_exists_nonneg : IsNUESBackward V ↔ ∃ m₀ b d : ℝ, P_BW0 V m₀ b d :=
  ⟨fun ⟨m₀, b, d, hM, hβ, hδ, h⟩ ↦ ⟨m₀, b, d, hM, hβ, hδ.le, h⟩,
   fun ⟨m₀, b, d, hM, hβ, hδ, h⟩ ↦ ⟨m₀, b, d + 1, hM, hβ, by linarith, fun s r hrs ↦
     (h s r hrs).trans <| mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [abs_nonneg s])) (by linarith))
       (exp_pos _).le⟩⟩
section FeedbackDefs
variable [Fintype m] [Fintype p]
/-- Non-uniform exponential detectability with explicit output-injection observer gain $L$. -/
@[nolint defsWithUnderscore]
def IsNUEDWith : Prop := IsNUESForward (fun r ↦ A r - L r * C r)
theorem isNUEDWith_def : IsNUEDWith A C L = IsNUESForward (fun r ↦ A r - L r * C r) := by rfl
@[simp] theorem isNUEDWith_iff :
    IsNUEDWith A C L ↔ IsNUESForward (fun r ↦ A r - L r * C r) := by rfl
/-- Non-uniform exponential detectability (NUED) via a continuous observer gain $L$. -/
@[nolint defsWithUnderscore]
def IsNUED : Prop := ∃ L₀ : ℝ → Mat[n,m], Continuous L₀ ∧ IsNUEDWith A C L₀
theorem isNUED_def : IsNUED A C = ∃ L₀, Continuous L₀ ∧ IsNUEDWith A C L₀ := by rfl
@[simp] theorem isNUED_iff : IsNUED A C ↔ ∃ L₀, Continuous L₀ ∧ IsNUEDWith A C L₀ := by rfl
/-- Non-uniform exponential stabilizability with explicit state-feedback gain $F$. -/
@[nolint defsWithUnderscore]
def IsNUEStabWith : Prop := IsNUESForward (fun r ↦ A r - B r * F r)
theorem isNUEStabWith_def : IsNUEStabWith A B F = IsNUESForward (fun r ↦ A r - B r * F r) := by rfl
@[simp] theorem isNUEStabWith_iff :
    IsNUEStabWith A B F ↔ IsNUESForward (fun r ↦ A r - B r * F r) := by rfl
/-- Non-uniform exponential stabilizability (NUEStab) via a continuous state-feedback gain $F$. -/
@[nolint defsWithUnderscore]
def IsNUEStab : Prop := ∃ F₀ : ℝ → Mat[p,n], Continuous F₀ ∧ IsNUEStabWith A B F₀
theorem isNUEStab_def : IsNUEStab A B = ∃ F₀, Continuous F₀ ∧ IsNUEStabWith A B F₀ := by rfl
@[simp] theorem isNUEStab_iff : IsNUEStab A B ↔ ∃ F₀, Continuous F₀ ∧ IsNUEStabWith A B F₀ := by rfl
end FeedbackDefs
end SystemProperties
end Papers.arxiv_2512_13589

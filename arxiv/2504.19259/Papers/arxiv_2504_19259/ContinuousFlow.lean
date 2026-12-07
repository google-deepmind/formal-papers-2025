module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adwait Datar, Nihat Ay, "Convergence
   Properties of Natural Gradient Descent for Minimizing KL Divergence", arXiv:2504.19259 (v2),
   https://arxiv.org/abs/2504.19259. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2504_19259.DivergenceAndHessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
/-! # Continuous-Time Gradient Flows and Exponential Convergence
Euclidean and Fisher–Rao natural gradient flows for KL divergence on `openSimplex n` from
`arXiv:2504.19259v2` under standard Lean axioms (`conv_analysis`, `num_exp`, `proofs`), including
global ODE existence/uniqueness, Theorem 3 (`theom_conv_analysis`), local curvature bounds, and
`prop1_literal_counterexample` witnessing sublevel convexity in `prop_exp_decay_rate_gen`. -/
public section
namespace Papers.arxiv_2504_19259
open Filter InnerProductSpace Matrix Optimization Real Set
open scoped Gradient Matrix NNReal RealInnerProductSpace Topology
local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "Δ[" m "]" => Fin (m + 1) → ℝ
local notation "S[" m "]" => openSimplex m
local notation "E[" m "]" => etaDomain m
local notation "eBasis" => EuclideanSpace.single
local notation "hess" => hessianMat
local notation "dotHess_eq" => dotProduct_hessianMat_mulVec_eq_inner_hessianOperator
variable {n : ℕ} {U K S : Set 𝔼[n]} {f : 𝔼[n] → ℝ} {t₀ t m L : ℝ} {x₀ xStar : 𝔼[n]} {q p₀ : Δ[n]}
/-! ### 1. General Gradient Flows, Sublevel Sets, and Exponential Decay -/
/-- Trajectory `x` solving `x(t₀) = x₀` and `x'(t) = -∇f(x(t))` within `Ici t₀` inside `U`. -/
def IsGradFlowOn (f : 𝔼[n] → ℝ) (U : Set 𝔼[n]) (t₀ : ℝ) (x₀ : 𝔼[n]) (x : ℝ → 𝔼[n]) : Prop :=
  x t₀ = x₀ ∧ ∀ t ≥ t₀, x t ∈ U ∧ HasDerivWithinAt x (-∇ f (x t)) (Ici t₀) t
local notation "GFlow" => IsGradFlowOn
theorem isGradFlowOn_def (f : 𝔼[n] → ℝ) (U t₀ x₀ x) : IsGradFlowOn f U t₀ x₀ x =
    (x t₀ = x₀ ∧ ∀ t ≥ t₀, x t ∈ U ∧ HasDerivWithinAt x (-∇ f (x t)) (Ici t₀) t) := by rfl
@[simp, grind =] theorem isGradFlowOn_iff {x : ℝ → 𝔼[n]} : GFlow f U t₀ x₀ x ↔
    x t₀ = x₀ ∧ ∀ t ≥ t₀, x t ∈ U ∧ HasDerivWithinAt x (-∇ f (x t)) (Ici t₀) t := by rfl
/-- Two-sided differentiable gradient flow trajectories satisfy `IsGradFlowOn`. -/
theorem IsGradFlowOn.of_hasDerivAt {x : ℝ → 𝔼[n]} (h0 : x t₀ = x₀)
    (hx : ∀ t ≥ t₀, x t ∈ U ∧ HasDerivAt x (-∇ f (x t)) t) : GFlow f U t₀ x₀ x :=
  ⟨h0, fun t ht ↦ ⟨(hx t ht).1, (hx t ht).2.hasDerivWithinAt⟩⟩
/-- Restricting a gradient flow starting at `t₀` to `t₁ ≥ t₀` yields a gradient flow from `t₁`. -/
theorem IsGradFlowOn.shift_init {t₁ : ℝ} {x : ℝ → 𝔼[n]} (h : GFlow f U t₀ x₀ x) (ht₁ : t₀ ≤ t₁) :
    GFlow f U t₁ (x t₁) x := ⟨rfl, fun t ht ↦
  ⟨(h.2 t (ht₁.trans ht)).1, (h.2 t (ht₁.trans ht)).2.mono (Ici_subset_Ici.mpr ht₁)⟩⟩
/-- Sublevel set `{x ∈ U | f x ≤ c}` of `f` restricted to `U`. -/
def sublevelOn (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (c : ℝ) : Set 𝔼[n] := {x ∈ U | f x ≤ c}
local notation "sublvl" => sublevelOn
theorem sublevelOn_def (U : Set 𝔼[n]) (f) (c) : sublevelOn U f c = {x ∈ U | f x ≤ c} := by rfl
@[simp, grind =] theorem mem_sublevelOn_iff {c : ℝ} {x : 𝔼[n]} :
    x ∈ sublvl U f c ↔ x ∈ U ∧ f x ≤ c := by rfl
private lemma mono_Ici {g g' : ℝ → ℝ} (hg : ∀ t ≥ t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hge : ∀ t ≥ t₀, 0 ≤ g' t) : MonotoneOn g (Ici t₀) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ by have ht' : t₀ < t := by simpa [interior_Ici] using ht
                   exact ((hg t ht'.le).hasDerivAt (Ici_mem_nhds ht')).hasDerivWithinAt)
    fun t ht ↦ hge t (interior_subset ht)
private lemma anti_Ici {g g' : ℝ → ℝ} (hg : ∀ t ≥ t₀, HasDerivWithinAt g (g' t) (Ici t₀) t)
    (hle : ∀ t ≥ t₀, g' t ≤ 0) : AntitoneOn g (Ici t₀) := fun _ ha _ hb hab ↦ neg_le_neg_iff.mp <|
  mono_Ici (fun t ht ↦ (hg t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hle t ht)) ha hb hab
private lemma mono_Icc {a b : ℝ} {g g' : ℝ → ℝ} (hd : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hge : ∀ s ∈ Icc a b, 0 ≤ g' s) : MonotoneOn g (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ hge s (interior_subset hs)
private lemma deriv_comp_flow {x : ℝ → 𝔼[n]} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    (hflow : GFlow f U t₀ x₀ x) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ f (x s)) (-‖∇ f (x t)‖ ^ 2) (Ici t₀) t := by
  have hdf := (hf (x t) (hflow.2 t ht).1).differentiableAt (hU.mem_nhds (hflow.2 t ht).1)
  simpa only [Function.comp_def, toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    using hdf.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t (hflow.2 t ht).2
/-- Forward invariance of the initial sublevel set along a gradient flow on an open domain. -/
theorem gradFlowOn_mem_sublevelOn {x : ℝ → 𝔼[n]} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    (hflow : GFlow f U t₀ x₀ x) : ∀ t ≥ t₀, x t ∈ sublvl U f (f x₀) := fun t ht ↦
  ⟨(hflow.2 t ht).1, hflow.1 ▸ anti_Ici (fun _ hs ↦ deriv_comp_flow hU hf hflow hs)
    (fun s _ ↦ by linarith [sq_nonneg ‖∇ f (x s)‖]) self_mem_Ici ht ht⟩
/-- Quartic objective `s⁴ - (301/50) s³ + (909/100) s²` witnessing disconnected sublevel sets. -/
noncomputable def prop1CounterFun (x : 𝔼[1]) : ℝ :=
  (x.ofLp 0) ^ 4 - (301 / 50 : ℝ) * (x.ofLp 0) ^ 3 + (909 / 100 : ℝ) * (x.ofLp 0) ^ 2
/-- Stationary non-minimizing initial point `x₀ = (3)` for `prop1CounterFun`. -/
noncomputable def prop1CounterInit : 𝔼[1] := WithLp.toLp 2 ![3]
/-- Constant trajectory fixed at `prop1CounterInit`. -/
noncomputable def prop1CounterTraj : ℝ → 𝔼[1] := fun _ ↦ prop1CounterInit
theorem prop1CounterFun_def (x : 𝔼[1]) : prop1CounterFun x =
    (x.ofLp 0) ^ 4 - (301 / 50 : ℝ) * (x.ofLp 0) ^ 3 + (909 / 100 : ℝ) * (x.ofLp 0) ^ 2 := by rfl
theorem prop1CounterInit_def : prop1CounterInit = WithLp.toLp 2 ![3] := by rfl
theorem prop1CounterTraj_def : prop1CounterTraj = fun _ ↦ prop1CounterInit := by rfl
local notation "cFun" => prop1CounterFun
local notation "cInit" => prop1CounterInit
local notation "cTraj" => prop1CounterTraj
@[simp, grind =] theorem prop1CounterTraj_apply (t : ℝ) : cTraj t = cInit := by rfl
private noncomputable def coordCLM (i : Fin n) : 𝔼[n] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply (i : Fin n) (w : 𝔼[n]) : coordCLM i w = w.ofLp i := rfl
private lemma ofLp_dot_self (v : 𝔼[n]) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
private lemma unit_ofLp {v : 𝔼[n]} (hv : ‖v‖ = 1) : v.ofLp ≠ 0 ∧ v.ofLp ⬝ᵥ v.ofLp = 1 :=
  ⟨fun h0 ↦ by rw [show v = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hv; norm_num at hv,
    by rw [ofLp_dot_self, hv]; norm_num⟩
private noncomputable def p1G (s : ℝ) : ℝ := 4 * s ^ 3 - 903 / 50 * s ^ 2 + 909 / 50 * s
private noncomputable def p1H (s : ℝ) : ℝ := 12 * s ^ 2 - (903 / 25 : ℝ) * s + 909 / 50
private lemma hasGradientAt_p1 (x) : HasGradientAt cFun (WithLp.toLp 2 ![p1G (x.ofLp 0)]) x :=
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 4 - (301 / 50 : ℝ) * s ^ 3 + (909 / 100 : ℝ) * s ^ 2)
      (p1G (x.ofLp 0)) (x.ofLp 0) := (((hasDerivAt_pow 4 (x.ofLp 0)).fun_sub
    ((hasDerivAt_pow 3 (x.ofLp 0)).const_mul (301 / 50 : ℝ))).fun_add
    ((hasDerivAt_pow 2 (x.ofLp 0)).const_mul (909 / 100 : ℝ))).congr_deriv (by simp [p1G]; ring)
  hasGradientAt_iff_hasFDerivAt.mpr <| ((hp.comp_hasFDerivAt x (coordCLM 0).hasFDerivAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [prop1CounterFun_def]))
    |>.congr_fderiv (by ext v; simp [p1G, toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])
private lemma hessianMat_p1_zero (x) : hess cFun x 0 0 = p1H (x.ofLp 0) := by
  have hp : HasDerivAt p1G (p1H (x.ofLp 0)) (x.ofLp 0) := ((((hasDerivAt_pow 3
    (x.ofLp 0)).const_mul (4 : ℝ)).fun_sub ((hasDerivAt_pow 2 (x.ofLp 0)).const_mul
    (903 / 50 : ℝ))).fun_add ((hasDerivAt_id (x.ofLp 0)).const_mul (909 / 50 : ℝ))).congr_deriv
    (by simp [p1H]; ring)
  have h0 : HasFDerivAt (fun y : 𝔼[1] ↦ p1G (y.ofLp 0)) (p1H (x.ofLp 0) • coordCLM 0) x :=
    (hp.comp_hasFDerivAt x (coordCLM 0).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hg_eq : ∇ cFun = fun y ↦ p1G (y.ofLp 0) • eBasis 0 (1 : ℝ) := by
    ext y i; fin_cases i; rw [(hasGradientAt_p1 y).gradient]; simp
  have hv := congrArg (· 0) (hessianMat_mulVec cFun x (eBasis 0 (1 : ℝ)))
  rw [← TauCeti.fderiv_gradient, hg_eq, (h0.smul_const _).fderiv] at hv
  simpa [Matrix.mulVec, dotProduct] using hv
/-- Counterexample showing sublevel convexity is needed in `prop_exp_decay_rate_gen`. -/
theorem prop1_literal_counterexample : (IsOpen (univ : Set 𝔼[1]) ∧ ContDiff ℝ (⊤ : ℕ∞) cFun) ∧
    ((∀ x : 𝔼[1], x ≠ 0 → cFun 0 < cFun x) ∧ ∇ cFun 0 = 0) ∧ (∀ x ∈ sublvl univ cFun (cFun cInit),
      (hess cFun x - (1 / 2 : ℝ) • 1).PosSemidef ∧ ((45 : ℝ) • 1 - hess cFun x).PosSemidef) ∧
    GFlow cFun univ 0 cInit cTraj ∧
    (∀ m > 0, ∀ t > 0, ¬ (cFun (cTraj t) - cFun 0 ≤ (cFun cInit - cFun 0) * exp (-2 * m * t))) := by
  have hc0 := (coordCLM (n := 1) 0).contDiff (n := (⊤ : ℕ∞))
  have hval0 : cFun 0 = 0 := (by simp [prop1CounterFun_def]); have hval3 : cFun cInit = 27 / 100 :=
    (by simp [prop1CounterFun_def, prop1CounterInit_def]; norm_num)
  refine ⟨⟨isOpen_univ, (funext prop1CounterFun_def) ▸ (((hc0.pow 4).sub
    (contDiff_const.mul (hc0.pow 3))).add (contDiff_const.mul (hc0.pow 2)))⟩,
    ⟨fun x hx ↦ ?_, by rw [(hasGradientAt_p1 0).gradient]; ext i; fin_cases i; simp [p1G]⟩,
    fun x hx ↦ ?_, ?_, fun m hm t ht hle ↦ ?_⟩
  · have hs0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; simpa using h0)
    rw [hval0, prop1CounterFun_def, show (x.ofLp 0) ^ 4 - (301 / 50 : ℝ) * (x.ofLp 0) ^ 3 +
      (909 / 100 : ℝ) * (x.ofLp 0) ^ 2 = (x.ofLp 0) ^ 2 * ((x.ofLp 0 - 301 / 100) ^ 2 +
      299 / 10000) by ring]; exact mul_pos (sq_pos_of_ne_zero hs0) (by positivity)
  · set s := x.ofLp 0; have h1 := hx.2; rw [hval3, prop1CounterFun_def] at h1
    have hpsd1 (M : Matrix (Fin 1) (Fin 1) ℝ) (h0 : 0 ≤ M 0 0) : M.PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; rfl)
        fun u ↦ by simp [dotProduct, Matrix.mulVec]; nlinarith [sq_nonneg (u 0)]
    exact ⟨hpsd1 _ (by rw [Matrix.sub_apply, hessianMat_p1_zero]; simp [p1H]
                       nlinarith [sq_nonneg s, sq_nonneg (2 * s ^ 2 - (301 / 50 : ℝ) * s + 3)]),
      hpsd1 _ (by rw [Matrix.sub_apply, hessianMat_p1_zero]; simp [p1H]
                  nlinarith [sq_nonneg s, sq_nonneg (2 * s ^ 2 - (301 / 50 : ℝ) * s - 3)])⟩
  · have hg3 : ∇ cFun cInit = 0 := (by rw [(hasGradientAt_p1 cInit).gradient]; ext i; fin_cases i
                                       simp [prop1CounterInit_def, p1G]; norm_num)
    exact IsGradFlowOn.of_hasDerivAt rfl fun t _ ↦
      ⟨mem_univ _, by simpa [prop1CounterTraj_def, hg3] using hasDerivAt_const t cInit⟩
  · rw [prop1CounterTraj_apply, hval0, hval3, sub_zero] at hle
    linarith [exp_lt_one_iff.mpr (by nlinarith : -2 * m * t < 0)]
private lemma dot_psd_bounds {A : Matrix (Fin n) (Fin n) ℝ}
    (h : (A - m • 1).PosSemidef ∧ (L • 1 - A).PosSemidef) (v : 𝔼[n]) :
    m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ L * ‖v‖ ^ 2 := by
  have h1 := h.1.dotProduct_mulVec_nonneg v.ofLp; have h2 := h.2.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ofLp_dot_self] at h1 h2; exact ⟨by linarith, by linarith⟩
private lemma line_deriv12 {x v : 𝔼[n]} {s : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hx : x + s • v ∈ U) : HasDerivAt (fun r ↦ f (x + r • v)) ⟪∇ f (x + s • v), v⟫_ℝ s ∧
      HasDerivAt (fun r ↦ ⟪∇ f (x + r • v), v⟫_ℝ) (v.ofLp ⬝ᵥ (hess f (x + s • v) *ᵥ v.ofLp)) s := by
  have hfc := hf.contDiffAt (hU.mem_nhds hx); have hγ : HasDerivAt (fun r : ℝ ↦ x + r • v) v s :=
    (by simpa using ((hasDerivAt_id s).smul_const v).const_add x)
  exact ⟨by simpa only [Function.comp_def, toDual_apply_apply] using
      (hfc.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hγ,
    by simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v, dotHess_eq] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s
        (hfc.hasStrictFDerivAt_gradient.hasFDerivAt.comp_hasDerivAt s hγ)⟩
private lemma lower_of_deriv2_ge {φ φ' φ'' : ℝ → ℝ} {c} (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ
    (φ' s) s) (hφ' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s) (hc : ∀ s ∈ Icc (0 : ℝ) 1,
      c ≤ φ'' s) : φ 0 + φ' 0 + c / 2 ≤ φ 1 := by
  have hd2 (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun r ↦ φ' r - (φ' 0 + c * r))
      (φ'' s - c) s := (hφ' s hs).sub
    ((((hasDerivAt_id s).const_mul c).const_add (φ' 0)).congr_deriv (by ring))
  have hd1 (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun r ↦ φ r - (φ 0 + r * φ' 0 +
      (c / 2) * r ^ 2)) (φ' s - (φ' 0 + c * s)) s := (hφ s hs).sub (((((hasDerivAt_id s).mul_const
    (φ' 0)).const_add (φ 0)).add ((hasDerivAt_pow 2 s).const_mul (c / 2))).congr_deriv (by ring))
  have hmono' := mono_Icc hd2 fun s hs ↦ sub_nonneg.mpr (hc s hs)
  have h1 := mono_Icc hd1 (fun s hs ↦ by simpa using hmono' (left_mem_Icc.mpr zero_le_one) hs hs.1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_mul, one_pow] at h1; linarith
private lemma taylor_hess_bounds (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hSU : S ⊆ U)
    (hS_conv : Convex ℝ S) (hH : ∀ z ∈ S, (hess f z - m • 1).PosSemidef ∧
      (L • 1 - hess f z).PosSemidef) {x y : 𝔼[n]} (hx : x ∈ S) (hy : y ∈ S) :
    f x + ⟪∇ f x, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ f y ∧
      f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have hseg (s) (hs : s ∈ Icc (0 : ℝ) 1) : x + s • (y - x) ∈ S := (show x + s • (y - x) =
    (1 - s) • x + s • y by module) ▸ hS_conv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hd (s) (hs : s ∈ Icc (0 : ℝ) 1) := line_deriv12 hU hf (hSU (hseg s hs))
  have hlow := lower_of_deriv2_ge (fun s hs ↦ (hd s hs).1) (fun s hs ↦ (hd s hs).2)
    fun s hs ↦ (dot_psd_bounds (hH _ (hseg s hs)) (y - x)).1
  have hhigh := lower_of_deriv2_ge (fun s hs ↦ (hd s hs).1.fun_neg) (fun s hs ↦ (hd s hs).2.fun_neg)
    (c := -(L * ‖y - x‖ ^ 2)) fun s hs ↦ neg_le_neg (dot_psd_bounds (hH _ (hseg s hs)) (y - x)).2
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel x y] at hlow hhigh
  exact ⟨by linarith, by linarith⟩
/-- Quadratic sandwich `(m / 2) ‖y - x_*‖² ≤ f y - f x_* ≤ (L / 2) ‖y - x_*‖²` at `∇f x_* = 0`. -/
theorem quad_sandwich_of_hessianMat_bounds (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hSU : S ⊆ U)
    (hS_conv : Convex ℝ S) (hxStar : xStar ∈ S) (hgrad : ∇ f xStar = 0)
    (hH : ∀ z ∈ S, (hess f z - m • 1).PosSemidef ∧ (L • 1 - hess f z).PosSemidef) {y : 𝔼[n]}
    (hy : y ∈ S) : (m / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar ∧ f y - f xStar ≤
      (L / 2) * ‖y - xStar‖ ^ 2 := by
  have ht := taylor_hess_bounds hU hf hSU hS_conv hH hxStar hy
  rw [hgrad, inner_zero_left, add_zero] at ht; exact ⟨by linarith, by linarith⟩
private lemma exp_decay_zero {r : ℝ} {u u' : ℝ → ℝ} (hr : 0 < r) (hu0 : ∀ t ≥ t₀, 0 ≤ u t)
    (hd : ∀ t ≥ t₀, HasDerivWithinAt u (u' t) (Ici t₀) t) (hle : ∀ t ≥ t₀, u' t + 2 * r * u t ≤ 0) :
    (∀ t ≥ t₀, u t ≤ u t₀ * exp (-2 * r * (t - t₀))) ∧ Tendsto u atTop (𝓝 0) := by
  have hanti := anti_Ici (g := fun s ↦ exp (2 * r * (s - t₀)) * u s)
    (g' := fun t ↦ exp (2 * r * (t - t₀)) * (2 * r * u t + u' t))
    (fun t ht ↦ (((((hasDerivAt_id' t).sub_const t₀).const_mul (2 * r)).exp.hasDerivWithinAt).mul
      (hd t ht)).congr_deriv (by ring))
    fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [hle t ht])
  have hup (t : ℝ) (ht : t ≥ t₀) : u t ≤ u t₀ * exp (-2 * r * (t - t₀)) := by
    have h := hanti self_mem_Ici ht ht; simp only [sub_self, mul_zero, exp_zero, one_mul] at h
    rw [show -2 * r * (t - t₀) = -(2 * r * (t - t₀)) by ring, exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (exp_pos _)).mpr (by linarith)
  have hlin : Tendsto (fun t : ℝ ↦ -2 * r * (t - t₀)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg (by linarith)
  exact ⟨hup, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using (tendsto_exp_atBot.comp hlin).const_mul (u t₀))
    ((eventually_ge_atTop t₀).mono hu0) ((eventually_ge_atTop t₀).mono hup)⟩
/-- Sublevel invariance and two-sided exponential decay under sublevel convexity. -/
theorem prop_exp_decay_rate_gen {x : ℝ → 𝔼[n]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hxStar : xStar ∈ U) (hmin : ∀ y ∈ U, f xStar ≤ f y) (hm : 0 < m) (hS_conv : Convex ℝ
      (sublvl U f (f x₀))) (hH : ∀ y ∈ sublvl U f (f x₀), (hess f y - m • 1).PosSemidef ∧
      (L • 1 - hess f y).PosSemidef) (hflow : GFlow f U t₀ x₀ x) : (∀ t ≥ t₀, x t ∈
      sublvl U f (f x₀)) ∧ ∀ t ≥ t₀, (f x₀ - f xStar) * exp (-2 * L * (t - t₀)) ≤
      f (x t) - f xStar ∧ f (x t) - f xStar ≤ (f x₀ - f xStar) * exp (-2 * m * (t - t₀)) := by
  have hmem := gradFlowOn_mem_sublevelOn hU (hf.differentiableOn (by norm_num)) hflow
  have hxStarS : xStar ∈ sublvl U f (f x₀) := ⟨hxStar, hmin x₀ (hflow.1 ▸ (hmem t₀ le_rfl).1)⟩
  have hPL (y : 𝔼[n]) (hy : y ∈ sublvl U f (f x₀)) : 2 * m * (f y - f xStar) ≤ ‖∇ f y‖ ^ 2 := by
    have ht := (taylor_hess_bounds hU hf (fun _ hz ↦ (mem_sublevelOn_iff.mp hz).1)
      hS_conv hH hy hxStarS).1; have hsq : 0 ≤ ‖∇ f y + m • (xStar - y)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hm.le,
      mul_pow] at hsq; nlinarith
  set E : ℝ → ℝ := fun t ↦ f (x t) - f xStar; set g : ℝ → ℝ := fun t ↦ ‖∇ f (x t)‖ ^ 2
  have hE_d (t) (ht : t ≥ t₀) : HasDerivWithinAt E (-g t) (Ici t₀) t := (by simpa [E, g] using
    (deriv_comp_flow hU (hf.differentiableOn (by norm_num)) hflow ht).sub_const (f xStar))
  obtain ⟨hupper, hE_t⟩ := exp_decay_zero hm (fun t ht ↦ sub_nonneg.mpr (hmin (x t) (hmem t ht).1))
    hE_d fun t ht ↦ by linarith [hPL (x t) (hmem t ht)]
  have hg_d (t) (ht : t ≥ t₀) : HasDerivWithinAt g
      (-2 * ((∇ f (x t)).ofLp ⬝ᵥ (hess f (x t) *ᵥ (∇ f (x t)).ofLp))) (Ici t₀) t := by
    have hgd := (hf.contDiffAt (hU.mem_nhds (hmem t ht).1)).hasStrictFDerivAt_gradient.hasFDerivAt
      |>.comp_hasDerivWithinAt t (hflow.2 t ht).2
    refine ((HasDerivWithinAt.inner ℝ hgd hgd).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [g]) (by simp [g])).congr_deriv ?_
    dsimp only [Function.comp_def]; rw [map_neg, inner_neg_right, inner_neg_left,
      real_inner_comm (TauCeti.hessianOperator f (x t) (∇ f (x t))) (∇ f (x t)), ← dotHess_eq]; ring
  obtain ⟨_, hg_t⟩ := exp_decay_zero hm (fun _ _ ↦ sq_nonneg _) hg_d fun t ht ↦ by
    have hlb := (dot_psd_bounds (hH (x t) (hmem t ht)) (∇ f (x t))).1; dsimp only [g]; linarith
  have hΦ_anti := anti_Ici (g := fun t ↦ 2 * L * E t - g t)
    (fun t ht ↦ ((hE_d t ht).const_mul (2 * L)).fun_sub (hg_d t ht)) fun t ht ↦ by
      have hub := (dot_psd_bounds (hH (x t) (hmem t ht)) (∇ f (x t))).2; dsimp only [g]; linarith
  have hlow := mono_Ici (g := fun s ↦ exp (2 * L * (s - t₀)) * E s)
    (g' := fun t ↦ exp (2 * L * (t - t₀)) * (2 * L * E t - g t))
    (fun t ht ↦ (((((hasDerivAt_id' t).sub_const t₀).const_mul (2 * L)).exp.hasDerivWithinAt).mul
      (hE_d t ht)).congr_deriv (by ring)) fun t ht ↦ mul_nonneg (exp_pos _).le (le_of_tendsto
        (by simpa using (hE_t.const_mul (2 * L)).sub hg_t)
        ((eventually_ge_atTop t).mono fun s hs ↦ hΦ_anti ht (ht.trans hs) hs))
  refine ⟨hmem, fun t ht ↦ ⟨?_, hflow.1 ▸ hupper t ht⟩⟩; have hge := hlow self_mem_Ici ht ht
  simp only [sub_self, mul_zero, exp_zero, one_mul, E, hflow.1] at hge
  rw [show -2 * L * (t - t₀) = -(2 * L * (t - t₀)) by ring, exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
/-! ### 2. Compact Eigenvalue Bounds and Global Gradient Flow Existence & Uniqueness -/
private lemma contOn_hess (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (hess f) U :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j x hx ↦ by
    have hc := ContDiffAt.continuousAt_fderiv_gradient (hf.contDiffAt (hU.mem_nhds hx)) le_rfl
    let evalCLM := (coordCLM i).comp (ContinuousLinearMap.apply ℝ 𝔼[n] (eBasis j (1 : ℝ)))
    have heq (y : 𝔼[n]) : hess f y i j = evalCLM (fderiv ℝ (∇ f) y) := by
      have hv := congrArg (· i) (hessianMat_mulVec f y (eBasis j (1 : ℝ)))
      rw [← TauCeti.fderiv_gradient] at hv; simpa [evalCLM, Matrix.mulVec, dotProduct] using hv
    simpa only [Function.comp_def, ← heq] using
      (evalCLM.continuous.continuousAt.comp hc).continuousWithinAt
private lemma cont_min_max_eig {X : Type*} [TopologicalSpace X] [NeZero n]
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M) (hH : ∀ x, (M x).IsHermitian) :
    Continuous (fun x ↦ (hH x).minEigenvalue) ∧ Continuous (fun x ↦ (hH x).maxEigenvalue) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  let supD (x₀ x : X) : ℝ := (Fintype.card (Fin n) : ℝ) *
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ ‖M x p.1 p.2 - M x₀ p.1 p.2‖)
  have hsup (x₀ : X) : Tendsto (supD x₀) (𝓝 x₀) (𝓝 0) := by
    have hc : Continuous (fun x : X ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin n × Fin n ↦ ‖M x p.1 p.2 - M x₀ p.1 p.2‖)) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦
        (((continuous_apply p.2).comp ((continuous_apply p.1).comp hM)).sub continuous_const).norm
    simpa [supD] using (hc.const_mul (Fintype.card (Fin n) : ℝ)).tendsto x₀
  have hmk (g : X → ℝ) (hb : ∀ x x₀, |g x - g x₀| ≤ supD x₀ x) : Continuous g :=
    continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsup x₀) (fun _ ↦ dist_nonneg)
        fun x ↦ Real.dist_eq _ _ ▸ hb x x₀
  exact ⟨hmk _ fun x x₀ ↦ (hH x).abs_minEigenvalue_sub_le_card_mul_sup'_entry (hH x₀),
    hmk _ fun x x₀ ↦ (hH x).abs_maxEigenvalue_sub_le_card_mul_sup'_entry (hH x₀)⟩
/-- Uniform extreme Hessian eigenvalue bounds `m ≤ L` on any nonempty compact subset `K ⊆ U`. -/
theorem exists_hessianMat_eigenvalue_bounds_of_isCompact [NeZero n] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U) :
    ∃ m L : ℝ, m ≤ L ∧ (∀ x ∈ K, (hess f x - m • 1).PosSemidef ∧ (L • 1 - hess f x).PosSemidef) ∧
      ((∀ x ∈ K, (hess f x).PosDef) → 0 < m) ∧ (∀ c : ℝ, (∀ x ∈ K,
        (hess f x - c • 1).PosDef) → c < m) ∧ (∀ c : ℝ, (∀ x ∈ K, (c • 1 - hess f x).PosDef) →
        L < c) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK; have : Nonempty K := hKne.to_subtype
  have hH (x : K) := isHermitian_hessianMat (hf.contDiffAt (hU.mem_nhds (hKU x.2)))
  obtain ⟨hcMin, hcMax⟩ := cont_min_max_eig
    ((contOn_hess hU hf).comp_continuous continuous_subtype_val fun x ↦ hKU x.2) hH
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcMin.continuousOn
  obtain ⟨xmax, _, hxmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcMax.continuousOn
  have hH1 (r : ℝ) : (r • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (by ext; simp [Matrix.one_apply, eq_comm])
  have hsep {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hB : (A - B).PosDef) {v : 𝔼[n]}
      (hv : ‖v‖ = 1) (hAv : A *ᵥ v.ofLp = a • v.ofLp) (hBv : B *ᵥ v.ofLp = b • v.ofLp) : b < a := by
    obtain ⟨hne, hv2⟩ := unit_ofLp hv; have hd := hB.dotProduct_mulVec_pos hne
    rw [star_trivial, sub_mulVec, hAv, hBv, ← sub_smul, dotProduct_smul, smul_eq_mul, hv2] at hd
    linarith
  refine ⟨(hH xmin).minEigenvalue, (hH xmax).maxEigenvalue,
    (hH xmin).minEigenvalue_le_maxEigenvalue.trans (hxmax (mem_univ xmin)), fun x hx ↦ ?_,
    fun hpos ↦ (hH xmin).posDef_iff_minEigenvalue_pos.mp (hpos xmin.1 xmin.2),
    fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · let x' : K := ⟨x, hx⟩; refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH x').sub (hH1 _)) fun u ↦ ?_, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH1 _).sub (hH x')) fun u ↦ ?_⟩ <;> rw [star_trivial, sub_mulVec, smul_mulVec,
        one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    · exact (mul_le_mul_of_nonneg_right (hxmin (mem_univ x')) (dotProduct_self_star_nonneg u)).trans
        ((hH x').minEigenvalue_mul_dotProduct_le u)
    · exact ((hH x').dotProduct_le_maxEigenvalue_mul u).trans
        (mul_le_mul_of_nonneg_right (hxmax (mem_univ x')) (dotProduct_self_star_nonneg u))
  · obtain ⟨i, hi⟩ := (hH xmin).isLeast_range_eigenvalues_minEigenvalue.1
    exact hsep (hc xmin.1 xmin.2) ((hH xmin).eigenvectorBasis.norm_eq_one i)
      (hi ▸ (hH xmin).mulVec_eigenvectorBasis i) (by simp [smul_mulVec])
  · obtain ⟨i, hi⟩ := (hH xmax).isGreatest_range_eigenvalues_maxEigenvalue.1
    exact hsep (hc xmax.1 xmax.2) ((hH xmax).eigenvectorBasis.norm_eq_one i) (by simp [smul_mulVec])
      (hi ▸ (hH xmax).mulVec_eigenvectorBasis i)
local notation "eigBnds" => exists_hessianMat_eigenvalue_bounds_of_isCompact
private lemma lip_neg_grad (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ L_lip : ℝ≥0, LipschitzOnWith L_lip (fun y ↦ -∇ f y) K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx ↦ ?_
  obtain ⟨L_x, s, hs, hlip⟩ := ((ContDiffAt.gradient_right (m := (1 : WithTop ℕ∞))
    (hf.contDiffAt (hU.mem_nhds (hKU hx))) (by norm_num)).neg).exists_lipschitzOnWith
  exact ⟨L_x, K ∩ s, inter_mem_nhdsWithin K hs, hlip.mono inter_subset_right⟩
/-- Uniqueness on `[t₀, ∞)` of gradient flows when the initial sublevel set is compact. -/
theorem gradFlowOn_eqOn_of_isCompact_sublevel {x₁ x₂ : ℝ → 𝔼[n]} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hS : IsCompact (sublvl U f (f x₀))) (hx₁ : GFlow f U t₀ x₀ x₁)
    (hx₂ : GFlow f U t₀ x₀ x₂) : EqOn x₁ x₂ (Ici t₀) := by
  obtain ⟨_, hLip⟩ := lip_neg_grad hU hf hS fun _ h ↦ h.1
  have hm₁ := gradFlowOn_mem_sublevelOn hU (hf.differentiableOn (by norm_num)) hx₁
  have hm₂ := gradFlowOn_mem_sublevelOn hU (hf.differentiableOn (by norm_num)) hx₂
  exact fun T hT ↦ ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ -∇ f y)
    (s := fun _ ↦ sublvl U f (f x₀)) (fun _ _ ↦ hLip)
    (fun t ht ↦ (hx₁.2 t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hx₁.2 t ht.1).2.mono (Ici_subset_Ici.mpr ht.1)) (fun t ht ↦ hm₁ t ht.1)
    (fun t ht ↦ (hx₂.2 t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hx₂.2 t ht.1).2.mono (Ici_subset_Ici.mpr ht.1)) (fun t ht ↦ hm₂ t ht.1)
    (hx₁.1.trans hx₂.1.symm) (right_mem_Icc.mpr hT)
/-- Global existence on `[t₀, ∞)` of gradient flows when the initial sublevel set is compact. -/
theorem exists_gradFlowOn_of_isCompact_sublevel (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hx₀ : x₀ ∈ U) (hS : IsCompact (sublvl U f (f x₀))) :
    ∃ x : ℝ → 𝔼[n], x t₀ = x₀ ∧ ∀ t ≥ t₀, x t ∈ U ∧ HasDerivAt x (-∇ f (x t)) t := by
  set S := sublvl U f (f x₀); set v : 𝔼[n] → 𝔼[n] := fun y ↦ -∇ f y
  obtain ⟨δ, hδ, hK_sub⟩ := hS.exists_cthickening_subset_open hU fun _ hy ↦ hy.1
  set K := Metric.cthickening δ S; obtain ⟨L_lip, hLipK⟩ := lip_neg_grad hU hf hS.cthickening hK_sub
  obtain ⟨M₀, hM₀⟩ := hS.cthickening.exists_bound_of_continuousOn hLipK.continuousOn
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩; let a : ℝ≥0 := ⟨δ, hδ.le⟩
  set τ : ℝ := δ / (2 * ((M : ℝ) + 1)); have hτ_pos : 0 < τ := div_pos hδ (by positivity)
  have hMτ : (M : ℝ) * (2 * τ) ≤ (a : ℝ) := (show (M : ℝ) * (2 * τ) = δ * ((M : ℝ) / ((M : ℝ) + 1))
    by dsimp [τ]; field_simp) ▸ (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
      (by linarith)) hδ.le).trans_eq (mul_one δ)
  let t0_pt : Icc (-2 * τ) (2 * τ) := ⟨0, by linarith, by linarith⟩
  have hloc (z : 𝔼[n]) (hz : z ∈ S) : ∃ α : ℝ → 𝔼[n], α 0 = z ∧
      (∀ s ∈ Ioo (-2 * τ) (2 * τ), α s ∈ K ∧ HasDerivAt α (v (α s)) s) ∧ α τ ∈ S := by
    have hball : Metric.closedBall z a ⊆ K := fun y ↦ Metric.mem_cthickening_of_dist_le y z δ S hz
    have hPL : IsPicardLindelof (fun _ ↦ v) t0_pt z a 0 M L_lip :=
      IsPicardLindelof.of_time_independent (fun y hy ↦ (hM₀ y (hball hy)).trans (le_max_left _ _))
        (hLipK.mono hball) (by simpa [t0_pt] using hMτ)
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
    have hmemK (s : ℝ) : α.compProj s ∈ K := hball (α.compProj_mem_closedBall hPL.mul_max_le)
    have hder (s) (hs : s ∈ Ioo (-2 * τ) (2 * τ)) : HasDerivAt α.compProj (v (α.compProj s)) s :=
      ((ODE.hasDerivWithinAt_picard_Icc t0_pt.2 hPL.continuousOn_uncurry
        α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
        z ⟨hs.1.le, hs.2.le⟩).congr_of_mem (fun r hr ↦ by
          nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem hr, ODE.FunSpace.next_apply])
        ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h0 : α.compProj 0 = z := (ODE.FunSpace.compProj_val (α := α) (t := t0_pt)).trans
      (by rw [← hα, ODE.FunSpace.next_apply₀])
    have hdf (s) := (hf.differentiableOn (by norm_num) _ (hK_sub (hmemK s))).differentiableAt
      (hU.mem_nhds (hK_sub (hmemK s)))
    have h1 := mono_Icc (a := 0) (b := τ) (g := fun r ↦ -f (α.compProj r))
      (g' := fun s ↦ ‖∇ f (α.compProj s)‖ ^ 2) (fun s hs ↦ by
        simpa only [Function.comp_def, toDual_apply_apply, v, inner_neg_right,
          real_inner_self_eq_norm_sq, neg_neg] using ((hdf s).hasGradientAt.hasFDerivAt
            |>.comp_hasDerivAt s (hder s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).fun_neg)
      (fun _ _ ↦ sq_nonneg _) (left_mem_Icc.mpr hτ_pos.le) (right_mem_Icc.mpr hτ_pos.le) hτ_pos.le
    dsimp only at h1; rw [h0] at h1
    exact ⟨α.compProj, h0, fun s hs ↦ ⟨hmemK s, hder s hs⟩, hK_sub (hmemK τ), by linarith [hz.2]⟩
  classical
  let T (k : ℕ) := t₀ + (k : ℝ) * τ; have hTsucc (k) : T (k + 1) = T k + τ := (by simp [T]; ring)
  let step : ℕ → S := Nat.rec ⟨x₀, hx₀, le_rfl⟩ fun _ z ↦
    ⟨(hloc z.1 z.2).choose τ, (hloc z.1 z.2).choose_spec.2.2⟩
  let β (k : ℕ) (r : ℝ) : 𝔼[n] := (hloc (step k).1 (step k).2).choose (r - T k)
  have hβ0 (k) : β k (T k) = (step k).1 := (by simp [β, (hloc (step k).1 (step k).2).choose_spec.1])
  have hβd (k) (r) (hr : r ∈ Ioo (T k - 2 * τ) (T k + 2 * τ)) :
      β k r ∈ K ∧ HasDerivAt (β k) (v (β k r)) r := by
    obtain ⟨hm, hd⟩ := (hloc (step k).1 (step k).2).choose_spec.2.1 (r - T k)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact ⟨hm, (hd.scomp r ((hasDerivAt_id' r).sub_const (T k))).congr_deriv (by simp; rfl)⟩
  have hoverlap (k) : EqOn (β (k + 1)) (β k) (Ioo (T k) (T (k + 2))) :=
    ODE_solution_unique_of_mem_Ioo (v := fun _ y ↦ v y) (s := fun _ ↦ K) (fun _ _ ↦ hLipK)
      ⟨by linarith [hTsucc k], by linarith [hTsucc (k + 1)]⟩
      (fun r hr ↦ (hβd (k + 1) r ⟨by linarith [hr.1, hTsucc k],
        by linarith [hr.2, hTsucc k, hTsucc (k + 1)]⟩).symm)
      (fun r hr ↦ (hβd k r ⟨by linarith [hr.1], by linarith [hr.2, hTsucc k, hTsucc (k + 1)]⟩).symm)
      ((hβ0 (k + 1)).trans (by simp [β, step, hTsucc k]))
  let x (r : ℝ) : 𝔼[n] := β ⌊(r - t₀) / τ⌋₊ r
  have hfl_eq (j) {s : ℝ} (h1 : T j ≤ s) (h2 : s < T (j + 1)) : ⌊(s - t₀) / τ⌋₊ = j :=
    (Nat.floor_eq_iff (div_nonneg (by dsimp [T] at h1; nlinarith [h1]) hτ_pos.le)).mpr
      ⟨(le_div_iff₀ hτ_pos).mpr (by dsimp [T] at h1; linarith),
        (div_lt_iff₀ hτ_pos).mpr (by dsimp [T] at h2; push_cast at h2; linarith)⟩
  have hx_eq (k) : EqOn x (β k) (Ioo (T k - τ) (T (k + 2))) := fun s hs ↦ by
    rcases lt_or_ge s (T k) with hlt | hge
    · rcases k with _ | m
      · simp [x, Nat.floor_eq_zero.mpr ((div_lt_iff₀ hτ_pos).mpr
          (by simp [T] at hlt; linarith : s - t₀ < 1 * τ))]
      · simp only [x, hfl_eq m (by linarith [hs.1, hTsucc m]) hlt]
        exact (hoverlap m ⟨by linarith [hs.1, hTsucc m], by linarith [hlt, hTsucc (m + 1)]⟩).symm
    · rcases lt_or_ge s (T (k + 1)) with hlt1 | hge1
      · simp [x, hfl_eq k hge hlt1]
      · simp only [x, hfl_eq (k + 1) hge1 hs.2]
        exact hoverlap k ⟨by linarith [hge1, hTsucc k], hs.2⟩
  refine ⟨x, by simpa [x, T, step] using hβ0 0, fun r hr ↦ ?_⟩; let k := ⌊(r - t₀) / τ⌋₊
  have hk1 := (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hr) hτ_pos.le))
  have hk2 := (div_lt_iff₀ hτ_pos).mp (Nat.lt_floor_add_one ((r - t₀) / τ))
  have ⟨htk1, htk2⟩ : T k ≤ r ∧ r < T (k + 1) :=
    ⟨by dsimp [T, k] at hk1 ⊢; linarith, by dsimp [T, k] at hk2 ⊢; push_cast; linarith⟩
  have hI : r ∈ Ioo (T k - τ) (T (k + 2)) := ⟨by linarith, by linarith [hTsucc (k + 1)]⟩
  obtain ⟨hmK, hd⟩ := hβd k r ⟨by linarith, by linarith [hTsucc k]⟩
  exact ⟨hx_eq k hI ▸ hK_sub hmK, (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Ioo_mem_nhds hI.1 hI.2) (hx_eq k))).congr_deriv (by rw [← hx_eq k hI])⟩
local notation "uniqFlow" => gradFlowOn_eqOn_of_isCompact_sublevel
/-! ### 3. KL Sublevel Compactness, Global Flows, Convergence Rates, and Curvature -/
local notation "Lη" => lossLqEta
local notation "Lθ" => lossLqTheta
private lemma cdEta (hq : q ∈ S[n]) : ContDiffOn ℝ 2 (Lη q) E[n] :=
  (contDiffOn_lossLqEta hq).of_le (by norm_num)
private lemma cdTheta (hq : q ∈ S[n]) : ContDiffOn ℝ 2 (Lθ q) univ :=
  (contDiff_lossLqTheta hq).contDiffOn.of_le (by norm_num)
/-- Every sublevel set of `lossLqEta q` (`q ∈ openSimplex n`) inside `etaDomain n` is compact. -/
theorem isCompact_sublevelOn_lossLqEta (hq : q ∈ S[n]) (C : ℝ) :
    IsCompact (sublvl E[n] (Lη q) C) := by
  have hq1 := (mem_openSimplex_iff.mp hq).1; set M : ℝ := max C 0 + (n : ℝ) with hM
  let ε (i) := q i * exp (-M / q i); let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos (hq1 i) (exp_pos _)
  let P : Set Δ[n] := (univ.pi fun _ ↦ Icc ε₀ 1) ∩ {p | ∑ i, p i = 1}
  have hB_comp : IsCompact (phiM '' P) := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop : Continuous fun p : Δ[n] ↦ ∑ i, p i) continuous_const)).image
    (contDiff_phiM n).continuous
  have hB_sub : phiM '' P ⊆ E[n] := fun _ ⟨_, hp, h⟩ ↦ h ▸ phiM_mem_etaDomain
    (mem_openSimplex_iff.mpr ⟨fun i ↦ hε₀_pos.trans_le (hp.1 i trivial).1, hp.2⟩)
  have hsub_B : sublvl E[n] (Lη q) C ⊆ phiM '' P := fun η hη ↦ by
    set p := phiMInv η; have hp : p ∈ S[n] := phiMInv_mem_openSimplex hη.1
    obtain ⟨hp1, hp2⟩ := mem_openSimplex_iff.mp hp
    refine ⟨p, ⟨fun i _ ↦ ⟨?_, le_one_of_mem_openSimplex hp i⟩, hp2⟩, phiM_phiMInv η⟩
    let S_i := ∑ j ∈ Finset.univ.erase i, q j * log (q j / p j)
    have hterm (j) : -1 ≤ q j * log (q j / p j) := by
      have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp1 j) (hq1 j)))
        (hq1 j).le; rw [mul_sub, mul_one, mul_div_cancel₀ _ (hq1 j).ne',
        show log (p j / q j) = -log (q j / p j) by rw [← log_inv, inv_div]] at h1
      linarith [hq1 j, le_one_of_mem_openSimplex hp j]
    have herase : -(n : ℝ) ≤ S_i := by
      simpa [S_i, Finset.card_erase_of_mem (Finset.mem_univ i)] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hterm j
    have hkl : q i * log (q i / p i) + S_i ≤ max C 0 := (by
      dsimp [S_i]; rw [Finset.add_sum_erase Finset.univ (fun j ↦ q j * log (q j / p j))
        (Finset.mem_univ i), ← simplexKL_def, ← lossLqEta_def]; exact hη.2.trans (le_max_left C 0))
    have hexp := exp_le_exp.mpr (show -M / q i ≤ log (p i / q i) by
      rw [neg_div, neg_le, ← log_inv, inv_div]; exact (le_div_iff₀' (hq1 i)).2 (by linarith [hM]))
    rw [exp_log (div_pos (hp1 i) (hq1 i)), le_div_iff₀' (hq1 i)] at hexp
    exact (Finset.inf'_le ε (Finset.mem_univ i)).trans hexp
  rw [show sublvl E[n] (Lη q) C = (phiM '' P) ∩ (Lη q) ⁻¹' Iic C from
    Subset.antisymm (fun η hη ↦ ⟨hsub_B hη, hη.2⟩) fun η hη ↦ ⟨hB_sub hη.1, hη.2⟩]
  exact hB_comp.of_isClosed_subset (((contDiffOn_lossLqEta hq).continuousOn.mono hB_sub)
    |>.preimage_isClosed_of_isClosed hB_comp.isClosed isClosed_Iic) inter_subset_left
local notation "compEta" => isCompact_sublevelOn_lossLqEta
/-- Every sublevel set of `lossLqTheta q` (`q ∈ openSimplex n`) on `𝔼[n]` is compact. -/
theorem isCompact_sublevelOn_lossLqTheta (hq : q ∈ S[n]) (C : ℝ) :
    IsCompact (sublvl univ (Lθ q) C) := by
  have hbridge (θ : 𝔼[n]) : Lθ q θ = Lη q (∇ psi θ) := by
    rw [lossLqTheta_def, lossLqEta_def, gradient_psi, phiMInv_phiM (phiEInv_mem_openSimplex θ)]
  have himg : sublvl univ (Lθ q) C = (∇ varphi) '' sublvl E[n] (Lη q) C := by
    ext θ; exact ⟨fun hθ ↦ ⟨∇ psi θ, ⟨gradient_psi_mem_etaDomain θ, hbridge θ ▸ hθ.2⟩,
      gradient_varphi_gradient_psi θ⟩, by rintro ⟨η, hη, rfl⟩; exact ⟨mem_univ _, by
        rw [hbridge, gradient_psi_gradient_varphi hη.1]; exact hη.2⟩⟩
  exact himg ▸ (compEta hq C).image_of_continuousOn ((((continuousOn_phiE n).comp
    (contDiff_phiMInv n).continuous.continuousOn fun _ hη ↦ phiMInv_mem_openSimplex hη).congr
      fun _ hη ↦ gradient_varphi hη).mono fun _ h ↦ h.1)
local notation "compTheta" => isCompact_sublevelOn_lossLqTheta
private def FlowHyp (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 f U ∧ x₀ ∈ U ∧ IsCompact (sublvl U f (f x₀))
private lemma FlowHyp.ex (h : FlowHyp U f x₀) :
    ∃ x : ℝ → 𝔼[n], x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ U ∧ HasDerivAt x (-∇ f (x t)) t :=
  exists_gradFlowOn_of_isCompact_sublevel (t₀ := 0) h.1 h.2.1 h.2.2.1 h.2.2.2
private noncomputable def mkFlow (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) (t : ℝ) : 𝔼[n] := by
  classical exact if h : FlowHyp U f x₀ then h.ex.choose t else x₀
private lemma mkFlow_zero (U : Set 𝔼[n]) (f : 𝔼[n] → ℝ) (x₀ : 𝔼[n]) : mkFlow U f x₀ 0 = x₀ := by
  classical dsimp only [mkFlow]; split_ifs with h <;> [exact h.ex.choose_spec.1; rfl]
private lemma mkFlow_spec (h : FlowHyp U f x₀) (ht : 0 ≤ t) :
    mkFlow U f x₀ t ∈ U ∧ HasDerivAt (mkFlow U f x₀) (-∇ f (mkFlow U f x₀ t)) t := by
  classical rw [show mkFlow U f x₀ = h.ex.choose from funext fun _ ↦ by simp [mkFlow, h]]
  exact h.ex.choose_spec.2 t ht
/-- Canonical global mixture-coordinate gradient flow starting at `φ_m(p₀)`. -/
noncomputable def etaGradFlow (q p₀ : Δ[n]) (t : ℝ) : 𝔼[n] := mkFlow E[n] (Lη q) (phiM p₀) t
local notation "ηFlow" => etaGradFlow
@[simp] theorem etaGradFlow_zero (q p₀ : Δ[n]) : ηFlow q p₀ 0 = phiM p₀ := mkFlow_zero ..
/-- `etaGradFlow q p₀` stays inside `etaDomain n` for all `t ≥ 0`. -/
theorem etaGradFlow_mem_etaDomain (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (ht : 0 ≤ t) :
    ηFlow q p₀ t ∈ E[n] :=
  (mkFlow_spec ⟨isOpen_etaDomain n, cdEta hq, phiM_mem_etaDomain hp₀, compEta hq _⟩ ht).1
/-- `etaGradFlow q p₀` satisfies the two-sided ODE `η'(t) = -∇L_q(η(t))` for all `t ≥ 0`. -/
theorem etaGradFlow_hasDerivAt (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (ht : 0 ≤ t) :
    HasDerivAt (ηFlow q p₀) (-∇ (Lη q) (ηFlow q p₀ t)) t :=
  (mkFlow_spec ⟨isOpen_etaDomain n, cdEta hq, phiM_mem_etaDomain hp₀, compEta hq _⟩ ht).2
/-- `etaGradFlow q p₀` satisfies `IsGradFlowOn` on `etaDomain n` from `t₀ = 0`. -/
theorem etaGradFlow_isGradFlowOn (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) : GFlow (Lη q) E[n] 0 (phiM p₀)
    (ηFlow q p₀) := IsGradFlowOn.of_hasDerivAt (etaGradFlow_zero q p₀) fun _ ht ↦
  ⟨etaGradFlow_mem_etaDomain hq hp₀ ht, etaGradFlow_hasDerivAt hq hp₀ ht⟩
/-- Uniqueness on `[0, ∞)` of mixture-coordinate gradient flow solutions starting at `φ_m(p₀)`. -/
theorem etaGradFlow_eqOn {η : ℝ → 𝔼[n]} (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n])
    (hη : GFlow (Lη q) E[n] 0 (phiM p₀) η) : EqOn η (ηFlow q p₀) (Ici 0) :=
  uniqFlow (isOpen_etaDomain n) (cdEta hq) (compEta hq _) hη (etaGradFlow_isGradFlowOn hq hp₀)
/-- Canonical global exponential-coordinate gradient flow starting at `φ_e(p₀)`. -/
noncomputable def thetaGradFlow (q p₀ : Δ[n]) (t : ℝ) : 𝔼[n] := mkFlow univ (Lθ q) (phiE p₀) t
local notation "θFlow" => thetaGradFlow
@[simp] theorem thetaGradFlow_zero (q p₀ : Δ[n]) : θFlow q p₀ 0 = phiE p₀ := mkFlow_zero ..
/-- `thetaGradFlow q p₀` satisfies the two-sided ODE `θ'(t) = -∇L_q(θ(t))` for all `t ≥ 0`. -/
theorem thetaGradFlow_hasDerivAt (hq : q ∈ S[n]) (ht : 0 ≤ t) : HasDerivAt (θFlow q p₀)
    (-∇ (Lθ q) (θFlow q p₀ t)) t := (mkFlow_spec ⟨isOpen_univ, cdTheta hq, mem_univ _,
  compTheta hq _⟩ ht).2
/-- `thetaGradFlow q p₀` satisfies `IsGradFlowOn` on `Set.univ` from `t₀ = 0`. -/
theorem thetaGradFlow_isGradFlowOn (hq : q ∈ S[n]) : GFlow (Lθ q) univ 0 (phiE p₀) (θFlow q p₀) :=
  IsGradFlowOn.of_hasDerivAt (thetaGradFlow_zero q p₀) fun _ ht ↦
    ⟨mem_univ _, thetaGradFlow_hasDerivAt hq ht⟩
/-- Uniqueness on `[0, ∞)` of exponential-coordinate gradient flow solutions from `φ_e(p₀)`. -/
theorem thetaGradFlow_eqOn {θ : ℝ → 𝔼[n]} (hq : q ∈ S[n]) (hθ : GFlow (Lθ q) univ 0 (phiE p₀) θ) :
    EqOn θ (θFlow q p₀) (Ici 0) :=
  uniqFlow isOpen_univ (cdTheta hq) (compTheta hq _) hθ (thetaGradFlow_isGradFlowOn hq)
/-- Closed-form Fisher–Rao natural gradient trajectory `φ_m(q) + e^{-t} (φ_m(p₀) - φ_m(q))`. -/
noncomputable def natGradFlowEta (q p₀ : Δ[n]) (t : ℝ) : 𝔼[n] :=
  phiM q + exp (-t) • (phiM p₀ - phiM q)
theorem natGradFlowEta_def (q p₀ : Δ[n]) :
    natGradFlowEta q p₀ = fun t ↦ phiM q + exp (-t) • (phiM p₀ - phiM q) := by rfl
local notation "ngFlow" => natGradFlowEta
@[simp, grind =] theorem natGradFlowEta_apply (q p₀ : Δ[n]) (t : ℝ) (i : Fin n) :
    (ngFlow q p₀ t).ofLp i = q i.castSucc + exp (-t) * (p₀ i.castSucc - q i.castSucc) := by
  simp [natGradFlowEta_def]
@[simp] theorem natGradFlowEta_zero (q p₀ : Δ[n]) : ngFlow q p₀ 0 = phiM p₀ := by ext; simp
private lemma natGradFlowEta_comb (q p₀ : Δ[n]) (t : ℝ) : ngFlow q p₀ t = (1 - exp (-t)) • phiM q +
    exp (-t) • phiM p₀ := by rw [natGradFlowEta_def]; dsimp; module
/-- `natGradFlowEta q p₀` stays in `etaDomain n` for all `t ≥ 0`. -/
theorem natGradFlowEta_mem_etaDomain (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (ht : 0 ≤ t) :
    ngFlow q p₀ t ∈ E[n] :=
  natGradFlowEta_comb q p₀ t ▸ convex_etaDomain n (phiM_mem_etaDomain hq) (phiM_mem_etaDomain hp₀)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_pos _).le (sub_add_cancel 1 _)
/-- `natGradFlowEta q p₀` solves `η_ng'(t) = -natGradLqEta q (η_ng(t))` for all `t ≥ 0`. -/
theorem hasDerivAt_natGradFlowEta (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (ht : 0 ≤ t) :
    HasDerivAt (ngFlow q p₀) (-natGradLqEta q (ngFlow q p₀ t)) t := by
  rw [natGradLqEta_eq_sub hq (natGradFlowEta_mem_etaDomain hq hp₀ ht)]
  have hd : HasDerivAt (fun s : ℝ ↦ phiM q + exp (-s) • (phiM p₀ - phiM q))
      ((-exp (-t)) • (phiM p₀ - phiM q)) t := (by simpa using
    (((hasDerivAt_id t).fun_neg.exp).smul_const (phiM p₀ - phiM q)).const_add (phiM q))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [natGradFlowEta_def])
/-- Uniqueness on `[0, ∞)` of solutions to the natural gradient flow ODE in `etaDomain n`. -/
theorem natGradFlowEta_eqOn {η_ng : ℝ → 𝔼[n]} (hq : q ∈ S[n]) (h0 : η_ng 0 = phiM p₀)
    (hng : ∀ t ≥ 0, η_ng t ∈ E[n] ∧ HasDerivWithinAt η_ng (-natGradLqEta q (η_ng t)) (Ici 0) t) :
    EqOn η_ng (ngFlow q p₀) (Ici 0) := by
  set w : ℝ → 𝔼[n] := fun t ↦ exp t • (η_ng t - phiM q); intro t ht
  have hw_d (s) (hs : s ≥ 0) : HasDerivWithinAt w 0 (Ici 0) s := by
    have hd := (hng s hs).2.sub_const (phiM q); rw [natGradLqEta_eq_sub hq (hng s hs).1] at hd
    exact ((Real.hasDerivAt_exp s).hasDerivWithinAt.smul hd).congr_deriv
      (by simp only [neg_sub]; rw [← smul_add]; simp)
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs ↦ (hw_d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hw_d s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)
  simp only [w, exp_zero, one_smul, h0] at hconst; have hmul := congrArg (exp (-t) • ·) hconst
  simp only [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul] at hmul
  rw [natGradFlowEta_def]; dsimp; rw [← hmul, add_sub_cancel]
/-- Quadratic potential `f_q(η) = (1 / 2) ‖φ_m(q) - η‖²` for natural gradient in `E[n]`. -/
noncomputable def natGradQuadPotential (q : Δ[n]) (η : 𝔼[n]) : ℝ := (1 / 2 : ℝ) * ‖phiM q - η‖ ^ 2
theorem natGradQuadPotential_def (q : Δ[n]) (η : 𝔼[n]) :
    natGradQuadPotential q η = (1 / 2 : ℝ) * ‖phiM q - η‖ ^ 2 := by rfl
/-- On `etaDomain n`, `∇ (natGradQuadPotential q)` coincides with `natGradLqEta q`. -/
theorem gradient_natGradQuadPotential_eq_natGradLqEta {η : 𝔼[n]} (hq : q ∈ S[n]) (hη : η ∈ E[n]) :
    ∇ (natGradQuadPotential q) η = natGradLqEta q η := by
  have hsq := (TauCeti.hasGradientAt_norm_sq_sub (phiM q) η).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rw [(show HasGradientAt (natGradQuadPotential q) (η - phiM q) η from
    hasGradientAt_iff_hasFDerivAt.mpr <| (hsq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      by simp [natGradQuadPotential_def, norm_sub_rev])).congr_fderiv
        (by ext v; simp [toDual_apply_apply])).gradient, natGradLqEta_eq_sub hq hη]
private lemma lqMin (hq : q ∈ S[n]) {y} (hy : y ∈ E[n]) : Lη q (phiM q) ≤ Lη q y := by
  rw [lossLqEta_phiM_self hq, lossLqEta_def]; exact simplexKL_nonneg hq (phiMInv_mem_openSimplex hy)
private lemma lqPos (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (h : p₀ ≠ q) : 0 < Lη q (phiM p₀) := by
  rw [lossLqEta_def, phiMInv_phiM hp₀]; exact simplexKL_pos_of_ne hq hp₀ h.symm
private lemma eta_decay (hq : q ∈ S[n]) {η : ℝ → 𝔼[n]} (hm : 0 < m) (hH : ∀ y ∈ sublvl E[n] (Lη q)
    (Lη q x₀), (hess (Lη q) y - m • 1).PosSemidef ∧ (L • 1 - hess (Lη q) y).PosSemidef)
    (hflow : GFlow (Lη q) E[n] t₀ x₀ η) (ht : t ≥ t₀) : Lη q x₀ * exp (-2 * L * (t - t₀)) ≤
      Lη q (η t) ∧ Lη q (η t) ≤ Lη q x₀ * exp (-2 * m * (t - t₀)) := by
  simpa [lossLqEta_phiM_self hq] using (prop_exp_decay_rate_gen (isOpen_etaDomain n) (cdEta hq)
    (phiM_mem_etaDomain hq) (fun _ hy ↦ lqMin hq hy) hm
    ((convexOn_lossLqEta hq).convex_le _) hH hflow).2 t ht
private lemma deriv2_line_hess {x v : 𝔼[n]} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) :
    deriv^[2] (fun s : ℝ ↦ f (x + s • v)) 0 = v.ofLp ⬝ᵥ (hess f x *ᵥ v.ofLp) := by
  have hd1 : deriv (fun s : ℝ ↦ f (x + s • v)) =ᶠ[𝓝 0] fun s ↦ ⟪∇ f (x + s • v), v⟫_ℝ :=
    ((hU.preimage (by fun_prop : Continuous fun s : ℝ ↦ x + s • v)).eventually_mem
      (by simpa using hx)).mono fun _ hs ↦ (line_deriv12 hU hf hs).1.deriv
  have hd2 := (line_deriv12 (v := v) hU hf (by simpa using hx : x + (0 : ℝ) • v ∈ U)).2
  simp only [zero_smul, add_zero] at hd2
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, hd2.deriv]
/-- Unit-direction KL curvature at `q` is `< 1` in `θ` and `> 1` in `η` coordinates. -/
theorem local_curvature_sandwich_at_opt (hq : q ∈ S[n]) {v : 𝔼[n]} (hv : ‖v‖ = 1) :
    deriv^[2] (fun s : ℝ ↦ Lθ q (phiE q + s • v)) 0 < 1 ∧
      1 < deriv^[2] (fun s : ℝ ↦ Lη q (phiM q + s • v)) 0 := by
  obtain ⟨hv_ne, hv2⟩ := unit_ofLp hv; rw [deriv2_line_hess isOpen_univ (cdTheta hq)
    (mem_univ (phiE q)), deriv2_line_hess (isOpen_etaDomain n) (cdEta hq) (phiM_mem_etaDomain hq)]
  have hθ := (posDef_one_sub_hessianMat_lossLqTheta hq (phiE q)).dotProduct_mulVec_pos hv_ne
  have hη := (posDef_hessianMat_lossLqEta_at_opt_sub_one hq).dotProduct_mulVec_pos hv_ne
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hv2] at hθ hη
  exact ⟨by linarith, by linarith⟩
variable [NeZero n]
private lemma local_eta_bounds (hq : q ∈ S[n]) :
    ∃ δ > 0, ∀ x₀ ∈ E[n], Lη q x₀ < δ → ∃ m_η L_η : ℝ, 1 < m_η ∧ m_η ≤ L_η ∧
      ∀ y ∈ sublvl E[n] (Lη q) (Lη q x₀),
        (hess (Lη q) y - m_η • 1).PosSemidef ∧ (L_η • 1 - hess (Lη q) y).PosSemidef := by
  let M : E[n] → Matrix (Fin n) (Fin n) ℝ := fun y ↦ hess (Lη q) y.1 - 1
  have hM : Continuous M := ((contOn_hess (isOpen_etaDomain n) (cdEta hq))
    |>.comp_continuous continuous_subtype_val Subtype.prop).sub continuous_const
  have hH (y : E[n]) : (M y).IsHermitian := (isHermitian_hessianMat
    ((cdEta hq).contDiffAt ((isOpen_etaDomain n).mem_nhds y.2))).sub Matrix.isHermitian_one
  let y₀ : E[n] := ⟨phiM q, phiM_mem_etaDomain hq⟩; obtain ⟨ε, hε, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (((cont_min_max_eig hM hH).1.continuousAt
      (x := y₀)).eventually (Ioi_mem_nhds ((hH y₀).posDef_iff_minEigenvalue_pos.mp
      (posDef_hessianMat_lossLqEta_at_opt_sub_one hq))))
  refine ⟨(1 / 2 : ℝ) * ε ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hε), fun x₀ hx₀ hloss ↦ ?_⟩
  obtain ⟨m_η, L_η, hmL, hbounds, _, hgt1, _⟩ :=
    eigBnds (isOpen_etaDomain n) (cdEta hq) (compEta hq _) ⟨x₀, hx₀, le_rfl⟩ fun _ hy ↦ hy.1
  refine ⟨m_η, L_η, hgt1 1 fun y hy ↦ ?_, hmL, hbounds⟩
  have hpin := half_norm_phiM_sub_sq_le_simplexKL hq (phiMInv_mem_openSimplex hy.1)
  rw [← lossLqEta_def, phiM_phiMInv] at hpin; have hdist : dist (⟨y, hy.1⟩ : E[n]) y₀ ≤ ε := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]; nlinarith [norm_nonneg (phiM q - y), hy.2]
  simpa [M, one_smul] using (hH ⟨y, hy.1⟩).posDef_iff_minEigenvalue_pos.mpr (hball hdist)
/-- Local fast exponential convergence (`T = 0`, `m_η > 1`) of mixture gradient flows near `q`. -/
theorem conv_analysis_eta_local (hq : q ∈ S[n]) :
    ∃ δ > 0, ∀ p₀ ∈ S[n], p₀ ≠ q → Lη q (phiM p₀) < δ → ∀ η, GFlow (Lη q) E[n] 0 (phiM p₀) η →
      ∃ m_η L_η c_η : ℝ, 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ ∀ t ≥ 0,
        c_η * exp (-2 * L_η * t) ≤ Lη q (η t) ∧ Lη q (η t) ≤ c_η * exp (-2 * m_η * t) ∧
        c_η * exp (-2 * m_η * t) ≤ c_η * exp (-2 * t) := by
  obtain ⟨δ, hδ, hloc⟩ := local_eta_bounds hq; refine ⟨δ, hδ, fun p₀ hp₀ hp₀q hsmall η hη ↦ ?_⟩
  obtain ⟨m_η, L_η, hm1, hmL, hH⟩ := hloc (phiM p₀) (phiM_mem_etaDomain hp₀) hsmall
  have hc := lqPos hq hp₀ hp₀q; refine ⟨m_η, L_η, Lη q (phiM p₀), hm1, hmL, hc, fun t ht ↦ ?_⟩
  have hdt := eta_decay hq (zero_lt_one.trans hm1) hH hη ht; rw [sub_zero] at hdt
  exact ⟨hdt.1, hdt.2, mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc.le⟩
/-- Asymptotic fast exponential convergence (`m_η > 1` for `t ≥ T > 0`) in mixture coordinates. -/
theorem conv_analysis_eta (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) {η : ℝ → 𝔼[n]}
    (hη : GFlow (Lη q) E[n] 0 (phiM p₀) η) :
    ∃ m_η L_η c_η cBar_η T : ℝ, 0 < T ∧ 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ 0 < cBar_η ∧ ∀ t ≥ T,
      c_η * exp (-2 * L_η * t) ≤ Lη q (η t) ∧ Lη q (η t) ≤ cBar_η * exp (-2 * m_η * t) ∧
      cBar_η * exp (-2 * m_η * t) ≤ cBar_η * exp (-2 * t) := by
  obtain ⟨δ, hδ, hloc⟩ := local_eta_bounds hq; obtain ⟨m₀, _, _, hH₀, hm₀p, _, _⟩ :=
    eigBnds (isOpen_etaDomain n) (cdEta hq) (compEta hq _) ⟨phiM p₀, phiM_mem_etaDomain hp₀, le_rfl⟩
      fun _ hy ↦ hy.1
  have hm₀ : 0 < m₀ := hm₀p fun _ hy ↦ posDef_hessianMat_lossLqEta hq hy.1
  have htend0 : Tendsto (fun t : ℝ ↦ Lη q (phiM p₀) * exp (-2 * m₀ * t)) atTop (𝓝 0) :=
    (by simpa [Function.comp_def] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * m₀ < 0))).const_mul _)
  obtain ⟨T₀, hT₀⟩ := (tendsto_order.mp htend0).2 δ hδ |>.exists_forall_of_atTop
  set T : ℝ := max T₀ 1; have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hT_dec := eta_decay hq hm₀ hH₀ hη hT_pos.le; rw [sub_zero] at hT_dec
  have hηT_pos := (mul_pos (lqPos hq hp₀ hp₀q) (exp_pos _)).trans_le hT_dec.1
  obtain ⟨m_η, L_η, hm1, hmL, hHT⟩ := hloc (η T) (hη.2 T hT_pos.le).1
    (hT_dec.2.trans_lt (hT₀ T (le_max_left T₀ 1)))
  have hcBar_pos : 0 < Lη q (η T) * exp (2 * m_η * T) := mul_pos hηT_pos (exp_pos _)
  refine ⟨m_η, L_η, Lη q (η T) * exp (2 * L_η * T), Lη q (η T) * exp (2 * m_η * T),
    T, hT_pos, hm1, hmL, mul_pos hηT_pos (exp_pos _), hcBar_pos, fun t ht ↦ ?_⟩
  have hdt := eta_decay hq (zero_lt_one.trans hm1) hHT (hη.shift_init hT_pos.le) ht
  have hexp (r : ℝ) : Lη q (η T) * exp (2 * r * T) * exp (-2 * r * t) =
      Lη q (η T) * exp (-2 * r * (t - T)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
  exact ⟨(hexp L_η) ▸ hdt.1, (hexp m_η) ▸ hdt.2,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hcBar_pos.le⟩
/-- Global slow exponential convergence (`0 < 2 m_θ ≤ 2 L_θ < 2`) in exponential coordinates. -/
theorem conv_analysis_theta (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) {θ : ℝ → 𝔼[n]}
    (hθ : GFlow (Lθ q) univ 0 (phiE p₀) θ) : ∃ m_θ L_θ c_θ : ℝ, 0 < m_θ ∧ m_θ ≤ L_θ ∧ L_θ < 1 ∧
      0 < c_θ ∧ ∀ t ≥ 0, c_θ * exp (-2 * t) ≤ c_θ * exp (-2 * L_θ * t) ∧
      c_θ * exp (-2 * L_θ * t) ≤ Lθ q (θ t) ∧ Lθ q (θ t) ≤ c_θ * exp (-2 * m_θ * t) := by
  obtain ⟨m_θ, L_θ, hmL, hH, hmp, _, hlt1⟩ := eigBnds isOpen_univ (cdTheta hq)
    (compTheta hq _) ⟨phiE p₀, mem_univ _, le_rfl⟩ fun _ _ ↦ mem_univ _
  have hm_pos : 0 < m_θ := hmp fun x _ ↦ posDef_hessianMat_lossLqTheta hq x
  have hL_lt1 : L_θ < 1 := hlt1 1 fun x _ ↦ by
    simpa [one_smul] using posDef_one_sub_hessianMat_lossLqTheta hq x
  have hc_pos : 0 < Lθ q (phiE p₀) := by
    rw [lossLqTheta_def, phiEInv_phiE hp₀]; exact simplexKL_pos_of_ne hq hp₀ hp₀q.symm
  have hmin (y) (_ : y ∈ (univ : Set 𝔼[n])) : Lθ q (phiE q) ≤ Lθ q y := by
    rw [lossLqTheta_phiE_self hq, lossLqTheta_def]
    exact simplexKL_nonneg hq (phiEInv_mem_openSimplex y)
  have hdec := (prop_exp_decay_rate_gen isOpen_univ (cdTheta hq) (mem_univ (phiE q)) hmin hm_pos
    ((convexOn_lossLqTheta hq).convex_le _) hH hθ).2
  refine ⟨m_θ, L_θ, Lθ q (phiE p₀), hm_pos, hmL, hL_lt1, hc_pos, fun t ht ↦ ?_⟩
  have hdt := hdec t ht; simp only [lossLqTheta_phiE_self hq, sub_zero] at hdt
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc_pos.le, hdt.1, hdt.2⟩
/-- Exact rate-`2` exponential sandwich `c₁ e^{-2t} ≤ L_q(η_ng(t)) ≤ c₂ e^{-2t}`. -/
theorem conv_analysis_natGrad (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) {η_ng : ℝ → 𝔼[n]}
    (hng : η_ng 0 = phiM p₀ ∧ ∀ t ≥ 0, η_ng t ∈ E[n] ∧
      HasDerivWithinAt η_ng (-natGradLqEta q (η_ng t)) (Ici 0) t) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t ≥ 0, c₁ * exp (-2 * t) ≤ Lη q (η_ng t) ∧ Lη q (η_ng t) ≤ c₂ * exp (-2 * t) := by
  have heq := natGradFlowEta_eqOn hq hng.1 hng.2; set S₀ := sublvl E[n] (Lη q) (Lη q (phiM p₀))
  have hS₀_conv : Convex ℝ S₀ := (convexOn_lossLqEta hq).convex_le _
  have hqS₀ : phiM q ∈ S₀ := ⟨phiM_mem_etaDomain hq, lqMin hq (phiM_mem_etaDomain hp₀)⟩
  obtain ⟨m_bar, L_bar, hmL, hH, hmp, _, _⟩ := eigBnds (isOpen_etaDomain n) (cdEta hq)
    (compEta hq _) ⟨phiM p₀, phiM_mem_etaDomain hp₀, le_rfl⟩ fun _ hy ↦ (mem_sublevelOn_iff.mp hy).1
  have hm_pos : 0 < m_bar := hmp fun _ hy ↦ posDef_hessianMat_lossLqEta hq hy.1
  have hnorm_pos : 0 < ‖phiM p₀ - phiM q‖ ^ 2 := sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp₀q (injOn_phiM n hp₀ hq h)))
  refine ⟨(m_bar / 2) * ‖phiM p₀ - phiM q‖ ^ 2, (L_bar / 2) * ‖phiM p₀ - phiM q‖ ^ 2,
    by positivity, by nlinarith, fun t ht ↦ ?_⟩
  have hmem_t : ngFlow q p₀ t ∈ S₀ := natGradFlowEta_comb q p₀ t ▸
    hS₀_conv hqS₀ ⟨phiM_mem_etaDomain hp₀, le_rfl⟩
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (exp_pos _).le (sub_add_cancel 1 _)
  have hquad := quad_sandwich_of_hessianMat_bounds (isOpen_etaDomain n) (cdEta hq)
    (fun _ hy ↦ (mem_sublevelOn_iff.mp hy).1) hS₀_conv hqS₀
    (by rw [gradient_lossLqEta hq (phiM_mem_etaDomain hq), sub_self, map_zero, neg_zero]) hH hmem_t
  have hnsq : ‖ngFlow q p₀ t - phiM q‖ ^ 2 = exp (-2 * t) * ‖phiM p₀ - phiM q‖ ^ 2 := by
    rw [natGradFlowEta_def]; dsimp; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (exp_pos _).le, mul_pow, ← exp_nat_mul]; congr 2; ring
  rw [lossLqEta_phiM_self hq, sub_zero, hnsq] at hquad
  rw [heq ht]; exact ⟨by linarith [hquad.1], by linarith [hquad.2]⟩
/-- Specialization of `conv_analysis_eta` to `etaGradFlow q p₀`. -/
theorem conv_analysis_eta_flow (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) :
    ∃ m_η L_η c_η cBar_η T : ℝ, 0 < T ∧ 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ 0 < cBar_η ∧ ∀ t ≥ T,
      c_η * exp (-2 * L_η * t) ≤ Lη q (ηFlow q p₀ t) ∧ Lη q (ηFlow q p₀ t) ≤
        cBar_η * exp (-2 * m_η * t) ∧ cBar_η * exp (-2 * m_η * t) ≤ cBar_η * exp (-2 * t) :=
  conv_analysis_eta hq hp₀ hp₀q (etaGradFlow_isGradFlowOn hq hp₀)
/-- Specialization of `conv_analysis_eta_local` to `etaGradFlow q p₀`. -/
theorem conv_analysis_eta_local_flow (hq : q ∈ S[n]) : ∃ δ > 0, ∀ p₀ ∈ S[n], p₀ ≠ q →
    Lη q (phiM p₀) < δ → ∃ m_η L_η c_η : ℝ, 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ ∀ t ≥ 0,
      c_η * exp (-2 * L_η * t) ≤ Lη q (ηFlow q p₀ t) ∧ Lη q (ηFlow q p₀ t) ≤
        c_η * exp (-2 * m_η * t) ∧ c_η * exp (-2 * m_η * t) ≤ c_η * exp (-2 * t) :=
  let ⟨δ, hδ, hloc⟩ := conv_analysis_eta_local hq
  ⟨δ, hδ, fun p₀ hp₀ hp₀q hs ↦ hloc p₀ hp₀ hp₀q hs _ (etaGradFlow_isGradFlowOn hq hp₀)⟩
/-- Specialization of `conv_analysis_theta` to `thetaGradFlow q p₀`. -/
theorem conv_analysis_theta_flow (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) :
    ∃ m_θ L_θ c_θ : ℝ, 0 < m_θ ∧ m_θ ≤ L_θ ∧ L_θ < 1 ∧ 0 < c_θ ∧ ∀ t ≥ 0,
      c_θ * exp (-2 * t) ≤ c_θ * exp (-2 * L_θ * t) ∧ c_θ * exp (-2 * L_θ * t) ≤
        Lθ q (θFlow q p₀ t) ∧ Lθ q (θFlow q p₀ t) ≤ c_θ * exp (-2 * m_θ * t) :=
  conv_analysis_theta hq hp₀ hp₀q (thetaGradFlow_isGradFlowOn hq)
/-- Specialization of `conv_analysis_natGrad` to `natGradFlowEta q p₀`. -/
theorem conv_analysis_natGrad_flow (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ 0, c₁ * exp (-2 * t) ≤ Lη q (ngFlow q p₀ t) ∧
      Lη q (ngFlow q p₀ t) ≤ c₂ * exp (-2 * t) :=
  conv_analysis_natGrad hq hp₀ hp₀q ⟨natGradFlowEta_zero q p₀, fun _ ht ↦
    ⟨natGradFlowEta_mem_etaDomain hq hp₀ ht,
      (hasDerivAt_natGradFlowEta hq hp₀ ht).hasDerivWithinAt⟩⟩
/-- Combined convergence comparison for `etaGradFlow`, `thetaGradFlow`, and `natGradFlowEta`. -/
theorem theom_conv_analysis (hq : q ∈ S[n]) (hp₀ : p₀ ∈ S[n]) (hp₀q : p₀ ≠ q) :
    (∃ m_η L_η c_η cBar_η T : ℝ, 0 < T ∧ 1 < m_η ∧ m_η ≤ L_η ∧ 0 < c_η ∧ 0 < cBar_η ∧ ∀ t ≥ T,
      c_η * exp (-2 * L_η * t) ≤ Lη q (ηFlow q p₀ t) ∧ Lη q (ηFlow q p₀ t) ≤
        cBar_η * exp (-2 * m_η * t) ∧ cBar_η * exp (-2 * m_η * t) ≤ cBar_η * exp (-2 * t)) ∧
    (∃ m_θ L_θ c_θ : ℝ, 0 < m_θ ∧ m_θ ≤ L_θ ∧ L_θ < 1 ∧ 0 < c_θ ∧ ∀ t ≥ 0,
      c_θ * exp (-2 * t) ≤ c_θ * exp (-2 * L_θ * t) ∧ c_θ * exp (-2 * L_θ * t) ≤
        Lθ q (θFlow q p₀ t) ∧ Lθ q (θFlow q p₀ t) ≤ c_θ * exp (-2 * m_θ * t)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ 0, c₁ * exp (-2 * t) ≤ Lη q (ngFlow q p₀ t) ∧
      Lη q (ngFlow q p₀ t) ≤ c₂ * exp (-2 * t)) :=
  ⟨conv_analysis_eta_flow hq hp₀ hp₀q, conv_analysis_theta_flow hq hp₀ hp₀q,
    conv_analysis_natGrad_flow hq hp₀ hp₀q⟩
end Papers.arxiv_2504_19259

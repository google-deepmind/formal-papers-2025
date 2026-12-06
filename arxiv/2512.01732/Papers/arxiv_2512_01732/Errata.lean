module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2512_01732.ScaffoldNetwork
public import Papers.arxiv_2512_01732.StochasticBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Compiled-Source Statement Discrepancies and Genuine-Carrier Counterexamples

Collegial verification of six statement discrepancies in the compiled source of Yan Huang,
Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified Spatio-Temporal
Gradient Tracking Method* (`arXiv:2512.01732v1`), documented in
`README.md#formalization-notes`:

1. `errata_thm_sc_squared_lyapunov`: Theorem 1 (`\label{Thm_sc}`, eq. `\label{Eq_thm_sc_conv}`)
   writes squared norms `𝔼[‖V_{(r+1)τ}‖²]` and `𝔼[‖V_{rτ}‖²]` of the already-quadratic Lyapunov
   functional `V_k` against an `O(σ²)` noise floor, whereas quartic moments grow as `σ⁴`.
2. `errata_lem_opt_gap_grad_sub`: Lemma 4 writes `-γ τ 𝔼[f(x̄) - ∇f(x*)]`
   instead of `-γ τ 𝔼[f(x̄) - f(x*)]`, violating nonnegativity on shifted strongly convex
   quadratics even in dimension `1`.
3. `errata_thm_nc_stackedGrad_lhs`: Theorem 2 (`\label{Thm_nc}`, eq. `\label{Eq_thm_nc_conv}`)
   places the stacked gradient `(n R)⁻¹ ∑ 𝔼[‖∇F(1 x̄_{rτ})‖²]` on the left-hand side instead of
   the global gradient `R⁻¹ ∑ 𝔼[‖∇f(x̄_{rτ})‖²]`, which fails on heterogeneous consensus problems.
4. `errata_thm_nc_nonconsensus_init`: Theorem 2 (`\label{Thm_nc}`, eq. `\label{Eq_thm_nc_conv}`)
   omits the initial consensus deviation `𝔼[‖X_0 - 1 x̄_0‖²]` from the right-hand side without
   assuming consensus initialization, failing even on homogeneous smooth objectives.
5. `errata_scaffold_partial_tracking_identity`: Section 3.2 (`main_arXiv.tex:559-571`) states
   for `Scaffold⁺` with `γ_c = 1` and `s < n` that the all-node tracking expectation equals
   `(s / n)` times the gradient expectation at every round `r`, which fails at `r = 1` even when
   `c_0 = 0`, `c_{i,0} = 0`, and `y_{i,0} = 0` outside `S_0` (where `r = 0` holds).
6. `errata_thm_nc_comm_unscaled_delta`: Theorem 2 (`\label{Thm_nc}`, eq. `\label{Eq_thm_nc_comm}`,
   `main_arXiv.tex:702-709`) omits the initial suboptimality factor `Δf = f(x̄_0) - f*` from the
   `O(·)` bracket while placing `(f(x̄_0) - f*)⁻¹` inside `C₀`, failing for any universal constant
   as `Δf` grows even with `Υ_0 = 0` (`C₀ = 0`).

Every counterexample constructs a genuine `ST-GT` or `Scaffold⁺` trajectory satisfying all
standing and local assumptions under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Causal `τ = 1` Trajectory and Shared Assumption Helpers -/

private noncomputable def oneStepPair {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 => (X₀, stackedGrad gradF X₀ + ξ 0)
  | k + 1 =>
    let p := oneStepPair γ W gradF X₀ ξ k
    let xNext := Matrix.kronIdMap (W k) (p.1 - γ • p.2)
    (xNext,
     Matrix.kronIdMap (W k) p.2 + (stackedGrad gradF xNext + ξ (k + 1)) -
       (stackedGrad gradF p.1 + ξ k))

private noncomputable def oneStepX {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  (oneStepPair γ W gradF X₀ ξ k).1

private noncomputable def oneStepY {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  (oneStepPair γ W gradF X₀ ξ k).2

private noncomputable def oneStepG {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (W : ℕ → Matrix ι ι ℝ) (gradF : ι → E → E)
    (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) (k : ℕ) :
    PiLp 2 fun _ : ι ↦ E :=
  stackedGrad gradF (oneStepX γ W gradF X₀ ξ k) + ξ k

private lemma oneStep_eq_stgt {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : γ ≠ 0) (W : ℕ → Matrix ι ι ℝ)
    (gradF : ι → E → E) (X₀ : PiLp 2 fun _ : ι ↦ E) (ξ : ℕ → PiLp 2 fun _ : ι ↦ E) :
    (∀ k,
      oneStepX γ W gradF X₀ ξ k = stgtX 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) k ∧
      oneStepY γ W gradF X₀ ξ k = stgtY 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) k) ∧
    IsSTGTSeq 1 γ W (oneStepX γ W gradF X₀ ξ) (oneStepY γ W gradF X₀ ξ)
      (oneStepG γ W gradF X₀ ξ) := by
  have heq : ∀ k,
      oneStepX γ W gradF X₀ ξ k = stgtX 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) k ∧
      oneStepY γ W gradF X₀ ξ k = stgtY 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) k := by
    intro k
    induction k with
    | zero =>
      simp [oneStepX, oneStepY, oneStepG, oneStepPair]
    | succ k ih =>
      have hp := stgtPair_succ 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) k
      simp only [Nat.div_one, mul_one, stgtStep_def, Nat.mod_one, ↓reduceIte, Nat.cast_one,
        one_mul, Finset.range_one, Finset.sum_singleton, add_zero, one_smul, inv_one,
        ← ih.1, ← ih.2, sub_self, zero_add, inv_smul_smul₀ hγ] at hp
      exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  refine ⟨heq, ?_⟩
  have hrec := isSTGTSeq_stgtRec (le_rfl : 1 ≤ 1) γ W X₀ (oneStepG γ W gradF X₀ ξ)
  rwa [show stgtX 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) = oneStepX γ W gradF X₀ ξ from
        funext fun k ↦ (heq k).1.symm,
       show stgtY 1 γ W X₀ (oneStepG γ W gradF X₀ ξ) = oneStepY γ W gradF X₀ ξ from
        funext fun k ↦ (heq k).2.symm] at hrec

private lemma hasGraphMixing_const_avgMatrix {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω}
    (hfil : ∀ r, ℱ r ≤ preMix r ∧ preMix r ≤ ℱ (r + 1)) :
    HasGraphMixing μ 0 ℱ preMix 1 (fun _ _ ↦ completeConsensus ι) := by
  have hcomap : MeasurableSpace.comap (fun _ : Ω ↦ completeConsensus ι) inferInstance ≤ ⊥ := by
    intro s ⟨t, _, ht⟩
    rw [← ht]
    by_cases h : completeConsensus ι ∈ t <;> simp [h]
  refine hasGraphMixing_iff.mpr ⟨le_rfl, zero_lt_one, ?_, fun _ ↦ measurable_const,
    fun r ↦ indep_of_indep_of_le_left (indep_bot_left (preMix r)) hcomap,
    fun _ _ ↦ Matrix.IsBalancedConsensus.completeConsensus, ?_, ?_⟩
  · intro r; simpa using hfil r
  · intro _; simp [Matrix.spectralNorm_zero]
  · intro _; simp [Matrix.spectralNorm_zero]

private def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma isStochasticGrad_dirac_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (W : ℕ → Matrix ι ι ℝ)
    (gradF : ι → E → E) (X₀ : PiLp 2 fun _ : ι ↦ E) :
    IsStochasticGrad (Measure.dirac ()) unitFiltration (fun _ ↦ inferInstance) 1 gradF 0
      (fun k _ ↦ oneStepX γ W gradF X₀ (fun _ ↦ 0) k)
      (fun k _ ↦ oneStepG γ W gradF X₀ (fun _ ↦ 0) k) := by
  refine isStochasticGrad_iff.mpr ⟨le_rfl, fun _ ↦ stronglyMeasurable_const,
    fun _ _ _ ↦ stronglyMeasurable_const, ?_, ?_, ?_, ?_⟩
  · intro k; simp [oneStepG]
  · intro k
    rw [show (fun _ : Unit ↦ oneStepG γ W gradF X₀ (fun _ ↦ 0) k -
          stackedGrad gradF (oneStepX γ W gradF X₀ (fun _ ↦ 0) k)) =
        (0 : Unit → PiLp 2 fun _ : ι ↦ E) by ext _ i; simp [oneStepG], condExp_zero]
  · intro k i; simp [oneStepG]
  · intro k i j _; simp [oneStepG]

private lemma hasLipschitzGrad_shifted_sq (a c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2 + c) (fun x : ℝ ↦ x - a) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ (z - a) ^ 2 / 2 + c) (x - a) x := by
      convert (((hasDerivAt_id x).sub_const a).pow 2 |>.div_const 2).add_const c using 1
      · ext z; simp
      · simp
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  · rw [show (x - a) - (y - a) = x - y by ring, one_mul]

private lemma strongConvexOn_shifted_sq (a c : ℝ) :
    StrongConvexOn univ 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2 + c) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hv : v = 1 - u := by linarith
  subst hv
  linarith [show u * ((x - a) ^ 2 / 2 + c) + (1 - u) * ((y - a) ^ 2 / 2 + c) -
      u * (1 - u) * (1 / 2 * (x - y) ^ 2) - ((u * x + (1 - u) * y - a) ^ 2 / 2 + c) = 0 by ring]

private lemma hasLipschitzGrad_one_sub_cos :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ 1 - Real.cos x) Real.sin := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ 1 - Real.cos z) (- -Real.sin x) x :=
      (Real.hasDerivAt_cos x).const_sub 1
    rw [neg_neg] at hd
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  · simpa [one_mul, dist_eq_norm] using Real.lipschitzWith_sin.dist_le_mul x y

/-! ### 2. Counterexample 1: Theorem 1 Squared Lyapunov Expectation vs. Quadratic Noise Floor -/

private noncomputable def boolProb : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_boolProb : IsProbabilityMeasure boolProb := by
  refine ⟨?_⟩
  simp only [boolProb, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_boolProb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Bool → F) :
    ∫ ω, g ω ∂boolProb = (2 : ℝ)⁻¹ • (g true + g false) := by
  let _ : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal : ∀ b : Bool, boolProb.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
    simp [Measure.real, boolProb]
  rw [hreal true, hreal false, smul_add]

private lemma stronglyMeasurable_top_bool {F : Type*} [TopologicalSpace F] (g : Bool → F) :
    StronglyMeasurable[⊤] g := by
  have hg : g = fun b ↦ if b ∈ ({true} : Set Bool) then g true else g false := by
    ext b; cases b <;> simp
  rw [hg]
  exact stronglyMeasurable_const.ite trivial stronglyMeasurable_const

private lemma stronglyMeasurable_bool {F : Type*} [TopologicalSpace F] (g : Bool → F) :
    StronglyMeasurable g := by
  have hg : g = fun b ↦ if b ∈ ({true} : Set Bool) then g true else g false := by
    ext b; cases b <;> simp
  rw [hg]
  exact stronglyMeasurable_const.ite (MeasurableSet.singleton true) stronglyMeasurable_const

private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' _ := le_top

/-- **Theorem 1 statement discrepancy** (`main_arXiv.tex` lines 660–664, eq. `Eq_thm_sc_conv`):
for **any** noise-floor constants `C₁, C₂ : ℝ`, there exists a valid `2`-node strongly convex
smooth stochastic `ST-GT` instance (`τ = 1`, `μ = L = 1`, `ρ = 0`, `γ = 1 / 500`, `X_0 = 0`, and
two-point Rademacher gradient noise `±σ` on `Bool` under `(2 : ℝ≥0∞)⁻¹ • Measure.count`)
satisfying all assumptions of Theorem 1 such that `𝔼[|V_1|²]` strictly exceeds the literal
right-hand side of eq. `(Eq_thm_sc_conv)` at `r = 0`. -/
theorem errata_thm_sc_squared_lyapunov (C₁ C₂ : ℝ) :
    let τ : ℕ := 1
    let μ_sc : ℝ := 1
    let L : ℝ := 1
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 500
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let gradF : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let W : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ completeConsensus (Fin 2)
    let c_x : ℝ := 80 * γ * (τ : ℝ) * L / ((Fintype.card (Fin 2) : ℝ) * (1 - ρ))
    let c_y : ℝ := 3556 * γ ^ 3 * (τ : ℝ) ^ 3 * L / ((Fintype.card (Fin 2) : ℝ) * (1 - ρ) ^ 3)
    ∃ (σ : ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (preMix : ℕ → MeasurableSpace Bool) (X Y G : ℕ → Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ)
      (_hP : IsProbabilityMeasure P) (hμ : 0 < μ_sc) (hL : 0 < L)
      (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
      (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)),
      1 ≤ τ ∧ 0 < γ ∧ γ ≤ (1 - ρ) ^ 2 / (439 * (τ : ℝ) * L) ∧ 0 < σ ∧
      X 0 = 0 ∧ StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω,
        (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
              Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
        IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      (let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
       let V : ℕ → Bool → ℝ := fun k ω ↦
         ‖agentMean (X k ω) - xstar‖ ^ 2 +
           c_x * ‖X k ω - consensusVec (Fin 2) (agentMean (X k ω))‖ ^ 2 +
           c_y * ‖upsilon gradF (X k ω) (Y k ω) (G k ω)‖ ^ 2
       (1 - min (μ_sc * γ / 2) ((1 - ρ) / 8)) * ∫ ω, |V 0 ω| ^ 2 ∂P +
         C₁ * γ ^ 2 * (τ : ℝ) * (σ ^ 2 / (Fintype.card (Fin 2) : ℝ)) +
         C₂ * (γ ^ 3 * (τ : ℝ) ^ 2 * L / (1 - ρ) ^ 3) * σ ^ 2 <
         ∫ ω, |V (1 * τ) ω| ^ 2 ∂P) := by
  intro τ μ_sc L ρ γ f gradF P W c_x c_y
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_boolProb
  have hμ : 0 < μ_sc := zero_lt_one
  have hL : 0 < L := zero_lt_one
  have hconv : ∀ i : Fin 2, StrongConvexOn univ μ_sc (f i) := fun _ ↦ by
    simpa [f, μ_sc] using strongConvexOn_shifted_sq 0 0
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradF i) := fun _ ↦ by
    simpa [f, gradF, L] using hasLipschitzGrad_shifted_sq 0 0
  let K : ℝ := |C₁| * γ ^ 2 + |C₂| * γ ^ 3
  let σ : ℝ := max 1 (16 * K / γ ^ 4 + 1)
  have hσ_ge_one : 1 ≤ σ := le_max_left _ _
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge_one
  let ξ : ℕ → Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ
    | 0, ω => WithLp.toLp 2 fun i ↦ if i = 0 then (if ω then σ else -σ) else 0
    | _ + 1, _ => 0
  let X : ℕ → Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ oneStepX γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  let Y : ℕ → Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ oneStepY γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  let G : ℕ → Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k ω ↦ oneStepG γ (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω) k
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hstgt : ∀ ω,
      (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
            Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
      IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω) :=
    fun ω ↦ oneStep_eq_stgt hγ_pos.ne' (fun r ↦ W r ω) gradF 0 (fun j ↦ ξ j ω)
  have hX0 : X 0 = 0 := by ext ω i; simp [X, oneStepX, oneStepPair]
  have hmix : HasGraphMixing P ρ boolFiltration (fun _ ↦ ⊤) τ W :=
    hasGraphMixing_const_avgMatrix fun _ ↦ ⟨le_top, le_rfl⟩
  have hP_eq : P = boolProb := rfl
  have hgrad : IsStochasticGrad P boolFiltration (fun _ ↦ ⊤) τ gradF σ X G := by
    refine isStochasticGrad_iff.mpr ⟨hσ_pos.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact stronglyMeasurable_top_bool (G k)
    · intro _ _ _
      exact stronglyMeasurable_top_bool _
    · intro k
      exact (memLp_two_iff_integrable_sq_norm
        (stronglyMeasurable_bool _).aestronglyMeasurable).mpr Integrable.of_finite
    · intro k
      have hdiff : (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) = ξ k := by
        ext ω i; simp [G, X, oneStepG]
      rw [hdiff]
      cases k with
      | zero =>
        let _ : IsProbabilityMeasure boolProb := isProbabilityMeasure_boolProb
        change boolProb[ξ 0 | ⊥] =ᵐ[boolProb] 0
        rw [condExp_bot]
        have hsum : ξ 0 true + ξ 0 false = 0 := by
          ext i; fin_cases i <;> simp [ξ]
        simp_rw [integral_boolProb, hsum, smul_zero]
        rfl
      | succ k =>
        change P[(0 : Bool → PiLp 2 fun _ : Fin 2 ↦ ℝ) | ⊤] =ᵐ[P] 0
        rw [condExp_zero]
    · intro k i
      have hdiff : (fun ω ↦ ‖G k ω i - gradF i (X k ω i)‖ ^ 2) = fun ω ↦ ‖ξ k ω i‖ ^ 2 := by
        ext ω; simp [G, X, oneStepG]
      rw [hdiff, hP_eq, integral_boolProb]
      cases k with
      | zero =>
        fin_cases i
        · simp [ξ]; linarith
        · simpa [ξ] using sq_nonneg σ
      | succ k =>
        simpa [ξ] using sq_nonneg σ
    · intro k i j hij
      have hdiff : (fun ω ↦ ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ) =
          fun ω ↦ ⟪ξ k ω i, ξ k ω j⟫_ℝ := by
        ext ω; simp [G, X, oneStepG]
      rw [hdiff, hP_eq, integral_boolProb]
      cases k with
      | zero =>
        fin_cases i <;> fin_cases j <;> simp_all [ξ]
      | succ k =>
        simp [ξ]
  refine ⟨σ, boolFiltration, fun _ ↦ ⊤, X, Y, G, hP, hμ, hL, hconv, hsmooth, le_rfl, hγ_pos,
    by norm_num [γ, ρ, τ, L], hσ_pos, hX0, ?_, ?_, hmix, hgrad, hstgt, ?_⟩
  · rw [hX0]; exact stronglyMeasurable_zero
  · rw [hX0]; exact MemLp.zero
  · dsimp only
    set xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    have hxstar : xstar = 0 := by
      symm
      refine eq_globalMinimizer_of_isMinOn hμ hL hconv hsmooth (isMinOn_univ_iff.mpr fun y ↦ ?_)
      simpa [globalObj_apply, f] using (by positivity : 0 ≤ y ^ 2 / 2)
    let V : ℕ → Bool → ℝ := fun k ω ↦
      ‖agentMean (X k ω) - xstar‖ ^ 2 +
        c_x * ‖X k ω - consensusVec (Fin 2) (agentMean (X k ω))‖ ^ 2 +
        c_y * ‖upsilon gradF (X k ω) (Y k ω) (G k ω)‖ ^ 2
    have hV0 : ∀ ω, V 0 ω = 0 := fun ω ↦ by
      have hX0ω : X 0 ω = 0 := congrFun hX0 ω
      have hY0ω : Y 0 ω = G 0 ω := (hstgt ω).2.init_eq
      have hups0 : upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω) = 0 := by
        ext i; simp [upsilon_apply, hX0ω, hY0ω, globalGrad_apply, gradF]
      have hcz : consensusVec (Fin 2) (0 : ℝ) = 0 := by
        ext i; simp [Optimization.consensusVec_apply]
      dsimp only [V]
      rw [hups0, hX0ω, hxstar]
      simp [hcz]
    have hcx_nn : 0 ≤ c_x := by norm_num [c_x, γ, τ, L, ρ]
    have hcy_nn : 0 ≤ c_y := by norm_num [c_y, γ, τ, L, ρ]
    have hV1_ge : ∀ ω, γ ^ 4 * σ ^ 4 / 16 ≤ |V 1 ω| ^ 2 := fun ω ↦ by
      have hstep := agentMean_X_step (le_rfl : 1 ≤ τ) hγ_pos.ne'
        (fun r ↦ hmix.doublyStochastic r ω) (hstgt ω).2 0
      have hX0ω : X 0 ω = 0 := congrFun hX0 ω
      have hG0ω : G 0 ω = ξ 0 ω := by
        ext i; simp [G, oneStepG, oneStepX, oneStepPair, stackedGrad_apply, gradF]
      have hmean_sq : ‖agentMean (X 1 ω) - xstar‖ ^ 2 = γ ^ 2 * σ ^ 2 / 4 := by
        rw [hstep, hX0ω, hG0ω, hxstar, agentMean_zero, zero_sub, sub_zero]
        cases ω <;>
          simp [Matrix.agentMean_apply, ξ, Real.norm_eq_abs, abs_of_pos hγ_pos,
            abs_of_pos hσ_pos] <;>
          ring
      have hlow : γ ^ 2 * σ ^ 2 / 4 ≤ V 1 ω := by
        dsimp only [V]
        rw [hmean_sq]
        nlinarith [sq_nonneg ‖X 1 ω - consensusVec (Fin 2) (agentMean (X 1 ω))‖,
          sq_nonneg ‖upsilon gradF (X 1 ω) (Y 1 ω) (G 1 ω)‖]
      have hpos : 0 ≤ γ ^ 2 * σ ^ 2 / 4 := by positivity
      calc γ ^ 4 * σ ^ 4 / 16
          = (γ ^ 2 * σ ^ 2 / 4) ^ 2 := by ring
        _ ≤ |V 1 ω| ^ 2 := by
            rw [sq_abs]
            exact pow_le_pow_left₀ hpos hlow 2
    have hint1 : γ ^ 4 * σ ^ 4 / 16 ≤ ∫ ω, |V (1 * τ) ω| ^ 2 ∂P := by
      change γ ^ 4 * σ ^ 4 / 16 ≤ ∫ ω, |V 1 ω| ^ 2 ∂boolProb
      rw [integral_boolProb]
      simp only [smul_eq_mul]
      linarith [hV1_ge true, hV1_ge false]
    have hint0 : ∫ ω, |V 0 ω| ^ 2 ∂P = 0 := by
      change ∫ ω, |V 0 ω| ^ 2 ∂boolProb = 0
      rw [integral_boolProb, hV0 true, hV0 false]
      simp
    rw [hint0, mul_zero, zero_add]
    have hrhs_le :
        C₁ * γ ^ 2 * (τ : ℝ) * (σ ^ 2 / (Fintype.card (Fin 2) : ℝ)) +
          C₂ * (γ ^ 3 * (τ : ℝ) ^ 2 * L / (1 - ρ) ^ 3) * σ ^ 2 ≤ K * σ ^ 2 := by
      have hF : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
      simp only [hF, K, τ, Nat.cast_one, L, ρ]
      have h1 : C₁ * γ ^ 2 * 1 * (σ ^ 2 / 2) ≤ |C₁| * γ ^ 2 * σ ^ 2 := by
        calc C₁ * γ ^ 2 * 1 * (σ ^ 2 / 2)
            = C₁ * (γ ^ 2 * σ ^ 2 / 2) := by ring
          _ ≤ |C₁| * (γ ^ 2 * σ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)
          _ ≤ |C₁| * (γ ^ 2 * σ ^ 2) :=
              mul_le_mul_of_nonneg_left (half_le_self (by positivity)) (abs_nonneg C₁)
          _ = |C₁| * γ ^ 2 * σ ^ 2 := by ring
      have h2 : C₂ * (γ ^ 3 * 1 ^ 2 * 1 / (1 - 0) ^ 3) * σ ^ 2 ≤ |C₂| * γ ^ 3 * σ ^ 2 := by
        calc C₂ * (γ ^ 3 * 1 ^ 2 * 1 / (1 - 0) ^ 3) * σ ^ 2
            = C₂ * (γ ^ 3 * σ ^ 2) := by ring
          _ ≤ |C₂| * (γ ^ 3 * σ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)
          _ = |C₂| * γ ^ 3 * σ ^ 2 := by ring
      calc C₁ * γ ^ 2 * 1 * (σ ^ 2 / 2) + C₂ * (γ ^ 3 * 1 ^ 2 * 1 / (1 - 0) ^ 3) * σ ^ 2
          ≤ |C₁| * γ ^ 2 * σ ^ 2 + |C₂| * γ ^ 3 * σ ^ 2 := add_le_add h1 h2
        _ = (|C₁| * γ ^ 2 + |C₂| * γ ^ 3) * σ ^ 2 := by ring
    have hK_lt : K * σ ^ 2 < γ ^ 4 * σ ^ 4 / 16 := by
      have hσ_gt : 16 * K / γ ^ 4 < σ := by
        calc 16 * K / γ ^ 4 < 16 * K / γ ^ 4 + 1 := by linarith
          _ ≤ σ := le_max_right _ _
      have hγ4 : 0 < γ ^ 4 := by positivity
      have h16K : 16 * K < γ ^ 4 * σ := by linarith [(div_lt_iff₀ hγ4).mp hσ_gt]
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      have hσ_sq_ge : σ ≤ σ ^ 2 := by nlinarith
      have h16K_sq : 16 * K < γ ^ 4 * σ ^ 2 := by nlinarith
      have hσ2_pos : 0 < σ ^ 2 := by positivity
      have h16K_4 : 16 * (K * σ ^ 2) < γ ^ 4 * σ ^ 4 := by
        calc 16 * (K * σ ^ 2) = (16 * K) * σ ^ 2 := by ring
          _ < (γ ^ 4 * σ ^ 2) * σ ^ 2 := mul_lt_mul_of_pos_right h16K_sq hσ2_pos
          _ = γ ^ 4 * σ ^ 4 := by ring
      exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by linarith [h16K_4])
    linarith

/-! ### 3. Counterexample 2: Lemma 4 Objective-Minus-Gradient Typo -/

/-- **Lemma 4 statement discrepancy** (`main_arXiv.tex` line 980):
on the `1`D shifted strongly convex smooth objective `f_i(x) = x² / 2 + 100` (`ι = Fin 2`,
`E = ℝ`, `μ = L = 1`, `x* = 0`, `σ = 0`, `ρ = 0`, `τ = 1`, `γ = 1 / 11`, `X_0 = 0`), every
standing and local assumption of Lemma 4 holds, yet the literal right-hand side containing
`-γ τ 𝔼[f(x̄_0) - ∇f(x*)]` evaluates to `-100 / 11 < 0 = 𝔼[‖x̄_1 - x*‖²]`. -/
theorem errata_lem_opt_gap_grad_sub :
    let τ : ℕ := 1
    let μ_sc : ℝ := 1
    let L : ℝ := 1
    let σ : ℝ := 0
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 11
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2 + 100
    let gradF : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let P : Measure Unit := Measure.dirac ()
    let W : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ completeConsensus (Fin 2)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (preMix : ℕ → MeasurableSpace Unit) (X Y G : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ)
      (_hP : IsProbabilityMeasure P) (hμ : 0 < μ_sc) (hL : 0 < L)
      (hconv : ∀ i, StrongConvexOn univ μ_sc (f i))
      (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)),
      1 ≤ τ ∧ 0 < γ ∧ γ ≤ 1 / (11 * (τ : ℝ) * L) ∧
      X 0 = 0 ∧ StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧ IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω : Unit,
        (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
              Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
        IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      (let xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
       (1 - γ * μ_sc * (τ : ℝ) / 2) * ∫ ω, ‖agentMean (X 0 ω) - xstar‖ ^ 2 ∂P +
         9 * γ * (τ : ℝ) * L * (Fintype.card (Fin 2) : ℝ)⁻¹ *
           ∫ ω, ‖X 0 ω - consensusVec (Fin 2) (agentMean (X 0 ω))‖ ^ 2 ∂P +
         14 * γ ^ 3 * (τ : ℝ) ^ 3 * L * (Fintype.card (Fin 2) : ℝ)⁻¹ *
           ∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P +
         γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card (Fin 2) : ℝ)) +
         5 * γ ^ 3 * (τ : ℝ) ^ 2 * L * σ ^ 2 -
         γ * (τ : ℝ) * ∫ ω, (globalObj f (agentMean (X 0 ω)) - globalGrad gradF xstar) ∂P <
         ∫ ω, ‖agentMean (X (1 * τ) ω) - xstar‖ ^ 2 ∂P) := by
  intro τ μ_sc L σ ρ γ f gradF P W
  have hμ : 0 < μ_sc := zero_lt_one
  have hL : 0 < L := zero_lt_one
  have hconv : ∀ i : Fin 2, StrongConvexOn univ μ_sc (f i) := fun _ ↦ by
    simpa [f, μ_sc] using strongConvexOn_shifted_sq 0 100
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradF i) := fun _ ↦ by
    simpa [f, gradF, L] using hasLipschitzGrad_shifted_sq 0 100
  let W0 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ completeConsensus (Fin 2)
  let X : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepX γ W0 gradF 0 (fun _ ↦ 0) k
  let Y : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepY γ W0 gradF 0 (fun _ ↦ 0) k
  let G : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepG γ W0 gradF 0 (fun _ ↦ 0) k
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hstgt : ∀ ω : Unit,
      (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
            Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
      IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω) :=
    fun _ ↦ oneStep_eq_stgt hγ_pos.ne' W0 gradF 0 (fun _ ↦ 0)
  have hX0 : X 0 = 0 := by ext _ i; simp [X, oneStepX, oneStepPair]
  refine ⟨unitFiltration, fun _ ↦ inferInstance, X, Y, G, inferInstance, hμ, hL, hconv, hsmooth,
    le_rfl, hγ_pos, by norm_num [γ, τ, L], hX0, ?_, ?_,
    hasGraphMixing_const_avgMatrix fun _ ↦ ⟨le_rfl, le_rfl⟩,
    isStochasticGrad_dirac_zero W0 gradF 0, hstgt, ?_⟩
  · rw [hX0]; exact stronglyMeasurable_zero
  · rw [hX0]; exact MemLp.zero
  · dsimp only
    set xstar := globalMinimizer f gradF μ_sc L hμ hL hconv hsmooth
    have hxstar : xstar = 0 := by
      symm
      refine eq_globalMinimizer_of_isMinOn hμ hL hconv hsmooth (isMinOn_univ_iff.mpr fun y ↦ ?_)
      simp [globalObj_apply, f]
      nlinarith [sq_nonneg y]
    have hX0u : X 0 () = 0 := rfl
    have hG0 : G 0 () = 0 := by
      ext i; simp [G, oneStepG, oneStepX, oneStepPair, stackedGrad_apply, gradF]
    have hY0 : Y 0 () = 0 := by rw [(hstgt ()).2.init_eq, hG0]
    have hX1 : X 1 () = 0 := by
      change Matrix.kronIdMap (completeConsensus (Fin 2)) (X 0 () - γ • Y 0 ()) = 0
      rw [hX0u, hY0, smul_zero, sub_self, map_zero]
    have hups0 : upsilon gradF (X 0 ()) (Y 0 ()) (G 0 ()) = 0 := by
      ext i; simp [upsilon_apply, hX0u, hY0, hG0, globalGrad_apply, gradF]
    have hτ1 : 1 * τ = 1 := rfl
    have hcz : consensusVec (Fin 2) (0 : ℝ) = 0 := by
      ext i; simp [Optimization.consensusVec_apply]
    simp only [P, integral_dirac]
    rw [hτ1, hups0, hX0u, hX1, hxstar]
    simp [globalObj_apply, f, globalGrad_apply, gradF, hcz]
    norm_num [γ, μ_sc, τ, L, σ]

/-! ### 4. Counterexample 3a: Theorem 2 Stacked Gradient vs. Global Gradient on LHS -/

/-- **Theorem 2 statement discrepancy (LHS)** (`main_arXiv.tex` line 695, eq. `Eq_thm_nc_conv`):
for **any** noise constants `C₁, C₂ : ℝ`, on the `2`-node noiseless heterogeneous smooth problem
`f_0(x) = (x - 1)² / 2`, `f_1(x) = (x + 1)² / 2` (`L = 1`, `σ = 0`, `ρ = 0`, `τ = 1`,
`γ = 1 / 625`, consensus `X_0 = 0`, `R = 2`), all assumptions of Theorem 2 hold, yet the literal
left-hand side `(n R)⁻¹ ∑_{r < R} 𝔼[‖∇F(1 x̄_{rτ})‖²]` equals `1` while the right-hand side equals
`1 / 2`. -/
theorem errata_thm_nc_stackedGrad_lhs (C₁ C₂ : ℝ) :
    let τ : ℕ := 1
    let R : ℕ := 2
    let L : ℝ := 1
    let σ : ℝ := 0
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 625
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ (x - if i = 0 then 1 else -1) ^ 2 / 2
    let gradF : Fin 2 → ℝ → ℝ := fun i x ↦ x - if i = 0 then 1 else -1
    let P : Measure Unit := Measure.dirac ()
    let W : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ completeConsensus (Fin 2)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (preMix : ℕ → MeasurableSpace Unit) (X Y G : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ),
      IsProbabilityMeasure P ∧ 1 ≤ τ ∧ 1 ≤ R ∧ 0 < L ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) ∧ (∀ x, 0 ≤ globalObj f x) ∧
      0 < γ ∧ γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) ∧
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 ∧
      X 0 = 0 ∧ (∀ ω, X 0 ω = consensusVec (Fin 2) (agentMean (X 0 ω))) ∧
      StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω,
        (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
              Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
        IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      ((Fintype.card (Fin 2) : ℝ) * (R : ℝ))⁻¹ *
          (∑ r ∈ Finset.range R,
            ∫ ω, ‖stackedGrad gradF (consensusVec (Fin 2) (agentMean (X (r * τ) ω)))‖ ^ 2 ∂P) = 1 ∧
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂P) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P) /
          ((Fintype.card (Fin 2) : ℝ) * (R : ℝ)) +
        C₁ * (γ * L * (σ ^ 2 / (Fintype.card (Fin 2) : ℝ))) +
        C₂ * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) = 1 / 2 ∧
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂P) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P) /
          ((Fintype.card (Fin 2) : ℝ) * (R : ℝ)) +
        C₁ * (γ * L * (σ ^ 2 / (Fintype.card (Fin 2) : ℝ))) +
        C₂ * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) <
        ((Fintype.card (Fin 2) : ℝ) * (R : ℝ))⁻¹ *
          ∑ r ∈ Finset.range R,
            ∫ ω, ‖stackedGrad gradF (consensusVec (Fin 2) (agentMean (X (r * τ) ω)))‖ ^ 2 ∂P := by
  intro τ R L σ ρ γ f gradF P W
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradF i) := fun i ↦ by
    simpa [f, gradF, L] using hasLipschitzGrad_shifted_sq (if i = 0 then 1 else -1) 0
  have hlow : ∀ x, 0 ≤ globalObj f x := fun x ↦ by
    simp only [globalObj_apply, f]
    positivity
  let W0 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ completeConsensus (Fin 2)
  let X : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepX γ W0 gradF 0 (fun _ ↦ 0) k
  let Y : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepY γ W0 gradF 0 (fun _ ↦ 0) k
  let G : ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun k _ ↦ oneStepG γ W0 gradF 0 (fun _ ↦ 0) k
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hstgt : ∀ ω : Unit,
      (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k ∧
            Y k ω = stgtY τ γ (fun r ↦ W r ω) 0 (fun j ↦ G j ω) k) ∧
      IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω) :=
    fun _ ↦ oneStep_eq_stgt hγ_pos.ne' W0 gradF 0 (fun _ ↦ 0)
  have hX0 : X 0 = 0 := by ext _ i; simp [X, oneStepX, oneStepPair]
  have hmeanG : ∀ z : PiLp 2 fun _ : Fin 2 ↦ ℝ, z = 0 → agentMean (stackedGrad gradF z) = 0 := by
    intro z hz; subst hz
    simp [Matrix.agentMean_apply, Fin.sum_univ_two, stackedGrad_apply, gradF]
  have hmeanX : ∀ k, agentMean (X k ()) = 0 := by
    intro k
    induction k with
    | zero => simp [congrFun hX0 ()]
    | succ k ih =>
      have hstep := agentMean_X_step (le_rfl : 1 ≤ τ) hγ_pos.ne'
        (fun _ ↦ Matrix.IsBalancedConsensus.completeConsensus) (hstgt ()).2 k
      have hXk_eq : X k () = 0 := by
        cases k with
        | zero => exact congrFun hX0 ()
        | succ m =>
          have hzero_mat : W0 m - completeConsensus (Fin 2) = 0 := sub_self _
          have hsub0 : X (m + 1) () - consensusVec (Fin 2) (agentMean (X (m + 1) ())) = 0 := by
            have hr := X_round_sub_constAgent (le_rfl : 1 ≤ τ) hγ_pos.ne'
              (fun _ ↦ Matrix.IsBalancedConsensus.completeConsensus) gradF (hstgt ()).2 m
            simpa [W, W0, τ, hzero_mat] using hr
          rw [sub_eq_zero.mp hsub0, ih]
          ext i; simp [Optimization.consensusVec_apply]
      have hGk : agentMean (G k ()) = 0 := by
        simpa [G, oneStepG] using hmeanG (X k ()) hXk_eq
      rw [hstep, ih, hGk, smul_zero, sub_self]
  have hsg0 : ‖stackedGrad gradF (consensusVec (Fin 2) 0)‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [stackedGrad_apply, gradF]
    norm_num
  have hups0 : ‖upsilon gradF (X 0 ()) (Y 0 ()) (G 0 ())‖ ^ 2 = 2 := by
    have hY0 : Y 0 () = G 0 () := (hstgt ()).2.init_eq
    have heq : upsilon gradF (X 0 ()) (Y 0 ()) (G 0 ()) =
        stackedGrad gradF (consensusVec (Fin 2) 0) := by
      ext i
      simp [upsilon_apply, hY0, congrFun hX0 (), globalGrad_apply, Fin.sum_univ_two, gradF]
    rw [heq, hsg0]
  have hlhs : ((Fintype.card (Fin 2) : ℝ) * (R : ℝ))⁻¹ *
      (∑ r ∈ Finset.range R,
        ∫ ω, ‖stackedGrad gradF (consensusVec (Fin 2) (agentMean (X (r * τ) ω)))‖ ^ 2 ∂P) = 1 := by
    simp only [R, τ, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      P, integral_dirac, hmeanX 0, hmeanX 1, hsg0, Fintype.card_fin]
    norm_num
  have hrhs :
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂P) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P) /
          ((Fintype.card (Fin 2) : ℝ) * (R : ℝ)) +
        C₁ * (γ * L * (σ ^ 2 / (Fintype.card (Fin 2) : ℝ))) +
        C₂ * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) = 1 / 2 := by
    simp only [P, integral_dirac, R, τ, mul_one, hmeanX 0, hmeanX 2, sub_self, mul_zero, zero_div,
      zero_add, hups0, Fintype.card_fin, σ, zero_pow two_ne_zero, add_zero]
    norm_num
  refine ⟨unitFiltration, fun _ ↦ inferInstance, X, Y, G, inferInstance, le_rfl, by decide,
    zero_lt_one, hsmooth, hlow, hγ_pos, by norm_num [γ, ρ, τ, L], by simp [ρ], hX0,
    fun ω ↦ by ext i; simp [congrFun hX0 ω, Optimization.consensusVec_apply], ?_, ?_,
    hasGraphMixing_const_avgMatrix fun _ ↦ ⟨le_rfl, le_rfl⟩,
    isStochasticGrad_dirac_zero W0 gradF 0, hstgt, hlhs, hrhs, by linarith⟩
  · rw [hX0]; exact stronglyMeasurable_zero
  · rw [hX0]; exact MemLp.zero

/-! ### 5. Counterexample 3b: Theorem 2 Omitted Initial Consensus Deviation -/

/-- **Theorem 2 statement discrepancy (omitted initial consensus error)** (`main_arXiv.tex`
line 697, eq. `Eq_thm_nc_conv`): for **any** noise constants `C₁, C₂ : ℝ`, on the `3`-node
homogeneous smooth bounded-below problem `f_i(x) = 1 - cos x` (`L = 1`, `σ = 0`, `ρ = 0`,
`τ = 1`, `γ = 1 / 625`, `R = 2`) initialized at `X_0 = ![π / 2, π / 2, -π]` (so `x̄_0 = 0` and
`Υ_0 = 0`), all assumptions of Theorem 2 hold, the literal right-hand side is `≤ 0`, while both
`R⁻¹ ∑_{r < R} 𝔼[‖∇f(x̄_{rτ})‖²]` and `(n R)⁻¹ ∑_{r < R} 𝔼[‖∇F(1 x̄_{rτ})‖²]` are strictly
positive. -/
theorem errata_thm_nc_nonconsensus_init (C₁ C₂ : ℝ) :
    let τ : ℕ := 1
    let R : ℕ := 2
    let L : ℝ := 1
    let σ : ℝ := 0
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 625
    let f : Fin 3 → ℝ → ℝ := fun _ x ↦ 1 - Real.cos x
    let gradF : Fin 3 → ℝ → ℝ := fun _ x ↦ Real.sin x
    let X₀ : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2, -Real.pi]
    let P : Measure Unit := Measure.dirac ()
    let W : ℕ → Unit → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ completeConsensus (Fin 3)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (preMix : ℕ → MeasurableSpace Unit) (X Y G : ℕ → Unit → PiLp 2 fun _ : Fin 3 ↦ ℝ),
      IsProbabilityMeasure P ∧ 1 ≤ τ ∧ 1 ≤ R ∧ 0 < L ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) ∧ (∀ x, 0 ≤ globalObj f x) ∧
      0 < γ ∧ γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) ∧
      625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2 ∧
      X 0 = (fun _ ↦ X₀) ∧ StronglyMeasurable[ℱ 0] (X 0) ∧ MemLp (X 0) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      IsStochasticGrad P ℱ preMix τ gradF σ X G ∧
      (∀ ω,
        (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) X₀ (fun j ↦ G j ω) k ∧
              Y k ω = stgtY τ γ (fun r ↦ W r ω) X₀ (fun j ↦ G j ω) k) ∧
        IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) ∧
      ((Fintype.card (Fin 3) : ℝ) * (R : ℝ))⁻¹ *
          (∑ r ∈ Finset.range R,
            ∫ ω, ‖stackedGrad gradF (consensusVec (Fin 3) (agentMean (X (r * τ) ω)))‖ ^ 2 ∂P) =
        (R : ℝ)⁻¹ *
          (∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P) ∧
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂P) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P) /
          ((Fintype.card (Fin 3) : ℝ) * (R : ℝ)) +
        C₁ * (γ * L * (σ ^ 2 / (Fintype.card (Fin 3) : ℝ))) +
        C₂ * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) <
        (R : ℝ)⁻¹ *
          ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P := by
  intro τ R L σ ρ γ f gradF X₀ P W
  have hsmooth : ∀ i : Fin 3, TauCeti.HasLipschitzGrad L (f i) (gradF i) :=
    fun _ ↦ hasLipschitzGrad_one_sub_cos
  have hlow : ∀ x, 0 ≤ globalObj f x := fun x ↦ by
    have hc : Real.cos x ≤ 1 := Real.cos_le_one x
    simp only [globalObj_apply, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  let W0 : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ completeConsensus (Fin 3)
  let X : ℕ → Unit → PiLp 2 fun _ : Fin 3 ↦ ℝ :=
    fun k _ ↦ oneStepX γ W0 gradF X₀ (fun _ ↦ 0) k
  let Y : ℕ → Unit → PiLp 2 fun _ : Fin 3 ↦ ℝ :=
    fun k _ ↦ oneStepY γ W0 gradF X₀ (fun _ ↦ 0) k
  let G : ℕ → Unit → PiLp 2 fun _ : Fin 3 ↦ ℝ :=
    fun k _ ↦ oneStepG γ W0 gradF X₀ (fun _ ↦ 0) k
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hstgt : ∀ ω : Unit,
      (∀ k, X k ω = stgtX τ γ (fun r ↦ W r ω) X₀ (fun j ↦ G j ω) k ∧
            Y k ω = stgtY τ γ (fun r ↦ W r ω) X₀ (fun j ↦ G j ω) k) ∧
      IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω) :=
    fun _ ↦ oneStep_eq_stgt hγ_pos.ne' W0 gradF X₀ (fun _ ↦ 0)
  have hX0 : X 0 = fun _ ↦ X₀ := rfl
  have hmean0 : agentMean (X 0 ()) = 0 := by
    simp [hX0, Matrix.agentMean_apply, Fin.sum_univ_three, X₀]
  have hups0 : upsilon gradF (X 0 ()) (Y 0 ()) (G 0 ()) = 0 := by
    have hY0 : Y 0 () = G 0 () := (hstgt ()).2.init_eq
    ext i
    simp [upsilon_apply, hY0, globalGrad_apply, gradF]
  have hmean1 : agentMean (X 1 ()) = -(2 / 1875 : ℝ) := by
    have hstep := agentMean_X_step (le_rfl : 1 ≤ τ) hγ_pos.ne'
      (fun _ ↦ Matrix.IsBalancedConsensus.completeConsensus) (hstgt ()).2 0
    have hG0 : agentMean (G 0 ()) = 2 / 3 := by
      simp [G, oneStepG, oneStepX, oneStepPair, Matrix.agentMean_apply, Fin.sum_univ_three,
        stackedGrad_apply, gradF, X₀]
      norm_num
    rw [hstep, hmean0, hG0]
    norm_num [γ]
  have hhom : ∀ z : ℝ, ‖stackedGrad gradF (consensusVec (Fin 3) z)‖ ^ 2 =
      3 * ‖globalGrad gradF z‖ ^ 2 := fun z ↦ by
    have hg : globalGrad gradF z = Real.sin z := by
      simp only [globalGrad_apply, gradF, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul]
      ring
    rw [PiLp.norm_sq_eq_of_L2, hg]
    simp only [stackedGrad_apply, Optimization.consensusVec_apply, gradF, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hlhs_eq :
      ((Fintype.card (Fin 3) : ℝ) * (R : ℝ))⁻¹ *
          (∑ r ∈ Finset.range R,
            ∫ ω, ‖stackedGrad gradF (consensusVec (Fin 3) (agentMean (X (r * τ) ω)))‖ ^ 2 ∂P) =
        (R : ℝ)⁻¹ *
          (∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P) := by
    simp only [P, integral_dirac, hhom, ← Finset.mul_sum, Fintype.card_fin]
    ring
  have hrhs_nonpos :
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂P) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂P) /
          ((Fintype.card (Fin 3) : ℝ) * (R : ℝ)) +
        C₁ * (γ * L * (σ ^ 2 / (Fintype.card (Fin 3) : ℝ))) +
        C₂ * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) ≤ 0 := by
    have hf0 : globalObj f 0 = 0 := by simp [globalObj_apply, f]
    have hf2 : 0 ≤ globalObj f (agentMean (X (R * τ) ())) := hlow _
    simp only [P, integral_dirac, hmean0, hf0, zero_sub, hups0, norm_zero, zero_pow two_ne_zero,
      zero_div, add_zero, σ, mul_zero]
    have hden : 0 < γ * (τ : ℝ) * (R : ℝ) := by norm_num [γ, τ, R]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hlhs_pos : 0 < (R : ℝ)⁻¹ *
      ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂P := by
    have hsin_pos : 0 < Real.sin (2 / 1875 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hg1 : globalGrad gradF (agentMean (X 1 ())) = -Real.sin (2 / 1875 : ℝ) := by
      rw [hmean1]
      simp only [globalGrad_apply, gradF, Real.sin_neg, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
      ring
    have hg1_pos : 0 < ‖globalGrad gradF (agentMean (X 1 ()))‖ ^ 2 := by
      rw [hg1, norm_neg, Real.norm_of_nonneg hsin_pos.le]
      positivity
    simp only [R, τ, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      P, integral_dirac]
    have hg0_nn : 0 ≤ ‖globalGrad gradF (agentMean (X 0 ()))‖ ^ 2 := sq_nonneg _
    linarith
  refine ⟨unitFiltration, fun _ ↦ inferInstance, X, Y, G, inferInstance, le_rfl, by decide,
    zero_lt_one, hsmooth, hlow, hγ_pos, by norm_num [γ, ρ, τ, L], by simp [ρ], hX0,
    stronglyMeasurable_const, memLp_const X₀,
    hasGraphMixing_const_avgMatrix fun _ ↦ ⟨le_rfl, le_rfl⟩,
    isStochasticGrad_dirac_zero W0 gradF X₀, hstgt, hlhs_eq, lt_of_le_of_lt hrhs_nonpos hlhs_pos⟩

/-! ### 6. Counterexample 5: Section 3.2 Partial-Participation Tracking Identity (`γ_c = 1`) -/

/-- Counterexample to the literal partial-participation gradient-tracking expectation identity at
`main_arXiv.tex:559-571` for `Scaffold⁺` (`γ_c = 1`, `s < n`): on `ι = Fin 2`, `s = 1`, `τ = 1`,
`γ_g = γ_l = γ_c = 1`, and constant gradients `g k i = 1`, even with `cSrv 0 = 0`, `cLoc 0 = 0`,
and `y 0 i = 0` for `i ∉ S 0` (so the `r = 0` expectation identity holds), for every pair of
independent uniform size-`1` samples `(A, B) ∈ Ω₁ × Ω₁`:
1. `cSrv 1 = 1 ≠ 1 / 2 = mean (cLoc 1)` (the server control does not match the mean local control),
2. at round `r = 1`, the uniform expectation of the all-node tracking average equals `1`, strictly
   different from `(s / n) • ((1 / n) ∑ i, τ⁻¹ ∑ t < τ, g (1 * τ + t) i) = 1 / 2`. -/
theorem errata_scaffold_partial_tracking_identity :
    let τ : ℕ := 1
    let s : ℕ := 1
    let g : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    let Ω₁ := (Finset.univ : Finset (Fin 2)).powersetCard s
    let P := Ω₁ ×ˢ Ω₁
    ∃ (S : Finset (Fin 2) → Finset (Fin 2) → ℕ → Finset (Fin 2))
      (xSrv cSrv : Finset (Fin 2) → Finset (Fin 2) → ℕ → ℝ)
      (xLoc cLoc y : Finset (Fin 2) → Finset (Fin 2) → ℕ → Fin 2 → ℝ),
      (∀ p ∈ P,
        IsScaffoldPlusSeq τ 1 1 1 (S p.1 p.2) (xSrv p.1 p.2) (cSrv p.1 p.2)
          (xLoc p.1 p.2) (cLoc p.1 p.2) (y p.1 p.2) g ∧
        S p.1 p.2 0 = p.1 ∧ S p.1 p.2 1 = p.2 ∧
        cSrv p.1 p.2 0 = 0 ∧ cLoc p.1 p.2 0 = 0 ∧
        (∀ i, i ∉ p.1 → y p.1 p.2 0 i = 0) ∧
        cSrv p.1 p.2 1 ≠
          (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2, cLoc p.1 p.2 1 i) ∧
      (P.card : ℝ)⁻¹ • ∑ p ∈ P,
          (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
            (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y p.1 p.2 (0 * τ + t) i =
        ((s : ℝ) / (Fintype.card (Fin 2) : ℝ)) •
          ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
            (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (0 * τ + t) i) ∧
      (P.card : ℝ)⁻¹ • ∑ p ∈ P,
          (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
            (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y p.1 p.2 (1 * τ + t) i ≠
        ((s : ℝ) / (Fintype.card (Fin 2) : ℝ)) •
          ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
            (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, g (1 * τ + t) i) := by
  intro τ s g Ω₁ P
  let S : Finset (Fin 2) → Finset (Fin 2) → ℕ → Finset (Fin 2) := fun A B r ↦
    match r with
    | 0 => A
    | _ + 1 => B
  let xSrv : Finset (Fin 2) → Finset (Fin 2) → ℕ → ℝ := fun A B k ↦
    scaffoldXSrv τ 1 1 1 (S A B) 0 0 0 0 g k
  let cSrv : Finset (Fin 2) → Finset (Fin 2) → ℕ → ℝ := fun A B k ↦
    scaffoldCSrv τ 1 1 1 (S A B) 0 0 0 0 g k
  let xLoc : Finset (Fin 2) → Finset (Fin 2) → ℕ → Fin 2 → ℝ := fun A B k ↦
    scaffoldXLoc τ 1 1 1 (S A B) 0 0 0 0 g k
  let cLoc : Finset (Fin 2) → Finset (Fin 2) → ℕ → Fin 2 → ℝ := fun A B k ↦
    scaffoldCLoc τ 1 1 1 (S A B) 0 0 0 0 g k
  let y : Finset (Fin 2) → Finset (Fin 2) → ℕ → Fin 2 → ℝ := fun A B k i ↦
    match k with
    | 0 => if i ∈ A then cSrv A B 0 + g 0 i - cLoc A B 0 i else 0
    | k' + 1 =>
      if i ∈ B then cSrv A B (k' + 1) + g (k' + 1) i - cLoc A B (k' + 1) i
      else if i ∈ A then cSrv A B 0 + g 0 i - cLoc A B 0 i else 0
  have hP_eq : P = {({0}, {0}), ({0}, {1}), ({1}, {0}), ({1}, {1})} := by decide
  have hseq : ∀ A B,
      IsScaffoldPlusSeq τ 1 1 1 (S A B) (xSrv A B) (cSrv A B) (xLoc A B) (cLoc A B) (y A B) g := by
    intro A B
    have hrec := isScaffoldPlusSeq_scaffoldRec (le_rfl : 1 ≤ τ) 1 1 1 (S A B) (0 : ℝ)
      (0 : ℝ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) g
    refine isScaffoldPlusSeq_iff.mpr ⟨?_, fun _ _ ht ↦ by omega, ?_⟩
    · intro r i hi
      refine ⟨(hrec.1 r i hi).1, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0
      cases r with
      | zero =>
        simp only [S] at hi
        simp [y, τ, hi]
      | succ r' =>
        simp only [S] at hi
        simp [y, τ, hi]
    · intro r
      obtain ⟨hcLoc, hxSrv, hcSrv, huns⟩ := hrec.2.2 r
      refine ⟨hcLoc, hxSrv, hcSrv, fun i hi ↦ ⟨(huns i hi).1, ?_⟩⟩
      simp only [S] at hi
      cases r with
      | zero => simp [y, τ, hi]
      | succ r' => simp [y, τ, hi]
  have hcSrv0 : ∀ A B, cSrv A B 0 = 0 := fun A B ↦
    scaffoldCSrv_zero τ 1 1 1 (S A B) 0 0 0 0 g
  have hcLoc0 : ∀ A B, cLoc A B 0 = 0 := fun A B ↦
    scaffoldCLoc_zero τ 1 1 1 (S A B) 0 0 0 0 g
  have hcLoc1 : ∀ A B (i : Fin 2), cLoc A B 1 i = if i ∈ A then 1 else 0 := fun A B i ↦ by
    have h := hseq A B
    by_cases hi : i ∈ A
    · have hc := h.sampled_cLoc_next_round (r := 0) le_rfl one_ne_zero (by simpa [S] using hi)
      simpa [τ, g, hi] using hc
    · have hc := (h.2.2 0).1 i
      simp only [τ, zero_mul, Nat.add_sub_cancel, S, hi, ↓reduceIte] at hc
      simpa [hcLoc0 A B, hi] using hc
  have hcSrv1 : ∀ A ∈ Ω₁, ∀ B, cSrv A B 1 = 1 := fun A hA B ↦ by
    have hcard : A.card = 1 := (Finset.mem_powersetCard.mp hA).2
    have h := ((hseq A B).2.2 0).2.2.1
    simp only [τ, zero_mul, S, hcSrv0 A B, hcLoc0 A B,
      Pi.zero_apply, sub_zero, zero_add, smul_eq_mul, hcard, Nat.cast_one, div_one] at h
    have hterm : ∀ j ∈ A, cLoc A B (1 * 1) j = 1 := fun j hj ↦ by
      simp [hcLoc1 A B j, hj]
    rw [h, one_mul, Finset.sum_congr rfl hterm]
    simp [hcard]
  have hy0_eq : ∀ A B (i : Fin 2), y A B 0 i = if i ∈ A then 1 else 0 := fun A B i ↦ by
    by_cases hi : i ∈ A <;> simp [y, hi, hcSrv0, hcLoc0, g]
  have hy1_eq : ∀ A ∈ Ω₁, ∀ B (i : Fin 2),
      y A B 1 i = if i ∈ B then (if i ∈ A then 1 else 2) else (if i ∈ A then 1 else 0) :=
    fun A hA B i ↦ by
      by_cases hiB : i ∈ B <;> by_cases hiA : i ∈ A <;>
        simp [y, hiB, hiA, hcSrv1 A hA B, hcLoc1 A B i, hcSrv0, hcLoc0, g]; norm_num
  refine ⟨S, xSrv, cSrv, xLoc, cLoc, y, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : p.1 ∈ Ω₁ := (Finset.mem_product.mp hp).1
    have hcard : p.1.card = 1 := (Finset.mem_powersetCard.mp hp1).2
    refine ⟨hseq p.1 p.2, rfl, rfl, hcSrv0 p.1 p.2, hcLoc0 p.1 p.2,
      fun i hi ↦ by simp [y, hi], ?_⟩
    rw [hcSrv1 p.1 hp1 p.2]
    have hsum : ∑ i : Fin 2, cLoc p.1 p.2 1 i = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hcLoc1 p.1 p.2 i, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero]
      have hfilt : Finset.filter (fun x ↦ x ∈ p.1) Finset.univ = p.1 := by ext x; simp
      rw [hfilt, hcard]; simp
    rw [hsum]; norm_num
  · have hsum0 : ∑ p ∈ P, (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y p.1 p.2 (0 * τ + t) i = 2 := by
      rw [hP_eq]
      simp [hy0_eq, τ]
      norm_num
    rw [hsum0, hP_eq]
    simp [τ, s, g]
    norm_num
  · have hsum1 : ∑ p ∈ P, (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y p.1 p.2 (1 * τ + t) i = 4 := by
      have h1 : ∀ p ∈ P, (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i : Fin 2,
          (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, y p.1 p.2 (1 * τ + t) i =
          (2 : ℝ)⁻¹ * ∑ i : Fin 2,
            (if i ∈ p.2 then (if i ∈ p.1 then (1 : ℝ) else 2)
             else (if i ∈ p.1 then 1 else 0)) := fun p hp ↦ by
        have hp1 : p.1 ∈ Ω₁ := (Finset.mem_product.mp hp).1
        simp [τ, hy1_eq p.1 hp1 p.2]
      rw [Finset.sum_congr rfl h1, hP_eq]
      simp
      norm_num
    rw [hsum1, hP_eq]
    simp [τ, s, g]

/-! ### 7. Counterexample 6: Theorem 2 Complexity (`Eq_thm_nc_comm`) Missing `Δf` Scaling -/

/-- Counterexample to the literal `Δf`-unscaled communication complexity bound in Theorem 2
(`\label{Thm_nc}`, eq. `\label{Eq_thm_nc_comm}`, `main_arXiv.tex:702-709`): for every universal
constant `K : ℝ` and every target accuracy `ε > 0`, there exists a two-node (`ι = Fin 2`,
`E = ℝ`) `1`-smooth bounded-below noiseless (`σ = 0`) complete-graph (`ρ = 0`, `W_r = J`)
consensus-initialized `ST-GT` instance (`τ = 1`, `f_i(x) = x² / 2`, `f* = 0`, `Υ_0 = 0`, hence
`C_0 = 0`, `f(x̄_0) - f* > 0`) satisfying all standing and local assumptions of Theorem 2 such that
for every admissible stepsize `0 < γ ≤ 1 / 178` and every `R ≥ 1` bounded by the literal
`Eq_thm_nc_comm` expression `K * (L / ((1 - ρ)² ε) + σ² L / (n τ ε²) + L σ / √(τ (1 - ρ)³ ε³) +
C_0 / ε)`, both the `R`-round average expected squared gradient norm and every iterate `r ≤ R`
strictly exceed `ε`. -/
theorem errata_thm_nc_comm_unscaled_delta (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let τ : ℕ := 1
    let L : ℝ := 1
    let ρ : ℝ := 0
    let σ : ℝ := 0
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let gradF : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let P : Measure Unit := Measure.dirac ()
    let W : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ completeConsensus (Fin 2)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (preMix : ℕ → MeasurableSpace Unit)
      (X₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ)
      (X Y G : ℝ → ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ),
      IsProbabilityMeasure P ∧ 1 ≤ τ ∧ 0 < L ∧
      (∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) ∧
      (∀ x, (0 : ℝ) ≤ globalObj f x) ∧ globalObj f 0 = 0 ∧
      X₀ = consensusVec (Fin 2) (agentMean X₀) ∧
      0 < globalObj f (agentMean X₀) - 0 ∧
      StronglyMeasurable[ℱ 0] (fun _ : Unit ↦ X₀) ∧ MemLp (fun _ : Unit ↦ X₀) 2 P ∧
      HasGraphMixing P ρ ℱ preMix τ W ∧
      (∀ γ, 0 < γ → γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L) →
        X γ 0 = (fun _ ↦ X₀) ∧
        IsStochasticGrad P ℱ preMix τ gradF σ (X γ) (G γ) ∧
        (∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω)
          (fun k ↦ X γ k ω) (fun k ↦ Y γ k ω) (fun k ↦ G γ k ω)) ∧
        upsilon gradF (X γ 0 ()) (Y γ 0 ()) (G γ 0 ()) = 0 ∧
        ∀ R : ℕ, 1 ≤ R →
          let C₀ : ℝ :=
            ((Fintype.card (Fin 2) : ℝ)⁻¹ *
              ∫ ω, ‖upsilon gradF (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω)‖ ^ 2 ∂P) *
              (globalObj f (agentMean (X γ 0 ())) - 0)⁻¹
          (R : ℝ) ≤ K * (L / ((1 - ρ) ^ 2 * ε) +
              σ ^ 2 * L / ((Fintype.card (Fin 2) : ℝ) * (τ : ℝ) * ε ^ 2) +
              L * σ / Real.sqrt ((τ : ℝ) * (1 - ρ) ^ 3 * ε ^ 3) + C₀ / ε) →
          ε < (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
                ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂P ∧
          ∀ r ≤ R, ε < ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂P) := by
  intro τ L ρ σ f gradF P W
  let m : ℕ := Nat.ceil (max (K / ε) 0)
  let x₀ : ℝ := (Real.sqrt ε + 1) * (2 : ℝ) ^ m
  have hx₀_pos : 0 < x₀ := by positivity
  let X₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ := consensusVec (Fin 2) x₀
  let X : ℝ → ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ :=
    fun γ k _ ↦ consensusVec (Fin 2) ((1 - γ) ^ k * x₀)
  let Y : ℝ → ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ := X
  let G : ℝ → ℕ → Unit → PiLp 2 fun _ : Fin 2 ↦ ℝ := X
  have hmean_X₀ : agentMean X₀ = x₀ := by
    rw [show X₀ = consensusVec (Fin 2) x₀ from rfl, Optimization.consensusVec_def,
      Matrix.agentMean_replicate]
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradF i) := fun _ ↦ by
    simpa [L, f, gradF] using hasLipschitzGrad_shifted_sq 0 0
  have hlow : ∀ x : ℝ, (0 : ℝ) ≤ globalObj f x := fun x ↦ by
    simp only [globalObj_apply, f, Fin.sum_univ_two]; positivity
  refine ⟨unitFiltration, fun _ ↦ inferInstance, X₀, X, Y, G, inferInstance, le_rfl, zero_lt_one,
    hsmooth, hlow, by simp [globalObj_apply, f], by rw [hmean_X₀], ?_,
    stronglyMeasurable_const, memLp_const X₀,
    hasGraphMixing_const_avgMatrix fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  · rw [hmean_X₀, sub_zero]
    simp only [globalObj_apply, f, Fin.sum_univ_two, Fintype.card_fin]
    positivity
  · intro γ hγ_pos hγ_le
    have hγ_le' : γ ≤ 1 / 178 := by simpa [ρ, τ, L] using hγ_le
    have h1mγ : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
    have hSG_eq : ∀ k, stackedGrad gradF (X γ k ()) = X γ k () := fun k ↦ by
      ext i; simp [stackedGrad_apply, gradF]
    have hX0 : X γ 0 = (fun _ ↦ X₀) := by ext _ i; simp [X, X₀]
    have hgrad : IsStochasticGrad P unitFiltration (fun _ ↦ inferInstance) τ gradF σ
        (X γ) (G γ) := by
      refine isStochasticGrad_iff.mpr ⟨le_rfl, fun _ ↦ stronglyMeasurable_const,
        fun _ _ _ ↦ stronglyMeasurable_const, ?_, ?_, ?_, ?_⟩
      · intro k; rw [show (fun ω : Unit ↦ G γ k ω - stackedGrad gradF (X γ k ω)) = 0 by
          ext ω i; simp [G, hSG_eq]]; exact MemLp.zero
      · intro k; rw [show (fun ω : Unit ↦ G γ k ω - stackedGrad gradF (X γ k ω)) = 0 by
          ext ω i; simp [G, hSG_eq], condExp_zero]
      · intro k i; simp [G, gradF, σ]
      · intro k i j _; simp [G, gradF]
    have hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω)
        (fun k ↦ X γ k ω) (fun k ↦ Y γ k ω) (fun k ↦ G γ k ω) := fun ω ↦ by
      refine isSTGTSeq_iff.mpr ⟨rfl, fun _ t ht ↦ by omega, fun r ↦ ?_⟩
      have hZ : (γ * (τ : ℝ))⁻¹ •
          (X γ (r * τ) ω - X γ (r * τ + τ - 1) ω + γ • Y γ (r * τ + τ - 1) ω) =
          X γ r ω := by
        simp only [τ, mul_one, Nat.add_sub_cancel, sub_self, zero_add, Nat.cast_one, Y]
        rw [inv_smul_smul₀ hγ_pos.ne']
      have hkron : ∀ z : ℝ, Matrix.kronIdMap (W r ω) (consensusVec (Fin 2) z) =
          consensusVec (Fin 2) z := fun z ↦ by
        have hmean : agentMean (consensusVec (Fin 2) z) = z := by
          rw [Optimization.consensusVec_def, Matrix.agentMean_replicate]
        rw [show W r ω = completeConsensus (Fin 2) from rfl,
          kronIdMap_completeConsensus_eq_consensusVec, hmean]
      refine ⟨?_, ?_⟩
      · rw [hZ]
        simp only [τ, mul_one, Nat.cast_one, one_mul]
        have hsub : X γ r ω - γ • X γ r ω =
            consensusVec (Fin 2) ((1 - γ) ^ (r + 1) * x₀) := by
          ext i
          simp only [X, PiLp.sub_apply, PiLp.smul_apply, Optimization.consensusVec_apply,
            smul_eq_mul, pow_succ]
          ring
        rw [hsub, hkron]
      · rw [hZ]
        simp only [τ, mul_one, Nat.cast_one, inv_one, one_smul, Finset.range_one,
          Finset.sum_singleton, add_zero, Y, G]
        have hkX : Matrix.kronIdMap (W r ω) (X γ r ω) = X γ r ω := hkron _
        rw [hkX, add_sub_cancel_left]
    have hups0 : upsilon gradF (X γ 0 ()) (Y γ 0 ()) (G γ 0 ()) = 0 := by
      ext i
      simp [upsilon_apply, Y, G, X, Optimization.consensusVec_apply, globalGrad_apply,
        gradF, Matrix.agentMean_apply]
    refine ⟨hX0, hgrad, hstgt, hups0, fun R hR hR_le ↦ ?_⟩
    have hRm : R ≤ m := by
      have hC0 : ((Fintype.card (Fin 2) : ℝ)⁻¹ *
            ∫ ω, ‖upsilon gradF (X γ 0 ω) (Y γ 0 ω) (G γ 0 ω)‖ ^ 2 ∂P) *
            (globalObj f (agentMean (X γ 0 ())) - 0)⁻¹ = 0 := by
        simp [P, hups0]
      rw [hC0] at hR_le
      have hR_le' : (R : ℝ) ≤ K / ε := by
        simpa [L, ρ, σ, τ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hR_le
      have hR_max : (R : ℝ) ≤ max (K / ε) 0 := hR_le'.trans (le_max_left _ _)
      exact (Nat.cast_le (α := ℝ)).mp (hR_max.trans (by dsimp only [m]; exact Nat.le_ceil _))
    have hpt : ∀ r ≤ R, ε < ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂P := by
      intro r hr
      have hrm : r ≤ m := hr.trans hRm
      have hmean_r : agentMean (X γ (r * τ) ()) = (1 - γ) ^ r * x₀ := by
        simp only [τ, mul_one, X, Optimization.consensusVec_def, Matrix.agentMean_replicate]
      have hgg : globalGrad gradF ((1 - γ) ^ r * x₀) = (1 - γ) ^ r * x₀ := by
        simp only [globalGrad_apply, gradF, Fin.sum_univ_two, Fintype.card_fin, smul_eq_mul]
        ring
      have hval_ge : Real.sqrt ε + 1 ≤ (1 - γ) ^ r * x₀ := by
        have hpow1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hrm
        have hpow2 : (1 / 2 : ℝ) ^ r ≤ (1 - γ) ^ r :=
          pow_le_pow_left₀ (by norm_num) h1mγ r
        have hpow : (1 / 2 : ℝ) ^ m ≤ (1 - γ) ^ r := hpow1.trans hpow2
        have hmul := mul_le_mul_of_nonneg_right hpow hx₀_pos.le
        have hcancel : (1 / 2 : ℝ) ^ m * x₀ = Real.sqrt ε + 1 := by
          dsimp only [x₀]
          rw [mul_comm, mul_assoc, ← mul_pow]
          norm_num
        linarith
      have hsq_gt : ε < ((1 - γ) ^ r * x₀) ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
        have h1 : Real.sqrt ε < (1 - γ) ^ r * x₀ := by linarith
        calc ε = (Real.sqrt ε) ^ 2 := (Real.sq_sqrt hε.le).symm
          _ < ((1 - γ) ^ r * x₀) ^ 2 := pow_lt_pow_left₀ h1 hsqrt_nn two_ne_zero
      change ε < ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂Measure.dirac ()
      rw [integral_dirac, hmean_r, hgg, Real.norm_eq_abs, sq_abs]
      exact hsq_gt
    refine ⟨?_, hpt⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_gt : (R : ℝ) * ε < ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂P := by
      calc (R : ℝ) * ε = ∑ _r ∈ Finset.range R, ε := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ r ∈ Finset.range R,
              ∫ ω, ‖globalGrad gradF (agentMean (X γ (r * τ) ω))‖ ^ 2 ∂P :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
              fun r hr ↦ hpt r (le_of_lt (Finset.mem_range.mp hr))
    rw [lt_inv_mul_iff₀ hR_pos]
    exact hsum_gt

end Papers.arxiv_2512_01732

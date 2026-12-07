module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Assumptions
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Controlled HJB Equations and Cole-Hopf Linearization (`arXiv:2506.20308v2`)

This module formalizes Section 3.4, the quadratic-gradient HJB Hamiltonian of Section 4.3, the
Cole-Hopf exponential PDE linearization of Appendix C, and concrete `d`-dimensional Gaussian /
`MultiWienerSpace` SDE Cole-Hopf instantiations of `arXiv:2506.20308v2` under standard Lean axioms.
General multidimensional space-time Itô calculus, general Cole-Hopf stochastic verification, and
Section 4.3 SOCP admissibility/optimality are proved in `SpaceTimeIto` and `ColeHopfSOCP`.

## Main declarations

- `controlledOp`, `IsHJBSolution`, `IsPolicyImprovementPair`,
  `isPolicyImprovementPair_iff_isHJBSolution`, `hjbRdmResidual`, `hjbGalerkinLoss`,
  `hjbGalerkinLoss_const_one`, `hjbMiniBatchLoss`, `hjbMiniBatchLoss_expectation`,
  `hjbMiniBatchLoss_indepFun`, `hjbMiniBatchLoss_inner_unbiased`,
  `hjbMiniBatchLoss_fullTime_unbiased`:
  HJB policy-improvement equivalence and weak-form mini-batch estimators (`§3.4`).
- `quadHjbOp`, `quadHjb_hamiltonian_complete_sq`, `quadHjb_hamiltonian_isMinOn`,
  `quadHjb_hjb_eq_iff`, `coleHopfExp`, `coleHopfExp_linearOp_eq`, `coleHopfExp_linear_pde_iff`:
  quadratic-gradient HJB Hamiltonian minimization and Cole-Hopf PDE linearization (`§4.3`,
  `Appendix C`).
- `gaussianColeHopfValue`, `gaussianColeHopfProcess`, `coleHopf_gaussian_diffusion_solution`,
  `gaussianSdePath`, `coleHopf_gaussian_sde_verification`: concrete `d`-dimensional Gaussian
  marginal and `MultiWienerSpace (Fin d)` continuous-time SDE Cole-Hopf instantiations.

## Source correspondence

- Section 3.4: `(eq_hjb)`–`(eq_defGhjbA)` (`manuscript_r1.tex:857-919`).
- Section 4.3: `(eq_hjb_test)` (`manuscript_r1.tex:1145-1153`).
- Appendix C: `(eq_pde_ch)`–`(eq_defRv)`, `(eq_defYt)`
  (`manuscript_r1.tex:2133-2160`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

/-! ### Section 3.4: Hamilton-Jacobi-Bellman Equations and Policy Improvement -/

section HJBExtension

private noncomputable def hjbBatchVecSum {Ω : Type*} {d q r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q) (T : ℝ)
    (Ψ : ℕ → Euc d → Euc q → Euc r) (A : Finset (ℕ × Fin M)) (ω : Ω) : Euc r :=
  (T / (A.card : ℝ)) • ∑ p ∈ A, Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)

/-- Measurability of matrix-vector action `(A a).toEuclideanLin (z a)` from entrywise
measurability of `A` and measurability of `z`. -/
theorem measurable_hjbToEuclideanLin_apply {α : Type*} [MeasurableSpace α] {d q : ℕ}
    {A : α → Mat d q} {z : α → Euc q}
    (hA : ∀ i j, Measurable fun a ↦ A a i j) (hz : Measurable z) :
    Measurable fun a ↦ (A a).toEuclideanLin (z a) := by
  let ed := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  let eq := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin q ↦ ℝ
  rw [show (fun a ↦ (A a).toEuclideanLin (z a)) = fun a ↦ ed fun i : Fin d ↦
      ∑ j : Fin q, A a i j * (eq (z a)) j from funext fun a ↦
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).injective (funext fun i ↦ by simp [ed, eq])]
  exact ed.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum
    Finset.univ fun j _ ↦
      (hA i j).mul ((measurable_pi_apply j).comp (eq.continuous.measurable.comp hz)))

private lemma hjbBatchVecSum_indepFun {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ} {P : Measure Ω}
    {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q} {T : ℝ}
    {Ψ : ℕ → Euc d → Euc q → Euc r} (hMX : ∀ m n, Measurable (XPath m n))
    (hMξ : ∀ m n, Measurable (ξPath m n)) (hΨ : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hIndep : iIndepFun (fun m ω (n : ℕ) ↦ (XPath m n ω, ξPath m n ω)) P)
    {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)} (hDisj : Disjoint M₁ M₂) :
    IndepFun (hjbBatchVecSum XPath ξPath T Ψ (N₁ ×ˢ M₁))
      (hjbBatchVecSum XPath ξPath T Ψ (N₂ ×ˢ M₂)) P := by
  let G : ∀ (N₀ : Finset ℕ) (M₀ : Finset (Fin M)), (M₀ → ℕ → Euc d × Euc q) → Euc r :=
    fun N₀ M₀ γ ↦ (T / ((N₀ ×ˢ M₀).card : ℝ)) • ∑ n ∈ N₀, ∑ m : M₀, Ψ n (γ m n).1 (γ m n).2
  have hGm : ∀ N₀ M₀, Measurable (G N₀ M₀) := fun N₀ M₀ ↦
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Euc r) _).continuous.measurable.comp
      (Finset.measurable_sum N₀ fun n _ ↦ Finset.measurable_sum Finset.univ fun m _ ↦
        (hΨ n).comp ((measurable_pi_apply n).comp (measurable_pi_apply m)))
  have hEq : ∀ N₀ (M₀ : Finset (Fin M)), hjbBatchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀) =
      fun ω ↦ G N₀ M₀ (fun m : M₀ ↦ fun n ↦ (XPath m.1 n ω, ξPath m.1 n ω)) := fun N₀ M₀ ↦ by
    funext ω; simp only [hjbBatchVecSum, G, Finset.sum_product]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦
      (Finset.sum_coe_sort M₀ (fun m ↦ Ψ n (XPath m n ω) (ξPath m n ω))).symm
  rw [hEq N₁ M₁, hEq N₂ M₂]
  exact (hIndep.indepFun_finset M₁ M₂ hDisj
    (fun m ↦ measurable_pi_iff.mpr fun n ↦ (hMX m n).prodMk (hMξ m n))).comp
    (hGm N₁ M₁) (hGm N₂ M₂)

private lemma hjbBatchVecSum_integrable {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ}
    {P : Measure Ω} {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q}
    {XRef : ℕ → Ω → Euc d} {ξRef : Ω → Euc q} (T : ℝ) {N : ℕ} {Ψ : ℕ → Euc d → Euc q → Euc r}
    (hΨ : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hId : ∀ m, ∀ n ∈ Finset.range N,
      IdentDistrib (fun ω ↦ (XPath m n ω, ξPath m n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
    (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦ Ψ n (XRef n ω) (ξRef ω)) P)
    {N₀ : Finset ℕ} {M₀ : Finset (Fin M)} (hN₀ : N₀ ⊆ Finset.range N) :
    Integrable (hjbBatchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀)) P :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Euc r) _).integrable_comp
    (integrable_finsetSum (N₀ ×ˢ M₀) fun p hp ↦
      ((hId p.2 p.1 (hN₀ (Finset.mem_product.mp hp).1)).comp (hΨ p.1)).integrable_iff.mpr
        (hInt p.1 (hN₀ (Finset.mem_product.mp hp).1)))

private lemma hjbBatchVecSum_expectation {Ω : Type*} [MeasurableSpace Ω] {d q r M : ℕ}
    {P : Measure Ω} {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q}
    {XRef : ℕ → Ω → Euc d} {ξRef : Ω → Euc q} (T : ℝ) {N : ℕ} {Ψ : ℕ → Euc d → Euc q → Euc r}
    (hΨ : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hId : ∀ m, ∀ n ∈ Finset.range N,
      IdentDistrib (fun ω ↦ (XPath m n ω, ξPath m n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
    (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦ Ψ n (XRef n ω) (ξRef ω)) P)
    {N₀ : Finset ℕ} {M₀ : Finset (Fin M)} (hN₀ : N₀ ⊆ Finset.range N) (hM₀ : M₀.Nonempty) :
    ∫ ω, hjbBatchVecSum XPath ξPath T Ψ (N₀ ×ˢ M₀) ω ∂P =
      (T / (N₀.card : ℝ)) • ∑ n ∈ N₀, ∫ ω, Ψ n (XRef n ω) (ξRef ω) ∂P := by
  have hTermInt : ∀ p ∈ N₀ ×ˢ M₀,
      Integrable (fun ω ↦ Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)) P := fun p hp ↦
    ((hId p.2 p.1 (hN₀ (Finset.mem_product.mp hp).1)).comp (hΨ p.1)).integrable_iff.mpr
      (hInt p.1 (hN₀ (Finset.mem_product.mp hp).1))
  change ∫ ω, (T / ((N₀ ×ˢ M₀).card : ℝ)) •
    (∑ p ∈ N₀ ×ˢ M₀, Ψ p.1 (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω)) ∂P = _
  rw [integral_smul, integral_finsetSum (N₀ ×ˢ M₀) hTermInt, Finset.sum_product,
    Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.sum_congr rfl fun m _ ↦ by
          simpa [Function.comp_def] using ((hId m n (hN₀ hn)).comp (hΨ n)).integral_eq,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ],
    ← Finset.smul_sum, smul_smul, Finset.card_product]
  congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hM₀.card_pos.ne']

/-- Controlled second-order differential operator `\mathcal{D}^\kappa v(t, x)`
(`manuscript_r1.tex:862`). -/
noncomputable def controlledOp {d q m : ℕ} (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (κ : Euc m) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  partialT v t x + inner ℝ (μ t x κ) (gradX v t x) +
    (1 / 2 : ℝ) * Matrix.trace (σ t x κ * (σ t x κ).transpose * hessianX v t x)

@[simp, grind =]
theorem controlledOp_apply {d q m : ℕ} (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (κ : Euc m) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    controlledOp μ σ κ v t x = partialT v t x + inner ℝ (μ t x κ) (gradX v t x) +
      (1 / 2 : ℝ) * Matrix.trace (σ t x κ * (σ t x κ).transpose * hessianX v t x) := by rfl

/-- Guarded HJB solution predicate (Eq. (53)) with `U.Nonempty` and `BddBelow`. -/
structure IsHJBSolution {d q m : ℕ} (U : Set (Euc m)) (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (g : Euc d → ℝ) (T : ℝ)
    (v : ℝ → Euc d → ℝ) : Prop where
  /-- Nonemptiness of the admissible control set `U`. -/
  nonempty_U : U.Nonempty
  /-- Pointwise lower boundedness of the controlled Hamiltonian over `U`. -/
  bddBelow_hamiltonian : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
    BddBelow (Set.range fun κ : U ↦ controlledOp μ σ κ.1 v t x + cost t x κ.1)
  /-- Pointwise Hamilton-Jacobi-Bellman equation on `[0, T) × ℝ^d`. -/
  hjb_eq : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
    (⨅ κ : U, (controlledOp μ σ κ.1 v t x + cost t x κ.1)) = 0
  /-- Exact terminal condition `v(T, x) = g(x)`. -/
  terminal_eq : ∀ x : Euc d, v T x = g x

/-- Policy-improvement decomposition `(u, v)` (Eq. (55), Eq. (56)). -/
structure IsPolicyImprovementPair {d q m : ℕ} (U : Set (Euc m)) (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (g : Euc d → ℝ) (T : ℝ)
    (u : ℝ → Euc d → Euc m) (v : ℝ → Euc d → ℝ) : Prop where
  /-- Admissibility `u(t, x) ∈ U` on `[0, T) × ℝ^d`. -/
  mem_U : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, u t x ∈ U
  /-- Pointwise optimality of `u(t, x)` over `U`. -/
  isMinOn_u : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
    IsMinOn (fun κ ↦ controlledOp μ σ κ v t x + cost t x κ) U (u t x)
  /-- Policy evaluation PDE `\mathcal{D}^{u(t,x)} v(t, x) + f(t, x, u(t, x)) = 0`. -/
  eval_eq : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
    controlledOp μ σ (u t x) v t x + cost t x (u t x) = 0
  /-- Exact terminal condition `v(T, x) = g(x)`. -/
  terminal_eq : ∀ x : Euc d, v T x = g x

/-- Equivalence between `IsPolicyImprovementPair` and `IsHJBSolution` under an attaining policy. -/
theorem isPolicyImprovementPair_iff_isHJBSolution {d q m : ℕ} {U : Set (Euc m)}
    {μ : ℝ → Euc d → Euc m → Euc d} {σ : ℝ → Euc d → Euc m → Mat d q}
    {cost : ℝ → Euc d → Euc m → ℝ} {g : Euc d → ℝ} {T : ℝ} (hT : 0 < T)
    {u : ℝ → Euc d → Euc m} {v : ℝ → Euc d → ℝ}
    (hu_mem : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, u t x ∈ U)
    (hu_min : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
      IsMinOn (fun κ ↦ controlledOp μ σ κ v t x + cost t x κ) U (u t x)) :
    IsPolicyImprovementPair U μ σ cost g T u v ↔ IsHJBSolution U μ σ cost g T v := by
  refine ⟨fun hp ↦ ?_, fun hhjb ↦ ?_⟩
  · have hne : U.Nonempty := ⟨u 0 0, hp.mem_U 0 ⟨le_rfl, hT⟩ 0⟩
    have : Nonempty U := hne.to_subtype
    have hbdd : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d,
        BddBelow (Set.range fun κ : U ↦ controlledOp μ σ κ.1 v t x + cost t x κ.1) :=
      fun t ht x ↦ ⟨_, by rintro _ ⟨κ, rfl⟩; exact hp.isMinOn_u t ht x κ.2⟩
    refine ⟨hne, hbdd, fun t ht x ↦ ?_, hp.terminal_eq⟩
    linarith [ciInf_le (hbdd t ht x) ⟨u t x, hp.mem_U t ht x⟩,
      le_ciInf fun κ : U ↦ hp.isMinOn_u t ht x κ.2, hp.eval_eq t ht x]
  · have : Nonempty U := hhjb.nonempty_U.to_subtype
    refine ⟨hu_mem, hu_min, fun t ht x ↦ ?_, hhjb.terminal_eq⟩
    linarith [ciInf_le (hhjb.bddBelow_hamiltonian t ht x) ⟨u t x, hu_mem t ht x⟩,
      le_ciInf fun κ : U ↦ hu_min t ht x κ.2, hhjb.hjb_eq t ht x]

/-- Controlled RDM residual `R(t, x, z; \hat{u}, \hat{v})` from Eq. (59). -/
noncomputable def hjbRdmResidual {d q m : ℕ} (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (h : ℝ)
    (uHat : ℝ → Euc d → Euc m) (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) (z : Euc q) : ℝ :=
  let κ := uHat t x
  vHat (t + h) (x + h • μ t x κ + (σ t x κ).toEuclideanLin (Real.sqrt h • z)) -
    vHat t x + h * cost t x κ

@[simp, grind =]
theorem hjbRdmResidual_apply {d q m : ℕ} (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (h : ℝ)
    (uHat : ℝ → Euc d → Euc m) (vHat : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) (z : Euc q) :
    hjbRdmResidual μ σ cost h uHat vHat t x z =
      vHat (t + h) (x + h • μ t x (uHat t x) +
        (σ t x (uHat t x)).toEuclideanLin (Real.sqrt h • z)) -
        vHat t x + h * cost t x (uHat t x) := by rfl

/-- Continuous Galerkin HJB weak-form loss `L(\hat{u}, \hat{v}, \rho)` (Eq. (58)). -/
noncomputable def hjbGalerkinLoss {Ω : Type*} [MeasurableSpace Ω] {d q m r : ℕ} (P : Measure Ω)
    (X : ℝ → Ω → Euc d) (ξ : Ω → Euc q) (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (T h : ℝ)
    (uHat : ℝ → Euc d → Euc m) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) : Euc r :=
  ∫ t in Set.Icc 0 (T - h),
    ∫ ω, hjbRdmResidual μ σ cost h uHat vHat t (X t ω) (ξ ω) • ρ t (X t ω) ∂P

theorem hjbGalerkinLoss_def {Ω : Type*} [MeasurableSpace Ω] {d q m r : ℕ} (P : Measure Ω)
    (X : ℝ → Ω → Euc d) (ξ : Ω → Euc q) (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (T h : ℝ)
    (uHat : ℝ → Euc d → Euc m) (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) :
    hjbGalerkinLoss P X ξ μ σ cost T h uHat vHat ρ = ∫ t in Set.Icc 0 (T - h),
      ∫ ω, hjbRdmResidual μ σ cost h uHat vHat t (X t ω) (ξ ω) • ρ t (X t ω) ∂P := by rfl

/-- Constant test function specialization `L(\hat{u}, \hat{v}, 1)` (Eq. (57)). -/
theorem hjbGalerkinLoss_const_one {Ω : Type*} [MeasurableSpace Ω] {d q m : ℕ} (P : Measure Ω)
    (X : ℝ → Ω → Euc d) (ξ : Ω → Euc q) (μ : ℝ → Euc d → Euc m → Euc d)
    (σ : ℝ → Euc d → Euc m → Mat d q) (cost : ℝ → Euc d → Euc m → ℝ) (T h : ℝ)
    (uHat : ℝ → Euc d → Euc m) (vHat : ℝ → Euc d → ℝ) :
    hjbGalerkinLoss P X ξ μ σ cost T h uHat vHat
        (fun _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0 =
      ∫ t in Set.Icc 0 (T - h),
        ∫ ω, hjbRdmResidual μ σ cost h uHat vHat t (X t ω) (ξ ω) ∂P := by
  rw [hjbGalerkinLoss_def]; simp_rw [integral_smul_const (E := Euc 1)]; simp

/-- Mini-batch HJB Galerkin estimator `L(\hat{u}, \hat{v}, \rho; \mathbb{A})`
(Eq. (60)). -/
noncomputable def hjbMiniBatchLoss {Ω : Type*} {d q m r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q)
    (μ : ℝ → Euc d → Euc m → Euc d) (σ : ℝ → Euc d → Euc m → Mat d q)
    (cost : ℝ → Euc d → Euc m → ℝ) (T : ℝ) (N : ℕ) (uHat : ℝ → Euc d → Euc m)
    (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) (A : Finset (ℕ × Fin M)) (ω : Ω) : Euc r :=
  (T / (A.card : ℝ)) • ∑ p ∈ A,
    hjbRdmResidual μ σ cost (T / (N : ℝ)) uHat vHat
      (timeGrid T N p.1) (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω) •
      ρ (timeGrid T N p.1) (XPath p.2 p.1 ω)

theorem hjbMiniBatchLoss_def {Ω : Type*} {d q m r M : ℕ}
    (XPath : Fin M → ℕ → Ω → Euc d) (ξPath : Fin M → ℕ → Ω → Euc q)
    (μ : ℝ → Euc d → Euc m → Euc d) (σ : ℝ → Euc d → Euc m → Mat d q)
    (cost : ℝ → Euc d → Euc m → ℝ) (T : ℝ) (N : ℕ) (uHat : ℝ → Euc d → Euc m)
    (vHat : ℝ → Euc d → ℝ) (ρ : ℝ → Euc d → Euc r) (A : Finset (ℕ × Fin M)) (ω : Ω) :
    hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ A ω = (T / (A.card : ℝ)) • ∑ p ∈ A,
      hjbRdmResidual μ σ cost (T / (N : ℝ)) uHat vHat
        (timeGrid T N p.1) (XPath p.2 p.1 ω) (ξPath p.2 p.1 ω) •
        ρ (timeGrid T N p.1) (XPath p.2 p.1 ω) := by rfl

private lemma measurable_hjbRdmResidual_smul {d q m r : ℕ} {μ : ℝ → Euc d → Euc m → Euc d}
    {σ : ℝ → Euc d → Euc m → Mat d q} {cost : ℝ → Euc d → Euc m → ℝ}
    {uHat : ℝ → Euc d → Euc m} {vHat : ℝ → Euc d → ℝ} {ρ : ℝ → Euc d → Euc r}
    (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
    (hσ : ∀ t i j, Measurable fun p : Euc d × Euc m ↦ σ t p.1 p.2 i j)
    (hcost : ∀ t, Measurable (Function.uncurry (cost t)))
    (hu : ∀ t, Measurable (uHat t)) (hv : ∀ t, Measurable (vHat t))
    (hρ : ∀ t, Measurable (ρ t)) (h t : ℝ) :
    Measurable (Function.uncurry fun x z ↦ hjbRdmResidual μ σ cost h uHat vHat t x z • ρ t x) := by
  have hpair : Measurable fun p : Euc d × Euc q ↦ (p.1, uHat t p.1) :=
    measurable_fst.prodMk ((hu t).comp measurable_fst)
  have hshift := (measurable_fst.add ((hμ t).comp hpair |>.const_smul h)).add
    (measurable_hjbToEuclideanLin_apply (fun i j ↦ (hσ t i j).comp hpair)
      (measurable_snd.const_smul (Real.sqrt h)))
  change Measurable fun p : Euc d × Euc q ↦ (vHat (t + h) (p.1 + h • μ t p.1 (uHat t p.1) +
    (σ t p.1 (uHat t p.1)).toEuclideanLin (Real.sqrt h • p.2)) - vHat t p.1 +
      h * cost t p.1 (uHat t p.1)) • ρ t p.1
  exact ((((hv (t + h)).comp hshift).sub ((hv t).comp measurable_fst)).add
    (measurable_const.mul ((hcost t).comp hpair))).smul ((hρ t).comp measurable_fst)

section DisjointHJB
variable {Ω : Type*} [MeasurableSpace Ω] {d q m r M : ℕ} {P : Measure Ω}
  {XPath : Fin M → ℕ → Ω → Euc d} {ξPath : Fin M → ℕ → Ω → Euc q}
  {XRef : ℕ → Ω → Euc d} {ξRef : Ω → Euc q}
  {μ : ℝ → Euc d → Euc m → Euc d} {σ : ℝ → Euc d → Euc m → Mat d q}
  {cost : ℝ → Euc d → Euc m → ℝ} {T : ℝ} {N : ℕ}
  {uHat : ℝ → Euc d → Euc m} {vHat : ℝ → Euc d → ℝ} {ρ : ℝ → Euc d → Euc r}
  (hMX : ∀ m' n, Measurable (XPath m' n)) (hMξ : ∀ m' n, Measurable (ξPath m' n))
  (hμ : ∀ t, Measurable (Function.uncurry (μ t)))
  (hσ : ∀ t i j, Measurable fun p : Euc d × Euc m ↦ σ t p.1 p.2 i j)
  (hcost : ∀ t, Measurable (Function.uncurry (cost t)))
  (hu : ∀ t, Measurable (uHat t)) (hv : ∀ t, Measurable (vHat t)) (hρ : ∀ t, Measurable (ρ t))
  (hIndep : iIndepFun (fun m' ω (n : ℕ) ↦ (XPath m' n ω, ξPath m' n ω)) P)
  (hId : ∀ m', ∀ n ∈ Finset.range N,
    IdentDistrib (fun ω ↦ (XPath m' n ω, ξPath m' n ω)) (fun ω ↦ (XRef n ω, ξRef ω)) P P)
  (hInt : ∀ n ∈ Finset.range N, Integrable (fun ω ↦
    hjbRdmResidual μ σ cost (T / (N : ℝ)) uHat vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
      ρ (timeGrid T N n) (XRef n ω)) P)

include hMX hMξ hμ hσ hcost hu hv hρ hIndep in
/-- Independence of `hjbMiniBatchLoss` on disjoint path index sets `M₁ ∩ M₂ = ∅`. -/
theorem hjbMiniBatchLoss_indepFun
    {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)} (hDisj : Disjoint M₁ M₂) :
    IndepFun (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₁ ×ˢ M₁))
      (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₂ ×ˢ M₂)) P :=
  hjbBatchVecSum_indepFun hMX hMξ
    (fun n ↦ measurable_hjbRdmResidual_smul hμ hσ hcost hu hv hρ (T / (N : ℝ)) (timeGrid T N n))
    hIndep hDisj

include hMX hMξ hμ hσ hcost hu hv hρ hIndep hId hInt in
/-- Disjoint mini-batch unbiasedness for `hjbMiniBatchLoss` (Eq. (60)). -/
theorem hjbMiniBatchLoss_inner_unbiased {N₁ N₂ : Finset ℕ} {M₁ M₂ : Finset (Fin M)}
    (hN₁ : N₁ ⊆ Finset.range N) (hN₂ : N₂ ⊆ Finset.range N) (hDisj : Disjoint M₁ M₂) :
    ∫ ω, inner ℝ (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₁ ×ˢ M₁) ω)
        (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₂ ×ˢ M₂) ω) ∂P =
      inner ℝ (∫ ω, hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₁ ×ˢ M₁) ω ∂P)
        (∫ ω, hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₂ ×ˢ M₂) ω ∂P) := by
  have hΨ := fun n ↦
    measurable_hjbRdmResidual_smul hμ hσ hcost hu hv hρ (T / (N : ℝ)) (timeGrid T N n)
  exact (hjbMiniBatchLoss_indepFun hMX hMξ hμ hσ hcost hu hv hρ hIndep hDisj).integral_bilin
    (hjbBatchVecSum_integrable T hΨ hId hInt hN₁)
    (hjbBatchVecSum_integrable T hΨ hId hInt hN₂) (innerSL ℝ)

include hμ hσ hcost hu hv hρ hId hInt in
/-- Unbiasedness of `hjbMiniBatchLoss` on `N₀ ×ˢ M₀` (Eq. (60), Algorithm 2). -/
theorem hjbMiniBatchLoss_expectation
    {N₀ : Finset ℕ} {M₀ : Finset (Fin M)} (hN₀ : N₀ ⊆ Finset.range N) (hM₀ : M₀.Nonempty) :
    ∫ ω, hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (N₀ ×ˢ M₀) ω ∂P =
      (T / (N₀.card : ℝ)) • ∑ n ∈ N₀, ∫ ω,
        hjbRdmResidual μ σ cost (T / (N : ℝ)) uHat vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
          ρ (timeGrid T N n) (XRef n ω) ∂P :=
  hjbBatchVecSum_expectation T
    (fun n ↦ measurable_hjbRdmResidual_smul hμ hσ hcost hu hv hρ (T / (N : ℝ)) (timeGrid T N n))
    hId hInt hN₀ hM₀

include hMX hMξ hμ hσ hcost hu hv hρ hIndep hId hInt in
/-- Exact unbiasedness for the squared norm of the discrete HJB Galerkin loss
(`N₁ = N₂ = range N`). -/
theorem hjbMiniBatchLoss_fullTime_unbiased
    {M₁ M₂ : Finset (Fin M)} (hM₁ : M₁.Nonempty) (hM₂ : M₂.Nonempty) (hDisj : Disjoint M₁ M₂) :
    ∫ ω, inner ℝ (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (Finset.range N ×ˢ M₁) ω)
        (hjbMiniBatchLoss XPath ξPath μ σ cost T N uHat vHat ρ (Finset.range N ×ˢ M₂) ω) ∂P =
      ‖(T / (N : ℝ)) • ∑ n ∈ Finset.range N, ∫ ω,
        hjbRdmResidual μ σ cost (T / (N : ℝ)) uHat vHat (timeGrid T N n) (XRef n ω) (ξRef ω) •
          ρ (timeGrid T N n) (XRef n ω) ∂P‖ ^ 2 := by
  rw [hjbMiniBatchLoss_inner_unbiased hMX hMξ hμ hσ hcost hu hv hρ hIndep hId hInt
    Finset.Subset.rfl Finset.Subset.rfl hDisj,
    hjbMiniBatchLoss_expectation hμ hσ hcost hu hv hρ hId hInt Finset.Subset.rfl hM₁,
    hjbMiniBatchLoss_expectation hμ hσ hcost hu hv hρ hId hInt Finset.Subset.rfl hM₂,
    Finset.card_range, real_inner_self_eq_norm_sq]

end DisjointHJB

end HJBExtension

/-! ### Appendix C: Cole-Hopf Transformation and Stochastic Verification -/

section ColeHopf

/-- Quadratic-gradient HJB differential operator `\mathcal{R} v(t, x)` from Eq. (170). -/
noncomputable def quadHjbOp {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  partialT v t x + inner ℝ (b t x) (gradX v t x) +
    (1 / 2 : ℝ) * Matrix.trace (σ t x * (σ t x).transpose * hessianX v t x) -
    (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2

@[simp, grind =]
theorem quadHjbOp_apply {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    quadHjbOp b σ c v t x = partialT v t x + inner ℝ (b t x) (gradX v t x) +
      (1 / 2 : ℝ) * Matrix.trace (σ t x * (σ t x).transpose * hessianX v t x) -
      (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2 := by rfl

/-- Transpose adjointness for `Matrix.toEuclideanLin` inner products. -/
theorem inner_toEuclideanLin_eq_transpose {d q : ℕ} (A : Mat d q) (κ : Euc q) (w : Euc d) :
    inner ℝ (A.toEuclideanLin κ) w = inner ℝ κ (A.transpose.toEuclideanLin w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    toEuclideanLin_coord, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Completing the square around `\kappa^* = -c \sigma(t, x)^\top \partial_x v(t, x)`. -/
theorem quadHjb_hamiltonian_complete_sq {d q : ℕ} (b : ℝ → Euc d → Euc d)
    (σ : ℝ → Euc d → Mat d q) (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) (κ : Euc q) :
    inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2 =
      inner ℝ (b t x) (gradX v t x) -
        (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖κ - (-c • (σ t x).transpose.toEuclideanLin (gradX v t x))‖ ^ 2 := by
  let u := (σ t x).transpose.toEuclideanLin (gradX v t x)
  rw [inner_add_left, real_inner_smul_left, inner_toEuclideanLin_eq_transpose,
    ← real_inner_smul_right, show κ - (-c • u) = κ + c • u by rw [neg_smul, sub_neg_eq_add],
    norm_add_sq_real κ (c • u), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Lower boundedness of the quadratic HJB Hamiltonian over `κ ∈ ℝ^q`. -/
theorem quadHjb_hamiltonian_bddBelow {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    BddBelow (Set.range fun κ : Euc q ↦
      inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2) :=
  ⟨inner ℝ (b t x) (gradX v t x) -
      (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2, by
    rintro _ ⟨κ, rfl⟩; dsimp only; rw [quadHjb_hamiltonian_complete_sq]
    linarith [sq_nonneg ‖κ - (-c • (σ t x).transpose.toEuclideanLin (gradX v t x))‖]⟩

/-- Global optimality of `\kappa^* = -c \sigma^\top \partial_x v` (Eq. (75)). -/
theorem quadHjb_hamiltonian_isMinOn {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    IsMinOn (fun κ : Euc q ↦
      inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2)
      Set.univ (-c • (σ t x).transpose.toEuclideanLin (gradX v t x)) := fun κ _ ↦ by
  let κStar := -c • (σ t x).transpose.toEuclideanLin (gradX v t x)
  change inner ℝ (b t x + c • (σ t x).toEuclideanLin κStar) (gradX v t x) +
      (1 / 2 : ℝ) * ‖κStar‖ ^ 2 ≤
    inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2
  rw [quadHjb_hamiltonian_complete_sq, quadHjb_hamiltonian_complete_sq, sub_self, norm_zero]
  linarith [sq_nonneg ‖κ - κStar‖]

/-- Uniqueness of the global minimizer `\kappa^* = -c \sigma(t, x)^\top \partial_x v(t, x)`. -/
theorem quadHjb_hamiltonian_eq_min_iff {d q : ℕ} (b : ℝ → Euc d → Euc d)
    (σ : ℝ → Euc d → Mat d q) (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) (κ : Euc q) :
    inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2 =
        inner ℝ (b t x) (gradX v t x) -
          (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2 ↔
      κ = -c • (σ t x).transpose.toEuclideanLin (gradX v t x) := by
  rw [quadHjb_hamiltonian_complete_sq]
  exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
    by rintro rfl; simp⟩

/-- Infimum evaluation of the quadratic HJB Hamiltonian over `κ ∈ ℝ^q`. -/
theorem quadHjb_hamiltonian_iInf_eq {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    (⨅ κ : Euc q,
      (inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2)) =
      inner ℝ (b t x) (gradX v t x) -
        (c ^ 2 / 2) * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2 :=
  le_antisymm ((ciInf_le (quadHjb_hamiltonian_bddBelow b σ c v t x) _).trans_eq
    ((quadHjb_hamiltonian_eq_min_iff b σ c v t x _).mpr rfl)) (le_ciInf fun κ ↦ by
      rw [quadHjb_hamiltonian_complete_sq]
      linarith [sq_nonneg ‖κ - (-c • (σ t x).transpose.toEuclideanLin (gradX v t x))‖])

/-- Equivalence between Eq. (75) and `\mathcal{R} v = 0` (Eq. (169)). -/
theorem quadHjb_hjb_eq_iff {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    partialT v t x + (⨅ κ : Euc q,
        (inner ℝ (b t x + c • (σ t x).toEuclideanLin κ) (gradX v t x) + (1 / 2 : ℝ) * ‖κ‖ ^ 2)) +
        (1 / 2 : ℝ) * Matrix.trace (σ t x * (σ t x).transpose * hessianX v t x) = 0 ↔
      quadHjbOp b σ c v t x = 0 := by
  rw [quadHjb_hamiltonian_iInf_eq, quadHjbOp_apply]; constructor <;> intro h <;> linarith

/-- Exponential Cole-Hopf transformation `Y(t, x) = \exp(-c^2 v(t, x))` (Eq. (172)). -/
noncomputable def coleHopfExp {d : ℕ} (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  Real.exp (-c ^ 2 * v t x)

@[simp, grind =]
theorem coleHopfExp_apply {d : ℕ} (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    coleHopfExp c v t x = Real.exp (-c ^ 2 * v t x) := by rfl

/-- Strict positivity of the exponential Cole-Hopf transform `coleHopfExp`. -/
theorem coleHopfExp_pos {d : ℕ} (c : ℝ) (v : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    0 < coleHopfExp c v t x := Real.exp_pos _

/-- Time derivative of the exponential Cole-Hopf transform `coleHopfExp c v`. -/
theorem partialT_coleHopfExp {d : ℕ} (c : ℝ) {v : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (ht : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    partialT (coleHopfExp c v) t x = -c ^ 2 * coleHopfExp c v t x * partialT v t x := by
  rw [partialT_apply, partialT_apply, coleHopfExp_apply]
  change deriv (fun s ↦ Real.exp (-c ^ 2 * v s x)) t = _
  rw [(ht.hasDerivAt.const_mul (-c ^ 2)).exp.deriv]; ring

/-- Spatial coordinate partial derivative of `coleHopfExp c v`. -/
theorem spatialPartial_coleHopfExp {d : ℕ} (c : ℝ) {v : ℝ → Euc d → ℝ} {t : ℝ}
    (hx : Differentiable ℝ (v t)) (j : Fin d) (y : Euc d) :
    spatialPartial j (coleHopfExp c v t) y =
      -c ^ 2 * coleHopfExp c v t y * spatialPartial j (v t) y := by
  have hexp : HasFDerivAt (coleHopfExp c v t)
      (Real.exp (-c ^ 2 * v t y) • ((-c ^ 2) • fderiv ℝ (v t) y)) y :=
    (Real.hasDerivAt_exp (-c ^ 2 * v t y)).comp_hasFDerivAt y
      ((hx y).hasFDerivAt.const_mul (-c ^ 2))
  rw [spatialPartial_apply, spatialPartial_apply, hexp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coleHopfExp_apply]; ring

/-- Spatial gradient of `coleHopfExp c v`. -/
theorem gradX_coleHopfExp {d : ℕ} (c : ℝ) {v : ℝ → Euc d → ℝ} {t : ℝ}
    (hx : Differentiable ℝ (v t)) (x : Euc d) :
    gradX (coleHopfExp c v) t x = (-c ^ 2 * coleHopfExp c v t x) • gradX v t x := by
  ext i; simpa [gradX_apply, partialX_apply] using spatialPartial_coleHopfExp c hx i x

/-- Spatial Hessian entries of `coleHopfExp c v`. -/
theorem hessianX_coleHopfExp {d : ℕ} (c : ℝ) {v : ℝ → Euc d → ℝ} {t : ℝ}
    (hx : ContDiff ℝ 2 (v t)) (x : Euc d) (i j : Fin d) :
    hessianX (coleHopfExp c v) t x i j =
      -c ^ 2 * coleHopfExp c v t x * hessianX v t x i j +
        c ^ 4 * coleHopfExp c v t x * (partialX i v t x * partialX j v t x) := by
  have hdiff1 : Differentiable ℝ (v t) :=
    (hx.of_le (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfactor1 : HasFDerivAt (fun y ↦ -c ^ 2 * coleHopfExp c v t y)
      ((-c ^ 2) • (Real.exp (-c ^ 2 * v t x) • ((-c ^ 2) • fderiv ℝ (v t) x))) x :=
    ((Real.hasDerivAt_exp (-c ^ 2 * v t x)).comp_hasFDerivAt x
      ((hdiff1 x).hasFDerivAt.const_mul (-c ^ 2))).const_mul (-c ^ 2)
  have hsp_c1 : ContDiff ℝ 1 (spatialPartial j (v t)) := by
    rw [spatialPartial_def]; exact (hx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have heval := congr_arg (fun L ↦ L (EuclideanSpace.single i 1))
    (hfactor1.fun_mul (hsp_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heval
  rw [hessianX_apply, spatialPartial_apply, funext (spatialPartial_coleHopfExp c hdiff1 j), heval,
    hessianX_apply, spatialPartial_apply, partialX_apply, partialX_apply, spatialPartial_apply,
    coleHopfExp_apply]; ring

/-- Trace-transpose quadratic form identity `\mathrm{Tr}(A A^\top (w w^\top)) = \|A^\top w\|^2`. -/
theorem trace_mul_transpose_rankOne {d q : ℕ} (A : Mat d q) (w : Euc d) :
    (∑ i : Fin d, ∑ k : Fin d, (∑ l : Fin q, A i l * A k l) * (w k * w i)) =
      ‖A.transpose.toEuclideanLin w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, toEuclideanLin_coord, Matrix.transpose_apply, Finset.sum_mul]
  calc ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin q, A i l * A k l * (w k * w i)
      = ∑ i : Fin d, ∑ l : Fin q, ∑ k : Fin d, A i l * A k l * (w k * w i) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : Fin q, ∑ i : Fin d, ∑ k : Fin d, A i l * A k l * (w k * w i) := Finset.sum_comm
    _ = ∑ l : Fin q, (∑ i : Fin d, A i l * w i) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Cole-Hopf second-order differential identity (`manuscript_r1.tex:2154-2162`). -/
theorem coleHopfExp_linearOp_eq {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) {v : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (ht : DifferentiableAt ℝ (fun s ↦ v s x) t) (hx : ContDiff ℝ 2 (v t)) :
    partialT (coleHopfExp c v) t x + inner ℝ (b t x) (gradX (coleHopfExp c v) t x) +
        (1 / 2 : ℝ) * Matrix.trace (σ t x * (σ t x).transpose * hessianX (coleHopfExp c v) t x) =
      -c ^ 2 * coleHopfExp c v t x * quadHjbOp b σ c v t x := by
  have htr : Matrix.trace (σ t x * (σ t x).transpose * hessianX (coleHopfExp c v) t x) =
      -c ^ 2 * coleHopfExp c v t x * Matrix.trace (σ t x * (σ t x).transpose * hessianX v t x) +
        c ^ 4 * coleHopfExp c v t x * ‖(σ t x).transpose.toEuclideanLin (gradX v t x)‖ ^ 2 := by
    rw [← trace_mul_transpose_rankOne (σ t x) (gradX v t x)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      hessianX_coleHopfExp c hx x, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib, gradX_apply, partialX_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [partialT_coleHopfExp c ht, gradX_coleHopfExp c
    ((hx.of_le (m := 1) (by norm_num)).differentiable one_ne_zero) x,
    real_inner_smul_right, htr, quadHjbOp_apply]; ring

/-- Cole-Hopf PDE linearization equivalence (`c ≠ 0`). -/
theorem coleHopfExp_linear_pde_iff {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    {c : ℝ} (hc : c ≠ 0) {T : ℝ} {v : ℝ → Euc d → ℝ} {g : Euc d → ℝ}
    (ht : ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hx : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (v t)) :
    ((∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, quadHjbOp b σ c v t x = 0) ∧ ∀ x : Euc d, v T x = g x) ↔
      ((∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, partialT (coleHopfExp c v) t x +
          inner ℝ (b t x) (gradX (coleHopfExp c v) t x) + (1 / 2 : ℝ) *
            Matrix.trace (σ t x * (σ t x).transpose * hessianX (coleHopfExp c v) t x) = 0) ∧
        ∀ x : Euc d, coleHopfExp c v T x = Real.exp (-c ^ 2 * g x)) :=
  have hc2 : -c ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc)
  and_congr ⟨fun hp t hm x ↦ by rw [coleHopfExp_linearOp_eq b σ c (ht t hm x) (hx t hm),
      hp t hm x, mul_zero], fun hl t hm x ↦ (mul_eq_zero.mp
      ((coleHopfExp_linearOp_eq b σ c (ht t hm x) (hx t hm)).symm.trans (hl t hm x))).resolve_left
      (mul_ne_zero hc2 (coleHopfExp_pos c v t x).ne')⟩
    ⟨fun h x ↦ by simp [coleHopfExp_apply, h x],
      fun h x ↦ mul_left_cancel₀ hc2 (Real.exp_injective (h x))⟩

/-- Extending `quadHjbOp = 0` from `[0, T)` to `[s, T]` via left-continuity at `T`. -/
theorem quadHjbOp_eq_zero_on_Icc_of_Ico {d q : ℕ} (b : ℝ → Euc d → Euc d)
    (σ : ℝ → Euc d → Mat d q) (c s T : ℝ) (v : ℝ → Euc d → ℝ) (hs0 : 0 ≤ s) (hs_lt : s < T)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hcont_T : ∀ y : Euc d, ContinuousWithinAt (fun t ↦ quadHjbOp b σ c v t y) (Set.Iio T) T) :
    ∀ u ∈ Set.Icc s T, ∀ y : Euc d, quadHjbOp b σ c v u y = 0 := fun u hu y ↦ by
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · exact tendsto_nhds_unique (hcont_T y) (tendsto_const_nhds.congr' (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_lt), self_mem_nhdsWithin]
        with t hts htT; exact (hpde t ⟨hs0.trans hts.le, htT⟩ y).symm))
  · exact hpde u ⟨hs0.trans hu.1, hu_lt⟩ y

/-- Explicit nonlinear value function for the `d`-dimensional Gaussian Cole-Hopf instantiation. -/
noncomputable def gaussianColeHopfValue {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d) (c T t : ℝ)
    (x : Euc d) : ℝ := -(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α x +
  (T - t) * (inner ℝ α b₀ + (1 / 2 : ℝ) * ‖σ₀.transpose.toEuclideanLin α‖ ^ 2)))

@[simp, grind =]
theorem gaussianColeHopfValue_apply {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d) (c T t : ℝ)
    (x : Euc d) : gaussianColeHopfValue b₀ α σ₀ c T t x = -(1 / c ^ 2) * Real.log
      (1 + Real.exp (inner ℝ α x +
        (T - t) * (inner ℝ α b₀ + (1 / 2 : ℝ) * ‖σ₀.transpose.toEuclideanLin α‖ ^ 2))) := by rfl

/-- Constant-coefficient `d`-dimensional Gaussian diffusion
`x + (t - s) b_0 + \sqrt{t - s} \sigma_0 \xi`. -/
noncomputable def gaussianColeHopfProcess {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d) (s : ℝ) (x : Euc d)
    (t : ℝ) (ω : Fin d → ℝ) : Euc d :=
  x + (t - s) • b₀ + Real.sqrt (t - s) • σ₀.toEuclideanLin (WithLp.toLp 2 ω)

@[simp, grind =]
theorem gaussianColeHopfProcess_apply {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d) (s : ℝ) (x : Euc d)
    (t : ℝ) (ω : Fin d → ℝ) : gaussianColeHopfProcess b₀ σ₀ s x t ω =
      x + (t - s) • b₀ + Real.sqrt (t - s) • σ₀.toEuclideanLin (WithLp.toLp 2 ω) := by rfl

/-- Constant exponential growth rate for the Gaussian Cole-Hopf value function. -/
noncomputable def gaussianColeHopfRate {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d) : ℝ :=
  inner ℝ α b₀ + (1 / 2 : ℝ) * ‖σ₀.transpose.toEuclideanLin α‖ ^ 2

@[simp, grind =]
theorem gaussianColeHopfRate_apply {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d) :
    gaussianColeHopfRate b₀ α σ₀ =
      inner ℝ α b₀ + (1 / 2 : ℝ) * ‖σ₀.transpose.toEuclideanLin α‖ ^ 2 := by rfl

/-- Exponential term in the denominator of `gaussianColeHopfValue`. -/
noncomputable def gaussianColeHopfExpTerm {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) : ℝ :=
  Real.exp (inner ℝ α y + (T - t) * gaussianColeHopfRate b₀ α σ₀)

@[simp, grind =]
theorem gaussianColeHopfExpTerm_apply {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) :
    gaussianColeHopfExpTerm b₀ α σ₀ T t y =
      Real.exp (inner ℝ α y + (T - t) * gaussianColeHopfRate b₀ α σ₀) := by rfl

/-- Cole-Hopf exponential `1 + gaussianColeHopfExpTerm` for `gaussianColeHopfValue`. -/
noncomputable def gaussianColeHopfDenom {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) : ℝ := 1 + gaussianColeHopfExpTerm b₀ α σ₀ T t y

@[simp, grind =]
theorem gaussianColeHopfDenom_apply {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) :
    gaussianColeHopfDenom b₀ α σ₀ T t y = 1 + gaussianColeHopfExpTerm b₀ α σ₀ T t y := by rfl

/-- Strict positivity of `gaussianColeHopfDenom`. -/
theorem gaussianColeHopfDenom_pos {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) : 0 < gaussianColeHopfDenom b₀ α σ₀ T t y := by
  dsimp [gaussianColeHopfDenom, gaussianColeHopfExpTerm]; positivity

/-- Identification of `coleHopfExp c (gaussianColeHopfValue ...)` with `gaussianColeHopfDenom`. -/
theorem coleHopfExp_gaussianColeHopfValue {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T : ℝ) {c : ℝ} (hc : c ≠ 0) :
    coleHopfExp c (gaussianColeHopfValue b₀ α σ₀ c T) = gaussianColeHopfDenom b₀ α σ₀ T := by
  ext t y
  rw [coleHopfExp_apply, show -c ^ 2 * gaussianColeHopfValue b₀ α σ₀ c T t y =
      Real.log (gaussianColeHopfDenom b₀ α σ₀ T t y) by
    dsimp [gaussianColeHopfValue, gaussianColeHopfDenom, gaussianColeHopfExpTerm,
      gaussianColeHopfRate]; field_simp [pow_ne_zero 2 hc],
    Real.exp_log (gaussianColeHopfDenom_pos b₀ α σ₀ T t y)]

/-- Time-differentiability of `gaussianColeHopfValue`. -/
theorem differentiableAt_gaussianColeHopfValue_t {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (c T t : ℝ) (y : Euc d) :
    DifferentiableAt ℝ (fun r ↦ gaussianColeHopfValue b₀ α σ₀ c T r y) t :=
  (((((((hasDerivAt_id t).const_sub T).mul_const _).const_add (inner ℝ α y)).exp.const_add
    1).log (gaussianColeHopfDenom_pos b₀ α σ₀ T t y).ne').const_mul _).differentiableAt

/-- Spatial `C^2` smoothness of `gaussianColeHopfValue`. -/
theorem contDiff_gaussianColeHopfValue_x {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (c T t : ℝ) : ContDiff ℝ 2 (gaussianColeHopfValue b₀ α σ₀ c T t) :=
  contDiff_const.mul ((contDiff_const.add (Real.contDiff_exp.comp
    ((innerSL ℝ α).contDiff.add contDiff_const))).log fun y ↦
    (gaussianColeHopfDenom_pos b₀ α σ₀ T t y).ne')

private lemma partialT_gaussianColeHopfDenom {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) : partialT (gaussianColeHopfDenom b₀ α σ₀ T) t y =
      -gaussianColeHopfRate b₀ α σ₀ * gaussianColeHopfExpTerm b₀ α σ₀ T t y := by
  let rate := gaussianColeHopfRate b₀ α σ₀
  have hd : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (inner ℝ α y + (T - r) * rate))
      (Real.exp (inner ℝ α y + (T - t) * rate) * (-1 * rate)) t :=
    ((((hasDerivAt_id t).const_sub T).mul_const rate).const_add (inner ℝ α y)).exp.const_add 1
  rw [partialT_apply]; change deriv (fun r : ℝ ↦ 1 + Real.exp (inner ℝ α y + (T - r) * rate)) t = _
  rw [hd.deriv]; dsimp [gaussianColeHopfExpTerm]; ring

private lemma inner_single_one {d : ℕ} (α : Euc d) (j : Fin d) :
    inner ℝ α (EuclideanSpace.single j 1) = α j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma hasFDerivAt_gaussianColeHopfExpTerm {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) : HasFDerivAt (gaussianColeHopfExpTerm b₀ α σ₀ T t)
      (gaussianColeHopfExpTerm b₀ α σ₀ T t y • innerSL ℝ α) y :=
  ((innerSL ℝ α).hasFDerivAt.add_const ((T - t) * gaussianColeHopfRate b₀ α σ₀)).exp

/-- Spatial coordinate derivative of `gaussianColeHopfDenom`. -/
theorem spatialPartial_gaussianColeHopfDenom {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (j : Fin d) (y : Euc d) :
    spatialPartial j (gaussianColeHopfDenom b₀ α σ₀ T t) y =
      gaussianColeHopfExpTerm b₀ α σ₀ T t y * α j := by
  rw [spatialPartial_apply]
  change (fderiv ℝ (fun x ↦ 1 + gaussianColeHopfExpTerm b₀ α σ₀ T t x) y) _ = _
  rw [((hasFDerivAt_gaussianColeHopfExpTerm b₀ α σ₀ T t y).const_add 1).fderiv]
  simp [innerSL_apply_apply, inner_single_one]

private lemma hessianX_gaussianColeHopfDenom {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (T t : ℝ) (y : Euc d) (i j : Fin d) :
    hessianX (gaussianColeHopfDenom b₀ α σ₀ T) t y i j =
      gaussianColeHopfExpTerm b₀ α σ₀ T t y * (α i * α j) := by
  have hev := congr_arg (fun L ↦ L (EuclideanSpace.single i 1))
    ((hasFDerivAt_gaussianColeHopfExpTerm b₀ α σ₀ T t y).mul_const (α j)).fderiv
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_single_one] at hev
  rw [hessianX_apply, spatialPartial_apply,
    funext (spatialPartial_gaussianColeHopfDenom b₀ α σ₀ T t j), hev]; ring

/-- `gaussianColeHopfValue` solves `quadHjbOp = 0` everywhere on `ℝ × ℝ^d`. -/
theorem quadHjbOp_gaussianColeHopfValue {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    {c : ℝ} (hc : c ≠ 0) (T t : ℝ) (y : Euc d) :
    quadHjbOp (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c (gaussianColeHopfValue b₀ α σ₀ c T) t y = 0 := by
  have hlin := coleHopfExp_linearOp_eq (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c
    (differentiableAt_gaussianColeHopfValue_t b₀ α σ₀ c T t y)
    (contDiff_gaussianColeHopfValue_x b₀ α σ₀ c T t)
  rw [coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc, partialT_gaussianColeHopfDenom,
    show gradX (gaussianColeHopfDenom b₀ α σ₀ T) t y = gaussianColeHopfExpTerm b₀ α σ₀ T t y • α
      by ext i; simpa [gradX_apply, partialX_apply] using
        spatialPartial_gaussianColeHopfDenom b₀ α σ₀ T t i y,
    real_inner_smul_right, show Matrix.trace (σ₀ * σ₀.transpose *
        hessianX (gaussianColeHopfDenom b₀ α σ₀ T) t y) =
        gaussianColeHopfExpTerm b₀ α σ₀ T t y * ‖σ₀.transpose.toEuclideanLin α‖ ^ 2 by
      rw [← trace_mul_transpose_rankOne σ₀ α]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        hessianX_gaussianColeHopfDenom, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at hlin
  dsimp [gaussianColeHopfRate] at hlin; rw [real_inner_comm b₀ α] at hlin
  have hmul : -c ^ 2 * gaussianColeHopfDenom b₀ α σ₀ T t y *
      quadHjbOp (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c (gaussianColeHopfValue b₀ α σ₀ c T) t y = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hc)) (gaussianColeHopfDenom_pos b₀ α σ₀ T t y).ne')

/-- Non-vanishing spatial Hessian of `gaussianColeHopfValue` when `α ≠ 0`. -/
theorem hessianX_gaussianColeHopfValue_ne_zero {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    {c : ℝ} (hc : c ≠ 0) (T : ℝ) (hα : α ≠ 0) :
    hessianX (gaussianColeHopfValue b₀ α σ₀ c T) 0 0 ≠ 0 := by
  intro hH0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (by ext j; exact hall j)
  have hx_c2 := contDiff_gaussianColeHopfValue_x b₀ α σ₀ c T 0
  have hid := hessianX_coleHopfExp c hx_c2 0 i i
  have hgrad_id := spatialPartial_coleHopfExp c
    ((hx_c2.of_le (m := 1) (by norm_num)).differentiable one_ne_zero) i 0
  rw [coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc, spatialPartial_gaussianColeHopfDenom,
    spatialPartial_apply, ← partialX_apply] at hgrad_id
  rw [coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc,
    show hessianX (gaussianColeHopfValue b₀ α σ₀ c T) 0 0 i i = 0 by rw [hH0]; rfl,
    hessianX_gaussianColeHopfDenom, mul_zero, zero_add] at hid
  set e0 : ℝ := gaussianColeHopfExpTerm b₀ α σ₀ T 0 0
  have he0 : 0 < e0 := Real.exp_pos _
  rw [show gaussianColeHopfDenom b₀ α σ₀ T 0 0 = 1 + e0 from rfl] at hgrad_id hid
  have hsq : (-c ^ 2 * (1 + e0) * partialX i (gaussianColeHopfValue b₀ α σ₀ c T) 0 0) ^ 2 =
      (e0 * α i) ^ 2 := by rw [← hgrad_id]
  have hmul := congr_arg ((1 + e0) * ·) hid
  nlinarith [mul_pos he0 (mul_self_pos.mpr hi)]

private lemma gaussianColeHopf_terminal_integral {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ≤ T) (x : Euc d) :
    (∫ ω : Fin d → ℝ, Real.exp (-c ^ 2 * (-(1 / c ^ 2) *
        Real.log (1 + Real.exp (inner ℝ α (gaussianColeHopfProcess b₀ σ₀ s x T ω)))))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) = gaussianColeHopfDenom b₀ α σ₀ T s x := by
  let u := σ₀.transpose.toEuclideanLin α
  let fprod : Fin d → ℝ → ℝ := fun j z ↦ Real.exp ((Real.sqrt (T - s) * u j) * z)
  have hprod_int : Integrable (fun ω : Fin d → ℝ ↦ ∏ j : Fin d, fprod j (ω j))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal _
  have hYT_eq : ∀ ω : Fin d → ℝ, Real.exp (-c ^ 2 * (-(1 / c ^ 2) *
      Real.log (1 + Real.exp (inner ℝ α (gaussianColeHopfProcess b₀ σ₀ s x T ω))))) =
      1 + Real.exp (inner ℝ α x + (T - s) * inner ℝ α b₀) * ∏ j : Fin d, fprod j (ω j) := by
    intro ω
    rw [show -c ^ 2 * (-(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α
        (gaussianColeHopfProcess b₀ σ₀ s x T ω)))) =
        Real.log (1 + Real.exp (inner ℝ α (gaussianColeHopfProcess b₀ σ₀ s x T ω))) by
      field_simp [pow_ne_zero 2 hc], Real.exp_log (by positivity),
      show inner ℝ α (gaussianColeHopfProcess b₀ σ₀ s x T ω) =
          (inner ℝ α x + (T - s) * inner ℝ α b₀) + ∑ j : Fin d, (Real.sqrt (T - s) * u j) * ω j by
        rw [gaussianColeHopfProcess_apply, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm (σ₀.toEuclideanLin _) α,
          inner_toEuclideanLin_eq_transpose]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          Finset.mul_sum, mul_assoc]; rfl, Real.exp_add, Real.exp_sum]
  have hmgf_prod : ∫ ω : Fin d → ℝ, (∏ j : Fin d, fprod j (ω j))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      Real.exp ((T - s) * ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod fprod]
    have h1d : ∀ j : Fin d, ∫ z, fprod j z ∂gaussianReal 0 1 =
        Real.exp ((T - s) * ((1 / 2 : ℝ) * (u j) ^ 2)) := fun j ↦ by
      change mgf (fun z : ℝ ↦ z) (gaussianReal 0 1) (Real.sqrt (T - s) * u j) = _
      rw [mgf_fun_id_gaussianReal]; dsimp only
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs)]; simp only [NNReal.coe_one]; congr 1; ring
    simp_rw [h1d, ← Real.exp_sum, ← Finset.mul_sum]
    congr 3; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hYT_eq]
  rw [integral_add (integrable_const 1) (hprod_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hmgf_prod, ← Real.exp_add]
  dsimp [gaussianColeHopfDenom, gaussianColeHopfExpTerm, gaussianColeHopfRate, u]; congr 2; ring

/-- Concrete `d`-dimensional Gaussian diffusion instantiation (`d ≥ 1`) of `quadHjbOp = 0`,
nonzero spatial Hessian, and the Cole-Hopf log-exponential expectation formula. -/
theorem coleHopf_gaussian_diffusion_solution {d : ℕ} (hd : 1 ≤ d) (b₀ α : Euc d) (σ₀ : Mat d d)
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d) :
    (∀ t : ℝ, ∀ y : Euc d, quadHjbOp (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c
        (gaussianColeHopfValue b₀ α σ₀ c T) t y = 0) ∧
      (∀ y : Euc d, gaussianColeHopfValue b₀ α σ₀ c T T y =
        -(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α y))) ∧
      (α ≠ 0 → hessianX (gaussianColeHopfValue b₀ α σ₀ c T) 0 0 ≠ 0) ∧
      (∃ α₀ : Euc d, hessianX (gaussianColeHopfValue b₀ α₀ σ₀ c T) 0 0 ≠ 0) ∧
      gaussianColeHopfValue b₀ α σ₀ c T s x = -(1 / c ^ 2) * Real.log (∫ ω : Fin d → ℝ,
        Real.exp (-c ^ 2 * (-(1 / c ^ 2) *
          Real.log (1 + Real.exp (inner ℝ α (gaussianColeHopfProcess b₀ σ₀ s x T ω)))))
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
  refine ⟨quadHjbOp_gaussianColeHopfValue b₀ α σ₀ hc T,
    fun y ↦ by simp [gaussianColeHopfValue_apply],
    hessianX_gaussianColeHopfValue_ne_zero b₀ α σ₀ hc T, ⟨EuclideanSpace.single ⟨0, hd⟩ 1,
      hessianX_gaussianColeHopfValue_ne_zero b₀ _ σ₀ hc T fun h0 ↦ by
        simpa using congr_arg (fun w : Euc d ↦ w ⟨0, hd⟩) h0⟩, ?_⟩
  rw [gaussianColeHopf_terminal_integral b₀ α σ₀ hc hs.2 x,
    ← coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc, coleHopfExp_apply, Real.log_exp]
  field_simp [pow_ne_zero 2 hc]

/-- Continuous-time `d`-dimensional constant-coefficient Gaussian SDE path on
`MultiWienerSpace (Fin d)`: `X_t(\omega) = x + t b_0 + \sigma_0 W_t(\omega)`. -/
noncomputable def gaussianSdePath {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d) (x : Euc d)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : Euc d :=
  x + (t : ℝ) • b₀ + σ₀.toEuclideanLin (WithLp.toLp 2 fun j : Fin d ↦ multiWienerCoord j t ω)

theorem gaussianSdePath_def {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d) (x : Euc d) :
    gaussianSdePath b₀ σ₀ x = fun (t : ℝ≥0) ω ↦ x + (t : ℝ) • b₀ +
      σ₀.toEuclideanLin (WithLp.toLp 2 fun j : Fin d ↦ multiWienerCoord j t ω) := by rfl

@[simp, grind =]
theorem gaussianSdePath_apply {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d) (x : Euc d) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : gaussianSdePath b₀ σ₀ x t ω = x + (t : ℝ) • b₀ +
      σ₀.toEuclideanLin (WithLp.toLp 2 fun j : Fin d ↦ multiWienerCoord j t ω) := by rfl

private lemma isMultiLocalItoProcess_affine_wienerSum {d : ℕ} (z₀ a₀ : ℝ) (v : Fin d → ℝ) :
    IsMultiLocalItoProcess (κ := Fin d)
      (fun t ω ↦ z₀ + a₀ * (t : ℝ) + ∑ j : Fin d, v j * multiWienerCoord j t ω)
      (fun _ ↦ z₀) (fun _ _ ↦ a₀) (fun k _ _ ↦ v k) := by
  classical
  have hdet : IsMultiLocalItoProcess (κ := Fin d) (fun t _ ↦ z₀ + a₀ * (t : ℝ))
      (fun _ ↦ z₀) (fun _ _ ↦ a₀) (fun _ _ _ ↦ 0) := .of_isBoundedMultiItoProcess <| by
    simpa using isBoundedMultiItoProcess_deterministic (κ := Fin d) (fun r ↦ z₀ + a₀ * r)
      (fun _ ↦ a₀) (fun r ↦ by simpa using ((hasDerivAt_id r).const_mul a₀).const_add z₀)
      continuous_const
  have hsum (S : Finset (Fin d)) : IsMultiLocalItoProcess (κ := Fin d)
      (fun t ω ↦ ∑ j ∈ S, v j * multiWienerCoord j t ω)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k _ _ ↦ if k ∈ S then v k else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa using (IsMultiLocalItoProcess.const (κ := Fin d) (ξ := fun _ ↦ (0 : ℝ))
        stronglyMeasurable_const)
    | @insert k S hk ih =>
      have hpred_S : IsStronglyPredictable (multiWienerFiltration (Fin d))
          (fun t ω ↦ ∑ j ∈ insert k S, v j * multiWienerCoord j t ω) := by
        change StronglyMeasurable[(multiWienerFiltration (Fin d)).predictable] _
        rw [show Function.uncurry (fun t ω ↦ ∑ j ∈ insert k S, v j * multiWienerCoord j t ω) =
            ∑ j ∈ insert k S, Function.uncurry (fun t ω ↦ v j * multiWienerCoord j t ω) from
          funext fun ⟨t, ω⟩ ↦ by simp]
        exact Finset.stronglyMeasurable_sum _ fun j _ ↦ ((adapted_multiWienerCoord
          j).stronglyAdapted.isStronglyPredictable_of_continuous
          (continuous_multiWienerCoord j)).const_mul (v j)
      exact (ih.add ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin d) k).smul
        (v k))).congr_ae hpred_S stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
        (.of_forall fun _ _ ↦ by simp only [Pi.add_apply, Finset.sum_insert hk]; ring)
        (.of_forall fun _ ↦ by simp) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
        (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          by_cases hj : j = k <;> by_cases hjm : j ∈ S <;> simp [hj, hjm, hk])
  have hall := hdet.add (hsum Finset.univ)
  exact hall.congr_ae hall.isStronglyPredictable_X stronglyMeasurable_const
    (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)

/-- Explicit integrability and exponential moment identity for linear combinations of
`MultiWienerSpace` coordinates. -/
theorem integrable_and_integral_exp_linear_multiWiener {d : ℕ} (c₀ : ℝ) (v : Fin d → ℝ)
    (t : ℝ≥0) : Integrable (fun ω : MultiWienerSpace (Fin d) ↦
        Real.exp (c₀ + ∑ j : Fin d, v j * multiWienerCoord j t ω)) (multiWienerMeasure (Fin d)) ∧
      (∫ ω : MultiWienerSpace (Fin d),
        Real.exp (c₀ + ∑ j : Fin d, v j * multiWienerCoord j t ω)
        ∂(multiWienerMeasure (Fin d))) =
        Real.exp (c₀ + (t : ℝ) * (∑ j : Fin d, (v j) ^ 2) / 2) := by
  let fprod : Fin d → SingleWienerSpace → ℝ := fun j y ↦ Real.exp (v j * gluedWienerProcess t y)
  have hdecomp : ∀ ω : MultiWienerSpace (Fin d), Real.exp (c₀ + ∑ j : Fin d, v j *
      multiWienerCoord j t ω) = Real.exp c₀ * ∏ j : Fin d, fprod j (ω j) := fun ω ↦ by
    rw [Real.exp_add, Real.exp_sum]; simp only [fprod, multiWienerCoord_apply]
  have hlaw : HasLaw (gluedWienerProcess t) (gaussianReal 0 t) stdWienerInfinitePi := by
    simpa [show gluedWienerProcess t - gluedWienerProcess 0 = gluedWienerProcess t from
        funext fun y ↦ by simp [gluedWienerProcess_zero]] using
      hasLaw_sub_gluedWienerProcess (bot_le : (0 : ℝ≥0) ≤ t)
  simp_rw [hdecomp]
  refine ⟨Integrable.const_mul (by
    rw [multiWienerMeasure_def]
    exact MeasureTheory.Integrable.fintype_prod fun j ↦
      hlaw.integrable_comp (integrable_exp_mul_gaussianReal (v j))) _, ?_⟩
  have h1d : ∀ j : Fin d, ∫ y : SingleWienerSpace, fprod j y ∂stdWienerInfinitePi =
      Real.exp ((t : ℝ) * (v j) ^ 2 / 2) := fun j ↦ by
    rw [show fprod j = (fun z : ℝ ↦ Real.exp (v j * z)) ∘ gluedWienerProcess t from rfl,
      hlaw.integral_comp (by fun_prop)]
    change mgf (fun z : ℝ ↦ z) (gaussianReal 0 t) (v j) = _; rw [mgf_fun_id_gaussianReal]; simp
  rw [integral_const_mul, multiWienerMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod fprod]
  simp_rw [h1d, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, ← Real.exp_add]

/-- End-to-end continuous-time `d`-dimensional Brownian SDE Cole-Hopf verification on canonical
product Wiener space `MultiWienerSpace (Fin d)` via `IsMultiLocalItoProcess.comp_contDiff` and
`IsMultiItoProcess.integral_eq`. -/
theorem coleHopf_gaussian_sde_verification {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d) :
    let t₀ : ℝ≥0 := ⟨T - s, sub_nonneg.mpr hs.2⟩
    let v := gaussianColeHopfValue b₀ α σ₀ c T
    let g : Euc d → ℝ := fun y ↦ -(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α y))
    (∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ gaussianSdePath b₀ σ₀ x t ω i)
      (fun _ ↦ x i) (fun _ _ ↦ b₀ i) (fun j _ _ ↦ σ₀ i j)) ∧
    IsMultiLocalItoProcess
      (fun t ω ↦ coleHopfExp c v (s + t) (gaussianSdePath b₀ σ₀ x t ω))
      (fun _ ↦ coleHopfExp c v s x) (fun _ _ ↦ 0)
      (fun k t ω ↦ ∑ i : Fin d, (-c ^ 2 * coleHopfExp c v (s + t) (gaussianSdePath b₀ σ₀ x t ω) *
        partialX i v (s + t) (gaussianSdePath b₀ σ₀ x t ω)) * σ₀ i k) ∧
    Integrable (fun ω ↦ Real.exp (-c ^ 2 * g (gaussianSdePath b₀ σ₀ x t₀ ω)))
      (multiWienerMeasure (Fin d)) ∧
    v s x = -(1 / c ^ 2) * Real.log (∫ ω,
      Real.exp (-c ^ 2 * g (gaussianSdePath b₀ σ₀ x t₀ ω)) ∂(multiWienerMeasure (Fin d))) := by
  extract_lets t₀ v g
  let u : Euc d := σ₀.transpose.toEuclideanLin α
  let z₀ : ℝ := inner ℝ α x + (T - s) * gaussianColeHopfRate b₀ α σ₀
  let a₀ : ℝ := -(1 / 2 : ℝ) * ‖u‖ ^ 2
  let Z : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
    fun t ω ↦ z₀ + a₀ * (t : ℝ) + ∑ j : Fin d, u j * multiWienerCoord j t ω
  let E : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun t ω ↦ Real.exp (Z t ω)
  have hE_raw := (isMultiLocalItoProcess_affine_wienerSum z₀ a₀ u).comp_contDiff
    (Real.contDiff_exp (n := 2))
  have hE : IsMultiLocalItoProcess E (fun _ ↦ Real.exp z₀) (fun _ _ ↦ 0)
      (fun k t ω ↦ E t ω * u k) :=
    hE_raw.congr_ae hE_raw.isStronglyPredictable_X stronglyMeasurable_const
      (fun k ↦ hE_raw.isStronglyPredictable_X.mul_const (u k)) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ rfl) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        dsimp only [E, a₀]; rw [Real.deriv_exp, Real.deriv_exp, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]; ring)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by dsimp only [E]; rw [Real.deriv_exp])
  have hExp_eq : ∀ (t : ℝ≥0) ω, gaussianColeHopfExpTerm b₀ α σ₀ T (s + (t : ℝ))
      (gaussianSdePath b₀ σ₀ x t ω) = E t ω := fun t ω ↦ by
    dsimp [gaussianColeHopfExpTerm, E, Z]
    rw [show inner ℝ α (gaussianSdePath b₀ σ₀ x t ω) =
        inner ℝ α x + (t : ℝ) * inner ℝ α b₀ + ∑ j : Fin d, u j * multiWienerCoord j t ω by
      rw [gaussianSdePath_apply, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_comm (σ₀.toEuclideanLin _) α, inner_toEuclideanLin_eq_transpose]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]; rfl]
    congr 1; dsimp [z₀, a₀, gaussianColeHopfRate, u]; ring
  have hY_eq : ∀ (t : ℝ≥0) ω,
      coleHopfExp c v (s + (t : ℝ)) (gaussianSdePath b₀ σ₀ x t ω) = 1 + E t ω := fun t ω ↦ by
    rw [coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc]; exact congrArg (1 + ·) (hExp_eq t ω)
  have hbY_eq : ∀ k (t : ℝ≥0) ω, (∑ i : Fin d, (-c ^ 2 * coleHopfExp c v (s + (t : ℝ))
      (gaussianSdePath b₀ σ₀ x t ω) * partialX i v (s + (t : ℝ)) (gaussianSdePath b₀ σ₀ x t ω)) *
      σ₀ i k) = E t ω * u k := fun k t ω ↦ by
    have hdiff : Differentiable ℝ (v (s + (t : ℝ))) := ((contDiff_gaussianColeHopfValue_x b₀ α σ₀
      c T (s + t)).of_le (m := 1) (by norm_num)).differentiable one_ne_zero
    simp_rw [show ∀ i : Fin d, -c ^ 2 * coleHopfExp c v (s + (t : ℝ))
        (gaussianSdePath b₀ σ₀ x t ω) * partialX i v (s + (t : ℝ))
          (gaussianSdePath b₀ σ₀ x t ω) = E t ω * α i from fun i ↦ by
      rw [partialX_apply, ← spatialPartial_apply, ← spatialPartial_coleHopfExp c hdiff i,
        coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc, spatialPartial_gaussianColeHopfDenom,
        hExp_eq], show u k = ∑ i : Fin d, σ₀ i k * α i by
      simp [u, toEuclideanLin_coord, Matrix.transpose_apply], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpath0 : gaussianSdePath b₀ σ₀ x 0 (fun _ _ ↦ 0) = x := by
    ext i; simp [gaussianSdePath_apply, multiWienerCoord_zero, Matrix.mulVec, dotProduct]
  have h0 : (1 : ℝ) + Real.exp z₀ = coleHopfExp c v s x := by
    have hY0 := (hY_eq 0 (fun _ _ ↦ 0)).symm
    rw [hpath0, NNReal.coe_zero, add_zero] at hY0; simpa [E, Z, multiWienerCoord_zero] using hY0
  have hE_L2 : ∀ t : ℝ≥0, MemLp (E t) 2 (multiWienerMeasure (Fin d)) ∧
      ∫ ω, (E t ω) ^ 2 ∂(multiWienerMeasure (Fin d)) = Real.exp (2 * z₀ + (t : ℝ) * ‖u‖ ^ 2) := by
    intro t
    have hsq_eq : ∀ ω, (E t ω) ^ 2 = Real.exp ((2 * z₀ + 2 * a₀ * (t : ℝ)) +
        ∑ j : Fin d, (2 * u j) * multiWienerCoord j t ω) := fun ω ↦ by
      dsimp only [E, Z]; rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat, mul_add, Finset.mul_sum, mul_assoc]
    obtain ⟨hInt, hEq⟩ := integrable_and_integral_exp_linear_multiWiener
      (2 * z₀ + 2 * a₀ * (t : ℝ)) (fun j ↦ 2 * u j) t
    refine ⟨(memLp_two_iff_integrable_sq (((hE.isStronglyPredictable_X.stronglyAdapted t).mono
      ((multiWienerFiltration (Fin d)).le t)).aestronglyMeasurable)).mpr
      (by simpa only [hsq_eq] using hInt), ?_⟩
    simp_rw [hsq_eq]; rw [hEq, show ∑ j : Fin d, (2 * u j) ^ 2 = 4 * ‖u‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]; ring]
    dsimp [a₀]; congr 1; ring
  have hb_bi : ∀ k : Fin d, TauCeti.BrownianIntegrable (multiWienerFiltration (Fin d))
      (multiWienerMeasure (Fin d)) (fun t ω ↦ E t ω * u k) := fun k ↦
    brownianIntegrable_of_uniform_L2_bound (hE.isStronglyPredictable_X.mul_const (u k)) fun T₀ ↦
      ⟨(u k) ^ 2 * Real.exp (2 * z₀ + (T₀ : ℝ) * ‖u‖ ^ 2), fun t ht ↦ by
        obtain ⟨hmem, hsq⟩ := hE_L2 t; refine ⟨hmem.mul_const (u k), ?_⟩
        rw [show ∫ ω, (E t ω * u k) ^ 2 ∂(multiWienerMeasure (Fin d)) =
            (u k) ^ 2 * ∫ ω, (E t ω) ^ 2 ∂(multiWienerMeasure (Fin d)) by
          simp_rw [mul_pow, mul_comm _ ((u k) ^ 2), integral_const_mul], hsq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          nlinarith [show (t : ℝ) ≤ (T₀ : ℝ) from NNReal.coe_le_coe.mpr ht, sq_nonneg ‖u‖]))
          (sq_nonneg _)⟩
  have hE_ito : IsMultiItoProcess (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d))
      (multiWienerMeasure (Fin d)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      E (fun _ ↦ Real.exp z₀) (fun _ _ ↦ 0) (fun k t ω ↦ E t ω * u k) := by
    refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
      hE.isStronglyPredictable_X, hE.ae_continuous_X, fun t ↦ (hE_L2 t).1,
      TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
      hb_bi, fun t ↦ ?_⟩
    filter_upwards [hE.eq_indist.ae_eq_eval t,
      (multiWienerLocalItoIntegral_eq_multiItoIntegral hb_bi).ae_eq_eval t] with ω h1 h2
    simpa [multiItoIntegral_apply] using h1.trans (congrArg (Real.exp z₀ +
      (∫ s in Set.Ioc 0 t, (0 : ℝ) ∂TauCeti.nnvolume) + ·) h2)
  have hterm_eq : ∀ ω, Real.exp (-c ^ 2 * g (gaussianSdePath b₀ σ₀ x t₀ ω)) =
      1 + E t₀ ω := fun ω ↦ by
    have hT_eq : s + (t₀ : ℝ) = T := by change s + (T - s) = T; ring
    have hvg : ∀ y, v T y = g y := fun y ↦ by simp [v, g, gaussianColeHopfValue_apply]
    simpa [hT_eq, ← hvg, coleHopfExp_apply] using hY_eq t₀ ω
  have hE_int : Integrable (E t₀) (multiWienerMeasure (Fin d)) := (hE_L2 t₀).1.integrable one_le_two
  refine ⟨fun i ↦ ?_, ((IsMultiLocalItoProcess.const (κ := Fin d) (ξ := fun _ ↦ (1 : ℝ))
      stronglyMeasurable_const).add hE).congr_ae (by
      rw [show (fun (t : ℝ≥0) ω ↦ coleHopfExp c v (s + (t : ℝ)) (gaussianSdePath b₀ σ₀ x t ω)) =
          fun t ω ↦ 1 + E t ω from funext fun t ↦ funext fun ω ↦ hY_eq t ω]
      exact (continuous_const.add continuous_id).comp_stronglyMeasurable hE.isStronglyPredictable_X)
      stronglyMeasurable_const (fun k ↦ by
        rw [show (fun (t : ℝ≥0) ω ↦ ∑ i : Fin d, (-c ^ 2 * coleHopfExp c v (s + (t : ℝ))
            (gaussianSdePath b₀ σ₀ x t ω) * partialX i v (s + (t : ℝ))
            (gaussianSdePath b₀ σ₀ x t ω)) * σ₀ i k) = fun t ω ↦ E t ω * u k from
          funext fun t ↦ funext fun ω ↦ hbY_eq k t ω]
        exact hE.isStronglyPredictable_X.mul_const (u k))
      (.of_forall fun t ω ↦ by simp only [Pi.add_apply, hY_eq])
      (.of_forall fun _ ↦ by simp only [Pi.add_apply, h0])
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by change (0 : ℝ) + 0 = 0; ring)
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by rw [zero_add, hbY_eq]),
    by simp_rw [hterm_eq]; exact (integrable_const 1).add hE_int, ?_⟩
  · rw [show (fun (t : ℝ≥0) ω ↦ gaussianSdePath b₀ σ₀ x t ω i) =
        fun (t : ℝ≥0) ω ↦ x i + b₀ i * (t : ℝ) + ∑ j : Fin d, σ₀ i j * multiWienerCoord j t ω by
      ext t ω; simp [gaussianSdePath_apply, Matrix.mulVec, dotProduct]; ring]
    exact isMultiLocalItoProcess_affine_wienerSum (x i) (b₀ i) (fun j ↦ σ₀ i j)
  · simp_rw [hterm_eq]
    rw [integral_add (integrable_const 1) hE_int, integral_const, probReal_univ, one_smul,
      show ∫ ω, E t₀ ω ∂(multiWienerMeasure (Fin d)) = Real.exp z₀ from by
        simpa using hE_ito.integral_eq (fun _ ↦ .of_forall (continuous_multiWienerCoord _)) t₀,
      h0, coleHopfExp_apply, Real.log_exp]
    field_simp [pow_ne_zero 2 hc]

end ColeHopf

end Papers.arxiv_2506_20308

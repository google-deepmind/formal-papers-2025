module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "Universal Solution to
   Kronecker Product Decomposition", arXiv:2509.22373, https://arxiv.org/abs/2509.22373.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import Papers.arxiv_2509_22373.Prerequisites.LinearAlgebra.SemiTensorProduct.HeadIndexMDA
public import Papers.arxiv_2509_22373.Prerequisites.LinearAlgebra.SemiTensorProduct.AlternatingLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kronecker Product Decomposition of Hypervectors

Formalization of Section 4 of Daizhan Cheng, *Universal Solution to Kronecker Product
Decomposition* (`arXiv:2509.22373v1`), covering:

1. **Monic Decomposition Algorithm (MDA)**: head-index and head-value factorization across
   iterated Kronecker vector products, vector Kronecker decomposability, projective scale
   uniqueness, Kronecker-product structure of MDA slice projectors, exact monic decomposition,
   decomposability verification, and simultaneous versus step-by-step decomposition on
   `ℝ^{3 × 4 × 2}`.
2. **Approximate Decomposition**: monic-anchored tail parameterization, squared Euclidean residual
   error and its coordinate partial derivatives, modewise convex quadratic structure, global
   least-squares minimizer existence, monotone convergence of cyclic modewise alternating least
   squares, and explicit `ℝ^{3 × 4 × 2}` approximation benchmarks showing that MDA projections do
   not generally attain the global least-squares minimum.
3. **Finite-Sum Decomposition**: exact recursive MDA head-index deflation with strict head-index
   growth and finite termination within `∏ s, n s` steps, finite-step `ε`-termination of greedy
   least-squares deflation, recursive two-factor splitting of multi-fold vector Kronecker products,
   and an explicit three-term exact sum decomposition on `ℝ^{3 × 4 × 2}`.

## Main declarations

* Section 4.1 (MDA): `headIndex_iteratedKron`, `headModes_iteratedKron`, `headVal_iteratedKron`,
  `IsVecDecomposable`, `iteratedKron_eq_iff_scale`, `mdaProjector_eq_kronecker`, `mdaFactors`,
  `mda_exact_decomp`, `isVecDecomposable_iff_mda`, `example_mda_simultaneous_and_stepwise`.
* Section 4.2 (Approximate KPD): `monicEmbed`, `monicInitialTail`, `monicApproxError`,
  `monicApproxPartialDeriv`, `monicGradStep`, `hasDerivAt_monicApproxError_coord`,
  `monicApproxError_mode_quadratic`, `exists_best_vec_approx`, `cyclic_sva_monotone_convergent`,
  `example_mda_approx_error`, `example_ls_approx_improvement`.
* Section 4.3 (Finite-sum KPD): `mdaDeflationTerm`, `mdaDeflationResidual`,
  `mdaDeflation_eq_sub_sum`, `mdaDeflation_headIndex_lt`, `mdaDeflation_terminates_le_dim`,
  `greedyLS_eps_termination`, `iteratedSemiTensorVec_split_head`, `example_finite_sum_decomp`.

## Source correspondence

Corresponds to `kronpd-v1.tex`, Section 4 (`arXiv:2509.22373v1`):
* `\label{pkd.1.2.2}`, `\label{kd.1.2.1}`: `headIndex_iteratedKron`, `headModes_iteratedKron`,
  `headVal_iteratedKron`.
* `\label{dkd.1.2.3}`, `\label{kd.1.2.2}`: `IsVecDecomposable`, `isVecDecomposable_def`,
  `isVecDecomposable_iff`.
* `\label{pkd.1.2.4}`, `\label{kd.1.2.3}`: `iteratedKron_eq_iff_scale`.
* `\label{kd.1.2.4}`: `mdaProjector_eq_kronecker`.
* `\label{pkd.1.2.5}`, `\label{rkd.1.2.501}`: `mdaFactors`, `mda_exact_decomp`,
  `isVecDecomposable_iff_mda`.
* `\label{ekd.1.2.6}`: `exVec126`, `example_mda_simultaneous_and_stepwise`.
* `\label{ekd.1.3.2}`: `exVec132`, `example_mda_approx_error`.
* `\label{akd.1.3.3}`, `\label{kd.1.3.4}`–`\label{kd.1.3.7}`: `monicEmbed`, `monicInitialTail`,
  `monicApproxError`, `monicApproxPartialDeriv`, `monicGradStep`,
  `hasDerivAt_monicApproxError_coord`.
* `\label{pkd.1.3.4}`: `monicApproxError_mode_quadratic`, `exists_best_vec_approx`,
  `cyclic_sva_monotone_convergent`.
* `\label{ekd.1.3.5}`: `example_ls_approx_improvement`.
* `\label{akd.1.4.1}`, `\label{rkd.1.4.3}`: `mdaDeflationTerm`,
  `mdaDeflationResidual`, `mdaDeflation_eq_sub_sum`, `mdaDeflation_headIndex_lt`,
  `mdaDeflation_terminates_le_dim`, `greedyLS_eps_termination`,
  `iteratedSemiTensorVec_split_head`.
* `\label{ekd.1.4.2}`: `example_finite_sum_decomp`.

## Formalization Notes

* In `\label{pkd.1.3.4}`, fixing all inactive modes makes `E(u)` a convex quadratic in a single
  mode vector `u^s`, whereas the joint multilinear objective `E(u)` over all modes simultaneously
  is non-convex in general and can admit non-optimal stationary saddle points (witnessed in
  `Matrix.exists_svaSweep_fixed_saddle_fin_two`); accordingly, we formalize exact modewise
  quadratic convexity, unconditional existence of a global least-squares minimizer, and monotone
  residual convergence of cyclic modewise minimization.
* In `\label{ekd.1.4.2}`, the printed scalars `0.2624 = 4 - 2 * 1.8688`, `2.3221` (rounded from
  `(-1 + 2 * 0.4306 * 1.8688) / 0.2624`), and `-1.1388 = -2 + 2 * 0.4306` use rounded decimals and
  `x^3_1` has a typo `[0, 1, 1]ᵀ` for `[0, 0, 1]ᵀ` (since entry `14` was already cancelled at step
  `1`); we formalize the exact rationalized three-term telescoping decomposition with exact
  decomposability of `x_2`.
-/

public section

namespace Papers.arxiv_2509_22373

open Matrix Filter Topology

/-! ### 1. Monic Decomposition Algorithm (Section 4.1) -/

section MDA

variable {d : ℕ} {n : Fin d → ℕ}

/-- Row-major head index of a nonzero iterated Kronecker vector product equals the row-major
encoding of the component head indices. -/
theorem headIndex_iteratedKron {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) :
    vecHeadIndex (iteratedSemiTensorVec x) hx = lexMultiIndexEquiv n
      (fun s ↦ vecHeadIndex (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s)) :=
  vecHeadIndex_iteratedSemiTensorVec hx

/-- Decoded multi-index components of the head index of a nonzero iterated Kronecker vector product
recover the head index of each mode factor. -/
theorem headModes_iteratedKron {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) (s : Fin d) :
    iteratedHeadModes (iteratedSemiTensorVec x) hx s =
      vecHeadIndex (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s) :=
  iteratedHeadModes_iteratedSemiTensorVec hx s

/-- Head value of a nonzero iterated Kronecker vector product equals the product of the head values
of its component vectors. -/
theorem headVal_iteratedKron {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) :
    vecHeadVal (iteratedSemiTensorVec x) hx =
      ∏ s : Fin d, vecHeadVal (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s) :=
  vecHeadVal_iteratedSemiTensorVec hx

/-- Vector Kronecker product decomposability with respect to dimensions `n : Fin d → ℕ`: `V` can be
written as `iteratedSemiTensorVec x` for factor vectors `x s : Fin (n s) → R`. -/
def IsVecDecomposable {R : Type*} [CommSemiring R] (n : Fin d → ℕ)
    (V : Fin (∏ s, n s) → R) : Prop :=
  IsKroneckerDecomposableVec (n := n) V

theorem isVecDecomposable_def {R : Type*} [CommSemiring R] (n : Fin d → ℕ)
    (V : Fin (∏ s, n s) → R) :
    IsVecDecomposable n V = IsKroneckerDecomposableVec (n := n) V := by rfl

@[simp, grind =] theorem isVecDecomposable_iff {R : Type*} [CommSemiring R]
    {V : Fin (∏ s, n s) → R} :
    IsVecDecomposable n V ↔ ∃ x : (s : Fin d) → Fin (n s) → R, V = iteratedSemiTensorVec x :=
  isKroneckerDecomposableVec_iff

/-- Projective scale uniqueness of nonzero vector Kronecker product decompositions over any field:
`iteratedSemiTensorVec x = iteratedSemiTensorVec z` holds if and only if there exist scalars
`μ : Fin d → K` with `∏ s, μ s = 1` and `z s = μ s • x s` for every `s`. -/
theorem iteratedKron_eq_iff_scale {K : Type*} [Field K]
    {x z : (s : Fin d) → Fin (n s) → K} (hx : iteratedSemiTensorVec x ≠ 0) :
    iteratedSemiTensorVec x = iteratedSemiTensorVec z ↔
      ∃ μ : Fin d → K, (∏ s, μ s = 1) ∧ ∀ s, z s = μ s • x s := by
  rw [iteratedSemiTensorVec_eq_iff_segreScaleEquiv hx]
  exact ⟨fun h ↦ PiTensorProduct.segreScaleEquiv_iff.mp h.symm,
    fun h ↦ (PiTensorProduct.segreScaleEquiv_iff.mpr h).symm⟩

/-- Kronecker-product representation of the MDA decomposition mapping `Ξ^e_{(s;d)}` as the
row-major Kronecker product of row unit covectors `(δ_{n_t}^{e_t})ᵀ` (`t ≠ s`) and `I_{n_s}`. -/
theorem mdaProjector_eq_kronecker (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s))
    (s : Fin d) (R : Type*) [CommSemiring R] :
    mdaProjector n e s R =
      (iteratedLexKronecker (m := fun t ↦ if t = s then n t else 1) (n := n)
        (fun t ↦ Matrix.of fun (r : Fin (if t = s then n t else 1)) (c : Fin (n t)) ↦
          if t = s then (if r.val = c.val then (1 : R) else 0)
          else (if c = e t then 1 else 0))).submatrix
        (finCongr (by rw [Finset.prod_ite_eq' Finset.univ s n]; simp :
          (∏ t : Fin d, if t = s then n t else 1) = n s).symm) id :=
  mdaProjector_eq_iteratedLexKronecker n e s R

/-- Monic factor vectors `x_s = Ξ^e_{(s;d)}(h_0(V)⁻¹ • V)` produced by the Monic Decomposition
Algorithm on a nonzero hypervector `V`. -/
noncomputable def mdaFactors {K : Type*} [Field K] (V : Fin (∏ s, n s) → K) (hV : V ≠ 0)
    (s : Fin d) : Fin (n s) → K :=
  mdaMonicFactors V hV s

theorem mdaFactors_def {K : Type*} [Field K] (V : Fin (∏ s, n s) → K) (hV : V ≠ 0) :
    mdaFactors V hV = mdaMonicFactors V hV := by rfl

@[simp, grind =] theorem mdaFactors_apply {K : Type*} [Field K] (V : Fin (∏ s, n s) → K)
    (hV : V ≠ 0) (s : Fin d) (j : Fin (n s)) :
    mdaFactors V hV s j = (vecHeadVal V hV)⁻¹ *
      V (lexMultiIndexEquiv n (Function.update (iteratedHeadModes V hV) s j)) :=
  mdaMonicFactors_apply V hV s j

/-- Exact Monic Decomposition Algorithm recovery: if a nonzero hypervector `V` is Kronecker
decomposable, then every MDA factor `mdaFactors V hV s` is nonzero with head index
`iteratedHeadModes V hV s` and head value `1` (monic), and `V` equals `h_0(V)` times their iterated
Kronecker product. -/
theorem mda_exact_decomp {K : Type*} [Field K] {V : Fin (∏ s, n s) → K} (hV : V ≠ 0)
    (hdec : IsVecDecomposable n V) :
    (∀ s : Fin d, ∃ hs : mdaFactors V hV s ≠ 0,
      vecHeadIndex (mdaFactors V hV s) hs = iteratedHeadModes V hV s ∧
        vecHeadVal (mdaFactors V hV s) hs = 1) ∧
      V = vecHeadVal V hV • iteratedSemiTensorVec (mdaFactors V hV) := by
  refine ⟨fun s ↦ ⟨mdaMonicFactors_ne_zero hV s, vecHeadIndex_mdaMonicFactors hV s,
    vecHeadVal_mdaMonicFactors hV s⟩, ?_⟩
  rcases isVecDecomposable_iff.mp hdec with ⟨x, hx⟩
  exact (exists_smul_iteratedSemiTensorVec_iff_mda hV).mp ⟨1, x, by simp [hx]⟩

/-- Constructive MDA necessary and sufficient condition for vector Kronecker decomposability at
positive order `0 < d`. -/
theorem isVecDecomposable_iff_mda {K : Type*} [Field K] (hd : 0 < d)
    {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) :
    IsVecDecomposable n V ↔
      V = vecHeadVal V hV • iteratedSemiTensorVec (mdaFactors V hV) := by
  rw [isVecDecomposable_def, isKroneckerDecomposableVec_iff_mda hd hV, mdaFactors_def]

end MDA

/-! ### 2. Concrete Hypervector MDA Benchmark on `ℝ^{3 × 4 × 2}` (Example 4.1) -/

section ExampleMDA

/-- Mode dimensions `(3, 4, 2)` used throughout the hypervector examples on `ℝ^{3 × 4 × 2}`. -/
@[expose] def exDims342 : Fin 3 → ℕ := ![3, 4, 2]

theorem exDims342_def : exDims342 = ![3, 4, 2] := by rfl

@[simp, grind =] theorem exDims342_zero : exDims342 0 = 3 := by rfl
@[simp, grind =] theorem exDims342_one : exDims342 1 = 4 := by rfl
@[simp, grind =] theorem exDims342_two : exDims342 2 = 2 := by rfl

/-- Total ambient dimension `∏ s, exDims342 s = 24` of `ℝ^{3 × 4 × 2}`. -/
theorem prod_exDims342 : (∏ s : Fin 3, exDims342 s) = 24 := by
  rw [Fin.prod_univ_three]; rfl

private lemma lexMultiIndexEquiv_exDims342_val (i : (s : Fin 3) → Fin (exDims342 s)) :
    (lexMultiIndexEquiv exDims342 i).val = 8 * (i 0).val + 2 * (i 1).val + (i 2).val := by
  have hs0 : lexStride exDims342 0 = 8 := by
    rw [lexStride_zero, Fin.prod_univ_two]; rfl
  have hs1 : lexStride exDims342 1 = 2 := by
    change lexStride exDims342 (Fin.succ 0) = 2
    rw [lexStride_succ, lexStride_zero, Fin.prod_univ_one]; rfl
  have hs2 : lexStride exDims342 2 = 1 := lexStride_last exDims342
  rw [lexMultiIndexEquiv_val, Fin.sum_univ_three, hs0, hs1, hs2]; ring

private lemma lexMultiIndexEquiv_symm_exDims342 (k : Fin (∏ s, exDims342 s)) :
    ((lexMultiIndexEquiv exDims342).symm k 0).val = k.val / 8 ∧
      ((lexMultiIndexEquiv exDims342).symm k 1).val = (k.val % 8) / 2 ∧
      ((lexMultiIndexEquiv exDims342).symm k 2).val = k.val % 2 := by
  set i := (lexMultiIndexEquiv exDims342).symm k
  have hk : k.val = 8 * (i 0).val + 2 * (i 1).val + (i 2).val := by
    have h := lexMultiIndexEquiv_exDims342_val i
    rwa [Equiv.apply_symm_apply] at h
  have h0 : (i 0).val < 3 := (i 0).isLt
  have h1 : (i 1).val < 4 := (i 1).isLt
  have h2 : (i 2).val < 2 := (i 2).isLt
  omega

/-- Concrete hypervector `x ∈ ℝ^{3 × 4 × 2}` with nonzero entries `x[13] = 2`, `x[15] = 1`,
`x[21] = -2`, `x[23] = -1` (0-based indices corresponding to 1-based `14, 16, 22, 24`). -/
def exVec126 : Fin (∏ s, exDims342 s) → ℝ := fun k ↦
  if k.val = 13 then 2
  else if k.val = 15 then 1
  else if k.val = 21 then -2
  else if k.val = 23 then -1
  else 0

theorem exVec126_def : exVec126 = fun k ↦
    if k.val = 13 then 2
    else if k.val = 15 then 1
    else if k.val = 21 then -2
    else if k.val = 23 then -1
    else 0 := by rfl

@[simp, grind =] theorem exVec126_apply (k : Fin (∏ s, exDims342 s)) :
    exVec126 k =
      if k.val = 13 then 2
      else if k.val = 15 then 1
      else if k.val = 21 then -2
      else if k.val = 23 then -1
      else 0 := by rfl

private lemma exVec126_ne_zero : exVec126 ≠ 0 := fun h ↦ by
  have h13 := congrFun h ⟨13, by rw [prod_exDims342]; omega⟩
  norm_num [exVec126_apply] at h13

private lemma exVec126_headIndex :
    (vecHeadIndex exVec126 exVec126_ne_zero).val = 13 := by
  let k13 : Fin (∏ s, exDims342 s) := ⟨13, by rw [prod_exDims342]; omega⟩
  have hk13 : k13.val = 13 := rfl
  have heq : vecHeadIndex exVec126 exVec126_ne_zero = k13 := by
    rw [vecHeadIndex_eq_iff]
    refine ⟨by rw [exVec126_apply, hk13]; norm_num, fun j hj ↦ ?_⟩
    have hjv : j.val < 13 := by simpa [Fin.lt_def, hk13] using hj
    rw [exVec126_apply]
    rcases (by omega : j.val ≠ 13 ∧ j.val ≠ 15 ∧ j.val ≠ 21 ∧ j.val ≠ 23) with
      ⟨h13, h15, h21, h23⟩
    simp [h13, h15, h21, h23]
  exact congrArg Fin.val heq

private lemma exVec126_headVal : vecHeadVal exVec126 exVec126_ne_zero = 2 := by
  rw [vecHeadVal_def, exVec126_apply, exVec126_headIndex]; norm_num

private lemma exVec126_headModes :
    iteratedHeadModes exVec126 exVec126_ne_zero 0 = ⟨1, by decide⟩ ∧
      iteratedHeadModes exVec126 exVec126_ne_zero 1 = ⟨2, by decide⟩ ∧
      iteratedHeadModes exVec126 exVec126_ne_zero 2 = ⟨1, by decide⟩ := by
  have h := lexMultiIndexEquiv_symm_exDims342 (vecHeadIndex exVec126 exVec126_ne_zero)
  rw [exVec126_headIndex] at h
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [iteratedHeadModes_def, h.1]
  · rw [iteratedHeadModes_def, h.2.1]
  · rw [iteratedHeadModes_def, h.2.2]

private lemma vec3_eval (x₀ x₁ x₂ : ℝ) (a : Fin (exDims342 0)) :
    (![x₀, x₁, x₂] : Fin (exDims342 0) → ℝ) a =
      if a.val = 0 then x₀ else if a.val = 1 then x₁ else x₂ := by
  rcases a with ⟨av, hav⟩
  have ha3 : av < 3 := hav
  interval_cases av <;> rfl

private lemma vec4_eval (x₀ x₁ x₂ x₃ : ℝ) (b : Fin (exDims342 1)) :
    (![x₀, x₁, x₂, x₃] : Fin (exDims342 1) → ℝ) b =
      if b.val = 0 then x₀ else if b.val = 1 then x₁ else if b.val = 2 then x₂ else x₃ := by
  rcases b with ⟨bv, hbv⟩
  have hb4 : bv < 4 := hbv
  interval_cases bv <;> rfl

private lemma vec2_eval (x₀ x₁ : ℝ) (c : Fin (exDims342 2)) :
    (![x₀, x₁] : Fin (exDims342 2) → ℝ) c = if c.val = 0 then x₀ else x₁ := by
  rcases c with ⟨cv, hcv⟩
  have hc2 : cv < 2 := hcv
  interval_cases cv <;> rfl

/-- Simultaneous and step-by-step MDA verification on `exVec126`:
(i) `exVec126` has 0-based head index `13` (1-based `14`), head value `2`, decoded head modes
`(1, 2, 1)` (1-based `(2, 3, 2)`), monic MDA factors `x₁ = (0, 1, -1)`, `x₂ = (0, 0, 1, 1/2)`,
`x₃ = (0, 1)`, and exact simultaneous decomposition `2 • (x₁ ⊗ x₂ ⊗ x₃)`;
(ii) step-by-step factorization splits `exVec126` first as `2 • (x₁ ⊗ z)` with
`z = (0, 0, 0, 0, 0, 1, 0, 1/2) ∈ ℝ^8` and then `z = x₂ ⊗ x₃`. -/
theorem example_mda_simultaneous_and_stepwise :
    ∃ hne : exVec126 ≠ 0,
      (vecHeadIndex exVec126 hne).val = 13 ∧
      vecHeadVal exVec126 hne = 2 ∧
      iteratedHeadModes exVec126 hne 0 = ⟨1, by decide⟩ ∧
      iteratedHeadModes exVec126 hne 1 = ⟨2, by decide⟩ ∧
      iteratedHeadModes exVec126 hne 2 = ⟨1, by decide⟩ ∧
      mdaFactors exVec126 hne 0 = ![(0 : ℝ), 1, -1] ∧
      mdaFactors exVec126 hne 1 = ![(0 : ℝ), 0, 1, 1 / 2] ∧
      mdaFactors exVec126 hne 2 = ![(0 : ℝ), 1] ∧
      exVec126 = (2 : ℝ) • iteratedSemiTensorVec
        (fun s : Fin 3 ↦ match s with
          | 0 => (![(0 : ℝ), 1, -1] : Fin (exDims342 0) → ℝ)
          | 1 => (![(0 : ℝ), 0, 1, 1 / 2] : Fin (exDims342 1) → ℝ)
          | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)) ∧
      (let z : Fin (4 * 2) → ℝ := ![(0 : ℝ), 0, 0, 0, 0, 1, 0, 1 / 2]
       z = vecKronecker (![(0 : ℝ), 0, 1, 1 / 2]) (![(0 : ℝ), 1]) ∧
       ∀ k : Fin (∏ s, exDims342 s),
         exVec126 k = 2 * vecKronecker (![(0 : ℝ), 1, -1]) z (finCongr prod_exDims342 k)) := by
  refine ⟨exVec126_ne_zero, exVec126_headIndex, exVec126_headVal,
    exVec126_headModes.1, exVec126_headModes.2.1, exVec126_headModes.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; rw [mdaFactors_apply, exVec126_headVal, vec3_eval]
    have hm := exVec126_headModes
    have hv : (lexMultiIndexEquiv exDims342
        (Function.update (iteratedHeadModes exVec126 exVec126_ne_zero) 0 j)).val =
        8 * j.val + 5 := by
      rw [lexMultiIndexEquiv_exDims342_val]
      simp [hm.2.1, hm.2.2]
    rcases j with ⟨jv, hjv⟩
    have hjv3 : jv < 3 := hjv
    rw [exVec126_apply, hv]
    interval_cases jv <;> norm_num
  · ext j; rw [mdaFactors_apply, exVec126_headVal, vec4_eval]
    have hm := exVec126_headModes
    have hv : (lexMultiIndexEquiv exDims342
        (Function.update (iteratedHeadModes exVec126 exVec126_ne_zero) 1 j)).val =
        8 + 2 * j.val + 1 := by
      rw [lexMultiIndexEquiv_exDims342_val]
      simp [hm.1, hm.2.2]
    rcases j with ⟨jv, hjv⟩
    have hjv4 : jv < 4 := hjv
    rw [exVec126_apply, hv]
    interval_cases jv <;> norm_num
  · ext j; rw [mdaFactors_apply, exVec126_headVal, vec2_eval]
    have hm := exVec126_headModes
    have hv : (lexMultiIndexEquiv exDims342
        (Function.update (iteratedHeadModes exVec126 exVec126_ne_zero) 2 j)).val =
        12 + j.val := by
      rw [lexMultiIndexEquiv_exDims342_val]
      simp [hm.1, hm.2.1]
    rcases j with ⟨jv, hjv⟩
    have hjv2 : jv < 2 := hjv
    rw [exVec126_apply, hv]
    interval_cases jv <;> norm_num
  · ext k
    obtain ⟨h0, h1, h2⟩ := lexMultiIndexEquiv_symm_exDims342 k
    rw [Pi.smul_apply, smul_eq_mul, iteratedSemiTensorVec_apply, Fin.prod_univ_three]
    change exVec126 k = 2 *
      (((![(0 : ℝ), 1, -1] : Fin (exDims342 0) → ℝ) ((lexMultiIndexEquiv exDims342).symm k 0) *
        (![(0 : ℝ), 0, 1, 1 / 2] : Fin (exDims342 1) → ℝ)
          ((lexMultiIndexEquiv exDims342).symm k 1)) *
        (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ) ((lexMultiIndexEquiv exDims342).symm k 2))
    rw [vec3_eval, vec4_eval, vec2_eval, h0, h1, h2, exVec126_apply]
    rcases k with ⟨kv, hkv⟩
    have hkv24 : kv < 24 := prod_exDims342 ▸ hkv
    interval_cases kv <;> norm_num
  · dsimp only
    constructor
    · ext p
      obtain ⟨⟨b, c⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective p
      rw [vecKronecker_finProdFinEquiv]
      fin_cases b <;> fin_cases c <;> norm_num [finProdFinEquiv]
    · intro k
      rcases k with ⟨kv, hkv⟩
      have hkv24 : kv < 24 := prod_exDims342 ▸ hkv
      have hpair : finCongr prod_exDims342 ⟨kv, hkv⟩ =
          (finProdFinEquiv (m := 3) (n := 4 * 2)) (⟨kv / 8, by omega⟩, ⟨kv % 8, by omega⟩) := by
        apply Fin.ext
        rw [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
        dsimp only
        omega
      rw [hpair, vecKronecker_finProdFinEquiv, exVec126_apply]
      have hz : ∀ r : Fin 8, (![(0 : ℝ), 0, 0, 0, 0, 1, 0, 1 / 2] : Fin 8 → ℝ) r =
          if r.val = 5 then 1 else if r.val = 7 then 1 / 2 else 0 := fun r ↦ by
        fin_cases r <;> norm_num
      have hx1 : ∀ q : Fin 3, (![(0 : ℝ), 1, -1] : Fin 3 → ℝ) q =
          if q.val = 1 then 1 else if q.val = 2 then -1 else 0 := fun q ↦ by
        fin_cases q <;> norm_num
      rw [hx1, hz]
      dsimp only
      interval_cases kv <;> norm_num

end ExampleMDA

/-! ### 3. Approximate Kronecker Product Decomposition (Section 4.2) -/

section ApproxKPD

/-- Candidate monic component vector embedding free tail coordinates `u : Fin (m - e.val - 1) → ℝ`
into `Fin m → ℝ` with `0` before `e`, `1` at `e`, and `u` after `e`. -/
def monicEmbed {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ) (j : Fin m) : ℝ :=
  if h : e.val < j.val then u ⟨j.val - e.val - 1, by have := j.isLt; omega⟩
  else if j.val = e.val then 1
  else 0

theorem monicEmbed_def {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ) :
    monicEmbed e u = fun j : Fin m ↦
      if h : e.val < j.val then u ⟨j.val - e.val - 1, by have := j.isLt; omega⟩
      else if j.val = e.val then 1
      else 0 := by rfl

@[simp, grind =] theorem monicEmbed_of_lt {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ)
    {j : Fin m} (hj : j < e) : monicEmbed e u j = 0 := by
  have hlt : j.val < e.val := hj
  rw [monicEmbed_def]; dsimp only
  split_ifs <;> first | rfl | omega

@[simp, grind =] theorem monicEmbed_self {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ) :
    monicEmbed e u e = 1 := by
  rw [monicEmbed_def]; simp

@[simp, grind =] theorem monicEmbed_tail {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ)
    (t : Fin (m - e.val - 1)) :
    monicEmbed e u ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ = u t := by
  rw [monicEmbed_def]; dsimp only
  split_ifs with h
  · congr 1; ext; dsimp only; omega
  · omega
  · omega

theorem monicEmbed_ne_zero {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ) :
    monicEmbed e u ≠ 0 := fun h ↦ by
  have he := congrFun h e
  rw [monicEmbed_self, Pi.zero_apply] at he; exact one_ne_zero he

/-- Every `monicEmbed e u` has head index `e` and head value `1`. -/
theorem vecHeadIndex_monicEmbed {m : ℕ} (e : Fin m) (u : Fin (m - e.val - 1) → ℝ) :
    vecHeadIndex (monicEmbed e u) (monicEmbed_ne_zero e u) = e ∧
      vecHeadVal (monicEmbed e u) (monicEmbed_ne_zero e u) = 1 := by
  have hidx : vecHeadIndex (monicEmbed e u) (monicEmbed_ne_zero e u) = e :=
    (vecHeadIndex_eq_iff _).mpr ⟨by rw [monicEmbed_self]; exact one_ne_zero,
      fun _ hj ↦ monicEmbed_of_lt e u hj⟩
  exact ⟨hidx, by rw [vecHeadVal_def, hidx, monicEmbed_self]⟩

private lemma monicEmbed_update_coord {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ)
    (t : Fin (m - e.val - 1)) (r : ℝ) :
    monicEmbed e (Function.update y t r) =
      monicEmbed e y + (r - y t) • Pi.single ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ 1 := by
  ext j
  by_cases hlt : j.val < e.val
  · have hj : j < e := hlt
    have hne : j ≠ ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [hj, Pi.single_eq_of_ne hne]
  · by_cases heq : j.val = e.val
    · have hj : j = e := Fin.ext heq
      have hne : e ≠ ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [hj]; simp [Pi.single_eq_of_ne hne]
    · have hgt : e.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      let t' : Fin (m - e.val - 1) := ⟨j.val - e.val - 1, by have := j.isLt; omega⟩
      have hj : j = ⟨e.val + 1 + t'.val, by have := t'.isLt; omega⟩ := by
        ext; dsimp only [t']; omega
      rw [hj, monicEmbed_tail, Pi.add_apply, monicEmbed_tail, Pi.smul_apply, smul_eq_mul]
      by_cases htt : t' = t
      · subst htt; simp [Function.update_self]
      · have hne : (⟨e.val + 1 + t'.val, by have := t'.isLt; omega⟩ : Fin m) ≠
            ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ := fun h ↦ htt <| by
          ext; have := congrArg Fin.val h; dsimp only at this; omega
        rw [Function.update_of_ne htt, Pi.single_eq_of_ne hne]; ring

variable {d : ℕ} {n : Fin d → ℕ}

/-- MDA initialization of the free monic tail parameters `u(0)` extracted from a nonzero vector
`V`. -/
noncomputable def monicInitialTail (V : Fin (∏ s, n s) → ℝ) (hV : V ≠ 0) (s : Fin d)
    (t : Fin (n s - (iteratedHeadModes V hV s).val - 1)) : ℝ :=
  mdaFactors V hV s ⟨(iteratedHeadModes V hV s).val + 1 + t.val, by have := t.isLt; omega⟩

theorem monicInitialTail_def (V : Fin (∏ s, n s) → ℝ) (hV : V ≠ 0) (s : Fin d)
    (t : Fin (n s - (iteratedHeadModes V hV s).val - 1)) :
    monicInitialTail V hV s t =
      mdaFactors V hV s ⟨(iteratedHeadModes V hV s).val + 1 + t.val, by have := t.isLt; omega⟩ := by
  rfl

/-- Embedding `monicInitialTail V hV` via `monicEmbed` exactly reproduces the MDA monic factor
vectors `mdaFactors V hV`. -/
@[simp, grind =] theorem monicEmbed_monicInitialTail (V : Fin (∏ s, n s) → ℝ) (hV : V ≠ 0)
    (s : Fin d) :
    monicEmbed (iteratedHeadModes V hV s) (monicInitialTail V hV s) = mdaFactors V hV s := by
  ext j
  by_cases hlt : j < iteratedHeadModes V hV s
  · rw [monicEmbed_of_lt _ _ hlt, mdaFactors_def]
    exact (eq_zero_of_lt_vecHeadIndex (mdaMonicFactors_ne_zero hV s)
      (by rwa [vecHeadIndex_mdaMonicFactors])).symm
  · by_cases heq : j = iteratedHeadModes V hV s
    · subst heq; rw [monicEmbed_self, mdaFactors_def, mdaMonicFactors_head]
    · have hgt : (iteratedHeadModes V hV s).val < j.val :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm fun h ↦ heq (Fin.ext h))
      let t : Fin (n s - (iteratedHeadModes V hV s).val - 1) :=
        ⟨j.val - (iteratedHeadModes V hV s).val - 1, by have := j.isLt; omega⟩
      have hj : j = ⟨(iteratedHeadModes V hV s).val + 1 + t.val, by have := t.isLt; omega⟩ := by
        ext; dsimp only [t]; omega
      rw [hj, monicEmbed_tail, monicInitialTail_def]

/-- Squared Euclidean residual error `E(u) = ‖x₀ - ⨂_{s=1}^d monicEmbed (e s) (u s)‖₂²` for
monic-anchored least-squares hypervector KPD. -/
def monicApproxError (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s))
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) : ℝ :=
  svaResidualSq x₀ (fun s ↦ monicEmbed (e s) (u s))

theorem monicApproxError_def (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s))
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) :
    monicApproxError x₀ e u = svaResidualSq x₀ (fun s ↦ monicEmbed (e s) (u s)) := by rfl

@[simp, grind =] theorem monicApproxError_eq_dotProduct (x₀ : Fin (∏ s, n s) → ℝ)
    (e : (s : Fin d) → Fin (n s)) (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) :
    monicApproxError x₀ e u =
      (x₀ - iteratedSemiTensorVec (fun s ↦ monicEmbed (e s) (u s))) ⬝ᵥ
        (x₀ - iteratedSemiTensorVec (fun s ↦ monicEmbed (e s) (u s))) :=
  svaResidualSq_def _ _

/-- Analytical partial derivative `D_{s,t} = ∂E(u)/∂u^s_t` of `monicApproxError x₀ e` with respect
to coordinate `t` of mode `s`. -/
def monicApproxPartialDeriv (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s))
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) (s : Fin d)
    (t : Fin (n s - (e s).val - 1)) : ℝ :=
  -2 * (((modeDesignMatrix (fun k ↦ monicEmbed (e k) (u k)) s)ᵀ *ᵥ
    (x₀ - iteratedSemiTensorVec (fun k ↦ monicEmbed (e k) (u k))))
    ⟨(e s).val + 1 + t.val, by have := t.isLt; omega⟩)

theorem monicApproxPartialDeriv_def (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s))
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) (s : Fin d)
    (t : Fin (n s - (e s).val - 1)) :
    monicApproxPartialDeriv x₀ e u s t =
      -2 * (((modeDesignMatrix (fun k ↦ monicEmbed (e k) (u k)) s)ᵀ *ᵥ
        (x₀ - iteratedSemiTensorVec (fun k ↦ monicEmbed (e k) (u k))))
        ⟨(e s).val + 1 + t.val, by have := t.isLt; omega⟩) := by rfl

/-- One gradient-descent update step `u^s_t - h * D_{s,t}` with step length `h`. -/
def monicGradStep (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s)) (h : ℝ)
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) (s : Fin d)
    (t : Fin (n s - (e s).val - 1)) : ℝ :=
  u s t - monicApproxPartialDeriv x₀ e u s t * h

theorem monicGradStep_def (x₀ : Fin (∏ s, n s) → ℝ) (e : (s : Fin d) → Fin (n s)) (h : ℝ)
    (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ) (s : Fin d)
    (t : Fin (n s - (e s).val - 1)) :
    monicGradStep x₀ e h u s t = u s t - monicApproxPartialDeriv x₀ e u s t * h := by rfl

private lemma dotProduct_sub_smul_self {α : Type*} [Fintype α] (a b : α → ℝ) (c : ℝ) :
    (a - c • b) ⬝ᵥ (a - c • b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) * c + (b ⬝ᵥ b) * c ^ 2 := by
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ i : α, (a i - c * b i) * (a i - c * b i) =
      a i * a i - 2 * (a i * b i) * c + (b i * b i) * c ^ 2 := fun _ ↦ by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma dotProduct_mulVec_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : α → ℝ) (w : β → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, mulVec, transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact coordinate derivative law: varying `u s t` while keeping all other coordinates fixed has
1D derivative `monicApproxPartialDeriv x₀ e u s t` at `u s t`. -/
theorem hasDerivAt_monicApproxError_coord (x₀ : Fin (∏ s, n s) → ℝ)
    (e : (s : Fin d) → Fin (n s)) (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ)
    (s : Fin d) (t : Fin (n s - (e s).val - 1)) :
    HasDerivAt
      (fun r : ℝ ↦ monicApproxError x₀ e (Function.update u s (Function.update (u s) t r)))
      (monicApproxPartialDeriv x₀ e u s t) (u s t) := by
  let x : (k : Fin d) → Fin (n k) → ℝ := fun k ↦ monicEmbed (e k) (u k)
  let j₀ : Fin (n s) := ⟨(e s).val + 1 + t.val, by have := t.isLt; omega⟩
  let w : Fin (∏ k, n k) → ℝ := modeDesignMatrix x s *ᵥ Pi.single j₀ 1
  let res : Fin (∏ k, n k) → ℝ := x₀ - iteratedSemiTensorVec x
  have hexp : ∀ r : ℝ,
      monicApproxError x₀ e (Function.update u s (Function.update (u s) t r)) =
        res ⬝ᵥ res - 2 * (res ⬝ᵥ w) * (r - u s t) +
          (w ⬝ᵥ w) * ((r - u s t) * (r - u s t)) := fun r ↦ by
    have hfun : (fun k ↦ monicEmbed (e k) (Function.update u s (Function.update (u s) t r) k)) =
        Function.update x s (x s + (r - u s t) • Pi.single j₀ 1) := by
      ext k j; by_cases hks : k = s
      · subst hks; simp only [Function.update_self, x]
        exact congrFun (monicEmbed_update_coord (e k) (u k) t r) j
      · simp [hks, x]
    have hvec : iteratedSemiTensorVec (Function.update x s (x s + (r - u s t) • Pi.single j₀ 1)) =
        iteratedSemiTensorVec x + (r - u s t) • w := by
      rw [← modeDesignMatrix_mulVec_eq, mulVec_add, mulVec_smul, modeDesignMatrix_mulVec_self]
    have hdiff : x₀ - (iteratedSemiTensorVec x + (r - u s t) • w) = res - (r - u s t) • w := by
      ext i; simp only [res, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
    rw [monicApproxError_eq_dotProduct, hfun, hvec, hdiff, dotProduct_sub_smul_self]; ring
  have hw : res ⬝ᵥ w = ((modeDesignMatrix x s)ᵀ *ᵥ res) j₀ := by
    change res ⬝ᵥ (modeDesignMatrix x s *ᵥ Pi.single j₀ 1) = _
    rw [dotProduct_mulVec_transpose]; simp
  have hd_sub : HasDerivAt (fun r : ℝ ↦ r - u s t) 1 (u s t) :=
    (hasDerivAt_id (u s t)).sub_const (u s t)
  have hd_lin : HasDerivAt (fun r : ℝ ↦ res ⬝ᵥ res - 2 * (res ⬝ᵥ w) * (r - u s t))
      (0 - 2 * (res ⬝ᵥ w) * 1) (u s t) :=
    (hasDerivAt_const (u s t) (res ⬝ᵥ res)).sub (hd_sub.const_mul (2 * (res ⬝ᵥ w)))
  have hd_quad : HasDerivAt (fun r : ℝ ↦ (w ⬝ᵥ w) * ((r - u s t) * (r - u s t)))
      ((w ⬝ᵥ w) * (1 * (u s t - u s t) + (u s t - u s t) * 1)) (u s t) :=
    (hd_sub.mul hd_sub).const_mul (w ⬝ᵥ w)
  have hd_all := (hd_lin.add hd_quad).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hexp)
  refine hd_all.congr_deriv ?_
  rw [monicApproxPartialDeriv_def, hw]
  dsimp only [res, j₀]; ring

private def monicTailVec {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ) : Fin m → ℝ :=
  monicEmbed e y - Pi.single e 1

private lemma monicEmbed_eq_single_add_tail {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ) :
    monicEmbed e y = Pi.single e 1 + monicTailVec e y := by
  ext j; simp only [Pi.add_apply, Pi.sub_apply, monicTailVec]; ring

private lemma monicTailVec_of_le {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ)
    {j : Fin m} (hj : j.val ≤ e.val) : monicTailVec e y j = 0 := by
  simp only [monicTailVec, Pi.sub_apply]
  by_cases heq : j = e
  · subst heq; simp
  · have hlt : j < e := lt_of_le_of_ne hj heq
    rw [monicEmbed_of_lt e y hlt, Pi.single_eq_of_ne heq, sub_zero]

private lemma monicTailVec_tail {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ)
    (t : Fin (m - e.val - 1)) :
    monicTailVec e y ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ = y t := by
  have hne : (⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin m) ≠ e := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  simp only [monicTailVec, Pi.sub_apply, monicEmbed_tail, Pi.single_eq_of_ne hne, sub_zero]

private lemma monicTailVec_dotProduct {m : ℕ} (e : Fin m) (y : Fin (m - e.val - 1) → ℝ)
    (w : Fin m → ℝ) :
    monicTailVec e y ⬝ᵥ w =
      ∑ t : Fin (m - e.val - 1), y t * w ⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ := by
  simp only [dotProduct]
  have hfilter : (∑ j : Fin m, monicTailVec e y j * w j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ e.val < j.val), monicTailVec e y j * w j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hgt : e.val < j.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, monicTailVec_of_le e y (not_lt.mp hgt),
        zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij
    (fun (t : Fin (m - e.val - 1)) _ ↦ (⟨e.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin m))
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun t₁ _ t₂ _ h ↦ by ext; have := congrArg Fin.val h; dsimp only at this; omega)
    (fun j hj ↦ by
      have hgt : e.val < j.val := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val - e.val - 1, by have := j.isLt; omega⟩, Finset.mem_univ _,
        by ext; dsimp only; omega⟩)
    (fun t _ ↦ by rw [monicTailVec_tail])

/-- Holding all inactive modes `k ≠ s` fixed, `monicApproxError x₀ e (Function.update u s y)` is an
exact convex quadratic form `c₀ - 2 (g ⬝ᵥ y) + c * (y ⬝ᵥ y)` in the free mode-`s` tail vector `y`,
with positive curvature `c = modeOtherSqNorm x s > 0` because all monic factors are nonzero. -/
theorem monicApproxError_mode_quadratic (x₀ : Fin (∏ s, n s) → ℝ)
    (e : (s : Fin d) → Fin (n s)) (u : (s : Fin d) → Fin (n s - (e s).val - 1) → ℝ)
    (s : Fin d) :
    let x := fun k ↦ monicEmbed (e k) (u k)
    let c := modeOtherSqNorm x s
    let r₀ := x₀ - modeDesignMatrix x s *ᵥ Pi.single (e s) 1
    let g : Fin (n s - (e s).val - 1) → ℝ := fun t ↦
      ((modeDesignMatrix x s)ᵀ *ᵥ r₀) ⟨(e s).val + 1 + t.val, by have := t.isLt; omega⟩
    0 < c ∧ ∀ y : Fin (n s - (e s).val - 1) → ℝ,
      monicApproxError x₀ e (Function.update u s y) =
        r₀ ⬝ᵥ r₀ - 2 * (g ⬝ᵥ y) + c * (y ⬝ᵥ y) := by
  intro x c r₀ g
  have hc : 0 < c := (modeOtherSqNorm_pos_iff x s).mpr fun k _ ↦ monicEmbed_ne_zero (e k) (u k)
  refine ⟨hc, fun y ↦ ?_⟩
  have hfun : (fun k ↦ monicEmbed (e k) (Function.update u s y k)) =
      Function.update x s (Pi.single (e s) 1 + monicTailVec (e s) y) := by
    ext k j; by_cases hks : k = s
    · subst hks; simp [monicEmbed_eq_single_add_tail]
    · simp [hks, x]
  have hvec :
      iteratedSemiTensorVec (Function.update x s (Pi.single (e s) 1 + monicTailVec (e s) y)) =
        modeDesignMatrix x s *ᵥ Pi.single (e s) 1 +
          modeDesignMatrix x s *ᵥ monicTailVec (e s) y := by
    rw [← modeDesignMatrix_mulVec_eq, mulVec_add]
  have hdiff : x₀ - (modeDesignMatrix x s *ᵥ Pi.single (e s) 1 +
      modeDesignMatrix x s *ᵥ monicTailVec (e s) y) =
      r₀ - (1 : ℝ) • (modeDesignMatrix x s *ᵥ monicTailVec (e s) y) := by
    ext i; simp only [r₀, Pi.sub_apply, Pi.add_apply, one_smul]; ring
  have hlin : r₀ ⬝ᵥ (modeDesignMatrix x s *ᵥ monicTailVec (e s) y) = g ⬝ᵥ y := by
    rw [dotProduct_mulVec_transpose, dotProduct_comm, monicTailVec_dotProduct]
    simp only [dotProduct, g, mul_comm]
  have hquad :
      (modeDesignMatrix x s *ᵥ monicTailVec (e s) y) ⬝ᵥ
        (modeDesignMatrix x s *ᵥ monicTailVec (e s) y) = c * (y ⬝ᵥ y) := by
    rw [dotProduct_mulVec_transpose, mulVec_mulVec, transpose_modeDesignMatrix_mul_self,
      smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul, monicTailVec_dotProduct]
    congr 1; simp only [dotProduct, monicTailVec_tail]
  rw [monicApproxError_eq_dotProduct, hfun, hvec, hdiff, dotProduct_sub_smul_self, hlin, hquad]
  ring

/-- Unconditional existence of a global least-squares Kronecker product approximation minimizing
squared Euclidean residual error over all factor tuples. -/
theorem exists_best_vec_approx (V : Fin (∏ s, n s) → ℝ) :
    ∃ x : (s : Fin d) → Fin (n s) → ℝ, ∀ y : (s : Fin d) → Fin (n s) → ℝ,
      svaResidualSq V x ≤ svaResidualSq V y := by
  simp_rw [svaResidualSq_def]
  exact exists_best_iteratedSemiTensorVec_approx V

/-- Monotone residual descent and unconditional convergence of cyclic modewise least-squares
minimization (`Matrix.svaIter`). -/
theorem cyclic_sva_monotone_convergent (V : Fin (∏ s, n s) → ℝ)
    (x₀ : (s : Fin d) → Fin (n s) → ℝ) :
    Antitone (fun k ↦ svaResidualSq V (svaIter V x₀ k)) ∧
      ∃ L ≥ 0, Tendsto (fun k ↦ svaResidualSq V (svaIter V x₀ k)) atTop (nhds L) :=
  ⟨antitone_svaResidualSq_svaIter V x₀, tendsto_svaResidualSq_svaIter V x₀⟩

end ApproxKPD

/-! ### 4. Concrete Approximate KPD Benchmarks on `ℝ^{3 × 4 × 2}` (Examples 4.2 & 4.3) -/

section ExampleApprox

/-- Perturbed hypervector `x ∈ ℝ^{3 × 4 × 2}` equal to `exVec126` except `x[15] = 4` (0-based
index for 1-based `x_{16} = 4`). -/
def exVec132 : Fin (∏ s, exDims342 s) → ℝ := fun k ↦
  if k.val = 13 then 2
  else if k.val = 15 then 4
  else if k.val = 21 then -2
  else if k.val = 23 then -1
  else 0

theorem exVec132_def : exVec132 = fun k ↦
    if k.val = 13 then 2
    else if k.val = 15 then 4
    else if k.val = 21 then -2
    else if k.val = 23 then -1
    else 0 := by rfl

@[simp, grind =] theorem exVec132_apply (k : Fin (∏ s, exDims342 s)) :
    exVec132 k =
      if k.val = 13 then 2
      else if k.val = 15 then 4
      else if k.val = 21 then -2
      else if k.val = 23 then -1
      else 0 := by rfl

private lemma exVec132_ne_zero : exVec132 ≠ 0 := fun h ↦ by
  have h13 := congrFun h ⟨13, by rw [prod_exDims342]; omega⟩
  norm_num [exVec132_apply] at h13

private lemma exVec132_headIndex :
    (vecHeadIndex exVec132 exVec132_ne_zero).val = 13 := by
  let k13 : Fin (∏ s, exDims342 s) := ⟨13, by rw [prod_exDims342]; omega⟩
  have hk13 : k13.val = 13 := rfl
  have heq : vecHeadIndex exVec132 exVec132_ne_zero = k13 := by
    rw [vecHeadIndex_eq_iff]
    refine ⟨by rw [exVec132_apply, hk13]; norm_num, fun j hj ↦ ?_⟩
    have hjv : j.val < 13 := by simpa [Fin.lt_def, hk13] using hj
    rw [exVec132_apply]
    rcases (by omega : j.val ≠ 13 ∧ j.val ≠ 15 ∧ j.val ≠ 21 ∧ j.val ≠ 23) with
      ⟨h13, h15, h21, h23⟩
    simp [h13, h15, h21, h23]
  exact congrArg Fin.val heq

private lemma exVec132_headVal : vecHeadVal exVec132 exVec132_ne_zero = 2 := by
  rw [vecHeadVal_def, exVec132_apply, exVec132_headIndex]; norm_num

private lemma exVec132_headModes :
    iteratedHeadModes exVec132 exVec132_ne_zero 0 = ⟨1, by decide⟩ ∧
      iteratedHeadModes exVec132 exVec132_ne_zero 1 = ⟨2, by decide⟩ ∧
      iteratedHeadModes exVec132 exVec132_ne_zero 2 = ⟨1, by decide⟩ := by
  have h := lexMultiIndexEquiv_symm_exDims342 (vecHeadIndex exVec132 exVec132_ne_zero)
  rw [exVec132_headIndex] at h
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [iteratedHeadModes_def, h.1]
  · rw [iteratedHeadModes_def, h.2.1]
  · rw [iteratedHeadModes_def, h.2.2]

private def exHeadModes342 : (s : Fin 3) → Fin (exDims342 s)
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩

private def exTailParam (u v : ℝ) :
    (s : Fin 3) → Fin (exDims342 s - (exHeadModes342 s).val - 1) → ℝ
  | 0 => fun _ ↦ u
  | 1 => fun _ ↦ v
  | 2 => Fin.elim0

private lemma monicEmbed_exTailParam_zero (u v : ℝ) :
    monicEmbed (exHeadModes342 0) (exTailParam u v 0) = ![(0 : ℝ), 1, u] := by
  ext j; rcases j with ⟨jv, hjv⟩; have hj3 : jv < 3 := hjv
  rw [monicEmbed_def, vec3_eval]; dsimp only [exHeadModes342, exTailParam]
  interval_cases jv <;> norm_num

private lemma monicEmbed_exTailParam_one (u v : ℝ) :
    monicEmbed (exHeadModes342 1) (exTailParam u v 1) = ![(0 : ℝ), 0, 1, v] := by
  ext j; rcases j with ⟨jv, hjv⟩; have hj4 : jv < 4 := hjv
  rw [monicEmbed_def, vec4_eval]; dsimp only [exHeadModes342, exTailParam]
  interval_cases jv <;> norm_num

private lemma monicEmbed_exTailParam_two (u v : ℝ) :
    monicEmbed (exHeadModes342 2) (exTailParam u v 2) = ![(0 : ℝ), 1] := by
  ext j; rcases j with ⟨jv, hjv⟩; have hj2 : jv < 2 := hjv
  rw [monicEmbed_def, vec2_eval]; dsimp only [exHeadModes342, exTailParam]
  interval_cases jv <;> norm_num

private lemma sum_fin_exDims342 (f : Fin (∏ s, exDims342 s) → ℝ) :
    (∑ k : Fin (∏ s, exDims342 s), f k) =
      ∑ k : Fin 24, f (finCongr prod_exDims342.symm k) :=
  Fintype.sum_equiv (finCongr prod_exDims342) f _ fun _ ↦ rfl

private lemma sum_fin24_three_spikes (a b c : ℝ) :
    (∑ k : Fin 24,
      if k.val = 15 then a else if k.val = 21 then b else if k.val = 23 then c else 0) =
      a + b + c := by
  have heq : (fun k : Fin 24 ↦
      if k.val = 15 then a else if k.val = 21 then b else if k.val = 23 then c else 0) =
      fun k : Fin 24 ↦ (if k = ⟨15, by omega⟩ then a else 0) +
        (if k = ⟨21, by omega⟩ then b else 0) + (if k = ⟨23, by omega⟩ then c else 0) := by
    ext k
    rcases k with ⟨kv, hkv⟩
    have h15 : (⟨kv, hkv⟩ : Fin 24) = ⟨15, by omega⟩ ↔ kv = 15 := Fin.ext_iff
    have h21 : (⟨kv, hkv⟩ : Fin 24) = ⟨21, by omega⟩ ↔ kv = 21 := Fin.ext_iff
    have h23 : (⟨kv, hkv⟩ : Fin 24) = ⟨23, by omega⟩ ↔ kv = 23 := Fin.ext_iff
    simp only [h15, h21, h23]
    interval_cases kv <;> norm_num
  rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

private lemma monicApproxError_exVec132_formula (u v : ℝ) :
    monicApproxError ((2 : ℝ)⁻¹ • exVec132) exHeadModes342 (exTailParam u v) =
      (v - 2) ^ 2 + (u + 1) ^ 2 + (u * v + 1 / 2) ^ 2 := by
  rw [monicApproxError_eq_dotProduct, dotProduct, sum_fin_exDims342]
  have hterm : ∀ k : Fin 24,
      (let idx := finCongr prod_exDims342.symm k
       (((2 : ℝ)⁻¹ • exVec132) idx -
          iteratedSemiTensorVec (fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s)) idx) *
        (((2 : ℝ)⁻¹ • exVec132) idx -
          iteratedSemiTensorVec (fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s)) idx)) =
        if k.val = 15 then (v - 2) ^ 2
        else if k.val = 21 then (u + 1) ^ 2
        else if k.val = 23 then (u * v + 1 / 2) ^ 2
        else 0 := fun k ↦ by
    dsimp only
    let idx := finCongr prod_exDims342.symm k
    obtain ⟨h0, h1, h2⟩ := lexMultiIndexEquiv_symm_exDims342 idx
    have hprod : iteratedSemiTensorVec
        (fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s)) idx =
        ((monicEmbed (exHeadModes342 0) (exTailParam u v 0)
            ((lexMultiIndexEquiv exDims342).symm idx 0) *
          monicEmbed (exHeadModes342 1) (exTailParam u v 1)
            ((lexMultiIndexEquiv exDims342).symm idx 1)) *
          monicEmbed (exHeadModes342 2) (exTailParam u v 2)
            ((lexMultiIndexEquiv exDims342).symm idx 2)) := by
      rw [iteratedSemiTensorVec_apply, Fin.prod_univ_three]
    have hval : idx.val = k.val := rfl
    change (((2 : ℝ)⁻¹ • exVec132) idx -
        iteratedSemiTensorVec (fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s)) idx) *
      (((2 : ℝ)⁻¹ • exVec132) idx -
        iteratedSemiTensorVec (fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s)) idx) = _
    rw [Pi.smul_apply, smul_eq_mul, exVec132_apply, hprod, monicEmbed_exTailParam_zero,
      monicEmbed_exTailParam_one, monicEmbed_exTailParam_two, vec3_eval, vec4_eval, vec2_eval,
      h0, h1, h2, hval]
    clear h0 h1 h2 hprod hval idx
    rcases k with ⟨kv, hkv⟩
    dsimp only
    interval_cases kv <;> norm_num <;> ring
  simp only [Pi.sub_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  exact sum_fin24_three_spikes _ _ _

private lemma mdaFactors_exVec132_zero :
    mdaFactors exVec132 exVec132_ne_zero 0 = ![(0 : ℝ), 1, -1] := by
  ext j; rw [mdaFactors_apply, exVec132_headVal, vec3_eval]
  have hm := exVec132_headModes
  have hv : (lexMultiIndexEquiv exDims342
      (Function.update (iteratedHeadModes exVec132 exVec132_ne_zero) 0 j)).val =
      8 * j.val + 5 := by
    rw [lexMultiIndexEquiv_exDims342_val]; simp [hm.2.1, hm.2.2]
  rcases j with ⟨jv, hjv⟩; have hj3 : jv < 3 := hjv
  rw [exVec132_apply, hv]; interval_cases jv <;> norm_num

private lemma mdaFactors_exVec132_one :
    mdaFactors exVec132 exVec132_ne_zero 1 = ![(0 : ℝ), 0, 1, 2] := by
  ext j; rw [mdaFactors_apply, exVec132_headVal, vec4_eval]
  have hm := exVec132_headModes
  have hv : (lexMultiIndexEquiv exDims342
      (Function.update (iteratedHeadModes exVec132 exVec132_ne_zero) 1 j)).val =
      8 + 2 * j.val + 1 := by
    rw [lexMultiIndexEquiv_exDims342_val]; simp [hm.1, hm.2.2]
  rcases j with ⟨jv, hjv⟩; have hj4 : jv < 4 := hjv
  rw [exVec132_apply, hv]; interval_cases jv <;> norm_num

private lemma mdaFactors_exVec132_two :
    mdaFactors exVec132 exVec132_ne_zero 2 = ![(0 : ℝ), 1] := by
  ext j; rw [mdaFactors_apply, exVec132_headVal, vec2_eval]
  have hm := exVec132_headModes
  have hv : (lexMultiIndexEquiv exDims342
      (Function.update (iteratedHeadModes exVec132 exVec132_ne_zero) 2 j)).val =
      12 + j.val := by
    rw [lexMultiIndexEquiv_exDims342_val]; simp [hm.1, hm.2.1]
  rcases j with ⟨jv, hjv⟩; have hj2 : jv < 2 := hjv
  rw [exVec132_apply, hv]; interval_cases jv <;> norm_num

private lemma mdaFactors_exVec132_eq_tailParam :
    mdaFactors exVec132 exVec132_ne_zero =
      fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam (-1) 2 s) := by
  ext s j; fin_cases s
  · exact congrFun (mdaFactors_exVec132_zero.trans (monicEmbed_exTailParam_zero (-1) 2).symm) j
  · exact congrFun (mdaFactors_exVec132_one.trans (monicEmbed_exTailParam_one (-1) 2).symm) j
  · exact congrFun (mdaFactors_exVec132_two.trans (monicEmbed_exTailParam_two (-1) 2).symm) j

/-- MDA projection error benchmark on `exVec132`: MDA yields monic factors `x₁ = (0, 1, -1)`,
`x₂ = (0, 0, 1, 2)`, `x₃ = (0, 1)` with normalized squared error `E = 9 / 4 = 2.25`, proving that
`exVec132` is not Kronecker decomposable. -/
theorem example_mda_approx_error :
    ∃ hne : exVec132 ≠ 0,
      vecHeadVal exVec132 hne = 2 ∧
      mdaFactors exVec132 hne 0 = ![(0 : ℝ), 1, -1] ∧
      mdaFactors exVec132 hne 1 = ![(0 : ℝ), 0, 1, 2] ∧
      mdaFactors exVec132 hne 2 = ![(0 : ℝ), 1] ∧
      svaResidualSq ((vecHeadVal exVec132 hne)⁻¹ • exVec132) (mdaFactors exVec132 hne) =
        9 / 4 ∧
      ¬ IsVecDecomposable exDims342 exVec132 := by
  have herr : svaResidualSq ((vecHeadVal exVec132 exVec132_ne_zero)⁻¹ • exVec132)
      (mdaFactors exVec132 exVec132_ne_zero) = 9 / 4 := by
    rw [exVec132_headVal, mdaFactors_exVec132_eq_tailParam, ← monicApproxError_def,
      monicApproxError_exVec132_formula]
    norm_num
  refine ⟨exVec132_ne_zero, exVec132_headVal, mdaFactors_exVec132_zero,
    mdaFactors_exVec132_one, mdaFactors_exVec132_two, herr, ?_⟩
  rw [isVecDecomposable_iff_mda (by decide : 0 < 3) exVec132_ne_zero]
  intro hdec
  have hscaled : ((vecHeadVal exVec132 exVec132_ne_zero)⁻¹ • exVec132) =
      iteratedSemiTensorVec (mdaFactors exVec132 exVec132_ne_zero) := by
    have hmul := congrArg ((vecHeadVal exVec132 exVec132_ne_zero)⁻¹ • ·) hdec
    simpa only [smul_smul, inv_mul_cancel₀ (vecHeadVal_ne_zero exVec132_ne_zero), one_smul]
      using hmul
  have hzero : svaResidualSq ((vecHeadVal exVec132 exVec132_ne_zero)⁻¹ • exVec132)
      (mdaFactors exVec132 exVec132_ne_zero) = 0 :=
    (svaResidualSq_eq_zero_iff _ _).mpr hscaled.symm
  linarith

/-- Least-squares gradient approximation benchmark on `exVec132`:
(i) for candidate monic factors `x₁ = (0, 1, u)`, `x₂ = (0, 0, 1, v)`, `x₃ = (0, 1)`, the
normalized squared error is `E(u, v) = (v - 2)^2 + (u + 1)^2 + (u * v + 1 / 2)^2`;
(ii) its partial derivatives are `∂E/∂u = 2 * (u + 1 + v * (u * v + 1 / 2))` and
`∂E/∂v = 2 * (v - 2 + u * (u * v + 1 / 2))`;
(iii) at `(u*, v*) = (-4306 / 10000, 18688 / 10000)`, `E(u*, v*) < 1 / 2 < 9 / 4 = E(-1, 2)`,
demonstrating strictly smaller squared residual than the initial MDA projection. -/
theorem example_ls_approx_improvement :
    (∀ u v : ℝ,
      svaResidualSq ((2 : ℝ)⁻¹ • exVec132)
        (fun s : Fin 3 ↦ match s with
          | 0 => (![(0 : ℝ), 1, u] : Fin (exDims342 0) → ℝ)
          | 1 => (![(0 : ℝ), 0, 1, v] : Fin (exDims342 1) → ℝ)
          | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)) =
        (v - 2) ^ 2 + (u + 1) ^ 2 + (u * v + 1 / 2) ^ 2) ∧
    (∀ u v : ℝ,
      HasDerivAt (fun r : ℝ ↦ (v - 2) ^ 2 + (r + 1) ^ 2 + (r * v + 1 / 2) ^ 2)
        (2 * (u + 1 + v * (u * v + 1 / 2))) u ∧
      HasDerivAt (fun r : ℝ ↦ (r - 2) ^ 2 + (u + 1) ^ 2 + (u * r + 1 / 2) ^ 2)
        (2 * (v - 2 + u * (u * v + 1 / 2))) v) ∧
    (let uStar : ℝ := -4306 / 10000
     let vStar : ℝ := 18688 / 10000
     (vStar - 2) ^ 2 + (uStar + 1) ^ 2 + (uStar * vStar + 1 / 2) ^ 2 < 1 / 2 ∧
     (1 : ℝ) / 2 < (2 - 2) ^ 2 + (-1 + 1) ^ 2 + ((-1 : ℝ) * 2 + 1 / 2) ^ 2) := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ⟨?_, ?_⟩, ?_⟩
  · have hmatch : (fun s : Fin 3 ↦ match s with
        | 0 => (![(0 : ℝ), 1, u] : Fin (exDims342 0) → ℝ)
        | 1 => (![(0 : ℝ), 0, 1, v] : Fin (exDims342 1) → ℝ)
        | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)) =
        fun s ↦ monicEmbed (exHeadModes342 s) (exTailParam u v s) := by
      ext s j; fin_cases s
      · exact (congrFun (monicEmbed_exTailParam_zero u v) j).symm
      · exact (congrFun (monicEmbed_exTailParam_one u v) j).symm
      · exact (congrFun (monicEmbed_exTailParam_two u v) j).symm
    rw [hmatch, ← monicApproxError_def, monicApproxError_exVec132_formula]
  · have hd1 : HasDerivAt (fun r : ℝ ↦ r + 1) 1 u := (hasDerivAt_id u).add_const 1
    have hd2 : HasDerivAt (fun r : ℝ ↦ r * v + 1 / 2) (1 * v) u :=
      ((hasDerivAt_id u).mul_const v).add_const (1 / 2)
    have hsq1 : HasDerivAt (fun r : ℝ ↦ (r + 1) * (r + 1)) (1 * (u + 1) + (u + 1) * 1) u :=
      hd1.mul hd1
    have hsq2 : HasDerivAt (fun r : ℝ ↦ (r * v + 1 / 2) * (r * v + 1 / 2))
        ((1 * v) * (u * v + 1 / 2) + (u * v + 1 / 2) * (1 * v)) u :=
      hd2.mul hd2
    have hall := ((hasDerivAt_const u ((v - 2) ^ 2)).add hsq1).add hsq2
    refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv
      (by ring)
    simp only [Pi.add_apply]; ring
  · have hd1 : HasDerivAt (fun r : ℝ ↦ r - 2) 1 v := (hasDerivAt_id v).sub_const 2
    have hd2 : HasDerivAt (fun r : ℝ ↦ u * r + 1 / 2) (u * 1) v :=
      ((hasDerivAt_id v).const_mul u).add_const (1 / 2)
    have hsq1 : HasDerivAt (fun r : ℝ ↦ (r - 2) * (r - 2)) (1 * (v - 2) + (v - 2) * 1) v :=
      hd1.mul hd1
    have hsq2 : HasDerivAt (fun r : ℝ ↦ (u * r + 1 / 2) * (u * r + 1 / 2))
        ((u * 1) * (u * v + 1 / 2) + (u * v + 1 / 2) * (u * 1)) v :=
      hd2.mul hd2
    have hall := (hsq1.add (hasDerivAt_const v ((u + 1) ^ 2))).add hsq2
    refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv
      (by ring)
    simp only [Pi.add_apply]; ring
  · dsimp only; norm_num

end ExampleApprox

/-! ### 5. Finite-Sum Kronecker Product Decomposition (Section 4.3) -/

section FiniteSumKPD

variable {d : ℕ} {n : Fin d → ℕ}

/-- Single-step MDA rank-one approximation `a • ⨂_{s=1}^d x_s` of `R` (or `0` when `R = 0`). -/
noncomputable def mdaSingleTerm (R : Fin (∏ s, n s) → ℝ) : Fin (∏ s, n s) → ℝ := by
  classical
  exact if h : R = 0 then 0 else vecHeadVal R h • iteratedSemiTensorVec (mdaFactors R h)

theorem mdaSingleTerm_def (R : Fin (∏ s, n s) → ℝ) :
    mdaSingleTerm R =
      if h : R = 0 then 0 else vecHeadVal R h • iteratedSemiTensorVec (mdaFactors R h) := by
  classical
  rfl

@[simp, grind =] theorem mdaSingleTerm_zero :
    mdaSingleTerm (0 : Fin (∏ s, n s) → ℝ) = 0 := by
  rw [mdaSingleTerm_def]; simp

theorem mdaSingleTerm_of_ne_zero {R : Fin (∏ s, n s) → ℝ} (hR : R ≠ 0) :
    mdaSingleTerm R = vecHeadVal R hR • iteratedSemiTensorVec (mdaFactors R hR) := by
  rw [mdaSingleTerm_def]; split_ifs with h0
  · exact absurd h0 hR
  · rfl

/-- Recursive residual sequence of exact MDA finite-sum deflation:
`R_0 = V` and `R_{k+1} = R_k - mdaSingleTerm R_k`. -/
noncomputable def mdaDeflationResidual (V : Fin (∏ s, n s) → ℝ) : ℕ → (Fin (∏ s, n s) → ℝ)
  | 0 => V
  | k + 1 => mdaDeflationResidual V k - mdaSingleTerm (mdaDeflationResidual V k)

@[simp, grind =] theorem mdaDeflationResidual_zero (V : Fin (∏ s, n s) → ℝ) :
    mdaDeflationResidual V 0 = V := by rfl

@[simp, grind =] theorem mdaDeflationResidual_succ (V : Fin (∏ s, n s) → ℝ) (k : ℕ) :
    mdaDeflationResidual V (k + 1) =
      mdaDeflationResidual V k - mdaSingleTerm (mdaDeflationResidual V k) := by rfl

@[simp, grind =] theorem mdaDeflationResidual_zero_vec :
    ∀ k : ℕ, mdaDeflationResidual (0 : Fin (∏ s, n s) → ℝ) k = 0
  | 0 => rfl
  | k + 1 => by rw [mdaDeflationResidual_succ, mdaDeflationResidual_zero_vec k]; simp

/-- `k`-th rank-one Kronecker term extracted by MDA finite-sum deflation. -/
noncomputable def mdaDeflationTerm (V : Fin (∏ s, n s) → ℝ) (k : ℕ) : Fin (∏ s, n s) → ℝ :=
  mdaSingleTerm (mdaDeflationResidual V k)

theorem mdaDeflationTerm_def (V : Fin (∏ s, n s) → ℝ) (k : ℕ) :
    mdaDeflationTerm V k = mdaSingleTerm (mdaDeflationResidual V k) := by rfl

/-- Every term `mdaDeflationTerm V k` is Kronecker decomposable whenever `0 < d`. -/
theorem isVecDecomposable_mdaDeflationTerm (hd : 0 < d) (V : Fin (∏ s, n s) → ℝ) (k : ℕ) :
    IsVecDecomposable n (mdaDeflationTerm V k) := by
  rw [isVecDecomposable_def, mdaDeflationTerm_def, mdaSingleTerm_def]
  split_ifs with h
  · exact isKroneckerDecomposableVec_zero hd
  · exact isKroneckerDecomposableVec_smul hd _ (isKroneckerDecomposableVec_iteratedSemiTensorVec _)

/-- Exact telescoping identity `V = (∑ j : Fin k, mdaDeflationTerm V j) + mdaDeflationResidual V k`
at every deflation step `k`. -/
theorem mdaDeflation_eq_sub_sum (V : Fin (∏ s, n s) → ℝ) (k : ℕ) :
    V = (∑ j : Fin k, mdaDeflationTerm V j) + mdaDeflationResidual V k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mdaDeflationResidual_succ, ← mdaDeflationTerm_def]
    ext i
    have hi := congrFun ih i
    simp only [Pi.add_apply, Pi.sub_apply, Fin.val_castSucc, Fin.val_last] at hi ⊢
    linarith

private lemma mdaSingleTerm_eq_on_le_headIndex {R : Fin (∏ s, n s) → ℝ} (hR : R ≠ 0)
    {j : Fin (∏ s, n s)} (hj : j ≤ vecHeadIndex R hR) :
    mdaSingleTerm R j = R j := by
  rw [mdaSingleTerm_of_ne_zero hR, mdaFactors_def]
  rcases lt_or_eq_of_le hj with hlt | rfl
  · have hprod_ne : iteratedSemiTensorVec (mdaMonicFactors R hR) ≠ 0 :=
      iteratedSemiTensorVec_ne_zero_iff.mpr fun s ↦ mdaMonicFactors_ne_zero hR s
    have hhead : vecHeadIndex (iteratedSemiTensorVec (mdaMonicFactors R hR)) hprod_ne =
        vecHeadIndex R hR := by
      rw [vecHeadIndex_iteratedSemiTensorVec hprod_ne]
      have hm : (fun s ↦ vecHeadIndex (mdaMonicFactors R hR s)
          (ne_zero_of_iteratedSemiTensorVec_ne_zero hprod_ne s)) = iteratedHeadModes R hR := by
        ext s; exact congrArg Fin.val (vecHeadIndex_mdaMonicFactors hR s)
      rw [hm, lexMultiIndexEquiv_iteratedHeadModes]
    rw [Pi.smul_apply, smul_eq_mul, eq_zero_of_lt_vecHeadIndex hprod_ne (hhead ▸ hlt),
      mul_zero, eq_zero_of_lt_vecHeadIndex hR hlt]
  · rw [Pi.smul_apply, smul_eq_mul, ← lexMultiIndexEquiv_iteratedHeadModes R hR,
      iteratedSemiTensorVec_lexMultiIndexEquiv]
    have h1 : (∏ s : Fin d, mdaMonicFactors R hR s (iteratedHeadModes R hR s)) = 1 :=
      Finset.prod_eq_one fun s _ ↦ mdaMonicFactors_head R hR s
    rw [h1, mul_one, lexMultiIndexEquiv_iteratedHeadModes, vecHeadVal_def]

/-- Strict head-index growth of MDA deflation: whenever both `R_k` and `R_{k+1}` are nonzero, the
head index strictly increases (`vecHeadIndex R_k < vecHeadIndex R_{k+1}`). -/
theorem mdaDeflation_headIndex_lt (V : Fin (∏ s, n s) → ℝ) (k : ℕ)
    (hk : mdaDeflationResidual V k ≠ 0) (hk1 : mdaDeflationResidual V (k + 1) ≠ 0) :
    (vecHeadIndex (mdaDeflationResidual V k) hk).val <
      (vecHeadIndex (mdaDeflationResidual V (k + 1)) hk1).val := by
  by_contra hle
  let j := vecHeadIndex (mdaDeflationResidual V (k + 1)) hk1
  have hj : j ≤ vecHeadIndex (mdaDeflationResidual V k) hk := Fin.le_def.mpr (not_lt.mp hle)
  have hval : vecHeadVal (mdaDeflationResidual V (k + 1)) hk1 = 0 := by
    rw [vecHeadVal_def]
    change mdaDeflationResidual V (k + 1) j = 0
    rw [mdaDeflationResidual_succ, Pi.sub_apply, mdaSingleTerm_eq_on_le_headIndex hk hj, sub_self]
  exact vecHeadVal_ne_zero hk1 hval

private lemma mdaDeflation_zero_of_bound :
    ∀ (m : ℕ) (W : Fin (∏ s, n s) → ℝ),
      (∀ hW : W ≠ 0, ∏ s, n s - (vecHeadIndex W hW).val ≤ m) →
      mdaDeflationResidual W m = 0
  | 0, W, hbound => by
    by_contra hW
    have hlt := (vecHeadIndex W hW).isLt
    have h0 := hbound hW
    omega
  | m + 1, W, hbound => by
    by_cases hW : W = 0
    · subst hW; exact mdaDeflationResidual_zero_vec (m + 1)
    · have hstep : mdaDeflationResidual W (m + 1) =
          mdaDeflationResidual (mdaDeflationResidual W 1) m := by
        have hiter : ∀ t : ℕ, mdaDeflationResidual W (t + 1) =
            mdaDeflationResidual (mdaDeflationResidual W 1) t := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [mdaDeflationResidual_succ W (t + 1), ih, ← mdaDeflationResidual_succ]
        exact hiter m
      rw [hstep]
      refine mdaDeflation_zero_of_bound m (mdaDeflationResidual W 1) fun hW1 ↦ ?_
      have hinc : (vecHeadIndex W hW).val <
          (vecHeadIndex (mdaDeflationResidual W 1) hW1).val :=
        mdaDeflation_headIndex_lt W 0 hW hW1
      have hlt0 := (vecHeadIndex W hW).isLt
      have hlt1 := (vecHeadIndex (mdaDeflationResidual W 1) hW1).isLt
      have hb := hbound hW
      omega

/-- Exact finite-step termination of MDA finite-sum deflation within at most `∏ s, n s` steps,
yielding the exact finite-sum Kronecker product decomposition `V = ∑ j, mdaDeflationTerm V j`. -/
theorem mdaDeflation_terminates_le_dim (V : Fin (∏ s, n s) → ℝ) :
    mdaDeflationResidual V (∏ s, n s) = 0 ∧
      V = ∑ j : Fin (∏ s, n s), mdaDeflationTerm V j := by
  have hres : mdaDeflationResidual V (∏ s, n s) = 0 :=
    mdaDeflation_zero_of_bound (∏ s, n s) V fun _ ↦ Nat.sub_le _ _
  have hsum := mdaDeflation_eq_sub_sum V (∏ s, n s)
  rw [hres, add_zero] at hsum
  exact ⟨hres, hsum⟩

/-- Finite-step `ε`-termination of greedy least-squares rank-one deflation (`Matrix.greedyResidual`)
for positive order `0 < d` and any tolerance `ε > 0`. -/
theorem greedyLS_eps_termination (hd : 0 < d) (V : Fin (∏ s, n s) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (x : Fin k → (s : Fin d) → Fin (n s) → ℝ),
      Real.sqrt ((V - ∑ j : Fin k, iteratedSemiTensorVec (x j)) ⬝ᵥ
        (V - ∑ j : Fin k, iteratedSemiTensorVec (x j))) < ε := by
  let A := (lexVecEquiv n ℝ).symm V
  obtain ⟨k, hk⟩ := exists_greedyResidual_frobeniusNorm_lt hd A hε
  refine ⟨k, fun j ↦ greedyFactor A j, ?_⟩
  have hsum : V - ∑ j : Fin k, iteratedSemiTensorVec (greedyFactor A j) =
      lexVecEquiv n ℝ (greedyResidual A k) := by
    have hA := congrArg (lexVecEquiv n ℝ) (greedyResidual_eq_sub_sum A k)
    rw [LinearEquiv.apply_symm_apply, map_add, map_sum] at hA
    have hterms : (∑ j : Fin k, (lexVecEquiv n ℝ) (outerProd (greedyFactor A j))) =
        ∑ j : Fin k, iteratedSemiTensorVec (greedyFactor A j) :=
      Finset.sum_congr rfl fun j _ ↦ (iteratedSemiTensorVec_def _).symm
    rw [hterms] at hA
    ext i; have hi := congrFun hA i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  have hnorm : Real.sqrt (greedyResidual A k ⬝ᵥ greedyResidual A k) =
      frobeniusNorm (greedyResidual A k) := by
    rw [frobeniusNorm_def, frobeniusInner_def, dotProduct]
  rw [hsum, dotProduct_lexVecEquiv, hnorm]
  exact hk

/-- Associative step-by-step splitting of an order-`(d + 1)` Kronecker vector product into a
two-factor `vecKronecker` of the leading factor `x 0` and the `d`-factor tail product. -/
theorem iteratedSemiTensorVec_split_head {n : Fin (d + 1) → ℕ}
    (x : (s : Fin (d + 1)) → Fin (n s) → ℝ) (k : Fin (∏ s, n s)) :
    iteratedSemiTensorVec x k =
      vecKronecker (x 0) (iteratedSemiTensorVec (fun s : Fin d ↦ x s.succ))
        (finCongr (Fin.prod_univ_succ n) k) := by
  obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective k
  have hcast : finCongr (Fin.prod_univ_succ n) (lexMultiIndexEquiv n i) =
      finProdFinEquiv (i 0, lexMultiIndexEquiv (fun s : Fin d ↦ n s.succ) (fun s ↦ i s.succ)) := by
    rw [lexMultiIndexEquiv_succ]; simp
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_succ, hcast,
    vecKronecker_finProdFinEquiv, iteratedSemiTensorVec_lexMultiIndexEquiv]

end FiniteSumKPD

/-! ### 6. Concrete Three-Term Finite-Sum Decomposition on `ℝ^{3 × 4 × 2}` (Example 4.4) -/

section ExampleFiniteSum

/-- Exact three-term finite-sum Kronecker product decomposition of `exVec132` starting from the
rationalized least-squares iterate `x¹ = (2, (0, 1, -4306/10000), (0, 0, 1, 18688/10000), (0, 1))`:
subtracting the first term leaves a residual aligned with `(0, 1)` in mode `2` whose exact MDA
second term `h₂ • x²` leaves a Kronecker-decomposable final residual `h₃ • x³`, yielding an exact
three-term sum `exVec132 = t₁ + t₂ + t₃` of rank-one hypervectors. -/
theorem example_finite_sum_decomp :
    let h₁ : ℝ := 2
    let f₁ : (s : Fin 3) → Fin (exDims342 s) → ℝ
      | 0 => (![(0 : ℝ), 1, -4306 / 10000] : Fin (exDims342 0) → ℝ)
      | 1 => (![(0 : ℝ), 0, 1, 18688 / 10000] : Fin (exDims342 1) → ℝ)
      | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)
    let r₁ := exVec132 - h₁ • iteratedSemiTensorVec f₁
    let h₂ : ℝ := 4 - 2 * (18688 / 10000)
    let f₂ : (s : Fin 3) → Fin (exDims342 s) → ℝ
      | 0 => (![(0 : ℝ), 1,
          (-1 + 2 * (4306 / 10000) * (18688 / 10000)) / (4 - 2 * (18688 / 10000))] :
            Fin (exDims342 0) → ℝ)
      | 1 => (![(0 : ℝ), 0, 0, 1] : Fin (exDims342 1) → ℝ)
      | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)
    let r₂ := r₁ - h₂ • iteratedSemiTensorVec f₂
    let h₃ : ℝ := -2 + 2 * (4306 / 10000)
    let f₃ : (s : Fin 3) → Fin (exDims342 s) → ℝ
      | 0 => (![(0 : ℝ), 0, 1] : Fin (exDims342 0) → ℝ)
      | 1 => (![(0 : ℝ), 0, 1, 0] : Fin (exDims342 1) → ℝ)
      | 2 => (![(0 : ℝ), 1] : Fin (exDims342 2) → ℝ)
    r₂ = h₃ • iteratedSemiTensorVec f₃ ∧
      IsVecDecomposable exDims342 r₂ ∧
      exVec132 = h₁ • iteratedSemiTensorVec f₁ + h₂ • iteratedSemiTensorVec f₂ +
        h₃ • iteratedSemiTensorVec f₃ := by
  intro h₁ f₁ r₁ h₂ f₂ r₂ h₃ f₃
  have hr₂ : r₂ = h₃ • iteratedSemiTensorVec f₃ := by
    ext k
    obtain ⟨h0, h1, h2⟩ := lexMultiIndexEquiv_symm_exDims342 k
    have hp : ∀ g : (s : Fin 3) → Fin (exDims342 s) → ℝ,
        iteratedSemiTensorVec g k =
          (g 0 ((lexMultiIndexEquiv exDims342).symm k 0) *
            g 1 ((lexMultiIndexEquiv exDims342).symm k 1)) *
            g 2 ((lexMultiIndexEquiv exDims342).symm k 2) := fun g ↦ by
      rw [iteratedSemiTensorVec_apply, Fin.prod_univ_three]
    change exVec132 k - h₁ * iteratedSemiTensorVec f₁ k - h₂ * iteratedSemiTensorVec f₂ k =
      h₃ * iteratedSemiTensorVec f₃ k
    rw [exVec132_apply, hp f₁, hp f₂, hp f₃]
    dsimp only [f₁, f₂, f₃, h₁, h₂, h₃]
    simp_rw [vec3_eval, vec4_eval, vec2_eval, h0, h1, h2]
    clear h0 h1 h2 hp
    rcases k with ⟨kv, hkv⟩
    have hkv24 : kv < 24 := prod_exDims342 ▸ hkv
    dsimp only
    interval_cases kv <;> norm_num
  refine ⟨hr₂, ?_, ?_⟩
  · rw [hr₂, isVecDecomposable_def]
    exact isKroneckerDecomposableVec_smul (by decide : 0 < 3) _
      (isKroneckerDecomposableVec_iteratedSemiTensorVec _)
  · ext k
    have hk := congrFun hr₂ k
    simp only [r₂, r₁, Pi.sub_apply, Pi.add_apply] at hk ⊢
    linarith

end ExampleFiniteSum

end Papers.arxiv_2509_22373

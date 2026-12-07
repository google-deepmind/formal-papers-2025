module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geivison Ribeiro, "Operator Ranges and
   Spaceability: Extending a Result of Kitson and Timoney", arXiv:2510.11332 (v2),
   https://arxiv.org/abs/2510.11332v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2510_11332.Preliminaries

/-!
# Repaired Fréchet Operator-Sum Sequence Space

This module formalizes under standard Lean axioms the auxiliary Fréchet sequence space
construction used to encode a countable family of continuous linear operators $T_n : Z_n \to X$
between Fréchet spaces into a single continuous linear series operator $S : E \to X$ and its
finite partial-sum operators $S^{(N)} : E \to X$. Concrete Fréchet-space counterexamples
documenting proof-step adjustments relative to the manuscript text reside in
`Papers.arxiv_2510_11332.Counterexamples`.

## Main declarations

- `Papers.arxiv_2510_11332.OperatorSumSpace`: the repaired operator-sum sequence space of
  sequences $z = (z_n)_{n \in \mathbb{N}} \in \prod_n Z_n$ such that $\sum_n p_{X, k}(T_n z_n)$
  converges for every $k \in \mathbb{N}$ and
  $\sum_n 2^{-(n + 1)} \sum_{m \le r} 2^{-(m + 1)} p_{Z_n, m}(z_n)$ converges for every
  $r \in \mathbb{N}$, equipped with the countable seminorm family $\{\tau_k\} \cup \{\rho_r\}$.
- `Papers.arxiv_2510_11332.OperatorSumSpace.isFrechetSpace`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.iSup_ofReal_rho`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.single`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.aleph0_le_rank`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.sumOp`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.image_sumOp_finSuppSubmodule`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.partialSumOp`,
  `Papers.arxiv_2510_11332.OperatorSumSpace.iUnion_range_partialSumOp`: Fréchet completeness,
  monotone supremum identity for $\rho_r$, continuous injective coordinate embeddings,
  infinite-dimensionality when each $Z_n$ is nontrivial, continuity of $S(z) = \sum_n T_n z_n$
  with $p_{X, k}(S z) \le \tau_k(z)$, the range identity
  $S(D) = \mathrm{span}(\bigcup_n T_n(Z_n))$, and the partial-sum union identity.
- `Papers.arxiv_2510_11332.OperatorSumSpace.isFrechetSpace_operatorSumSpace_pi`: non-Banach
  Fréchet instantiation on countable scalar product spaces $Z_n = \mathbb{K}^{\mathbb{N}}$.

## Source correspondence

- `Kitson_open_problem.tex`, proof of `\label{thm:Frechet-KT}`
  (lines 237–326): `OperatorSumSpace`, `OperatorSumSpace.tau`, `OperatorSumSpace.rho`,
  `OperatorSumSpace.iSup_ofReal_rho`, `OperatorSumSpace.isFrechetSpace`, `OperatorSumSpace.single`,
  `OperatorSumSpace.sumOp`, `OperatorSumSpace.finSuppSubmodule`,
  `OperatorSumSpace.image_sumOp_finSuppSubmodule`, `OperatorSumSpace.partialSumOp`,
  `OperatorSumSpace.iUnion_range_partialSumOp`.

## Formalization notes

- Proof of `\label{thm:Frechet-KT}`, lines 240–247, 264, and 285–286 (`arXiv:2510.11332v2`): in
  non-normable Fréchet domains such as $Z_0 = \mathbb{R}^{\mathbb{N}}$, the seminorms
  $\|\cdot\|_{0, m}$ on a single vector $u_0 \in Z_0$ can grow faster than $2^m$, so requiring a
  uniform bound $\sup_r \rho_r(z) < \infty$ rather than convergence of $\rho_r(z)$ for each
  $r \in \mathbb{N}$ excludes coordinate vectors, prevents $S(D) = Y$, and breaks completeness of
  $(E, \mathcal{P})$; see `Papers.arxiv_2510_11332.supCondition_counterexample` in
  `Papers.arxiv_2510_11332.Counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11332

open Filter Set Topology
open scoped BigOperators Cardinal ENNReal NNReal Pointwise Uniformity

/-! ### Repaired Fréchet operator-sum sequence space -/

private lemma finset_tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι) {g : ι → α → ℝ}
    {f : ι → ℝ} (h : ∀ i ∈ s, Tendsto (g i) l (𝓝 (f i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma seminorm_sum_le {𝕜 E ι : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (q : Seminorm 𝕜 E) (s : Finset ι) (f : ι → E) : q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    linarith [map_add_le_add q (f i) (∑ j ∈ s, f j)]

private lemma summable_and_tsum_le_of_tendsto {g : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {N : ℕ} {ε : ℝ}
    (hg_nonneg : ∀ t n, 0 ≤ g t n) (hg_sum : ∀ t ≥ N, Summable (g t))
    (hg_le : ∀ t ≥ N, (∑' n, g t n) ≤ ε)
    (htendsto : ∀ n, Tendsto (fun t ↦ g t n) atTop (𝓝 (f n))) :
    Summable f ∧ (∑' n, f n) ≤ ε := by
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦
    ge_of_tendsto (htendsto n) (Eventually.of_forall fun t ↦ hg_nonneg t n)
  have hε : 0 ≤ ε := (tsum_nonneg fun n ↦ hg_nonneg N n).trans (hg_le N le_rfl)
  have hlim : ∀ n, liminf (fun t ↦ ENNReal.ofReal (g t n)) atTop = ENNReal.ofReal (f n) :=
    fun n ↦ ((ENNReal.continuous_ofReal.tendsto (f n)).comp (htendsto n)).liminf_eq
  have htsum_le : (∑' n, ENNReal.ofReal (f n)) ≤ ENNReal.ofReal ε := by
    calc (∑' n, ENNReal.ofReal (f n))
        = ∑' n, liminf (fun t ↦ ENNReal.ofReal (g t n)) atTop := by simp_rw [hlim]
      _ ≤ liminf (fun t ↦ ∑' n, ENNReal.ofReal (g t n)) atTop := tsum_liminf_le _
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal ε) atTop := by
          refine liminf_le_liminf ?_; filter_upwards [eventually_ge_atTop N] with t ht
          rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nonneg t) (hg_sum t ht)]
          exact ENNReal.ofReal_le_ofReal (hg_le t ht)
      _ = ENNReal.ofReal ε := liminf_const _
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, f n ≤ ε := fun s ↦ (ENNReal.ofReal_le_ofReal_iff hε).mp <|
    ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hf_nonneg n) ▸ (sum_le_tsum s).trans htsum_le
  exact ⟨summable_of_sum_le hf_nonneg hfin, Real.tsum_le_of_sum_le hf_nonneg hfin⟩

/-- The repaired Fréchet operator-sum sequence space associated to generating seminorm sequences
`pX` on `X`, `pZ n` on `Z n`, and continuous linear operators `T n : Z n →L[𝕜] X`. -/
@[ext]
structure OperatorSumSpace {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] (pX : ℕ → Seminorm 𝕜 X)
    {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)] [∀ n, UniformSpace (Z n)]
    (pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)) (T : ∀ n, Z n →L[𝕜] X) where
  /-- Underlying coordinate sequence in `∀ n, Z n`. -/
  toFun : ∀ n : ℕ, Z n
  /-- Absolute seminorm summability of the operator images `T n (toFun n)` for every `k : ℕ`. -/
  summable_op : ∀ k : ℕ, Summable (fun n : ℕ ↦ pX k (T n (toFun n)))
  /-- Weighted domain seminorm summability at each finite truncation level `r : ℕ`. -/
  summable_rho : ∀ r : ℕ, Summable (fun n : ℕ ↦
    (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (toFun n))

namespace OperatorSumSpace

section CarrierAndAlgebra

private lemma rhoTerm_nonneg {𝕜 : Type*} [RCLike 𝕜] {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)]
    [∀ n, Module 𝕜 (Z n)] (pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)) (r n : ℕ) (u : Z n) :
    0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m u :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (apply_nonneg (pZ n m) u))

private lemma rhoTerm_add_le {𝕜 : Type*} [RCLike 𝕜] {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)]
    [∀ n, Module 𝕜 (Z n)] (pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)) (r n : ℕ) (u v : Z n) :
    (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (u + v) ≤
      ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m u) +
        ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m v) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (map_add_le_add (pZ n m) u v) (by positivity)

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] {pX : ℕ → Seminorm 𝕜 X}
  {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)] [∀ n, UniformSpace (Z n)]
  {pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)} {T : ∀ n, Z n →L[𝕜] X}

instance instCoeFun : CoeFun (OperatorSumSpace pX pZ T) (fun _ ↦ ∀ n : ℕ, Z n) :=
  ⟨OperatorSumSpace.toFun⟩

@[simp]
theorem coe_mk (z : ∀ n : ℕ, Z n) (hop : ∀ k, Summable (fun n ↦ pX k (T n (z n))))
    (hrho : ∀ r, Summable (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n))) :
    ⇑(OperatorSumSpace.mk z hop hrho) = z := rfl

/-- Coordinatewise extensionality on `OperatorSumSpace pX pZ T`. -/
theorem ext_of_forall {x y : OperatorSumSpace pX pZ T} (h : ∀ n : ℕ, x n = y n) : x = y :=
  OperatorSumSpace.ext (funext h)

instance instZero : Zero (OperatorSumSpace pX pZ T) where
  zero := ⟨0, by intro k; simp, by intro r; simp⟩

instance instInhabited : Inhabited (OperatorSumSpace pX pZ T) := ⟨0⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : OperatorSumSpace pX pZ T) n = 0 := rfl

instance instAdd : Add (OperatorSumSpace pX pZ T) where
  add x y :=
    { toFun := x.toFun + y.toFun
      summable_op := by
        intro k; exact Summable.of_nonneg_of_le (fun n ↦ apply_nonneg (pX k) _)
          (fun n ↦ by simpa only [Pi.add_apply, map_add] using
            map_add_le_add (pX k) (T n (x n)) (T n (y n)))
          ((x.summable_op k).add (y.summable_op k))
      summable_rho := by
        intro r; exact Summable.of_nonneg_of_le (fun n ↦ rhoTerm_nonneg pZ r n _)
          (fun n ↦ rhoTerm_add_le pZ r n (x n) (y n)) ((x.summable_rho r).add (y.summable_rho r)) }

@[simp, grind =]
theorem coe_add (x y : OperatorSumSpace pX pZ T) (n : ℕ) : (x + y) n = x n + y n := rfl

instance instNeg : Neg (OperatorSumSpace pX pZ T) where
  neg x :=
    { toFun := -x.toFun
      summable_op := by
        intro k; exact (x.summable_op k).congr fun n ↦ by simp [map_neg_eq_map]
      summable_rho := by
        intro r; exact (x.summable_rho r).congr fun n ↦ by simp [map_neg_eq_map] }

@[simp, grind =] theorem coe_neg (x : OperatorSumSpace pX pZ T) (n : ℕ) : (-x) n = -x n := rfl

instance instSub : Sub (OperatorSumSpace pX pZ T) where
  sub x y :=
    { toFun := x.toFun - y.toFun
      summable_op := by
        intro k; exact ((x + -y).summable_op k).congr fun n ↦ by
          change pX k (T n (x.toFun n + -y.toFun n)) = pX k (T n (x.toFun n - y.toFun n))
          rw [sub_eq_add_neg]
      summable_rho := by
        intro r; exact ((x + -y).summable_rho r).congr fun n ↦ by
          change (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1),
              (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (x.toFun n + -y.toFun n) =
            (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1),
              (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (x.toFun n - y.toFun n)
          simp_rw [sub_eq_add_neg] }

@[simp, grind =]
theorem coe_sub (x y : OperatorSumSpace pX pZ T) (n : ℕ) : (x - y) n = x n - y n := rfl

instance instSMul {R : Type*} [Semiring R] [Module R 𝕜] [∀ n, Module R (Z n)]
    [∀ n, IsScalarTower R 𝕜 (Z n)] : SMul R (OperatorSumSpace pX pZ T) where
  smul c x :=
    { toFun := fun n ↦ c • x.toFun n
      summable_op := by
        intro k; refine ((x.summable_op k).mul_left ‖c • (1 : 𝕜)‖).congr fun n ↦ ?_
        rw [← smul_one_smul 𝕜 c (x.toFun n), map_smul, map_smul_eq_mul]
      summable_rho := by
        intro r; refine ((x.summable_rho r).mul_left ‖c • (1 : 𝕜)‖).congr fun n ↦ ?_
        have hsum : ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (c • x.toFun n) =
            ‖c • (1 : 𝕜)‖ * ∑ m ∈ Finset.range (r + 1),
              (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (x.toFun n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← smul_one_smul 𝕜 c (x.toFun n), map_smul_eq_mul]; ring
        rw [hsum]; ring }

@[simp, grind =]
theorem coe_smul {R : Type*} [Semiring R] [Module R 𝕜] [∀ n, Module R (Z n)]
    [∀ n, IsScalarTower R 𝕜 (Z n)] (c : R) (x : OperatorSumSpace pX pZ T) (n : ℕ) :
    (c • x) n = c • x n := rfl

instance instAddCommGroup : AddCommGroup (OperatorSumSpace pX pZ T) :=
  Function.Injective.addCommGroup (fun x : OperatorSumSpace pX pZ T ↦ (x : ∀ n, Z n))
    (fun _ _ h ↦ OperatorSumSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → OperatorSumSpace pX pZ T) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, ih]

instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [∀ n, Module R (Z n)]
    [∀ n, IsScalarTower R 𝕜 (Z n)] : Module R (OperatorSumSpace pX pZ T) :=
  Function.Injective.module R
    { toFun := fun x : OperatorSumSpace pX pZ T ↦ (x : ∀ n, Z n)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ OperatorSumSpace.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ 𝕜] [Module R₂ 𝕜] [∀ n, Module R₁ (Z n)] [∀ n, Module R₂ (Z n)]
    [∀ n, IsScalarTower R₁ 𝕜 (Z n)] [∀ n, IsScalarTower R₂ 𝕜 (Z n)]
    [∀ n, IsScalarTower R₁ R₂ (Z n)] : IsScalarTower R₁ R₂ (OperatorSumSpace pX pZ T) where
  smul_assoc r₁ r₂ x := by exact ext_of_forall fun n ↦ smul_assoc r₁ r₂ (x n)

end CarrierAndAlgebra

section SeminormsAndTopology

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] (pX : ℕ → Seminorm 𝕜 X)
  {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)] [∀ n, UniformSpace (Z n)]
  (pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)) (T : ∀ n, Z n →L[𝕜] X)

/-- The `k`-th operator-image series seminorm `τ k z = ∑' n, pX k (T n (z n))`. -/
noncomputable def tau (k : ℕ) : Seminorm 𝕜 (OperatorSumSpace pX pZ T) where
  toFun z := ∑' n : ℕ, pX k (T n (z n))
  map_zero' := by simp
  add_le' x y := by
    rw [← (x.summable_op k).tsum_add (y.summable_op k)]
    exact ((x + y).summable_op k).tsum_le_tsum
      (fun n ↦ by simpa only [coe_add, map_add] using map_add_le_add (pX k) (T n (x n)) (T n (y n)))
      ((x.summable_op k).add (y.summable_op k))
  neg' x := by exact tsum_congr fun n ↦ by simp only [coe_neg, map_neg, map_neg_eq_map]
  smul' c x := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by simp only [coe_smul, map_smul, map_smul_eq_mul]

/-- Definitional unfolding of `OperatorSumSpace.tau`. -/
theorem tau_def (k : ℕ) (z : OperatorSumSpace pX pZ T) :
    tau pX pZ T k z = ∑' n : ℕ, pX k (T n (z n)) := rfl

@[simp, grind =]
theorem tau_apply (k : ℕ) (z : OperatorSumSpace pX pZ T) :
    tau pX pZ T k z = ∑' n : ℕ, pX k (T n (z n)) := rfl

/-- The `r`-th weighted domain seminorm
`ρ r z = ∑' n, 2⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), 2⁻¹ ^ (m + 1) * pZ n m (z n)`. -/
noncomputable def rho (r : ℕ) : Seminorm 𝕜 (OperatorSumSpace pX pZ T) where
  toFun z := ∑' n : ℕ,
    (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)
  map_zero' := by simp
  add_le' x y := by
    rw [← (x.summable_rho r).tsum_add (y.summable_rho r)]
    exact ((x + y).summable_rho r).tsum_le_tsum (fun n ↦ rhoTerm_add_le pZ r n (x n) (y n))
      ((x.summable_rho r).add (y.summable_rho r))
  neg' x := by exact tsum_congr fun n ↦ by simp only [coe_neg, map_neg_eq_map]
  smul' c x := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hsum : ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (c • x n) =
        ‖c‖ * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (x n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_smul_eq_mul]; ring
    rw [coe_smul, hsum]; ring

/-- Definitional unfolding of `OperatorSumSpace.rho`. -/
theorem rho_def (r : ℕ) (z : OperatorSumSpace pX pZ T) :
    rho pX pZ T r z = ∑' n : ℕ,
      (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n) := rfl

@[simp, grind =]
theorem rho_apply (r : ℕ) (z : OperatorSumSpace pX pZ T) :
    rho pX pZ T r z = ∑' n : ℕ,
      (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n) := rfl

/-- Monotone supremum identity for the extended-real seminorms `ENNReal.ofReal (rho r z)`. -/
theorem iSup_ofReal_rho (z : OperatorSumSpace pX pZ T) :
    (⨆ r : ℕ, ENNReal.ofReal (rho pX pZ T r z)) = ∑' n : ℕ, ⨆ r : ℕ, ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)) := by
  have hterm : ∀ r : ℕ, ENNReal.ofReal (rho pX pZ T r z) = ∑' n : ℕ, ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)) :=
    fun r ↦ ENNReal.ofReal_tsum_of_nonneg (fun n ↦ rhoTerm_nonneg pZ r n (z n)) (z.summable_rho r)
  simp_rw [hterm]; refine (tsum_iSup_of_monotone fun n r₁ r₂ hr ↦ ?_).symm
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hr))
    fun m _ _ ↦ mul_nonneg (by positivity) (apply_nonneg (pZ n m) (z n))

/-- Countable generating seminorm family `Sum.elim (tau pX pZ T) (rho pX pZ T)` on
`OperatorSumSpace pX pZ T`. -/
noncomputable def seminormFamily : SeminormFamily 𝕜 (OperatorSumSpace pX pZ T) (ℕ ⊕ ℕ) :=
  Sum.elim (tau pX pZ T) (rho pX pZ T)

/-- Definitional unfolding of `OperatorSumSpace.seminormFamily`. -/
theorem seminormFamily_def :
    seminormFamily pX pZ T = Sum.elim (tau pX pZ T) (rho pX pZ T) := rfl

@[simp, grind =]
theorem seminormFamily_inl (k : ℕ) : seminormFamily pX pZ T (Sum.inl k) = tau pX pZ T k := rfl

@[simp, grind =]
theorem seminormFamily_inr (r : ℕ) : seminormFamily pX pZ T (Sum.inr r) = rho pX pZ T r := rfl

noncomputable instance instUniformSpace : UniformSpace (OperatorSumSpace pX pZ T) :=
  (seminormFamily pX pZ T).moduleFilterBasis.toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (OperatorSumSpace pX pZ T) :=
  (seminormFamily pX pZ T).moduleFilterBasis.toAddGroupFilterBasis.isUniformAddGroup

/-- The topology of `OperatorSumSpace pX pZ T` is generated by `seminormFamily pX pZ T`. -/
theorem withSeminorms : WithSeminorms (seminormFamily pX pZ T) := ⟨rfl⟩

instance instFirstCountableTopology : FirstCountableTopology (OperatorSumSpace pX pZ T) :=
  (withSeminorms pX pZ T).firstCountableTopology

instance instContinuousSMul : ContinuousSMul 𝕜 (OperatorSumSpace pX pZ T) :=
  (withSeminorms pX pZ T).continuousSMul

instance instPolynormableSpace : PolynormableSpace 𝕜 (OperatorSumSpace pX pZ T) :=
  (withSeminorms pX pZ T).toPolynormableSpace

instance instLocallyConvexSpace [∀ n, Module ℝ (Z n)] [∀ n, IsScalarTower ℝ 𝕜 (Z n)] :
    LocallyConvexSpace ℝ (OperatorSumSpace pX pZ T) :=
  (withSeminorms pX pZ T).toLocallyConvexSpace

/-- Continuity of `tau pX pZ T k`. -/
@[fun_prop]
theorem continuous_tau (k : ℕ) : Continuous (tau pX pZ T k) :=
  (withSeminorms pX pZ T).continuous_seminorm (Sum.inl k)

/-- Continuity of `rho pX pZ T r`. -/
@[fun_prop]
theorem continuous_rho (r : ℕ) : Continuous (rho pX pZ T r) :=
  (withSeminorms pX pZ T).continuous_seminorm (Sum.inr r)

/-- Pointwise coordinate bound `pZ n m (z n) ≤ 2 ^ (n + m + 2) * rho pX pZ T m z`. -/
theorem pZ_apply_le_rho (n m : ℕ) (z : OperatorSumSpace pX pZ T) :
    pZ n m (z n) ≤ (2 : ℝ) ^ (n + m + 2) * rho pX pZ T m z := by
  have hterm := (z.summable_rho m).le_tsum n fun i _ ↦ rhoTerm_nonneg pZ m i (z i)
  have hsingle : (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n) ≤
      ∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ (j + 1) * pZ n j (z n) :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (pow_nonneg (by norm_num) (j + 1)) (apply_nonneg (pZ n j) (z n)))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hprod : (2 : ℝ)⁻¹ ^ (n + m + 2) * pZ n m (z n) ≤ rho pX pZ T m z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hterm)
    have hexp : n + 1 + (m + 1) = n + m + 2 := by omega
    rw [← hexp, pow_add, mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + m + 2))
  have hcancel : (2 : ℝ) ^ (n + m + 2) * ((2 : ℝ)⁻¹ ^ (n + m + 2) * pZ n m (z n)) =
      pZ n m (z n) := by rw [← mul_assoc, ← mul_pow]; norm_num
  rwa [hcancel] at hmul

end SeminormsAndTopology

section CompletenessAndOperators

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] {pX : ℕ → Seminorm 𝕜 X}
  {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module 𝕜 (Z n)] [∀ n, UniformSpace (Z n)]
  {pZ : ∀ n, ℕ → Seminorm 𝕜 (Z n)} {T : ∀ n, Z n →L[𝕜] X}

/-- Coordinate projection `z ↦ z n` as a continuous linear map
`OperatorSumSpace pX pZ T →L[𝕜] Z n`. -/
noncomputable def coordCLM (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ) :
    OperatorSumSpace pX pZ T →L[𝕜] Z n :=
  let f : OperatorSumSpace pX pZ T →ₗ[𝕜] Z n :=
    { toFun := fun z ↦ z n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := by
      have _ : IsTopologicalAddGroup (Z n) := (hpZ n).isTopologicalAddGroup
      refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero, (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (hpZ n),
        tendsto_iInf]
      intro m; rw [Filter.tendsto_comap_iff]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((continuous_const.mul (continuous_rho pX pZ T m)).tendsto' 0 0 (by simp))
        (fun z ↦ apply_nonneg (pZ n m) (z n)) (fun z ↦ pZ_apply_le_rho pX pZ T n m z) }

@[simp, grind =]
theorem coordCLM_apply (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ)
    (z : OperatorSumSpace pX pZ T) : coordCLM hpZ n z = z n := rfl

/-- `OperatorSumSpace pX pZ T` is Hausdorff whenever each `Z n` is Hausdorff with topology
generated by `pZ n`. -/
theorem t2Space (hpZ : ∀ n, WithSeminorms (pZ n)) [∀ n, T2Space (Z n)] :
    T2Space (OperatorSumSpace pX pZ T) := by
  let emb : OperatorSumSpace pX pZ T → ∀ n, Z n := fun z ↦ z
  have hemb : Continuous emb :=
    continuous_pi fun n ↦ (coordCLM (pX := pX) (T := T) hpZ n).continuous
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation fun h : emb x = emb y ↦
    hxy (OperatorSumSpace.ext h)
  exact ⟨emb ⁻¹' U, emb ⁻¹' V, hU.preimage hemb, hV.preimage hemb, hxU, hyV, hdisj.preimage emb⟩

/-- `OperatorSumSpace pX pZ T` is complete whenever `pX` generates the topology of `X` and each
`Z n` is a Fréchet space with topology generated by `pZ n`. -/
theorem completeSpace (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n))
    [∀ n, IsFrechetSpace 𝕜 (Z n)] : CompleteSpace (OperatorSumSpace pX pZ T) := by
  have _ : (𝓤 (OperatorSumSpace pX pZ T)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ n : ℕ, ∃ zn : Z n, Tendsto (fun s ↦ u s n) atTop (𝓝 zn) := fun n ↦ by
    have _ : IsUniformAddGroup (Z n) := (inferInstance : IsFrechetSpace 𝕜 (Z n)).isUniformAddGroup
    have _ : CompleteSpace (Z n) := (inferInstance : IsFrechetSpace 𝕜 (Z n)).completeSpace
    have huc : UniformContinuous (coordCLM (pX := pX) (T := T) hpZ n) :=
      uniformContinuous_of_continuousAt_zero (coordCLM (pX := pX) (T := T) hpZ n).toAddMonoidHom
        (coordCLM (pX := pX) (T := T) hpZ n).continuous.continuousAt
    exact cauchySeq_tendsto_of_complete (huc.comp_cauchySeq hu)
  choose z hz using hcoord
  have hcauchy_sem : ∀ j : ℕ ⊕ ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ s ≥ N, ∀ t ≥ N,
      seminormFamily pX pZ T j (u s - u t) ≤ ε := fun j ε hε ↦ by
    have hU : {w | seminormFamily pX pZ T j w < ε} ∈ 𝓝 (0 : OperatorSumSpace pX pZ T) :=
      ((withSeminorms pX pZ T).continuous_seminorm j).tendsto' 0 0 (map_zero _) (Iio_mem_nhds hε)
    have hW : (fun q : OperatorSumSpace pX pZ T × OperatorSumSpace pX pZ T ↦ q.2 + -q.1) ⁻¹'
        {w | seminormFamily pX pZ T j w < ε} ∈ 𝓤 (OperatorSumSpace pX pZ T) := by
      rw [uniformity_eq_comap_nhds_zero']; exact Filter.preimage_mem_comap hU
    have hmem : (fun q : OperatorSumSpace pX pZ T × OperatorSumSpace pX pZ T ↦ q.2 + -q.1) ⁻¹'
        {w | seminormFamily pX pZ T j w < ε} ∈
        Filter.map (fun p : ℕ × ℕ ↦ (u p.1, u p.2)) (atTop ×ˢ atTop) := by
      rw [← Filter.prod_map_map_eq]; exact hu.2 hW
    obtain ⟨V, hV, hsubV⟩ := Filter.mem_prod_self_iff.mp hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hV
    refine ⟨N, fun s hs t ht ↦ ?_⟩
    have hst : seminormFamily pX pZ T j (u s + -u t) < ε := @hsubV (t, s) ⟨hN t ht, hN s hs⟩
    rw [← sub_eq_add_neg] at hst
    exact hst.le
  have htau_lim : ∀ k : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ s ≥ N,
      Summable (fun n ↦ pX k (T n (u s n - z n))) ∧
        (∑' n, pX k (T n (u s n - z n))) ≤ ε := fun k ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy_sem (Sum.inl k) ε hε
    refine ⟨N, fun s hs ↦ summable_and_tsum_le_of_tendsto
      (g := fun t n ↦ pX k (T n (u s n - u t n))) (fun _ _ ↦ apply_nonneg (pX k) _)
      (fun t _ ↦ ((u s - u t).summable_op k).congr fun n ↦ by simp [map_sub])
      (fun t ht ↦ (tsum_congr fun n ↦ by simp [map_sub] :
        (∑' n, pX k (T n (u s n - u t n))) = tau pX pZ T k (u s - u t)).le.trans (hN s hs t ht))
      (fun n ↦ ?_)⟩
    have _ : IsTopologicalAddGroup (Z n) := (hpZ n).isTopologicalAddGroup
    exact ((hpX.continuous_seminorm k).comp (T n).continuous).tendsto _ |>.comp
      (tendsto_const_nhds.sub (hz n))
  have hrho_lim : ∀ r : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ s ≥ N,
      Summable (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (u s n - z n)) ∧
      (∑' n, (2 : ℝ)⁻¹ ^ (n + 1) *
        ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (u s n - z n)) ≤ ε :=
    fun r ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy_sem (Sum.inr r) ε hε
      refine ⟨N, fun s hs ↦ summable_and_tsum_le_of_tendsto
        (g := fun t n ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
          ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (u s n - u t n))
        (fun _ n ↦ rhoTerm_nonneg pZ r n _) (fun t _ ↦ (u s - u t).summable_rho r)
        (fun t ht ↦ hN s hs t ht) fun n ↦ ?_⟩
      have _ : IsTopologicalAddGroup (Z n) := (hpZ n).isTopologicalAddGroup
      exact (finset_tendsto_sum (Finset.range (r + 1)) fun m _ ↦
        (((hpZ n).continuous_seminorm m).tendsto _ |>.comp
          (tendsto_const_nhds.sub (hz n))).const_mul _).const_mul _
  have hz_op : ∀ k : ℕ, Summable (fun n ↦ pX k (T n (z n))) := fun k ↦ by
    obtain ⟨N, hN⟩ := htau_lim k 1 zero_lt_one
    refine Summable.of_nonneg_of_le (fun n ↦ apply_nonneg (pX k) _) (fun n ↦ ?_)
      (((u N).summable_op k).add (hN N le_rfl).1)
    have hsub : T n (z n) = T n (u N n) - T n (u N n - z n) := by rw [← map_sub, sub_sub_cancel]
    rw [hsub]; exact map_sub_le_add (pX k) _ _
  have hz_rho : ∀ r : ℕ, Summable (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m (z n)) := fun r ↦ by
    obtain ⟨N, hN⟩ := hrho_lim r 1 zero_lt_one
    refine Summable.of_nonneg_of_le (fun n ↦ rhoTerm_nonneg pZ r n _) (fun n ↦ ?_)
      (((u N).summable_rho r).add (hN N le_rfl).1)
    have hEq : z n = u N n + -(u N n - z n) := by abel
    simpa only [← hEq, map_neg_eq_map] using rhoTerm_add_le pZ r n (u N n) (-(u N n - z n))
  let zElem : OperatorSumSpace pX pZ T := ⟨z, hz_op, hz_rho⟩
  refine ⟨zElem, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (withSeminorms pX pZ T), tendsto_iInf]
  rintro (k | r) <;> rw [Filter.tendsto_comap_iff] <;> refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  · obtain ⟨N, hN⟩ := htau_lim k (ε / 2) (half_pos hε)
    refine ⟨N, fun s hs ↦ ?_⟩
    change dist (tau pX pZ T k (u s - zElem)) 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
    have hEq : tau pX pZ T k (u s - zElem) = ∑' n, pX k (T n (u s n - z n)) :=
      tsum_congr fun n ↦ by simp [zElem, map_sub]
    exact (hEq.le.trans (hN s hs).2).trans_lt (half_lt_self hε)
  · obtain ⟨N, hN⟩ := hrho_lim r (ε / 2) (half_pos hε)
    refine ⟨N, fun s hs ↦ ?_⟩
    change dist (rho pX pZ T r (u s - zElem)) 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
    exact ((hN s hs).2).trans_lt (half_lt_self hε)

/-- `OperatorSumSpace pX pZ T` is a Fréchet space over `𝕜` whenever `pX` generates the topology of
`X` and each `Z n` is a Fréchet space with topology generated by `pZ n`. -/
theorem isFrechetSpace [hZ : ∀ n, IsFrechetSpace 𝕜 (Z n)]
    (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) :
    IsFrechetSpace 𝕜 (OperatorSumSpace pX pZ T) :=
  have _ : ∀ n, T2Space (Z n) := fun n ↦ (hZ n).t2Space
  have _ : T2Space (OperatorSumSpace pX pZ T) := t2Space hpZ
  have _ : CompleteSpace (OperatorSumSpace pX pZ T) := completeSpace hpX hpZ
  IsFrechetSpace.of_withSeminorms (withSeminorms pX pZ T)

/-- Continuous linear `n`-th coordinate embedding `Z n →L[𝕜] OperatorSumSpace pX pZ T` sending
`u` to `Pi.single n u`. -/
noncomputable def single (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ) :
    Z n →L[𝕜] OperatorSumSpace pX pZ T :=
  let f : Z n →ₗ[𝕜] OperatorSumSpace pX pZ T :=
    { toFun := fun u ↦
        { toFun := Pi.single n u
          summable_op := fun k ↦ summable_of_ne_finset_zero (s := {n}) fun i hi ↦ by
            simp [Pi.single_eq_of_ne (by simpa using hi : i ≠ n)]
          summable_rho := fun r ↦ summable_of_ne_finset_zero (s := {n}) fun i hi ↦ by
            simp [Pi.single_eq_of_ne (by simpa using hi : i ≠ n)] }
      map_add' := fun u v ↦ OperatorSumSpace.ext (Pi.single_add n u v)
      map_smul' := fun c u ↦ OperatorSumSpace.ext (Pi.single_smul n c u) }
  { __ := f
    cont := by
      have _ : IsTopologicalAddGroup (Z n) := (hpZ n).isTopologicalAddGroup
      refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero,
        (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (withSeminorms pX pZ T), tendsto_iInf]
      rintro (k | r) <;> rw [Filter.tendsto_comap_iff]
      · have hEq : seminormFamily pX pZ T (Sum.inl k) ∘ f.toAddMonoidHom =
            fun u : Z n ↦ pX k (T n u) := funext fun u ↦ by
          change tau pX pZ T k (f u) = pX k (T n u); rw [tau_apply, tsum_eq_single n]
          · simp [f]
          · intro i hi; simp [f, Pi.single_eq_of_ne hi]
        rw [hEq]; exact ((hpX.continuous_seminorm k).comp (T n).continuous).tendsto' 0 0 (by simp)
      · have hEq : seminormFamily pX pZ T (Sum.inr r) ∘ f.toAddMonoidHom = fun u : Z n ↦
            (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m u :=
          funext fun u ↦ by
            change rho pX pZ T r (f u) = _; rw [rho_apply, tsum_eq_single n]
            · simp [f]
            · intro i hi; simp [f, Pi.single_eq_of_ne hi]
        rw [hEq]
        simpa using (finset_tendsto_sum (Finset.range (r + 1)) fun m _ ↦
          (((hpZ n).continuous_seminorm m).tendsto' 0 0 (map_zero _)).const_mul _).const_mul _ }

@[simp, grind =]
theorem single_apply (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (n i : ℕ)
    (u : Z n) : single (T := T) hpX hpZ n u i = Pi.single n u i := rfl

/-- Coordinate evaluation of `single` at the matching index `n`. -/
theorem single_apply_self (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ)
    (u : Z n) : single (T := T) hpX hpZ n u n = u := Pi.single_eq_same n u

/-- Coordinate evaluation of `single` away from the index `n`. -/
theorem single_apply_of_ne (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n))
    {n i : ℕ} (h : i ≠ n) (u : Z n) : single (T := T) hpX hpZ n u i = 0 := Pi.single_eq_of_ne h u

/-- Evaluation of `tau k` on `single hpX hpZ n u`. -/
theorem tau_single (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (k n : ℕ)
    (u : Z n) : tau pX pZ T k (single (T := T) hpX hpZ n u) = pX k (T n u) := by
  rw [tau_apply, tsum_eq_single n]; · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

/-- Evaluation of `rho r` on `single hpX hpZ n u`. -/
theorem rho_single (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (r n : ℕ)
    (u : Z n) : rho pX pZ T r (single (T := T) hpX hpZ n u) =
      (2 : ℝ)⁻¹ ^ (n + 1) * ∑ m ∈ Finset.range (r + 1), (2 : ℝ)⁻¹ ^ (m + 1) * pZ n m u := by
  rw [rho_apply, tsum_eq_single n]; · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

/-- Each coordinate embedding `single hpX hpZ n` is injective. -/
theorem single_injective (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ) :
    Function.Injective (single (T := T) hpX hpZ n) := fun u v huv ↦ by
  simpa only [single_apply_self] using congr_arg (fun z ↦ z n) huv

/-- When every `Z n` is nontrivial, `ℵ₀ ≤ Module.rank 𝕜 (OperatorSumSpace pX pZ T)`. -/
theorem aleph0_le_rank [∀ n, Nontrivial (Z n)] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) :
    Cardinal.aleph0 ≤ Module.rank 𝕜 (OperatorSumSpace pX pZ T) := by
  choose u hu using fun n : ℕ ↦ exists_ne (0 : Z n)
  let e : ℕ → OperatorSumSpace pX pZ T := fun n ↦ single (T := T) hpX hpZ n (u n)
  have hlin : LinearIndependent 𝕜 e := linearIndependent_iff'.mpr fun s c hc m hm ↦ by
    have hm_eval := congr_arg (fun z : OperatorSumSpace pX pZ T ↦ z m) hc
    simp only [coe_sum, coe_smul, coe_zero, e, single_apply] at hm_eval
    rw [Finset.sum_eq_single m] at hm_eval
    · rw [Pi.single_eq_same] at hm_eval; exact (smul_eq_zero.mp hm_eval).resolve_right (hu m)
    · intro j _ hjm; rw [Pi.single_eq_of_ne hjm.symm, smul_zero]
    · intro hm'; exact absurd hm hm'
  exact hlin.aleph0_le_rank

/-- For every `z : OperatorSumSpace pX pZ T`, `n ↦ T n (z n)` is summable in `X`. -/
theorem summable_op_apply [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (z : OperatorSumSpace pX pZ T) : Summable (fun n : ℕ ↦ T n (z n)) := by
  have _ : IsUniformAddGroup X := hX.isUniformAddGroup
  have _ : CompleteSpace X := hX.completeSpace
  rw [summable_iff_vanishing]; intro U hU
  obtain ⟨⟨I, r⟩, hr, hsub⟩ := hpX.hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp (summable_sum (s := I) fun k _ ↦ z.summable_op k)
    (Metric.ball 0 r) (Metric.ball_mem_nhds 0 hr)
  refine ⟨s, fun t hts ↦ hsub ?_⟩
  rw [Seminorm.mem_ball_zero]; refine Seminorm.finset_sup_apply_lt hr fun k hk ↦ ?_
  have hreal : ∑ n ∈ t, ∑ j ∈ I, pX j (T n (z n)) < r := by
    have hball := hs t hts
    rwa [Metric.mem_ball, Real.dist_0_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)]
      at hball
  calc pX k (∑ n ∈ t, T n (z n))
      ≤ ∑ n ∈ t, pX k (T n (z n)) := seminorm_sum_le (pX k) t _
    _ ≤ ∑ n ∈ t, ∑ j ∈ I, pX j (T n (z n)) :=
        Finset.sum_le_sum fun n _ ↦ Finset.single_le_sum (fun j _ ↦ apply_nonneg (pX j) _) hk
    _ < r := hreal

private theorem pX_tsum_le_tau [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX) (k : ℕ)
    (z : OperatorSumSpace pX pZ T) : pX k (∑' n : ℕ, T n (z n)) ≤ tau pX pZ T k z := by
  have _ : T2Space X := hX.t2Space
  refine le_of_tendsto ((hpX.continuous_seminorm k).tendsto _ |>.comp
      (summable_op_apply hpX z).hasSum) (Eventually.of_forall fun s : Finset ℕ ↦ ?_)
  exact (seminorm_sum_le (pX k) s _).trans
    ((z.summable_op k).sum_le_tsum s fun n _ ↦ apply_nonneg (pX k) _)

/-- Continuous linear series summation operator `sumOp hpX : OperatorSumSpace pX pZ T →L[𝕜] X`
given by `z ↦ ∑' n, T n (z n)`. -/
noncomputable def sumOp [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX) :
    OperatorSumSpace pX pZ T →L[𝕜] X :=
  let f : OperatorSumSpace pX pZ T →ₗ[𝕜] X :=
    { toFun := fun z ↦ ∑' n : ℕ, T n (z n)
      map_add' := fun x y ↦ by
        have _ := hX.isUniformAddGroup; have _ := hX.t2Space; simp_rw [coe_add, map_add]
        exact (summable_op_apply hpX x).tsum_add (summable_op_apply hpX y)
      map_smul' := fun c x ↦ by
        have _ := hX.t2Space; have _ := hpX.continuousSMul
        simp_rw [coe_smul, map_smul, RingHom.id_apply]
        exact (summable_op_apply hpX x).tsum_const_smul c }
  { __ := f
    cont := by
      have _ := hX.isUniformAddGroup
      refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero, (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp hpX,
        tendsto_iInf]
      intro k; rw [Filter.tendsto_comap_iff]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((continuous_tau pX pZ T k).tendsto' 0 0 (map_zero _))
        (fun z ↦ apply_nonneg (pX k) (f z)) (fun z ↦ pX_tsum_le_tau hpX k z) }

/-- Definitional unfolding of `OperatorSumSpace.sumOp`. -/
theorem sumOp_def [IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (z : OperatorSumSpace pX pZ T) : sumOp (pZ := pZ) (T := T) hpX z = ∑' n : ℕ, T n (z n) := rfl

@[simp, grind =]
theorem sumOp_apply [IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (z : OperatorSumSpace pX pZ T) : sumOp (pZ := pZ) (T := T) hpX z = ∑' n : ℕ, T n (z n) := rfl

/-- Seminorm bound `pX k (sumOp hpX z) ≤ tau pX pZ T k z` for every `k : ℕ`. -/
theorem pX_sumOp_le_tau [IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX) (k : ℕ)
    (z : OperatorSumSpace pX pZ T) :
    pX k (sumOp (pZ := pZ) (T := T) hpX z) ≤ tau pX pZ T k z := pX_tsum_le_tau hpX k z

/-- Evaluation of `sumOp hpX` on `single hpX hpZ n u`. -/
theorem sumOp_single [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) (n : ℕ) (u : Z n) :
    sumOp (pZ := pZ) (T := T) hpX (single (T := T) hpX hpZ n u) = T n u := by
  have _ := hX.isUniformAddGroup; have _ := hX.t2Space
  rw [sumOp_apply, tsum_eq_single n]; · simp
  · intro i hi; simp [Pi.single_eq_of_ne hi]

variable (pX pZ T) in
/-- Finitely supported submodule `D = {z | ∃ N, ∀ n > N, z n = 0}` inside
`OperatorSumSpace pX pZ T`. -/
def finSuppSubmodule : Submodule 𝕜 (OperatorSumSpace pX pZ T) where
  carrier := {z | ∃ N : ℕ, ∀ n > N, z n = 0}
  zero_mem' := by exact ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n ((le_max_left N₁ N₂).trans_lt hn), hN₂ n ((le_max_right N₁ N₂).trans_lt hn)]⟩
  smul_mem' := by rintro c x ⟨N, hN⟩; exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

/-- Definitional unfolding of `OperatorSumSpace.finSuppSubmodule` as a set. -/
theorem finSuppSubmodule_def : (finSuppSubmodule pX pZ T : Set (OperatorSumSpace pX pZ T)) =
    {z | ∃ N : ℕ, ∀ n > N, z n = 0} := rfl

@[simp, grind =]
theorem mem_finSuppSubmodule_iff {z : OperatorSumSpace pX pZ T} :
    z ∈ finSuppSubmodule pX pZ T ↔ ∃ N : ℕ, ∀ n > N, z n = 0 := Iff.rfl

/-- Every `single hpX hpZ n u` belongs to `finSuppSubmodule pX pZ T`. -/
theorem single_mem_finSuppSubmodule (hpX : WithSeminorms pX) (hpZ : ∀ n, WithSeminorms (pZ n))
    (n : ℕ) (u : Z n) : single (T := T) hpX hpZ n u ∈ finSuppSubmodule pX pZ T :=
  ⟨n, fun _ hi ↦ single_apply_of_ne hpX hpZ hi.ne' u⟩

/-- Submodule identity `Submodule.map sumOp finSuppSubmodule = Submodule.span 𝕜 (⋃ n, range (T n))`.
-/
theorem map_sumOp_finSuppSubmodule [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) :
    Submodule.map (sumOp (pZ := pZ) (T := T) hpX).toLinearMap (finSuppSubmodule pX pZ T) =
      Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) := by
  have _ := hX.isUniformAddGroup; have _ := hX.t2Space
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, ⟨N, hN⟩, rfl⟩
    change sumOp (pZ := pZ) (T := T) hpX z ∈ Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n))
    rw [sumOp_apply, tsum_eq_sum (s := Finset.range (N + 1))]
    · exact Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, z n, rfl⟩)
    · intro n hn
      simp [hN n (Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))]
  · intro y hy; obtain ⟨n, u, rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨single (T := T) hpX hpZ n u, single_mem_finSuppSubmodule hpX hpZ n u,
      sumOp_single hpX hpZ n u⟩

/-- Exact set-image identity `S(D) = Y`. -/
theorem image_sumOp_finSuppSubmodule [IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) :
    Set.image (sumOp (pZ := pZ) (T := T) hpX)
        (finSuppSubmodule pX pZ T : Set (OperatorSumSpace pX pZ T)) =
      (Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Set X) :=
  congr_arg SetLike.coe (map_sumOp_finSuppSubmodule hpX hpZ)

/-- The span of `⋃ n, Set.range (T n)` is contained in `Set.range (sumOp hpX)`. -/
theorem span_iUnion_range_subset_range_sumOp [IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) : (Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Set X) ⊆
      Set.range (sumOp (pZ := pZ) (T := T) hpX) :=
  image_sumOp_finSuppSubmodule hpX hpZ ▸ Set.image_subset_range _ _

/-- Continuous linear finite partial-sum operator `partialSumOp hpZ N : OperatorSumSpace pX pZ T
→L[𝕜] X` given by `z ↦ ∑ n ∈ Finset.range (N + 1), T n (z n)`. -/
noncomputable def partialSumOp [hX : IsFrechetSpace 𝕜 X] (hpZ : ∀ n, WithSeminorms (pZ n))
    (N : ℕ) : OperatorSumSpace pX pZ T →L[𝕜] X :=
  have _ := hX.isUniformAddGroup; have _ := hX.toPolynormableSpace.continuousSMul
  ∑ n ∈ Finset.range (N + 1), (T n).comp (coordCLM (pX := pX) (T := T) hpZ n)

@[simp, grind =]
theorem partialSumOp_apply [hX : IsFrechetSpace 𝕜 X] (hpZ : ∀ n, WithSeminorms (pZ n)) (N : ℕ)
    (z : OperatorSumSpace pX pZ T) :
    partialSumOp (pX := pX) (T := T) hpZ N z = ∑ n ∈ Finset.range (N + 1), T n (z n) := by
  have _ := hX.isUniformAddGroup; have _ := hX.toPolynormableSpace.continuousSMul
  simp [partialSumOp]

/-- The union of the ranges of `partialSumOp hpZ N` over `N : ℕ` equals `span (⋃ n, range (T n))`.
-/
theorem iUnion_range_partialSumOp [hX : IsFrechetSpace 𝕜 X] (hpX : WithSeminorms pX)
    (hpZ : ∀ n, WithSeminorms (pZ n)) :
    (⋃ N : ℕ, Set.range (partialSumOp (pX := pX) (T := T) hpZ N)) =
      (Submodule.span 𝕜 (⋃ n : ℕ, Set.range (T n)) : Set X) := by
  have _ := hX.isUniformAddGroup; have _ := hX.t2Space
  rw [← image_sumOp_finSuppSubmodule hpX hpZ]
  ext y; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, SetLike.mem_coe,
    mem_finSuppSubmodule_iff]
  constructor
  · rintro ⟨N, z, rfl⟩
    refine ⟨∑ n ∈ Finset.range (N + 1), single (T := T) hpX hpZ n (z n), ⟨N, fun m hm ↦ ?_⟩, ?_⟩
    · rw [coe_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
      exact single_apply_of_ne hpX hpZ
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans_lt hm).ne' (z n)
    · rw [map_sum, partialSumOp_apply]
      exact Finset.sum_congr rfl fun n _ ↦ sumOp_single hpX hpZ n (z n)
  · rintro ⟨z, ⟨N, hN⟩, rfl⟩
    refine ⟨N, z, ?_⟩; rw [partialSumOp_apply, sumOp_apply, tsum_eq_sum (s := Finset.range (N + 1))]
    intro n hn
    simp [hN n (Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))]

end CompletenessAndOperators

section NonBanachWitness

/-- Coordinate seminorm sequence `m ↦ ‖u m‖` generating the product topology on `ℕ → 𝕜`. -/
noncomputable def piCoordSeminorm (𝕜 : Type*) [RCLike 𝕜] : ℕ → Seminorm 𝕜 (ℕ → 𝕜) :=
  fun m ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj m)

@[simp, grind =]
theorem piCoordSeminorm_apply {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (u : ℕ → 𝕜) :
    piCoordSeminorm 𝕜 m u = ‖u m‖ := rfl

/-- `piCoordSeminorm 𝕜` generates the product topology on `ℕ → 𝕜`. -/
theorem withSeminorms_piCoordSeminorm (𝕜 : Type*) [RCLike 𝕜] :
    WithSeminorms (piCoordSeminorm 𝕜) := by
  have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ 𝕜) fun _ ↦ norm_withSeminorms 𝕜 𝕜
  convert hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm using 1; ext m u; rfl

/-- Continuous linear operator `(ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)` sending `u` to `Pi.single n (u 0)`. -/
noncomputable def piSingleZeroOp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) :=
  (ContinuousLinearMap.single (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) n).comp
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ℕ ↦ 𝕜) 0)

@[simp, grind =]
theorem piSingleZeroOp_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (u : ℕ → 𝕜) :
    piSingleZeroOp 𝕜 n u = Pi.single n (u 0) := rfl

/-- Non-degenerate non-Banach Fréchet instantiation of `OperatorSumSpace` on `Z n = (ℕ → 𝕜)`. -/
theorem isFrechetSpace_operatorSumSpace_pi (𝕜 : Type*) [RCLike 𝕜] :
    let _ : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed
    let _ : IsFrechetSpace 𝕜 (ℕ → 𝕜) := IsFrechetSpace.pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ 𝕜)
    IsFrechetSpace 𝕜
        (OperatorSumSpace (piCoordSeminorm 𝕜) (fun _ ↦ piCoordSeminorm 𝕜) (piSingleZeroOp 𝕜)) ∧
      Cardinal.aleph0 ≤ Module.rank 𝕜
        (OperatorSumSpace (piCoordSeminorm 𝕜) (fun _ ↦ piCoordSeminorm 𝕜) (piSingleZeroOp 𝕜)) := by
  let _ : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed
  let _ : IsFrechetSpace 𝕜 (ℕ → 𝕜) := IsFrechetSpace.pi (𝕜 := 𝕜) (E := fun _ : ℕ ↦ 𝕜)
  have hp := withSeminorms_piCoordSeminorm 𝕜
  exact ⟨isFrechetSpace hp (fun _ ↦ hp), aleph0_le_rank hp (fun _ ↦ hp)⟩

end NonBanachWitness

end OperatorSumSpace

end Papers.arxiv_2510_11332

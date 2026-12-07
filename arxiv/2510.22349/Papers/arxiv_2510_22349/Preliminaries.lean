module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WholeLineRegularity
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Topology.FilledHull

/-!
# Section 2: Preliminaries and Notation

This module formalizes Section 2 (*Preliminaries and Notation*) of Barker, Dong, Luong, and Toan,
"Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`):

1. **Bounded continuous functions `BC(ℝ, ℝ)`**: the strict pointwise order `StrictPointwiseLt`,
   positivity characterization `monotone_iff_map_nonneg` for linear operators on `ℝ →ᵇ ℝ`, and
   the constant function `hatConst α`.
2. **Bounded `C^k` spaces `BC^k(ℝ, ℝ)`**: membership `MemBCk`, the bundled space `BCk k` with
   `FunLike`, `ContinuousMapClass`, `AddCommGroup`, and `Module ℝ` instances, and the
   identification `memBCk_three_iff_memW3InftyReal` with `MeasureTheory.MemW3InftyReal`.
3. **One-dimensional Sobolev spaces `W^{1,p}(ℝ)`, `W^{2,∞}(ℝ)`, `W^{3,∞}(ℝ)`**: continuous
   bounded representatives (`exists_continuousRepresentative_w1p`, `sobolevW1pToBCL`,
   `sobolevW1pToLpTopL`), the continuous embedding `W^{1,p}(ℝ) ↪ L^∞(ℝ)` with constant `C = 2`
   (`sobolevW1p_embedding_linfty`), and the inductive linear equivalences
   `W^{2,∞}(ℝ) ≃ₗ[ℝ] {u ∈ W^{1,∞}(ℝ) | u' ∈ W^{1,∞}(ℝ)}` (`sobolevW2InftyEquiv`) and
   `W^{3,∞}(ℝ) ≃ₗ[ℝ] {u ∈ W^{2,∞}(ℝ) | u'' ∈ W^{1,∞}(ℝ)}` (`sobolevW3InftyEquiv`).
4. **Rouché's theorem on simply connected planar domains**: `rouche_theorem` for piecewise-`C¹`
   circuits in `A \ T` under the strict domination `‖g (γ t)‖ < ‖f (γ t)‖`.

## Main declarations

* `Papers.arxiv_2510_22349.StrictPointwiseLt`,
  `Papers.arxiv_2510_22349.monotone_iff_map_nonneg`,
  `Papers.arxiv_2510_22349.hatConst`.
* `Papers.arxiv_2510_22349.MemBCk`, `Papers.arxiv_2510_22349.BCk`,
  `Papers.arxiv_2510_22349.memBCk_three_iff_memW3InftyReal`.
* `Papers.arxiv_2510_22349.SobolevW1p`, `Papers.arxiv_2510_22349.SobolevW2Infty`,
  `Papers.arxiv_2510_22349.SobolevW3Infty`,
  `Papers.arxiv_2510_22349.exists_continuousRepresentative_w1p`,
  `Papers.arxiv_2510_22349.sobolevW1pToBCL`,
  `Papers.arxiv_2510_22349.sobolevW1pToLpTopL`,
  `Papers.arxiv_2510_22349.sobolevW1p_embedding_linfty`,
  `Papers.arxiv_2510_22349.sobolevW2InftyEquiv`,
  `Papers.arxiv_2510_22349.sobolevW3InftyEquiv`,
  `Papers.arxiv_2510_22349.MemBCk.exists_wkp_value_ae_eq`,
  `Papers.arxiv_2510_22349.hasDerivAt_sobolevW1pToBCL_of_continuous`,
  `Papers.arxiv_2510_22349.exists_bck_one_w2Infty`,
  `Papers.arxiv_2510_22349.exists_bck_two_w3Infty`.
* `Papers.arxiv_2510_22349.rouche_theorem`.

## Source correspondence

* Section 2 (*Preliminaries and Notation*),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex` (lines 357–489):
  * Strict pointwise order (`f < g`), monotone linear operators, and `\hat{\alpha}`
    (lines 372–385): `StrictPointwiseLt`, `monotone_iff_map_nonneg`, `hatConst`.
  * `BC^k(ℝ, ℝ)` spaces (lines 367–368): `MemBCk`, `BCk`, `memBCk_three_iff_memW3InftyReal`.
  * `W^{1,p}(ℝ, ℝ)` and 1D Sobolev embedding `‖f‖_{L^∞} ≤ C ‖f‖_{W^{1,p}}` (lines 410–419):
    `SobolevW1p`, `exists_continuousRepresentative_w1p`, `sobolevW1p_embedding_linfty`.
  * Inductive characterizations of `W^{2,∞}(ℝ, ℝ)` and `W^{3,∞}(ℝ, ℝ)` (lines 424–462):
    `SobolevW2Infty`, `SobolevW3Infty`, `sobolevW2InftyEquiv`, `sobolevW3InftyEquiv`.
  * Theorem 2.5 (lines 473–484): `rouche_theorem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 1. Bounded continuous functions and order on `BC(ℝ, ℝ)` -/

section BoundedContinuousOrder

/-- Strict pointwise order `f < g` on `BC(ℝ, ℝ)`: `f t < g t` for all `t ∈ ℝ`. -/
@[expose] def StrictPointwiseLt (f g : ℝ →ᵇ ℝ) : Prop :=
  ∀ t : ℝ, f t < g t

/-- Definitional unfolding of `StrictPointwiseLt`. -/
theorem strictPointwiseLt_def (f g : ℝ →ᵇ ℝ) :
    StrictPointwiseLt f g ↔ ∀ t : ℝ, f t < g t :=
  Iff.rfl

/-- Characterization of `StrictPointwiseLt` as pointwise `≤` together with pointwise `≠`. -/
theorem strictPointwiseLt_iff (f g : ℝ →ᵇ ℝ) :
    StrictPointwiseLt f g ↔ (∀ t : ℝ, f t ≤ g t) ∧ (∀ t : ℝ, f t ≠ g t) :=
  ⟨fun h ↦ ⟨fun t ↦ (h t).le, fun t ↦ (h t).ne⟩,
    fun ⟨hle, hne⟩ t ↦ lt_of_le_of_ne (hle t) (hne t)⟩

/-- Strict pointwise inequality implies the partial order `f ≤ g` on `ℝ →ᵇ ℝ`. -/
theorem StrictPointwiseLt.le {f g : ℝ →ᵇ ℝ} (h : StrictPointwiseLt f g) : f ≤ g :=
  fun t ↦ (h t).le

/-- A linear operator `P : BC(ℝ, ℝ) →ₗ[ℝ] BC(ℝ, ℝ)` is monotone if and only if it maps
nonnegative functions to nonnegative functions. -/
theorem monotone_iff_map_nonneg (P : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ)) :
    Monotone P ↔ ∀ f : ℝ →ᵇ ℝ, 0 ≤ f → 0 ≤ P f := by
  refine ⟨fun h f hf ↦ ?_, fun h f g hfg ↦ ?_⟩
  · simpa only [map_zero] using h hf
  · have hsub : 0 ≤ g - f := fun t ↦ sub_nonneg.mpr (hfg t)
    have hP := h (g - f) hsub
    rw [map_sub] at hP
    intro t
    exact sub_nonneg.mp (hP t)

/-- The constant bounded continuous function `t ↦ α` on `ℝ`, denoted `\hat{\alpha}` in the
paper. -/
@[expose] def hatConst (α : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.const ℝ α

/-- Definitional unfolding of `hatConst`. -/
theorem hatConst_def (α : ℝ) :
    hatConst α = BoundedContinuousFunction.const ℝ α :=
  rfl

/-- Pointwise evaluation of `hatConst α`. -/
@[simp, grind =]
theorem hatConst_apply (α t : ℝ) : hatConst α t = α :=
  rfl

end BoundedContinuousOrder

/-! ### 2. Bounded `C^k` spaces `BC^k(ℝ, ℝ)` -/

section BoundedContDiff

/-- Membership predicate for `BC^k(ℝ, ℝ)`: `f` is `C^k` on `ℝ` and `iteratedDeriv j f` is bounded
for all `0 ≤ j ≤ k`. -/
@[expose] def MemBCk (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, BddAbove (Set.range fun t : ℝ ↦ ‖iteratedDeriv j f t‖)

/-- Definitional unfolding of `MemBCk`. -/
theorem memBCk_def (k : ℕ) (f : ℝ → ℝ) :
    MemBCk k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, BddAbove (Set.range fun t : ℝ ↦ ‖iteratedDeriv j f t‖) :=
  Iff.rfl

/-- Existential uniform-bound characterization of `MemBCk`. -/
theorem memBCk_iff (k : ℕ) (f : ℝ → ℝ) :
    MemBCk k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv j f t| ≤ C := by
  simp only [memBCk_def, bddAbove_def, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, Real.norm_eq_abs]

/-- The zero function belongs to `BC^k(ℝ, ℝ)`. -/
theorem MemBCk.zero (k : ℕ) : MemBCk k (0 : ℝ → ℝ) := by
  refine ⟨contDiff_zero_fun, fun j _ ↦ ⟨0, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  simp

/-- `MemBCk k` is closed under negation. -/
theorem MemBCk.neg {k : ℕ} {f : ℝ → ℝ} (hf : MemBCk k f) : MemBCk k (-f) := by
  refine ⟨hf.1.neg, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := (memBCk_iff k f).mp hf |>.2 j hj
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  simpa [iteratedDeriv_neg] using hC t

/-- `MemBCk k` is closed under addition. -/
theorem MemBCk.add {k : ℕ} {f g : ℝ → ℝ} (hf : MemBCk k f) (hg : MemBCk k g) :
    MemBCk k (f + g) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  obtain ⟨Cf, hCf⟩ := (memBCk_iff k f).mp hf |>.2 j hj
  obtain ⟨Cg, hCg⟩ := (memBCk_iff k g).mp hg |>.2 j hj
  have hfj : ContDiff ℝ j f := hf.1.of_le (by exact_mod_cast hj)
  have hgj : ContDiff ℝ j g := hg.1.of_le (by exact_mod_cast hj)
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, iteratedDeriv_add hfj.contDiffAt hgj.contDiffAt]
  exact (abs_add_le _ _).trans (add_le_add (hCf t) (hCg t))

/-- `MemBCk k` is closed under subtraction. -/
theorem MemBCk.sub {k : ℕ} {f g : ℝ → ℝ} (hf : MemBCk k f) (hg : MemBCk k g) :
    MemBCk k (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- `MemBCk k` is closed under scalar multiplication. -/
theorem MemBCk.smul {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : MemBCk k f) :
    MemBCk k (c • f) := by
  refine ⟨contDiff_const.mul hf.1, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := (memBCk_iff k f).mp hf |>.2 j hj
  refine ⟨|c| * C, ?_⟩
  rintro _ ⟨t, rfl⟩
  change |iteratedDeriv j (fun x ↦ c * f x) t| ≤ |c| * C
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg c)

/-- The space $BC^k(\mathbb{R}, \mathbb{R})$ of $k$-times continuously differentiable real functions
whose derivatives up to order $k$ are uniformly bounded on $\mathbb{R}$. -/
@[expose] def BCk (k : ℕ) : Type :=
  {f : ℝ → ℝ // MemBCk k f}

namespace BCk

/-- Construct an element of `BCk k` from a function and a `MemBCk k` proof. -/
@[expose] def mk {k : ℕ} (f : ℝ → ℝ) (hf : MemBCk k f) : BCk k :=
  ⟨f, hf⟩

instance instFunLike (k : ℕ) : FunLike (BCk k) ℝ ℝ where
  coe u := Subtype.val u
  coe_injective _ _ h := Subtype.ext h

instance instContinuousMapClass (k : ℕ) : ContinuousMapClass (BCk k) ℝ ℝ where
  map_continuous u := u.2.1.continuous

/-- Extensionality for `BCk k`: two elements are equal if they agree pointwise on `ℝ`. -/
@[ext]
theorem ext {k : ℕ} {u v : BCk k} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

/-- Coercing `BCk.mk f hf` to `ℝ → ℝ` yields `f`. -/
@[simp]
theorem coe_mk {k : ℕ} (f : ℝ → ℝ) (hf : MemBCk k f) :
    ((mk f hf : BCk k) : ℝ → ℝ) = f :=
  rfl

/-- Pointwise evaluation of `BCk.mk f hf`. -/
@[simp, grind =]
theorem mk_apply {k : ℕ} (f : ℝ → ℝ) (hf : MemBCk k f) (t : ℝ) :
    (mk f hf : BCk k) t = f t :=
  rfl

/-- Underlying `MemBCk k` proof of `u : BCk k`. -/
theorem memBCk {k : ℕ} (u : BCk k) : MemBCk k u :=
  u.2

/-- Underlying `ContDiff ℝ k` regularity of `u : BCk k`. -/
theorem contDiff {k : ℕ} (u : BCk k) : ContDiff ℝ k u :=
  u.2.1

/-- Uniform boundedness of `‖iteratedDeriv j u‖` for `j ≤ k`. -/
theorem bddAbove_iteratedDeriv {k : ℕ} (u : BCk k) {j : ℕ} (hj : j ≤ k) :
    BddAbove (Set.range fun t : ℝ ↦ ‖iteratedDeriv j u t‖) :=
  u.2.2 j hj

instance instZero (k : ℕ) : Zero (BCk k) :=
  ⟨mk 0 (MemBCk.zero k)⟩

instance instNeg (k : ℕ) : Neg (BCk k) :=
  ⟨fun u ↦ mk (-u) u.memBCk.neg⟩

instance instAdd (k : ℕ) : Add (BCk k) :=
  ⟨fun u v ↦ mk (u + v) (u.memBCk.add v.memBCk)⟩

instance instSub (k : ℕ) : Sub (BCk k) :=
  ⟨fun u v ↦ mk (u - v) (u.memBCk.sub v.memBCk)⟩

instance instSMul (k : ℕ) : SMul ℝ (BCk k) :=
  ⟨fun c u ↦ mk (c • u) (u.memBCk.smul c)⟩

instance instNSMul (k : ℕ) : SMul ℕ (BCk k) :=
  ⟨fun n u ↦ mk (n • (u : ℝ → ℝ)) <| by
    have h : n • (u : ℝ → ℝ) = (n : ℝ) • (u : ℝ → ℝ) :=
      funext fun t ↦ nsmul_eq_mul n (u t)
    exact h ▸ u.memBCk.smul n⟩

instance instZSMul (k : ℕ) : SMul ℤ (BCk k) :=
  ⟨fun z u ↦ mk (z • (u : ℝ → ℝ)) <| by
    have h : z • (u : ℝ → ℝ) = (z : ℝ) • (u : ℝ → ℝ) :=
      funext fun t ↦ zsmul_eq_mul (u t) z
    exact h ▸ u.memBCk.smul z⟩

instance instAddCommGroup (k : ℕ) : AddCommGroup (BCk k) :=
  DFunLike.coe_injective.addCommGroup (DFunLike.coe (F := BCk k))
    (rfl : ((0 : BCk k) : ℝ → ℝ) = 0)
    (fun u v ↦ (rfl : ((u + v : BCk k) : ℝ → ℝ) = u + v))
    (fun u ↦ (rfl : ((-u : BCk k) : ℝ → ℝ) = -u))
    (fun u v ↦ (rfl : ((u - v : BCk k) : ℝ → ℝ) = u - v))
    (fun u (n : ℕ) ↦ (rfl : ((n • u : BCk k) : ℝ → ℝ) = n • (u : ℝ → ℝ)))
    (fun u (z : ℤ) ↦ (rfl : ((z • u : BCk k) : ℝ → ℝ) = z • (u : ℝ → ℝ)))

instance instModule (k : ℕ) : Module ℝ (BCk k) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe (F := BCk k)
      map_add' := fun u v ↦ (rfl : ((u + v : BCk k) : ℝ → ℝ) = u + v)
      map_zero' := (rfl : ((0 : BCk k) : ℝ → ℝ) = 0) }
    (fun c u ↦ (rfl : ((c • u : BCk k) : ℝ → ℝ) = c • (u : ℝ → ℝ)))

/-- Pointwise evaluation of `0 : BCk k`. -/
theorem zero_apply (k : ℕ) (t : ℝ) : (0 : BCk k) t = 0 :=
  rfl

/-- Pointwise evaluation of `-u` in `BCk k`. -/
@[simp, grind =]
theorem neg_apply {k : ℕ} (u : BCk k) (t : ℝ) : (-u) t = -u t :=
  rfl

/-- Pointwise evaluation of `u + v` in `BCk k`. -/
@[simp, grind =]
theorem add_apply {k : ℕ} (u v : BCk k) (t : ℝ) : (u + v) t = u t + v t :=
  rfl

/-- Pointwise evaluation of `u - v` in `BCk k`. -/
@[simp, grind =]
theorem sub_apply {k : ℕ} (u v : BCk k) (t : ℝ) : (u - v) t = u t - v t :=
  rfl

/-- Pointwise evaluation of `c • u` in `BCk k`. -/
@[simp, grind =]
theorem smul_apply {k : ℕ} (c : ℝ) (u : BCk k) (t : ℝ) : (c • u) t = c * u t :=
  rfl

/-- View an element of `BCk k` as a bounded continuous function in `ℝ →ᵇ ℝ`. -/
@[expose] def toBoundedContinuousFunction {k : ℕ} (u : BCk k) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup u u.contDiff.continuous
    (sSup (Set.range fun t : ℝ ↦ ‖u t‖)) fun t ↦ by
      have hb : BddAbove (Set.range fun s : ℝ ↦ ‖u s‖) := by
        simpa [iteratedDeriv_zero] using u.bddAbove_iteratedDeriv (Nat.zero_le k)
      exact le_csSup hb ⟨t, rfl⟩

/-- Pointwise evaluation of `BCk.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem toBoundedContinuousFunction_apply {k : ℕ} (u : BCk k) (t : ℝ) :
    u.toBoundedContinuousFunction t = u t :=
  rfl

end BCk

/-- `MemBCk 3 f` coincides with `MeasureTheory.MemW3InftyReal f` (the space `C^3_b(ℝ)`). -/
theorem memBCk_three_iff_memW3InftyReal (f : ℝ → ℝ) :
    MemBCk 3 f ↔ MeasureTheory.MemW3InftyReal f := by
  rw [memBCk_def, MeasureTheory.memW3InftyReal_def]
  simp only [Real.norm_eq_abs]
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_, ?_, h 2 (by omega), h 3 (by omega)⟩
    · simpa [iteratedDeriv_zero] using h 0 (by omega)
    · simpa [iteratedDeriv_one] using h 1 (by omega)
  · rintro ⟨hf, h0, h1, h2, h3⟩
    refine ⟨hf, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simpa [iteratedDeriv_zero] using h0
    · simpa [iteratedDeriv_one] using h1
    · exact h2
    · exact h3

end BoundedContDiff

/-! ### 3. Sobolev spaces `W^{1,p}(ℝ)`, `W^{2,∞}(ℝ)`, `W^{3,∞}(ℝ)` & 1D Sobolev embedding -/

section SobolevSpaces

/-- The first-order Sobolev space $W^{1,p}(\mathbb{R}, \mathbb{R})$ for $1 \le p \le \infty$. -/
abbrev SobolevW1p (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type :=
  TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ p

/-- The second-order Sobolev space $W^{2,\infty}(\mathbb{R}, \mathbb{R})$. -/
abbrev SobolevW2Infty : Type :=
  TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ ⊤ 2

/-- The third-order Sobolev space $W^{3,\infty}(\mathbb{R}, \mathbb{R})$. -/
abbrev SobolevW3Infty : Type :=
  TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ ⊤ 3

private def unitIntervalOpen (n : ℤ) : Opens ℝ :=
  ⟨Set.Ioo (n : ℝ) ((n : ℝ) + 1), isOpen_Ioo⟩

private def shiftedUnitIntervalOpen (n : ℤ) : Opens ℝ :=
  ⟨Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), isOpen_Ioo⟩

private def unitIntervalRep {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (n : ℤ) : ℝ → ℝ :=
  fun t ↦ TauCeti.W1p.intervalRepresentativeL (lt_add_one (n : ℝ))
    (TauCeti.W1p.restrictL (U := unitIntervalOpen n) le_top u)
    (projIcc (n : ℝ) ((n : ℝ) + 1) (lt_add_one (n : ℝ)).le t)

private lemma continuous_unitIntervalRep {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (n : ℤ) :
    Continuous (unitIntervalRep u n) :=
  (TauCeti.W1p.intervalRepresentativeL (lt_add_one (n : ℝ))
    (TauCeti.W1p.restrictL (U := unitIntervalOpen n) le_top u)).continuous.comp
      continuous_projIcc

private lemma abs_unitIntervalRep_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (n : ℤ)
    (t : ℝ) :
    |unitIntervalRep u n t| ≤ 2 * ‖u‖ := by
  have hn : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  set u_n := TauCeti.W1p.restrictL (U := unitIntervalOpen n) le_top u
  set w_n := TauCeti.W1p.intervalRepresentativeL hn u_n
  have h1 : |unitIntervalRep u n t| ≤ ‖w_n‖ := by
    simpa [unitIntervalRep, w_n, Real.norm_eq_abs] using
      w_n.norm_coe_le_norm (projIcc (n : ℝ) ((n : ℝ) + 1) hn.le t)
  have h2 := TauCeti.W1p.norm_intervalRepresentativeL_le hn u_n
  have hlen : (n : ℝ) + 1 - (n : ℝ) = 1 := add_sub_cancel_left (n : ℝ) 1
  rw [hlen] at h2
  simp only [inv_one, one_add_one_eq_two, ENNReal.ofReal_one, ENNReal.one_rpow,
    ENNReal.toReal_one, mul_one] at h2
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
    (TauCeti.W1p.norm_restrictL_le le_top u) zero_le_two))

private lemma unitIntervalRep_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (n : ℤ) :
    (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (n : ℝ) ((n : ℝ) + 1))]
      unitIntervalRep u n := by
  have hn : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hrest := TauCeti.W1p.value_restrictL_ae (U := unitIntervalOpen n) le_top u
  have hrep := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hn
    (TauCeti.W1p.restrictL (U := unitIntervalOpen n) le_top u)
  exact hrest.symm.trans hrep

private lemma unitIntervalRep_glue {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (n : ℤ) :
    unitIntervalRep u (n - 1) (n : ℝ) = unitIntervalRep u n (n : ℝ) := by
  have hnJ : (n : ℝ) - 1 / 2 < (n : ℝ) + 1 / 2 := by linarith
  let v_n : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL hnJ
      (TauCeti.W1p.restrictL (U := shiftedUnitIntervalOpen n) le_top u)
      (projIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) hnJ.le t)
  have hv_cont : Continuous v_n :=
    (TauCeti.W1p.intervalRepresentativeL hnJ
      (TauCeti.W1p.restrictL (U := shiftedUnitIntervalOpen n) le_top u)).continuous.comp
        continuous_projIcc
  have hv_ae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict
      (Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))] v_n :=
    (TauCeti.W1p.value_restrictL_ae (U := shiftedUnitIntervalOpen n) le_top u).symm.trans
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hnJ _)
  have hR : unitIntervalRep u n (n : ℝ) = v_n (n : ℝ) := by
    have hsub1 : Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2) ⊆ Set.Ioo (n : ℝ) ((n : ℝ) + 1) :=
      Set.Ioo_subset_Ioo_right (by linarith)
    have hsub2 : Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2) ⊆
        Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
      Set.Ioo_subset_Ioo_left (by linarith)
    have hae1 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2))] unitIntervalRep u n :=
      (unitIntervalRep_ae_eq u n).filter_mono (ae_mono (Measure.restrict_mono hsub1 le_rfl))
    have hae2 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2))] v_n :=
      hv_ae.filter_mono (ae_mono (Measure.restrict_mono hsub2 le_rfl))
    have heq : Set.EqOn (unitIntervalRep u n) v_n (Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2)) :=
      Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2) isOpen_Ioo
        (continuous_unitIntervalRep u n).continuousOn hv_cont.continuousOn
    have hclos : Set.EqOn (unitIntervalRep u n) v_n
        (closure (Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2))) :=
      heq.closure (continuous_unitIntervalRep u n) hv_cont
    rw [closure_Ioo (by linarith : (n : ℝ) ≠ (n : ℝ) + 1 / 2)] at hclos
    exact hclos ⟨le_rfl, by linarith⟩
  have hL : unitIntervalRep u (n - 1) (n : ℝ) = v_n (n : ℝ) := by
    have hcast : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
    have hcast1 : ((n - 1 : ℤ) : ℝ) + 1 = (n : ℝ) := by push_cast; ring
    have hsub1 : Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ) ⊆
        Set.Ioo ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) := by
      rw [hcast1, hcast]
      exact Set.Ioo_subset_Ioo_left (by linarith)
    have hsub2 : Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ) ⊆
        Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
      Set.Ioo_subset_Ioo_right (by linarith)
    have hae1 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ))] unitIntervalRep u (n - 1) :=
      (unitIntervalRep_ae_eq u (n - 1)).filter_mono (ae_mono (Measure.restrict_mono hsub1 le_rfl))
    have hae2 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ))] v_n :=
      hv_ae.filter_mono (ae_mono (Measure.restrict_mono hsub2 le_rfl))
    have heq : Set.EqOn (unitIntervalRep u (n - 1)) v_n
        (Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ)) :=
      Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2) isOpen_Ioo
        (continuous_unitIntervalRep u (n - 1)).continuousOn hv_cont.continuousOn
    have hclos : Set.EqOn (unitIntervalRep u (n - 1)) v_n
        (closure (Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ))) :=
      heq.closure (continuous_unitIntervalRep u (n - 1)) hv_cont
    rw [closure_Ioo (by linarith : (n : ℝ) - 1 / 2 ≠ (n : ℝ))] at hclos
    exact hclos ⟨by linarith, le_rfl⟩
  exact hL.trans hR.symm

private def gluedW1pFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) (t : ℝ) : ℝ :=
  unitIntervalRep u ⌊t⌋ t

private lemma continuous_gluedW1pFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) :
    Continuous (gluedW1pFun u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set n : ℤ := ⌊t₀⌋
  have hle : (n : ℝ) ≤ t₀ := Int.floor_le t₀
  have hlt : t₀ < (n : ℝ) + 1 := Int.lt_floor_add_one t₀
  rcases hle.eq_or_lt with h_eq | h_lt
  · rw [← h_eq]
    have hright : ContinuousWithinAt (gluedW1pFun u) (Set.Ici (n : ℝ)) (n : ℝ) := by
      refine (continuous_unitIntervalRep u n).continuousWithinAt.congr_of_eventuallyEq
        ?_ (by simp [gluedW1pFun])
      filter_upwards [Ico_mem_nhdsGE (lt_add_one (n : ℝ))] with t ht
      have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩
      simp only [gluedW1pFun, hfl]
    have hleft : ContinuousWithinAt (gluedW1pFun u) (Set.Iic (n : ℝ)) (n : ℝ) := by
      refine (continuous_unitIntervalRep u (n - 1)).continuousWithinAt.congr_of_eventuallyEq
        ?_ (by simp [gluedW1pFun, unitIntervalRep_glue])
      filter_upwards [Ioc_mem_nhdsLE (sub_one_lt (n : ℝ))] with t ht
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · simp only [gluedW1pFun, Int.floor_intCast]
        exact (unitIntervalRep_glue u n).symm
      · have hfl : ⌊t⌋ = n - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨ht.1.le, by linarith⟩
        simp only [gluedW1pFun, hfl]
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · refine (continuous_unitIntervalRep u n).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h_lt hlt] with t ht
    have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
    simp only [gluedW1pFun, hfl]

private lemma gluedW1pFun_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p) :
    (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] gluedW1pFun u := by
  change ∀ᵐ t ∂MeasureTheory.volume, TauCeti.W1p.value u t = gluedW1pFun u t
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ TauCeti.W1p.value u t = gluedW1pFun u t} ⊆
      (⋃ n : ℤ, {(n : ℝ)}) ∪
        ⋃ n : ℤ, {t : ℝ | t ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∧
          TauCeti.W1p.value u t ≠ unitIntervalRep u n t} := by
    intro t ht
    rw [Set.mem_ofPred_eq] at ht
    rcases (Int.floor_le t).eq_or_lt with heq | hlt
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⌊t⌋, Set.mem_singleton_iff.mpr heq.symm⟩)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⌊t⌋, ⟨hlt, Int.lt_floor_add_one t⟩, ?_⟩)
      simpa [gluedW1pFun] using ht
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun n ↦ Real.volume_singleton (a := (n : ℝ))
  · refine measure_iUnion_null fun n ↦ ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (unitIntervalRep_ae_eq u n)
    rw [ae_iff] at hae
    simpa only [not_imp, ← ne_eq] using hae

/-- **Continuous bounded representative in `W^{1,p}(ℝ)`**: every `u ∈ W^{1,p}(ℝ)` (`1 ≤ p ≤ ∞`)
agrees almost everywhere on `ℝ` with a bounded continuous function `w : ℝ →ᵇ ℝ` satisfying
`‖w‖ ≤ 2 * ‖u‖`. -/
theorem exists_continuousRepresentative_w1p (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevW1p p) :
    ∃ w : ℝ →ᵇ ℝ, TauCeti.W1p.value u =ᵐ[MeasureTheory.volume] w ∧ ‖w‖ ≤ 2 * ‖u‖ := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (gluedW1pFun u)
    (continuous_gluedW1pFun u) (2 * ‖u‖) fun t ↦ ?_, ?_, ?_⟩
  · simpa [gluedW1pFun, Real.norm_eq_abs] using abs_unitIntervalRep_le u ⌊t⌋ t
  · exact gluedW1pFun_ae_eq u
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

private lemma continuousRepresentative_unique {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p)
    {w₁ w₂ : ℝ →ᵇ ℝ} (h₁ : TauCeti.W1p.value u =ᵐ[MeasureTheory.volume] w₁)
    (h₂ : TauCeti.W1p.value u =ᵐ[MeasureTheory.volume] w₂) :
    w₁ = w₂ := by
  ext t
  have hae : (w₁ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict Set.univ] w₂ := by
    simpa only [Measure.restrict_univ] using h₁.symm.trans h₂
  exact Measure.eqOn_open_of_ae_eq hae isOpen_univ
    w₁.continuous.continuousOn w₂.continuous.continuousOn (Set.mem_univ t)

/-- The canonical continuous linear embedding `W^{1,p}(ℝ) →L[ℝ] BC(ℝ, ℝ)` (`1 ≤ p ≤ ∞`). -/
def sobolevW1pToBCL (p : ℝ≥0∞) [Fact (1 ≤ p)] : SobolevW1p p →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (exists_continuousRepresentative_w1p p u).choose
      map_add' := fun u v ↦ by
        have huv := (exists_continuousRepresentative_w1p p (u + v)).choose_spec.1
        have hu := (exists_continuousRepresentative_w1p p u).choose_spec.1
        have hv := (exists_continuousRepresentative_w1p p v).choose_spec.1
        have hadd : TauCeti.W1p.value (u + v) =ᵐ[MeasureTheory.volume]
            ⇑((exists_continuousRepresentative_w1p p u).choose +
              (exists_continuousRepresentative_w1p p v).choose) := by
          have hae := (TauCeti.W1p.value_add_ae u v).filter_mono
            (ae_mono (by simp : (volume : Measure ℝ) ≤ volume.restrict
              ((⊤ : Opens ℝ) : Set ℝ)))
          filter_upwards [hae, hu, hv] with t ht htu htv
          rw [ht, Pi.add_apply, htu, htv]
          rfl
        exact continuousRepresentative_unique (u + v) huv hadd
      map_smul' := fun c u ↦ by
        have hcu := (exists_continuousRepresentative_w1p p (c • u)).choose_spec.1
        have hu := (exists_continuousRepresentative_w1p p u).choose_spec.1
        have hsmul : TauCeti.W1p.value (c • u) =ᵐ[MeasureTheory.volume]
            ⇑(c • (exists_continuousRepresentative_w1p p u).choose) := by
          have hae := (TauCeti.W1p.value_smul_ae c u).filter_mono
            (ae_mono (by simp : (volume : Measure ℝ) ≤ volume.restrict
              ((⊤ : Opens ℝ) : Set ℝ)))
          filter_upwards [hae, hu] with t ht htu
          rw [ht, Pi.smul_apply, htu]
          rfl
        exact continuousRepresentative_unique (c • u) hcu hsmul }
    2 fun u ↦ (exists_continuousRepresentative_w1p p u).choose_spec.2

/-- Almost everywhere on `ℝ`, `TauCeti.W1p.value u` agrees with `sobolevW1pToBCL p u`. -/
theorem coeFn_sobolevW1pToBCL_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevW1p p) :
    TauCeti.W1p.value u =ᵐ[MeasureTheory.volume] sobolevW1pToBCL p u :=
  (exists_continuousRepresentative_w1p p u).choose_spec.1

/-- Supremum norm bound `‖sobolevW1pToBCL p u‖ ≤ 2 * ‖u‖`. -/
theorem norm_sobolevW1pToBCL_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevW1p p) :
    ‖sobolevW1pToBCL p u‖ ≤ 2 * ‖u‖ :=
  (exists_continuousRepresentative_w1p p u).choose_spec.2

/-- The continuous linear embedding `W^{1,p}(ℝ) →L[ℝ] L^∞(ℝ)` (`1 ≤ p ≤ ∞`). -/
def sobolevW1pToLpTopL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevW1p p →L[ℝ] MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume (α := ℝ)) :=
  (BoundedContinuousFunction.toLpTop (MeasureTheory.volume (α := ℝ)) ℝ).comp
    (sobolevW1pToBCL p)

/-- Almost everywhere on `ℝ`, `TauCeti.W1p.value u` agrees with `sobolevW1pToLpTopL p u`. -/
theorem coeFn_sobolevW1pToLpTopL_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevW1p p) :
    TauCeti.W1p.value u =ᵐ[MeasureTheory.volume] sobolevW1pToLpTopL p u :=
  (coeFn_sobolevW1pToBCL_ae p u).trans
    (BoundedContinuousFunction.coeFn_toLpTop
      (MeasureTheory.volume (α := ℝ)) (sobolevW1pToBCL p u)).symm

/-- `L^∞(ℝ)` norm bound `‖sobolevW1pToLpTopL p u‖ ≤ 2 * ‖u‖`. -/
theorem norm_sobolevW1pToLpTopL_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevW1p p) :
    ‖sobolevW1pToLpTopL p u‖ ≤ 2 * ‖u‖ := by
  rw [sobolevW1pToLpTopL, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.norm_toLpTop
      (MeasureTheory.volume (α := ℝ)) (sobolevW1pToBCL p u)]
  exact norm_sobolevW1pToBCL_le p u

/-- **One-dimensional Sobolev embedding `W^{1,p}(ℝ) ↪ L^∞(ℝ)`**: for every `1 ≤ p ≤ ∞`, there exists
`C > 0` (namely `C = 2`) such that every `u ∈ W^{1,p}(ℝ)` lies in `L^∞(ℝ)` and satisfies
`‖u‖_{L^∞} ≤ C * ‖u‖_{W^{1,p}}`. -/
theorem sobolevW1p_embedding_linfty (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevW1p p,
      MeasureTheory.MemLp (TauCeti.W1p.value u) ⊤ MeasureTheory.volume ∧
        (MeasureTheory.eLpNorm (TauCeti.W1p.value u) ⊤ MeasureTheory.volume).toReal ≤ C * ‖u‖ := by
  refine ⟨2, zero_lt_two, fun u ↦ ?_⟩
  have hae := coeFn_sobolevW1pToLpTopL_ae p u
  refine ⟨(MeasureTheory.Lp.memLp (sobolevW1pToLpTopL p u)).ae_eq hae.symm, ?_⟩
  rw [MeasureTheory.eLpNorm_congr_ae hae, ← MeasureTheory.Lp.norm_def]
  exact norm_sobolevW1pToLpTopL_le p u

/-! ### 4. Inductive characterizations of `W^{2,∞}(ℝ)` and `W^{3,∞}(ℝ)` -/

private lemma innerSL_apply_eq_of_real (L : ℝ →L[ℝ] ℝ) : innerSL ℝ (L 1) = L := by
  ext
  simp

private def evalOneCLM : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private def liftOneCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)

private def evalTwoCLM : (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  evalOneCLM.comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))

private def liftTwoCLM : ℝ →L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ (1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ →L[ℝ] ℝ).smulRight c)
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun r a ↦ by ext; simp }

/-- Submodule of `W^{1,∞}(ℝ)` consisting of functions whose weak first derivative belongs to
`W^{1,∞}(ℝ)`. -/
def sobolevW2InftySubmodule : Submodule ℝ (SobolevW1p ⊤) where
  carrier := {u : SobolevW1p ⊤ | ∃ g : SobolevW1p ⊤, TauCeti.W1p.value g = TauCeti.W1p.gradient u}
  zero_mem' := ⟨0, by
    rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_zero, map_zero]⟩
  add_mem' := by
    rintro u v ⟨gu, hgu⟩ ⟨gv, hgv⟩
    refine ⟨gu + gv, ?_⟩
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      hgu, hgv, TauCeti.W1p.gradient_add]
  smul_mem' := by
    rintro c u ⟨gu, hgu⟩
    refine ⟨c • gu, ?_⟩
    rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, hgu]

/-- Characterization of membership in `sobolevW2InftySubmodule`. -/
@[simp]
theorem mem_sobolevW2InftySubmodule_iff (u : SobolevW1p ⊤) :
    u ∈ sobolevW2InftySubmodule ↔
      ∃ g : SobolevW1p ⊤, TauCeti.W1p.value g = TauCeti.W1p.gradient u :=
  Iff.rfl

private def sobolevW2InftyToFirstDeriv (u : SobolevW2Infty) : SobolevW1p ⊤ :=
  let u₁ : SobolevW1p ⊤ := TauCeti.Wkp.lowerOrder 1 u
  let g' := evalOneCLM.compLpL ⊤ _ (TauCeti.Wkp.iteratedGradient 1 u)
  TauCeti.W1p.mk (TauCeti.W1p.gradient u₁) g' <| by
    have hw := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [TauCeti.Wkp.iteratedGradient_zero] at hw
    refine hw.congr_ae_deriv ?_
    filter_upwards [evalOneCLM.coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    rw [hx, evalOneCLM, ContinuousLinearMap.apply_apply]
    exact (innerSL_apply_eq_of_real _).symm

/-- For every `u ∈ W^{2,∞}(ℝ)`, the weak first derivative of `TauCeti.Wkp.lowerOrder 1 u` lies in
`W^{1,∞}(ℝ)`. -/
theorem sobolevW2Infty_lowerOrder_mem (u : SobolevW2Infty) :
    TauCeti.Wkp.lowerOrder 1 u ∈ sobolevW2InftySubmodule := by
  refine ⟨sobolevW2InftyToFirstDeriv u, ?_⟩
  unfold sobolevW2InftyToFirstDeriv
  exact TauCeti.W1p.value_mk _ _ _

private def sobolevW2InftyOfLowerOrder (u₁ g : SobolevW1p ⊤)
    (hg : TauCeti.W1p.value g = TauCeti.W1p.gradient u₁) : SobolevW2Infty :=
  let u' : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ ⊤ 1 := u₁
  let D := liftOneCLM.compLpL ⊤ _ (TauCeti.W1p.gradient g)
  TauCeti.Wkp.mk 0 u' D <| by
    rw [TauCeti.Wkp.iteratedGradient_zero u',
      show (u' : SobolevW1p ⊤) = u₁ from rfl, ← hg]
    refine (TauCeti.W1p.hasWeakFDerivOn g).congr_ae_deriv ?_
    filter_upwards [liftOneCLM.coeFn_compLpL (TauCeti.W1p.gradient g)] with x hx
    rw [hx]
    ext
    simp [liftOneCLM]

/-- **Inductive characterization of `W^{2,∞}(ℝ)`**: `W^{2,∞}(ℝ)` is linearly equivalent to
`{u ∈ W^{1,∞}(ℝ) | u' ∈ W^{1,∞}(ℝ)}`. -/
def sobolevW2InftyEquiv : SobolevW2Infty ≃ₗ[ℝ] sobolevW2InftySubmodule where
  toFun u := ⟨TauCeti.Wkp.lowerOrder 1 u, sobolevW2Infty_lowerOrder_mem u⟩
  invFun v := sobolevW2InftyOfLowerOrder v.1 v.2.choose v.2.choose_spec
  left_inv u := TauCeti.Wkp.ext_lowerOrder 1 (TauCeti.Wkp.lowerOrder_mk 0 _ _ _)
  right_inv v := Subtype.ext (TauCeti.Wkp.lowerOrder_mk 0 _ _ _)
  map_add' u v := Subtype.ext (by
    change TauCeti.Wkp.lowerOrder 1 (u + v) =
      TauCeti.Wkp.lowerOrder 1 u + TauCeti.Wkp.lowerOrder 1 v
    rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply,
      ← TauCeti.Wkp.lowerOrderL_apply, map_add])
  map_smul' c u := Subtype.ext (by
    change TauCeti.Wkp.lowerOrder 1 (c • u) = c • TauCeti.Wkp.lowerOrder 1 u
    rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_smul])

/-- Evaluation of `sobolevW2InftyEquiv` projects to `TauCeti.Wkp.lowerOrder 1`. -/
theorem coe_sobolevW2InftyEquiv_apply (u : SobolevW2Infty) :
    (sobolevW2InftyEquiv u : SobolevW1p ⊤) = TauCeti.Wkp.lowerOrder 1 u := by
  unfold sobolevW2InftyEquiv
  rfl

/-- Evaluation of `TauCeti.Wkp.lowerOrder 1` on `sobolevW2InftyEquiv.symm v`. -/
theorem lowerOrder_sobolevW2InftyEquiv_symm (v : sobolevW2InftySubmodule) :
    TauCeti.Wkp.lowerOrder 1 (sobolevW2InftyEquiv.symm v) = v.1 := by
  unfold sobolevW2InftyEquiv sobolevW2InftyOfLowerOrder
  exact TauCeti.Wkp.lowerOrder_mk 0 _ _ _

/-- The scalar second weak derivative `u'' ∈ L^∞(ℝ)` of `u ∈ W^{2,∞}(ℝ)`. -/
def sobolevW2InftySecondDeriv (u : SobolevW2Infty) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  evalOneCLM.compLpL ⊤ _ (TauCeti.Wkp.iteratedGradient 1 u)

/-- Submodule of `W^{2,∞}(ℝ)` consisting of functions whose weak second derivative belongs to
`W^{1,∞}(ℝ)`. -/
def sobolevW3InftySubmodule : Submodule ℝ SobolevW2Infty where
  carrier := {u : SobolevW2Infty | ∃ h : SobolevW1p ⊤,
    TauCeti.W1p.value h = sobolevW2InftySecondDeriv u}
  zero_mem' := ⟨0, by
    rw [sobolevW2InftySecondDeriv, ← TauCeti.W1p.valueL_apply,
      ← TauCeti.Wkp.iteratedGradientL_apply, map_zero, map_zero, map_zero]⟩
  add_mem' := by
    rintro u v ⟨hu, hhu⟩ ⟨hv, hhv⟩
    refine ⟨hu + hv, ?_⟩
    rw [sobolevW2InftySecondDeriv, ← TauCeti.W1p.valueL_apply, map_add,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hhu, hhv,
      sobolevW2InftySecondDeriv, sobolevW2InftySecondDeriv,
      ← TauCeti.Wkp.iteratedGradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply,
      ← TauCeti.Wkp.iteratedGradientL_apply, map_add, map_add]
  smul_mem' := by
    rintro c u ⟨hu, hhu⟩
    refine ⟨c • hu, ?_⟩
    rw [sobolevW2InftySecondDeriv, ← TauCeti.W1p.valueL_apply, map_smul,
      TauCeti.W1p.valueL_apply, hhu, sobolevW2InftySecondDeriv,
      ← TauCeti.Wkp.iteratedGradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply,
      map_smul, map_smul]

/-- Characterization of membership in `sobolevW3InftySubmodule`. -/
theorem mem_sobolevW3InftySubmodule_iff (u : SobolevW2Infty) :
    u ∈ sobolevW3InftySubmodule ↔
      ∃ h : SobolevW1p ⊤, TauCeti.W1p.value h = sobolevW2InftySecondDeriv u :=
  Iff.rfl

private def sobolevW3InftyToSecondDeriv (u : SobolevW3Infty) : SobolevW1p ⊤ :=
  let h' := evalTwoCLM.compLpL ⊤ _ (TauCeti.Wkp.iteratedGradient 2 u)
  TauCeti.W1p.mk (sobolevW2InftySecondDeriv (TauCeti.Wkp.lowerOrder 2 u)) h' <| by
    have hw := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 1 u).clm_comp evalOneCLM
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [evalOneCLM.coeFn_compLpL
        (TauCeti.Wkp.iteratedGradient 1 (TauCeti.Wkp.lowerOrder 2 u))] with x hx
      exact hx.symm
    · filter_upwards [evalTwoCLM.coeFn_compLpL (TauCeti.Wkp.iteratedGradient 2 u)] with x hx
      ext
      rw [ContinuousLinearMap.comp_apply, hx, innerSL_apply_apply, real_inner_comm]
      change evalOneCLM ((TauCeti.Wkp.iteratedGradient 2 u x) 1) =
        inner ℝ 1 (evalTwoCLM (TauCeti.Wkp.iteratedGradient 2 u x))
      simp [evalOneCLM, evalTwoCLM]

/-- For every `u ∈ W^{3,∞}(ℝ)`, the weak second derivative of `TauCeti.Wkp.lowerOrder 2 u` lies in
`W^{1,∞}(ℝ)`. -/
theorem sobolevW3Infty_lowerOrder_mem (u : SobolevW3Infty) :
    TauCeti.Wkp.lowerOrder 2 u ∈ sobolevW3InftySubmodule := by
  refine ⟨sobolevW3InftyToSecondDeriv u, ?_⟩
  unfold sobolevW3InftyToSecondDeriv
  exact TauCeti.W1p.value_mk _ _ _

private def sobolevW3InftyOfLowerOrder (u₂ : SobolevW2Infty) (h : SobolevW1p ⊤)
    (hh : TauCeti.W1p.value h = sobolevW2InftySecondDeriv u₂) : SobolevW3Infty :=
  let D := liftTwoCLM.compLpL ⊤ _ (TauCeti.W1p.gradient h)
  TauCeti.Wkp.mk 1 u₂ D <| by
    have hw := (TauCeti.W1p.hasWeakFDerivOn h).clm_comp liftOneCLM
    rw [hh] at hw
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [evalOneCLM.coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u₂)] with x hx
      change liftOneCLM (sobolevW2InftySecondDeriv u₂ x) = TauCeti.Wkp.iteratedGradient 1 u₂ x
      rw [sobolevW2InftySecondDeriv, hx]
      ext
      simp [liftOneCLM, evalOneCLM]
    · filter_upwards [liftTwoCLM.coeFn_compLpL (TauCeti.W1p.gradient h)] with x hx
      rw [hx]
      ext
      simp [liftTwoCLM, liftOneCLM]

/-- **Inductive characterization of `W^{3,∞}(ℝ)`**: `W^{3,∞}(ℝ)` is linearly equivalent to
`{u ∈ W^{2,∞}(ℝ) | u'' ∈ W^{1,∞}(ℝ)}`. -/
def sobolevW3InftyEquiv : SobolevW3Infty ≃ₗ[ℝ] sobolevW3InftySubmodule where
  toFun u := ⟨TauCeti.Wkp.lowerOrder 2 u, sobolevW3Infty_lowerOrder_mem u⟩
  invFun v := sobolevW3InftyOfLowerOrder v.1 v.2.choose v.2.choose_spec
  left_inv u := by
    unfold sobolevW3InftyOfLowerOrder
    exact TauCeti.Wkp.ext_lowerOrder 2 (TauCeti.Wkp.lowerOrder_mk 1 _ _ _)
  right_inv v := by
    unfold sobolevW3InftyOfLowerOrder
    exact Subtype.ext (TauCeti.Wkp.lowerOrder_mk 1 _ _ _)
  map_add' u v := Subtype.ext (by
    change TauCeti.Wkp.lowerOrder 2 (u + v) =
      TauCeti.Wkp.lowerOrder 2 u + TauCeti.Wkp.lowerOrder 2 v
    rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply,
      ← TauCeti.Wkp.lowerOrderL_apply, map_add])
  map_smul' c u := Subtype.ext (by
    change TauCeti.Wkp.lowerOrder 2 (c • u) = c • TauCeti.Wkp.lowerOrder 2 u
    rw [← TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_smul])

/-- Evaluation of `sobolevW3InftyEquiv` projects to `TauCeti.Wkp.lowerOrder 2`. -/
theorem coe_sobolevW3InftyEquiv_apply (u : SobolevW3Infty) :
    (sobolevW3InftyEquiv u : SobolevW2Infty) = TauCeti.Wkp.lowerOrder 2 u := by
  unfold sobolevW3InftyEquiv
  rfl

/-- Evaluation of `TauCeti.Wkp.lowerOrder 2` on `sobolevW3InftyEquiv.symm v`. -/
theorem lowerOrder_sobolevW3InftyEquiv_symm (v : sobolevW3InftySubmodule) :
    TauCeti.Wkp.lowerOrder 2 (sobolevW3InftyEquiv.symm v) = v.1 := by
  unfold sobolevW3InftyEquiv sobolevW3InftyOfLowerOrder
  exact TauCeti.Wkp.lowerOrder_mk 1 _ _ _

/-- Every `f` in `BC^k(ℝ, ℝ)` (`MemBCk k f`) represents an element of `W^{k,∞}(ℝ)`. -/
theorem MemBCk.exists_wkp_value_ae_eq (k : ℕ) {f : ℝ → ℝ} (hf : MemBCk k f) :
    ∃ u : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ ⊤ k,
      (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] f := by
  have hmem : ∀ i ≤ k, MeasureTheory.MemLp (iteratedFDeriv ℝ i f) ⊤
      (MeasureTheory.volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    intro i hi
    obtain ⟨C, hC⟩ := (memBCk_iff k f).mp hf |>.2 i hi
    refine MeasureTheory.memLp_top_of_bound
      ((hf.1.of_le (by exact_mod_cast hi)).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      C (Eventually.of_forall fun x ↦ ?_)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC x
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k hf.1.contDiffOn hmem
  refine ⟨u, ?_⟩
  simpa only [Opens.coe_top, Measure.restrict_univ] using hu

/-- If the weak derivative of `u ∈ W^{1,p}(ℝ)` agrees almost everywhere on `ℝ` with a continuous
function `g : ℝ → ℝ`, then `sobolevW1pToBCL p u` is everywhere differentiable with classical
derivative `g x` at every `x ∈ ℝ`. -/
theorem hasDerivAt_sobolevW1pToBCL_of_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevW1p p)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_ae : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] g) (x : ℝ) :
    HasDerivAt (sobolevW1pToBCL p u) (g x) x := by
  set a : ℝ := x - 1
  set b : ℝ := x + 1
  have hab : a < b := by linarith
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  set u_ab := TauCeti.W1p.restrictL (U := Ω) le_top u
  set w_ab := TauCeti.W1p.intervalRepresentativeL hab u_ab
  let F : ℝ → ℝ := fun t ↦ w_ab (projIcc a b hab.le t)
  have hF_cont : Continuous F := w_ab.continuous.comp continuous_projIcc
  have hF_ae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] F :=
    (TauCeti.W1p.value_restrictL_ae (U := Ω) le_top u).symm.trans
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u_ab)
  have hw_ae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      sobolevW1pToBCL p u :=
    (coeFn_sobolevW1pToBCL_ae p u).filter_mono (ae_mono Measure.restrict_le_self)
  have hEqOn : Set.EqOn F (sobolevW1pToBCL p u) (Set.Icc a b) := by
    have heq := Measure.eqOn_open_of_ae_eq (hF_ae.symm.trans hw_ae) isOpen_Ioo
      hF_cont.continuousOn (sobolevW1pToBCL p u).continuous.continuousOn
    simpa only [closure_Ioo hab.ne] using
      heq.closure hF_cont (sobolevW1pToBCL p u).continuous
  have hprim : HasDerivAt (fun y ↦ sobolevW1pToBCL p u a + ∫ s in a..y, g s) (g x) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable a x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    simpa using h1.const_add (sobolevW1pToBCL p u a)
  have hEq : (sobolevW1pToBCL p u : ℝ → ℝ) =ᶠ[𝓝 x]
      fun y ↦ sobolevW1pToBCL p u a + ∫ s in a..y, g s := by
    filter_upwards [Ioo_mem_nhds (by linarith : a < x) (by linarith : x < b)] with y hy
    have hyIcc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le⟩
    have haIcc : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u_ab
      ⟨a, haIcc⟩ ⟨y, hyIcc⟩
    have hFa : F a = sobolevW1pToBCL p u a := hEqOn haIcc
    have hFy : F y = sobolevW1pToBCL p u y := hEqOn hyIcc
    have hFa' : F a = w_ab ⟨a, haIcc⟩ := by
      simp only [F, projIcc_of_mem hab.le haIcc]
    have hFy' : F y = w_ab ⟨y, hyIcc⟩ := by
      simp only [F, projIcc_of_mem hab.le hyIcc]
    have hint : ∫ s in a..y, (TauCeti.W1p.gradient u_ab : ℝ → ℝ) s = ∫ s in a..y, g s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hga := (TauCeti.W1p.gradient_restrictL_ae (U := Ω) le_top u).trans
        (hg_ae.filter_mono (ae_mono Measure.restrict_le_self))
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hga
      filter_upwards [hae] with s hs hsI
      rw [uIoc_of_le hy.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt hy.2⟩
    linarith [hftc, hFa, hFy, hFa', hFy', hint]
  exact hprim.congr_of_eventuallyEq hEq

/-- **Embedding `W^{2,∞}(ℝ) ↪ BC^1(ℝ, ℝ)`**: every `u ∈ W^{2,∞}(ℝ)` admits a `BC^1(ℝ, ℝ)`
representative `w : BCk 1` whose value and first derivative agree almost everywhere on `ℝ` with
those of `u`. -/
theorem exists_bck_one_w2Infty (u : SobolevW2Infty) :
    ∃ w : BCk 1,
      (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w ∧
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
          deriv w := by
  set u₁ := TauCeti.Wkp.lowerOrder 1 u
  set g := sobolevW2InftyToFirstDeriv u
  have hg_val : TauCeti.W1p.value g = TauCeti.W1p.gradient u₁ :=
    TauCeti.W1p.value_mk _ _ _
  set w := sobolevW1pToBCL ⊤ u₁
  set w' := sobolevW1pToBCL ⊤ g
  have hgrad_ae : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w' := by
    rw [← hg_val]
    exact coeFn_sobolevW1pToBCL_ae ⊤ g
  have hderiv : ∀ x : ℝ, HasDerivAt w (w' x) x :=
    hasDerivAt_sobolevW1pToBCL_of_continuous u₁ w'.continuous hgrad_ae
  have hderiv_eq : deriv w = w' := funext fun x ↦ (hderiv x).deriv
  have hcd : ContDiff ℝ 1 (w : ℝ → ℝ) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hderiv x).differentiableAt, hderiv_eq ▸ w'.continuous⟩
  have hmem : MemBCk 1 w := by
    rw [memBCk_iff]
    refine ⟨hcd, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨‖w‖, fun t ↦ ?_⟩
      simpa [iteratedDeriv_zero, Real.norm_eq_abs] using w.norm_coe_le_norm t
    · refine ⟨‖w'‖, fun t ↦ ?_⟩
      simpa [iteratedDeriv_one, hderiv_eq, Real.norm_eq_abs] using w'.norm_coe_le_norm t
  refine ⟨BCk.mk w hmem, ?_, ?_⟩
  · rw [← TauCeti.Wkp.value_lowerOrder_one u]
    exact coeFn_sobolevW1pToBCL_ae ⊤ u₁
  · simpa [hderiv_eq] using hgrad_ae

/-- **Embedding `W^{3,∞}(ℝ) ↪ BC^2(ℝ, ℝ)`**: every `u ∈ W^{3,∞}(ℝ)` admits a `BC^2(ℝ, ℝ)`
representative `w : BCk 2` whose value, first derivative, and second derivative agree almost
everywhere on `ℝ` with those of `u`. -/
theorem exists_bck_two_w3Infty (u : SobolevW3Infty) :
    ∃ w : BCk 2,
      (TauCeti.Wkp.value 3 u : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w ∧
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u)) : ℝ → ℝ)
          =ᵐ[MeasureTheory.volume] deriv w ∧
        (sobolevW2InftySecondDeriv (TauCeti.Wkp.lowerOrder 2 u) : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
          iteratedDeriv 2 w := by
  set u₂ := TauCeti.Wkp.lowerOrder 2 u
  set u₁ := TauCeti.Wkp.lowerOrder 1 u₂
  set g := sobolevW2InftyToFirstDeriv u₂
  set h := sobolevW3InftyToSecondDeriv u
  have hg_val : TauCeti.W1p.value g = TauCeti.W1p.gradient u₁ :=
    TauCeti.W1p.value_mk _ _ _
  have hh_val : TauCeti.W1p.value h = sobolevW2InftySecondDeriv u₂ :=
    TauCeti.W1p.value_mk _ _ _
  have hg_grad : TauCeti.W1p.gradient g = sobolevW2InftySecondDeriv u₂ :=
    TauCeti.W1p.gradient_mk _ _ _
  set w := sobolevW1pToBCL ⊤ u₁
  set w' := sobolevW1pToBCL ⊤ g
  set w'' := sobolevW1pToBCL ⊤ h
  have hgrad_ae : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w' := by
    rw [← hg_val]
    exact coeFn_sobolevW1pToBCL_ae ⊤ g
  have hsec_ae : (sobolevW2InftySecondDeriv u₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w'' := by
    rw [← hh_val]
    exact coeFn_sobolevW1pToBCL_ae ⊤ h
  have hg_grad_ae : (TauCeti.W1p.gradient g : ℝ → ℝ) =ᵐ[MeasureTheory.volume] w'' := by
    rw [hg_grad]
    exact hsec_ae
  have hderiv1 : ∀ x : ℝ, HasDerivAt w (w' x) x :=
    hasDerivAt_sobolevW1pToBCL_of_continuous u₁ w'.continuous hgrad_ae
  have hderiv2 : ∀ x : ℝ, HasDerivAt w' (w'' x) x :=
    hasDerivAt_sobolevW1pToBCL_of_continuous g w''.continuous hg_grad_ae
  have hderiv1_eq : deriv w = w' := funext fun x ↦ (hderiv1 x).deriv
  have hderiv2_eq : deriv w' = w'' := funext fun x ↦ (hderiv2 x).deriv
  have hiter2_eq : iteratedDeriv 2 (w : ℝ → ℝ) = w'' := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1_eq, hderiv2_eq]
  have hcd1 : ContDiff ℝ 1 (w' : ℝ → ℝ) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hderiv2 x).differentiableAt, hderiv2_eq ▸ w''.continuous⟩
  have hcd2 : ContDiff ℝ 2 (w : ℝ → ℝ) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hderiv1 x).differentiableAt, by simp, hderiv1_eq ▸ hcd1⟩
  have hmem : MemBCk 2 w := by
    rw [memBCk_iff]
    refine ⟨hcd2, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · refine ⟨‖w‖, fun t ↦ ?_⟩
      simpa [iteratedDeriv_zero, Real.norm_eq_abs] using w.norm_coe_le_norm t
    · refine ⟨‖w'‖, fun t ↦ ?_⟩
      simpa [iteratedDeriv_one, hderiv1_eq, Real.norm_eq_abs] using w'.norm_coe_le_norm t
    · refine ⟨‖w''‖, fun t ↦ ?_⟩
      simpa [hiter2_eq, Real.norm_eq_abs] using w''.norm_coe_le_norm t
  refine ⟨BCk.mk w hmem, ?_, ?_, ?_⟩
  · rw [TauCeti.Wkp.value_succ 2 u, ← TauCeti.Wkp.value_lowerOrder_one u₂]
    exact coeFn_sobolevW1pToBCL_ae ⊤ u₁
  · simpa [hderiv1_eq] using hgrad_ae
  · simpa [hiter2_eq] using hsec_ae

end SobolevSpaces

/-! ### 5. Rouché's theorem on simply connected planar domains -/

section RoucheTheorem

private lemma isCompact_filledHull_complex {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (TauCeti.filledHull K) := by
  have hcomp : ∀ x : ℂ, ¬ IsCompact (connectedComponent x) := by
    intro x hcx
    rw [PreconnectedSpace.connectedComponent_eq_univ x] at hcx
    obtain ⟨r, hr⟩ := hcx.isBounded.subset_closedBall (0 : ℂ)
    have hmem : ((max r 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r :=
      hr (Set.mem_univ _)
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hmem
    linarith [abs_nonneg (max r 0 + 1), le_abs_self (max r 0 + 1), le_max_left r 0]
  have hset : TauCeti.filledHull K =
      {x : ℂ | IsCompact (closure (connectedComponentIn Kᶜ x))} := by
    ext x
    rw [TauCeti.mem_filledHull_iff]
    refine ⟨fun hb ↦ ?_, fun hc ↦ hc.isBounded.subset subset_closure⟩
    obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℂ)
    exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
      (closure_minimal hr Metric.isClosed_closedBall)
  rw [hset]
  exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hcomp

private lemma exists_isolatedZero_open_nhds {A : Set ℂ} (hA_open : IsOpen A)
    (hA_conn : IsConnected A) {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h A)
    {z₀ : ℂ} (hz₀A : z₀ ∈ A) (hz₀ : h z₀ ≠ 0) (z : ℂ) (hzA : z ∈ A) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ A ∧ ∀ w ∈ V, h w = 0 → w = z := by
  have hnotfreq : ¬ ∃ᶠ w in 𝓝[≠] z, h w = 0 := by
    intro hfreq
    have hzero := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hA_conn.isPreconnected hzA hfreq
    exact hz₀ (hzero hz₀A)
  rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnotfreq
  obtain ⟨r, hr, hrne⟩ := hnotfreq
  refine ⟨Metric.ball z r ∩ A, Metric.isOpen_ball.inter hA_open,
    ⟨Metric.mem_ball_self hr, hzA⟩, Set.inter_subset_right, fun w hw hhw ↦ ?_⟩
  by_contra hwz
  exact hrne hw.1 hwz hhw

/-- **Rouché's theorem on simply connected planar domains** (Section 2.2, Theorem 2.5):
if `A ⊆ ℂ` is an open simply-connected domain, `f` and `g` are analytic on `A`, `γ : [a, b] → ℂ`
is a piecewise-`C¹` circuit (`a < b`, `γ a = γ b`) in `A \ {z ∈ A | f z = 0}`, and
`‖g (γ t)‖ < ‖f (γ t)‖` for all `t ∈ [a, b]`, then:
1. `f (γ t) + g (γ t) ≠ 0` for all `t ∈ [a, b]`, and
2. `∑ᶠ z ∈ {z ∈ A | f z = 0}, windingNumber γ a b z * analyticOrderNatAt f z =
    ∑ᶠ z ∈ {z ∈ A | f z + g z = 0}, windingNumber γ a b z * analyticOrderNatAt (f + g) z`. -/
theorem rouche_theorem {A : Set ℂ} (hA_open : IsOpen A) (hA_conn : IsConnected A)
    (hA_sc : SimplyConnectedSpace A) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f A) (hg : AnalyticOnNhd ℂ g A)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b)
    (hγA : γ '' Set.Icc a b ⊆ A \ {z ∈ A | f z = 0})
    (hdom : ∀ t ∈ Set.Icc a b, ‖g (γ t)‖ < ‖f (γ t)‖) :
    (∀ t ∈ Set.Icc a b, f (γ t) + g (γ t) ≠ 0) ∧
      (∑ᶠ z ∈ {z ∈ A | f z = 0},
          TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ)) =
        ∑ᶠ z ∈ {z ∈ A | f z + g z = 0},
          TauCeti.Contour.windingNumber γ a b z *
            (analyticOrderNatAt (fun w ↦ f w + g w) z : ℂ) := by
  have hne : ∀ t ∈ Set.Icc a b, f (γ t) + g (γ t) ≠ 0 := by
    intro t ht hsum
    have hlt := hdom t ht
    have hneg : g (γ t) = -f (γ t) := eq_neg_of_add_eq_zero_right hsum
    rw [hneg, norm_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hne, ?_⟩
  let T : Set ℂ := {z ∈ A | f z = 0}
  let T' : Set ℂ := {z ∈ A | f z + g z = 0}
  let K : Set ℂ := γ '' Set.Icc a b
  have hKuIcc : K = γ '' Set.uIcc a b := by rw [Set.uIcc_of_le hab.le]
  have hK_compact : IsCompact K := by
    rw [hKuIcc]
    exact isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hKA : K ⊆ A := hγA.trans Set.sdiff_subset
  have hLA : TauCeti.filledHull K ⊆ A :=
    (TauCeti.filledHull_mono hKA).trans (IsSimplyConnected.filledHull_subset hA_sc hA_open)
  have hL_compact : IsCompact (TauCeti.filledHull K) := isCompact_filledHull_complex hK_compact
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hγa_mem : γ a ∈ A \ T := hγA ⟨a, ha_mem, rfl⟩
  have hfγa : f (γ a) ≠ 0 := fun h ↦ hγa_mem.2 ⟨hγa_mem.1, h⟩
  have hfgγa : f (γ a) + g (γ a) ≠ 0 := hne a ha_mem
  have hfg : AnalyticOnNhd ℂ (fun w ↦ f w + g w) A := hf.add hg
  have hcover : ∀ z : ℂ, ∃ V : Set ℂ, IsOpen V ∧ (z ∈ A → z ∈ V) ∧ V ⊆ A ∧
      (∀ w ∈ V, f w = 0 → w = z) ∧ (∀ w ∈ V, f w + g w = 0 → w = z) := by
    intro z
    by_cases hzA : z ∈ A
    · obtain ⟨Vf, hVf_open, hzVf, hVfA, hVf_zero⟩ :=
        exists_isolatedZero_open_nhds hA_open hA_conn hf hγa_mem.1 hfγa z hzA
      obtain ⟨Vfg, hVfg_open, hzVfg, hVfgA, hVfg_zero⟩ :=
        exists_isolatedZero_open_nhds hA_open hA_conn hfg hγa_mem.1 hfgγa z hzA
      exact ⟨Vf ∩ Vfg, hVf_open.inter hVfg_open, fun _ ↦ ⟨hzVf, hzVfg⟩,
        Set.inter_subset_left.trans hVfA,
        fun w hw hfw ↦ hVf_zero w hw.1 hfw,
        fun w hw hfgw ↦ hVfg_zero w hw.2 hfgw⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hzA, Set.empty_subset A,
        fun _ hw ↦ False.elim hw, fun _ hw ↦ False.elim hw⟩
  choose V hV_open hzV hVA hVf_zero hVfg_zero using hcover
  obtain ⟨S, hS⟩ := hL_compact.elim_nhds_subcover V fun z hz ↦
    (hV_open z).mem_nhds (hzV z (hLA hz))
  let U : Set ℂ := ⋃ z ∈ S, V z
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ hV_open z
  have hUA : U ⊆ A := Set.iUnion₂_subset fun z _ ↦ hVA z
  have hLU : TauCeti.filledHull K ⊆ U := hS.2
  have hfS : ∀ w ∈ U, f w = 0 → w ∈ S := by
    intro w hw hfw
    simp only [U, Set.mem_iUnion, exists_prop] at hw
    obtain ⟨z, hzS, hwV⟩ := hw
    have hwz : w = z := hVf_zero z w hwV hfw
    rwa [hwz]
  have hsumS : ∀ w ∈ U, f w + g w = 0 → w ∈ S := by
    intro w hw hfgw
    simp only [U, Set.mem_iUnion, exists_prop] at hw
    obtain ⟨z, hzS, hwV⟩ := hw
    have hwz : w = z := hVfg_zero z w hwV hfgw
    rwa [hwz]
  have hγU : ∀ t ∈ [[a, b]], γ t ∈ U := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    exact hLU (TauCeti.subset_filledHull ⟨t, ht, rfl⟩)
  have hnull : TauCeti.Contour.IsNullHomologous γ a b U := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro w hwU
    have hwL : w ∉ TauCeti.filledHull K := fun hwL ↦ hwU (hLU hwL)
    rw [TauCeti.mem_filledHull_iff, hKuIcc] at hwL
    exact hγ.windingNumber_eq_zero_of_unbounded_component hclosed hwL
  have hrouche := TauCeti.rouche_add_nullHomologous hU_open (hf.mono hUA) (hg.mono hUA)
    hfS hsumS hγ hγU hclosed hnull (fun t ht ↦ hdom t (Set.uIcc_of_le hab.le ▸ ht))
  have hLHS : (∑ᶠ z ∈ T, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ)) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ) := by
    classical
    let F : ℂ → ℂ := fun z ↦
      if z ∈ T then TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ) else 0
    have hsupp : Function.support F ⊆ S := by
      intro z hz
      simp only [F, Function.mem_support, ne_eq] at hz
      split_ifs at hz with hzT
      · by_contra hzS
        have hzU : z ∉ U := fun hzU ↦ hzS (hfS z hzU hzT.2)
        have hwind0 : TauCeti.Contour.windingNumber γ a b z = 0 :=
          (TauCeti.Contour.isNullHomologous_iff.mp hnull) z hzU
        exact hz (by simp [hwind0])
      · exact False.elim (hz rfl)
    have hsum_eq : ∑ z ∈ S, F z =
        ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ) := by
      refine Finset.sum_congr rfl fun z hzS ↦ ?_
      dsimp only [F]
      split_ifs with hzT
      · rfl
      · by_cases hzA : z ∈ A
        · have hfz : f z ≠ 0 := fun hfz ↦ hzT ⟨hzA, hfz⟩
          have hord : analyticOrderNatAt f z = 0 := by
            simp [analyticOrderNatAt, analyticOrderAt_eq_zero, hfz]
          simp [hord]
        · have hzU : z ∉ U := fun hzU ↦ hzA (hUA hzU)
          have hwind0 : TauCeti.Contour.windingNumber γ a b z = 0 :=
            (TauCeti.Contour.isNullHomologous_iff.mp hnull) z hzU
          simp [hwind0]
    simpa only [finsum_mem_def, Set.indicator, F] using
      (finsum_eq_finsetSum_of_support_subset F hsupp).trans hsum_eq
  have hRHS : (∑ᶠ z ∈ T', TauCeti.Contour.windingNumber γ a b z *
      (analyticOrderNatAt (fun w ↦ f w + g w) z : ℂ)) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z *
        (analyticOrderNatAt (fun w ↦ f w + g w) z : ℂ) := by
    classical
    let G : ℂ → ℂ := fun z ↦
      if z ∈ T' then
        TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt (fun w ↦ f w + g w) z : ℂ)
      else 0
    have hsupp : Function.support G ⊆ S := by
      intro z hz
      simp only [G, Function.mem_support, ne_eq] at hz
      split_ifs at hz with hzT'
      · by_contra hzS
        have hzU : z ∉ U := fun hzU ↦ hzS (hsumS z hzU hzT'.2)
        have hwind0 : TauCeti.Contour.windingNumber γ a b z = 0 :=
          (TauCeti.Contour.isNullHomologous_iff.mp hnull) z hzU
        exact hz (by simp [hwind0])
      · exact False.elim (hz rfl)
    have hsum_eq : ∑ z ∈ S, G z = ∑ z ∈ S,
        TauCeti.Contour.windingNumber γ a b z *
          (analyticOrderNatAt (fun w ↦ f w + g w) z : ℂ) := by
      refine Finset.sum_congr rfl fun z hzS ↦ ?_
      dsimp only [G]
      split_ifs with hzT'
      · rfl
      · by_cases hzA : z ∈ A
        · have hfgz : f z + g z ≠ 0 := fun hfgz ↦ hzT' ⟨hzA, hfgz⟩
          have hord : analyticOrderNatAt (fun w ↦ f w + g w) z = 0 := by
            simp [analyticOrderNatAt, analyticOrderAt_eq_zero, hfgz]
          simp [hord]
        · have hzU : z ∉ U := fun hzU ↦ hzA (hUA hzU)
          have hwind0 : TauCeti.Contour.windingNumber γ a b z = 0 :=
            (TauCeti.Contour.isNullHomologous_iff.mp hnull) z hzU
          simp [hwind0]
    simpa only [finsum_mem_def, Set.indicator, G] using
      (finsum_eq_finsetSum_of_support_subset G hsupp).trans hsum_eq
  exact hLHS.trans (hrouche.trans hRHS.symm)

end RoucheTheorem

end Papers.arxiv_2510_22349
